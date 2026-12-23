"""
LLDB Data Formatters for Sidra (.sdr) binaries compiled with `-g` / `--debug`.

Load in LLDB:
    command script import ~/.sidra/lib/sidra_lldb.py

Or add to ~/.lldbinit or VS Code CodeLLDB `initCommands`:
    command script import ~/.sidra/lib/sidra_lldb.py
"""

import struct
import lldb


def _read_c_string(process, addr, max_len=256):
    if addr == 0:
        return "null"
    err = lldb.SBError()
    hdr = process.ReadMemory(addr, 8, err)
    if err.Fail():
        return f"<unreadable String @ 0x{addr:x}>"
    slen = struct.unpack("<q", hdr)[0]
    if slen < 0:
        return f"<corrupt String(len={slen}) @ 0x{addr:x}>"
    read_n = min(slen, max_len)
    if read_n == 0:
        return '""'
    data = process.ReadMemory(addr + 8, read_n, err)
    if err.Fail():
        return f"<unreadable String(len={slen}) @ 0x{addr:x}>"
    raw = data.decode("utf-8", errors="replace")
    escaped = (
        raw.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\0", "\\0")
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    if slen > max_len:
        return f'"{escaped}..."'
    return f'"{escaped}"'


def _format_elem(process, elem_type, addr, ptr_size):
    err = lldb.SBError()
    t = elem_type.strip()
    if t in ("Int", "Int64"):
        data = process.ReadMemory(addr, 8, err)
        return str(struct.unpack("<q", data)[0]) if err.Success() else "?"
    if t == "Int32":
        data = process.ReadMemory(addr, 4, err)
        return str(struct.unpack("<i", data)[0]) if err.Success() else "?"
    if t == "Float":
        data = process.ReadMemory(addr, 8, err)
        return f"{struct.unpack('<d', data)[0]:g}" if err.Success() else "?"
    if t == "Float32":
        data = process.ReadMemory(addr, 4, err)
        return f"{struct.unpack('<f', data)[0]:g}" if err.Success() else "?"
    if t == "Bool":
        data = process.ReadMemory(addr, 1, err)
        return ("true" if data[0] != 0 else "false") if err.Success() else "?"
    if t == "Char":
        data = process.ReadMemory(addr, 1, err)
        return repr(chr(data[0])) if err.Success() else "?"
    if t == "String":
        p = process.ReadPointerFromMemory(addr, err)
        return _read_c_string(process, p) if err.Success() else "?"
    p = process.ReadPointerFromMemory(addr, err)
    return f"0x{p:x}" if err.Success() else "?"


def _elem_stride(elem_type, ptr_size):
    t = elem_type.strip()
    if t in ("Int32", "Float32"):
        return 4
    if t in ("Int", "Int64", "Float"):
        return 8
    if t in ("Bool", "Char", "Void"):
        return 1
    return ptr_size


def _format_sbvalue(val, depth=0):
    if not val or not val.IsValid():
        return "?"
    summ = val.GetSummary()
    if summ:
        return summ
    v = val.GetValue()
    if v is not None:
        return v
    n = val.GetNumChildren()
    if n > 0 and depth < 3:
        parts = []
        is_tuple = True
        for i in range(min(n, 8)):
            c = val.GetChildAtIndex(i)
            cname = c.GetName() or f"_{i}"
            if cname != f"_{i}":
                is_tuple = False
            parts.append((cname, _format_sbvalue(c, depth + 1)))
        if is_tuple:
            return "(" + ", ".join(pv for _, pv in parts) + ")"
        return "(" + ", ".join(f"{cn}={pv}" for cn, pv in parts) + ")"
    return f"<{val.GetTypeName()}>"


def _format_array_elems(target, process, arr_ptr, count, elem_sbtype, fallback_elem_type):
    ptr_size = process.GetAddressByteSize()
    max_show = min(max(count, 0), 8)
    elems = []
    if elem_sbtype and elem_sbtype.IsValid() and elem_sbtype.GetByteSize() > 0:
        stride = elem_sbtype.GetByteSize()
        for i in range(max_show):
            elem_addr = lldb.SBAddress(arr_ptr + 8 + i * stride, target)
            ev = target.CreateValueFromAddress(f"[{i}]", elem_addr, elem_sbtype)
            elems.append(_format_sbvalue(ev))
    else:
        stride = _elem_stride(fallback_elem_type, ptr_size)
        for i in range(max_show):
            elems.append(_format_elem(process, fallback_elem_type, arr_ptr + 8 + i * stride, ptr_size))
    suffix = ", ..." if count > max_show else ""
    return f"[{', '.join(elems)}{suffix}]"


def sidra_string_summary(valobj, internal_dict):
    process = valobj.GetProcess()
    addr = valobj.GetValueAsUnsigned(0)
    return _read_c_string(process, addr)


def _extract_vec_elem_type(type_name):
    # Matches "std.vec.Vec (Int)" or "Vec (String)"
    lp = type_name.find("(")
    rp = type_name.rfind(")")
    if lp != -1 and rp > lp:
        return type_name[lp + 1 : rp].strip()
    return "ptr"


def _get_elem0_type_from_array_ptr(arr_ptr_val):
    if not arr_ptr_val or not arr_ptr_val.IsValid():
        return None
    arr_struct = arr_ptr_val.Dereference()
    if not arr_struct or not arr_struct.IsValid():
        return None
    elem0 = arr_struct.GetChildMemberWithName("elem0")
    if elem0 and elem0.IsValid():
        return elem0.GetType()
    return None


def sidra_vec_summary(valobj, internal_dict):
    target = valobj.GetTarget()
    process = valobj.GetProcess()
    err = lldb.SBError()

    arr_cell_child = valobj.GetChildMemberWithName("arr")
    if not arr_cell_child.IsValid():
        arr_cell_child = valobj.GetChildMemberWithName("_0")
    len_cell_child = valobj.GetChildMemberWithName("len")
    if not len_cell_child.IsValid():
        len_cell_child = valobj.GetChildMemberWithName("_1")
    if not arr_cell_child.IsValid() or not len_cell_child.IsValid():
        return "<invalid Vec>"

    arr_cell_ptr = arr_cell_child.GetValueAsUnsigned(0)
    len_cell_ptr = len_cell_child.GetValueAsUnsigned(0)
    if arr_cell_ptr == 0 or len_cell_ptr == 0:
        return "Vec(null)"

    len_bytes = process.ReadMemory(len_cell_ptr, 8, err)
    if err.Fail():
        return "<unreadable Vec len>"
    vlen = struct.unpack("<q", len_bytes)[0]

    arr_ptr = process.ReadPointerFromMemory(arr_cell_ptr, err)
    if err.Fail() or arr_ptr == 0:
        return f"Vec(len={vlen})"

    elem_sbtype = _get_elem0_type_from_array_ptr(arr_cell_child.Dereference())
    elem_ty = _extract_vec_elem_type(valobj.GetTypeName())
    rendered = _format_array_elems(target, process, arr_ptr, vlen, elem_sbtype, elem_ty)
    return f"Vec(len={vlen}) {rendered}"


def sidra_array_summary(valobj, internal_dict):
    target = valobj.GetTarget()
    process = valobj.GetProcess()
    err = lldb.SBError()

    arr_ptr = valobj.GetValueAsUnsigned(0)
    if arr_ptr == 0:
        return "Array(null)"

    len_bytes = process.ReadMemory(arr_ptr, 8, err)
    if err.Fail():
        return "<unreadable Array>"
    alen = struct.unpack("<q", len_bytes)[0]

    tname = valobj.GetTypeName()
    lt = tname.find("<")
    gt = tname.rfind(">")
    elem_ty = tname[lt + 1 : gt].strip() if lt != -1 and gt > lt else "ptr"
    elem_sbtype = _get_elem0_type_from_array_ptr(valobj)
    rendered = _format_array_elems(target, process, arr_ptr, alen, elem_sbtype, elem_ty)
    return f"Array(len={alen}) {rendered}"


def sidra_adt_summary(valobj, internal_dict):
    process = valobj.GetProcess()
    ptr_size = process.GetAddressByteSize()
    err = lldb.SBError()

    adt_ptr = valobj.GetValueAsUnsigned(0)
    if adt_ptr == 0:
        return "null"

    tname = valobj.GetTypeName()
    lt = tname.find("<")
    gt = tname.rfind(">")
    inner = tname[lt + 1 : gt].strip() if lt != -1 and gt > lt else tname

    tag_bytes = process.ReadMemory(adt_ptr, 4, err)
    if err.Fail():
        return f"{inner} @ 0x{adt_ptr:x}"
    tag = struct.unpack("<i", tag_bytes)[0]

    # Special pretty-printing for `List (T)`: tag 0 = Nil, tag 1 = Cons(head, tail)
    if inner.startswith("List (") and inner.endswith(")"):
        elem_ty = inner[6:-1].strip()
        items = []
        cur = adt_ptr
        steps = 0
        while cur != 0 and steps < 16:
            tb = process.ReadMemory(cur, 4, err)
            if err.Fail():
                break
            t = struct.unpack("<i", tb)[0]
            if t == 0:
                break
            head_str = _format_elem(process, elem_ty, cur + 8, ptr_size)
            items.append(head_str)
            tail_off = 16 if _elem_stride(elem_ty, ptr_size) <= 8 else 8 + _elem_stride(elem_ty, ptr_size)
            cur = process.ReadPointerFromMemory(cur + tail_off, err)
            if err.Fail():
                break
            steps += 1
        suffix = ", ..." if steps == 16 and cur != 0 else ""
        return f"[{', '.join(items)}{suffix}]"

    # Special pretty-printing for `std.option.Option (T)`: tag 0 = None, tag 1 = Some(x)
    if inner.startswith("std.option.Option (") and inner.endswith(")"):
        if tag == 0:
            return "None"
        lp = inner.find("(")
        elem_ty = inner[lp + 1 : -1].strip()
        pay_off = 8 if _elem_stride(elem_ty, ptr_size) >= 8 else 4
        val_str = _format_elem(process, elem_ty, adt_ptr + pay_off, ptr_size)
        return f"Some({val_str})"

    # Generic boxed ADT: use DWARF `payload` member (exact 4-byte or 8-byte offset)
    deref = valobj.Dereference()
    pay_child = deref.GetChildMemberWithName("payload") if deref.IsValid() else None
    if pay_child and pay_child.IsValid():
        psize = pay_child.GetByteSize()
        pval = pay_child.GetValueAsSigned(0)
        if psize == 4:
            return f"{inner}(tag={tag}, payload={pval})"
        if -2147483648 <= pval <= 2147483647:
            return f"{inner}(tag={tag}, payload={pval})"
        return f"{inner}(tag={tag}, payload=0x{pval & 0xFFFFFFFFFFFFFFFF:x})"
    return f"{inner}(tag={tag})"


def sidra_val_adt_summary(valobj, internal_dict):
    tname = valobj.GetTypeName()
    lt = tname.find("<")
    gt = tname.rfind(">")
    inner = tname[lt + 1 : gt].strip() if lt != -1 and gt > lt else tname

    tag_child = valobj.GetChildMemberWithName("tag")
    if not tag_child or not tag_child.IsValid():
        return f"<{inner}>"
    tag = tag_child.GetValueAsSigned(0)

    if inner.startswith("std.option.Option (") and inner.endswith(")"):
        if tag == 0:
            return "None"
        v1 = valobj.GetChildMemberWithName("v1_0")
        return f"Some({_format_sbvalue(v1)})"

    active = []
    idx = 0
    while idx < 8:
        ch = valobj.GetChildMemberWithName(f"v{tag}_{idx}")
        if not ch or not ch.IsValid():
            break
        active.append(_format_sbvalue(ch))
        idx += 1
    if not active:
        return f"{inner}(tag={tag})"
    if len(active) == 1:
        return f"{inner}(tag={tag}, payload={active[0]})"
    return f"{inner}(tag={tag}, payload=({', '.join(active)}))"


def sidra_overlap_adt_summary(valobj, internal_dict):
    tname = valobj.GetTypeName()
    lt = tname.find("<")
    gt = tname.rfind(">")
    body = tname[lt + 1 : gt] if lt != -1 and gt > lt else ""
    parts = body.rsplit("|", 1)
    if len(parts) != 2:
        return f"<{body}>"
    inner, spec_s = parts[0].strip(), parts[1].strip()

    tag_child = valobj.GetChildMemberWithName("tag")
    if not tag_child or not tag_child.IsValid():
        return f"<{inner}>"
    tag = tag_child.GetValueAsUnsigned(0)

    p_cnt, s_cnt = 0, 0
    for entry in spec_s.split(","):
        toks = entry.split(":")
        if len(toks) == 3:
            try:
                if int(toks[0]) == tag:
                    p_cnt, s_cnt = int(toks[1]), int(toks[2])
                    break
            except ValueError:
                pass

    active = []
    for i in range(p_cnt):
        ch = valobj.GetChildMemberWithName(f"ptr_{i}")
        if ch and ch.IsValid():
            active.append(_format_sbvalue(ch))
    for i in range(s_cnt):
        ch = valobj.GetChildMemberWithName(f"val_{i}")
        if ch and ch.IsValid():
            active.append(_format_sbvalue(ch))
    if not active:
        return f"{inner}(tag={tag})"
    if len(active) == 1:
        return f"{inner}(tag={tag}, payload={active[0]})"
    return f"{inner}(tag={tag}, payload=({', '.join(active)}))"


def sidra_niche_adt_summary(valobj, internal_dict):
    tname = valobj.GetTypeName()
    lt = tname.find("<")
    gt = tname.rfind(">")
    body = tname[lt + 1 : gt] if lt != -1 and gt > lt else ""
    parts = body.rsplit("|", 3)
    if len(parts) != 4:
        return f"<{body}>"
    inner, sent_s, null_tag_s, some_tag_s = parts
    try:
        sentinel = int(sent_s)
        null_tag = int(null_tag_s)
        some_tag = int(some_tag_s)
    except ValueError:
        return f"<{body}>"

    val_child = valobj.GetChildMemberWithName("value")
    if not val_child or not val_child.IsValid():
        return f"<{inner}>"
    raw = val_child.GetValueAsUnsigned(0)
    is_option = inner.startswith("std.option.Option (") and inner.endswith(")") and null_tag == 0 and some_tag == 1
    if raw == sentinel:
        return "None" if is_option else f"{inner}(tag={null_tag})"

    pay_str = _format_sbvalue(val_child)
    if is_option:
        return f"Some({pay_str})"
    return f"{inner}(tag={some_tag}, payload={pay_str})"


def sidra_nullable_adt_summary(valobj, internal_dict):
    process = valobj.GetProcess()
    ptr_size = process.GetAddressByteSize()
    err = lldb.SBError()

    tname = valobj.GetTypeName()
    lt = tname.find("<")
    gt = tname.rfind(">")
    body = tname[lt + 1 : gt] if lt != -1 and gt > lt else ""
    parts = body.rsplit("|", 2)
    if len(parts) != 3:
        return f"<{body}>"
    inner, null_tag_s, pay_tag_s = parts
    try:
        null_tag = int(null_tag_s)
        pay_tag = int(pay_tag_s)
    except ValueError:
        return f"<{body}>"

    adt_ptr = valobj.GetValueAsUnsigned(0)
    if inner.startswith("List (") and inner.endswith(")"):
        elem_ty = inner[6:-1].strip()
        target = valobj.GetTarget()
        node_sbtype = valobj.GetType().GetPointeeType()
        has_dwarf_fields = (
            node_sbtype.IsValid()
            and node_sbtype.GetNumberOfFields() >= 2
        )
        items = []
        cur = adt_ptr
        steps = 0
        while cur != 0 and steps < 16:
            if has_dwarf_fields:
                node_addr = lldb.SBAddress(cur, target)
                node_val = target.CreateValueFromAddress("node", node_addr, node_sbtype)
                head_child = node_val.GetChildMemberWithName("head")
                if not head_child or not head_child.IsValid():
                    head_child = node_val.GetChildAtIndex(0)
                tail_child = node_val.GetChildMemberWithName("tail")
                if not tail_child or not tail_child.IsValid():
                    tail_child = node_val.GetChildAtIndex(1)
                items.append(_format_sbvalue(head_child))
                if not tail_child or not tail_child.IsValid():
                    break
                cur = tail_child.GetValueAsUnsigned(0)
            else:
                tail_off = max(ptr_size, _elem_stride(elem_ty, ptr_size))
                head_str = _format_elem(process, elem_ty, cur, ptr_size)
                items.append(head_str)
                cur = process.ReadPointerFromMemory(cur + tail_off, err)
                if err.Fail():
                    break
            steps += 1
        suffix = ", ..." if steps == 16 and cur != 0 else ""
        return f"[{', '.join(items)}{suffix}]"

    if adt_ptr == 0:
        if inner.startswith("std.option.Option (") and inner.endswith(")") and null_tag == 0:
            return "None"
        return f"{inner}(tag={null_tag})"

    deref = valobj.Dereference()
    if deref and deref.IsValid():
        n = deref.GetNumChildren()
        if n > 0:
            if inner.startswith("std.option.Option (") and inner.endswith(")") and null_tag == 0 and n == 1:
                return f"Some({_format_sbvalue(deref.GetChildAtIndex(0))})"
            fields = []
            for i in range(min(n, 8)):
                ch = deref.GetChildAtIndex(i)
                cname = ch.GetName() or f"_{i}"
                val_s = _format_sbvalue(ch)
                if cname == f"_{i}":
                    fields.append(val_s)
                else:
                    fields.append(f"{cname}={val_s}")
            suffix = ", ..." if n > 8 else ""
            if n == 1:
                return f"{inner}(tag={pay_tag}, payload={fields[0]})"
            return f"{inner}(tag={pay_tag}, payload=({', '.join(fields)}{suffix}))"
    return f"{inner}(tag={pay_tag})"


def sidra_tagless_adt_summary(valobj, internal_dict):
    adt_ptr = valobj.GetValueAsUnsigned(0)
    if adt_ptr == 0:
        return "null"

    tname = valobj.GetTypeName()
    lt = tname.find("<")
    gt = tname.rfind(">")
    inner = tname[lt + 1 : gt].strip() if lt != -1 and gt > lt else tname

    deref = valobj.Dereference()
    if deref and deref.IsValid():
        n = deref.GetNumChildren()
        if n > 0:
            fields = []
            for i in range(min(n, 8)):
                ch = deref.GetChildAtIndex(i)
                cname = ch.GetName() or f"_{i}"
                val_s = _format_sbvalue(ch)
                if cname == f"_{i}":
                    fields.append(val_s)
                else:
                    fields.append(f"{cname}={val_s}")
            suffix = ", ..." if n > 8 else ""
            return f"{inner}({', '.join(fields)}{suffix})"
    return f"{inner} @ 0x{adt_ptr:x}"


def __lldb_init_module(debugger, internal_dict):
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_string_summary -w sidra "String"'
    )
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_vec_summary -w sidra -x "^(std\\.vec\\.)?Vec \\(.*\\)$"'
    )
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_array_summary -w sidra -x "^sdr_array<.*> \\*$"'
    )
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_adt_summary -w sidra -x "^sdr_adt<.*> \\*$"'
    )
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_tagless_adt_summary -w sidra -x "^sdr_tagless_adt<.*> \\*$"'
    )
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_nullable_adt_summary -w sidra -x "^sdr_nullable_adt<.*> \\*$"'
    )
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_val_adt_summary -w sidra -x "^sdr_val_adt<.*>$"'
    )
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_overlap_adt_summary -w sidra -x "^sdr_overlap_adt<.*>$"'
    )
    debugger.HandleCommand(
        'type summary add -F sidra_lldb.sidra_niche_adt_summary -w sidra -x "^sdr_niche_adt<.*>$"'
    )
    debugger.HandleCommand("type category enable sidra")
    print("Sidra LLDB formatters loaded (String, Vec, MutArray/ImmArray, List/Option/ADT).")
