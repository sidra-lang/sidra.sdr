// Minimal DOM adapter wiring browser events to Sidra-compiled ES Module (`./sidra-web.mjs`).
import {
  loadIndex,
  searchHtml,
  nextTheme,
  themeLabel,
  activeTocId,
  copyButtonLabel,
} from "./sidra-web.mjs";

const root = document.body.dataset.root || "";

// 1. Theme toggle (System -> Light -> Dark, persisted in localStorage)
const themeBtn = document.getElementById("theme-toggle");
function getThemePref() {
  try {
    return localStorage.getItem("sidra-theme") || "system";
  } catch (_) {
    return "system";
  }
}
function applyTheme(pref) {
  document.documentElement.dataset.theme = pref;
  try {
    localStorage.setItem("sidra-theme", pref);
  } catch (_) {}
  if (themeBtn) themeBtn.textContent = themeLabel(pref);
}
applyTheme(getThemePref());
if (themeBtn) {
  themeBtn.addEventListener("click", () => {
    applyTheme(nextTheme(getThemePref()));
  });
}

// 2. Global instant search (powered by Sidra's `loadIndex` & `searchHtml`)
const searchModal = document.getElementById("search-modal");
const searchOpenBtn = document.getElementById("search-open-btn");
const searchCloseBtn = document.getElementById("search-close-btn");
const searchInput = document.getElementById("search-input");
const searchResults = document.getElementById("search-results");
let indexLoaded = false;
let indexPromise = null;
let selectedIdx = 0;

function ensureIndex() {
  if (indexLoaded) return Promise.resolve();
  if (!indexPromise) {
    indexPromise = fetch(root + "search-index.json")
      .then((r) => (r.ok ? r.text() : "[]"))
      .then((txt) => {
        loadIndex(txt);
        indexLoaded = true;
      })
      .catch(() => {
        loadIndex("[]");
        indexLoaded = true;
      });
  }
  return indexPromise;
}

function updateSelected() {
  if (!searchResults) return;
  const items = searchResults.querySelectorAll(".sr-item");
  if (!items.length) return;
  if (selectedIdx < 0) selectedIdx = items.length - 1;
  if (selectedIdx >= items.length) selectedIdx = 0;
  items.forEach((el, i) => el.classList.toggle("is-selected", i === selectedIdx));
  items[selectedIdx].scrollIntoView({ block: "nearest" });
}

function runSearch() {
  if (!searchInput || !searchResults) return;
  selectedIdx = 0;
  searchResults.innerHTML = searchHtml(searchInput.value, root, 18);
}

function openSearch() {
  if (!searchModal || !searchInput) return;
  closeDrawer();
  searchModal.hidden = false;
  document.body.style.overflow = "hidden";
  searchInput.focus();
  searchInput.select();
  ensureIndex().then(runSearch);
}

function closeSearch() {
  if (!searchModal) return;
  searchModal.hidden = true;
  document.body.style.overflow = "";
}

if (searchOpenBtn) searchOpenBtn.addEventListener("click", openSearch);
if (searchCloseBtn) searchCloseBtn.addEventListener("click", closeSearch);
if (searchModal) {
  searchModal.addEventListener("click", (e) => {
    if (e.target === searchModal) closeSearch();
  });
}
if (searchInput) {
  searchInput.addEventListener("input", () => {
    if (indexLoaded) runSearch();
    else ensureIndex().then(runSearch);
  });
  searchInput.addEventListener("keydown", (e) => {
    if (e.key === "ArrowDown") {
      e.preventDefault();
      selectedIdx += 1;
      updateSelected();
    } else if (e.key === "ArrowUp") {
      e.preventDefault();
      selectedIdx -= 1;
      updateSelected();
    } else if (e.key === "Enter") {
      const sel = searchResults && searchResults.querySelector(".sr-item.is-selected");
      if (sel) {
        e.preventDefault();
        closeSearch();
        window.location.href = sel.getAttribute("href");
      }
    }
  });
}

document.addEventListener("keydown", (e) => {
  const tag = e.target && e.target.tagName ? e.target.tagName.toLowerCase() : "";
  const inField = tag === "input" || tag === "textarea" || tag === "select" || (e.target && e.target.isContentEditable);
  if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "k") {
    e.preventDefault();
    if (searchModal && !searchModal.hidden) closeSearch();
    else openSearch();
  } else if (e.key === "/" && !inField && (!searchModal || searchModal.hidden)) {
    e.preventDefault();
    openSearch();
  } else if (e.key === "Escape") {
    if (searchModal && !searchModal.hidden) closeSearch();
    closeDrawer();
  }
});

// 3. One-click code copy buttons
document.addEventListener("click", (e) => {
  const btn = e.target && e.target.closest ? e.target.closest(".copy-btn") : null;
  if (!btn) return;
  const payload = btn.getAttribute("data-copy") || "";
  const done = () => {
    btn.textContent = copyButtonLabel(true);
    setTimeout(() => {
      btn.textContent = copyButtonLabel(false);
    }, 1400);
  };
  if (navigator.clipboard && navigator.clipboard.writeText) {
    navigator.clipboard.writeText(payload).then(done).catch(() => {});
  } else {
    const ta = document.createElement("textarea");
    ta.value = payload;
    ta.style.position = "fixed";
    ta.style.opacity = "0";
    document.body.appendChild(ta);
    ta.select();
    try { document.execCommand("copy"); done(); } catch (_) {}
    document.body.removeChild(ta);
  }
});

// 4. Right-hand TOC scroll-spy (delegating active heading selection to Sidra)
const tocLinks = Array.from(document.querySelectorAll("#toc-list .toc-link[data-toc-id]"));
if (tocLinks.length > 0) {
  const headings = tocLinks
    .map((a) => ({ id: a.dataset.tocId, el: document.getElementById(a.dataset.tocId), link: a }))
    .filter((h) => h.el !== null);
  let rafPending = false;
  const syncToc = () => {
    rafPending = false;
    if (!headings.length) return;
    const offsets = headings.map((h) => Math.round(h.el.getBoundingClientRect().top + window.scrollY)).join(",");
    const ids = headings.map((h) => h.id).join(",");
    const active = activeTocId(offsets, ids, Math.round(window.scrollY));
    headings.forEach((h) => h.link.classList.toggle("is-active", h.id === active));
  };
  const onScroll = () => {
    if (!rafPending) {
      rafPending = true;
      requestAnimationFrame(syncToc);
    }
  };
  window.addEventListener("scroll", onScroll, { passive: true });
  window.addEventListener("resize", onScroll, { passive: true });
  syncToc();
}

// 5. Mobile navigation drawer
const menuBtn = document.getElementById("mobile-menu-btn");
const drawerCloseBtn = document.getElementById("drawer-close-btn");
const sidebar = document.getElementById("sidebar");
const scrim = document.getElementById("drawer-scrim");
function closeDrawer() {
  if (!sidebar) return;
  sidebar.classList.remove("is-open");
  if (scrim) scrim.hidden = true;
  if (menuBtn) menuBtn.setAttribute("aria-expanded", "false");
  if (!searchModal || searchModal.hidden) document.body.style.overflow = "";
}
function toggleDrawer() {
  if (!sidebar) return;
  const open = !sidebar.classList.contains("is-open");
  sidebar.classList.toggle("is-open", open);
  if (scrim) scrim.hidden = !open;
  if (menuBtn) menuBtn.setAttribute("aria-expanded", open ? "true" : "false");
  document.body.style.overflow = open ? "hidden" : (!searchModal || searchModal.hidden ? "" : "hidden");
}
if (menuBtn) menuBtn.addEventListener("click", toggleDrawer);
if (drawerCloseBtn) drawerCloseBtn.addEventListener("click", closeDrawer);
if (scrim) scrim.addEventListener("click", closeDrawer);
window.addEventListener("resize", () => {
  if (window.innerWidth > 860 && sidebar && sidebar.classList.contains("is-open")) {
    closeDrawer();
  }
});
