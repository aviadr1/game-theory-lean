// A catalog film always keeps its original watch link, including on hosts with no inline player.
function anchor(label, href, className) {
  const a = document.createElement("a");
  a.href = href;
  a.textContent = label;
  if (className) a.className = className;
  return a;
}

function youtubeId(href) {
  let url;
  try { url = new URL(href); } catch { return null; }
  const id = url.hostname === "youtu.be" ? url.pathname.slice(1)
    : ["youtube.com", "www.youtube.com", "m.youtube.com"].includes(url.hostname)
      ? url.pathname === "/watch" ? url.searchParams.get("v") : url.pathname.match(/^\/shorts\/([^/]+)$/)?.[1]
      : null;
  return /^[\w-]{11}$/.test(id || "") ? id : null;
}

function showPlayer(film, id) {
  const dialog = document.createElement("dialog");
  dialog.className = "film-player";
  dialog.setAttribute("aria-label", film.title);
  const close = document.createElement("button");
  close.className = "btn btn-sm";
  close.textContent = "Close film";
  close.onclick = () => dialog.close();
  const bar = document.createElement("div");
  bar.className = "film-controls";
  const host = anchor("Watch on YouTube ↗", film.url);
  host.target = "_blank";
  host.rel = "noopener";
  bar.append(close, host);
  const player = document.createElement("iframe");
  player.title = film.title;
  player.src = "https://www.youtube-nocookie.com/embed/" + id;
  player.allowFullscreen = true;
  dialog.append(bar, player);
  document.body.append(dialog);
  dialog.addEventListener("close", () => dialog.remove(), { once: true });
  dialog.showModal();
}

function filmCard(film, art, compact) {
  const card = document.createElement("div");
  card.className = "film-card";
  const watch = anchor(film.title, film.url, "film-watch");
  const id = youtubeId(film.url);
  if (!compact && (art || id)) {
    const image = new Image();
    image.loading = "lazy";
    image.alt = "";
    image.src = id ? "https://i.ytimg.com/vi/" + id + "/hqdefault.jpg" : art;
    image.onerror = () => { image.onerror = null; if (art && id) image.src = art; else image.remove(); };
    const poster = document.createElement("span");
    poster.className = "film-poster";
    const cue = document.createElement("span");
    cue.className = "film-play";
    cue.textContent = "▶ Watch";
    cue.setAttribute("aria-hidden", "true");
    poster.append(image, cue);
    watch.prepend(poster);
  }
  watch.target = "_blank";
  watch.rel = "noopener";
  if (id) watch.addEventListener("click", event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    showPlayer(film, id);
  });
  const credits = document.createElement("small");
  credits.append("Film by ");
  film.by.forEach((handle, i) => {
    if (i) credits.append(", ");
    credits.append(anchor("@" + handle, "https://github.com/" + handle));
  });
  card.append(watch, credits);
  return card;
}

export function renderScreenings(container, problems, compact = false) {
  container.replaceChildren();
  for (const p of problems.filter(p => p.videos.length)) {
    const group = document.createElement("article");
    group.className = "film-group";
    const fragment = "film/" + p.id;
    if (!compact) {
      group.id = fragment;
      const title = document.createElement("h3");
      title.textContent = p.title;
      group.append(title);
    }
    const cards = document.createElement("div");
    cards.className = "film-cards";
    cards.append(...p.videos.map(v => filmCard(v, p.art, compact)));
    group.append(cards);
    if (!compact) {
      const actions = document.createElement("div");
      actions.className = "q-actions";
      if (p.play) {
        const exact = new URL(p.play, location.href).searchParams.has("challenge");
        actions.append(anchor(exact ? "Play this position" : "Explore related game", p.play, "btn btn-sm btn-primary"));
      }
      if (["solved", "disproved"].includes(p.status)) {
        actions.append(anchor("Read the proof", "https://github.com/aviadr1/game-theory-lean/blob/main/Solutions/" + p.id + ".lean", "btn btn-sm"));
      }
      actions.append(anchor("Link to this screening", "#" + fragment));
      group.append(actions);
    }
    container.append(group);
  }
}

export function loadFilmCatalog() {
  const url = new URL("./catalog.json", import.meta.url);
  url.search = new URL(import.meta.url).search;
  return fetch(url).then(response => {
    if (!response.ok) throw new Error("Catalog unavailable");
    return response.json();
  });
}
