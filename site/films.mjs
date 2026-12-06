// A catalog film always keeps its original watch link, including on hosts with no inline player.
function anchor(label, href, className) {
  const a = document.createElement("a");
  a.href = href;
  a.textContent = label;
  if (className) a.className = className;
  return a;
}

function showPlayer(film, id) {
  const dialog = document.createElement("dialog");
  dialog.className = "film-player";
  dialog.setAttribute("aria-label", film.title);
  const close = document.createElement("button");
  close.className = "btn btn-sm";
  close.textContent = "Close video";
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

export function enableFilmPlayer(watch, film) {
  if (film.youtube_id) watch.addEventListener("click", event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    showPlayer(film, film.youtube_id);
  });
}

function attachPosterImage(image, id, art) {
  const candidates = id
    ? [
        "https://i.ytimg.com/vi/" + id + "/maxresdefault.jpg",
        "https://i.ytimg.com/vi/" + id + "/sddefault.jpg",
        "https://i.ytimg.com/vi/" + id + "/hqdefault.jpg",
        ...(art ? [art] : []),
      ]
    : art
      ? [art]
      : [];
  let index = 0;
  const tryNext = () => {
    index += 1;
    if (index < candidates.length) {
      image.src = candidates[index];
    } else {
      image.onload = null;
      image.onerror = null;
      image.remove();
    }
  };
  image.onerror = tryNext;
  image.onload = () => {
    // YouTube returns a 120x90 grey placeholder when maxresdefault.jpg is unavailable.
    if (id && index === 0 && image.naturalWidth <= 120) tryNext();
  };
  if (candidates.length) image.src = candidates[0];
}

function filmCard(film, art, compact) {
  const card = document.createElement("div");
  card.className = "film-card";
  const watch = document.createElement("a");
  watch.href = film.url;
  watch.className = "film-watch";
  const id = film.youtube_id;
  if (!compact && (art || id)) {
    const image = new Image();
    image.loading = "lazy";
    image.decoding = "async";
    image.alt = "";
    attachPosterImage(image, id, art);
    const poster = document.createElement("span");
    poster.className = "film-poster";
    const cue = document.createElement("span");
    cue.className = "film-play";
    cue.textContent = "▶ Watch";
    cue.setAttribute("aria-hidden", "true");
    poster.append(image, cue);
    watch.append(poster);
  }
  const title = document.createElement("span");
  title.className = "film-title";
  title.textContent = film.title;
  watch.append(title);
  watch.target = "_blank";
  watch.rel = "noopener";
  enableFilmPlayer(watch, film);
  const credits = document.createElement("small");
  credits.append("Video by ");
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
      actions.append(anchor("Link to this video", "#" + fragment, "textlink"));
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
