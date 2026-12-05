import { enableFilmPlayer } from "./films.mjs";

for (const watch of document.querySelectorAll(".film-collection .film-watch")) {
  const title = watch.querySelector(".film-title").textContent;
  const id = watch.dataset.youtubeId;
  enableFilmPlayer(watch, { title, url: watch.href, youtube_id: id });
  const image = watch.querySelector("img");
  if (!image) continue;
  const fallbacks = [
    ...(id
      ? [
          "https://i.ytimg.com/vi/" + id + "/sddefault.jpg",
          "https://i.ytimg.com/vi/" + id + "/hqdefault.jpg",
        ]
      : []),
    ...(image.dataset.fallback ? [image.dataset.fallback] : []),
  ];
  let step = 0;
  const next = () => {
    while (step < fallbacks.length && image.getAttribute("src") === fallbacks[step]) step += 1;
    if (step < fallbacks.length) {
      image.src = fallbacks[step++];
    } else {
      image.removeEventListener("error", next);
      image.removeEventListener("load", checkPlaceholder);
    }
  };
  const checkPlaceholder = () => {
    if (id && step === 0 && image.naturalWidth <= 120) next();
  };
  image.addEventListener("error", next);
  image.addEventListener("load", checkPlaceholder);
  if (image.complete && (!image.naturalWidth || (id && image.naturalWidth <= 120))) next();
}

const search = document.getElementById("dir-video-search");
if (search) {
  const collections = [...document.querySelectorAll(".film-collection")];
  search.addEventListener("input", () => {
    const q = search.value.trim().toLowerCase();
    for (const section of collections) {
      const heading = `${section.querySelector("h2")?.textContent || ""} ${section.querySelector("p")?.textContent || ""}`.toLowerCase();
      const cards = [...section.querySelectorAll(".film-card")];
      let visible = 0;
      for (const card of cards) {
        const hit = !q || heading.includes(q) || card.textContent.toLowerCase().includes(q);
        card.hidden = !hit;
        if (hit) visible += 1;
      }
      section.hidden = visible === 0;
    }
  });
}
