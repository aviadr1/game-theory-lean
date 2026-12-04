import { enableFilmPlayer } from "./films.mjs";

for (const watch of document.querySelectorAll(".film-collection .film-watch")) {
  const title = watch.querySelector(".film-title").textContent;
  enableFilmPlayer(watch, { title, url: watch.href, youtube_id: watch.dataset.youtubeId });
  const image = watch.querySelector("img");
  const useArt = () => {
    if (image.getAttribute("src") !== image.dataset.fallback) image.src = image.dataset.fallback;
  };
  image.addEventListener("error", useArt, { once: true });
  if (image.complete && !image.naturalWidth) useArt();
}
