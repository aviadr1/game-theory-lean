export const tables = [
  ["Contessa", "Duke", "Contessa", "Captain", "Ambassador", "Contessa"],
  ["Contessa", "Duke", "Contessa", "Captain", "Ambassador", "Duke"],
];

export function assessBlock(losses, guess) {
  const certain = losses.filter((role) => role === "Contessa").length === 3;
  const correct = (guess === "certain") === certain;
  return (
    (correct ? "Correct. " : "Count the face-up Contessas again. ") +
    (certain
      ? "All three copies are out. Challenge and their last influence is lost."
      : "A Contessa remains unseen. It could be in their hand or the court deck. The same visible cards allow both a truthful block and a bluff.")
  );
}

const consequences = {
  allow:
    "Yes. Lose either card to the assassination and keep the other. Even a bluff resolves if you let it through.",
  challenge:
    "A real Assassin can show their card. You lose one influence for the failed challenge and your other influence to the assassination.",
  block:
    "You hold Duke and Ambassador. If they challenge your false Contessa, you lose one influence for the bluff and the other to the unblocked assassination.",
};

if (typeof document !== "undefined") {
  const position = document.getElementById("coup-position");
  const feedback = document.getElementById("coup-ev");
  function draw() {
    document.getElementById("coup-evidence").textContent =
      "Face-up losses · " + tables[position.value].join(", ") + ".";
    feedback.textContent = "";
  }
  position.addEventListener("change", draw);
  draw();
  for (const button of document.querySelectorAll("[data-call]")) {
    button.addEventListener("click", () => {
      feedback.textContent = assessBlock(
        tables[position.value],
        button.dataset.call,
      );
    });
  }
  for (const button of document.querySelectorAll("[data-defense]")) {
    button.addEventListener("click", () => {
      document.getElementById("defense-out").textContent =
        consequences[button.dataset.defense];
    });
  }
}
