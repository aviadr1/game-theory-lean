# Publishing reusable research results

Give a mathematical result its own catalog ID when another contributor could reasonably use it as a premise, supply an independent proof, or improve its proof on its own. Use a mathematical topic for the first part of the ID when the theorem applies across games. A paper can present many results, and two papers can cite the same result.

## Where does a theorem go?

| Contribution | Home | What a reader can do |
| --- | --- | --- |
| A conjecture or a theorem worth proving independently | `catalog/<Topic>/<Name>.toml` and its frozen `Problems` or `MathlibProblems` module | Find the precise claim, cite its challenge page, or submit a proof or disproof. |
| A proof of that claim | The matching `Solutions` or `MathlibSolutions` module | Import the audited theorem and submit a `[golf] <Topic>/<Name>` PR against the same target. |
| A definition shared by several statements | A stable definition module imported by the statements. Reuse an existing model or a Mathlib definition when it fits. A definition intrinsic to one result can live beside its statement. | Express theorems about the same mathematical object without conversion lemmas for duplicate definitions. |
| An internal step in one argument | A private lemma in its solution | Read and improve the argument in the solution PR. Give the step a separate ID when it acquires a mathematical use of its own. |
| A manuscript, proof sketch, experiment, or worked example | A guide or manuscript linking to the relevant catalog IDs | Read the narrative, see which steps have Lean proofs, and find the next open statement. A manuscript companion can import those proofs. |

Use the [existing core and Mathlib tracks](../CONTRIBUTING.md#optional-mathlib-proofs). A math-only challenge uses `math_only = true` and needs no playable room. The catalog entry carries its explanation, references, status and attribution. The site build gives each catalog ID a page at `c/<Topic>/<Name>/`, an agent brief, and a record in the JSON API. Preserve the ID when a new paper uses the theorem.

## How do two proofs compose?

The public interface for a proved challenge consists of its frozen `statement` and the matching audited `proof`. A downstream solution imports the upstream solution module and uses its theorem directly. With module-system Lean files, expose the statement and proof to importers. A paper retrieving a result through this interface needs no copy of its proof.

For example, consider two prospective results from the interval-urn argument.

| ID used in the design experiment | Mathematical claim |
| --- | --- |
| `FiniteOrder/WeightedTest` | Ordered two-by-two mass inequalities compare the unnormalized expectations of every increasing test. The statement allows zero cells. |
| `FiniteOrder/CovarianceFromMinors` | Reverse two-by-two minors of a finite table imply the cross-multiplied covariance inequality for increasing row and column tests. |

The second solution can import `MathlibSolutions.FiniteOrder.WeightedTest` and apply `MathlibSolutions.FiniteOrder.WeightedTest.proof` twice, once within rows and once across rows. The second **statement** only describes the inequality on the table. A future author can replace the argument entirely while every existing consumer continues to import the same theorem. Disproofs similarly export the audited `disproof`, whose type is the negation of the frozen claim.

Choose a stable, plain-language mathematical name when defining the claim. Keep scaffolding private. If a useful helper becomes a separate result, give it one canonical proof and make the original solution import it. Review changes to definitions used by frozen statements for changes in meaning, even when the statement file itself has an empty diff.

## What counts as a solved research challenge?

An implication is a legitimate result. State its hypotheses in the page title or explanation and in the frozen proposition. In the urn program, “tilted count negative association implies interval-report CNA” and “independent interval reports are CNA” are distinct claims. The first can have a checked proof while the second remains open in the formalization. A cited published theorem or a manuscript proof can explain the missing step. Only a kernel-accepted proof of the second frozen proposition settles its catalog entry.

Use the existing proposal, formalization, solution, and golf workflow. Credit the people and AI assistance attached to the actual contribution. A paper's authorship and a Lean proof's solver credit can differ. A golf PR preserves the frozen statement and public theorem, describes the improvement, and rebuilds the consumers of the changed proof. The repository already records golf through PR history. Cite an existing result from additional papers under its original ID, so that one proof earns one solve.

## How should the CMS show a program?

Start a program with a guide that links its open targets, proved reductions and paper. This works with today's catalog. An author can choose a useful reading order even when the final proof is missing.

Published theorem pages and agent briefs link to the catalog results a proof **Uses** and those it is **Used by**. The JSON challenge and solved-result records expose these as arrays of IDs named `uses` and `used_by`. A proof used twice contributes one edge. The extractor reads Lean proof terms, follows private helpers and stops at the next cataloged proof or disproof. Planned steps and paper references belong in the guide.

Run `python3 scripts/build_site.py site --with-dependencies` to reproduce the published index. Pages builds the proof modules at the same revision as the site. Core-only catalogs use the standard project. A lightweight site preview without the flag omits dependency metadata. CI also rebuilds optional consumers on core proof changes.

Register theory prefixes and program reading orders in [the program directory](research/programs.toml). The site gives games and theory topics separate shelf counts. Each result keeps its original ID, status and credit. Theory contributions earn the usual points and general achievements. Game Hopper, Hat Trick and Board Cleared count game prefixes.

Each program has a stable lowercase slug, title, description and ordered list of existing catalog IDs. Its optional `guide` is a Markdown path under `docs/`. A result may appear in several programs. The [program index](https://aviadr1.github.io/game-theory-lean/programs/) shows the current catalog status alongside each linked result. Challenge pages and agent briefs link back to their programs. The JSON endpoints are `api/programs.json` and `api/theories.json`.

## Pilot and review

In an isolated checkout, both example results appeared in the challenge pages, agent briefs, and solved-results API. Both proofs passed the frozen-statement audit. A one-file golf of the first proof passed the scope checker and kernel replay with the downstream proof unchanged. Reading the downstream theorem’s elaborated proof term recovered exactly one direct catalog proof dependency, `MathlibSolutions.FiniteOrder.WeightedTest.proof`, despite its two uses. The example IDs are illustrative.

For the first public pilot, publish the upstream statement and solution, then the downstream statement and solution. Verify that a contributor can navigate to either proof, import the upstream result, and golf it while the downstream theorem still checks. A shared optional definitions library becomes worthwhile when real statements need a common model that has no suitable home. The pilot itself requires only the two existing module tracks and the catalog.
