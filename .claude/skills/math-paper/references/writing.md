# Writing a result paper

This is about the order and shape of the text. It is distilled from the standard advice
(Halmos, *How to write mathematics*; Knuth, Larrabee and Roberts, *Mathematical
Writing*; Higham, *Handbook of Writing for the Mathematical Sciences*; Poonen,
*Practical suggestions for mathematical writing*; Tao's notes *On writing*) and from
what referees in probability and combinatorics ask for.

## Contents

1. Who is reading
2. Title, abstract, first page
3. The introduction
4. The body: sections, statements, proofs
5. Figures and examples
6. Honesty about what is new
7. The end of the paper
8. Sentence-level habits

## 1. Who is reading

Write for a graduate student in the neighbouring subfield: someone who knows what
negative association or a log-concave sequence is in general, and has not read the three
papers you are building on. That reader decides on page 1 whether to continue, reads
the introduction in full, skims statements, and reads a proof only when they need it or
doubt it. A referee is the same reader with a duty to doubt.

Consequences:

- The introduction must stand alone. Someone who reads only it should know the result,
  why it was open, and the idea that settles it.
- Every statement must be readable without the paragraphs before it: say what the
  symbols are, or point to the numbered place where they are fixed.
- Every proof must say where it is going before it goes there.

## 2. Title, abstract, first page

- **Title**: names the result or the object, not the method. "Conditional negative
  association for interval urn measures" is better than "On a question of X".
- **Abstract**: one paragraph, at most 150 words, no citations, almost no symbols. Four
  moves: the object, the question, the answer, the new idea. Stop there. A list of
  secondary results belongs in the introduction.
- **First page**: the reader should meet the main object in plain words, and ideally a
  picture of it, before meeting notation.

## 3. The introduction

The order that works for a paper whose point is one theorem:

1. **The object and the question**, in two or three paragraphs, with a figure.
2. **The main theorem**, stated by the end of page 2. If it needs heavy notation, state
   a special case first ("in particular, ...") and the general form after.
3. **What was known**, precisely: which cases, by whom, with theorem numbers, and where
   the earlier method stops. Credit generously. If an ingredient of your proof is
   already in the literature, say so here and not in a footnote on page 14.
4. **What is new**, in one paragraph that a referee could quote in their report.
5. **Idea of the proof**: half a page to a page, with the one or two inequalities or
   constructions that carry it, and a small worked case if one exists. This is the
   passage most readers will remember.
6. **Further results and consequences**, each with one sentence of motivation.
7. **Organization**: three or four sentences. A diagram of which result implies which
   helps if the logic is not linear.

Keep the introduction under a fifth of the paper. Subsection headings inside it are
fine and help.

## 4. The body

**Sections.** Open each with two or three sentences: what is proved here, by what
route, and what the reader may skip. End a long section by saying what has been
established.

**Statements.** One statement, one idea. Hypotheses first, in the order they are used.
Do not prove things inside statements. Name the important ones ("Theorem 1.4 (two-urn
inequality)") so that later text can refer to them in words.

**Lemmas.** A lemma earns its place if it is used twice, or if pulling it out makes a
proof's structure visible. Place it just before its first use, with a sentence saying
what it is for.

**Proofs.**

- Begin with the plan: "We pin the bits one at a time; the two cases are handled in
  Steps 2 and 3."
- Break any proof longer than a page into labelled steps or claims, each opening with
  what it achieves. `\step{...}` in the preamble does this.
- One displayed chain of relations per idea, with the reason for each line beside it or
  in the sentence after ("by (2.3)", "since `$w$` is log-concave").
- Say when an argument is routine and why, and give the one line that makes it so.
  "Clearly" and "it is easy to see" are where gaps hide.
- State degenerate cases (zero mass, empty sets, `$m=0$`) once, where they are handled,
  and not in every line.
- End with the statement being proved in sight: "This is (4.3), and the proof is
  complete."

**Notation.** Fix it once, in one place that later sections can point to. One letter,
one meaning, for the whole paper. Prefer words to symbols when the symbol would be used
fewer than three times. Do not reuse `$k$` as a summation index two lines after it was
a fixed parameter.

## 5. Figures and examples

A figure is worth it when the object is a configuration: balls in urns, a graph, a
lattice path, a partition of an interval, a diagram of implications. Draw:

- the model, in the introduction;
- each construction a proof turns on (an encoding, a coupling, a splicing);
- the structure of the argument, if several results feed one another.

Make figures with TikZ in the document's own fonts, with two or three colours at most
and one accent for the thing to look at. The caption says what the reader should see,
in full sentences, and can be read without the text.

A worked example with small numbers, placed right after a definition or before a hard
proof, often does more than a paragraph of explanation. Give the smallest case where
the phenomenon is visible.

## 6. Honesty about what is new

- Separate plainly: what is quoted, what is a routine extension, what is new.
- State the limits of the result: a counterexample to the natural stronger statement
  belongs in the paper, and so does "we do not know whether ...".
- If the result or its proof has been formally verified, say so in one short
  paragraph of the introduction, as a positive fact: what is formalized, in which
  system, and that the proofs in the paper are complete without it. Put the precise
  formal statements and the dictionary from numbered statements to declarations in an
  appendix.
- Do not print a list of exceptions ("Theorem 1.9 is formalized only in part,
  Corollaries 8.4 and 8.5 are not formalized"). A reader takes it to mean that those
  results are less certain than the others, which is not what a missing formalization
  says. Either formalize the statement, so that the paragraph can say "every theorem,
  proposition and corollary", or describe the scope once, plainly, in the appendix.
  When the paper and the formal development are being written together, formalizing
  the remaining statements is usually less work than explaining why they are missing.
- The dictionary must have a row for every numbered result, and each row must name a
  declaration whose statement is the result, not an ingredient of it. Cite the commit
  of the repository that contains every declaration listed.
- If AI tools were used, say so where the venue asks, and let the authors write the
  sentence in which they take responsibility.

## 7. The end of the paper

Finish with a section called "Final remarks and open problems": a short subsection
for each comparison with neighbouring theories, each remark on the method, and each of
two to four precise questions, with a sentence on why the method here does not settle
it. This is the usual last section in combinatorics and discrete probability
(`field.md`), and readers look for it. Then acknowledgements and any statement on the
use of AI tools, then appendices, then references. Appendices hold what a reader may
want to check and need not read: long computations, tables, the formalization
dictionary.

Sharpness belongs to the results, not to the remarks: counterexamples showing that a
hypothesis cannot be dropped, and applications, go in their own section before the
final remarks.

## 8. Sentence-level habits

- Start sentences with words, not symbols.
- Separate two formulas with a word: "for `$i\le j$` and `$k\le l$`".
- "We" for the authors and reader together; present tense; active voice.
- Use "which" and "that" correctly, "if" in definitions (not "iff"), and "that is" in
  place of "i.e." in running text.
- Punctuate displays as part of the sentence they belong to.
- Do not stack hedges ("it seems that it may be possible"). Say what is known.
