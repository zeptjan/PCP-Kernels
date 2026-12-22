# Contributors and AI assistance

## Author and research direction

**zeptjan** chose the questions, ran graph experiments and local model tests, compared proposed answers and identified the importance of checking the closing turn of a two-colour cycle.

## AI assistance

| Tool | Contribution | Where to check |
|---|---|---|
| Qwen | Supplied two valid assignments of chain lengths for Stage 4. In Stage 5 it proposed the parity and XOR reasoning behind the two-colour argument. | [Stage 4 comparison](Paper/stage4.tex) and [formal checks of both assignments](Lean/Size.lean) |
| ChatGPT (Astra) | Checked Qwen’s proposals, corrected the vertex counts, found smaller constructions and proved optimality within the specified family. Repaired gaps in the two-colour proof, formalised the main results in Lean 4 and prepared verification scripts and drafts. | [Size bounds](Lean/Size.lean), [two-colour proofs](Lean/TwoColour.lean) and [verification scope](Paper/verification.tex) |
| GPT-OSS | Suggested investigating whether the earlier sufficient threshold of eleven could be lowered. | [Stage 4](Paper/stage4.tex) and [target bounds](Lean/Short.lean) |

“Astra” is zeptjan’s name for ChatGPT in this project. The table records assistance with the research. It does not imply that these tools have GitHub accounts, repository access or responsibility for publication.

## Verification and prior work

Lean checked the formal statements listed in the [audit](Evidence/axioms.txt). The [review](Review.md) distinguishes these from written arguments and supplementary experiments. The original seven-vertex counterexample is due to [Tyler B. Hughes](https://doi.org/10.5281/zenodo.25286118). The main paper credits the other mathematical sources on page 27.
