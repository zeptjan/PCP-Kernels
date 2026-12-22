# Kernels by properly coloured paths

By **zeptjan**

**Research edition 1.3.3 · Stages 1–5 · Draft for independent review**

## Licensing

Copyright © 2026 zeptjan. Each licence applies to the original material specified below.

- The Lean proofs, Python checks and supporting code in [Lean](Lean/) and [Checks](Checks/) are available under the [MIT License](LICENSE-MIT). Keep the copyright and permission notices when sharing copies or substantial portions of the software.
- The [main paper](Kernels.pdf), [companion note](SinkChoice.pdf), original diagrams and their [LaTeX sources](Paper/) are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([full text](LICENSE-CC-BY-4.0)). Credit **zeptjan**, link to the licence and indicate any changes. Retain the supplied notices and a link to the source where reasonably practicable.

Third-party material remains subject to its own terms.

## Contributors and AI assistance

**zeptjan** directed the project, ran experiments and tested the proposed arguments. **Qwen** supplied two working constructions for Stage 4 and contributed to the two-colour argument in Stage 5. **ChatGPT (Astra)** corrected the counts, found smaller constructions, repaired gaps in the proofs and formalised the main results in Lean 4. **GPT-OSS** suggested revisiting the earlier bound of eleven.

[Full contribution record](CONTRIBUTORS.md) · [Lean verification](Evidence/axioms.txt)

## Papers

**Companion note** · [One arc, three kernel counts](SinkChoice.pdf) combines the ten-vertex example, the subdivision theorem and the 2017 path-partition criterion. Changing the colour of arc 56 alone gives zero, one or two PCP-kernels. All five directed cycles keep the same colours. Selecting forced sinks before applying the criterion certifies both positive cases.

[SinkChoice.lean](Lean/SinkChoice.lean) proves sink reduction, the obstruction in terms of endpoint relations, the three kernel classifications, their extension to admissible expansions and the even-length family. Its ClassTest is a necessary condition for the full-family hypothesis of the published theorem. The deduction from the definition of a path partition is written. [Sink choice checks](Checks/sink_choice.py) independently enumerate the 81 exit assignments and sample expansions and products. The 81-assignment result, the geometry and the connected product result are given as written proofs. No historical novelty claim is made.

[**Final checks in 1.3**](Review.md) · The main paper now identifies Hughes in the abstract and counts the companion declarations on p. 26. The note distinguishes the original sink from the new private sinks and cites earlier uses of sink selection. A second [enumeration](Checks/exit_audit.py) uses visited subsets and last colours to check the entire table without importing the other graph code. The mathematical claims and Lean sources are unchanged from 1.2.

Read [Kernels.pdf](Kernels.pdf) for the proofs, diagrams and references. The complete Lean project is in [Lean](Lean) with [AllStages.lean](Lean/AllStages.lean) as its entry point. Page 26 maps the paper to the formal statements. The stage numbers describe the order of the arguments.

A path must change colour at every turn without repeating vertices. A kernel is an independent set that every outside vertex can reach using such a path. The question is what can force a kernel to exist.

## Five stages

| Stage | Pages | Result | Lean sources |
|---|---|---|---|
| 1 | 2–4 | Minimum order seven under the proper-cycle hypothesis. Three colours suffice at order eight. Order ten also avoids directed two-cycles. | [Results](Lean/Results.lean), [CorePCP](Lean/CorePCP.lean), [Meaning](Lean/Meaning.lean), [Encode](Lean/Encode.lean), [Sound](Lean/Sound.lean), [Symmetry](Lean/Symmetry.lean), [Certificates](Lean/Certificates.lean) |
| 2 | 5–8 | Uniform subdivisions preserve kernels and give bipartite counterexamples of unbounded directed girth. | [Stretch](Lean/Stretch.lean), [Cycles](Lean/Cycles.lean), [Family](Lean/Family.lean), [OtherRule](Lean/OtherRule.lean) |
| 3 | 9–10 | Independent lengths, kernel bijection, cycle sums and parity constraints. The parameter m is the length minus one. | [Variable](Lean/Variable.lean), [ChainParity](Lean/ChainParity.lean), [Applications](Lean/Applications.lean) |
| 4 | 11–14 | Exact target ranges and minimum sizes for two ordered lists on the specified ten-vertex graph. | [Five](Lean/Five.lean), [Short](Lean/Short.lean), [Size](Lean/Size.lean) |
| 5 | 15–22 | Even directed cycles and at most two internal colours per strongly connected component guarantee a kernel. Three colours can fail even when every cycle is properly coloured. | [Selection](Lean/Selection.lean), [Parity](Lean/Parity.lean), [TwoColour](Lean/TwoColour.lean), [Comparison](Lean/Comparison.lean), [PiReduction](Lean/PiReduction.lean) |

## What changed in edition 1.1

**Stage 5 is an application of earlier criteria.** Pages 21–22 give two deductions from the results of Galeana-Sánchez and Montellano-Ballesteros. The [2017 article](https://doi.org/10.1016/j.disc.2017.01.008) restates the [2015 paper](https://doi.org/10.1007/s00373-014-1499-9)'s two-class theorem on p. 985. Only the public abstract and that restatement were available for the 2015 paper. No matching result for Stages 1–4 was identified in the 2017 paper. This comparison cannot establish priority.

The added Lean file proves the two-class reduction for eligible endpoints inside a component, that every resulting kernel lifts, and local existence via Selection.two. The path interpretation and alternative global use of Theorem 3 are written. Page 24 also distinguishes the tournament corollary in the 2017 paper from the general conjecture.

## Larger problems

Pages 23–25 give three research directions with a precise partial result and a remaining gap in each case. [Applications](Lean/Applications.lean) contains the following results.

- **Universal colourings.** The theorem `separates` proves that the same bipartite digraphs of arbitrarily large directed girth can succeed for all two-colourings and fail for a particular three-colouring. A structural classification remains beyond this work.
- **Sands–Sauer–Woodrow.** The relation lemma `two_pieces` gives a common target with at most one colour change in a nonempty three-colour tournament. The conjectured bound is zero when there is no rainbow directed triangle. The tournament interpretation is written.
- **Panchromatic patterns.** The lemma `red_required` forces red on a detour bridging incoming blue to outgoing green under the F1 rule. The written shortest-walk argument gives a necessary cycle and a length bound. The general question is Problem 17 of the published paper cited as [6].

None of the three general problems is claimed solved here. The bibliography gives sources for the questions. The literature comparison is limited to the sources consulted. It does not establish priority.

## Reproduce the proofs

Install [Lean and Lake](https://lean-lang.org/install/) if needed. The toolchain file pins Lean 4.26.0. With elan, the first use may download that toolchain. The project needs no Mathlib or other external Lake package. From this folder run

```sh
cd Lean
lake build
lake env lean Verify.lean
cd ..
```

The [axiom report](Evidence/axioms.txt) covers 69 named declarations. The supplied [build log](Evidence/lean-build.txt) records a Linux build and the axioms reported by Lean. The first six Boolean formulas are accompanied by complete LRAT certificates in [Lean/proofs](Lean/proofs). Lean checks that the numbering is reversible and the certificates prove unsatisfiability. For Stage 1 these computations use `native_decide`, so the compiler is in the trust base. The solver is not assumed sound. The other main results report at most standard Lean axioms. There are no unfinished Lean proofs.

Optional certificate regeneration uses a POSIX shell, cmp and the bundled CaDiCaL executable on the tested Linux toolchain. From the Lean directory run `sh regenerate.sh`. It builds, runs [Dump.lean](Lean/Dump.lean), writes formulas and certificates in a new temporary folder and compares all six files byte for byte. The ordinary build only needs the included certificates.

## Supplementary checks

From the project root, with Python 3.10 or newer, run

```sh
python3 -B Checks/run_all.py
```

On Windows the equivalent command is `py -3 -B Checks/run_all.py`. No third-party Python packages are needed. The [check log](Evidence/python-checks.txt) includes the graph witnesses, exact drawing check, parity tests, size tests, separate simple-path search and partition enumerations. [two_colour.py](Checks/two_colour.py) implements the global two-colour algorithm. Its input consists of a vertex count and a list of triples giving source, destination and colour.

The geometric and sparsity arguments, the spanning-forest form of the parity test, complexity estimates and parts of the literature comparison are written proofs. The Python tests provide additional finite checks. The Lean theorem statements determine the precise scope of formal verification.

## Rebuild the paper

Use a TeX Live installation with pdfLaTeX, TikZ, Latin Modern, microtype, booktabs, fancyhdr and hyperref. Run twice from the Paper directory for page references.

```sh
cd Paper
pdflatex -halt-on-error Kernels.tex
pdflatex -halt-on-error Kernels.tex
```

For the companion, repeat the two commands with SinkChoice.tex in place of Kernels.tex. The rebuilt PDF is in Paper. The supplied PDF is at the archive root. To check the unmodified distribution on Linux, use `sha256sum -c SHA256SUMS` at the root.

## Credit and review status

The original seven-vertex example is credited to Hughes. The private-sink method has a published predecessor under a different transition rule in Benítez-Bobadilla, Galeana-Sánchez and Hernández-Cruz, Theorem 11 and Figure 6. The selection argument builds on classical work by Sands, Sauer and Woodrow. See page 27 for references and AI assistance. This draft carries no claim of peer review or publication priority.
