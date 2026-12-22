# Preprint review · Edition 1.3.2

This is a reproducibility and literature check, performed with AI assistance. It does not establish historical priority or constitute peer review.

## What to credit

| Claim | Evidence and scope |
|---|---|
| Failure of the conjecture | [Bai, Fujita and Zhang](https://arxiv.org/abs/1704.08455v1) posed Conjecture 1. [Tyler B. Hughes](https://doi.org/10.5281/zenodo.25286118) supplied the seven-vertex example, the forced sink and the remaining triangle. His [formalisation](https://github.com/mathdiscoveries/arxiv-1704-08455-digraph-pcp-kernel) also proves the disproof. |
| Minimum order and colour restrictions | Stage 1 rules out orders below seven. It gives an eight-vertex three-colour example and a ten-vertex three-colour example without opposite arcs. Stage 5 excludes two colours under the proper-cycle hypothesis. These are separate minima. The document makes no claim that eight is the smallest order for three colours, or that ten is the smallest order without opposite arcs. |
| Subdivision and prescribed lengths | A private sink already appears under another transition rule in [Benítez-Bobadilla, Galeana-Sánchez and Hernández-Cruz, Theorem 11 and Figure 6](https://doi.org/10.7151/dmgt.2459). Stages 2–4 specify the blocked equal-colour turn, the bijection, the family and its length constraints. The two size optimisations apply within the stated construction. |
| Two colours | The component existence result follows from earlier criteria after a reduction. See [Galeana-Sánchez and Montellano-Ballesteros, Theorems 2 and 3](https://doi.org/10.1016/j.disc.2017.01.008). Theorem 3 tests an auxiliary digraph on path classes. The comparisons with [the 2026 paper](https://doi.org/10.1016/j.tcs.2026.116247) concern the direct hypotheses on the specified family. |
| One arc, three counts | Bai, Fujita and Zhang select sinks in their proof of Theorem 5. The note uses this principle on a specific ten-vertex graph. Changing just the colour of 5 → 6 gives zero, one or two kernels without changing a directed cycle. Failure of the full partition test contradicts no existence theorem. The connected amplification uses bridges and independent choices across copies. |

Other checks included [H-kernels by walks in subdivision digraph](https://doi.org/10.22108/toc.2020.107875.1529) and [The kernel-subdivision number of a digraph](https://arxiv.org/abs/2312.16651). The former permits repeated vertices. The latter studies how many subdivisions suffice to obtain a kernel. Neither abstract gives the simple-path kernel bijection used here.

## Reproducibility

- A fresh Lean 4.26.0 build completed 26 jobs. The [audit](Evidence/axioms.txt) covers 69 named declarations, seven in SinkChoice. Only the audited lower-bound results PCP.small_has_kernel and PCP.minimum_seven require compiler trust for native computation.
- All six regenerated LRAT certificates matched the supplied files byte for byte. The regenerated variable and clause counts match page 4. See the [build record](Evidence/lean-build.txt).
- All [Python checks](Evidence/python-checks.txt) passed. A [second implementation](Checks/exit_audit.py) tracks the visited set and last colour, tests all 82,944 assignment/subset pairs without using sink reduction, and checks all five cycles including their closing turns. The numbers of colourings with zero, one or two kernels are 1, 79 and 1 respectively.
- Both PDFs rebuilt from source. The 27-page paper and four-page note distinguish Lean results from written arguments. In particular the 81-case classification, planar drawings and product argument are outside the formal proof of the three individual cases. The full formal scope is on page 26 and page 4 of the note.

## Literature limits

The final pass used OpenAlex citation searches for the original conjecture and the two path-partition papers, Crossref, DataCite, arXiv and public GitHub results. Search terms included PCP-kernel, properly colored and properly coloured paths, subdivision, sink selection, recolouring, counterexample and the names of the original authors. Related results can use different terminology. Indexing may lag behind new preprints.

No further direct match for the minimum-order proof, the full subdivision family or the one-arc classification was identified in the material checked. The 2017 article was available in full. Only the public abstract of the [2015 paper](https://doi.org/10.1007/s00373-014-1499-9) and the two-class theorem restated in 2017 were available. Some other comparisons were limited to abstracts or records. The larger questions on pages 23–25 are research directions, with no claim of an exhaustive status check.
