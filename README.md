# Tight integrality gaps for 0-Extension under Euler genus and planarizing vertex deletion budgets

Qian Peng and Peiwei Wu · December 28, 2026; expanded December 30, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Zenodo record](https://doi.org/10.5281/zenodo.25698902) · [Repository](https://github.com/zxcipo753/zero-extension-euler-genus-deletion-gaps)

## The two graphs and the two relaxations

For exactly $k\ge2$ terminals, the earthmover and metric relaxations have worst-case integrality gaps of order

$$
F(m)=1+\frac{\log_2(2+m)}{\log_2(2+\log_2(2+m))}.
$$

| Restriction | Structural parameter |
| --- | --- |
| Euler genus at most $g$ | $g$ |
| Deleting at most $p$ vertices leaves a planar graph | $p$ |
| Deleting at most $p$ vertices leaves components each of Euler genus at most $g$ | $p+g$ |
| After at most $p$ deletions, a tree decomposition of fixed adhesion has torsos of Euler genus at most $g$ | $p+g$ |

Take $m$ to be the minimum of $k$ and all imposed structural parameters. The first two rows are Theorem 1.1. The last two rows are Theorems 5.2 and 5.3. Adhesion bounds the size of each intersection between neighboring bags. Completing these intersections to cliques gives the torsos. The constants in the last row may depend on the adhesion bound. The conclusion persists if each torso can delete a further $p$ vertices. With separate global and local allowances use their maximum as $p$. Each requirement may apply to the cost graph, to a host realizing terminal distances by shortest paths, or to both. A single host with additional vertices allowed must meet all host requirements. Zero budgets are allowed. One instance gives both lower bounds, and the pointwise upper bound includes zero metric optimum.

Proposition 9.1 also bounds the aspect ratio of the terminal metric by $R\ge1$. The two orders become $\min\{F(m),\sqrt R\}$ for earthmover and $\min\{F(m),R\}$ for the metric relaxation. The paper makes no running-time or hardness claim.

## Reading the proof

Sections 2–4 count local choices near shortest paths and handle input points with no location in the host. Section 5 fits a single lower example to all budgets, then transfers a pointwise rounding guarantee to components left by deletion. Successive annular cuts bring each group close to one bag, independently of the depth of the tree decomposition. Sections 6–8 give the lift construction and stopped descent. Section 9 discusses aspect ratio and the limits of the structural hypotheses under clique-minor exclusion. Appendix A gives the planar partition estimate.

The lift, stopped descent, partition arguments and aspect-ratio construction build on Sections 2–10 of Peng and Wu, [A tight Ω(log k / log log k) integrality gap for the earthmover and metric relaxations of 0-Extension](https://doi.org/10.5281/zenodo.25711445).

## Lean 4 companion

Extract `ZeroExt-Lean4-verified.tar` into an empty directory. Its scope is **Scoped-E2E for Theorem 1.1**. In the finite signed ribbon graph model, `ZeroExt.thm_main` proves the gap inequalities and pointwise bound without any additional theorem hypothesis. `ZeroExt.thm_main_lower_witness` supplies a common instance and host. The construction uses finite laws, including a length-weighted grid of shift midpoints and a finite host trial scheme.

The topological equivalence with closed surfaces, the continuous-shift expectation in Lemma 2.1 and the literal displays (11) and (21) are outside that scope. Theorems 5.2 and 5.3, Proposition 9.1, some strengthened intermediate estimates and both binary-tree examples are proved on paper. See `SCOPE.md` in the archive for the correspondence and the enclosed `README.md` for replay instructions. The historical kernel logs cover the archived Lean sources and export.

## Reproduction

The bibliography is included in `main.tex`. From this directory, the usual build and finite checks are

```sh
tectonic main.tex
python3 -B -W error verify.py
```

The standard-library script runs offline with assertions enabled. It uses exact integer or rational arithmetic to check finite examples of band rounding, off-host trials, signed embeddings, planar potential estimates, permutation forcing, lift couplings, scalar variation, spread tails, stopping and padding. The leaf-law grid has denominator six. The three-lift test checks conditional costs on a small tower. These examples do not certify asymptotic existence, the residual transfer, the bounded-adhesion argument or the aspect-ratio conclusion.

`CITATION.cff` gives the preferred preprint citation. The companion has its own checksum manifest.
