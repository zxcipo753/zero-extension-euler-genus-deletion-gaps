# Tight integrality gaps for 0-Extension under Euler genus and planarizing vertex deletion budgets

Qian Peng and Peiwei Wu · December 28, 2026

Correspondence to Qian Peng at [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

## Result

With exactly $k \ge 2$ terminals, the worst-case integrality gaps of the earthmover and metric relaxations are both

$$
\Theta\!\left(1+\frac{\log(2+m)}{\log(2+\log(2+m))}\right).
$$

| Upper budget | Parameter |
| --- | --- |
| Euler genus at most $g$ | $m=\min\{k,g\}$ |
| At most $p$ vertex deletions to planarity | $m=\min\{k,p\}$ |
| Several budgets together | Minimum of $k$ and all imposed budgets |

Each budget may constrain the input cost graph, a graph whose shortest-path distances on the marked vertices realize the terminal metric, or both. A realizing graph may have additional vertices. The statement includes zero budgets. The exact dependence on a growing excluded clique $K_r$ for general minor-free graphs remains open. The result concerns worst-case gaps and makes no claim of LP separation or approximation hardness.

## Reading the proof

Theorem 1.1 states the full quantifiers. Sections 2–4 prove the rounding bound, including the case where input points have no location in the terminal host. Section 5 fits one sparse example to all the budgets and pads it to exactly $k$ terminals. Sections 6–8 supply the construction and stopped descent. Section 9 explains the scope of the result. Appendix A proves the planar partition estimate.

The lower-bound construction comes from Q. Peng and P. Wu, [A tight Ω(log k / log log k) integrality gap for the earthmover and metric relaxations of 0-Extension](https://doi.org/10.5281/zenodo.25696551), Zenodo, December 28, 2026 ([v1.0.1](https://doi.org/10.5281/zenodo.25697969)). The present manuscript includes the proof and all references in one LaTeX file.

## Lean 4 companion

The [Zenodo record](https://doi.org/10.5281/zenodo.25698902) includes `ZeroExt-Lean4-verified.tar`. Extract it into an empty directory. Start with `SCOPE.md` for the finite probability and ribbon graph models, then read `README.md` for the toolchain and replay instructions. The main declaration is `ZeroExt.thm_main`. The archive has its own checksum manifest.

## Reproduction

From the directory containing this file, run the following commands to build the preprint and run the finite checks.

```sh
tectonic main.tex
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

Tectonic may download standard LaTeX packages on the first build. The bibliography is part of `main.tex`. The verification script uses only the Python 3 standard library and runs offline with assertions enabled. It was tested with Python 3.9.6. From the parent of the release directory, the equivalent verification command is

```sh
OMP_NUM_THREADS=1 python3 -IB -W error deliverable/verify.py
```

A successful run exits with status 0 and ends with `All exact finite checks passed. Asymptotic arguments are analytic.`

## What the script checks

- Rounding tests integrate the split bound for the first eligible terminal in the union of two lists. They also exercise shared success thresholds for points outside a line host.
- Surface tests trace boundary circles of signed rotations, choose a shortest-path tree and a disjoint dual tree, prune the retained paths and compute the Euler characteristic of the remaining components. Separate grid and path tests bound the integrated potential change in the planar partition proof.
- Lift tests check forced permutations, matching couplings, greedy forests, expansion and scalar variation. Three successive small lifts compare forward edge weights with conditional costs computed from the bottom up.
- Further checks cover spread tails, stopping probabilities, integer ceilings, envelope jumps and budget floors. The leaf-retraction test uses a denominator-six grid of laws on five marks. It does not optimize over all probability laws.

All tests use integers or exact rational arithmetic. The small lifts test identities. The manuscript proves existence for large parameters and the bounds uniform in the number of levels. No computational test substitutes for those arguments.

## Citation

`CITATION.cff` gives the preferred preprint citation and repository link. The accompanying `.zenodo.json` describes the preprint for deposit.
