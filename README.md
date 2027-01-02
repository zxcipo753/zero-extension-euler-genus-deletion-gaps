# Tight integrality gaps for 0-Extension under Euler genus and planarizing vertex deletion budgets

**Qian Peng, Peiwei Wu**

Corresponding author Qian Peng · <qianpeng@student.unimelb.edu.au> · [Preprint v1.0.1](https://doi.org/10.5281/zenodo.25704987) · [All versions](https://doi.org/10.5281/zenodo.25698902)

How much can a fractional assignment save when each vertex of a weighted graph must eventually choose a terminal? In 0-Extension, the cost graph specifies which pairs pay, while a metric on the terminals determines how much they pay. That metric may come from a planar road network even when the cost graph is dense.

## The budget theorem

Fix **exactly** $k \ge 2$ terminals. The cost graph and the graph realizing the terminal metric (the host) can each carry two bounds. One limits Euler genus. The other limits how many vertices may be removed to leave a planar graph. The four bounds are optional nonnegative integers and may differ. Let $m$ be the minimum of $k$ and all active bounds. With none active, $m=k$. An active zero bound gives $m=0$.

Write $I,E,P$ for the integral, earthmover and metric optima. Over the specified class, let $\operatorname{Gap}_E$ be the supremum of $I/E$ for $E>0$ and $\operatorname{Gap}_P$ the supremum of $I/P$ for $P>0$. In the signed ribbon-graph model, the formal version of Theorem 1.1 gives positive absolute constants $c_0,C_0$ such that

$$
c_0 F(m) \le \operatorname{Gap}_E \le \operatorname{Gap}_P \le C_0 F(m),
\qquad
F(x)=1+\frac{\log_2(2+x)}{\log_2(2+\log_2(2+x))}.
$$

The formal proof takes $C_0=112{,}000{,}000$. For each admissible pair it proves $I \le C_0 F(m)P$, even when $P=0$. The additive $1$ belongs to $F$ and there is no additive error in the cost bound. For every specification there is one instance and one host satisfying all active constraints with $P,E>0$ and $I/E \ge c_0 F(m)$. The conclusion does not require this pair to attain either supremum.

The [lower constant](ZeroExtChallenge.lean#L219) is $c_0=\min\{c_1/9,1/F(101U(q)+101)\}$, where $c_1$, $U$ and $q$ are `c1Const`, `envelopeU` and `qConst`. Both constants are fixed before choosing the budgets. The bounds hold unconditionally in this combinatorial model over the full range, including $k=2$ and zero budgets. They determine growth up to absolute factors and leave the optimal constants and equality of the two gaps undecided.

For researchers studying LP rounding and graph metrics, a bound in $k$ alone can be uninformative. For example, a fixed deletion budget on the host bounds both gaps even as $k$ grows and the cost graph remains unrestricted. Conversely, a large gap on unrestricted graphs need not survive a restriction on either graph. The sparse construction shows that the order $F(m)$ survives all four bounds together. The result makes no claim about running time, hardness or separation of the LPs. The sharp dependence on a growing excluded clique is outside the theorem. Novelty and priority are unassessed.

## What the definitions measure

* **Input.** A finite simple undirected graph has symmetric nonnegative weights that vanish off its edges. The structural restriction counts even edges of weight zero. Terminals inject into the vertices and have a genuine metric $D$. The common objective sums weights times distances over unordered edges, implemented as half of the ordered sum.
* **Integral value $I$.** An assignment fixes each terminal and pays the distance between the assigned labels.
* **Earthmover value $E$.** Each vertex receives a probability law on the terminal set. Terminals receive their own point masses. Edge distance is the infimum of expected $D$ over joint laws with the two prescribed marginals.
* **Metric value $P$.** A pseudometric on the input agrees with $D$ on terminal pairs. Distinct input vertices may have distance zero. Symmetry, the triangle inequality and the zero diagonal imply nonnegativity.
* **Host.** A finite simple graph with nonnegative symmetric lengths realizes $D$ by shortest walks between distinct, mutually reachable marks. Extra vertices are allowed. The zero convention for unreachable pairs in `graphDist` never supplies a mark distance. Even an input-only specification quantifies over a host. The complete graph on the terminals with lengths $D$ always supplies an unrestricted host by the triangle inequality.
* **Optima and gaps.** Where the manuscript writes minima, Lean uses infima. Rounding applies to every feasible pseudometric, so no LP attainment theorem is needed. The witness makes both ratio sets nonempty. The pointwise bound and [the order $0\le P\le E\le I$](ZeroExt/LP.lean#L691) imply that $P=0$ forces $E=I=0$. Thus the two positive-denominator conditions pick out the same pairs.

### Genus and planarity

[The Challenge](ZeroExtChallenge.lean) uses signed ribbon graphs. The darts at a vertex have one cyclic order, and each edge has a twist bit. Two involutions pair the sides of darts around corners and across bands. Their joint orbits count boundary components, with one additional face for each isolated vertex. A graph has genus at most $g$ when some such embedding on its own edge set has

$$
2c-|V|+|E|-f \le g,
$$

where $c$ counts connected components and $f$ counts faces. The [defect is nonnegative](ZeroExt/RibbonGraph.lean#L1705), so planarity requires an embedding of defect zero. A planarizing set of size at most $p$ leaves a planar induced subgraph on its complement. A deletion set may include terminals or marks. Deletion tests a graph property and leaves the optimization instance intact.

The paper minimizes $2-\chi$ over embeddings in connected closed surfaces, allowing both orientable and nonorientable surfaces. **Equivalence with this topological definition, including handle and crosscap descriptions, lies outside Lean.** No surface comparison is assumed as an axiom.

## Statements selected for comparison

[The configuration](comparator.json) selects these theorems in order. Each name has prefix `ZeroExt.` and links to its proof in [Budget.lean](ZeroExt/Budget.lean).

| Declaration | Content |
| --- | --- |
| [`thm_main`](ZeroExt/Budget.lean#L1133) | Positivity of both constants, the full gap chain (3) and the pointwise bound for all four optional constraints, including unequal bounds. |
| [`thm_main_eulerGenus`](ZeroExt/Budget.lean#L1181) | For $k\ge2$ and $g\ge0$, impose the same genus bound on the input, host, or both. At least one switch must be active. The chain holds with $m=\min(k,g)$. |
| [`thm_main_planarizingSet`](ZeroExt/Budget.lean#L1201) | For $k\ge2$ and $p\ge0$, activate at least one of the same switches for deletion to planarity. The chain holds with $m=\min(k,p)$. |
| [`thm_main_upper_pointwise`](ZeroExt/Budget.lean#L1023) | For every specification and every satisfying instance and host, $I\le C_0 F(m)P$, including $P=0$. |
| [`thm_main_lower_witness`](ZeroExt/Budget.lean#L1052) | For each specification there exists one pair meeting all constraints with $P>0$, $E>0$ and $c_0 F(m)\le I/E$. This formalizes the existence claim behind the construction in §5. |

## Reading the proof

1. [Rounding](ZeroExt/Rounding.lean#L167) groups points by distance to the terminals. In Lemma 2.1 a finite grid uses one midpoint per interval between shift breakpoints, weighted by interval length. If the conditional movement and same-band estimates have coefficient $B$, the resulting finite assignment law has expected pair distance at most $12B$ times the original distance. The continuous uniform shift formulation for arbitrary shift-dependent rules remains outside Lean. Lemma 2.2 uses a local count of eligible terminals. Taking all terminals yields [the library estimate](ZeroExt/Rounding.lean#L1050) $I\le432 F(k)P$.
2. After zero-length contractions, [the surface lemma](ZeroExt/Surface.lean#L1525) uses a shortest-path tree and a minimal edge set preserving the ribbon defect to obtain at most $2g$ planarizing geodesics per connected component. A deletion set gives singleton geodesics. For a connected planar graph with positive edge lengths, [Lemma A.1](ZeroExt/PlanarPartition.lean#L2129) bounds the probability of cutting a closed ball of radius $b\ge0$ by $24{,}000 b/D_*$ at diameter $D_*>0$. A recursive potential estimate serves the role of (21).
3. [Geodesic rounding](ZeroExt/GeodesicRounding.lean#L1721) treats the input and host separately. Input points need no location in the host. The far-host rule uses finitely many shared trials and accounts for a nearest-terminal fallback. If at most $\ell$ geodesics per component have a vertex union whose deletion leaves a planar graph, the bound is $56{,}000{,}000 F(\ell)$ times the feasible metric cost. Using $F(2g)\le2F(g)$ and then taking infima gives the uniform coefficient. The proof chooses the bound whose parameter realizes $m$.
4. [Uniform lifts](ZeroExt/UniformLift.lean#L2092) and [the hierarchy](ZeroExt/Hierarchy.lean) yield sparse graphs with expanding bundles. [Small partitions](ZeroExt/SmallPartitions.lean) and [bundle spread](ZeroExt/BundleSpread.lean) feed the [stopped descent](ZeroExt/Descent.lean#L3055). Sampling segment, matching and row tags implements (11), repeating end matchings uniformly. Neither (11) nor (21) is a standalone theorem asserting the literal probabilistic display.
5. For $m\ge101U(q)+101$, Lean takes $b=\lfloor m/101\rfloor$. This can be smaller than the manuscript’s choice in §5, but still gives $F(m)\le9 F(b)$. [Proposition 5.1](ZeroExt/Descent.lean#L3670) bounds each graph by $2b$ vertices and $101b$ edges before padding. Adding isolated input terminals and unit leaves in the host preserves $I$ and $E$ and keeps $P$ positive. Below the threshold, a unit path with one paying input edge gives $P=E=I=1$. The two families of copies of $K_5$ in §9 are library examples outside the five selections.

## Relation to earlier results

**Rounding.** [Fakcharoenphol, Harrelson, Rao and Talwar](https://dblp.org/rec/conf/soda/FakcharoenpholHRT03) gave an $O(\log k/\log\log k)$ approximation by rounding the metric LP. The budget proof adapts scale averaging and random terminal order. The vertices of a geodesic inside a ball of radius $R$ fit in a subpath of length at most $2R$. Spacing the candidate sites along these paths lets the analysis use a local count even when $k$ is large.

**Partitions.** [Abraham, Gavoille, Gupta, Neiman and Talwar](https://arxiv.org/abs/1311.3048v2) give $O(r)$ padding for graphs excluding a $K_r$ minor and a separate logarithmic padding bound for growing Euler genus. Appendix A adapts their skeleton method to the planar remainder. [Conroy and Filtser](https://arxiv.org/abs/2504.00278) obtain $O(\log r)$ padding for the general excluded-minor class. [Lee and Naor](https://doi.org/10.1007/s00222-004-0400-5) use random metric partitions for Lipschitz extension. These last two results provide context. The proof derives its own planar partition estimate.

**Lower bounds.** [Schwartz and Tur](https://arxiv.org/abs/2104.11670) obtained $\Omega((\log k)^{2/3})$ for the metric relaxation. [Chen and Zhu](https://arxiv.org/abs/2611.33928) obtained $\Omega_{\varepsilon}((\log k)^{1-\varepsilon})$ for the earthmover relaxation for each fixed $0<\varepsilon<1$ and arbitrarily large $k$. In [their general-gap paper, v1.0.1](https://doi.org/10.5281/zenodo.25697969), Peng and Wu credit Schwartz and Tur for expander extensions and Chen and Zhu for partitions of small sets and measures on clouds of vertices. They let the lift height grow and control the accumulated loss by stopping at the first expensive edge. This gives $\Omega(\log k/\log\log k)$ for both relaxations for every sufficiently large $k$. The [budget paper](https://doi.org/10.5281/zenodo.25704987) adapts that construction to bound both graph sizes before padding.

The v1.0.1 general-gap companion makes its family comparison conditional on the existence of a family of models. This library proves the lift estimates and constructs the required instances. The [v1.1.1 general-gap paper](https://doi.org/10.5281/zenodo.25711445) also treats a bound on terminal aspect ratio. Its companion credits this genus and deletion work for its finite band and radius arguments. Neither companion is imported here. Aspect-ratio bounds are outside the selection. [The metadata](formalization.yaml) gives source locations and scope.

## Verification and credit

The 17 proof modules match the budget paper’s Lean archive byte for byte. [ZeroExtSolution.lean](ZeroExtSolution.lean) publicly imports [ZeroExt](ZeroExt.lean), which re-exports all 16 submodules. The standalone Challenge imports only Mathlib and supplies all definitions. Its five intentional `sorry` proofs are the comparison targets. The proof library and Solution have no admissions. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The archive’s non-module `Statements.lean` inventory driver is omitted.

The project pins Lean 4.35.0 and [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). The default targets are the proof library and Solution, both with strict warnings. The separately built Challenge suppresses warnings for its statement holes.

The supplied Colab run is attributed to commit `21ab321e2ee4c759211541e9b7c36e12108abfcf`. The log identifies both modules and all five exports but omits the commit hash. The strict build, Challenge build and `lake comparator --paranoid` exited successfully. Lean paranoid, lean4lean, NanoDa, con-leche, con-ron and Lean default all accepted. Both con-leche and con-ron reported 31,873 declarations with `--verified`. lean4lean counted 31,870. **The sandbox was disabled** with `--inadvisably-no-sandbox`, and Comparator explicitly warned that the run was untrustworthy. This is preliminary evidence for the cited commit. No protected Palomar verification or registration is claimed.

Qian Peng and Peiwei Wu developed the research direction and proof strategy and reviewed and revised the manuscript and formalization scope. Antigravity and Codex assisted with proof exploration, Lean formalization, verification scripts and drafting. Codex prepared the comparison files and metadata and reviewed the five statements against the manuscript, proof sources and archived evidence. No independent peer review is claimed.

The authors Qian Peng and Peiwei Wu expressly release the Lean 4 formalization in this repository (including the 17 proof modules from `ZeroExt-Lean4-verified.tar` as well as the added comparison files) under the [MIT License](LICENSE). The companion [Zenodo deposit](https://zenodo.org/records/25704987) remains under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
