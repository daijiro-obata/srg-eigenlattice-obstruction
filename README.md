# SRG eigenlattice obstruction

Lean 4 / Mathlib formalization of a nonexistence criterion for strongly regular
graphs, instantiated for 37 parameter sets in Brouwer's table.

## Result

**No strongly regular graph exists with any of the 37 parameter sets listed below.**
Thirty-five of them are listed as open in Brouwer's parameter table; the two marked †
are known not to exist and are re-derived here independently.

The public statement uses Mathlib's own `SimpleGraph.IsSRGWith`:

```lean
theorem SRGObstruction.no_srg_mod4_table {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 154 51 8 21 ∧
    ¬ G.IsSRGWith 169 42 5 12 ∧
    ⋯
    ¬ G.IsSRGWith 1248 203 22 35
```

## Method

Let A be the adjacency matrix, k the degree, and θ an integer eigenvalue other
than k, with multiplicity n. Write θ′ for the other non-principal eigenvalue and
put

    c_θ = (θ − k)(θ − θ′),     Λ_θ = ker(A − θI) ∩ ℤ^v

with the standard inner product on ℤ^v.

1. **Λ_θ is an even lattice when θ is odd.** For x ∈ Λ_θ we have
   xᵀAx = θ‖x‖², and xᵀAx is even because A is symmetric with zero diagonal;
   since θ is odd, ‖x‖² is even.
2. **det Λ_θ is odd when c_θ is odd.** For a prime p ∤ c_θ, the integer matrix
   (A − kI)(A − θ′I) = c_θ E_θ makes the induced form on Λ_θ/pΛ_θ nondegenerate,
   so p ∤ det Λ_θ. Taking p = 2 gives the claim.
3. **det Λ_r · det Λ_s · v is a perfect square**, from the orthogonal stack
   [1 | B_r | B_s].

Suppose now that θ and c_θ are both odd, and that every prime p ≡ 3 (mod 4)
dividing c_θ fails to divide c_θ′. Then (2) and (3) determine the parity of
v_p(det Λ_θ) at each such p — it equals the parity of v_p(v) — so the classical
congruence

    even lattice, odd determinant  ⟹  det ≡ (−1)^{rank/2} (mod 4)

becomes a computable assertion about the parameters. When it fails, no such graph
exists.

The formalized general theorem is `branchD_core` in `src/SRG_Main.lean`; the three
hypotheses above appear there as `hrodd`, `hc₁odd` and `hp3`.

> **On the oddness of θ.** Evenness of Λ_θ also follows without assuming θ odd:
> for θ ≠ k the lattice lies in **1**^⊥, so ∑xᵢ = 0 and ‖x‖² = ∑xᵢ² ≡ ∑xᵢ = 0
> (mod 2). Lean already has the orthogonality (`col_sum_zero` in
> `src/SRG_Spectra.lean`), but `branchD_core` as committed takes the simpler route
> through `hrodd`, and dropping that hypothesis would change its signature and all
> 37 instantiations. Generalizing it is future work; all 37 sets below satisfy
> `hrodd` anyway.

The argument uses only integer matrix identities, mod p linear algebra and ℤ/4
arithmetic — no localization, no Gauss sums, no Milgram formula, no
classification of lattices.

## Relation to other nonexistence proofs

Three recent nonexistence results for single parameter sets:

| | parameter set | tool |
|---|---|---|
| Bondarenko, Prymak, Radchenko | (76, 30, 8, 14) | Euclidean representation over ℝ, a lower bound on the number of 4-cliques, plus structural reductions, low-dimensional projections and machine-assisted case analysis |
| Bondarenko, Mellit, Prymak, Radchenko, Viazovska | (460, 153, 32, 60) | the same representation and 4-clique bound, with positive semidefiniteness of two explicit Gram matrices |
| Akiyama | (266, 45, 0, 9) | an integral Gram lattice built from the second subconstituent at a fixed vertex, completed to an even unimodular lattice of rank 24 |

The first two work in a real Euclidean space: the graph is mapped to unit vectors
in ℝ^g and contradictions come from positivity constraints together with clique
counting. **No integral-lattice or discriminant arithmetic is involved.** The
third builds an integral lattice, but from the local incidence data at a fixed
vertex, and retains that data throughout.

The obstruction formalized here uses a different lattice and a different kind of
argument. `Λ_θ` still depends on A — the same parameter set may admit
non-isomorphic graphs with non-isometric eigenlattices — but the proof only uses
its **rank**, its **evenness**, and the **parity of the valuations of its
determinant**, and all three are forced by the parameters. No vertex is
distinguished, no subgraph is counted, and nothing beyond ℤ/4 arithmetic is needed
at the end.

## Soundness

- Matrix-level statements assume only `SRGLike`: symmetric, zero diagonal,
  A·1 = k·1, and A² = (λ−μ)A + (k−μ)I + μJ. **No 0/1 assumption**, so they are
  more general than the graph statements. The bridge to Mathlib's `IsSRGWith` is
  `isSRGWith_SRGLike` in `src/SRG_Bridge.lean`.
- `src/SRG_Sanity.lean` checks that the two entry predicates — `SRGLike` and
  Mathlib's `IsSRGWith` — are inhabited, so the modeling is not vacuous. (It is
  *not*, and could not be, a witness to the full hypothesis bundle of
  `branchD_core`: that bundle is exactly what is shown to be contradictory.)
- **(289, 54, 1, 12)** and **(154, 51, 8, 21)** are already known not to exist
  (Bondarenko–Radchenko, and the second Krein condition, respectively). They are
  re-derived here from the same criterion as the other 35.
- The criterion was applied to every row of Brouwer's table, including
  complements, in a separate enumeration outside this repository; it fired only on
  the 37 rows below, and on no parameter set of a graph known to exist. **That
  enumeration is not included here and cannot be reproduced from this repository
  alone.** What this repository establishes is the 37 statements themselves.

## Verification

```sh
lake exe cache get
lake build
sh scripts/gen_check_axioms.sh
```

The script collects every `no_srglike_*` and `no_srg_*` from `src/SRG_Instances.lean`
and `src/SRG_All.lean` — 75 theorems, including the aggregate `no_srg_mod4_table` —
and reports for each

    depends on axioms: [propext, Classical.choice, Quot.sound]

Since `no_srg_mod4_table` transitively depends on `branchD_core` and everything
below it, this also rules out hidden axioms in the auxiliary lemmas.

No `sorry`, no `admit`, no added `axiom`, no `native_decide`, no `unsafe`
(`grep -rn` over `src/`).

| | |
|---|---|
| Mathlib | `64fbe722961f672fe20c1b43539821feedd1f36d` |
| toolchain | `leanprover/lean4:v4.34.0-rc2` |

## Scope

`branchD_core` requires the chosen eigenvalue θ to be odd (`hrodd`, used for
evenness of Λ_θ — see the note above) and c_θ = (θ − k)(θ − θ′) to be odd
(`hc₁odd`, which is what guarantees that det Λ_θ is odd and puts the mod 4
congruence within reach). When c_r and c_s are both even this criterion no longer
certifies the required oddness, and a 2-adic treatment is needed instead; that is
not part of this repository.

## The 37 parameter sets

`θ` is the eigenvalue whose lattice is used, `c_θ = (θ−k)(θ−θ′)`,
`𝒮 = ∑ v_p(v)` over the primes p ≡ 3 (mod 4) dividing c_θ, and `n_θ` is the
multiplicity of θ. The contradiction is `𝒮 ≢ n_θ/2 (mod 2)`.

For eight sets the hypotheses hold for the complement rather than for the graph
itself; the "applied to" column gives the complementary parameters used. Both
rows of the table are ruled out in each case, since a graph exists iff its
complement does (`SimpleGraph.IsSRGWith.compl`).

| # | v | k | λ | μ | applied to | θ | c_θ | 𝒮 | n_θ/2 |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 154 | 51 | 8 | 21 † | (154, 102, 71, 60) | -3 | 3·5·7·17 | 1 | 66 |
| 2 | 169 | 42 | 5 | 12 | — | 3 | 3·13<sup>2</sup> | 0 | 63 |
| 3 | 169 | 70 | 27 | 30 | — | 5 | 5·13<sup>2</sup> | 0 | 49 |
| 4 | 209 | 52 | 15 | 12 | — | -5 | 3·13·19 | 1 | 66 |
| 5 | 235 | 52 | 9 | 12 | — | 5 | 13·47 | 1 | 70 |
| 6 | 289 | 54 | 1 | 12 † | — | 3 | 3·17<sup>2</sup> | 0 | 117 |
| 7 | 289 | 90 | 23 | 30 | — | 5 | 5·17<sup>2</sup> | 0 | 99 |
| 8 | 289 | 126 | 53 | 56 | — | 7 | 7·17<sup>2</sup> | 0 | 81 |
| 9 | 375 | 154 | 53 | 70 | — | -21 | 5<sup>4</sup>·7 | 0 | 33 |
| 10 | 375 | 170 | 85 | 70 | — | -5 | 5<sup>4</sup>·7 | 0 | 153 |
| 11 | 391 | 140 | 39 | 56 | — | -21 | 5<sup>2</sup>·7·23 | 1 | 34 |
| 12 | 430 | 39 | 8 | 3 | (430, 390, 353, 360) | 3 | 3<sup>2</sup>·13·43 | 1 | 150 |
| 13 | 441 | 190 | 89 | 76 | — | 19 | 3<sup>2</sup>·5<sup>2</sup>·19 | 2 | 49 |
| 14 | 494 | 85 | 12 | 15 | (494, 408, 337, 336) | 9 | 3·7·17·19 | 1 | 104 |
| 15 | 507 | 44 | 1 | 4 | — | 5 | 3·13<sup>2</sup> | 1 | 154 |
| 16 | 616 | 205 | 90 | 57 | (616, 410, 261, 296) | 3 | 11·37·41 | 1 | 280 |
| 17 | 625 | 130 | 15 | 30 | — | 5 | 5<sup>5</sup> | 0 | 247 |
| 18 | 625 | 182 | 45 | 56 | — | 7 | 5<sup>4</sup>·7 | 0 | 221 |
| 19 | 625 | 234 | 83 | 90 | — | 9 | 3<sup>2</sup>·5<sup>4</sup> | 0 | 195 |
| 20 | 625 | 286 | 129 | 132 | — | 11 | 5<sup>4</sup>·11 | 0 | 169 |
| 21 | 630 | 68 | 1 | 8 | — | 5 | 3<sup>2</sup>·7·17 | 3 | 220 |
| 22 | 690 | 318 | 121 | 168 | — | 3 | 3<sup>2</sup>·5·7·53 | 1 | 322 |
| 23 | 721 | 220 | 69 | 66 | — | -11 | 3·5<sup>2</sup>·7·11 | 1 | 206 |
| 24 | 750 | 210 | 55 | 60 | — | -15 | 3<sup>2</sup>·5<sup>4</sup> | 1 | 154 |
| 25 | 750 | 214 | 63 | 60 | — | -11 | 3<sup>2</sup>·5<sup>4</sup> | 1 | 214 |
| 26 | 780 | 369 | 158 | 189 | (780, 410, 229, 200) | 35 | 3·5<sup>3</sup>·41 | 1 | 52 |
| 27 | 841 | 150 | 11 | 30 | — | 5 | 5·29<sup>2</sup> | 0 | 345 |
| 28 | 841 | 210 | 41 | 56 | — | 7 | 7·29<sup>2</sup> | 0 | 315 |
| 29 | 841 | 270 | 79 | 90 | — | 9 | 3<sup>2</sup>·29<sup>2</sup> | 0 | 285 |
| 30 | 841 | 330 | 125 | 132 | — | 11 | 11·29<sup>2</sup> | 0 | 255 |
| 31 | 841 | 390 | 179 | 182 | — | 13 | 13·29<sup>2</sup> | 0 | 225 |
| 32 | 871 | 348 | 137 | 140 | — | 13 | 5·29·67 | 1 | 234 |
| 33 | 875 | 184 | 33 | 40 | — | 9 | 5<sup>4</sup>·7 | 1 | 276 |
| 34 | 931 | 180 | 29 | 36 | — | 9 | 3<sup>2</sup>·5<sup>2</sup>·19 | 1 | 294 |
| 35 | 1026 | 451 | 212 | 187 | (1026, 574, 309, 336) | 7 | 3<sup>4</sup>·7·41 | 3 | 418 |
| 36 | 1148 | 481 | 210 | 195 | (1148, 666, 379, 396) | -27 | 3<sup>2</sup>·7·11·37 | 1 | 164 |
| 37 | 1248 | 203 | 22 | 35 | (1248, 1044, 875, 864) | -9 | 3<sup>4</sup>·13·29 | 1 | 448 |

† known not to exist; re-derived here independently.

## References

- A. E. Brouwer, *Parameters of strongly regular graphs*, online tables.
  <https://aeb.win.tue.nl/graphs/srg/srgtab.html>
- A. E. Brouwer, H. Van Maldeghem, *Strongly Regular Graphs*,
  Encyclopedia of Mathematics and its Applications **182**,
  Cambridge University Press, 2022.
- A. V. Bondarenko, A. Prymak, D. Radchenko, *Non-existence of (76,30,8,14)
  strongly regular graph*, Linear Algebra Appl. **527** (2017), 53–72.
  [arXiv:1410.6748](https://arxiv.org/abs/1410.6748)
- A. V. Bondarenko, A. Mellit, A. Prymak, D. Radchenko, M. Viazovska,
  *There is no strongly regular graph with parameters (460,153,32,60)*,
  in *Contemporary Computational Mathematics*, Springer, 2018, 131–134.
  [arXiv:1509.06286](https://arxiv.org/abs/1509.06286)
- A. V. Bondarenko, D. Radchenko, *On a family of strongly regular graphs with
  λ = 1*, J. Combin. Theory Ser. B **103** (2013), 521–531.
- K. Akiyama, *Nonexistence of a strongly regular graph with parameters
  (266,45,0,9): a certificate-free Lean proof*, 2026.
  [arXiv:2609.08319](https://arxiv.org/abs/2609.08319)
- J. Martinet, *Perfect Lattices in Euclidean Spaces*, Springer.
  (The determinant congruence is classical; the proof here is self-contained,
  in `src/L6_EvenDet.lean`.)
- The mathlib Community, *The Lean mathematical library*, CPP 2020.

## License

- Lean sources and scripts: Apache-2.0 (see `LICENSE`)
- Documents under `docs/`: CC-BY-4.0

## Use of large language models

The author selected the problem, set the strategy, and decided what to keep at
each stage. Large language models were used throughout for exploration,
formalization and drafting; the record of which model produced which lemma is not
tracked and is not claimed. What is claimed is what the kernel checks: the
statements in `src/SRG_All.lean`, under the three axioms listed above. The author
is responsible for the exposition, the citations, and this disclosure.
