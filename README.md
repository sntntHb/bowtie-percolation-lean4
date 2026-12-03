# Full-Domain Critical Manifold of the Five-Probability Inhomogeneous Bow-Tie Lattice (`ORB-PHYS-57`)

[![Verify Lean 4](https://github.com/sntntHb/bowtie-percolation-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/bowtie-percolation-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24716252.svg)](https://doi.org/10.5281/zenodo.24716252)
[![Unsolved Science PR #3419](https://img.shields.io/badge/unsolved--science-PR%20%233419-blue)](https://github.com/Okidoki9903/unsolved-science/pull/3419)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24716252](https://doi.org/10.5281/zenodo.24716252) ([Record 24716252](https://zenodo.org/records/24716252))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24716251](https://doi.org/10.5281/zenodo.24716251)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-57** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)): proving unconditionally across the full admissible cube $`[0,1]^5`$ the exact bond-percolation critical manifold $`B(p,r,s,t,u) = 0`$ conjectured by Ziff, Scullard, Wierman, and Sedlock (2012, [`arXiv:1210.6609`](https://arxiv.org/abs/1210.6609)), grounding negative-parameter balancing in multilinear 5-partition algebra, and characterizing admissible periodic 3-hypergraph arrangements.

---

## Main Results Verified in Lean 4 & Exact Algebra

In [`BowtiePercolation.lean`](BowtiePercolation.lean) (1,444 lines, **466 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Theorem | Mathematical Content |
|---|---|
| `bowtie_factor_id`, `bowtie_checkerboard_decomp` | Exact algebraic factorizations $`B(p,r,s,t,u) = (1-pr)(1-st)(1-u) - (p+r-pr)(s+t-st)`$ over any commutative ring $`R`$. |
| `bowtie_neg_of_both_supercritical`, `dBdp_neg_interior`, `bowtie_strict_antitone_p`, `bowtie_strict_antitone_u` | Strict supercritical exclusion when $`p+r>1, s+t>1`$, non-positive partials on $`[0,1]^5`$, and strict coordinatewise antitone behavior on $`(0,1)^5`$. |
| `triangle_star_full_equiv`, `local_triangle_star_replacement_equiv` | Negative-parameter 5-partition equivalence on $`\Pi_3 = \{\text{all}, e_{12}, e_{13}, e_{23}, \text{none}\}`$ over any `CRing R` iff $`abc - a - b - c + 1 = 0`$. |
| `parallel_split_preserves_weight`, `series_reduce_preserves_weight`, `bowtie_1x1_torus_duality` | Split-recombine algebraic cancellation removing all negative/out-of-$`[0,1]`$ weights into the $`180^\circ`$-rotated dual torus probability identity $`\mathbb{P}_{G_{L,L},\mathbf{p}}(E_2) = \mathbb{P}_{G^*_{L,L},1-\mathbf{p}}(E_2) = \mathbb{P}_{G_{L,L},\mathbf{p}}(E_0)`$. |
| `bowtie_checkerboard_limit`, `bowtie_triangular_reduction`, `bowtie_square_reduction`, `bowtie_hexagonal_reduction` | Exact boundary reductions across checkerboard ($`u=0`$), triangular ($`p=1`$), square ($`p=s=0`$), hexagonal ($`p=u=0`$), and 1D limits. |
| `bowtie_isoradial_angle_obstruction`, `split_bowtie_isoradial_angle_obstruction` | Euclidean rhombus angle-sum obstruction ruling out direct isoradiality for $`u > 0`$. |

Combining torus duality with sharpness of Bernoulli percolation on quasi-transitive graphs (Menshikov; Antunović–Veselić; Duminil-Copin–Tassion) and non-coexistence of primal/dual infinite clusters on $`\mathbb{Z}^2`$-periodic planar graphs (Sheffield 2005, Cor. 9.4.6) settles $`B(\mathbf{p}) = 0`$ across all of $`[0,1]^5`$, and establishes the sharp two-part criterion separating admissible arrangements (checkerboard, bow-tie, row-rotated, asymmetric, row-varying) from scrambled and kagome obstructions.

---

## Repository Contents

- [`BowtiePercolation.lean`](BowtiePercolation.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (`116/116` tests passed, exit code 0).
- [`paper/bowtie_percolation.tex`](paper/bowtie_percolation.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean BowtiePercolation.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
