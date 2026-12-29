/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ChartLocalSquare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCornerParametrixBound

/-!
# The second sum of (3.95), the series (3.96) and weaker forms of (3.98)–(3.99)

T. Bałaban, CMP 99 (1985), 389, the second sum of (3.95) and the series (3.96), p. 411 (the print
estimates that sum through the difference (3.97) of the localized propagators, p. 412), and the
walk series (3.98) and the bound (3.99) of Theorem 3.9, p. 413, in weaker forms, at the family
`𝒟` of p. 408 with the corrected cutoffs `coverCutoff` and the corrected localisation
`Ω_n ∩ B_n` (`MultiscaleCornerParametrix`). The difference `□̃ Q'(G'² - G'²_□)Q'*`, with the
global `G'`, is taken through one piece of the parametrix of `G'` under the bump `χ` of radius
`6 M L^j` of the cube (`exists_ringInverse_mul_coverBump_sq_sub_eq`); this file collects the
bounds on `χ` that the estimate reads.

* `IsDomainSequence.layer_le_add_one_of_coverBump_ne_zero`: within `ℓ¹` distance `2` of a site
  where `χ` is nonzero the layers are at most `j + 1` (`χ` lives within `3.6 M L^j` of the
  centre);
* `card_filter_averageOn_ne_zero_le`, `card_filter_averageOn_apply_ne_zero_le`: a row of the
  averaging `Q'` reads at most `m ℓ(x)^d` sites and a column meets at most `m` corners
  (corollaries of the cell counts `card_filter_layerCorner_val_fst_eq_le`,
  `card_filter_cornerIndex_val_fst_eq_le` of `MultiscaleCoarse`);
* `cornerGreenSq_sub_averageOn_mul_mul_eq`: `Q'G²Q'* - Q'GₑQ'* = Q'(G² - Gₑ)Q'*`;
* `exp_mul_div_sqrt_mul_sqrt_le`: the weight of the corners from the weight of the sites under the
  reverse comparison of scales;
* `exists_coverBump_cutoff_bounds`: the cutoff bounds of (3.89) for `χ` in the scales `ℓ'` of
  any multiscale geometry contained in `Ω`: first differences `C₁ L / M / ℓ'`, Laplacian
  `d C₂ L² / M² / ℓ'²` and the variation `d C₁ L / M` across a cell of the contained
  geometry;
* `circleDist_sub_layerCorner_lt_pow_layer`, `coverBump_eq_one_of_layer_le`: a site is within
  `L^{j(x)}` of its cell corner, and the bump is `1` near its centre;
* `IsDomainSequence.coverBump_eq_one_of_layerCorner_mem_torusBox`,
  `IsDomainSequence.coverBump_eq_one_of_coverCutoff_layerCorner_ne_zero`: `χ = 1` on the cells of
  `□̃` and on the cells where the cutoff `h_□` is nonzero (`5 L ≤ 2 M`);
* `IsDomainSequence.two_mul_div_sub_two_le_layerDist_of_coverBump_ne_one`: the cells of `□̃` and
  the set `χ ≠ 1` are at layer distance at least `2 M / (5 L) - 2`;
* `IsDomainSequence.layer_inter_patchBox_eq_of_coverBump_ne_zero`,
  `lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq`: near `χ` the localized
  and the global layers agree, so the defects `⁅χ, Δ'_a⁆` of the two operators coincide;
* `weightedRowNorm_exp_ringInverse_multiscaleOperatorOn_univ_le`,
  `weightedRowNorm_exp_chartInverse_le_of_subset`,
  `weightedRowNorm_exp_lie_chartInverse_le_of_layer_eq`: the level-uniform (3.42) and (3.89) of a
  cube, read on the sites of the torus in the weights of the global geometry;
* `exists_weightedRowNorm_exp_coverBump_pieces_le`: the three pieces of the change of domain at a
  cube under the plaquette class: the global and the local propagators and the defect at `χ`,
  `O(L³ / M)` in the weight `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}`;
* `exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le`: the change of domain of `G'²` at a
  cube, on the sites: `Z (G² - Gₑ²) Y` between the cells of `□̃` and the cells of the cutoff is
  `O(L³ / M + e^{-c M / L})` in the weight `(L ℓ(x) ℓ(y))⁻² e^{t ρ(x, y)}`;
* `toNNReal_div_mul_exp_le_mul`: the weight `w_t` is submultiplicative;
* `exp_mul_layerDist_div_sqrt_mul_sqrt_le`,
  `sum_ite_exp_mul_norm_cutoffDiagonal_mul_cornerGreenSq_sub_le`: the reading on the corners: a row
  of `□̃ (Q'Δ⁻¹Δ⁻¹Q'* - Q'GₑQ'*)` against a cutoff, from the change of domain on the sites (the
  corner sandwich with the cell counts and the reverse comparison of scales);
* `exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`: that row bound at a cube
  of the print, `O(L³ / M + e^{-c M / L})` in the weight of the corners;
* `exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le`: `∑_□ X_□ h_□ C_□ h_□` in `w_t`
  from row bounds of the pieces `X_□` (Theorem 3.2 of the localized sequences, the overlap of
  the cover); `exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le`: the same
  bound for the majorant `∑_□ |X_□ h_□ C_□ h_□|`, read by the weaker walk forms of (3.98)–(3.99)
  (`exists_isUnit_and_hasSum_walkProd_cornerGreenSq`, not the print's localized walk series);
* `exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le`: **the second sum of (3.95)
  at the model** (with the global `G'`; the print estimates it through (3.97)) is
  `c (X / M + e^{-r (2M / (5L) - 2)})` in the weight
  `w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}`: the sum over the cubes
  `exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le` at the row bounds of the pieces;
  `exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le`: the same bound for its majorant;
* `exists_nonconstant_isDomainSequence_one` (`MultiscaleGreenWalkCover`): depth-`1` data, `Ω₁`
  proper, a non-constant field and cutoff, with every hypothesis of the model theorems of this file
  as a conjunct (except the contour choice, the defining equations and the trivial `k = 1`,
  `M₀ = 1` items), for all `ϱ₁`, `ε₁ > 0`, `ν₁`, `M₁`;
* `exists_nonconstant_weightedRowNorm_sum_cornerGreenSq_sub_le`: that bound at those data;
* `exists_forall_ge_mul_exp_add_lt_half`,
  `exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`: for `M` large the remainder `R`
  of (3.95) has `‖R‖_{w_t} < 1/2`, and `(Q'G'²Q'*)⁻¹ = ∑ₙ C₀ Rⁿ` (3.96);
  `exists_nonconstant_isUnit_and_hasSum_cornerGreenSq`: at the depth-`1` data;
* `exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le`: from Theorem 3.2
  of the carrier, `Q'G'²Q'*` is invertible, the rows of its inverse in the symmetric weight
  `ℓ(x)^{(d+4)/2} ℓ(y)^{(d+4)/2} e^{t ρ(x, y)}` are bounded, hence so is its norm in `w_t`;
* `exists_weightedRowNorm_ringInverse_cornerGreenSq_le`: the series (3.96) in `w_t`:
  `‖C₀‖_{w_t} ≤ c₀`, `‖C₀ Rⁿ‖_{w_t} ≤ c₀ 2⁻ⁿ` (the new content) and
  `‖(Q'G'²Q'*)⁻¹‖_{w_t} ≤ 2 c₀` (from Theorem 3.2);
  `exists_nonconstant_weightedRowNorm_ringInverse_cornerGreenSq_le`: at the depth-`1` data;
* `exists_isUnit_and_hasSum_walkProd_cornerGreenSq`: **the walk series (3.98) and the bound
  (3.99) in weaker forms**: `(Q'G'²Q'*)⁻¹ = ∑_ω P_{ω₀} T_{ω₁} ⋯ T_{ωₙ}` over all walks of cubes,
  `P_□ = h_□ C_□ h_□`, `T_□` minus the three pieces of the cube, and the walks of length `n` at
  most `c₀ 2⁻ⁿ` in `w_t` (entrywise norms; from the majorant forms of the three sums);
  `exists_nonconstant_hasSum_walkProd_cornerGreenSq`: at the depth-`1` data;
* `exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`: the same with the per-step
  factor `q(M) = c₁ e^{-r₁ (M - 1) / L} + c₂ (X / M + e^{-r₂ (2M / (5L) - 2)}) + c₃ L² / M`
  decaying in `M` (constants depending on `d`, the colours, `L` and `a`) in the place of `1/2`:
  `‖∑_□ |T_□|‖_{w_t} ≤ q(M) < 1/2` and the walks of length `n` at most `c₀ q(M)ⁿ` (the theorem
  above is its corollary); `exists_nonconstant_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`: at
  the depth-`1` data.

Weaker than the print, and not done here: the walk form (3.98)–(3.99) as printed, first its
per-step factor `O(M⁻¹)` (`O(M^{-1/2})^{|ω|} M^{-|ω|/2}` in (3.99)): here `1/2`
(`exists_isUnit_and_hasSum_walkProd_cornerGreenSq`), narrowed to
`q(M) = c₁ e^{-r₁ (M - 1) / L} + c₂ (X / M + e^{-r₂ (2M / (5L) - 2)}) + c₃ L² / M` with constants
depending on `d`, the colours, `L` and `a`
(`exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`; `q(M) ≤ C / M` is not
stated); the distance `d(ω, y, y')` of (3.93) relative to the walk (here the distance `ρ(x, y)`
of the end points); localization domains that are connected unions of cubes (here single cubes),
walks with `X_{i-1} ∩ X_i ≠ ∅` and the index `α` (here all sequences of cubes), factors localized
in `X` and depending on `U` near `X̃⁵` only (here the global `G'`), and the pointwise bound (3.99)
(here summed over the walks of one length). Then: the weight `w_t` is weaker than the weighted
norm of (3.48) (a row bound in `w_t` loses `ℓ(x)^{d+4}` against the symmetric weight of
Theorem 3.2), so the convergence of (3.96) is not proved in the norm of (3.48); the difference
(3.97) of the localized propagators `G'_{□,0}` and `G'_□` (the print's route: here the second sum
of (3.95) is bounded with the global `G'`).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C, (3.87)–(3.97), and Theorem 3.9, (3.98)–(3.99), p. 413, in weaker
  forms.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

section BumpLayer

/-- **Near the bump of radius `6 M L^j` of a cube the layers are at most `j + 1`** (CMP 99
(1985), 389, p. 412; the separation of CMP 96 (2.2)): for a domain sequence with
`13 |ι| M L < ϱ`, `0 < M`, a cube `c ∈ 𝒟_j`, a site `y` where `coverBump (6 M L^j) c` is nonzero
and `x ∈ Ω₀` within `ℓ¹` distance `2` of `y`: `j(x) ≤ j + 1`. The bump vanishes at circle distance
`3.6 M L^j` from the centre in some direction (`coverBump_eq_zero_of_le`), so `y` lies in the box
of radius `4 M L^j` (`IsDomainSequence.layer_le_add_one_of_mem_torusBox`). -/
theorem _root_.LatticeGauge.IsDomainSequence.layer_le_add_one_of_coverBump_ne_zero
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N k M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j : ℕ} (hjk : j ≤ k) {c x y : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j) (hy : coverBump (6 * (M * L ^ j)) c y ≠ 0)
    (hx : x ∈ Ω 0) (hxy : torusNatDist y x ≤ 2) : layer k Ω x ≤ j + 1 := by
  have hm : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos (NeZero.pos L) _)
  refine hΩ.layer_le_add_one_of_mem_torusBox hM hϱ hjk hc (r := 4 * (M * L ^ j)) (by omega) ?_
    hx hxy
  rw [mem_torusBox_iff_val]
  intro μ
  have h5 : 5 * circleDist (y μ - c μ) < 3 * (6 * (M * L ^ j)) := by
    by_contra h'
    exact hy (coverBump_eq_zero_of_le (by omega) (not_lt.1 h'))
  simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt (x := y μ) (c := c μ)
    (r := 4 * (M * L ^ j)) (by omega)

/-- **A site is within `L^{j(x)}` of the corner of its cell in every direction** (the sharp form
of `circleDist_sub_layerCorner_lt`, which bounds by `L^k`). -/
theorem circleDist_sub_layerCorner_lt_pow_layer {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hL : 1 ≤ L) (x : ι → ZMod n) (μ : ι) :
    circleDist (x μ - layerCorner L k Ω x μ) < L ^ layer k Ω x := by
  rw [layerCorner, blockCorner_apply_eq_sub, sub_sub_cancel]
  exact (circleDist_natCast_le _).trans_lt (Nat.mod_lt _ (pow_pos hL _))

/-- **The bump is `1` near its centre**: if the layer of `u` is at most `J`, the corner of the
cell of `u` is within `R` of `c` in every direction and `5 (R + L^J) ≤ 2 m`, then the bump of
radius `m` about `c` is `1` at `u` (every coordinate of `u` is within `2m/5` of `c`, where the
profile `cubeSqCutoff` is `1`). -/
theorem coverBump_eq_one_of_layer_le {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hL : 1 ≤ L) {m R J : ℕ} {c u : ι → ZMod n}
    (hlay : layer k Ω u ≤ J) (hR : ∀ μ, circleDist (layerCorner L k Ω u μ - c μ) ≤ R)
    (hm : 5 * (R + L ^ J) ≤ 2 * m) : coverBump m c u = 1 := by
  have hJ : 1 ≤ L ^ J := Nat.one_le_pow J L hL
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  refine prod_eq_one fun μ _ ↦ cubeSqCutoff_eq_one ?_
  have h1 := circleDist_sub_layerCorner_lt_pow_layer (k := k) (Ω := Ω) hL u μ
  have h2 := circleDist_sub_le (u μ) (layerCorner L k Ω u μ) (c μ)
  have h3 : L ^ layer k Ω u ≤ L ^ J := Nat.pow_le_pow_right hL hlay
  have h4 : 5 * circleDist (u μ - c μ) ≤ 2 * m := by
    have := hR μ
    omega
  have h5 : (5 * circleDist (u μ - c μ) : ℝ) ≤ 2 * m := by exact_mod_cast h4
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hmR]
  linarith

/-- **The rows of the cells of `□̃` lie where the bump of radius `6 M L^j` is `1`** (CMP 99 (1985),
389, p. 412: `h'_{□₀} = 1` on `□̃`): for a domain sequence with `Ω₀` the torus, `0 < M`,
`13 |ι| M L < ϱ`, `5 L ≤ 2 M` and a cube `c ∈ 𝒟_j`, if the corner of the cell of `u` lies in
`□̃ = c + [-2ML^j, 2ML^j)^ι`, then `coverBump (6 M L^j) c u = 1`: the corner has layer at most
`j + 1`, so `u` is within `2 M L^j + L^{j+1} ≤ 2.4 M L^j` of `c` in every direction. -/
theorem _root_.LatticeGauge.IsDomainSequence.coverBump_eq_one_of_layerCorner_mem_torusBox
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N k M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    (h0 : Ω 0 = univ) {j : ℕ} (hjk : j ≤ k) {c : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j) (hLM : 5 * L ≤ 2 * M) {u : ι → ZMod (towerSize L N k)}
    (hu : layerCorner L k Ω u ∈ torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) :
      ZMod (towerSize L N k))) (2 * (2 * (M * L ^ j)))) :
    coverBump (6 * (M * L ^ j)) c u = 1 := by
  have hL := NeZero.pos L
  have hgeom := hΩ.isMultiscaleGeometry
  have hp := hΩ.layer_le_add_one_of_mem_torusBox hM hϱ hjk hc (r := 2 * (M * L ^ j))
    (by omega) hu (h0 ▸ mem_univ _) ((torusNatDist_eq_zero_iff.2 rfl).trans_le (Nat.zero_le 2))
  have hlay : layer k Ω u ≤ j + 1 := by
    rw [← layer_layerCorner hL hgeom.nested hgeom.block u]
    exact hp
  refine coverBump_eq_one_of_layer_le hL hlay
    (fun μ ↦ (circleDist_sub_le_of_mem_torusBox hu μ).1) ?_
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (L ^ j) hLM]

/-- **The cells where the cutoff of a cube is nonzero lie where the bump of radius `6 M L^j` is
`1`** (CMP 99 (1985), 389, p. 412): for a domain sequence with `Ω₀` the torus, `0 < M`,
`13 |ι| M L < ϱ`, `5 L ≤ 2 M` and a cube `c ∈ 𝒟_j`, if `coverCutoff` of the cube is nonzero at
the corner of the cell of `v`, then `coverBump (6 M L^j) c v = 1` (the corner is in the cube
`c + [-ML^j, ML^j)^ι`, `v` within `M L^j + L^{j+1}` of `c`). -/
theorem _root_.LatticeGauge.IsDomainSequence.coverBump_eq_one_of_coverCutoff_layerCorner_ne_zero
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N k M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    (h0 : Ω 0 = univ) {j : ℕ} (hjk : j ≤ k) {c : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j) (hLM : 5 * L ≤ 2 * M) {v : ι → ZMod (towerSize L N k)}
    (hv : coverCutoff L N k M Ω j c (layerCorner L k Ω v) ≠ 0) :
    coverBump (6 * (M * L ^ j)) c v = 1 := by
  have hL := NeZero.pos L
  have hgeom := hΩ.isMultiscaleGeometry
  have hm0 : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hb : coverBump (M * L ^ j) c (layerCorner L k Ω v) ≠ 0 := fun hb ↦ hv (by
    rw [coverCutoff, hb, zero_div])
  have hbox := mem_torusBox_of_coverBump_ne_zero hm0 hb
  have hp := hΩ.layer_le_add_one_of_mem_torusBox hM hϱ hjk hc (r := M * L ^ j)
    (by omega) hbox (h0 ▸ mem_univ _) ((torusNatDist_eq_zero_iff.2 rfl).trans_le (Nat.zero_le 2))
  have hlay : layer k Ω v ≤ j + 1 := by
    rw [← layer_layerCorner hL hgeom.nested hgeom.block v]
    exact hp
  refine coverBump_eq_one_of_layer_le hL hlay
    (fun μ ↦ (circleDist_sub_le_of_mem_torusBox hbox μ).1) ?_
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (L ^ j) hLM]

open SimpleGraph in
/-- **The rows of the cells of `□̃` and the sites where the bump of radius `6 M L^j` is not `1`
are far apart in the layer distance** (CMP 99 (1985), 389, p. 412: the distance from `□̃` to
`□̃₀ᶜ` is at least `M` on the `L^{-j}`-scale): for a domain sequence with `Ω₀` the torus,
`0 < M`, `13 |ι| M L < ϱ` and a cube `c ∈ 𝒟_j`, if the corner of the cell of `u` lies in `□̃` and
the bump is not `1` at `v`, then `2 M / (5 L) - 2 ≤ ρ(u, v)`: `u` is within `2 M L^j + L^{j+1}` of
`c`, `v` beyond `12 M L^j / 5` in some direction, and the layers within `12 M L^j / 5 + 1` of `c`
are at most `j + 1` (`pow_mul_le_layerDist_of_layer_le`). -/
theorem _root_.LatticeGauge.IsDomainSequence.two_mul_div_sub_two_le_layerDist_of_coverBump_ne_one
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N k M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    (h0 : Ω 0 = univ) {j : ℕ} (hjk : j ≤ k) {c : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j) {u v : ι → ZMod (towerSize L N k)}
    (hu : layerCorner L k Ω u ∈ torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) :
      ZMod (towerSize L N k))) (2 * (2 * (M * L ^ j))))
    (hv : coverBump (6 * (M * L ^ j)) c v ≠ 1) :
    2 * (M : ℝ) / (5 * L) - 2 ≤ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u v := by
  have hL := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLne : (L : ℝ) ≠ 0 := hL0.ne'
  have hgeom := hΩ.isMultiscaleGeometry
  have hm0 : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hm6 : (0 : ℝ) < ((6 * (M * L ^ j) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hp := hΩ.layer_le_add_one_of_mem_torusBox hM hϱ hjk hc (r := 2 * (M * L ^ j))
    (by omega) hu (h0 ▸ mem_univ _) ((torusNatDist_eq_zero_iff.2 rfl).trans_le (Nat.zero_le 2))
  have hlay : layer k Ω u ≤ j + 1 := by
    rw [← layer_layerCorner hL hgeom.nested hgeom.block u]
    exact hp
  -- `u` is within `2 M L^j + L^{j+1}` of the centre
  have hy : ∀ μ, circleDist (u μ - c μ) ≤ 2 * (M * L ^ j) + L ^ (j + 1) := fun μ ↦ by
    have h1 := circleDist_sub_layerCorner_lt_pow_layer (k := k) (Ω := Ω) hL u μ
    have h2 := circleDist_sub_le (u μ) (layerCorner L k Ω u μ) (c μ)
    have h3 : L ^ layer k Ω u ≤ L ^ (j + 1) := Nat.pow_le_pow_right hL hlay
    have h4 := (circleDist_sub_le_of_mem_torusBox hu μ).1
    omega
  -- where the bump is not `1`, a coordinate is beyond `12 M L^j / 5`
  have hx : ∃ μ, 12 * (M * L ^ j) / 5 + 1 ≤ circleDist (v μ - c μ) := by
    by_contra hne
    push Not at hne
    refine hv (prod_eq_one fun μ _ ↦ cubeSqCutoff_eq_one ?_)
    have h5 : 5 * circleDist (v μ - c μ) ≤ 2 * (6 * (M * L ^ j)) := by
      have := hne μ
      omega
    have h6 : (5 * circleDist (v μ - c μ) : ℝ) ≤ 2 * ((6 * (M * L ^ j) : ℕ) : ℝ) := by
      exact_mod_cast h5
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hm6]
    linarith
  -- the layers within `12 M L^j / 5 + 1` of the centre are at most `j + 1`
  have hlay2 : ∀ w : ι → ZMod (towerSize L N k),
      (∀ μ, circleDist (w μ - c μ) ≤ 12 * (M * L ^ j) / 5 + 1) → layer k Ω w ≤ j + 1 :=
    fun w hw ↦ by
      have hwbox : w ∈ torusBox (c - fun _ ↦ ((5 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
          (2 * (5 * (M * L ^ j))) := by
        rw [mem_torusBox_iff_val]
        intro μ
        simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt
          (r := 5 * (M * L ^ j)) (lt_of_le_of_lt (hw μ) (by omega))
      exact hΩ.layer_le_add_one_of_mem_torusBox hM hϱ hjk hc le_rfl hwbox (h0 ▸ mem_univ w)
        ((torusNatDist_eq_zero_iff.2 rfl).trans_le (Nat.zero_le 2))
  have key := pow_mul_le_layerDist_of_layer_le (L := L) hL (J := j + 1) hlay2 hy hx
  refine le_trans ?_ key
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ,
      X = 12 * (M * L ^ j) / 5 + 1 - 1 - (2 * (M * L ^ j) + L ^ (j + 1)) := ⟨_, rfl⟩
  rw [← hXdef]
  have hX : 2 * (M * L ^ j) ≤ 5 * X + 5 * L ^ (j + 1) + 4 := by omega
  have hXR : 2 * ((M : ℝ) * (L : ℝ) ^ j) ≤ 5 * (X : ℝ) + 5 * (L : ℝ) ^ (j + 1) + 4 := by
    exact_mod_cast hX
  have hP1 : (1 : ℝ) ≤ (L : ℝ) ^ (j + 1) := one_le_pow₀ hLR
  have hPQ : (L : ℝ) ^ (j + 1) = L * (L : ℝ) ^ j := pow_succ' _ _
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hL0 _)]
  rw [hPQ] at hXR hP1 ⊢
  have he : 2 * (M : ℝ) / (5 * L) * (L * (L : ℝ) ^ j) = 2 * ((M : ℝ) * (L : ℝ) ^ j) / 5 := by
    field_simp
  rw [sub_mul, he]
  linarith

/-- **Near the bump of radius `6 M L^j` the localized and the global layers agree, with the bond
neighbours** (CMP 99 (1985), 389, p. 412: the operators may differ only outside `□̃₀`): for a domain
sequence with `8 |ι| M ≤ ϱ L`, `3 ≤ M`, a cube `c ∈ 𝒟_j` with the margin `2 r₀ ≤ L^k N`, and `x`
where `coverBump (6 M L^j) c` is nonzero, the layers of `x` and of `x ± e_μ` for `Ω_n ∩ B_n` and for
`Ω` agree: these sites lie in the common box `c + [-4ML^j, 4ML^j)^ι`
(`IsDomainSequence.layer_inter_patchBox_eq_of_mem_coverCentres`). -/
theorem _root_.LatticeGauge.IsDomainSequence.layer_inter_patchBox_eq_of_coverBump_ne_zero
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 3 ≤ M) (hϱ : 8 * Fintype.card ι * M ≤ ϱ * L)
    {A j : ℕ} {c : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k) {x : ι → ZMod (towerSize L N k)}
    (hx : coverBump (6 * (M * L ^ j)) c x ≠ 0) :
    layer k (fun n ↦ Ω n ∩ torusBox (c - fun _ ↦ (patchRadius L M A j n :
        ZMod (towerSize L N k))) (2 * patchRadius L M A j n)) x = layer k Ω x ∧
      ∀ μ, layer k (fun n ↦ Ω n ∩ torusBox (c - fun _ ↦ (patchRadius L M A j n :
          ZMod (towerSize L N k))) (2 * patchRadius L M A j n)) (x + Pi.single μ 1) =
          layer k Ω (x + Pi.single μ 1) ∧
        layer k (fun n ↦ Ω n ∩ torusBox (c - fun _ ↦ (patchRadius L M A j n :
          ZMod (towerSize L N k))) (2 * patchRadius L M A j n)) (x - Pi.single μ 1) =
          layer k Ω (x - Pi.single μ 1) := by
  have hL := NeZero.pos L
  have hm : 3 ≤ M * L ^ j := le_trans hM (Nat.le_mul_of_pos_right M (pow_pos hL _))
  have hM0 : 0 < M := by omega
  -- the bump lives within `3.6 M L^j` of the centre
  have h5 : ∀ ν, 5 * circleDist (x ν - c ν) < 3 * (6 * (M * L ^ j)) := fun ν ↦ by
    by_contra h'
    exact hx (coverBump_eq_zero_of_le (by omega) (not_lt.1 h'))
  -- a site within `ℓ¹` distance `1` of `x` lies in the common box of radius `4 M L^j`
  have hbox : ∀ z : ι → ZMod (towerSize L N k), torusNatDist z x ≤ 1 →
      z ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (4 * (M * L ^ j))) := fun z hz ↦ by
    rw [mem_torusBox_iff_val]
    intro ν
    have h1 := circleDist_sub_le (z ν) (x ν) (c ν)
    have h2 : circleDist (z ν - x ν) ≤ torusNatDist z x :=
      Finset.single_le_sum (f := fun ν' ↦ circleDist (z ν' - x ν')) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ ν)
    have h3 := h5 ν
    simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt (x := z ν) (c := c ν)
      (r := 4 * (M * L ^ j)) (by omega)
  have hlay : ∀ z : ι → ZMod (towerSize L N k), torusNatDist z x ≤ 1 →
      layer k (fun n ↦ Ω n ∩ torusBox (c - fun _ ↦ (patchRadius L M A j n :
        ZMod (towerSize L N k))) (2 * patchRadius L M A j n)) z = layer k Ω z := fun z hz ↦
    hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM0 hϱ hc h0 (hbox z hz)
  have hplus : ∀ μ, torusNatDist (x + Pi.single μ 1) x ≤ 1 := fun μ ↦
    sum_circleDist_add_single_sub_le x μ
  have hminus : ∀ μ, torusNatDist (x - Pi.single μ 1) x ≤ 1 := fun μ ↦ by
    have h' := sum_circleDist_add_single_sub_le (x - Pi.single μ 1) μ
    rw [sub_add_cancel] at h'
    rw [torusNatDist_comm]
    exact h'
  exact ⟨hlay x ((torusNatDist_eq_zero_iff.2 rfl).trans_le zero_le_one),
    fun μ ↦ ⟨hlay _ (hplus μ), hlay _ (hminus μ)⟩⟩

end BumpLayer

section CommutatorAgreement

open Matrix

/-- **The defect of a cutoff reads two geometries alike where their layers agree**: with the gauge
average kernels, if the layers of `Ω` and `Ω'` agree where `χ ≠ 0`, then
`⁅χ, Δ'_a(Ω)⁆ = ⁅χ, Δ'_a(Ω')⁆` (the rows on the support agree,
`multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq`; the columns by Hermiticity;
`Matrix.lie_cutoffDiagonal_eq_of_apply_eq`). -/
theorem lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq
    {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ω')
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    {χ : (ι → ZMod (towerSize L N K)) → ℝ} (hlay : ∀ x, χ x ≠ 0 → layer k Ω x = layer k Ω' x) :
    ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ χ x.1),
        multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ =
      ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ χ x.1),
        multiscaleOperator L k Ω' U
          (cellKernelMatrix L k Ω' (gaugeAverageKernel L N K F k Ω' U)) a⁆ := by
  have hrow : ∀ x y : (ι → ZMod (towerSize L N K)) × κ, χ x.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
        x y = multiscaleOperator L k Ω' U
          (cellKernelMatrix L k Ω' (gaugeAverageKernel L N K F k Ω' U)) a x y :=
    fun x y hx ↦ multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq hgeom hgeom' F U a
      (hlay x.1 hx) y
  refine lie_cutoffDiagonal_eq_of_apply_eq hrow fun x y hy ↦ ?_
  have hH : (multiscaleOperator L k Ω U
      (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a).IsHermitian :=
    isHermitian_multiscaleOperator
  have hH' : (multiscaleOperator L k Ω' U
      (cellKernelMatrix L k Ω' (gaugeAverageKernel L N K F k Ω' U)) a).IsHermitian :=
    isHermitian_multiscaleOperator
  exact (hH.apply x y).symm.trans ((congrArg star (hrow y x hy)).trans (hH'.apply x y))

end CommutatorAgreement

section PiecesTransfer

open Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

/-- **The Dirichlet propagator on the whole torus, read on its own sites**: a bound of the
level-uniform (3.42) for `S` the whole torus
(`exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le`) is a bound of
`Ring.inverse (multiscaleOperatorOn univ …)` in the same weight read on the sites
(`Matrix.weightedRowNorm_chartInverse_ofInjOn_val_eq`). -/
theorem weightedRowNorm_exp_ringInverse_multiscaleOperatorOn_univ_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a t B : ℝ)
    (h : (weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod n))} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val)) : ℝ) ≤ B) :
    (weightedRowNorm (fun u v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (Ring.inverse (multiscaleOperatorOn univ L k Ω U Q a)) : ℝ) ≤ B := by
  refine le_trans (le_of_eq ?_) h
  exact congrArg NNReal.toReal (weightedRowNorm_chartInverse_ofInjOn_val_eq
    (fun r y : (ι → ZMod n) × κ ↦
      (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω r.1 y.1),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
    (multiscaleOperatorOn univ L k Ω U Q a)).symm

/-- **A local propagator in the weights of a larger geometry**: for `Ω'_m ⊆ Ω_m`, a bound
`∑_y ℓ'(y)⁻² e^{t ρ'(x, y)} |G_{Ω'}(x, y)| ≤ B` of the Dirichlet propagator of `Ω'` on `Ω'_0` (the
level-uniform (3.42) at the localized sequence) bounds `chartInverse σ Δ_{Ω'}` on the sites of the
torus in the weight `ℓ(y)⁻² e^{t ρ(x, y)}` of `Ω`: the scales of `Ω'` are smaller and its layer
distance is larger (`layerDist_le_layerDist_of_subset`), and the local inverse read along the
sites is the inverse along `σ` (`Matrix.submatrix_chartInverse_eq_of_eq_some_iff`). -/
theorem weightedRowNorm_exp_chartInverse_le_of_subset {ι : Type*} [Fintype ι] [LinearOrder ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] {L k : ℕ} (hL : 1 ≤ L)
    {Ω Ωc : ℕ → Finset (ι → ZMod n)} (hsub : ∀ m, Ωc m ⊆ Ω m)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {t B : ℝ} (ht : 0 ≤ t)
    (σ : {x : (ι → ZMod n) × κ // x.1 ∈ Ωc 0} ≃.
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))})
    (hσ : σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm)
    (h : (weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ωc y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ωc r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ Ωc 0} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ωc U Q a).submatrix Subtype.val Subtype.val)) : ℝ) ≤ B) :
    (weightedRowNorm (fun u v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse σ (multiscaleOperatorOn (Ωc 0) L k Ωc U Q a)) : ℝ) ≤ B := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : 0 < L := hL
  have hiff : ∀ (x : {x : (ι → ZMod n) × κ // x.1 ∈ Ωc 0})
      (y : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}),
      ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ Ωc 0} → _) univ
        Subtype.val_injective.injOn x = some y.1 ↔ σ x = some y := fun x y ↦ by
    rw [hσ, ofInjOn_val_trans_symm_eq_some_iff, ofInjOn_eq_some_iff]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨mem_univ _, h.symm⟩⟩
  have hGt := submatrix_chartInverse_eq_of_eq_some_iff _ σ Subtype.val hiff
    (multiscaleOperatorOn (Ωc 0) L k Ωc U Q a)
  rw [← hGt]
  refine le_trans (NNReal.coe_le_coe.2 ((weightedRowNorm_submatrix_le (w := fun r y :
      (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
      (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ Ωc 0} → _) univ
        Subtype.val_injective.injOn) (multiscaleOperatorOn (Ωc 0) L k Ωc U Q a))
      Subtype.val Subtype.val_injective).trans
    (weightedRowNorm_mono (fun r y ↦ ?_) (fun _ _ ↦ le_rfl)))) h
  refine NNReal.coe_le_coe.1 ?_
  change (layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
      fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω r.1 y.1) ≤
    (layerScale L k Ωc y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
      fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ωc r.1 y.1)
  have hℓ : layerScale L k Ωc y.1 ≤ layerScale L k Ω y.1 :=
    pow_le_pow_right₀ hLR (Nat.findGreatest_mono_left (fun m hm ↦ hsub m hm) k)
  have hρ := layerDist_le_layerDist_of_subset (k := k) hLR hsub
    (torus_connected.preconnected r.1 y.1)
  exact mul_le_mul (inv_anti₀ (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le hℓ 2))
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hρ ht)) (Real.exp_pos _).le
    (inv_nonneg.2 (sq_nonneg _))

/-- **The defect of a local propagator in the weights of a larger geometry**: if `Ω'_m ⊆ Ω_m` and
the layers of `Ω'` and `Ω` agree on the support of `χ` and its bond neighbours, a bound of
`⁅χ, Δ'_a(Ω')⁆ G_{Ω'} χ` in the weight `(ℓ'(x) / ℓ'(y))² e^{t ρ'(x, y)}` (the level-uniform
(3.89) at the localized sequence) bounds `⁅χ, Δ⁆ (chartInverse σ Δ_{Ω'}) χ` on the sites of the
torus in the weight `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}` of `Ω`, `Δ` the operator of `Ω`: the weights
(`weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq`), the two defects coincide
(`lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq`), and the product is read along the sites
(`Matrix.submatrix_lie_cutoffDiagonal_mul_mul`). -/
theorem weightedRowNorm_exp_lie_chartInverse_le_of_layer_eq {ι : Type*} [Fintype ι]
    [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {L N K k : ℕ} [NeZero L]
    [NeZero N] {Ω Ωc : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ωc)
    (hsub : ∀ m, Ωc m ⊆ Ω m) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ) {t B : ℝ} (ht : 0 ≤ t)
    {χ : (ι → ZMod (towerSize L N K)) → ℝ}
    (hlay : ∀ x, χ x ≠ 0 → layer k Ωc x = layer k Ω x ∧ ∀ μ,
      layer k Ωc (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k Ωc (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    (σ : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0} ≃.
      {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))})
    (hσ : σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm)
    (h : (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ωc r.1 / layerScale L k Ωc y.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k Ωc r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun z : (ι → ZMod (towerSize L N K)) × κ ↦ χ z.1),
            multiscaleOperator L k Ωc U (cellKernelMatrix L k Ωc
              (gaugeAverageKernel L N K F k Ωc U)) a⁆ *
          chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ Ωc 0} → _) univ Subtype.val_injective.injOn)
            ((multiscaleOperator L k Ωc U (cellKernelMatrix L k Ωc
              (gaugeAverageKernel L N K F k Ωc U)) a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (fun z : (ι → ZMod (towerSize L N K)) × κ ↦ χ z.1)) : ℝ) ≤ B) :
    (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦
        (⟨(layerScale L k Ω u.1.1 / layerScale L k Ω v.1.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k Ω u.1.1 v.1.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦ χ x.1.1),
            multiscaleOperatorOn univ L k Ω U
              (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
          chartInverse σ (multiscaleOperatorOn (Ωc 0) L k Ωc U
            (cellKernelMatrix L k Ωc (gaugeAverageKernel L N K F k Ωc U)) a) *
          cutoffDiagonal (fun x : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦ χ x.1.1)) : ℝ) ≤ B := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hρ : ∀ x y : ι → ZMod (towerSize L N K), layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x y ≤
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ωc x y := fun x y ↦
    layerDist_le_layerDist_of_subset (k := k) hLR hsub (torus_connected.preconnected x y)
  have hDg := weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq hgeom hgeom' U
    (gaugeAverageKernel L N K F k Ωc U) a hlay hρ ht (chartInverse (ofInjOn
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0} → _) univ
      Subtype.val_injective.injOn) (multiscaleOperatorOn (Ωc 0) L k Ωc U
        (cellKernelMatrix L k Ωc (gaugeAverageKernel L N K F k Ωc U)) a))
  have hcomm := lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq (κ := κ) hgeom hgeom' F U a
    (χ := χ) fun x hx ↦ (hlay x hx).1.symm
  have hiff : ∀ (x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0})
      (y : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}),
      ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0} → _) univ
        Subtype.val_injective.injOn x = some y.1 ↔ σ x = some y := fun x y ↦ by
    rw [hσ, ofInjOn_val_trans_symm_eq_some_iff, ofInjOn_eq_some_iff]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨mem_univ _, h.symm⟩⟩
  have hGt := submatrix_chartInverse_eq_of_eq_some_iff _ σ Subtype.val hiff
    (multiscaleOperatorOn (Ωc 0) L k Ωc U
      (cellKernelMatrix L k Ωc (gaugeAverageKernel L N K F k Ωc U)) a)
  obtain ⟨e, he⟩ : ∃ e : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ≃ (ι → ZMod (towerSize L N K)) × κ,
      ⇑e = Subtype.val := ⟨Equiv.subtypeUnivEquiv fun x ↦ mem_univ x.1, rfl⟩
  have hT := submatrix_lie_cutoffDiagonal_mul_mul e
    (fun z : (ι → ZMod (towerSize L N K)) × κ ↦ χ z.1)
    (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)
    (chartInverse (ofInjOn
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0} → _) univ
      Subtype.val_injective.injOn) (multiscaleOperatorOn (Ωc 0) L k Ωc U
        (cellKernelMatrix L k Ωc (gaugeAverageKernel L N K F k Ωc U)) a))
  rw [he, hGt] at hT
  refine le_trans (le_of_eq (congrArg (fun Z ↦ (weightedRowNorm (fun u v :
      {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦
      (⟨(layerScale L k Ω u.1.1 / layerScale L k Ω v.1.1) ^ 2 * Real.exp (t * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
        (L : ℝ) k Ω u.1.1 v.1.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
      Z : ℝ)) hT).symm) ?_
  refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_submatrix_le (w := fun r y :
      (ι → ZMod (towerSize L N K)) × κ ↦
      (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
        (L : ℝ) k Ω r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0)) _
      Subtype.val Subtype.val_injective)) ?_
  rw [hcomm]
  exact (NNReal.coe_le_coe.2 hDg).trans h

end PiecesTransfer

section BumpBounds

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- **The cutoff bounds of (3.89) for the bump of radius `6 M L^j` of a cube, in the scales of a
contained geometry** (T. Bałaban, CMP 99 (1985), 389, (3.88)–(3.89), for the bump `χ` of the
change of domain (3.97), p. 412): there are `C₁ > 0`, `C₂ ≥ 0` such that for every domain sequence
with `Ω₀` the whole torus, `0 < M`, `13 |ι| M L < ϱ`, every cube `c ∈ 𝒟_j` with
`36 M L^j + 20 ≤ 5 L^k N` and every multiscale geometry `Ω'` contained in `Ω`, in the scales `ℓ'`
of `Ω'`: `|χ(x + e_μ) - χ(x)| ≤ C₁ L / M / ℓ'(x)`,
`|∑_μ (χ(x + e_μ) + χ(x - e_μ) - 2 χ(x))| ≤ |ι| C₂ L² / M² / ℓ'(x)²`, and `χ` varies by at
most `|ι| C₁ L / M` across a cell of `Ω'`. Where `χ` varies the scales of `Ω'` are at most
`L^{j+1}` (`IsDomainSequence.layer_le_add_one_of_coverBump_ne_zero`, the layers of `Ω'` are at most
those of `Ω`), and `χ` is `C / (6 M L^j)`-Lipschitz with second differences `C₂ / (6 M L^j)²`
(`exists_abs_coverBump_sub_le`, `exists_abs_coverBump_second_le`); a cell of `Ω'` has `ℓ¹`
diameter at most `|ι| ℓ'` (`torusDist_le_of_layerCorner_eq`). -/
theorem exists_coverBump_cutoff_bounds : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 0 < M →
      13 * Fintype.card ι * M * L < ϱ → Ω 0 = univ →
      ∀ {j : ℕ} {c : ι → ZMod (towerSize L N k)}, j ≤ k → c ∈ coverCentres L N k M Ω j →
      36 * (M * L ^ j) + 20 ≤ 5 * towerSize L N k →
      ∀ Ω' : ℕ → Finset (ι → ZMod (towerSize L N k)), IsMultiscaleGeometry L k Ω' →
      (∀ n, Ω' n ⊆ Ω n) →
      (∀ x μ, |coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) -
          coverBump (6 * (M * L ^ j)) c x| ≤ C₁ * L / M / layerScale L k Ω' x) ∧
      (∀ x, |∑ μ, (coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) +
          coverBump (6 * (M * L ^ j)) c (x - Pi.single μ 1) -
          2 * coverBump (6 * (M * L ^ j)) c x)| ≤
        Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 / layerScale L k Ω' x ^ 2) ∧
      (∀ x y, layerCorner L k Ω' x = layerCorner L k Ω' y →
        |coverBump (6 * (M * L ^ j)) c x - coverBump (6 * (M * L ^ j)) c y| ≤
          Fintype.card ι * (C₁ * L / M)) := by
  obtain ⟨C, hC, h₁⟩ := exists_abs_coverBump_sub_le (ι := ι)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_coverBump_second_le (ι := ι)
  refine ⟨C + 1, C₂, by linarith, hC₂, fun {L N k M} _ _ {ϱ Ω} hΩ hM hϱ h0 {j c} hjk hc hn Ω'
    hgeom' hsub ↦ ?_⟩
  have hL : 0 < L := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hP : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 j
  have hm : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hm6 : (0 : ℝ) < ((6 * (M * L ^ j) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hℓ0 : ∀ z, 0 < layerScale L k Ω' z := fun z ↦ layerScale_pos hL z
  have hmem : ∀ z : ι → ZMod (towerSize L N k), z ∈ Ω 0 := fun z ↦ h0 ▸ mem_univ z
  have hlay : ∀ z, layer k Ω' z ≤ layer k Ω z := fun z ↦
    Nat.findGreatest_mono_left (fun n hn ↦ hsub n hn) k
  -- the local scale near the support of the bump
  have hscale : ∀ x y, coverBump (6 * (M * L ^ j)) c y ≠ 0 → torusNatDist y x ≤ 2 →
      layerScale L k Ω' x ≤ (L : ℝ) ^ (j + 1) := fun x y hy hxy ↦
    pow_le_pow_right₀ hLR ((hlay x).trans
      (hΩ.layer_le_add_one_of_coverBump_ne_zero hM hϱ hjk hc hy (hmem x) hxy))
  have hself : ∀ x : ι → ZMod (towerSize L N k), torusNatDist x x ≤ 2 := fun x ↦
    (torusNatDist_eq_zero_iff.2 rfl).trans_le (Nat.zero_le 2)
  -- the factor of the first differences
  have hcore : ∀ x, layerScale L k Ω' x ≤ (L : ℝ) ^ (j + 1) →
      C / ((6 * (M * L ^ j) : ℕ) : ℝ) ≤ (C + 1) * L / M / layerScale L k Ω' x := by
    intro x hx
    have hX : (0 : ℝ) < M * (L : ℝ) ^ j := mul_pos hM0 hP
    have h1 : C / ((6 * (M * L ^ j) : ℕ) : ℝ) ≤ (C + 1) / (M * (L : ℝ) ^ j) := by
      rw [show (((6 * (M * L ^ j) : ℕ) : ℝ)) = 6 * (M * (L : ℝ) ^ j) by push_cast; ring,
        ← div_div]
      exact div_le_div_of_nonneg_right (by linarith) hX.le
    have h2 : (C + 1) * (M * layerScale L k Ω' x) ≤ (C + 1) * L * (M * (L : ℝ) ^ j) := by
      calc (C + 1) * (M * layerScale L k Ω' x) ≤ (C + 1) * (M * (L * (L : ℝ) ^ j)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM0.le)
              (by linarith)
            rw [← pow_succ']
            exact hx
        _ = (C + 1) * L * (M * (L : ℝ) ^ j) := by ring
    rw [div_div]
    exact h1.trans ((div_le_div_iff₀ hX (mul_pos hM0 (hℓ0 x))).2 h2)
  have hnn1 : ∀ x, 0 ≤ (C + 1) * L / M / layerScale L k Ω' x := fun x ↦
    div_nonneg (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg L)) (Nat.cast_nonneg M))
      (hℓ0 x).le
  -- the first differences
  have hfirst : ∀ x μ, |coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) -
      coverBump (6 * (M * L ^ j)) c x| ≤ (C + 1) * L / M / layerScale L k Ω' x := by
    intro x μ
    by_cases hb : coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) = 0 ∧
        coverBump (6 * (M * L ^ j)) c x = 0
    · rw [hb.1, hb.2, sub_self, abs_zero]
      exact hnn1 x
    have hx : layerScale L k Ω' x ≤ (L : ℝ) ^ (j + 1) := by
      rcases not_and_or.1 hb with h | h
      · exact hscale x _ h ((sum_circleDist_add_single_sub_le x μ).trans (by norm_num))
      · exact hscale x x h (hself x)
    refine (h₁ (6 * (M * L ^ j)) c (x + Pi.single μ 1) x).trans ?_
    have hs : ∑ ν, (circleDist ((x + Pi.single μ 1 : ι → ZMod (towerSize L N k)) ν - x ν) : ℝ)
        ≤ 1 := by
      exact_mod_cast sum_circleDist_add_single_sub_le x μ
    calc C / ((6 * (M * L ^ j) : ℕ) : ℝ) *
          ∑ ν, (circleDist ((x + Pi.single μ 1 : ι → ZMod (towerSize L N k)) ν - x ν) : ℝ)
        ≤ C / ((6 * (M * L ^ j) : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hs (div_nonneg hC hm6.le)
      _ ≤ (C + 1) * L / M / layerScale L k Ω' x := by
          rw [mul_one]
          exact hcore x hx
  -- the factor of the Laplacian
  have hcore2 : ∀ x, layerScale L k Ω' x ≤ (L : ℝ) ^ (j + 1) →
      C₂ / ((6 * (M * L ^ j) : ℕ) : ℝ) ^ 2 ≤
        C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 / layerScale L k Ω' x ^ 2 := by
    intro x hx
    have hX : (0 : ℝ) < M * (L : ℝ) ^ j := mul_pos hM0 hP
    have hℓ2 : layerScale L k Ω' x ^ 2 ≤ ((L : ℝ) * (L : ℝ) ^ j) ^ 2 := by
      rw [← pow_succ']
      exact pow_le_pow_left₀ (hℓ0 x).le hx 2
    have h2 : C₂ * ((M : ℝ) ^ 2 * layerScale L k Ω' x ^ 2) ≤
        C₂ * (L : ℝ) ^ 2 * ((6 * (M * L ^ j) : ℕ) : ℝ) ^ 2 := by
      calc C₂ * ((M : ℝ) ^ 2 * layerScale L k Ω' x ^ 2)
          ≤ C₂ * ((M : ℝ) ^ 2 * ((L : ℝ) * (L : ℝ) ^ j) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ2 (by positivity)) hC₂
        _ = C₂ * (L : ℝ) ^ 2 * ((M : ℝ) * (L : ℝ) ^ j) ^ 2 := by ring
        _ ≤ C₂ * (L : ℝ) ^ 2 * ((6 * (M * L ^ j) : ℕ) : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le ?_ 2)
              (mul_nonneg hC₂ (by positivity))
            push_cast
            linarith
    rw [div_div]
    exact (div_le_div_iff₀ (pow_pos hm6 2) (mul_pos (pow_pos hM0 2) (pow_pos (hℓ0 x) 2))).2 h2
  have hnn2 : ∀ x, 0 ≤ C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 / layerScale L k Ω' x ^ 2 := fun x ↦
    div_nonneg (div_nonneg (mul_nonneg hC₂ (by positivity)) (by positivity)) (by positivity)
  -- the Laplacian, from the second differences at `x - e_μ`
  have hsecond : ∀ x, |∑ μ, (coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) +
      coverBump (6 * (M * L ^ j)) c (x - Pi.single μ 1) -
      2 * coverBump (6 * (M * L ^ j)) c x)| ≤
      Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 / layerScale L k Ω' x ^ 2 := by
    intro x
    have hterm : ∀ μ, |coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) +
        coverBump (6 * (M * L ^ j)) c (x - Pi.single μ 1) -
        2 * coverBump (6 * (M * L ^ j)) c x| ≤
        C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 / layerScale L k Ω' x ^ 2 := by
      intro μ
      by_cases hb : coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) = 0 ∧
          coverBump (6 * (M * L ^ j)) c (x - Pi.single μ 1) = 0 ∧
          coverBump (6 * (M * L ^ j)) c x = 0
      · rw [hb.1, hb.2.1, hb.2.2, mul_zero, add_zero, sub_zero, abs_zero]
        exact hnn2 x
      have hd1 : torusNatDist (x + Pi.single μ 1) x ≤ 2 :=
        (sum_circleDist_add_single_sub_le x μ).trans (by norm_num)
      have hd2 : torusNatDist (x - Pi.single μ 1) x ≤ 2 := by
        have h' := sum_circleDist_add_single_sub_le (x - Pi.single μ 1) μ
        rw [sub_add_cancel] at h'
        rw [torusNatDist_comm]
        exact h'.trans (by norm_num)
      have hx : layerScale L k Ω' x ≤ (L : ℝ) ^ (j + 1) := by
        rcases not_and_or.1 hb with h | h
        · exact hscale x _ h hd1
        rcases not_and_or.1 h with h | h
        · exact hscale x _ h hd2
        · exact hscale x x h (hself x)
      have h := h₂ (6 * (M * L ^ j)) (by omega) (by omega) c (x - Pi.single μ 1) μ μ
      rw [sub_add_cancel] at h
      calc |coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) +
            coverBump (6 * (M * L ^ j)) c (x - Pi.single μ 1) -
            2 * coverBump (6 * (M * L ^ j)) c x|
          = |coverBump (6 * (M * L ^ j)) c (x + Pi.single μ 1) -
            coverBump (6 * (M * L ^ j)) c x - coverBump (6 * (M * L ^ j)) c x +
            coverBump (6 * (M * L ^ j)) c (x - Pi.single μ 1)| := by
            congr 1
            ring
        _ ≤ C₂ / ((6 * (M * L ^ j) : ℕ) : ℝ) ^ 2 := h
        _ ≤ C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 / layerScale L k Ω' x ^ 2 := hcore2 x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun μ _ ↦ hterm μ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  -- the variation across a cell of `Ω'`
  have hcell : ∀ x y, layerCorner L k Ω' x = layerCorner L k Ω' y →
      coverBump (6 * (M * L ^ j)) c x ≠ 0 →
      |coverBump (6 * (M * L ^ j)) c x - coverBump (6 * (M * L ^ j)) c y| ≤
        Fintype.card ι * ((C + 1) * L / M) := by
    intro x y hxy hx
    have hlx := hscale x x hx (hself x)
    have hd : torusDist x y ≤ Fintype.card ι * layerScale L k Ω' x :=
      torusDist_le_of_layerCorner_eq hgeom' hxy
    have hℓne := (hℓ0 x).ne'
    refine (h₁ (6 * (M * L ^ j)) c x y).trans ?_
    have hle : C / ((6 * (M * L ^ j) : ℕ) : ℝ) * ∑ ν, (circleDist (x ν - y ν) : ℝ) ≤
        (C + 1) * L / M / layerScale L k Ω' x * (Fintype.card ι * layerScale L k Ω' x) :=
      mul_le_mul (hcore x hlx) hd (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (hnn1 x)
    refine hle.trans (le_of_eq ?_)
    rw [show (C + 1) * L / M / layerScale L k Ω' x * (Fintype.card ι * layerScale L k Ω' x) =
      Fintype.card ι * ((C + 1) * L / M) * (layerScale L k Ω' x / layerScale L k Ω' x) by ring,
      div_self hℓne, mul_one]
  refine ⟨hfirst, hsecond, fun x y hxy ↦ ?_⟩
  by_cases hx : coverBump (6 * (M * L ^ j)) c x = 0
  · by_cases hy : coverBump (6 * (M * L ^ j)) c y = 0
    · rw [hx, hy, sub_self, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by linarith)
        (Nat.cast_nonneg L)) (Nat.cast_nonneg M))
    · rw [abs_sub_comm]
      exact hcell y x hxy.symm hy
  · exact hcell x y hxy hx

end BumpBounds

section Corners

open Matrix

/-- **A row of the averaging reads at most `m ℓ(x)^d` sites**: for an averaging `Q` reading the
cell of corner `c` only on its sites, the row of a corner `x` of `Q'` restricted to `S` has at
most `m ℓ(x)^d` nonzero entries (`card_filter_layerCorner_val_fst_eq_le`). -/
theorem card_filter_averageOn_ne_zero_le {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*}
    [Fintype κ] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (x : CornerIndex L k Ω S κ) :
    (#(univ.filter fun u ↦ averageOn S L k Ω Q x u ≠ 0) : ℝ) ≤
      Fintype.card κ * layerScale L k Ω x.1.1 ^ Fintype.card ι :=
  (Nat.cast_le.2 (card_le_card fun u hu ↦ mem_filter.2 ⟨mem_univ _,
    hsupp x.1 u.1 (mem_filter.1 hu).2⟩)).trans (card_filter_layerCorner_val_fst_eq_le hgeom S x.2.1)

/-- **A column of the averaging meets at most `m` corners**: for an averaging `Q` reading the cell
of corner `c` only on its sites, the column of a site `v` of `Q'` restricted to `S` has nonzero
entries only at the corner of `v`, one for each colour
(`card_filter_cornerIndex_val_fst_eq_le`). -/
theorem card_filter_averageOn_apply_ne_zero_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    {κ : Type*} [Fintype κ] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (v : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    #(univ.filter fun z : CornerIndex L k Ω S κ ↦ averageOn S L k Ω Q z v ≠ 0) ≤
      Fintype.card κ :=
  (card_le_card fun z hz ↦ mem_filter.2 ⟨mem_univ _,
    (hsupp z.1 v.1 (mem_filter.1 hz).2).symm⟩).trans (card_filter_cornerIndex_val_fst_eq_le S _)

/-- **The difference of two sandwiches by the averaging**: `Q'G²Q'* - Q' Gₑ Q'*` is the
sandwich `Q'(G² - Gₑ)Q'*` of the difference, `G = Δ⁻¹` the Dirichlet propagator on `S`. -/
theorem cornerGreenSq_sub_averageOn_mul_mul_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (Ge : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ) :
    cornerGreenSq S L k Ω U Q a - averageOn S L k Ω Q * Ge * (averageOn S L k Ω Q)ᴴ =
      averageOn S L k Ω Q * (Ring.inverse (multiscaleOperatorOn S L k Ω U Q a) *
        Ring.inverse (multiscaleOperatorOn S L k Ω U Q a) - Ge) * (averageOn S L k Ω Q)ᴴ := by
  rw [cornerGreenSq, Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc (averageOn S L k Ω Q)]

end Corners

section Weights

/-- **The corner weight from the site weight** (the comparison of the weights of the corner
sandwich in the change of domain (3.97) of T. Bałaban, CMP 99 (1985), 389, p. 412): for scales
`ℓ_x, ℓ_z > 0` with the square-rooted reverse comparison `ℓ_x^{d/2} ≤ q^d ℓ_z^{d/2} e^{d θ ρ}`,
distances `0 ≤ ρ ≤ ρ' + 2d` and rates `t ≥ 0`, `θ ≥ 0` with `t + d θ ≤ t₁`:
`e^{t ρ} / (ℓ_x^{(d+4)/2} ℓ_z^{(d+4)/2}) ≤ q² q^d e^{2 d t₁} ℓ_x^{-d} · (q ℓ_x ℓ_z)⁻² e^{t₁ ρ'}`. -/
theorem exp_mul_div_sqrt_mul_sqrt_le {q lx lz ρ ρ' θ t t₁ : ℝ} {d : ℕ} (hq : 0 < q)
    (hlx : 0 < lx) (hlz : 0 < lz) (hρ0 : 0 ≤ ρ) (hθ : 0 ≤ θ) (ht : 0 ≤ t)
    (htt : t + d * θ ≤ t₁) (hρ : ρ ≤ ρ' + 2 * d)
    (hscale : Real.sqrt (lx ^ d) ≤ q ^ d * Real.sqrt (lz ^ d) * Real.exp (d * θ * ρ)) :
    Real.exp (t * ρ) / (Real.sqrt (lx ^ (d + 4)) * Real.sqrt (lz ^ (d + 4))) ≤
      q ^ 2 * q ^ d * Real.exp (2 * d * t₁) / lx ^ d *
        ((q ^ 2 * lx ^ 2 * lz ^ 2)⁻¹ * Real.exp (t₁ * ρ')) := by
  have ht₁ : 0 ≤ t₁ := by
    have : 0 ≤ (d : ℝ) * θ := mul_nonneg (Nat.cast_nonneg d) hθ
    linarith only [ht, this, htt]
  have hsq : ∀ l : ℝ, 0 < l → Real.sqrt (l ^ (d + 4)) = Real.sqrt (l ^ d) * l ^ 2 :=
    fun l hl ↦ by
      rw [pow_add, Real.sqrt_mul (pow_nonneg hl.le d), show l ^ 4 = (l ^ 2) ^ 2 by ring,
        Real.sqrt_sq (pow_nonneg hl.le 2)]
  have hsx : 0 < Real.sqrt (lx ^ d) := Real.sqrt_pos.2 (pow_pos hlx d)
  have hsz : 0 < Real.sqrt (lz ^ d) := Real.sqrt_pos.2 (pow_pos hlz d)
  have hqd : 0 ≤ q ^ d := pow_nonneg hq.le d
  have hlxd : lx ^ d = Real.sqrt (lx ^ d) * Real.sqrt (lx ^ d) :=
    (Real.mul_self_sqrt (pow_nonneg hlx.le d)).symm
  have hA : Real.exp (t * ρ) / (Real.sqrt (lx ^ d) * lx ^ 2 * (Real.sqrt (lz ^ d) * lz ^ 2)) ≤
      q ^ d * Real.exp (d * θ * ρ) * Real.exp (t * ρ) / (lx ^ d * lx ^ 2 * lz ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos hsx (pow_pos hlx 2)) (mul_pos hsz (pow_pos hlz 2)))
      (mul_pos (mul_pos (pow_pos hlx d) (pow_pos hlx 2)) (pow_pos hlz 2))]
    calc Real.exp (t * ρ) * (lx ^ d * lx ^ 2 * lz ^ 2)
        = Real.exp (t * ρ) * lx ^ 2 * lz ^ 2 * Real.sqrt (lx ^ d) * Real.sqrt (lx ^ d) := by
          linear_combination (Real.exp (t * ρ) * lx ^ 2 * lz ^ 2) * hlxd
      _ ≤ Real.exp (t * ρ) * lx ^ 2 * lz ^ 2 * Real.sqrt (lx ^ d) *
            (q ^ d * Real.sqrt (lz ^ d) * Real.exp (d * θ * ρ)) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = q ^ d * Real.exp (d * θ * ρ) * Real.exp (t * ρ) *
            (Real.sqrt (lx ^ d) * lx ^ 2 * (Real.sqrt (lz ^ d) * lz ^ 2)) := by ring
  have hexp : Real.exp (d * θ * ρ) * Real.exp (t * ρ) ≤
      Real.exp (2 * d * t₁) * Real.exp (t₁ * ρ') := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right htt hρ0
    rw [add_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hρ ht₁
    rw [mul_add] at h2
    linarith only [h1, h2]
  have hq2 : q ^ 2 * (q ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hq.ne')
  rw [hsq lx hlx, hsq lz hlz]
  calc Real.exp (t * ρ) / (Real.sqrt (lx ^ d) * lx ^ 2 * (Real.sqrt (lz ^ d) * lz ^ 2))
      ≤ q ^ d * Real.exp (d * θ * ρ) * Real.exp (t * ρ) / (lx ^ d * lx ^ 2 * lz ^ 2) := hA
    _ = q ^ d * (Real.exp (d * θ * ρ) * Real.exp (t * ρ)) / (lx ^ d * lx ^ 2 * lz ^ 2) := by
        ring
    _ ≤ q ^ d * (Real.exp (2 * d * t₁) * Real.exp (t₁ * ρ')) / (lx ^ d * lx ^ 2 * lz ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hqd)
          (mul_pos (mul_pos (pow_pos hlx d) (pow_pos hlx 2)) (pow_pos hlz 2)).le
    _ = q ^ d * (Real.exp (2 * d * t₁) * Real.exp (t₁ * ρ')) / (lx ^ d * lx ^ 2 * lz ^ 2) *
          (q ^ 2 * (q ^ 2)⁻¹) := by rw [hq2, mul_one]
    _ = q ^ 2 * q ^ d * Real.exp (2 * d * t₁) / lx ^ d *
          ((q ^ 2 * lx ^ 2 * lz ^ 2)⁻¹ * Real.exp (t₁ * ρ')) := by ring

open Filter Topology in
/-- **The three bounds of the remainder of (3.95) are eventually small** (the choice of `M` large
in Theorem 3.9 of T. Bałaban, CMP 99 (1985), 389, p. 413): for rates `r₁, r₂ > 0`, `L > 0` and
any constants there is `M₁` such that for `M ≥ M₁`
`c₁ e^{-r₁ (M - 1) / L} + c₂ (X / M + e^{-r₂ (2M / (5L) - 2)}) + c₃ L² / M < 1 / 2`. -/
theorem exists_forall_ge_mul_exp_add_lt_half {c₁ r₁ c₂ X r₂ c₃ L : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hL : 0 < L) :
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) +
        c₂ * (X / M + Real.exp (-(r₂ * (2 * (M : ℝ) / (5 * L) - 2)))) + c₃ * L ^ 2 / M <
      1 / 2 := by
  have hM : Tendsto (fun M : ℕ ↦ (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hM
  have hexp : ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
      Tendsto (fun M ↦ Real.exp (-(f M))) atTop (𝓝 0) := fun f hf ↦
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hf
  have h1 : Tendsto (fun M : ℕ ↦ r₁ * (((M : ℝ) - 1) / L)) atTop atTop :=
    Tendsto.congr (fun M ↦ by ring)
      (((hM.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop
        (𝓝 (-1)))).atTop_div_const hL).const_mul_atTop hr₁)
  have h2 : Tendsto (fun M : ℕ ↦ r₂ * (2 * (M : ℝ) / (5 * L) - 2)) atTop atTop :=
    Tendsto.congr (fun M ↦ by ring)
      ((((hM.const_mul_atTop two_pos).atTop_div_const (by positivity : (0 : ℝ) < 5 * L)).atTop_add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (-2 : ℝ)) atTop (𝓝 (-2)))).const_mul_atTop
        hr₂)
  have hT := (((hexp _ h1).const_mul c₁).add ((((hinv.const_mul X).add (hexp _ h2)).const_mul
    c₂))).add (hinv.const_mul (c₃ * L ^ 2))
  simp only [mul_zero, add_zero] at hT
  have hT' : Tendsto (fun M : ℕ ↦ c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) +
      c₂ * (X / M + Real.exp (-(r₂ * (2 * (M : ℝ) / (5 * L) - 2)))) + c₃ * L ^ 2 / M) atTop
      (𝓝 0) := hT.congr fun M ↦ by ring
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((tendsto_order.1 hT').2 (1 / 2) (by norm_num))
  exact ⟨M₁, hM₁⟩

/-- **The weight `w_t` of (3.95)–(3.96) is submultiplicative** (T. Bałaban, CMP 99 (1985), 389,
p. 411; `w_t` is weaker than the weighted norm of (3.48)): for scales `s_x, s_y > 0`, `s_z ≥ 0`,
a rate `t ≥ 0` and `a ≤ b + c` (the triangle inequality of the distance):
`(s_z / s_x) e^{t a} ≤ (s_y / s_x) e^{t b} · (s_z / s_y) e^{t c}`, in `ℝ≥0`. -/
theorem toNNReal_div_mul_exp_le_mul {sx sy sz a b c t : ℝ} (hx : 0 < sx) (hy : 0 < sy)
    (hz : 0 ≤ sz) (ht : 0 ≤ t) (habc : a ≤ b + c) :
    (sz / sx * Real.exp (t * a)).toNNReal ≤
      (sy / sx * Real.exp (t * b)).toNNReal * (sz / sy * Real.exp (t * c)).toNNReal := by
  rw [← Real.toNNReal_mul (mul_nonneg (div_nonneg hy.le hx.le) (Real.exp_pos _).le)]
  refine Real.toNNReal_le_toNNReal ?_
  have e : sy / sx * Real.exp (t * b) * (sz / sy * Real.exp (t * c)) =
      sy / sy * (sz / sx * Real.exp (t * (b + c))) := by
    rw [mul_add, Real.exp_add]
    ring
  rw [e, div_self hy.ne', one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habc ht))
    (div_nonneg hz hx.le)

end Weights

section CornerSandwich

open Matrix SimpleGraph
open scoped NNReal

/-- **The weight of the corners from the weight of their sites** (the comparison of the corner
sandwich of the change of domain (3.97), T. Bałaban, CMP 99 (1985), 389, p. 412): for a multiscale
geometry with the separation `ϱ > 1`, rates `0 ≤ t` with `t + d log L / (ϱ - 1) ≤ t₁`, and sites
`u`, `v` in the cells of the corners `x`, `z`:
`e^{t ρ(x, z)} / (ℓ(x) ℓ(z))^{(d+4)/2} ≤ L² L^d e^{2 d t₁} ℓ(x)^{-d} (L ℓ(u) ℓ(v))⁻² e^{t₁ ρ(u, v)}`
(`exp_mul_div_sqrt_mul_sqrt_le` with `sqrt_layerScale_pow_le`, `layerScale_layerCorner` and
`layerDist_layerCorner_le`). -/
theorem exp_mul_layerDist_div_sqrt_mul_sqrt_le {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    {t t₁ : ℝ} (ht : 0 ≤ t) (htt : t + Fintype.card ι * (Real.log L / (ϱ - 1)) ≤ t₁)
    {x z u v : ι → ZMod n} (hu : layerCorner L k Ω u = x) (hv : layerCorner L k Ω v = z) :
    Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω x z) /
      (Real.sqrt (layerScale L k Ω x ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω z ^ (Fintype.card ι + 4))) ≤
    (L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι * Real.exp (2 * Fintype.card ι * t₁) /
        layerScale L k Ω x ^ Fintype.card ι *
      (((L : ℝ) ^ 2 * layerScale L k Ω u ^ 2 * layerScale L k Ω v ^ 2)⁻¹ *
        Real.exp (t₁ * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω u v)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlu : layerScale L k Ω u = layerScale L k Ω x := by rw [← hu, layerScale_layerCorner hgeom]
  have hlv : layerScale L k Ω v = layerScale L k Ω z := by rw [← hv, layerScale_layerCorner hgeom]
  have hdu := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block u
  have hdv := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block v
  rw [hu] at hdu
  rw [hv] at hdv
  rw [hlu, hlv]
  refine exp_mul_div_sqrt_mul_sqrt_le (Nat.cast_pos.2 hL0) (layerScale_pos hL0 _)
    (layerScale_pos hL0 _) (layerDist_nonneg hL0' _ _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hgeom.one_le)) (by linarith only [hϱ])) ht
    htt ?_ ?_
  · have h1 := layerDist_triangle (G := addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L := (L : ℝ)) (k := k) (Ω := Ω) torus_connected hL0' x u z
    have h2 := layerDist_triangle (G := addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L := (L : ℝ)) (k := k) (Ω := Ω) torus_connected hL0' u v z
    have h3 := layerDist_comm (G := addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L := (L : ℝ)) (k := k) (Ω := Ω) hL0' v z
    linarith only [h1, h2, h3, hdu, hdv]
  · have h := sqrt_layerScale_pow_le hgeom hϱ hsep (Fintype.card ι) z x
    rwa [layerDist_comm hL0' z x] at h

/-- **The change of domain (3.97) on the corners, from the sites** (T. Bałaban, CMP 99 (1985),
389, p. 412: the operator `□̃ Q'(G'² - G'²_□)Q'*` read against the cutoff `h_□`): for a multiscale
geometry with the separation `ϱ > 1`, an averaging `Q` reading each cell only on its sites with
entries at most `1`, a set `T`, a function `g` and rates `0 ≤ t` with
`t + d log L / (ϱ - 1) ≤ t₁`, if the sandwich `Z (Δ⁻¹Δ⁻¹ - Gₑ) Y` between the sites whose corner
lies in `T` and the sites whose corner carries `g ≠ 0` has
`∑_y (L ℓ(x) ℓ(y))⁻² e^{t₁ ρ(x, y)} |·(x, y)| ≤ η` (`Δ` the operator on the torus), then at every
corner `x`, with `□ = diag 1_T` on the corners,
`∑_{z, g(z) ≠ 0} e^{t ρ(x, z)} (ℓ(x) ℓ(z))^{-(d+4)/2} |(□ (Q'Δ⁻¹Δ⁻¹Q'* - Q'GₑQ'*))(x, z)|
≤ m² L² L^d e^{2 d t₁} η`
(`Matrix.sum_ite_mul_norm_cutoffDiagonal_mul_mul_conjTranspose_apply_le` with the cell counts
`card_filter_averageOn_ne_zero_le`, `card_filter_averageOn_apply_ne_zero_le` and the weights
`exp_mul_layerDist_div_sqrt_mul_sqrt_le`). -/
theorem sum_ite_exp_mul_norm_cutoffDiagonal_mul_cornerGreenSq_sub_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (a : ℝ) (Ge : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (T : Finset (ι → ZMod n)) (g : (ι → ZMod n) → ℝ) {t t₁ η : ℝ} (ht : 0 ≤ t)
    (htt : t + Fintype.card ι * (Real.log L / (ϱ - 1)) ≤ t₁) (hη : 0 ≤ η)
    (hM : (weightedRowNorm (fun u y : {x : (ι → ZMod n) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        (⟨((L : ℝ) ^ 2 * layerScale L k Ω u.1.1 ^ 2 * layerScale L k Ω y.1.1 ^ 2)⁻¹ *
          Real.exp (t₁ * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω u.1.1 y.1.1),
          mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (cutoffDiagonal (fun u : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          if layerCorner L k Ω u.1.1 ∈ T then (1 : ℝ) else 0) *
          (Ring.inverse (multiscaleOperatorOn univ L k Ω U Q a) *
            Ring.inverse (multiscaleOperatorOn univ L k Ω U Q a) - Ge) *
          cutoffDiagonal (fun v : {x : (ι → ZMod n) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
            if g (layerCorner L k Ω v.1.1) ≠ 0 then (1 : ℝ) else 0)) : ℝ) ≤ η)
    (x : CornerIndex L k Ω univ κ) :
    ∑ z : CornerIndex L k Ω univ κ, (if g z.1.1 ≠ 0 then Real.exp (t * layerDist (addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x.1.1 z.1.1) /
        (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
      ‖(cutoffDiagonal (fun y : CornerIndex L k Ω univ κ ↦ if y.1.1 ∈ T then (1 : ℝ) else 0) *
        (cornerGreenSq univ L k Ω U Q a - averageOn univ L k Ω Q * Ge *
          (averageOn univ L k Ω Q)ᴴ)) x z‖ ≤
      (Fintype.card κ : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι *
        Real.exp (2 * Fintype.card ι * t₁)) * η := by
  have hL0 : 0 < L := hgeom.one_le
  have hlx := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
  have hlxd : 0 < layerScale L k Ω x.1.1 ^ Fintype.card ι := pow_pos hlx _
  have hC0 : 0 ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι * Real.exp (2 * Fintype.card ι * t₁) :=
    by positivity
  rw [cornerGreenSq_sub_averageOn_mul_mul_eq]
  have hrow : ∀ u, averageOn univ L k Ω Q x u ≠ 0 → ∑ v, ((L : ℝ) ^ 2 *
      layerScale L k Ω u.1.1 ^ 2 * layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t₁ * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω u.1.1
        v.1.1) * ‖(cutoffDiagonal (fun u : {x : (ι → ZMod n) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
          if layerCorner L k Ω u.1.1 ∈ T then (1 : ℝ) else 0) *
          (Ring.inverse (multiscaleOperatorOn univ L k Ω U Q a) *
            Ring.inverse (multiscaleOperatorOn univ L k Ω U Q a) - Ge) *
          cutoffDiagonal (fun v : {x : (ι → ZMod n) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
            if g (layerCorner L k Ω v.1.1) ≠ 0 then (1 : ℝ) else 0)) u v‖ ≤ η := fun u _ ↦ by
    have h := (NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := fun u y : {x : (ι → ZMod n) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        (⟨((L : ℝ) ^ 2 * layerScale L k Ω u.1.1 ^ 2 * layerScale L k Ω y.1.1 ^ 2)⁻¹ *
          Real.exp (t₁ * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω u.1.1 y.1.1),
          mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le⟩ : ℝ≥0)) u)).trans hM
    push_cast at h
    exact h
  have key := sum_ite_mul_norm_cutoffDiagonal_mul_mul_conjTranspose_apply_le
    (averageOn univ L k Ω Q) (Ring.inverse (multiscaleOperatorOn univ L k Ω U Q a) *
      Ring.inverse (multiscaleOperatorOn univ L k Ω U Q a) - Ge) (fun x u ↦ hent x.1 u.1)
    (e := fun y : CornerIndex L k Ω univ κ ↦ if y.1.1 ∈ T then (1 : ℝ) else 0)
    (fun y ↦ by split_ifs <;> norm_num)
    (r := fun u : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
      if layerCorner L k Ω u.1.1 ∈ T then (1 : ℝ) else 0)
    (s := fun v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
      if g (layerCorner L k Ω v.1.1) ≠ 0 then (1 : ℝ) else 0)
    (p := fun z : CornerIndex L k Ω univ κ ↦ g z.1.1 ≠ 0)
    (W := fun x z : CornerIndex L k Ω univ κ ↦ Real.exp (t * layerDist (addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x.1.1 z.1.1) /
        (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))))
    (fun _ _ ↦ by positivity)
    (w := fun u v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
      ((L : ℝ) ^ 2 * layerScale L k Ω u.1.1 ^ 2 * layerScale L k Ω v.1.1 ^ 2)⁻¹ *
        Real.exp (t₁ * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω u.1.1 v.1.1))
    (fun _ _ ↦ by positivity)
    (fun v ↦ card_filter_averageOn_apply_ne_zero_le hsupp univ v) x
    (c := (L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι * Real.exp (2 * Fintype.card ι * t₁) /
      layerScale L k Ω x.1.1 ^ Fintype.card ι)
    (div_nonneg hC0 hlxd.le) hη
    (fun hx u hu ↦ by
      have hxT : x.1.1 ∈ T := by
        by_contra hn
        exact hx (ite_eq_right hn)
      change (if layerCorner L k Ω u.1.1 ∈ T then (1 : ℝ) else 0) = 1
      rw [hsupp x.1 u.1 hu]
      exact ite_eq_left hxT)
    (fun z v hz hv ↦ by
      rw [hsupp z.1 v.1 hv]
      exact ite_eq_left hz)
    (fun z u v _ hu hv ↦ exp_mul_layerDist_div_sqrt_mul_sqrt_le hgeom hϱ hsep ht htt
      (hsupp x.1 u.1 hu) (hsupp z.1 v.1 hv)) hrow
  refine key.trans ?_
  have hcnt := card_filter_averageOn_ne_zero_le hgeom hsupp univ x
  have hκη : 0 ≤ (Fintype.card κ : ℝ) * ((L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι *
      Real.exp (2 * Fintype.card ι * t₁) / layerScale L k Ω x.1.1 ^ Fintype.card ι * η) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (div_nonneg hC0 hlxd.le) hη)
  calc _ ≤ (Fintype.card κ * layerScale L k Ω x.1.1 ^ Fintype.card ι) *
        ((Fintype.card κ : ℝ) * ((L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι *
          Real.exp (2 * Fintype.card ι * t₁) / layerScale L k Ω x.1.1 ^ Fintype.card ι * η)) :=
        mul_le_mul_of_nonneg_right hcnt hκη
    _ = (Fintype.card κ : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι *
          Real.exp (2 * Fintype.card ι * t₁)) * η *
          (layerScale L k Ω x.1.1 ^ Fintype.card ι / layerScale L k Ω x.1.1 ^ Fintype.card ι) := by
        ring
    _ = _ := by rw [div_self hlxd.ne', mul_one]

end CornerSandwich

section CubePieces

open Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

/-- **The three pieces of the change of domain at a cube of the print (the second sum of
(3.95)), in the weights of the global geometry** (T. Bałaban, CMP 99 (1985), 389, (3.42) and
(3.89) read for the step of p. 412, at the family `𝒟` of p. 408 with the corrected localisation
`Ω_n ∩ B_n`). Weaker than Theorem 3.9 (which assumes only `M` large and (3.35)): the plaquette
class `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` in the place of (3.35); `0 < k` (for the separation
`hDS.separated 0 hk` of the first layer); `ν₁ L^k ≤ L^k N` (`ν₁` the lattice size `νg` of the
local gauge `exists_local_gauge_of_norm_plaquette_le`). Under the other hypotheses of Theorem 3.9:
for `L ≥ 2` and `a > 0` there are `B₁, B₂ ≥ 0`, `C₁ > 0`, `C₂ ≥ 0`, a rate `t₀ > 0`,
`ϱ₁`, `ε₁ > 0` and `ν₁`, depending on `d`, the number of colours, `L` and `a` only, such that
at every cube `c ∈ 𝒟_j` and `0 ≤ t ≤ t₀`, on the sites of the torus and with `ρ` the layer
distance of `Ω`: the global propagator `Δ⁻¹` and the local one `Gₑ = chartInverse σ Δ_□` have
`∑_y ℓ(y)⁻² e^{t ρ(x, y)} |·(x, y)| ≤ B₁ √m`, and the defect `⁅χ, Δ⁆ Gₑ χ` at the bump `χ` of
radius `6 M L^j` has `∑_y (ℓ(x) / ℓ(y))² e^{t ρ(x, y)} |·(x, y)| ≤
(d (1 + L²) C₁ L / M + d C₂ L² / M² + a d C₁ L / M) B₂ √m`
(`exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le` at `Ω` with `S` the torus and at
the localized sequence, `exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le` with the
bounds `exists_coverBump_cutoff_bounds`, read in the global weights). -/
theorem exists_weightedRowNorm_exp_coverBump_pieces_le (ι : Type*) [Fintype ι] [LinearOrder ι]
    (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ B₁ B₂ C₁ C₂ t₀ ϱ₁ ε₁ : ℝ, ∃ ν₁ : ℕ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧ 0 < t₀ ∧
      0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → 3 ≤ M →
      13 * Fintype.card ι * M * L < ϱ → ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M →
      M₀ ∣ A → ν₁ * L ^ k ≤ towerSize L N k →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ c ∈ coverCentres L N k M Ω j,
      ∀ (Ωc : ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ n, Ωc n = Ω n ∩
        torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) →
      ∀ (σ : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωc 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
    let Δ := multiscaleOperatorOn univ L k Ω U
      (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)) a
    let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc U
      (cellKernelMatrix L k Ωc (gaugeAverageKernel L N k F k Ωc U)) a
    let χ := fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ coverBump (6 * (M * L ^ j)) c x.1.1
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (Ring.inverse Δ) : ℝ) ≤ B₁ * Real.sqrt (Fintype.card κ) ∧
    (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse σ Δl) : ℝ) ≤ B₁ * Real.sqrt (Fintype.card κ) ∧
    (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω u.1.1 / layerScale L k Ω v.1.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))))
          (L : ℝ) k Ω u.1.1 v.1.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl * cutoffDiagonal χ) : ℝ) ≤
      (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
        Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 +
        a * (Fintype.card ι * (C₁ * L / M))) * (B₂ * Real.sqrt (Fintype.card κ)) := by
  have h := exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at h
  delta _root_.id at h
  obtain ⟨γ, εc, ϱc, hγ, hεc, Hc⟩ := h
  have hL1 : 1 ≤ L := by omega
  obtain ⟨εg, hεg, Cg, hCg, ϱg, νg, Hg⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) hL1 (3 * comparisonRadius (Fintype.card ι) L)
  obtain ⟨B₁, t₁, ϱa, α₁, hB₁, ht₁, hα₁, h₁⟩ :=
    exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨B₂, t₂, ϱb, α₂, hB₂, ht₂, -, hα₂, h₂⟩ :=
    exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨C₁, C₂, hC₁, hC₂, hcut⟩ := exists_coverBump_cutoff_bounds (ι := ι)
  have hgac0 : 0 ≤ gaugeAverageConst (Fintype.card ι) := by
    simp only [gaugeAverageConst]; positivity
  refine ⟨B₁, B₂, C₁, C₂, min t₁ t₂, max (max ϱa ϱb) (max ϱc ϱg),
    min εc (min εg (min α₁ α₂ / (Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1))),
    νg, hB₁, hB₂, hC₁, hC₂, lt_min ht₁ ht₂,
    lt_min hεc (lt_min hεg (div_pos (lt_min hα₁ hα₂) (by positivity))),
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hM3 hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν F hF U ε hε hεε hU j
      hjk hmarg c hc Ωc hΩc σ hσ ↦ ?_⟩
  intro Δ Δl χ t ht htt
  have hL0 : 0 < L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hM : 0 < M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hgeom := hΩ.isMultiscaleGeometry
  have hΩc' : Ωc = fun n ↦ Ω n ∩ torusBox (c - fun _ ↦
      (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n) :=
    funext hΩc
  have hgrid := (mem_coverCentres.1 hc).1
  have hDS : IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) Ωc := by
    rw [hΩc']
    exact isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A hgrid hmarg
  have hgeoml := hDS.isMultiscaleGeometry
  have hsub : ∀ n, Ωc n ⊆ Ω n := fun n ↦ by
    rw [hΩc n]
    exact inter_subset_left
  have hmin : max (max ϱa ϱb) (max ϱc ϱg) ≤ min ϱ (min (2 * A) M) := le_min hϱ (le_min hA hM')
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR
    linarith only [h1, h2, h4, hϱ13]
  have hsepg : ∀ ϱ', ϱ' ≤ max (max ϱa ϱb) (max ϱc ϱg) → ∀ j', 1 ≤ j' → j' < k →
      ∀ x ∉ Ω j', ∀ y ∈ Ω (j' + 1), ϱ' * (L : ℝ) ^ j' < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun ϱ' h' j' hj hjk' x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h'.trans hϱ)
      (by positivity)) (hΩ.separated_of_one_le j' hj hjk' x hx y hy)
  have hsepl : ∀ ϱ', ϱ' ≤ max (max ϱa ϱb) (max ϱc ϱg) → ∀ j', 1 ≤ j' → j' < k →
      ∀ x ∉ Ωc j', ∀ y ∈ Ωc (j' + 1), ϱ' * (L : ℝ) ^ j' < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun ϱ' h' j' hj hjk' x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h'.trans hmin)
      (by positivity)) (hDS.separated_of_one_le j' hj hjk' x hx y hy)
  have hdir : ∀ ϱ', ϱ' ≤ max (max ϱa ϱb) (max ϱc ϱg) → ∀ x ∉ Ωc 0, ∀ y ∈ Ωc 1,
      ϱ' < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y := fun ϱ' h' x hx y hy ↦ by
    have h := hDS.separated 0 hk x hx y hy
    simp only [pow_zero, mul_one] at h
    exact lt_of_le_of_lt (h'.trans hmin) h
  have hUl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        ε / layerScale L k Ωc p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR
        (Nat.findGreatest_mono_left (fun n hn ↦ hsub n hn) k)) 2))
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  have hεc' : ε ≤ εc := hεε.trans (min_le_left _ _)
  have hεg' : ε ≤ εg := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεα : ε ≤ min α₁ α₂ / (Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1) :=
    hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hαδ : Cg * ε + 1 * gaugeAverageConst (Fintype.card ι) * ((L : ℝ) ^ 2 * ε) ≤
      min α₁ α₂ := by
    have hpos : (0 : ℝ) < Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1 := by
      positivity
    have h1 := (le_div_iff₀ hpos).1 hεα
    have h2 : 0 ≤ ε * 1 := by linarith
    linarith
  have hϱaX : ϱa ≤ max (max ϱa ϱb) (max ϱc ϱg) := (le_max_left _ _).trans (le_max_left _ _)
  have hϱbX : ϱb ≤ max (max ϱa ϱb) (max ϱc ϱg) := (le_max_right _ _).trans (le_max_left _ _)
  have hϱcX : ϱc ≤ max (max ϱa ϱb) (max ϱc ϱg) := (le_max_left _ _).trans (le_max_right _ _)
  have hϱgX : ϱg ≤ max (max ϱa ϱb) (max ϱc ϱg) := (le_max_right _ _).trans (le_max_right _ _)
  have hQg := Hc N k k Ω hgeom le_rfl (hsepg ϱc hϱcX) o ho ho' F hF U ε hε hεc' hU
  have hQl := Hc N k k Ωc hgeoml le_rfl (hsepl ϱc hϱcX) o ho ho' F hF U ε hε hεc' hUl
  have hδ : 0 ≤ 1 * gaugeAverageConst (Fintype.card ι) * ((L : ℝ) ^ 2 * ε) := by positivity
  -- the global propagator
  have hG : (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
      (Ring.inverse (multiscaleOperatorOn univ L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)) a)) : ℝ) ≤
      B₁ * Real.sqrt (Fintype.card κ) := by
    have hG0 : (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N k)) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω
            (gaugeAverageKernel L N k F k Ω U)) a).submatrix Subtype.val Subtype.val)) : ℝ) ≤
        B₁ * Real.sqrt (Fintype.card κ) :=
      h₁ (towerSize L N k) k Ω hgeom (hsepg ϱa hϱaX) univ
        (fun x hx ↦ absurd (mem_univ x) hx) o ho ho' U _ _ hQg.1 hδ hQg.2 (Cg * ε)
        (mul_nonneg hCg hε) (hαδ.trans (min_le_left _ _)) (fun x _ ↦ by
          obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k Ω hgeom.nested (hsepg ϱg hϱgX) hν U ε
            hε hεg' hU x
          exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩) t ht
        (htt.trans (min_le_left _ _))
    generalize cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U) = Q at hG0 ⊢
    exact weightedRowNorm_exp_ringInverse_multiscaleOperatorOn_univ_le U Q a t _ hG0
  -- the local propagator, read in the global weights
  have hGe : (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
      (chartInverse σ (multiscaleOperatorOn (Ωc 0) L k Ωc U
        (cellKernelMatrix L k Ωc (gaugeAverageKernel L N k F k Ωc U)) a)) : ℝ) ≤
      B₁ * Real.sqrt (Fintype.card κ) := by
    have hGe0 : (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N k)) × κ ↦
        (⟨(layerScale L k Ωc y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ωc r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ωc 0} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ωc U (cellKernelMatrix L k Ωc
            (gaugeAverageKernel L N k F k Ωc U)) a).submatrix Subtype.val Subtype.val)) : ℝ) ≤
        B₁ * Real.sqrt (Fintype.card κ) :=
      h₁ (towerSize L N k) k Ωc hgeoml (hsepl ϱa hϱaX) (Ωc 0) (hdir ϱa hϱaX) o ho
        ho' U _ _ hQl.1 hδ hQl.2 (Cg * ε) (mul_nonneg hCg hε) (hαδ.trans (min_le_left _ _))
        (fun x _ ↦ by
          obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k Ωc hgeoml.nested (hsepl ϱg hϱgX) hν U
            ε hε hεg' hUl x
          exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩) t ht
        (htt.trans (min_le_left _ _))
    generalize cellKernelMatrix L k Ωc (gaugeAverageKernel L N k F k Ωc U) = Q at hGe0 ⊢
    exact weightedRowNorm_exp_chartInverse_le_of_subset hL1 hsub U Q a ht σ hσ hGe0
  -- the defect, by (3.89) at the localized sequence with the bump bounds
  have hr₀ : 5 * (M * L ^ j) ≤ patchRadius L M A j 0 := by
    simp only [patchRadius, Nat.zero_le, ↓reduceIte]
    omega
  have hm3 : 3 ≤ M * L ^ j := le_trans hM3 (Nat.le_mul_of_pos_right M (pow_pos hL0 _))
  have hn36 : 36 * (M * L ^ j) + 20 ≤ 5 * towerSize L N k := by omega
  have hcb := hcut hΩ hM hϱ13 h0 hjk hc hn36 Ωc hgeoml hsub
  have hlayc : ∀ x, coverBump (6 * (M * L ^ j)) c x ≠ 0 → layer k Ωc x = layer k Ω x ∧ ∀ μ,
      layer k Ωc (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k Ωc (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1) := by
    rw [hΩc']
    exact fun x hx ↦ hΩ.layer_inter_patchBox_eq_of_coverBump_ne_zero hM3 hϱ8 hc hmarg hx
  have hD := weightedRowNorm_exp_lie_chartInverse_le_of_layer_eq hgeom hgeoml hsub F U a ht
    hlayc σ hσ (h₂ (towerSize L N k) k Ωc hgeoml (hsepl ϱb hϱbX) (Ωc 0) (hdir ϱb hϱbX) o ho
      ho' U _ _ hQl.1 hδ hQl.2 (Cg * ε) (mul_nonneg hCg hε) (hαδ.trans (min_le_right _ _))
      (fun x _ ↦ by
        obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k Ωc hgeoml.nested (hsepl ϱg hϱgX) hν U ε
          hε hεg' hUl x
        exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩) t ht
      (htt.trans (min_le_right _ _))
      (fun z ↦ coverBump (6 * (M * L ^ j)) c z) (C₁ * L / M)
      (Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2) (Fintype.card ι * (C₁ * L / M))
      (fun x ↦ by
        rw [abs_of_nonneg (coverBump_nonneg _ _ _)]
        exact coverBump_le_one _ _ _) hcb.1 hcb.2.1 hcb.2.2)
  exact ⟨hG, hGe, hD⟩

/-- **The change of domain of `G'²` at a cube of the print, on the sites** (T. Bałaban, CMP 99
(1985), 389, the second sum of (3.95), p. 411). Weaker than Theorem 3.9 (which assumes only `M`
large and (3.35)): the plaquette class in the place of (3.35); `0 < k` (for the separation
`hDS.separated 0 hk` of the first layer); `ν₁ L^k ≤ L^k N` (`ν₁` the lattice size `νg` of
`exists_local_gauge_of_norm_plaquette_le`); the small factor `X / M + e^{-c M / L}` (the defect
gives `X / M`, the separation `e^{-c M / L}`) in the place of the print's
`e^{-2δ₀ M} ≤ (2δ₀ M)⁻¹`. The object is the piece `□̃ (G'² - G'²_□)` of the second sum of (3.95)
with the global `G'` (p. 411), not the difference (3.97) of the localized propagators `G'_{□,0}`
and `G'_□` (p. 412). Under the other hypotheses of Theorem 3.9:
for `L ≥ 2` and `a > 0` there are `B, X ≥ 0`, a rate `t₀ > 0`, `ϱ₁`, `ε₁ > 0` and `ν₁`, depending on
`d`, the number of colours, `L` and `a` only, such that for every cube `c ∈ 𝒟_j`, with `Z = diag r`
the indicator of the sites whose cell corner lies in `□̃ = c + [-2ML^j, 2ML^j)^ι`, `Y = diag s` the
indicator of the sites whose cell corner carries a nonzero cutoff `h_□`, `G = Δ⁻¹` and
`Gₑ = chartInverse σ Δ_□`, and `0 ≤ t ≤ t₀`:
`∑_y (L ℓ(x) ℓ(y))⁻² e^{t ρ(x, y)} |(Z (G² - Gₑ²) Y)(x, y)|
≤ 2 B² (X / M + e^{-2 t₀ (2M / (5L) - 2)})`
(`Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_scale` with the pieces
`exists_weightedRowNorm_exp_coverBump_pieces_le`, the one-piece identity
`exists_ringInverse_mul_coverBump_sq_sub_eq`, the comparison of scales
`layerScale_le_mul_exp_layerDist`, and the separation
`IsDomainSequence.two_mul_div_sub_two_le_layerDist_of_coverBump_ne_one`). -/
theorem exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le (ι : Type*) [Fintype ι]
    [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B X t₀ ϱ₁ ε₁ : ℝ, ∃ ν₁ : ℕ, 0 ≤ B ∧ 0 ≤ X ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → 3 ≤ M →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ → ϱ₁ ≤ ϱ →
      ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M →
      M₀ ∣ A → ν₁ * L ^ k ≤ towerSize L N k →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ c ∈ coverCentres L N k M Ω j,
      ∀ (Ωc : ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ n, Ωc n = Ω n ∩
        torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) →
      ∀ (σ : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωc 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
    let Δ := multiscaleOperatorOn univ L k Ω U
      (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)) a
    let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc U
      (cellKernelMatrix L k Ωc (gaugeAverageKernel L N k F k Ωc U)) a
    let r := fun u : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
      if layerCorner L k Ω u.1.1 ∈ torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) :
        ZMod (towerSize L N k))) (2 * (2 * (M * L ^ j))) then (1 : ℝ) else 0
    let s := fun v : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
      if coverCutoff L N k M Ω j c (layerCorner L k Ω v.1.1) ≠ 0 then (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun u y : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨((L : ℝ) ^ 2 * layerScale L k Ω u.1.1 ^ 2 * layerScale L k Ω y.1.1 ^ 2)⁻¹ *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 y.1.1),
          mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (cutoffDiagonal r * (Ring.inverse Δ * Ring.inverse Δ -
          chartInverse σ Δl * chartInverse σ Δl) * cutoffDiagonal s) : ℝ) ≤
      2 * B * B * (X / M + Real.exp (-(2 * t₀ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨B₁, B₂, C₁, C₂, t₃, ϱ₃, ε₃, ν₃, hB₁, hB₂, hC₁, hC₂, ht₃, hε₃, H3⟩ :=
    exists_weightedRowNorm_exp_coverBump_pieces_le ι κ hL ha
  obtain ⟨ϱ₄, ε₄, hε₄, H4⟩ := exists_ringInverse_mul_coverBump_sq_sub_eq ι κ hL ha
  have hB₂m : 0 ≤ B₂ * Real.sqrt (Fintype.card κ) := mul_nonneg hB₂ (Real.sqrt_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 2 + a * (Fintype.card ι * (C₁ * L))) *
      (B₂ * Real.sqrt (Fintype.card κ)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨B₁ * Real.sqrt (Fintype.card κ), X, t₃ / 4,
    max (max ϱ₃ ϱ₄) (8 * Real.log L / t₃ + 2), min ε₃ ε₄, ν₃,
    mul_nonneg hB₁ (Real.sqrt_nonneg _), hX0, by positivity, lt_min hε₃ hε₄,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hM3 hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν F hF U ε hε hεε hU j
      hjk hmarg c hc Ωc hΩc σ hσ ↦ ?_⟩
  intro Δ Δl r s t ht htt
  have hL0 : 0 < L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hM : 0 < M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hgeom := hΩ.isMultiscaleGeometry
  have hϱ3 : ϱ₃ ≤ max (max ϱ₃ ϱ₄) (8 * Real.log L / t₃ + 2) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hϱ4 : ϱ₄ ≤ max (max ϱ₃ ϱ₄) (8 * Real.log L / t₃ + 2) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hϱθ : 8 * Real.log L / t₃ + 2 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLR
  have hϱ1 : 1 < ϱ := by
    have : 0 ≤ 8 * Real.log L / t₃ := by positivity
    linarith
  -- the three pieces at the rate `t₃` and the one-piece identity
  have hP := H3 N k M M₀ A ϱ Ω hΩ h0 hk hM3 hϱ13 (hϱ3.trans hϱ) (hϱ3.trans hA) (hϱ3.trans hM')
    hM₀N hM₀M hM₀A hν F hF U ε hε (hεε.trans (min_le_left _ _)) hU j hjk hmarg c hc Ωc hΩc σ hσ
    t₃ ht₃.le le_rfl
  have hT4 := (H4 N k M M₀ A ϱ Ω hΩ h0 hM hϱ13 (hϱ4.trans hϱ) (hϱ4.trans hA) (hϱ4.trans hM')
    hM₀N hM₀M hM₀A F hF U ε hε (hεε.trans (min_le_right _ _)) hU j hjk hmarg c hc Ωc hΩc σ
    hσ).2.2
  -- the comparison of scales (Lemma 2.1) with `θ = log L / (ϱ - 1) ≤ t₃ / 8`
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg hlog (by linarith)
  have hθ : Real.log L / (ϱ - 1) ≤ t₃ / 8 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 8 * Real.log L / t₃ ≤ ϱ - 2 := by linarith
    rw [div_le_iff₀ ht₃] at h1
    nlinarith
  have hscale : ∀ u v : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))},
      layerScale L k Ω v.1.1 ≤ (L : ℝ) * layerScale L k Ω u.1.1 *
        Real.exp (Real.log L / (ϱ - 1) * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1) :=
    fun u v ↦ layerScale_le_mul_exp_layerDist hL1 hϱ1 hgeom.nested hΩ.separated_of_one_le
      u.1.1 v.1.1
  have hLM : 5 * L ≤ 2 * M := by
    have : L ≤ Fintype.card ι * L := Nat.le_mul_of_pos_left L Fintype.card_pos
    omega
  have hcj := (mem_coverCentres.1 hc)
  have hjc : c ∈ coverCentres L N k M Ω j := hc
  have key := Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_scale
    (ℓ := fun u : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ layerScale L k Ω u.1.1)
    (fun u ↦ layerScale_pos hL0 _)
    (ρ := fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ layerDist (addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1)
    (fun u v ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _)
    (fun u v w ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
    (q := L) (t₁ := t₃) (τ := t₃ / 2) (Dsep := 2 * (M : ℝ) / (5 * L) - 2) hθ0 ht
    (by positivity) (by linarith) hscale
    (G := Ring.inverse Δ) (Ge := chartInverse σ Δl)
    (D := ⁅cutoffDiagonal (fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        coverBump (6 * (M * L ^ j)) c x.1.1), Δ⁆ * chartInverse σ Δl *
      cutoffDiagonal (fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        coverBump (6 * (M * L ^ j)) c x.1.1))
    (f := fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        coverBump (6 * (M * L ^ j)) c x.1.1) (r := r)
    (s := s) (fun u ↦ ⟨coverBump_nonneg _ _ _, coverBump_le_one _ _ _⟩)
    (fun u ↦ by simp only [r]; split_ifs <;> norm_num)
    (fun v ↦ by simp only [s]; split_ifs <;> norm_num)
    (fun u hu ↦ hΩ.coverBump_eq_one_of_layerCorner_mem_torusBox hM hϱ13 h0 hjk hjc hLM
      (by by_contra hn; exact hu (by simp only [r]; exact ite_eq_right hn)))
    (fun v hv ↦ hΩ.coverBump_eq_one_of_coverCutoff_layerCorner_ne_zero hM hϱ13 h0 hjk hjc hLM
      (by by_contra hn; exact hv (by simp only [s]; exact ite_eq_right (not_not.2 hn))))
    (fun u v hu hv ↦ hΩ.two_mul_div_sub_two_le_layerDist_of_coverBump_ne_one hM hϱ13 h0 hjk hjc
      (by by_contra hn; exact hu (by simp only [r]; exact ite_eq_right hn)) hv)
    (hT4.trans (by simp only [Matrix.mul_assoc]; rfl)) hP.1 hP.2.1 hP.2.2
  refine key.trans ?_
  have hM2 : (Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2) ≤
      Fintype.card ι * C₂ * (L : ℝ) ^ 2 / M :=
    div_le_div_of_nonneg_left (by positivity) hM0 (le_self_pow₀ hMR (by norm_num))
  have hεX : (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 +
      a * (Fintype.card ι * (C₁ * L / M))) * (B₂ * Real.sqrt (Fintype.card κ)) ≤ X / M := by
    calc _ ≤ (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
          Fintype.card ι * C₂ * (L : ℝ) ^ 2 / M +
          a * (Fintype.card ι * (C₁ * L / M))) * (B₂ * Real.sqrt (Fintype.card κ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hB₂m
      _ = X / M := by rw [hX]; ring
  have he : t₃ / 2 * (2 * (M : ℝ) / (5 * L) - 2) =
      2 * (t₃ / 4) * (2 * (M : ℝ) / (5 * L) - 2) := by ring
  rw [he]
  have hBB : 0 ≤ 2 * (B₁ * Real.sqrt (Fintype.card κ)) * (B₁ * Real.sqrt (Fintype.card κ)) :=
    by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add_left hεX _) hBB

end CubePieces

section ChangeOfDomainSum

open Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

/-- **The change of domain at a cube of the print, on the corners** (T. Bałaban, CMP 99 (1985),
389, the second sum of (3.95), p. 411). Weaker than Theorem 3.9 (which assumes only `M` large and
(3.35)): the plaquette class in the place of (3.35); `0 < k` (for the separation
`hDS.separated 0 hk` of the first layer); `ν₁ L^k ≤ L^k N` (`ν₁` the lattice size `νg` of
`exists_local_gauge_of_norm_plaquette_le`); the small factor `X / M + e^{-r (2M / (5L) - 2)}` in
the place of the print's `e^{-2δ₀ M} ≤ (2δ₀ M)⁻¹`. The object is the piece `□̃ Q'(G'² - G'²_□)Q'*`
of the second sum of (3.95) with the global `G'` (p. 411), not the difference (3.97) of the
localized propagators `G'_{□,0}` and `G'_□` (p. 412). Under the other hypotheses of Theorem 3.9:
for `L ≥ 2` and `a > 0` there are `B, X ≥ 0`, rates `r, t₀ > 0`,
`ϱ₁`, `ε₁ > 0` and `ν₁`, depending on `d`, the number of colours, `L` and `a` only, such that for
every cube `c ∈ 𝒟_j`, with `Q'` the averaging with the gauge average kernels,
`Kᵍ = Q' G'_□² Q'*` (`G'_□ = chartInverse σ Δ_□` the propagator of the localized sequence
extended by zero), `□̃ = c + [-2ML^j, 2ML^j)^ι` on the corners, `0 ≤ t ≤ t₀` and every corner `x`:
`∑_{z, h_□(z) ≠ 0} e^{t ρ(x, z)} (ℓ(x) ℓ(z))^{-(d+4)/2} |(□̃ (Q'G'²Q'* - Kᵍ))(x, z)|
≤ B (X / M + e^{-r (2M / (5L) - 2)})` — the row bound of the pieces of the second sum of (3.95)
(`sum_ite_exp_mul_norm_cutoffDiagonal_mul_cornerGreenSq_sub_le` with the change of domain on the
sites `exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le`). -/
theorem exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le (ι : Type*)
    [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B X r t₀ ϱ₁ ε₁ : ℝ, ∃ ν₁ : ℕ, 0 ≤ B ∧ 0 ≤ X ∧ 0 < r ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → 3 ≤ M →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ → ϱ₁ ≤ ϱ →
      ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M →
      M₀ ∣ A → ν₁ * L ^ k ≤ towerSize L N k →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ c ∈ coverCentres L N k M Ω j,
      ∀ (Ωc : ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ n, Ωc n = Ω n ∩
        torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) →
      ∀ (σ : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωc 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc U
      (cellKernelMatrix L k Ωc (gaugeAverageKernel L N k F k Ωc U)) a
    let h := fun x : CornerIndex L k Ω univ κ ↦ coverCutoff L N k M Ω j c x.1.1
    let e := fun x : CornerIndex L k Ω univ κ ↦ if x.1.1 ∈ torusBox (c - fun _ ↦
      ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ j))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ x : CornerIndex L k Ω univ κ,
    ∑ z : CornerIndex L k Ω univ κ, (if h z ≠ 0 then Real.exp (t * layerDist (addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω
          x.1.1 z.1.1) /
        (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
      ‖(cutoffDiagonal e * (cornerGreenSq univ L k Ω U Q a - averageOn univ L k Ω Q *
        (chartInverse σ Δl * chartInverse σ Δl) * (averageOn univ L k Ω Q)ᴴ)) x z‖ ≤
      B * (X / M + Real.exp (-(r * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨Bp, X, tp, ϱp, εp, νp, hBp, hX, htp, hεp, H⟩ :=
    exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le ι κ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at h
  delta _root_.id at h
  obtain ⟨γ, εc, ϱc, hγ, hεc, Hc⟩ := h
  refine ⟨(Fintype.card κ : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι *
      Real.exp (2 * Fintype.card ι * tp)) * (2 * Bp * Bp), X, 2 * tp, tp / 2,
    max (max ϱp (1 + 2 * Fintype.card ι * Real.log L / tp)) ϱc, min εp εc, νp,
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two hBp) hBp), hX,
    by positivity, by positivity, lt_min hεp hεc,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hM3 hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν F hF U ε hε hεε hU j
      hjk hmarg c hc Ωc hΩc σ hσ ↦ ?_⟩
  dsimp only
  intro t ht htt x
  have hϱp : ϱp ≤ max (max ϱp (1 + 2 * Fintype.card ι * Real.log L / tp)) ϱc :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hP := H N k M M₀ A ϱ Ω hΩ h0 hk hM3 hML hϱ13 (hϱp.trans hϱ) (hϱp.trans hA)
    (hϱp.trans hM') hM₀N hM₀M hM₀A hν F hF U ε hε (hεε.trans (min_le_left _ _)) hU j hjk hmarg
    c hc Ωc hΩc σ hσ tp htp.le le_rfl
  have hgeom := hΩ.isMultiscaleGeometry
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have h13 : (1 : ℝ) ≤ 13 * Fintype.card ι * M * L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd1) hM1) hLR
  have hϱ1 : 1 < ϱ := by linarith only [h13, hϱ13]
  have hϱd : 1 + 2 * Fintype.card ι * Real.log L / tp ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hdθ : (Fintype.card ι : ℝ) * (Real.log L / (ϱ - 1)) ≤ tp / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hϱ1])]
    have h1 : 2 * Fintype.card ι * Real.log L / tp ≤ ϱ - 1 := by linarith only [hϱd]
    rw [div_le_iff₀ htp] at h1
    linarith only [h1]
  have htt' : t + Fintype.card ι * (Real.log L / (ϱ - 1)) ≤ tp := by
    linarith only [htt, hdθ]
  have hη : 0 ≤ 2 * Bp * Bp * (X / M + Real.exp (-(2 * tp * (2 * (M : ℝ) / (5 * L) - 2)))) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hBp) hBp)
      (add_nonneg (div_nonneg hX (by positivity)) (Real.exp_pos _).le)
  -- the averaging of the gauge average kernels (`IsCellAverage`), then the kernels as variables
  have hsepc : ∀ j', 1 ≤ j' → j' < k → ∀ x ∉ Ω j', ∀ y ∈ Ω (j' + 1), ϱc * (L : ℝ) ^ j' <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun j' hj hjk' x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hϱ) (by positivity)) (hΩ.separated_of_one_le j' hj hjk' x hx y hy)
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  have hQg := (Hc N k k Ω hgeom le_rfl hsepc o ho ho' F hF U ε hε
    (hεε.trans (min_le_right _ _)) hU).2
  have hsupp0 := hQg.supp
  have hent0 := hQg.norm_apply_le
  -- the local propagator, then the averaging, as variables (one kernel at a time)
  generalize chartInverse σ (multiscaleOperatorOn (Ωc 0) L k Ωc U
    (cellKernelMatrix L k Ωc (gaugeAverageKernel L N k F k Ωc U)) a) = G0 at hP ⊢
  generalize cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U) = Q0 at hP hsupp0 hent0 ⊢
  exact (sum_ite_exp_mul_norm_cutoffDiagonal_mul_cornerGreenSq_sub_le hgeom hϱ1
    hΩ.separated_of_one_le hsupp0 hent0 U a (G0 * G0)
    (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (2 * (M * L ^ j)))) (coverCutoff L N k M Ω j c) ht htt' hη hP x).trans
    (le_of_eq (by ring))

/-- **The sums `∑_□ X_□ h_□ C_□ h_□` of (3.95) from row bounds of the pieces, majorant form, at
the model** (T. Bałaban, CMP 99 (1985), 389, (3.95)–(3.97), p. 411–412). Not the walk series
(3.98) or its bound (3.99): those are stated, in weaker forms, in
`exists_isUnit_and_hasSum_walkProd_cornerGreenSq` (all walks of cubes, factors not localized, the
bound in `w_t` summed over the walks of one length), which reads this bound at the identity
pieces. Weaker than the print:
the plaquette class in the place of (3.35). The bound of
`exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le`, with the same constants and
hypotheses, for the majorant `∑_□ |X_□ h_□ C_□ h_□|` (entrywise norms), the form read by the walk
expansion of the series (3.96) (`Matrix.weightedRowNorm_sum_map_norm_walkProd_le`;
`Matrix.weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le`). -/
theorem exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le (ι : Type*) [Fintype ι]
    [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B b ϱ₁ ε₁ : ℝ, 0 ≤ B ∧ 0 < b ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    ∀ τ : ℝ, 0 < τ → τ ≤ b →
      2 * Fintype.card ι * Real.log L ≤ τ / 2 / 2 * (ϱ - 1) →
    ∀ (η : ℝ) (X : D → Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ), 0 ≤ η →
      (∀ β (x : CornerIndex L k Ω univ κ), ∑ z : CornerIndex L k Ω univ κ,
        (if h β z ≠ 0 then Real.exp (τ * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1) /
          (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
        ‖X β x z‖ ≤ η) →
    ∀ t : ℝ, 0 ≤ t → t ≤ τ / 2 →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (X β * cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map
        (‖·‖)) : ℝ) ≤
      ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
        (B * η * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2))) := by
  obtain ⟨B, b, ϱB, εB, hB, hb, hεB, HB⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le ι κ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  refine ⟨B, b, ϱB, εB, hB, hb, hεB,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  subst hD
  intro Ql K' h τ hτ0 hτb hcond η X hη hX t ht htt
  have hL0 : 0 < L := NeZero.pos L
  have hM : 0 < M := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  have hϱ1 : 1 < ϱ := by
    have hιR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h13 : (1 : ℝ) ≤ 13 * Fintype.card ι * M * L := by
      have h1 : (1 : ℝ) ≤ 13 * Fintype.card ι :=
        one_le_mul_of_one_le_of_one_le (by norm_num) hιR
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hMR) hLR1
    exact lt_of_le_of_lt h13 hϱ13
  have hDm : ∀ β : ↥((range (k + 1) ×ˢ univ).filter
      (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hΩl' : ∀ β, Ωl β = fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n) :=
    fun β ↦ funext (hΩl β)
  have hπ' : ∀ β y x, π β y = some x ↔ x.1 = y.1 := fun β y x ↦ by
    rw [hπ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  have hbox : ∀ β (z : ι → ZMod (towerSize L N k)), z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      layer k (Ωl β) z = layer k Ω z ∧ z ∈ Ωl β 0 := fun β z hz ↦ by
    have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
      simp only [patchRadius, Nat.zero_le, ↓reduceIte]
      omega
    have hm0 := hmarg _ (hDm β).1
    refine ⟨?_, ?_⟩
    · rw [hΩl' β]
      exact hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM hϱ8 (hDm β).2 hm0
        (torusBox_sub_subset (by omega) (by omega) _ hz)
    · rw [hΩl β 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hz⟩
  have hcut : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter
        (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)))
      (z : ι → ZMod (towerSize L N k)),
      coverCutoff L N k M Ω β.1.1 β.1.2 z ≠ 0 → z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
    fun β z hz ↦ by
      have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
        simp only [patchRadius, Nat.zero_le, ↓reduceIte]
        omega
      have hm0 := hmarg _ (hDm β).1
      have hm : 0 < M * L ^ β.1.1 := Nat.mul_pos hM (pow_pos hL0 _)
      have hb : coverBump (M * L ^ β.1.1) β.1.2 z ≠ 0 := fun hb ↦ hz (by
        rw [coverCutoff, hb, zero_div])
      exact torusBox_sub_subset (by omega) (by omega) _ (mem_torusBox_of_coverBump_ne_zero hm hb)
  -- the scales and the distance on the corners
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hreach : ∀ u v : ι → ZMod (towerSize L N k), (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).Reachable u v := fun u v ↦
    (torus_connected (ι := ι) (n := towerSize L N k)).preconnected u v
  -- Theorem 3.2 for the localized sequences, read in the global scales on the cube
  have HC : ∀ β (z y : CornerIndex L k Ω univ κ), h β z ≠ 0 → h β y ≠ 0 →
      ‖chartInverse (π β) (K' β) z y‖ ≤
        B / (Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) := by
    intro β z y hz hy
    have hloc := (HB N k M M₀ A ϱ Ω hΩ h0 hϱ hA hM'
      hM₀N hM₀M hM₀A β.1.1 β.1.2 (mem_coverCentres.1 (hDm β).2).1 (hmarg _ (hDm β).1) F hF U
      ε hε hεε hU (Ωl β) (funext (hΩl β))).2
    have hz2 := hcut β _ hz
    have hy2 := hcut β _ hy
    have hlz : layerCorner L k (Ωl β) z.1.1 = z.1.1 := by
      rw [layerCorner, (hbox β _ hz2).1]
      exact z.2.1
    have hly : layerCorner L k (Ωl β) y.1.1 = y.1.1 := by
      rw [layerCorner, (hbox β _ hy2).1]
      exact y.2.1
    have hpz : π β ⟨z.1, hlz, (hbox β _ hz2).2⟩ = some z := (hπ' β _ z).2 rfl
    have hpy : π β ⟨y.1, hly, (hbox β _ hy2).2⟩ = some y := (hπ' β _ y).2 rfl
    rw [chartInverse_apply_of_eq_some (π β) (K' β) hpz hpy]
    have h1 : ‖Ring.inverse (K' β) ⟨z.1, hlz, (hbox β _ hz2).2⟩ ⟨y.1, hly, (hbox β _ hy2).2⟩‖ *
        (Real.sqrt (layerScale L k (Ωl β) z.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k (Ωl β) y.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1)) := by
      have h2 := hloc ⟨z.1, hlz, (hbox β _ hz2).2⟩ ⟨y.1, hly, (hbox β _ hy2).2⟩
      rw [Matrix.nonsing_inv_eq_ringInverse] at h2
      exact h2
    have hsz : layerScale L k (Ωl β) z.1.1 = layerScale L k Ω z.1.1 := by
      simp only [layerScale, (hbox β _ hz2).1]
    have hsy : layerScale L k (Ωl β) y.1.1 = layerScale L k Ω y.1.1 := by
      simp only [layerScale, (hbox β _ hy2).1]
    rw [hsz, hsy] at h1
    have hρ : layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1 ≤
        layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1 :=
      layerDist_le_layerDist_of_subset hLR1
        (fun n ↦ by rw [hΩl β n]; exact inter_subset_left) (hreach _ _)
    have hexp : Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1)) ≤
        Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) :=
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left hρ hb.le; linarith)
    have hzy := mul_pos (hs z) (hs y)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzy]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hB)
  -- the overlap of the cover and the cutoffs
  have hcount : ∀ z : CornerIndex L k Ω univ κ, #(univ.filter fun β ↦ h β z ≠ 0) ≤
      3 * 2 ^ Fintype.card ι := fun z ↦ by
    obtain ⟨s, hs, hzero⟩ := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ13 hML h0 z.1.1
    refine (card_le_card fun β hβ ↦ ?_).trans hs
    by_contra hβs
    exact (mem_filter.1 hβ).2 (hzero β hβs z.1.1 (Or.inl rfl))
  have hf : ∀ β z, |h β z| ≤ 1 := fun β z ↦
    (hΩ.sum_coverCutoff_sq_coe hM hMN hN h0 z.1.1).2 β
  -- the sums over the corners
  have hS : ∀ x : CornerIndex L k Ω univ κ, ∑ y : CornerIndex L k Ω univ κ,
      Real.exp (-((τ - t) * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) ≤
      (Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2) := fun x ↦ by
    refine le_trans (Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.2 ?_)
      (sum_cornerIndex_exp_le hgeom hϱ1 (fun j hj hjk x hx y hy ↦
        hΩ.separated_of_one_le j hj hjk x hx y hy) (half_pos hτ0) hcond univ x.1.1)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [htt])
      (layerDist_nonneg (Nat.cast_nonneg L) _ _))
  have key := weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le
    (ρ := fun x y : CornerIndex L k Ω univ κ ↦ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)
    (fun x y ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _)
    (fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
    (s := fun x : CornerIndex L k Ω univ κ ↦
      Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4))) hs ht
    (by linarith only [htt, hτ0])
    (fun x y ↦ (Real.coe_toNNReal _ (mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (Real.exp_pos _).le)).le)
    X (fun β ↦ chartInverse (π β) (K' β)) h hη hB
    (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg (Fintype.card ι) L (τ / 2))) hτb hX HC
    hf hcount hS
  exact key

/-- **The sums `∑_□ X_□ h_□ C_□ h_□` of (3.95) from row bounds of the pieces, at the model**
(T. Bałaban, CMP 99 (1985), 389, (3.95)–(3.97), p. 411–412). Weaker than the print: the
plaquette class in the place of (3.35). For `L ≥ 2` and `a > 0` there are `B ≥ 0`, a rate
`b > 0`, `ϱ₁` and `ε₁ > 0`, depending on `d`, the number of colours, `L` and `a` only, such that
for the data of `exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` with `5 ≤ M`,
`5 (|ι| L + 2) ≤ 2M` and `13 |ι| M L < ϱ`, a rate `0 < τ ≤ b` with
`2 d log L ≤ τ / 4 · (ϱ - 1)`, and pieces `X_□` with
`∑_{z, h_□(z) ≠ 0} e^{τ ρ(x, z)} (ℓ(x) ℓ(z))^{-(d+4)/2} ‖X_□(x, z)‖ ≤ η` at every corner `x`:
`‖∑_□ X_□ h_□ C_□ h_□‖_{w_t} ≤ 3 · 2^d B η m S(τ / 2)` for `0 ≤ t ≤ τ / 2`, in the weight
`w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}` (`m` the number of colours,
`S = layerSumConst`; `Matrix.weightedRowNorm_sum_mul_cutoffDiagonal_mul_mul_le` with Theorem 3.2
for the localized sequences in the global scales on the cube,
`exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`, the overlap `3 · 2^d` of the cover
and `sum_cornerIndex_exp_le`; here the majorant form
`exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le` with
`Matrix.weightedRowNorm_sum_le_sum_map_norm`). -/
theorem exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le (ι : Type*) [Fintype ι]
    [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B b ϱ₁ ε₁ : ℝ, 0 ≤ B ∧ 0 < b ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    ∀ τ : ℝ, 0 < τ → τ ≤ b →
      2 * Fintype.card ι * Real.log L ≤ τ / 2 / 2 * (ϱ - 1) →
    ∀ (η : ℝ) (X : D → Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ), 0 ≤ η →
      (∀ β (x : CornerIndex L k Ω univ κ), ∑ z : CornerIndex L k Ω univ κ,
        (if h β z ≠ 0 then Real.exp (τ * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1) /
          (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
        ‖X β x z‖ ≤ η) →
    ∀ t : ℝ, 0 ≤ t → t ≤ τ / 2 →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, X β * cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
      ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
        (B * η * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2))) := by
  obtain ⟨B, b, ϱ₁, ε₁, hB, hb, hε₁, H⟩ :=
    exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le ι κ hL ha
  refine ⟨B, b, ϱ₁, ε₁, hB, hb, hε₁,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  intro Ql K' h τ hτ0 hτb hcond η X hη hX t ht htt
  exact (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (H N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε hεε
      hU D hD Ωl hΩl π hπ τ hτ0 hτb hcond η X hη hX t ht htt)

/-- **The second sum of (3.95) is small, majorant form, at the model** (T. Bałaban, CMP 99 (1985),
389, the second sum of (3.95), p. 411). Weaker than the print as
`exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le` (the plaquette class, `0 < k`,
`ν₁ L^k ≤ L^k N`, the factor `X / M + e^{-r (2M / (5L) - 2)}`, the global `G'` in the place of
the localized difference (3.97)). Its bound, with the same constants and hypotheses, for the
majorant `∑_□ |□̃ (Q'G'²Q'* - Q'G'_□²Q'*) h_□ C_□ h_□|` (entrywise norms), the form read by the walk
expansion of the series (3.96) (`Matrix.weightedRowNorm_sum_map_norm_walkProd_le`;
`exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le` at the pieces
`□̃ (Q'G'²Q'* - Q'G'_□²Q'*)` with the rows
`exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`). -/
theorem exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le (ι : Type*)
    [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ X r₁ t₀ ϱ₁ ε₁ : ℝ, ∃ ν₁ : ℕ, 0 ≤ c₁ ∧ 0 ≤ X ∧ 0 < r₁ ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) :
        ℝ) ≤
      c₁ * (X / M + Real.exp (-(r₁ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨B₁, X, r, t₁, ϱ₁b, ε₁b, ν₁, hB₁, hX, hr, ht₁, hε₁b, H1⟩ :=
    exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le ι κ hL ha
  obtain ⟨B, b, ϱG, εG, hB, hb, hεG, HG⟩ :=
    exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le ι κ hL ha
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min t₁ b := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact lt_min ht₁ hb
  have hτ1 : τ ≤ t₁ := by rw [hτ]; exact min_le_left _ _
  have hτb : τ ≤ b := by rw [hτ]; exact min_le_right _ _
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (τ / 2) + 0 := ⟨_, rfl⟩
  have hc₁ : 0 ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B * B₁ * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hB hB₁)
      (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _)))
  refine ⟨((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B * B₁ * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2))), X, r, τ / 2,
    max (max ϱ₁b ϱG) ϱS, min ε₁b εG, ν₁, hc₁, hX, hr, half_pos hτ0, lt_min hε₁b hεG,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  subst hD
  intro Q Ql K' Kg h e t ht htt
  have hϱb : ϱ₁b ≤ max (max ϱ₁b ϱG) ϱS := (le_max_left _ _).trans (le_max_left _ _)
  have hϱG : ϱG ≤ max (max ϱ₁b ϱG) ϱS := (le_max_right _ _).trans (le_max_left _ _)
  have hϱSS : ϱS ≤ ϱ := (le_max_right _ _).trans hϱ
  have hcond : 2 * Fintype.card ι * Real.log L ≤ τ / 2 / 2 * (ϱ - 1) :=
    (two_mul_mul_le_div_two_mul_sub_one (half_pos hτ0) le_rfl hϱS).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hϱSS]) (by positivity))
  have hDm : ∀ β : ↥((range (k + 1) ×ˢ univ).filter
      (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hη : 0 ≤ B₁ * (X / M + Real.exp (-(r * (2 * (M : ℝ) / (5 * L) - 2)))) := by positivity
  -- the rows of the pieces: the change of domain at each cube
  have key := HG N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (hϱG.trans hϱ) (hϱG.trans hA)
    (hϱG.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε (hεε.trans (min_le_right _ _)) hU _ rfl Ωl
    hΩl π hπ τ hτ0 hτb hcond _
    (fun β ↦ cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β)) hη
    (fun β x ↦ H1 N k M M₀ A ϱ Ω hΩ h0 hk (by omega) hML hϱ13 (hϱb.trans hϱ) (hϱb.trans hA)
      (hϱb.trans hM') hM₀N hM₀M hM₀A hν F hF U ε hε (hεε.trans (min_le_left _ _)) hU β.1.1
      (hDm β).1 (hmarg _ (hDm β).1) β.1.2 (hDm β).2 (Ωl β) (hΩl β) (σ β) (hσ β) τ hτ0.le
      (by linarith only [hτ1]) x) t ht htt
  refine key.trans (le_of_eq ?_)
  ring

/-- **The second sum of (3.95) is small, at the model** (T. Bałaban, CMP 99 (1985), 389,
the second sum of (3.95), p. 411, which the print estimates through (3.97), p. 412). Weaker than
Theorem 3.9 (which assumes only `M` large and (3.35)): the plaquette class in the place of (3.35);
`0 < k` and `ν₁ L^k ≤ L^k N` (from `exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`);
the small factor `X / M + e^{-r (2M / (5L) - 2)}`, from the plaquette class and the bump of radius
`6 M L^j`, in the place of the print's `e^{-2δ₀ M} ≤ (2δ₀ M)⁻¹`. The object is the second sum of
(3.95) with the global `G'`, not the difference (3.97) of the localized propagators `G'_{□,0}` and
`G'_□`. Here: for `L ≥ 2` and
`a > 0` there are `c, X ≥ 0`, rates `r, t₀ > 0`, `ϱ₁`, `ε₁ > 0` and `ν₁`, depending on `d`, the
number of colours, `L` and `a` only, such that for the data of
`exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` with `5 ≤ M`,
`5 (|ι| L + 2) ≤ 2M`, `13 |ι| M L < ϱ` and `0 ≤ t ≤ t₀`, in the weight
`w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}`:
`‖∑_□ □̃ (Q'G'²Q'* - Q'G'_□²Q'*) h_□ C_□ h_□‖_{w_t} ≤ c (X / M + e^{-r (2M / (5L) - 2)})`
(`exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le` at the pieces
`□̃ (Q'G'²Q'* - Q'G'_□²Q'*)` with the rows
`exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`; here the majorant form
`exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le` with
`Matrix.weightedRowNorm_sum_le_sum_map_norm`). -/
theorem exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le (ι : Type*)
    [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ X r₁ t₀ ϱ₁ ε₁ : ℝ, ∃ ν₁ : ℕ, 0 ≤ c₁ ∧ 0 ≤ X ∧ 0 < r₁ ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
      c₁ * (X / M + Real.exp (-(r₁ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨c₁, X, r₁, t₀, ϱ₁, ε₁, ν₁, hc₁, hX, hr₁, ht₀, hε₁, H⟩ :=
    exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le ι κ hL ha
  refine ⟨c₁, X, r₁, t₀, ϱ₁, ε₁, ν₁, hc₁, hX, hr₁, ht₀, hε₁,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e t ht htt
  exact (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (H N k M M₀ A ϱ Ω hΩ h0 hk hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ σ hσ t ht htt)

/-- **The second sum of (3.95) at a non-constant witness**
(`exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le` with all its hypotheses at
once, at the depth-`1` data `exists_nonconstant_isDomainSequence_one`): for `d ≥ 2` (directions
`μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L N)^ι`, `M`, `ϱ`, a domain sequence of
depth `1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L` (nonempty and proper), a
field `U` that is not constant (the plaquette class at `ε₁` holds at the data
(`exists_nonconstant_isDomainSequence_one`); the witness's type does not record it), and a cube of
`𝒟` whose cutoff is not constant, at which the bound of the second sum of (3.95) with the global
`G'` holds for `0 ≤ t ≤ t₀`, `t₀ > 0` (with `A = M`, `M₀ = 1`, the gauge average kernels of
`contourFamily`). The type records the data and their non-degeneracy (its last conjunct alone,
with `c₁` free, holds at any data); that every hypothesis holds at the data (`M`, `A` and `ϱ` at
least `ϱ₁`, `ε ≤ ε₁`, `ν₁ ≤ N` and the rest, except the contour choice, the defining equations
and the trivial `k = 1`, `M₀ = 1` items, which the proof discharges) is the statement of
`exists_nonconstant_isDomainSequence_one` (`M = L P`, `N = M Q` with `P`, `Q` large). -/
theorem exists_nonconstant_weightedRowNorm_sum_cornerGreenSq_sub_le
    (ι : Type*) [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ}
    (ha : 0 < a) :
    ∃ (c₁ X r₁ t₀ : ℝ) (N M : ℕ) (_ : NeZero N) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
      0 < t₀ ∧ IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ l l', U l ≠ U l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
        β.2 ∈ coverCentres L N 1 M Ω β.1), ∃ x y,
          coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M Ω β.1 β.2 y) ∧
    let D := (range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
      β.2 ∈ coverCentres L N 1 M Ω β.1
    let Ωl := fun (β : D) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M M β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M M β.1.1 n)
    let π := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        CornerIndex L 1 (Ωl β) (Ωl β 0) κ ≃. CornerIndex L 1 Ω univ κ)
    let σ := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ Ωl β 0} ≃.
          {x : (ι → ZMod (towerSize L N 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))})
    let Q := cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)
    let Ql := fun β : D ↦
      cellKernelMatrix L 1 (Ωl β) (gaugeAverageKernel L N 1 contourFamily 1 (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a)) *
      (averageOn univ L 1 Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ κ ↦
        (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω U Q a - Kg β) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
      c₁ * (X / M + Real.exp (-(r₁ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨c₁, X, r₁, t₁, ϱ₁, ε₁, ν₁, -, -, -, ht₁, hε₁, H⟩ :=
    exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le ι κ hL ha
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, -, hM5, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, hν, hmarg, hU⟩ := exists_nonconstant_isDomainSequence_one ι κ hL hμν ϱ₁ hε₁ ν₁ 0
  refine ⟨c₁, X, r₁, t₁, N, M, inferInstance, ϱ, Ω, U, ht₁, hΩ, h0, hne, hout, hUne, hβ, ?_⟩
  intro D Ωl π σ Qm Ql K' Kg h e t ht htt
  exact H N 1 M 1 M ϱ Ω hΩ h0 one_pos hM5 hMN hN hML hϱ13 hϱ hA hϱM (one_dvd _)
    (by rwa [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₁
    hε₁.le le_rfl hU D rfl Ωl (fun _ _ ↦ rfl) π (fun _ ↦ rfl) σ (fun _ ↦ rfl) t ht htt

/-- **The inverse of `Q'G'²Q'*` in the weight `w_t`, from Theorem 3.2** (T. Bałaban, CMP 99
(1985), 389, Theorem 3.2, (3.48), in the carrier's form with the scale factors redistributed
symmetrically). Weaker than the print: the plaquette class in the place of (3.35); and the
weight `w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}` of the bounds of (3.95)
is weaker than (3.48) (a row bound in `w_t` loses `ℓ(x)^{d+4}` against the symmetric weight).
For `L ≥ 2` and `a > 0` there are `c ≥ 0`, a rate `t₀ > 0`, `ϱ₁` and `ε₁ > 0`, depending on `d`,
the number of colours, `L` and `a` only, such that for every multiscale geometry whose domains
are separated at `ϱ ≥ ϱ₁`, every contour choice and every field in the plaquette class at
`ε ≤ ε₁`, for `0 ≤ t ≤ t₀`: `K = Q'G'²Q'*` on the whole torus is invertible, the rows of `K⁻¹` in
the symmetric weight `ℓ(x)^{(d+4)/2} ℓ(y)^{(d+4)/2} e^{t ρ(x, y)}` sum to at most `c`, and so
(`ℓ ≥ 1`) `‖K⁻¹‖_{w_t} ≤ c`
(`exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map` at the identity
representation and `sum_cornerIndex_exp_le`). -/
theorem exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le (ι : Type*)
    [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c t₀ ϱ₁ ε₁ : ℝ, 0 ≤ c ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ϱ₁ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
      IsUnit (cornerGreenSq univ L k Ω U Q a) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ x : CornerIndex L k Ω univ κ,
        ∑ y : CornerIndex L k Ω univ κ,
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) *
          ‖Ring.inverse (cornerGreenSq univ L k Ω U Q a) x y‖ ≤ c) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
            Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
            Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
          (Ring.inverse (cornerGreenSq univ L k Ω U Q a)) : ℝ) ≤ c) := by
  obtain ⟨B, β, ϱ₀, ε₁, hB, hβ, hε₁, H⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map ι κ
      (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at H
  delta _root_.id at H
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (β / 2) + 0 := ⟨_, rfl⟩
  have hc : 0 ≤ B * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (β / 2)) :=
    mul_nonneg hB (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _))
  refine ⟨B * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (β / 2)), β / 2,
    max ϱ₀ ϱS, ε₁, hc, half_pos hβ, hε₁,
    fun N k _ Ω ϱ hgeom hϱ hsep F hF U ε hε hεε hU ↦ ?_⟩
  intro Q
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : 1 ≤ L := by omega
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  have hsep0 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hϱ) (by positivity)) (hsep j hj hjk x hx y hy)
  have hH := H N k k Ω hgeom le_rfl hsep0 o ho ho' F hF U ε hε hεε hU univ
    (fun x _ ↦ mem_univ x)
  have hϱSS : ϱS ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱS1 : 1 < ϱS := by
    have hY : 0 ≤ 4 * ((Fintype.card ι : ℝ) * Real.log L) / (β / 2) := by
      have : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
      positivity
    rw [hϱS]
    linarith only [hY]
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      1 ≤ Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.one_le_sqrt.2 (one_le_pow₀ (one_le_layerScale hL1 _))
  have hsym : ∀ t : ℝ, 0 ≤ t → t ≤ β / 2 → ∀ x : CornerIndex L k Ω univ κ,
      ∑ y : CornerIndex L k Ω univ κ,
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) *
        ‖Ring.inverse (cornerGreenSq univ L k Ω U Q a) x y‖ ≤
      B * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (β / 2)) := by
    intro t ht htt x
    have hsum := sum_cornerIndex_exp_le (κ := κ) hgeom hϱS1
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱSS
        (by positivity)) (hsep j hj hjk x hx y hy)) (half_pos hβ)
      (two_mul_mul_le_div_two_mul_sub_one (half_pos hβ) le_rfl hϱS) univ x.1.1
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_)
      (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm) (mul_le_mul_of_nonneg_left hsum hB))
    · have h2 := hH.2 x y
      rw [Matrix.nonsing_inv_eq_ringInverse] at h2
      have hρ := layerDist_nonneg (Nat.cast_nonneg L) (G := addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (k := k) (Ω := Ω) x.1.1 y.1.1
      have hexp : Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) ≤
          Real.exp (-(β / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right htt hρ
        linarith
      calc Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) *
            Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) *
            ‖Ring.inverse (cornerGreenSq univ L k Ω U Q a) x y‖
          = ‖Ring.inverse (cornerGreenSq univ L k Ω U Q a) x y‖ *
              (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
                Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4))) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) := by
            ring
        _ ≤ B * Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ B * Real.exp (-(β / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hexp hB
  refine ⟨hH.1, hsym, fun t ht htt ↦ ?_⟩
  have hrow : weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (Ring.inverse (cornerGreenSq univ L k Ω U Q a)) ≤
      (B * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (β / 2))).toNNReal := by
    refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hc]
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_) (hsym t ht htt x)
    rw [NNReal.coe_mul, coe_nnnorm, Real.coe_toNNReal _ (mul_nonneg (div_nonneg
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
    have hsx := hs x
    have hsy : 0 ≤ Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) := Real.sqrt_nonneg _
    have hdiv : Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) ≤
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hsx) hsy) (by linarith : (0 : ℝ) ≤
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) + 1)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (t *
      layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))))
        (L : ℝ) k Ω x.1.1 y.1.1)).le) (norm_nonneg (Ring.inverse
          (cornerGreenSq univ L k Ω U Q a) x y))
    linarith
  have := NNReal.coe_le_coe.2 hrow
  rwa [Real.coe_toNNReal _ hc] at this

/-- **`‖R‖ < 1` and the series (3.96) at the model** (T. Bałaban, CMP 99 (1985), 389,
(3.95)–(3.96), p. 411, and Theorem 3.9, p. 413). Weaker than Theorem 3.9 (which assumes only `M`
large and (3.35)): the plaquette class in the place of (3.35); `0 < k` and `ν₁ L^k ≤ L^k N`
(through the second sum of (3.95)); the change-of-domain factor `X / M + e^{-r (2M / (5L) - 2)}`
in the place of `e^{-2δ₀ M} ≤ (2δ₀ M)⁻¹`; the series is summed in the matrix topology (its
convergence in the weighted norm of (3.48) is not stated here; `w_t` is weaker than that norm).
The text expands `(Q'G'²Q'*)⁻¹`: for `M` large the three sums of (3.95) are small and
`(Q'G'²Q'*)⁻¹ = ∑ₙ C₀ Rⁿ`. Here: for `L ≥ 2` and `a > 0` there are a rate `t₀ > 0`, `ϱ₁`,
`ε₁ > 0`, `ν₁` and `M₁`, depending on `d`, the number of colours, `L` and `a` only, such that for
the data of `exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` with `M ≥ M₁`,
`5 (|ι| L + 2) ≤ 2M` and `13 |ι| M L < ϱ`, with `R` minus the three sums of (3.95)
(`K C₀ = 1 - R`): `‖R‖_{w_t} < 1/2` for `0 ≤ t ≤ t₀` in the weight
`w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}`, `K = Q'G'²Q'*` is invertible and
`K⁻¹ = ∑ₙ C₀ Rⁿ` (the separation sum
`exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le`, the second sum
`exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le`, the commutator sum
`exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le`, the identity
`exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` and the Neumann series
`Summable.hasSum_mul_pow_ringInverse`; the invertibility is Theorem 3.2 of the carrier,
`exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le`). -/
theorem exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq (ι : Type*) [Fintype ι]
    [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ (t₀ ϱ₁ ε₁ : ℝ) (ν₁ M₁ : ℕ), 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → M₁ ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let R := -(∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    (∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
        R : ℝ) < 1 / 2) ∧
    IsUnit (cornerGreenSq univ L k Ω U Q a) ∧
    HasSum (fun n : ℕ ↦ (∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
      cutoffDiagonal (h β)) * R ^ n) (Ring.inverse (cornerGreenSq univ L k Ω U Q a)) := by
  obtain ⟨c₁, r₁, t₁, ϱa, εa, hc₁, hr₁, ht₁, hεa, Hs⟩ :=
    exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le ι κ hL ha
  obtain ⟨c₂, X, r₂, t₂, ϱb, εb, ν₁, hc₂, hX, hr₂, ht₂, hεb, Hp⟩ :=
    exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le ι κ hL ha
  obtain ⟨c₃, t₃, ϱc, εc, hc₃, ht₃, hεc, Hc⟩ :=
    exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le ι κ hL ha
  obtain ⟨ϱd, εd, hεd, Hd⟩ := exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq ι κ hL ha
  obtain ⟨cG, tG, ϱe, εe, -, -, hεe, He⟩ :=
    exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le ι κ hL ha
  have hL0 : 0 < L := NeZero.pos L
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨M₁, hM₁⟩ := exists_forall_ge_mul_exp_add_lt_half (c₁ := c₁) (c₂ := c₂) (X := X)
    (c₃ := c₃) hr₁ hr₂ hLR
  refine ⟨min (min t₁ t₂) t₃, max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe,
    min (min (min εa εb) (min εc εd)) εe, ν₁, max M₁ 5, lt_min (lt_min ht₁ ht₂) ht₃,
    lt_min (lt_min (lt_min hεa hεb) (lt_min hεc hεd)) hεe,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e' R
  have hM5 : 5 ≤ M := (le_max_right _ _).trans hMM
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hMM
  have hϱ₀ : max (max ϱa ϱb) (max ϱc ϱd) ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    le_max_left _ _
  have hϱa : ϱa ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ₀
  have hϱb : ϱb ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ₀
  have hϱc : ϱc ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ₀
  have hϱd : ϱd ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ₀
  have hϱe : ϱe ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe := le_max_right _ _
  have hε₀ : ε ≤ min (min εa εb) (min εc εd) := hεε.trans (min_le_left _ _)
  have hεa' : ε ≤ εa := hε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb' : ε ≤ εb := hε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc' : ε ≤ εc := hε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd' : ε ≤ εd := hε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεe' : ε ≤ εe := hεε.trans (min_le_right _ _)
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  -- the three sums at every rate `0 ≤ t ≤ t₀`
  have hR : ∀ t : ℝ, 0 ≤ t → t ≤ min (min t₁ t₂) t₃ →
      (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
        R : ℝ) < 1 / 2 := by
    intro t ht htt
    have h1 := Hs N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (hϱa.trans hϱ) (hϱa.trans hA)
      (hϱa.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεa' hU D hD Ωl hΩl π hπ t ht
      (htt.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := Hp N k M M₀ A ϱ Ω hΩ h0 hk hM5 hMN hN hML hϱ13 (hϱb.trans hϱ) (hϱb.trans hA)
      (hϱb.trans hM') hM₀N hM₀M hM₀A hν hmarg F hF U ε hε hεb' hU D hD Ωl hΩl π hπ σ hσ t ht
      (htt.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 := Hc N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (hϱc.trans hϱ) (hϱc.trans hA)
      (hϱc.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεc' hU D hD Ωl hΩl π hπ t ht
      (htt.trans (min_le_right _ _))
    have hgen : ∀ (w : CornerIndex L k Ω univ κ → CornerIndex L k Ω univ κ → ℝ≥0)
        (A₁ A₂ A₃ : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ),
        (weightedRowNorm w (-(A₁ + A₂ + A₃)) : ℝ) ≤
          weightedRowNorm w A₁ + weightedRowNorm w A₂ + weightedRowNorm w A₃ :=
      fun w A₁ A₂ A₃ ↦ by
        rw [weightedRowNorm_neg]
        exact_mod_cast weightedRowNorm_add_le.trans (add_le_add weightedRowNorm_add_le le_rfl)
    refine lt_of_le_of_lt ((hgen _ _ _ _).trans (add_le_add (add_le_add h1 h2) h3)) ?_
    have := hM₁ M hM1
    linarith only [this]
  -- summability at the rate `0`
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hw0 : ∀ x y : CornerIndex L k Ω univ κ,
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (0 * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal ≠
        0 := fun x y ↦
    (Real.toNNReal_pos.2 (mul_pos (div_pos (hs y) (hs x)) (Real.exp_pos _))).ne'
  have hwm : ∀ x y z : CornerIndex L k Ω univ κ,
      (Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (0 * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1)).toNNReal ≤
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (0 * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal *
      (Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (0 * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω y.1.1 z.1.1)).toNNReal :=
      fun x y z ↦ toNNReal_div_mul_exp_le_mul (hs x) (hs y) (hs z).le le_rfl
        (layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
  have hsumR : Summable (R ^ ·) := summable_pow_of_weightedRowNorm_lt_one hw0 hwm
    (by
      have := hR 0 le_rfl (le_min (le_min ht₁.le ht₂.le) ht₃.le)
      exact_mod_cast this.trans (by norm_num : (1 / 2 : ℝ) < 1))
  -- (3.95) and the Neumann series
  have hid := (Hd N k M M₀ A ϱ Ω hΩ h0 (by omega) hMN hN hϱ8 (hϱd.trans hϱ) (hϱd.trans hA)
    (hϱd.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεd' hU D hD Ωl hΩl π hπ σ hσ).2
  have has : cornerGreenSq univ L k Ω U Q a * ∑ β, cutoffDiagonal (h β) *
      chartInverse (π β) (K' β) * cutoffDiagonal (h β) = 1 - R := by
    refine hid.trans ?_
    simp only [R, Q, Ql, K', Kg, h, e, h', e', sub_neg_eq_add]
    abel
  -- the inverse from Theorem 3.2 of the carrier
  have hK : IsUnit (cornerGreenSq univ L k Ω U Q a) :=
    (He N k Ω ϱ hΩ.isMultiscaleGeometry (hϱe.trans hϱ)
      (fun j hj hjk x hx y hy ↦ hΩ.separated_of_one_le j hj hjk x hx y hy) F hF U ε hε hεe'
      hU).1
  exact ⟨hR, hK, hsumR.hasSum_mul_pow_ringInverse has⟩

/-- **`‖R‖ < 1` and the series (3.96) at a non-constant witness**
(`exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq` with all its hypotheses at once,
at the depth-`1` data `exists_nonconstant_isDomainSequence_one`, `M ≥ M₁`): for
`d ≥ 2` (directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L N)^ι`, `M`, `ϱ`, a
domain sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L`
(nonempty and proper), a field `U` that is not constant (the plaquette class at `ε₁` holds at the
data (`exists_nonconstant_isDomainSequence_one`); the witness's type does not record it), and a cube
of `𝒟` whose cutoff is not constant, at which `‖R‖_{w_t} < 1/2` for `0 ≤ t ≤ t₀`, `t₀ > 0`,
`Q'G'²Q'*` is invertible and its inverse is the series (3.96) (with `A = M`, `M₀ = 1`, the gauge
average kernels of `contourFamily`). Every hypothesis holds at the data (the regime-dependent ones:
`M`, `A` and `ϱ` at least `ϱ₁`, `M ≥ M₁`, `ε ≤ ε₁`, `ν₁ ≤ N`): they are the conjuncts of
`exists_nonconstant_isDomainSequence_one` (`M = L P`, `N = M Q` with `P`, `Q` large). -/
theorem exists_nonconstant_isUnit_and_hasSum_cornerGreenSq
    (ι : Type*) [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ}
    (ha : 0 < a) :
    ∃ (t₀ : ℝ) (N M : ℕ) (_ : NeZero N) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
      0 < t₀ ∧ IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ l l', U l ≠ U l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
        β.2 ∈ coverCentres L N 1 M Ω β.1), ∃ x y,
          coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M Ω β.1 β.2 y) ∧
    let D := (range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
      β.2 ∈ coverCentres L N 1 M Ω β.1
    let Ωl := fun (β : D) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M M β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M M β.1.1 n)
    let π := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        CornerIndex L 1 (Ωl β) (Ωl β 0) κ ≃. CornerIndex L 1 Ω univ κ)
    let σ := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ Ωl β 0} ≃.
          {x : (ι → ZMod (towerSize L N 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))})
    let Q := cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)
    let Ql := fun β : D ↦
      cellKernelMatrix L 1 (Ωl β) (gaugeAverageKernel L N 1 contourFamily 1 (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a)) *
      (averageOn univ L 1 Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N 1 M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let R := -(∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    (∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ κ ↦
        (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω x.1.1 y.1.1)).toNNReal)
        R : ℝ) < 1 / 2) ∧
    IsUnit (cornerGreenSq univ L 1 Ω U Q a) ∧
    HasSum (fun n : ℕ ↦ (∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
      cutoffDiagonal (h β)) * R ^ n) (Ring.inverse (cornerGreenSq univ L 1 Ω U Q a)) := by
  obtain ⟨t₁, ϱ₁, ε₁, ν₁, M₁, ht₁, hε₁, H⟩ :=
    exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq ι κ hL ha
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, hM₁, -, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, hν, hmarg, hU⟩ := exists_nonconstant_isDomainSequence_one ι κ hL hμν ϱ₁ hε₁ ν₁ M₁
  refine ⟨t₁, N, M, inferInstance, ϱ, Ω, U, ht₁, hΩ, h0, hne, hout, hUne, hβ, ?_⟩
  intro D Ωl π σ Qm Ql K' Kg h e h' e' R
  exact H N 1 M 1 M ϱ Ω hΩ h0 one_pos hM₁ hMN hN hML hϱ13 hϱ hA hϱM (one_dvd _)
    (by rwa [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₁
    hε₁.le le_rfl hU D rfl Ωl (fun _ _ ↦ rfl) π (fun _ ↦ rfl) σ (fun _ ↦ rfl)

/-- **The series (3.96) in the weight `w_t`, at the model** (T. Bałaban, CMP 99 (1985), 389,
p. 411: the series (3.96) converges in the weighted supremum norm of (3.48); Theorem 3.9,
p. 413). Weaker than the print: the plaquette class in the place of (3.35); `0 < k` and
`ν₁ L^k ≤ L^k N` (from `exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`); the
change-of-domain factor `X / M + e^{-r (2M / (5L) - 2)}` in the place of
`e^{-2δ₀ M} ≤ (2δ₀ M)⁻¹` (through the choice of `M₁`); and the norm: the weighted row norm in the
weight `w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}` of the bounds of (3.95) is
WEAKER than the norm of (3.48) (a row bound in `w_t` loses `ℓ(x)^{d+4}` against the symmetric
weight of Theorem 3.2). For `L ≥ 2` and `a > 0` there are `c₀ ≥ 0`, a rate `t₀ > 0`, `ϱ₁`,
`ε₁ > 0`, `ν₁` and `M₁`, depending on `d`, the number of colours, `L` and `a` only, such that for
the data of `exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`, with
`C₀ = ∑_□ h_□ C_□ h_□` and `R` the remainder of (3.95), for `0 ≤ t ≤ t₀`: `‖C₀‖_{w_t} ≤ c₀` and
the terms of (3.96) have `‖C₀ Rⁿ‖_{w_t} ≤ c₀ 2⁻ⁿ` (the new content:
`exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le` at the identity with the rate of
Theorem 3.2, `toNNReal_div_mul_exp_le_mul` and `Matrix.weightedRowNorm_mul_pow_le`), and
`‖(Q'G'²Q'*)⁻¹‖_{w_t} ≤ 2 c₀` (Theorem 3.2 of the carrier,
`exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le`, which bounds the
inverse in the stronger symmetric weight). -/
theorem exists_weightedRowNorm_ringInverse_cornerGreenSq_le (ι : Type*) [Fintype ι]
    [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ (c₀ t₀ ϱ₁ ε₁ : ℝ) (ν₁ M₁ : ℕ), 0 ≤ c₀ ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → M₁ ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let R := -(∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let C₀ := ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let w := fun (t : ℝ) (x y : CornerIndex L k Ω univ κ) ↦
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) C₀ : ℝ) ≤ c₀ ∧
      (∀ n : ℕ, (weightedRowNorm (w t) (C₀ * R ^ n) : ℝ) ≤ c₀ * (1 / 2) ^ n) ∧
      (weightedRowNorm (w t) (Ring.inverse (cornerGreenSq univ L k Ω U Q a)) : ℝ) ≤ 2 * c₀ := by
  obtain ⟨t₃, ϱ₃, ε₃, ν₁, M₁, ht₃, hε₃, H3⟩ :=
    exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq ι κ hL ha
  obtain ⟨B, b, ϱG, εG, hB, hb, hεG, HG⟩ :=
    exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le ι κ hL ha
  obtain ⟨cG, tG, ϱe, εe, hcG, htG, hεe, He⟩ :=
    exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le ι κ hL ha
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (b / 2) + 0 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by omega
  have hc₀ : 0 ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hB zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _)))
  refine ⟨max (((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2)))) cG,
    min (min t₃ (b / 2)) tG, max (max (max ϱ₃ ϱG) ϱS) ϱe, min (min ε₃ εG) εe, ν₁, max M₁ 5,
    le_max_of_le_left hc₀, lt_min (lt_min ht₃ (half_pos hb)) htG,
    lt_min (lt_min hε₃ hεG) hεe,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e' R C₀ w t ht htt
  have hL0 : 0 < L := NeZero.pos L
  have hM5 : 5 ≤ M := (le_max_right _ _).trans hMM
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hMM
  have hϱ₀ : max (max ϱ₃ ϱG) ϱS ≤ max (max (max ϱ₃ ϱG) ϱS) ϱe := le_max_left _ _
  have hϱ3 : ϱ₃ ≤ max (max (max ϱ₃ ϱG) ϱS) ϱe :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ₀
  have hϱG : ϱG ≤ max (max (max ϱ₃ ϱG) ϱS) ϱe :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ₀
  have hϱSS : ϱS ≤ ϱ := ((le_max_right _ _).trans hϱ₀).trans hϱ
  have hϱe : ϱe ≤ ϱ := (le_max_right _ _).trans hϱ
  have hε₀ : ε ≤ min ε₃ εG := hεε.trans (min_le_left _ _)
  have ht₀ : t ≤ min t₃ (b / 2) := htt.trans (min_le_left _ _)
  have hcond : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 2 * (ϱ - 1) :=
    (two_mul_mul_le_div_two_mul_sub_one (half_pos hb) le_rfl hϱS).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hϱSS]) (by positivity))
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  -- the identity as a piece: `C₀` in the weight `w_t`
  have hX1 : ∀ (β : D) (x : CornerIndex L k Ω univ κ), ∑ z : CornerIndex L k Ω univ κ,
      (if h β z ≠ 0 then Real.exp (b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1) /
        (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
      ‖(1 : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ) x z‖ ≤ 1 := by
    intro β x
    rw [Finset.sum_eq_single x (fun z _ hz ↦ by rw [one_apply_ne' hz, norm_zero, mul_zero])
      (fun hx ↦ absurd (mem_univ x) hx), one_apply_eq, norm_one, mul_one]
    split_ifs
    · rw [layerDist_self (Nat.cast_nonneg L), mul_zero, Real.exp_zero]
      have h1 : (1 : ℝ) ≤ Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) :=
        Real.one_le_sqrt.2 (one_le_pow₀ (one_le_layerScale hL1 _))
      exact (div_le_one (mul_pos (hs x) (hs x))).2 (one_le_mul_of_one_le_of_one_le h1 h1)
    · exact zero_le_one
  have hC := HG N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (hϱG.trans hϱ) (hϱG.trans hA)
    (hϱG.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε (hε₀.trans (min_le_right _ _)) hU D hD Ωl
    hΩl π hπ b hb le_rfl hcond 1 (fun _ ↦ 1) zero_le_one hX1 t ht
    (ht₀.trans (min_le_right _ _))
  have hC0 : (weightedRowNorm (w t) C₀ : ℝ) ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2))) := by
    have e1 : C₀ = ∑ β, (1 : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) := by
      simp only [C₀, Matrix.one_mul]
    rw [e1]
    exact hC
  -- the remainder and the weight at the rate `t`
  have H3' := H3 N k M M₀ A ϱ Ω hΩ h0 hk hM1 hMN hN hML hϱ13 (hϱ3.trans hϱ) (hϱ3.trans hA)
    (hϱ3.trans hM') hM₀N hM₀M hM₀A hν hmarg F hF U ε hε (hε₀.trans (min_le_left _ _)) hU D hD
    Ωl hΩl π hπ σ hσ
  have hRt : (weightedRowNorm (w t) R : ℝ) < 1 / 2 := H3'.1 t ht (ht₀.trans (min_le_left _ _))
  have hwm : ∀ x y z : CornerIndex L k Ω univ κ, w t x z ≤ w t x y * w t y z := fun x y z ↦
    toNNReal_div_mul_exp_le_mul (hs x) (hs y) (hs z).le ht
      (layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
  refine ⟨hC0.trans (le_max_left _ _), fun n ↦ ?_, ?_⟩
  · -- the terms of the series
    have h1 := weightedRowNorm_mul_pow_le hwm C₀ R n
    calc (weightedRowNorm (w t) (C₀ * R ^ n) : ℝ) ≤
          weightedRowNorm (w t) C₀ * (weightedRowNorm (w t) R : ℝ) ^ n := by exact_mod_cast h1
      _ ≤ _ := mul_le_mul hC0 (pow_le_pow_left₀ (NNReal.coe_nonneg _) hRt.le n)
          (pow_nonneg (NNReal.coe_nonneg _) n) hc₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by norm_num) n)
  · -- the inverse, from Theorem 3.2 of the carrier
    have hK := (He N k Ω ϱ hΩ.isMultiscaleGeometry hϱe
      (fun j hj hjk x hx y hy ↦ hΩ.separated_of_one_le j hj hjk x hx y hy) F hF U ε hε
      (hεε.trans (min_le_right _ _)) hU).2.2 t ht (htt.trans (min_le_right _ _))
    refine hK.trans ?_
    have h1 := le_max_right (((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2)))) cG
    have h2 := hc₀.trans (le_max_left _ cG)
    linarith only [h1, h2]

/-- **The series (3.96) in the weight `w_t` at a non-constant witness**
(`exists_weightedRowNorm_ringInverse_cornerGreenSq_le` with all its hypotheses at once, at the
depth-`1` data `exists_nonconstant_isDomainSequence_one`, `M ≥ M₁`): for `d ≥ 2`
(directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L N)^ι`, `M`, `ϱ`, a domain
sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L` (nonempty and
proper), a field `U` that is not constant (the plaquette class at `ε₁` holds at the data
(`exists_nonconstant_isDomainSequence_one`); the witness's type does not record it), and a cube of
`𝒟` whose cutoff is not constant, at which, for `0 ≤ t ≤ t₀`, `t₀ > 0`: `‖C₀‖_{w_t} ≤ c₀`,
`‖C₀ Rⁿ‖_{w_t} ≤ c₀ 2⁻ⁿ` and `‖(Q'G'²Q'*)⁻¹‖_{w_t} ≤ 2 c₀` (with `A = M`, `M₀ = 1`, the gauge
average kernels of `contourFamily`). Every hypothesis holds at the data (the regime-dependent ones:
`M`, `A` and `ϱ` at least `ϱ₁`, `M ≥ M₁`, `ε ≤ ε₁`, `ν₁ ≤ N`): they are the conjuncts of
`exists_nonconstant_isDomainSequence_one` (`M = L P`, `N = M Q` with `P`, `Q` large). -/
theorem exists_nonconstant_weightedRowNorm_ringInverse_cornerGreenSq_le
    (ι : Type*) [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ}
    (ha : 0 < a) :
    ∃ (c₀ t₀ : ℝ) (N M : ℕ) (_ : NeZero N) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
      0 < t₀ ∧ IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ l l', U l ≠ U l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
        β.2 ∈ coverCentres L N 1 M Ω β.1), ∃ x y,
          coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M Ω β.1 β.2 y) ∧
    let D := (range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
      β.2 ∈ coverCentres L N 1 M Ω β.1
    let Ωl := fun (β : D) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M M β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M M β.1.1 n)
    let π := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        CornerIndex L 1 (Ωl β) (Ωl β 0) κ ≃. CornerIndex L 1 Ω univ κ)
    let σ := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ Ωl β 0} ≃.
          {x : (ι → ZMod (towerSize L N 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))})
    let Q := cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)
    let Ql := fun β : D ↦
      cellKernelMatrix L 1 (Ωl β) (gaugeAverageKernel L N 1 contourFamily 1 (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a)) *
      (averageOn univ L 1 Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N 1 M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let R := -(∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let C₀ := ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let w := fun (t : ℝ) (x y : CornerIndex L 1 Ω univ κ) ↦
      (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω x.1.1 y.1.1)).toNNReal
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) C₀ : ℝ) ≤ c₀ ∧
      (∀ n : ℕ, (weightedRowNorm (w t) (C₀ * R ^ n) : ℝ) ≤ c₀ * (1 / 2) ^ n) ∧
      (weightedRowNorm (w t) (Ring.inverse (cornerGreenSq univ L 1 Ω U Q a)) : ℝ) ≤ 2 * c₀ := by
  obtain ⟨c₀, t₁, ϱ₁, ε₁, ν₁, M₁, -, ht₁, hε₁, H⟩ :=
    exists_weightedRowNorm_ringInverse_cornerGreenSq_le ι κ hL ha
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, hM₁, -, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, hν, hmarg, hU⟩ := exists_nonconstant_isDomainSequence_one ι κ hL hμν ϱ₁ hε₁ ν₁ M₁
  refine ⟨c₀, t₁, N, M, inferInstance, ϱ, Ω, U, ht₁, hΩ, h0, hne, hout, hUne, hβ, ?_⟩
  intro D Ωl π σ Qm Ql K' Kg h e h' e' R C₀ w
  exact H N 1 M 1 M ϱ Ω hΩ h0 one_pos hM₁ hMN hN hML hϱ13 hϱ hA hϱM (one_dvd _)
    (by rwa [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₁
    hε₁.le le_rfl hU D rfl Ωl (fun _ _ ↦ rfl) π (fun _ ↦ rfl) σ (fun _ ↦ rfl)

/-- **The walk series (3.98) and the bound (3.99), in weaker forms, with a per-step factor
decaying in `M`, at the model** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.9, (3.98)–(3.99),
p. 413). Weaker than the print, first: the per-step factor is
`q(M) = c₁ e^{-r₁ (M - 1) / L} + c₂ (X / M + e^{-r₂ (2M / (5L) - 2)}) + c₃ L² / M` (two terms
`c / M` and two exponentials in `M / L`, the constants depending on `d`, the number of colours,
`L` and `a`), where (3.99) has `O(M^{-1/2})^{|ω|} M^{-|ω|/2}`, that is `O(M⁻¹)` per step; a bound
`q(M) ≤ C / M` is not stated; the weight carries the distance `ρ(x, y)` of the end points, not
the distance `d(ω, y, y')` of (3.93) relative to the walk; the `X_i` are single cubes of `𝒟`, not
connected unions of cubes; the walks run over all sequences of cubes, with no condition
`X_{i-1} ∩ X_i ≠ ∅` and no index `α` (the factor `T_□` of a cube is minus the sum of its three
pieces in (3.95)); the factors carry the global `G'` and `Q'G'²Q'*`, so they are NOT localized
and a term depends on all of `U`, not on `U` restricted to `X̃₀⁵ ∪ ⋯ ∪ X̃ₙ⁵`; the bound is in the
weight `w_t` (weaker than the norm of (3.48)) and summed over the walks of one length, not the
pointwise (3.99); the plaquette class in the place of (3.35); `0 < k` and `ν₁ L^k ≤ L^k N`; the
factor `X / M + e^{-r (2M / (5L) - 2)}` in the place of `e^{-2δ₀ M}`. For `L ≥ 2` and `a > 0`
there are `c₀ ≥ 0`, a rate `t₀ > 0`, `ϱ₁`, `ε₁ > 0`, `c₁, c₂, X, c₃ ≥ 0`, `r₁, r₂ > 0`, `ν₁` and
`M₁`, depending on `d`, the number of colours, `L` and `a` only, such that for the data of
`exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`, with `P_□ = h_□ C_□ h_□` and
`T_□` minus the three pieces of the cube (`∑ P = C₀`, `∑ T = R`): `q(M) < 1/2`, `Q'G'²Q'*` is
invertible, `(Q'G'²Q'*)⁻¹ = ∑_ω P_{ω₀} T_{ω₁} ⋯ T_{ωₙ}` over all walks `ω` of cubes of all
lengths, and for `0 ≤ t ≤ t₀`, in the weight
`w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}`: `‖∑_□ |P_□|‖_{w_t} ≤ c₀`,
`‖∑_□ |T_□|‖_{w_t} ≤ q(M)` and `‖∑_{|ω| = n} |P_{ω₀} T_{ω₁} ⋯ T_{ωₙ}|‖_{w_t} ≤ c₀ q(M)ⁿ`
(entrywise norms). From the majorant forms of the three sums of (3.95), each bounded by one term
of `q(M)` (`exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le`,
`exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le`,
`exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le`) and of `C₀`
(`exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le` at the identity), the
identity (3.95) (`exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq`), the choice of `M`
(`exists_forall_ge_mul_exp_add_lt_half`), and the walk expansion
`Matrix.isUnit_and_hasSum_walkProd_of_weightedRowNorm` with
`Matrix.weightedRowNorm_sum_map_norm_walkProd_le`. -/
theorem exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add (ι : Type*)
    [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ (c₀ t₀ ϱ₁ ε₁ c₁ r₁ c₂ X r₂ c₃ : ℝ) (ν₁ M₁ : ℕ), 0 ≤ c₀ ∧ 0 < t₀ ∧ 0 < ε₁ ∧ 0 ≤ c₁ ∧
    0 < r₁ ∧ 0 ≤ c₂ ∧ 0 ≤ X ∧ 0 < r₂ ∧ 0 ≤ c₃ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → M₁ ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let w := fun (t : ℝ) (x y : CornerIndex L k Ω univ κ) ↦
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal
    let q := c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) +
      c₂ * (X / M + Real.exp (-(r₂ * (2 * (M : ℝ) / (5 * L) - 2)))) + c₃ * (L : ℝ) ^ 2 / M
    q < 1 / 2 ∧ IsUnit (cornerGreenSq univ L k Ω U Q a) ∧
    HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
      (Ring.inverse (cornerGreenSq univ L k Ω U Q a)) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ ∧
      (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) ≤ q ∧
      ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) :
        ℝ) ≤ c₀ * q ^ n := by
  obtain ⟨c₁, r₁, t₁, ϱa, εa, hc₁, hr₁, ht₁, hεa, Hs⟩ :=
    exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le ι κ hL ha
  obtain ⟨c₂, X, r₂, t₂, ϱb, εb, ν₁, hc₂, hX, hr₂, ht₂, hεb, Hp⟩ :=
    exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le ι κ hL ha
  obtain ⟨c₃, t₃, ϱc, εc, hc₃, ht₃, hεc, Hc⟩ :=
    exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le ι κ hL ha
  obtain ⟨ϱd, εd, hεd, Hd⟩ := exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq ι κ hL ha
  obtain ⟨B, b, ϱG, εG, hB, hb, hεG, HG⟩ :=
    exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le ι κ hL ha
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : 1 ≤ L := by omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨M₁, hM₁⟩ := exists_forall_ge_mul_exp_add_lt_half (c₁ := c₁) (c₂ := c₂) (X := X)
    (c₃ := c₃) hr₁ hr₂ hLR
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (b / 2) + 0 := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀ : ℝ, c₀ = ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2))) := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c₀ := by
    rw [hc₀d]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hB zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _)))
  obtain ⟨t₀, ht₀d⟩ : ∃ t₀ : ℝ, t₀ = min (min (min t₁ t₂) t₃) (b / 2) := ⟨_, rfl⟩
  obtain ⟨ϱ₁, hϱ₁d⟩ : ∃ ϱ₁ : ℝ, ϱ₁ = max (max (max ϱa ϱb) (max ϱc ϱd)) (max ϱG ϱS) :=
    ⟨_, rfl⟩
  obtain ⟨ε₁, hε₁d⟩ : ∃ ε₁ : ℝ, ε₁ = min (min (min εa εb) (min εc εd)) εG := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by
    rw [ht₀d]
    exact lt_min (lt_min (lt_min ht₁ ht₂) ht₃) (half_pos hb)
  have hε₁0 : 0 < ε₁ := by
    rw [hε₁d]
    exact lt_min (lt_min (lt_min hεa hεb) (lt_min hεc hεd)) hεG
  refine ⟨c₀, t₀, ϱ₁, ε₁, c₁, r₁, c₂, X, r₂, c₃, ν₁, max M₁ 5, hc₀, ht₀0, hε₁0, hc₁, hr₁, hc₂,
    hX, hr₂, hc₃,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e' P T w q
  have hM5 : 5 ≤ M := (le_max_right _ _).trans hMM
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hMM
  -- the regime constants
  have ht₀1 : t₀ ≤ t₁ := by
    rw [ht₀d]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₀2 : t₀ ≤ t₂ := by
    rw [ht₀d]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht₀3 : t₀ ≤ t₃ := by
    rw [ht₀d]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have ht₀b : t₀ ≤ b / 2 := by
    rw [ht₀d]
    exact min_le_right _ _
  have hϱa : ϱa ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hϱb : ϱb ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hϱc : ϱc ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hϱd : ϱd ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hϱG : ϱG ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱSS : ϱS ≤ ϱ := by
    refine le_trans ?_ hϱ
    rw [hϱ₁d]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hεa' : ε ≤ εa := hεε.trans (by
    rw [hε₁d]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεb' : ε ≤ εb := hεε.trans (by
    rw [hε₁d]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεc' : ε ≤ εc := hεε.trans (by
    rw [hε₁d]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεd' : ε ≤ εd := hεε.trans (by
    rw [hε₁d]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεG' : ε ≤ εG := hεε.trans (by
    rw [hε₁d]
    exact min_le_right _ _)
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 2 * (ϱ - 1) :=
    (two_mul_mul_le_div_two_mul_sub_one (half_pos hb) le_rfl hϱS).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hϱSS]) (by positivity))
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hX1 : ∀ (β : D) (x : CornerIndex L k Ω univ κ), ∑ z : CornerIndex L k Ω univ κ,
      (if h β z ≠ 0 then Real.exp (b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1) /
        (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
      ‖(1 : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ) x z‖ ≤ 1 := by
    intro β x
    rw [Finset.sum_eq_single x (fun z _ hz ↦ by rw [one_apply_ne' hz, norm_zero, mul_zero])
      (fun hx ↦ absurd (mem_univ x) hx), one_apply_eq, norm_one, mul_one]
    split_ifs
    · rw [layerDist_self (Nat.cast_nonneg L), mul_zero, Real.exp_zero]
      have h1 : (1 : ℝ) ≤ Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) :=
        Real.one_le_sqrt.2 (one_le_pow₀ (one_le_layerScale hL1 _))
      exact (div_le_one (mul_pos (hs x) (hs x))).2 (one_le_mul_of_one_le_of_one_le h1 h1)
    · exact zero_le_one
  -- the majorant of `P`: `C₀` at the identity pieces
  have hPt : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ := by
    intro t ht htt
    have hC := HG N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (hϱG.trans hϱ) (hϱG.trans hA)
      (hϱG.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεG' hU D hD Ωl hΩl π hπ b hb le_rfl
      hcond 1 (fun _ ↦ 1) zero_le_one hX1 t ht (htt.trans ht₀b)
    have e1 : ∑ β, (P β).map (‖·‖) = ∑ β, ((1 : Matrix (CornerIndex L k Ω univ κ)
        (CornerIndex L k Ω univ κ) ℂ) * cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
          cutoffDiagonal (h β)).map (‖·‖) := by
      simp only [P, Matrix.one_mul]
    rw [e1]
    exact hC.trans (le_of_eq hc₀d.symm)
  -- the majorant of `T`: the three sums of (3.95) in majorant form
  have hgen : ∀ (w₀ : CornerIndex L k Ω univ κ → CornerIndex L k Ω univ κ → ℝ≥0)
      (A₁ A₂ A₃ : D → Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ),
      (weightedRowNorm w₀ (∑ β, (-(A₁ β + A₂ β + A₃ β)).map (‖·‖)) : ℝ) ≤
        weightedRowNorm w₀ (∑ β, (A₁ β).map (‖·‖)) + weightedRowNorm w₀ (∑ β, (A₂ β).map (‖·‖)) +
          weightedRowNorm w₀ (∑ β, (A₃ β).map (‖·‖)) := fun w₀ A₁ A₂ A₃ ↦ by
    have e1 : ∑ β, (-(A₁ β + A₂ β + A₃ β)).map (‖·‖) = ∑ β, (A₁ β + A₂ β + A₃ β).map (‖·‖) :=
      Finset.sum_congr rfl fun β _ ↦ by
        ext x y
        simp only [map_apply, Matrix.neg_apply, norm_neg]
    rw [e1]
    exact_mod_cast (weightedRowNorm_sum_map_norm_add_le (fun β ↦ A₁ β + A₂ β) A₃).trans
      (add_le_add (weightedRowNorm_sum_map_norm_add_le A₁ A₂) le_rfl)
  have hqh : q < 1 / 2 := hM₁ M hM1
  have hTt : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) ≤ q := by
    intro t ht htt
    have h1 := Hs N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (hϱa.trans hϱ) (hϱa.trans hA)
      (hϱa.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεa' hU D hD Ωl hΩl π hπ t ht
      (htt.trans ht₀1)
    have h2 := Hp N k M M₀ A ϱ Ω hΩ h0 hk hM5 hMN hN hML hϱ13 (hϱb.trans hϱ) (hϱb.trans hA)
      (hϱb.trans hM') hM₀N hM₀M hM₀A hν hmarg F hF U ε hε hεb' hU D hD Ωl hΩl π hπ σ hσ t ht
      (htt.trans ht₀2)
    have h3 := Hc N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (hϱc.trans hϱ) (hϱc.trans hA)
      (hϱc.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεc' hU D hD Ωl hΩl π hπ t ht
      (htt.trans ht₀3)
    exact (hgen _ _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
  -- (3.95): `K ∑ P = 1 - ∑ T`
  have hid := (Hd N k M M₀ A ϱ Ω hΩ h0 (by omega) hMN hN hϱ8 (hϱd.trans hϱ) (hϱd.trans hA)
    (hϱd.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεd' hU D hD Ωl hΩl π hπ σ hσ).2
  have has : cornerGreenSq univ L k Ω U Q a * ∑ β, P β = 1 - ∑ β, T β := by
    refine hid.trans ?_
    simp only [T, Q, Ql, K', Kg, h, e, h', e', Finset.sum_neg_distrib, Finset.sum_add_distrib,
      sub_neg_eq_add]
    abel
  -- the weights
  have hwm : ∀ t : ℝ, 0 ≤ t → ∀ x y z : CornerIndex L k Ω univ κ,
      w t x z ≤ w t x y * w t y z := fun t ht x y z ↦
    toNNReal_div_mul_exp_le_mul (hs x) (hs y) (hs z).le ht
      (layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
  have hw0 : ∀ x y : CornerIndex L k Ω univ κ, w 0 x y ≠ 0 := fun x y ↦
    (Real.toNNReal_pos.2 (mul_pos (div_pos (hs y) (hs x)) (Real.exp_pos _))).ne'
  -- the walk expansion
  have hq : weightedRowNorm (w 0) (∑ β, (T β).map (‖·‖)) < 1 := by
    have := hTt 0 le_rfl ht₀0.le
    exact_mod_cast (this.trans_lt hqh).trans (by norm_num : (1 / 2 : ℝ) < 1)
  have hwalk := isUnit_and_hasSum_walkProd_of_weightedRowNorm hw0 (hwm 0 le_rfl) has le_rfl
    le_rfl hq
  refine ⟨hqh, hwalk.1, hwalk.2.1, fun t ht htt ↦ ⟨hPt t ht htt, hTt t ht htt, fun n ↦ ?_⟩⟩
  have h1 := weightedRowNorm_sum_map_norm_walkProd_le (hwm t ht) P T n
  have hP' := hPt t ht htt
  have hT' := hTt t ht htt
  calc (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) : ℝ)
      ≤ weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) *
          (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) ^ n := by exact_mod_cast h1
    _ ≤ c₀ * q ^ n := mul_le_mul hP' (pow_le_pow_left₀ (NNReal.coe_nonneg _) hT' n)
        (pow_nonneg (NNReal.coe_nonneg _) n) hc₀

/-- **The walk series (3.98) and the bound (3.99), in weaker forms, at the model** (T. Bałaban,
CMP 99 (1985), 389, Theorem 3.9, (3.98)–(3.99), p. 413). Weaker than the print, first: the
per-step factor is `1/2` (`‖∑_□ |T_□|‖_{w_t} < 1/2`, the walks of length `n` at most `c₀ 2⁻ⁿ`),
where (3.99) has `O(M^{-1/2})^{|ω|} M^{-|ω|/2}`, that is `O(M⁻¹)` per step, decaying in `M`; the
sibling `exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add` narrows this to the
per-step factor `q(M) = c₁ e^{-r₁ (M - 1) / L} + c₂ (X / M + e^{-r₂ (2M / (5L) - 2)}) + c₃ L² / M`
(two terms `c / M` and two exponentials in `M / L`, the constants depending on `d`, the number of
colours, `L` and `a`; a bound `q(M) ≤ C / M` is not stated) and the walks of length `n` at most
`c₀ q(M)ⁿ`; the weight carries the distance `ρ(x, y)` of the end points, not the distance
`d(ω, y, y')` of (3.93) relative to the walk; the `X_i` are single cubes of `𝒟`, not connected
unions of cubes; the walks run over all sequences of cubes, with no condition
`X_{i-1} ∩ X_i ≠ ∅` and no index `α` (the factor `T_□` of a cube is minus the sum of its three
pieces in (3.95)); the factors carry the global `G'` and `Q'G'²Q'*`, so they are NOT localized
and a term depends on all of `U`, not on `U` restricted to `X̃₀⁵ ∪ ⋯ ∪ X̃ₙ⁵`; the bound is in the
weight `w_t` (weaker than the norm of (3.48)) and summed over the walks of one length, not the
pointwise (3.99); the plaquette class in the place of (3.35); `0 < k` and `ν₁ L^k ≤ L^k N`; the
factor `X / M + e^{-r (2M / (5L) - 2)}` in the place of `e^{-2δ₀ M}`. For `L ≥ 2` and `a > 0`
there are `c₀ ≥ 0`, a rate `t₀ > 0`, `ϱ₁`, `ε₁ > 0`, `ν₁` and `M₁`, depending on `d`, the number
of colours, `L` and `a` only, such that for the data of
`exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`, with `P_□ = h_□ C_□ h_□` (the
term `R'_0(□)` of the print; `∑ P = C₀`) and `T_□` minus the three pieces of the cube
(`∑ T = R`): `Q'G'²Q'*` is invertible, `(Q'G'²Q'*)⁻¹ = ∑_ω P_{ω₀} T_{ω₁} ⋯ T_{ωₙ}` over all walks
`ω` of cubes of all lengths, absolutely convergent, and for `0 ≤ t ≤ t₀`, in the weight
`w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}`: `‖∑_□ |P_□|‖_{w_t} ≤ c₀`,
`‖∑_□ |T_□|‖_{w_t} < 1/2` and `‖∑_{|ω| = n} |P_{ω₀} T_{ω₁} ⋯ T_{ωₙ}|‖_{w_t} ≤ c₀ 2⁻ⁿ` (entrywise
norms). The corollary at `q(M) < 1/2` of
`exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`, whose proof reads the majorant
forms of the three sums of (3.95) and of `C₀`, the identity (3.95), the choice of `M`
(`exists_forall_ge_mul_exp_add_lt_half`) and the walk expansion
`Matrix.isUnit_and_hasSum_walkProd_of_weightedRowNorm` with
`Matrix.weightedRowNorm_sum_map_norm_walkProd_le`. -/
theorem exists_isUnit_and_hasSum_walkProd_cornerGreenSq (ι : Type*) [Fintype ι]
    [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ (c₀ t₀ ϱ₁ ε₁ : ℝ) (ν₁ M₁ : ℕ), 0 ≤ c₀ ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → M₁ ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let w := fun (t : ℝ) (x y : CornerIndex L k Ω univ κ) ↦
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal
    IsUnit (cornerGreenSq univ L k Ω U Q a) ∧
    HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
      (Ring.inverse (cornerGreenSq univ L k Ω U Q a)) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ ∧
      (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) < 1 / 2 ∧
      ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) :
        ℝ) ≤ c₀ * (1 / 2) ^ n := by
  obtain ⟨c₀, t₀, ϱ₁, ε₁, c₁, r₁, c₂, X, r₂, c₃, ν₁, M₁, hc₀, ht₀, hε₁, -, -, -, -, -, -, H⟩ :=
    exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add ι κ hL ha
  refine ⟨c₀, t₀, ϱ₁, ε₁, ν₁, M₁, hc₀, ht₀, hε₁,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e' P T w
  obtain ⟨hq, hu, hs, hb⟩ := H N k M M₀ A ϱ Ω hΩ h0 hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M
    hM₀A hν hmarg F hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ
  refine ⟨hu, hs, fun t ht htt ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb t ht htt
  exact ⟨h1, h2.trans_lt hq, fun n ↦ (h3 n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((NNReal.coe_nonneg _).trans h2) hq.le n) hc₀)⟩

/-- **The walk series (3.98) and the bound (3.99), in weaker forms, at a non-constant witness**
(`exists_isUnit_and_hasSum_walkProd_cornerGreenSq` with all its hypotheses at once, at the
depth-`1` data `exists_nonconstant_isDomainSequence_one`, `M ≥ M₁`; weaker than the print as that
theorem: the per-step factor `1/2` where (3.99) has `O(M⁻¹)` (the sibling with the factor `q(M)`
decaying in `M`: `exists_nonconstant_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`), the distance
of the end points in the place of the distance (3.93) relative to the walk, single cubes in the
place of connected unions, walks without the intersection condition and the index `α`, factors
not localized, the bound in `w_t` summed over the walks of one length). For `d ≥ 2` (directions
`μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L N)^ι`, `M`, `ϱ`, a domain sequence of
depth `1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L` (nonempty and proper), a
field `U` that is not constant (the plaquette class at `ε₁` holds at the data
(`exists_nonconstant_isDomainSequence_one`); the witness's type does not record it), and a cube of
`𝒟` whose cutoff is not constant, at which `Q'G'²Q'*` is invertible, its inverse is the sum over all
walks of cubes of `P_{ω₀} T_{ω₁} ⋯ T_{ωₙ}`, and for `0 ≤ t ≤ t₀`, `t₀ > 0`:
`‖∑_□ |P_□|‖_{w_t} ≤ c₀`, `‖∑_□ |T_□|‖_{w_t} < 1/2` and the walks of length `n` contribute at most
`c₀ 2⁻ⁿ` (with `A = M`, `M₀ = 1`, the gauge average kernels of `contourFamily`). Every hypothesis
holds at the data (the regime-dependent ones: `M`, `A` and `ϱ` at least `ϱ₁`, `M ≥ M₁`,
`ε ≤ ε₁`, `ν₁ ≤ N`): they are the conjuncts of `exists_nonconstant_isDomainSequence_one`
(`M = L P`, `N = M Q` with `P`, `Q` large). -/
theorem exists_nonconstant_hasSum_walkProd_cornerGreenSq
    (ι : Type*) [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ}
    (ha : 0 < a) :
    ∃ (c₀ t₀ : ℝ) (N M : ℕ) (_ : NeZero N) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
      0 < t₀ ∧ IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ l l', U l ≠ U l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
        β.2 ∈ coverCentres L N 1 M Ω β.1), ∃ x y,
          coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M Ω β.1 β.2 y) ∧
    let D := (range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
      β.2 ∈ coverCentres L N 1 M Ω β.1
    let Ωl := fun (β : D) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M M β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M M β.1.1 n)
    let π := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        CornerIndex L 1 (Ωl β) (Ωl β 0) κ ≃. CornerIndex L 1 Ω univ κ)
    let σ := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ Ωl β 0} ≃.
          {x : (ι → ZMod (towerSize L N 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))})
    let Q := cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)
    let Ql := fun β : D ↦
      cellKernelMatrix L 1 (Ωl β) (gaugeAverageKernel L N 1 contourFamily 1 (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a)) *
      (averageOn univ L 1 Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N 1 M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let w := fun (t : ℝ) (x y : CornerIndex L 1 Ω univ κ) ↦
      (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω x.1.1 y.1.1)).toNNReal
    IsUnit (cornerGreenSq univ L 1 Ω U Q a) ∧
    HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
      (Ring.inverse (cornerGreenSq univ L 1 Ω U Q a)) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ ∧
      (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) < 1 / 2 ∧
      ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) :
        ℝ) ≤ c₀ * (1 / 2) ^ n := by
  obtain ⟨c₀, t₁, ϱ₁, ε₁, ν₁, M₁, -, ht₁, hε₁, H⟩ :=
    exists_isUnit_and_hasSum_walkProd_cornerGreenSq ι κ hL ha
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, hM₁, -, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, hν, hmarg, hU⟩ := exists_nonconstant_isDomainSequence_one ι κ hL hμν ϱ₁ hε₁ ν₁ M₁
  refine ⟨c₀, t₁, N, M, inferInstance, ϱ, Ω, U, ht₁, hΩ, h0, hne, hout, hUne, hβ, ?_⟩
  intro D Ωl π σ Qm Ql K' Kg h e h' e' P T w
  exact H N 1 M 1 M ϱ Ω hΩ h0 one_pos hM₁ hMN hN hML hϱ13 hϱ hA hϱM (one_dvd _)
    (by rwa [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₁
    hε₁.le le_rfl hU D rfl Ωl (fun _ _ ↦ rfl) π (fun _ ↦ rfl) σ (fun _ ↦ rfl)

/-- **The walk series (3.98) and the bound (3.99), in weaker forms, with a per-step factor
decaying in `M`, at a non-constant witness**
(`exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add` with all its hypotheses at once,
at the depth-`1` data `exists_nonconstant_isDomainSequence_one`, `M ≥ M₁`; weaker than the print
as that theorem: the per-step factor `q(M)` where (3.99) has `O(M⁻¹)`, the distance of the end
points in the place of the distance (3.93) relative to the walk, single cubes in the place of
connected unions, walks without the intersection condition and the index `α`, factors not
localized, the bound in `w_t` summed over the walks of one length). For `d ≥ 2` (directions
`μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are `c₀`, `t₀ > 0`, `c₁, c₂, X, c₃ ≥ 0`, `r₁, r₂ > 0`, a
torus `(ℤ/L N)^ι`, `M`, `ϱ`, a domain sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` a
big block of side `M L` (nonempty and proper), a field `U` that is not constant (the plaquette class
at `ε₁` holds at the data (`exists_nonconstant_isDomainSequence_one`); the witness's type does not
record it), and a cube of `𝒟` whose cutoff is not constant, at which, with
`q(M) = c₁ e^{-r₁ (M - 1) / L} + c₂ (X / M + e^{-r₂ (2M / (5L) - 2)}) + c₃ L² / M`: `q(M) < 1/2`,
`Q'G'²Q'*` is invertible, its inverse is the sum over all walks of cubes of
`P_{ω₀} T_{ω₁} ⋯ T_{ωₙ}`, and for `0 ≤ t ≤ t₀`: `‖∑_□ |P_□|‖_{w_t} ≤ c₀`,
`‖∑_□ |T_□|‖_{w_t} ≤ q(M)` and the walks of length `n` contribute at most `c₀ q(M)ⁿ` (with
`A = M`, `M₀ = 1`, the gauge average kernels of `contourFamily`). Every hypothesis holds at the
data (the regime-dependent ones: `M`, `A` and `ϱ` at least `ϱ₁`, `M ≥ M₁`, `ε ≤ ε₁`, `ν₁ ≤ N`):
they are the conjuncts of `exists_nonconstant_isDomainSequence_one` (`M = L P`, `N = M Q` with
`P`, `Q` large). -/
theorem exists_nonconstant_hasSum_walkProd_cornerGreenSq_le_mul_exp_add
    (ι : Type*) [Fintype ι] [LinearOrder ι] (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ}
    (ha : 0 < a) :
    ∃ (c₀ t₀ c₁ r₁ c₂ X r₂ c₃ : ℝ) (N M : ℕ) (_ : NeZero N) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
      0 < t₀ ∧ 0 ≤ c₁ ∧ 0 < r₁ ∧ 0 ≤ c₂ ∧ 0 ≤ X ∧ 0 < r₂ ∧ 0 ≤ c₃ ∧
      IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ l l', U l ≠ U l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
        β.2 ∈ coverCentres L N 1 M Ω β.1), ∃ x y,
          coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M Ω β.1 β.2 y) ∧
    let D := (range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
      β.2 ∈ coverCentres L N 1 M Ω β.1
    let Ωl := fun (β : D) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M M β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M M β.1.1 n)
    let π := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        CornerIndex L 1 (Ωl β) (Ωl β 0) κ ≃. CornerIndex L 1 Ω univ κ)
    let σ := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ Ωl β 0} ≃.
          {x : (ι → ZMod (towerSize L N 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))})
    let Q := cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)
    let Ql := fun β : D ↦
      cellKernelMatrix L 1 (Ωl β) (gaugeAverageKernel L N 1 contourFamily 1 (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a)) *
      (averageOn univ L 1 Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N 1 M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let w := fun (t : ℝ) (x y : CornerIndex L 1 Ω univ κ) ↦
      (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω x.1.1 y.1.1)).toNNReal
    let q := c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) +
      c₂ * (X / M + Real.exp (-(r₂ * (2 * (M : ℝ) / (5 * L) - 2)))) + c₃ * (L : ℝ) ^ 2 / M
    q < 1 / 2 ∧ IsUnit (cornerGreenSq univ L 1 Ω U Q a) ∧
    HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
      (Ring.inverse (cornerGreenSq univ L 1 Ω U Q a)) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ ∧
      (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) ≤ q ∧
      ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) :
        ℝ) ≤ c₀ * q ^ n := by
  obtain ⟨c₀, t₁, ϱ₁, ε₁, c₁, r₁, c₂, X, r₂, c₃, ν₁, M₁, -, ht₁, hε₁, hc₁, hr₁, hc₂, hX, hr₂, hc₃,
    H⟩ := exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add ι κ hL ha
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, hM₁, -, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, hν, hmarg, hU⟩ := exists_nonconstant_isDomainSequence_one ι κ hL hμν ϱ₁ hε₁ ν₁ M₁
  refine ⟨c₀, t₁, c₁, r₁, c₂, X, r₂, c₃, N, M, inferInstance, ϱ, Ω, U, ht₁, hc₁, hr₁, hc₂, hX,
    hr₂, hc₃, hΩ, h0, hne, hout, hUne, hβ, ?_⟩
  intro D Ωl π σ Qm Ql K' Kg h e h' e' P T w q
  exact H N 1 M 1 M ϱ Ω hΩ h0 one_pos hM₁ hMN hN hML hϱ13 hϱ hA hϱM (one_dvd _)
    (by rwa [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₁
    hε₁.le le_rfl hU D rfl Ωl (fun _ _ ↦ rfl) π (fun _ ↦ rfl) σ (fun _ ↦ rfl)

end ChangeOfDomainSum

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.IsDomainSequence.layer_le_add_one_of_coverBump_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.layer_le_add_one_of_coverBump_ne_zero

/-- info: 'LatticeGauge.Multiscale.exists_coverBump_cutoff_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_coverBump_cutoff_bounds

/-- info: 'LatticeGauge.Multiscale.circleDist_sub_layerCorner_lt_pow_layer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.circleDist_sub_layerCorner_lt_pow_layer

/-- info: 'LatticeGauge.Multiscale.coverBump_eq_one_of_layer_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.coverBump_eq_one_of_layer_le

/-- info: 'LatticeGauge.IsDomainSequence.coverBump_eq_one_of_layerCorner_mem_torusBox'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.coverBump_eq_one_of_layerCorner_mem_torusBox

/-- info: 'LatticeGauge.IsDomainSequence.coverBump_eq_one_of_coverCutoff_layerCorner_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.coverBump_eq_one_of_coverCutoff_layerCorner_ne_zero

/-- info: 'LatticeGauge.IsDomainSequence.two_mul_div_sub_two_le_layerDist_of_coverBump_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.two_mul_div_sub_two_le_layerDist_of_coverBump_ne_one

/-- info: 'LatticeGauge.IsDomainSequence.layer_inter_patchBox_eq_of_coverBump_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.layer_inter_patchBox_eq_of_coverBump_ne_zero

/-- info: 'LatticeGauge.Multiscale.lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq

/-- info: 'LatticeGauge.Multiscale.weightedRowNorm_exp_ringInverse_multiscaleOperatorOn_univ_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_exp_ringInverse_multiscaleOperatorOn_univ_le

/-- info: 'LatticeGauge.Multiscale.weightedRowNorm_exp_chartInverse_le_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_exp_chartInverse_le_of_subset

/-- info: 'LatticeGauge.Multiscale.weightedRowNorm_exp_lie_chartInverse_le_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_exp_lie_chartInverse_le_of_layer_eq

/-- info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_exp_coverBump_pieces_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_exp_coverBump_pieces_le

/-- info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le

/-- info: 'LatticeGauge.Multiscale.card_filter_averageOn_ne_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.card_filter_averageOn_ne_zero_le

/-- info: 'LatticeGauge.Multiscale.card_filter_averageOn_apply_ne_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.card_filter_averageOn_apply_ne_zero_le

/-- info: 'LatticeGauge.Multiscale.cornerGreenSq_sub_averageOn_mul_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.cornerGreenSq_sub_averageOn_mul_mul_eq

/-- info: 'LatticeGauge.Multiscale.exp_mul_div_sqrt_mul_sqrt_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exp_mul_div_sqrt_mul_sqrt_le

/-- info: 'LatticeGauge.Multiscale.exp_mul_layerDist_div_sqrt_mul_sqrt_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exp_mul_layerDist_div_sqrt_mul_sqrt_le

/-- info: 'LatticeGauge.Multiscale.sum_ite_exp_mul_norm_cutoffDiagonal_mul_cornerGreenSq_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_ite_exp_mul_norm_cutoffDiagonal_mul_cornerGreenSq_sub_le

/-- info: 'LatticeGauge.Multiscale.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le

/-- info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le

/-- info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le

/-- info: 'LatticeGauge.Multiscale.exists_nonconstant_weightedRowNorm_sum_cornerGreenSq_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_nonconstant_weightedRowNorm_sum_cornerGreenSq_sub_le

/-- info: 'LatticeGauge.Multiscale.exists_forall_ge_mul_exp_add_lt_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_forall_ge_mul_exp_add_lt_half

/-- info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq

/-- info: 'LatticeGauge.Multiscale.exists_nonconstant_isUnit_and_hasSum_cornerGreenSq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_nonconstant_isUnit_and_hasSum_cornerGreenSq

/-- info: 'LatticeGauge.Multiscale.toNNReal_div_mul_exp_le_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.toNNReal_div_mul_exp_le_mul

/-- info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le

/-- info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_ringInverse_cornerGreenSq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_ringInverse_cornerGreenSq_le

/-- info: 'LatticeGauge.Multiscale.exists_nonconstant_weightedRowNorm_ringInverse_cornerGreenSq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_weightedRowNorm_ringInverse_cornerGreenSq_le

/-- info: 'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq

/-- info: 'LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_cornerGreenSq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_cornerGreenSq

/-- info: 'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add

/-- info: 'LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_cornerGreenSq_le_mul_exp_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_cornerGreenSq_le_mul_exp_add

/-- info: 'LatticeGauge.Multiscale.card_filter_cornerIndex_val_fst_eq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.card_filter_cornerIndex_val_fst_eq_le

/-- info: 'LatticeGauge.Multiscale.card_filter_layerCorner_val_fst_eq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.card_filter_layerCorner_val_fst_eq_le

/-- info: 'LatticeGauge.Multiscale.exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le

/--
info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le
