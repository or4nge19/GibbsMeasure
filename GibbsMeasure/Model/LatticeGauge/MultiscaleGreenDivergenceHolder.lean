/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianLocalHolderLift
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDivergenceEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# Transported Hölder bounds of `G′ D*` from the local estimate

For the multiscale Dirichlet operator at cell weights, `u = ext (A_S⁻¹ (D P_S)ᴴ J)` solves
`D* D u = D* J - Qᴴ W Q u` on `S` (`euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq`)
and obeys `‖u(z)‖ ≤ B ℓ(z) e^{-δ ρ_c(z)} ‖J‖_∞`
(`exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell`). This file reads such
facts on a ball of radius of order `ℓ(x)` around a site `x` and feeds them to the plaquette-only
local Hölder bound on every torus
(`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift`).

* `mem_one_of_torusDist_le_of_two_le_layer`: near a site of layer at least `2`, every site lies in
  `Ω 1`;
* `norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_two_le_layer`: the plaquettes of a box
  around such a site, from `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` for the plaquettes based in `Ω 1`;
* `norm_le_mul_exp_of_torusDist_le_of_forall_norm_le`,
  `norm_euclideanField_le_exp_mul_of_torusDist_le`,
  `norm_euclideanField_averagingTermW_le_mul_exp_of_torusDist_le`: a pointwise decay bound, a source
  read on one set and the averaging term `Qᴴ W Q u`, each read on a ball of radius `r₀ ℓ(x)`;
* `exists_norm_pathHolonomy_apply_sub_le_of_two_le_layer`: for any field with such a pointwise
  decay bound that solves the Dirichlet equation on a set `S ⊇ Ω 1`, the transported Hölder bound
  at every site of layer at least `2`, with constants chosen before the volume, the geometry, the
  gauge field and the solution;
* `norm_pathHolonomy_apply_sub_le_of_layer_le_one`: the same quotient at the sites of layer at most
  `1`, from the decay bound alone (`|w| ≥ 1`, `ℓ(x) ≤ L`);
* `exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le`: at
  `u = ext (A_S⁻¹ (D P_S)ᴴ J)`, for every averaging of the cells with a lower bound at `a₀`, cell
  weights between `a₀` and `a₁`, every `S ⊇ Ω 1` and every bond field `J` read on one cell,
  `‖T_w u(x_w) - u(x)‖ ≤ B_H ℓ(x)^{1-β} |w|^β e^{-δ ρ_c(x)} ‖J‖_∞` for every word of length at most
  `ℓ(x)` and `0 ≤ β ≤ β₀ < 1`, from `‖U(∂p) - 1‖ ≤ ε_H ℓ(p)⁻²` on the plaquettes based in `Ω 1`,
  with `ε_H`, `B_H`, `δ`, `ϱ_H` chosen before the volume, the depth, the domains and the data;
* `rpow_neg_mul_add_mul_rpow_eq`, `le_mul_rpow_mul_rpow_of_le`: the real algebra of the scales;
* `norm_apply_smul_sub_smul_le`, `norm_apply_smul_sub_smul_le_rpow`: the transported difference of
  a product `ζ v` with a scalar, and its Hölder quotient at one pair,
  `‖T (ζ' v') - ζ v‖ ≤ (Q + 2 V) (Z_β + Z) R^{p-β} r^β E`, reading the values of `v` only where
  `ζ ≠ 0` and its transported difference only at pairs based where `ζ ≠ 0`;
* `rpow_one_sub_le_mul_rpow_one_sub`, `le_mul_rpow_one_sub_mul_rpow`: comparable scales in a
  Hölder factor;
* `norm_apply_sub_le_of_torusDist_le_of_forall_le`,
  `norm_apply_smul_sub_smul_le_of_torusDist_le`: the transported difference of a field, and of its
  product with a scalar supported within `r₁ ℓ(y)` of a site `y`, at the scale `ℓ(y)`;
* `exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le`: at
  `u = ext (A_S⁻¹ (D P_S)ᴴ J)`, for every scalar `ζ` with `‖ζ‖ ≤ Z`, vanishing outside `r₁ ℓ(y)` of
  `y` and with `ℓ(y)^β ‖ζ(z') - ζ(z)‖ ≤ Z_β d(z, z')^β` for `d(z, z') ≤ ℓ(y)`, every site `x` and
  every word `w` (of any length):
  `‖T_w (ζ u)(x_w) - (ζ u)(x)‖ ≤ B_H (Z_β + Z) ℓ(y)^{1-β} |w|^β e^{-δ ρ_c(y)} ‖J‖_∞`, with constants
  chosen before the volume, the depth, the domains and the data;
* `extend_sum_zero`, `exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le_sum`,
  `exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le_sum`: the same two bounds for
  a bond field `J` on every cell, `‖J_b‖ ≤ H_c` on the cell of `c`, with `∑_c e^{-δ ρ_c} H_c` over
  the nonempty cells in the place of `e^{-δ ρ_c} H` (`J = ∑_c 1_{C_c} J`, the solution is additive).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Ball

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Near a site of layer at least `2`, every site lies in `Ω 1`**: if `2 r₀ L ≤ ϱ`, every site
within `r₀ ℓ(x)` of a site `x` of layer at least `2` has layer at least `1`
(`local_layers_radius`). -/
theorem mem_one_of_torusDist_le_of_two_le_layer (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hϱ : 2 * r₀ * L ≤ ϱ) {x y : ι → ZMod n} (hx : 2 ≤ layer k Ω x)
    (hy : torusDist x y ≤ r₀ * layerScale L k Ω x) : y ∈ Ω 1 := by
  have h := (local_layers_radius hL hΩ hsep hr₀ hϱ hy).1
  exact mem_of_le_layer hΩ le_rfl (by omega)

/-- **The plaquettes of a box around a site of layer at least `2`**, from the plaquettes based in
`Ω 1`: if `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` for every plaquette based in `Ω 1`, `x` has layer at least `2`
and the box of side `2 K + 2` with corner `x - K` lies within `r₀ ℓ(x)` of `x`
(`d (3 K + 2) ≤ r₀ ℓ(x)`, `2 r₀ L ≤ ϱ`), then its plaquettes have `‖U(∂p) - 1‖ ≤ L² ε ℓ(x)⁻²`
(`torusDist_site_le_of_inCornerBox_sub`, `div_layerScale_sq_le_of_torusDist_le`). -/
theorem norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_two_le_layer {A : Type*}
    [CStarAlgebra A] (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hϱ : 2 * r₀ * L ≤ ϱ) {x : ι → ZMod n} (hx : 2 ≤ layer k Ω x)
    {K : ℕ} (hK : (Fintype.card ι : ℝ) * (3 * K + 2) ≤ r₀ * layerScale L k Ω x)
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site ∈ Ω 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω p.site ^ 2)
    {p : LatticePlaquette (ι → ZMod n) ι}
    (hp : p.InCornerBox (fun ν ↦ x ν - (K : ZMod n)) (2 * K + 2)) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      L ^ 2 * ε / layerScale L k Ω x ^ 2 := by
  have hy : torusDist x p.site ≤ r₀ * layerScale L k Ω x :=
    (torusDist_site_le_of_inCornerBox_sub hp).trans hK
  exact (hU p (mem_one_of_torusDist_le_of_two_le_layer hL hΩ hsep hr₀ hϱ hx hy)).trans
    (div_layerScale_sq_le_of_torusDist_le hL hΩ hsep hr₀ hϱ hy hε)

/-- **A decay bound read on a ball around `x`**: if `‖u(y)‖ ≤ B ℓ(y) e^{-δ ρ_F(y)} H` at every
site, `ρ_F` the layer distance to a set `F`, then within `r₀ ℓ(x)` of `x` (`2 r₀ L ≤ ϱ`),
`‖u(y)‖ ≤ B L e^{δ r₀ L} ℓ(x) e^{-δ ρ_F(x)} H` (`local_layers_radius`,
`abs_infLayerDist_sub_infLayerDist_le`). -/
theorem norm_le_mul_exp_of_torusDist_le_of_forall_norm_le {E : Type*}
    [SeminormedAddCommGroup E] (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hϱ : 2 * r₀ * L ≤ ϱ) {F : Finset (ι → ZMod n)} (hF : F.Nonempty)
    {u : (ι → ZMod n) → E} {B δ H : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hu : ∀ y, ‖u y‖ ≤ B * layerScale L k Ω y * Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H)
    {x y : ι → ZMod n} (hy : torusDist x y ≤ r₀ * layerScale L k Ω x) :
    ‖u y‖ ≤ B * L * Real.exp (δ * (r₀ * L)) * layerScale L k Ω x *
      Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := by
  obtain ⟨-, h2, h3⟩ := local_layers_radius hL hΩ hsep hr₀ hϱ hy
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓy : 0 ≤ layerScale L k Ω y := (layerScale_pos (k := k) (Ω := Ω) (by omega) y).le
  have hℓ : layerScale L k Ω y ≤ L * layerScale L k Ω x := by
    unfold layerScale
    calc (L : ℝ) ^ layer k Ω y ≤ (L : ℝ) ^ (layer k Ω x + 1) := pow_le_pow_right₀ hL1 h2
      _ = L * (L : ℝ) ^ layer k Ω x := by ring
  have hρ : infLayerDist L k Ω F hF x - r₀ * L ≤ infLayerDist L k Ω F hF y := by
    have h4 := (abs_le.1 (abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
      hF x y)).2
    linarith
  have he : Real.exp (-(δ * infLayerDist L k Ω F hF y)) ≤
      Real.exp (δ * (r₀ * L)) * Real.exp (-(δ * infLayerDist L k Ω F hF x)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 := mul_le_mul_of_nonneg_left hρ hδ
    linarith
  have hBx : 0 ≤ B * (L * layerScale L k Ω x) :=
    mul_nonneg hB (mul_nonneg (Nat.cast_nonneg L) (layerScale_pos (by omega) x).le)
  calc ‖u y‖ ≤ B * layerScale L k Ω y * Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H := hu y
    _ ≤ B * (L * layerScale L k Ω x) *
        (Real.exp (δ * (r₀ * L)) * Real.exp (-(δ * infLayerDist L k Ω F hF x))) * H := by
      gcongr
    _ = _ := by ring

/-- **A source on one set, read within `r₀ ℓ(x)` of `x`**: if `J` is read only on bonds whose
initial site lies in a nonempty `C` and `‖J_b‖ ≤ H`, then on every bond whose initial site is
within `r₀ ℓ(x)` of `x` (`2 r₀ L ≤ ϱ`), `‖J_b‖ ≤ e^{δ r₀ L} e^{-δ ρ_C(x)} H` for `δ ≥ 0`: a
nonzero `J_b` there puts `C` within layer distance `r₀ L` of `x` (`local_layers_radius`). -/
theorem norm_euclideanField_le_exp_mul_of_torusDist_le {κ : Type*} [Fintype κ] (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hϱ : 2 * r₀ * L ≤ ϱ) {C : Finset (ι → ZMod n)} (hC : C.Nonempty)
    {J : ((ι → ZMod n) × ι) × κ → ℂ} (hJC : ∀ b, J b ≠ 0 → b.1.1 ∈ C) {H : ℝ} (hH : 0 ≤ H)
    (hJH : ∀ b, ‖euclideanField J b‖ ≤ H) {δ : ℝ} (hδ : 0 ≤ δ) {x : ι → ZMod n}
    (b : (ι → ZMod n) × ι) (hb : torusDist x b.1 ≤ r₀ * layerScale L k Ω x) :
    ‖euclideanField J b‖ ≤ Real.exp (δ * (r₀ * L)) *
      Real.exp (-(δ * infLayerDist L k Ω C hC x)) * H := by
  by_cases h0 : euclideanField J b = 0
  · rw [h0, norm_zero]
    positivity
  · obtain ⟨i, hi⟩ : ∃ i, J (b, i) ≠ 0 := by
      by_contra hcon
      apply h0
      ext i
      have hi := not_exists.1 hcon i
      rw [not_not] at hi
      simp only [euclideanField, PiLp.zero_apply]
      exact hi
    have h1 : infLayerDist L k Ω C hC x ≤ layerDist 𝕋 (L : ℝ) k Ω b.1 x :=
      inf'_le (fun w ↦ layerDist 𝕋 (L : ℝ) k Ω w x) (hJC (b, i) hi)
    have h2 := (local_layers_radius hL hΩ hsep hr₀ hϱ hb).2.2
    rw [layerDist_comm (Nat.cast_nonneg L)] at h1
    have h3 : 0 ≤ δ * (r₀ * L) + -(δ * infLayerDist L k Ω C hC x) := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) hδ
      linarith
    calc ‖euclideanField J b‖ ≤ 1 * H := (hJH b).trans_eq (one_mul H).symm
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.one_le_exp h3) hH

/-- **The averaging term on a ball around `x`, from a pointwise decay bound**: for an averaging
`Q` reading each cell only on its sites with entries at most `1` and cell weights
`0 ≤ W ≤ cellWeight a₁`, if `‖u(z)‖ ≤ B ℓ(z) e^{-δ ρ_F(z)} H` at every site, then within
`r₀ ℓ(x)` of `x` (`2 r₀ L ≤ ϱ`),
`‖(Qᴴ W Q u)(y)‖ ≤ m³ a₁ B L e^{δ (r₀ L + 2 d)} ℓ(x)⁻¹ e^{-δ ρ_F(x)} H`, `m` the colour dimension
(`norm_euclideanField_averagingTermW_le_sum_cell`, `card_filter_layerCorner_eq`,
`layerDist_le_of_layerCorner_eq`). -/
theorem norm_euclideanField_averagingTermW_le_mul_exp_of_torusDist_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hϱ : 2 * r₀ * L ≤ ϱ)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {W : (ι → ZMod n) → ℝ} {a₁ : ℝ} (hW0 : ∀ c, 0 ≤ W c)
    (hW1 : ∀ c, W c ≤ cellWeight L k Ω a₁ c) {F : Finset (ι → ZMod n)} (hF : F.Nonempty)
    {u : (ι → ZMod n) × κ → ℂ} {B δ H : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hu : ∀ z, ‖euclideanField u z‖ ≤
      B * layerScale L k Ω z * Real.exp (-(δ * infLayerDist L k Ω F hF z)) * H)
    {x y : ι → ZMod n} (hy : torusDist x y ≤ r₀ * layerScale L k Ω x) :
    ‖euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ u) y‖ ≤
      Fintype.card κ ^ 3 * a₁ * B * L * Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) /
        layerScale L k Ω x * Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  obtain ⟨h1, -, h3⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep hr₀ hϱ hy
  have hcc : layerCorner L k Ω (layerCorner L k Ω y) = layerCorner L k Ω y :=
    layerCorner_layerCorner hL0 hgeom.nested hgeom.block y
  have hℓc : layerScale L k Ω (layerCorner L k Ω y) = layerScale L k Ω y := by
    unfold layerScale
    rw [layer_layerCorner hL0 hgeom.nested hgeom.block]
  have hℓy : 0 < layerScale L k Ω y := layerScale_pos hL0 y
  have hℓx : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  have hxy : layerScale L k Ω x ≤ L * layerScale L k Ω y := by
    unfold layerScale
    calc (L : ℝ) ^ layer k Ω x ≤ (L : ℝ) ^ (layer k Ω y + 1) := pow_le_pow_right₀ hL1 (by omega)
      _ = L * (L : ℝ) ^ layer k Ω y := by ring
  have hE1 : 0 ≤ Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) := (Real.exp_pos _).le
  have hE2 : 0 ≤ Real.exp (-(δ * infLayerDist L k Ω F hF x)) := (Real.exp_pos _).le
  have hz : ∀ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
      ‖euclideanField u z‖ ≤ B * layerScale L k Ω y *
        Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := by
    intro z hz
    have hzc : layerCorner L k Ω z = layerCorner L k Ω y := (mem_filter.1 hz).2
    have hℓz : layerScale L k Ω z = layerScale L k Ω y := by
      unfold layerScale
      rw [← layer_layerCorner hL0 hgeom.nested hgeom.block z, hzc,
        layer_layerCorner hL0 hgeom.nested hgeom.block]
    have hD : layerDist 𝕋 (L : ℝ) k Ω x z ≤ r₀ * L + 2 * Fintype.card ι :=
      (layerDist_triangle torus_connected (Nat.cast_nonneg L) x y z).trans
        (add_le_add h3 (layerDist_le_of_layerCorner_eq hgeom.one_le hgeom.nested hgeom.block
          hzc.symm))
    have hρ := (abs_le.1 (abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
      hF x z)).2
    have he : Real.exp (-(δ * infLayerDist L k Ω F hF z)) ≤
        Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hρ.trans hD) hδ
      linarith
    have hBy : 0 ≤ B * layerScale L k Ω y := mul_nonneg hB hℓy.le
    refine (hu z).trans ?_
    rw [hℓz]
    calc B * layerScale L k Ω y * Real.exp (-(δ * infLayerDist L k Ω F hF z)) * H ≤
        B * layerScale L k Ω y * (Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) *
          Real.exp (-(δ * infLayerDist L k Ω F hF x))) * H := by gcongr
      _ = _ := by ring
  have hsum : ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
      ‖euclideanField u z‖ ≤ layerScale L k Ω y ^ Fintype.card ι *
        (B * layerScale L k Ω y * Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H) := by
    refine (sum_le_card_nsmul _ _ _ hz).trans_eq ?_
    rw [nsmul_eq_mul, card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hcc,
      hℓc]
  have hWc : W (layerCorner L k Ω y) ≤ a₁ / layerScale L k Ω y ^ (2 + Fintype.card ι) := by
    have h := hW1 (layerCorner L k Ω y)
    rwa [cellWeight, hℓc] at h
  have hA : 0 ≤ a₁ / layerScale L k Ω y ^ (2 + Fintype.card ι) :=
    (hW0 _).trans hWc
  have ha₁ : 0 ≤ a₁ := by
    have h := mul_nonneg hA (pow_nonneg hℓy.le (2 + Fintype.card ι))
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hℓy.ne')] at h
  have hS0 : 0 ≤ ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
      ‖euclideanField u z‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hm0 : (0 : ℝ) ≤ Fintype.card κ ^ 3 := by positivity
  refine (norm_euclideanField_averagingTermW_le_sum_cell hsupp hent (W := W) u y
    (hW0 _)).trans ?_
  calc (Fintype.card κ : ℝ) ^ 3 * W (layerCorner L k Ω y) *
        ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
          ‖euclideanField u z‖ ≤
      Fintype.card κ ^ 3 * (a₁ / layerScale L k Ω y ^ (2 + Fintype.card ι)) *
        (layerScale L k Ω y ^ Fintype.card ι *
          (B * layerScale L k Ω y * Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) *
            Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H)) := by gcongr
    _ = Fintype.card κ ^ 3 * a₁ * B * Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H / layerScale L k Ω y := by
      rw [pow_add]
      field_simp
    _ ≤ _ := by
      have hP : 0 ≤ Fintype.card κ ^ 3 * a₁ * B * Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := by positivity
      rw [div_le_iff₀ hℓy]
      have h4 : Fintype.card κ ^ 3 * a₁ * B * L * Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) /
          layerScale L k Ω x * Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H *
            layerScale L k Ω y =
          (Fintype.card κ ^ 3 * a₁ * B * Real.exp (δ * (r₀ * L + 2 * Fintype.card ι)) *
            Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H) *
              (L * layerScale L k Ω y / layerScale L k Ω x) := by
        field_simp
      rw [h4]
      refine le_mul_of_one_le_right hP ?_
      rw [one_le_div hℓx]
      exact hxy

end Ball

section Assembly

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The transported Hölder bound for a solution of the Dirichlet equation near a site of layer at
least `2`**, from the plaquettes based in `Ω 1`: for every `L` there are `ε₀ > 0` and `C`,
depending on `d`, `κ` only, such that for every `0 ≤ γ < 1`, multiscale geometry separated by
`ϱ ≥ 2 r₀ L`, `r₀ = d (9 d + 20)`, gauge field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` for the plaquettes
based in `Ω 1` (`L² ε ≤ ε₀`), averaging `Q` reading each cell on its sites with entries at most
`1`, weights `0 ≤ W ≤ cellWeight a₁`, set `S ⊇ Ω 1`, bond field `J` read only on bonds based in a
nonempty `C'` with `‖J‖ ≤ H`, and field `v` with `‖v(z)‖ ≤ B ℓ(z) e^{-δ ρ_{C'}(z)} H` solving
`D* D v = D* J - Qᴴ W Q v` on `S`: at every site `x` of layer at least `2` and every word `w` from
`x` of length at most `ℓ(x)`,
`‖T_w v(x_w) - v(x)‖ ≤ ℓ(x)^{-γ} (A_U U_v + A_J ℓ(x) H_J + 6 ℓ(x)² F) |w|^γ` with
`U_v = B L e^{δ r₀ L} ℓ(x) E`, `H_J = e^{δ r₀ L} E`, `F = m³ a₁ B L e^{δ (r₀ L + 2 d)} ℓ(x)⁻¹ E`,
`E = e^{-δ ρ_{C'}(x)} H`, `m` the colour dimension, and `A_U`, `A_J` the constants of
`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift` at `R = 0` and
`ε ↦ L² ε`. Proof: that theorem at `x₀ = x`, `m = ℓ(x)`, with its premises from
`norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_two_le_layer`,
`mem_one_of_torusDist_le_of_two_le_layer` (the equation is read in `Ω 1 ⊆ S`),
`norm_le_mul_exp_of_torusDist_le_of_forall_norm_le`,
`norm_euclideanField_le_exp_mul_of_torusDist_le` and
`norm_euclideanField_averagingTermW_le_mul_exp_of_torusDist_le` on the ball of radius `r₀ ℓ(x)`. -/
theorem exists_norm_pathHolonomy_apply_sub_le_of_two_le_layer [Nonempty ι] (L : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι : ℝ) * (9 * Fintype.card ι + 20)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ), 0 ≤ ε →
      (L : ℝ) ^ 2 * ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι, p.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ,
      (∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) → (∀ b y, ‖Q b y‖ ≤ 1) →
      ∀ (W : (ι → ZMod n) → ℝ) (a₁ : ℝ), (∀ c, 0 ≤ W c) →
      (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      ∀ (C' : Finset (ι → ZMod n)) (hC : C'.Nonempty) (J : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ),
      0 ≤ H → (∀ b, J b ≠ 0 → b.1.1 ∈ C') → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (B δ : ℝ), 0 ≤ B → 0 ≤ δ →
      (∀ z, ‖euclideanField v z‖ ≤
        B * layerScale L k Ω z * Real.exp (-(δ * infLayerDist L k Ω C' hC z)) * H) →
      (∀ y ∈ S, euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v) y =
        euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y +
          -euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ v) y) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)), 2 ≤ layer k Ω x →
        (w.length : ℝ) ≤ layerScale L k Ω x →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            euclideanField v x‖ ≤
          layerScale L k Ω x ^ (-γ) *
            ((Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ((L : ℝ) ^ 2 * ε)) + 2 * 1) +
                6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2 +
                  (C * ((L : ℝ) ^ 2 * ε)) ^ 2) +
                  2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε))) + C * ((L : ℝ) ^ 2 * ε)) *
                (B * L * Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L)) *
                  layerScale L k Ω x * Real.exp (-(δ * infLayerDist L k Ω C' hC x)) * H) +
              (Fintype.card ι * (32 / (1 - γ)) +
                  6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) + 1)) * layerScale L k Ω x *
                (Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L)) *
                  Real.exp (-(δ * infLayerDist L k Ω C' hC x)) * H) +
              6 * layerScale L k Ω x ^ 2 *
                (Fintype.card κ ^ 3 * a₁ * B * L *
                  Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L +
                    2 * Fintype.card ι)) /
                  layerScale L k Ω x * Real.exp (-(δ * infLayerDist L k Ω C' hC x)) * H)) *
            (w.length : ℝ) ^ γ := by
  obtain ⟨ε₀, hε₀, C, hC₀, H₀⟩ :=
    norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift (κ := κ) (ι := ι) 0
  refine ⟨ε₀, hε₀, C, hC₀, fun γ hγ0 hγ1 n _ k Ω ϱ hgeom hϱ hsep U ε hε0 hε hU Q hsupp hent W a₁
    hW0 hW1 S hS C' hC J H hH hJC hJH v B δ hB hδ hv heq x w hx hw ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hr₀ : (0 : ℝ) ≤ Fintype.card ι * (9 * Fintype.card ι + 20) := by positivity
  have hm : 1 ≤ L ^ layer k Ω x := Nat.one_le_pow _ _ hgeom.one_le
  have hmR : ((L ^ layer k Ω x : ℕ) : ℝ) = layerScale L k Ω x := by simp [layerScale]
  have hm1 : (1 : ℝ) ≤ layerScale L k Ω x := by
    rw [← hmR]
    exact_mod_cast hm
  have hdl : (1 : ℝ) ≤ Fintype.card ι * layerScale L k Ω x := one_le_mul_of_one_le_of_one_le hd1 hm1
  have hddl : (0 : ℝ) ≤ Fintype.card ι * Fintype.card ι * layerScale L k Ω x :=
    mul_nonneg (by positivity) (zero_le_one.trans hm1)
  have e3 : ((Fintype.card ι * (0 + 3) : ℕ) : ℝ) = 3 * Fintype.card ι := by push_cast; ring
  have hball : ∀ y, torusDist y x ≤
      ((Fintype.card ι * (0 + 3) : ℕ) : ℝ) * ((L ^ layer k Ω x : ℕ) : ℝ) + 1 →
      torusDist x y ≤ Fintype.card ι * (9 * Fintype.card ι + 20) * layerScale L k Ω x := by
    intro y hy
    rw [torusDist_comm, e3, hmR] at hy
    have e : (Fintype.card ι : ℝ) * (9 * Fintype.card ι + 20) * layerScale L k Ω x =
        9 * (Fintype.card ι * Fintype.card ι * layerScale L k Ω x) +
          20 * (Fintype.card ι * layerScale L k Ω x) := by ring
    rw [e]
    linarith
  have hball' : ∀ y, torusDist y x ≤
      ((Fintype.card ι * (0 + 3) : ℕ) : ℝ) * ((L ^ layer k Ω x : ℕ) : ℝ) →
      torusDist x y ≤ Fintype.card ι * (9 * Fintype.card ι + 20) * layerScale L k Ω x :=
    fun y hy ↦ hball y (hy.trans (le_add_of_nonneg_right zero_le_one))
  refine le_trans (H₀ γ hγ0 hγ1 n (L ^ layer k Ω x) hm x U ((L : ℝ) ^ 2 * ε) (by positivity) hε
    ?_ v J (fun y ↦ -euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ v) y)
    (B * L * Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L)) *
      layerScale L k Ω x * Real.exp (-(δ * infLayerDist L k Ω C' hC x)) * H)
    (Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L)) *
      Real.exp (-(δ * infLayerDist L k Ω C' hC x)) * H)
    (Fintype.card κ ^ 3 * a₁ * B * L *
      Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L + 2 * Fintype.card ι)) /
        layerScale L k Ω x * Real.exp (-(δ * infLayerDist L k Ω C' hC x)) * H)
    (by positivity) ?_ ?_ ?_ ?_ x w ?_ ?_) (le_of_eq ?_)
  · intro p hp
    have hK : (Fintype.card ι : ℝ) *
        (3 * (((Fintype.card ι * (0 + 3) + 4 + 2) * L ^ layer k Ω x : ℕ) : ℝ) + 2) ≤
        Fintype.card ι * (9 * Fintype.card ι + 20) * layerScale L k Ω x := by
      have eK : (((Fintype.card ι * (0 + 3) + 4 + 2) * L ^ layer k Ω x : ℕ) : ℝ) =
          (3 * Fintype.card ι + 6) * layerScale L k Ω x := by
        rw [← hmR]
        push_cast
        ring
      rw [eK]
      have h2 : (Fintype.card ι : ℝ) ≤ Fintype.card ι * layerScale L k Ω x :=
        le_mul_of_one_le_right (by positivity) hm1
      nlinarith
    refine (norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_two_le_layer hgeom.one_le
      hgeom.nested hsep hr₀ hϱ hx hK hε0 hU hp).trans_eq ?_
    rw [hmR]
  · intro y hy
    exact heq y (hS (mem_one_of_torusDist_le_of_two_le_layer hgeom.one_le hgeom.nested hsep hr₀
      hϱ hx (hball' y hy)))
  · exact fun y hy ↦ norm_le_mul_exp_of_torusDist_le_of_forall_norm_le hgeom.one_le
      hgeom.nested hsep hr₀ hϱ hC hB hδ hH hv (hball y hy)
  · exact fun y ν hy ↦ norm_euclideanField_le_exp_mul_of_torusDist_le hgeom.one_le
      hgeom.nested hsep hr₀ hϱ hC hJC hH hJH hδ (y, ν) (hball y hy)
  · exact fun y hy ↦ (norm_neg _).trans_le
      (norm_euclideanField_averagingTermW_le_mul_exp_of_torusDist_le hgeom hsep hr₀ hϱ hsupp hent
        hW0 hW1 hC hB hδ hH hv (hball' y hy))
  · rw [torusDist_self]
    simp
  · rw [hmR]
    exact hw
  · rw [hmR]

end Assembly

section Real

/-- **The scale algebra of the transported Hölder bound**: for `ℓ > 0`,
`ℓ^{-β} (U (c₁ ℓ E H) + A ℓ (c₂ E H) + 6 ℓ² ((M / ℓ) E H)) w^β`
`= (U c₁ + A c₂ + 6 M) ℓ^{1-β} w^β E H`. -/
theorem rpow_neg_mul_add_mul_rpow_eq {ℓ w β U A M c₁ c₂ E H : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (-β) * (U * (c₁ * ℓ * E * H) + A * ℓ * (c₂ * E * H) + 6 * ℓ ^ 2 * (M / ℓ * E * H)) *
        w ^ β =
      (U * c₁ + A * c₂ + 6 * M) * ℓ ^ (1 - β) * w ^ β * E * H := by
  rw [sub_eq_add_neg, Real.rpow_add hℓ, Real.rpow_one]
  field_simp

/-- **A scale is bounded by its Hölder rescaling**: for `1 ≤ ℓ ≤ L`, `1 ≤ w` and `0 ≤ β ≤ 1`,
`ℓ ≤ L ℓ^{1-β} w^β`. -/
theorem le_mul_rpow_mul_rpow_of_le {ℓ L w β : ℝ} (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (hw : 1 ≤ w)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : ℓ ≤ L * ℓ ^ (1 - β) * w ^ β := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hL1 : 1 ≤ L := hℓ.trans hℓL
  have h1 : ℓ = ℓ ^ (1 - β) * ℓ ^ β := by
    rw [← Real.rpow_add hℓ0, sub_add_cancel, Real.rpow_one]
  have h2 : ℓ ^ β ≤ L := by
    calc ℓ ^ β ≤ L ^ β := Real.rpow_le_rpow hℓ0.le hℓL hβ0
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hβ1
      _ = L := Real.rpow_one L
  have h3 : 1 ≤ w ^ β := Real.one_le_rpow hw hβ0
  have h4 : 0 ≤ ℓ ^ (1 - β) := Real.rpow_nonneg hℓ0.le _
  calc ℓ = ℓ ^ (1 - β) * ℓ ^ β := h1
    _ ≤ ℓ ^ (1 - β) * L := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ ℓ ^ (1 - β) * L * w ^ β := le_mul_of_one_le_right (mul_nonneg h4 (by linarith)) h3
    _ = L * ℓ ^ (1 - β) * w ^ β := by ring

end Real

section Low

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} {κ : Type*} [Fintype κ]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The transported difference near a site of layer at most `1`**: for a field with
`‖v(z)‖ ≤ B ℓ(z) e^{-δ ρ_F(z)} H` at every site and `2 L ≤ ϱ`, at a site `x` of layer at most
`1`, for every unitary gauge field, every word `w` from `x` of length at most `ℓ(x)` and
`0 ≤ β ≤ 1`: `‖T_w v(x_w) - v(x)‖ ≤ 2 B L² e^{δ L} ℓ(x)^{1-β} |w|^β e^{-δ ρ_F(x)} H` (the transport
is unitary; `norm_le_mul_exp_of_torusDist_le_of_forall_norm_le` at radius `1`, `ℓ(x) ≤ L`, and
`|w| ≥ 1` unless `w` is empty, `le_mul_rpow_mul_rpow_of_le`). -/
theorem norm_pathHolonomy_apply_sub_le_of_layer_le_one (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * 1 * (L : ℝ) ≤ ϱ) {F : Finset (ι → ZMod n)} (hF : F.Nonempty)
    {v : (ι → ZMod n) × κ → ℂ} {B δ H : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hv : ∀ z, ‖euclideanField v z‖ ≤
      B * layerScale L k Ω z * Real.exp (-(δ * infLayerDist L k Ω F hF z)) * H)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {x : ι → ZMod n}
    (hx : layer k Ω x ≤ 1) (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ layerScale L k Ω x)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField v x‖ ≤
      2 * B * (L : ℝ) ^ 2 * Real.exp (δ * (1 * L)) * layerScale L k Ω x ^ (1 - β) *
        (w.length : ℝ) ^ β * Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓ1 : (1 : ℝ) ≤ layerScale L k Ω x := by
    unfold layerScale
    exact one_le_pow₀ hL1
  have hℓL : layerScale L k Ω x ≤ L := by
    unfold layerScale
    calc (L : ℝ) ^ layer k Ω x ≤ (L : ℝ) ^ 1 := pow_le_pow_right₀ hL1 hx
      _ = L := pow_one _
  have hℓ0 : 0 < layerScale L k Ω x := zero_lt_one.trans_le hℓ1
  have hE1 : 1 ≤ Real.exp (δ * (1 * L)) := Real.one_le_exp (by positivity)
  have hE2 : 0 ≤ Real.exp (-(δ * infLayerDist L k Ω F hF x)) := (Real.exp_pos _).le
  have hR0 : 0 ≤ 2 * B * (L : ℝ) ^ 2 * Real.exp (δ * (1 * L)) * layerScale L k Ω x ^ (1 - β) *
      (w.length : ℝ) ^ β * Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := by
    have := Real.rpow_nonneg (zero_le_one.trans hℓ1) (1 - β)
    have := Real.rpow_nonneg (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length) β
    positivity
  rcases Nat.eq_zero_or_pos w.length with h0 | h0
  · obtain rfl : w = [] := List.length_eq_zero_iff.1 h0
    rw [pathHolonomy_nil, pathEnd_nil]
    exact (norm_eq_zero.2 (by simp)).trans_le hR0
  have hw1 : (1 : ℝ) ≤ w.length := by exact_mod_cast h0
  have hend : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤
      1 * layerScale L k Ω x := by
    rw [torusDist_comm, one_mul]
    exact (torusDist_pathEnd_le x w).trans hw
  have h1 := norm_le_mul_exp_of_torusDist_le_of_forall_norm_le hL hΩ hsep zero_le_one hϱ hF hB
    hδ hH hv hend
  have h2 : ‖euclideanField v x‖ ≤ B * L * Real.exp (δ * (1 * L)) * layerScale L k Ω x *
      Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := by
    refine (hv x).trans ?_
    have hBℓ : 0 ≤ B * layerScale L k Ω x := mul_nonneg hB (zero_le_one.trans hℓ1)
    have hLE : 1 ≤ (L : ℝ) * Real.exp (δ * (1 * L)) := one_le_mul_of_one_le_of_one_le hL1 hE1
    calc B * layerScale L k Ω x * Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H =
        B * layerScale L k Ω x * (Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H) := by ring
      _ ≤ B * layerScale L k Ω x * (Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H) *
          ((L : ℝ) * Real.exp (δ * (1 * L))) :=
        le_mul_of_one_le_right (mul_nonneg hBℓ (mul_nonneg hE2 hH)) hLE
      _ = _ := by ring
  have h3 := le_mul_rpow_mul_rpow_of_le hℓ1 hℓL hw1 hβ0 hβ1
  have hK : 0 ≤ 2 * B * L * Real.exp (δ * (1 * L)) *
      Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := by positivity
  calc _ ≤ ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w))‖ +
        ‖euclideanField v x‖ := norm_sub_le _ _
    _ = ‖euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)‖ +
        ‖euclideanField v x‖ := by rw [Unitary.norm_map]
    _ ≤ B * L * Real.exp (δ * (1 * L)) * layerScale L k Ω x *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H +
        B * L * Real.exp (δ * (1 * L)) * layerScale L k Ω x *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := add_le_add h1 h2
    _ = (2 * B * L * Real.exp (δ * (1 * L)) * Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H) *
        layerScale L k Ω x := by ring
    _ ≤ (2 * B * L * Real.exp (δ * (1 * L)) * Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H) *
        (L * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β) :=
      mul_le_mul_of_nonneg_left h3 hK
    _ = _ := by ring

end Low

/-- **The transported Hölder bound of `G′ D*` from the plaquettes based in `Ω 1`, with constants
chosen first**: for fixed `ι`, colours `κ`, `L`, couplings `0 ≤ a₀ ≤ a₁`, `γ > 0` and an exponent
bound `β₀ < 1` there are `ε_H > 0`, `B_H ≥ 0`, `δ > 0` and `ϱ_H` such that on every torus, for every
depth, multiscale geometry separated by `ϱ ≥ ϱ_H`, unitary field `U` with `‖U(∂p) - 1‖ ≤ ε_H ℓ(p)⁻²`
for the plaquettes based in `Ω 1`, averaging `Q` of the cells with lower bound `γ` at `a₀`, cell
weights `cellWeight a₀ ≤ W ≤ cellWeight a₁`, Dirichlet set `S ⊇ Ω 1`, cell of a corner `c` and bond
field `J` read only on bonds whose initial site lies in that cell with `‖J_b‖ ≤ H`, the extension
`u` by `0` of `A_S⁻¹ (D P_S)ᴴ J` obeys, at every site `x`, for every word `w` from `x` of length at
most `ℓ(x)` and every `0 ≤ β ≤ β₀`:
`‖T_w u(x_w) - u(x)‖ ≤ B_H ℓ(x)^{1-β} |w|^β e^{-δ ρ_c(x)} H`. No derivative, Hölder norm or curl of
`J` enters, and the plaquette premise reads only the plaquettes based in `Ω 1`. At the sites of
layer at least `2`:
`exists_norm_pathHolonomy_apply_sub_le_of_two_le_layer` with the value bound
`exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell` and the equation
`euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq`; at the sites of layer at most `1`:
`norm_pathHolonomy_apply_sub_le_of_layer_le_one`. The constants: `δ` and the value constant `B` of
the value bound, `ε_H = ε₀ / (L² + 1)`, `ϱ_H = max ϱ₀ (2 d (9 d + 20) L)`, `B_H` explicit below. -/
theorem exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (L : ℕ)
    {a₀ a₁ γ β₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀₁ : a₀ ≤ a₁) (hγ : 0 < γ) (hβ₀ : β₀ < 1) :
    ∃ εH > 0, ∃ BH δ ϱH : ℝ, 0 ≤ BH ∧ 0 < δ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ϱH ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ), IsCellAverage L k Ω U Q a₀ γ →
      ∀ W : (ι → ZMod n) → ℝ, (∀ c, cellWeight L k Ω a₀ c ≤ W c) →
        (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ p : LatticePlaquette (ι → ZMod n) ι, p.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          εH / layerScale L k Ω p.site ^ 2) →
      ∀ (c : ι → ZMod n) (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) *
              H := by
  obtain ⟨B, δ, ϱ₀, hB, hδ, hend⟩ :=
    exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell ι κ L ha₀ ha₀₁ hγ
  obtain ⟨ε₀, hε₀, C, hC₀, hA1⟩ :=
    exists_norm_pathHolonomy_apply_sub_le_of_two_le_layer (ι := ι) (κ := κ) L
  have ha₁ : 0 ≤ a₁ := ha₀.trans ha₀₁
  have hC0 : 0 ≤ C := hC₀
  have hε0' : 0 < ε₀ := hε₀
  have h1β : 0 < 1 - β₀ := by linarith
  have hεH : 0 < ε₀ / ((L : ℝ) ^ 2 + 1) := by positivity
  have hLε : (L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1)) ≤ ε₀ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨ε₀ / ((L : ℝ) ^ 2 + 1), hεH,
    (Fintype.card ι * (32 / (1 - β₀)) * (2 * (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1)))) +
          2 * 1) +
        6 * (1 + 2 * Fintype.card ι + Fintype.card ι *
          (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1))) ^ 2 +
            (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1)))) ^ 2) +
          2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1))))) +
        C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1)))) *
        (B * L * Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L))) +
      (Fintype.card ι * (32 / (1 - β₀)) +
          6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1))) + 1)) *
        Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L)) +
      6 * (Fintype.card κ ^ 3 * a₁ * B * L *
        Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L + 2 * Fintype.card ι))) +
      2 * B * (L : ℝ) ^ 2 * Real.exp (δ * (1 * L)),
    δ, max ϱ₀ (2 * ((Fintype.card ι : ℝ) * (9 * Fintype.card ι + 20)) * L), by positivity, hδ,
    fun n _ k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ S hS hU c hC J H hH hJc hJH x w hw β hβ0 hβ ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₁ : 2 * ((Fintype.card ι : ℝ) * (9 * Fintype.card ι + 20)) * L ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hϱ₂ : 2 * 1 * (L : ℝ) ≤ ϱ := by
    refine le_trans ?_ hϱ₁
    have : (1 : ℝ) ≤ Fintype.card ι * (9 * Fintype.card ι + 20) := by nlinarith
    nlinarith
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  have hunit := isUnit_submatrix_multiscaleOperatorW_of_isCellAverage hgeom ha₀ hγ hQ hW₀ S
  have hv := hend n k Ω ϱ hgeom hϱ₀ hsep U Q hQ W hW₀ hW₁ S c hC J H hH hJc hJH
  have heq := fun y (hy : y ∈ S) ↦
    euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq (W := W) hunit J hy
  have hJC : ∀ b, J b ≠ 0 → b.1.1 ∈ univ.filter fun z ↦ layerCorner L k Ω z = c :=
    fun b hb ↦ mem_filter.2 ⟨mem_univ _, hJc b hb⟩
  have hℓ0 : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  generalize Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0 = u at hv heq ⊢
  have hE : 0 ≤ Real.exp
      (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC x)) :=
    (Real.exp_pos _).le
  rcases le_or_gt 2 (layer k Ω x) with h2 | h1
  · have h32 : 32 / (1 - β) ≤ 32 / (1 - β₀) :=
      div_le_div_of_nonneg_left (by norm_num) h1β (by linarith)
    refine (hA1 β hβ0 (lt_of_le_of_lt hβ hβ₀) n k Ω ϱ hgeom hϱ₁ hsep U
      (ε₀ / ((L : ℝ) ^ 2 + 1)) hεH.le hLε hU Q hQ.supp hQ.norm_apply_le W a₁ hW0 hW₁ S hS
      _ hC J H hH hJC hJH u B δ hB hδ.le hv heq x w h2 hw).trans ?_
    refine (le_of_eq (rpow_neg_mul_add_mul_rpow_eq hℓ0)).trans ?_
    have hLeft : 0 ≤ B * L * Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L)) := by
      positivity
    calc _ ≤ ((Fintype.card ι * (32 / (1 - β₀)) *
              (2 * (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1)))) + 2 * 1) +
            6 * (1 + 2 * Fintype.card ι + Fintype.card ι *
              (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1))) ^ 2 +
                (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1)))) ^ 2) +
              2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1))))) +
            C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1)))) *
            (B * L * Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L))) +
          (Fintype.card ι * (32 / (1 - β₀)) +
              6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * (ε₀ / ((L : ℝ) ^ 2 + 1))) + 1)) *
            Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L)) +
          6 * (Fintype.card κ ^ 3 * a₁ * B * L *
            Real.exp (δ * (Fintype.card ι * (9 * Fintype.card ι + 20) * L +
              2 * Fintype.card ι)))) *
          layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC x)) *
            H := by gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right ?_) ?_) ?_) hE) hH
        · positivity
        · positivity
        · positivity
  · refine (norm_pathHolonomy_apply_sub_le_of_layer_le_one hgeom.one_le hgeom.nested hsep hϱ₂ hC
      hB hδ.le hH hv U (by omega) w hw hβ0 (hβ.trans hβ₀.le)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left ?_) ?_) ?_) hE) hH
    · positivity
    · positivity
    · positivity

section Cutoff

/-- **The transported difference of a product with a scalar**: for a `ℂ`-linear map `T`,
`‖T (z' • v') - z • v‖ ≤ ‖z'‖ ‖T v' - v‖ + ‖z' - z‖ ‖v‖`. -/
theorem norm_apply_smul_sub_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (z' z : ℂ) (v' v : E) :
    ‖T (z' • v') - z • v‖ ≤ ‖z'‖ * ‖T v' - v‖ + ‖z' - z‖ * ‖v‖ := by
  have h : T (z' • v') - z • v = z' • (T v' - v) + (z' - z) • v := by
    rw [map_smul, smul_sub, sub_smul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]

/-- **The transported Hölder quotient of a product with a cutoff, at one pair**: for a `ℂ`-linear
`T` with `‖T a‖ ≤ ‖a‖`, a scale `R > 0`, `r ≥ 0` and `β ≥ 0`, if `‖z'‖, ‖z‖ ≤ Z`, the values are at
most `V R^p E` wherever the scalar is nonzero, `‖T v' - v‖ ≤ Q R^{p-β} r^β E` when `z ≠ 0` and
`r ≤ R`, and `R^β ‖z' - z‖ ≤ Z_β r^β` when `r ≤ R`, then
`‖T (z' • v') - z • v‖ ≤ (Q + 2 V) (Z_β + Z) R^{p-β} r^β E`. For `r ≤ R` and `z ≠ 0`:
`norm_apply_smul_sub_smul_le`; for `z = 0`: `‖z'‖ = ‖z' - z‖`; for `r > R`: the two values and
`R^p ≤ R^{p-β} r^β`. -/
theorem norm_apply_smul_sub_smul_le_rpow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) (hT : ∀ a, ‖T a‖ ≤ ‖a‖) {z' z : ℂ} {v' v : E}
    {R r β p Z Zβ V Q E₀ : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hβ : 0 ≤ β) (hZβ : 0 ≤ Zβ)
    (hV : 0 ≤ V) (hQ0 : 0 ≤ Q) (hE₀ : 0 ≤ E₀) (hz' : ‖z'‖ ≤ Z) (hz : ‖z‖ ≤ Z)
    (hv' : z' ≠ 0 → ‖v'‖ ≤ V * R ^ p * E₀) (hv : z ≠ 0 → ‖v‖ ≤ V * R ^ p * E₀)
    (hQ : z ≠ 0 → r ≤ R → ‖T v' - v‖ ≤ Q * R ^ (p - β) * r ^ β * E₀)
    (hζ : r ≤ R → R ^ β * ‖z' - z‖ ≤ Zβ * r ^ β) :
    ‖T (z' • v') - z • v‖ ≤ (Q + 2 * V) * (Zβ + Z) * R ^ (p - β) * r ^ β * E₀ := by
  have hZ : 0 ≤ Z := (norm_nonneg _).trans hz
  have hRp : R ^ p = R ^ (p - β) * R ^ β := by rw [← Real.rpow_add hR, sub_add_cancel]
  have hRβ : 0 < R ^ β := Real.rpow_pos_of_pos hR β
  have hRpβ : 0 ≤ R ^ (p - β) := (Real.rpow_pos_of_pos hR _).le
  have hrβ : 0 ≤ r ^ β := Real.rpow_nonneg hr β
  have hK : 0 ≤ R ^ (p - β) * r ^ β * E₀ := mul_nonneg (mul_nonneg hRpβ hrβ) hE₀
  have hprod : ∀ (a : ℂ) (b : E), ‖a‖ ≤ Z → (a ≠ 0 → ‖b‖ ≤ V * R ^ p * E₀) →
      ‖a‖ * ‖b‖ ≤ Z * (V * R ^ p * E₀) := by
    intro a b ha hb
    by_cases h0 : a = 0
    · rw [h0, norm_zero, zero_mul]
      exact mul_nonneg hZ (mul_nonneg (mul_nonneg hV (Real.rpow_pos_of_pos hR p).le) hE₀)
    · exact mul_le_mul ha (hb h0) (norm_nonneg _) hZ
  have hc1 : Zβ * V ≤ (Q + 2 * V) * (Zβ + Z) := by
    nlinarith [mul_nonneg hQ0 hZβ, mul_nonneg hQ0 hZ, mul_nonneg hV hZβ, mul_nonneg hV hZ]
  have hc2 : Z * Q + Zβ * V ≤ (Q + 2 * V) * (Zβ + Z) := by
    nlinarith [mul_nonneg hQ0 hZβ, mul_nonneg hQ0 hZ, mul_nonneg hV hZβ, mul_nonneg hV hZ]
  have hc3 : 2 * (Z * V) ≤ (Q + 2 * V) * (Zβ + Z) := by
    nlinarith [mul_nonneg hQ0 hZβ, mul_nonneg hQ0 hZ, mul_nonneg hV hZβ, mul_nonneg hV hZ]
  by_cases hrR : r ≤ R
  · by_cases hz0 : z = 0
    · have h1 : R ^ β * ‖z'‖ ≤ Zβ * r ^ β := by
        have h2 := hζ hrR
        rwa [hz0, sub_zero] at h2
      have h3 : ‖z'‖ * ‖v'‖ ≤ Zβ * V * (R ^ (p - β) * r ^ β * E₀) := by
        by_cases hz'0 : z' = 0
        · rw [hz'0, norm_zero, zero_mul]
          exact mul_nonneg (mul_nonneg hZβ hV) hK
        · calc ‖z'‖ * ‖v'‖ ≤ ‖z'‖ * (V * R ^ p * E₀) :=
                mul_le_mul_of_nonneg_left (hv' hz'0) (norm_nonneg _)
            _ = R ^ β * ‖z'‖ * (V * R ^ (p - β) * E₀) := by rw [hRp]; ring
            _ ≤ Zβ * r ^ β * (V * R ^ (p - β) * E₀) :=
                mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hV hRpβ) hE₀)
            _ = Zβ * V * (R ^ (p - β) * r ^ β * E₀) := by ring
      calc ‖T (z' • v') - z • v‖ = ‖T (z' • v')‖ := by rw [hz0, zero_smul, sub_zero]
        _ ≤ ‖z' • v'‖ := hT _
        _ = ‖z'‖ * ‖v'‖ := norm_smul _ _
        _ ≤ Zβ * V * (R ^ (p - β) * r ^ β * E₀) := h3
        _ ≤ (Q + 2 * V) * (Zβ + Z) * (R ^ (p - β) * r ^ β * E₀) :=
            mul_le_mul_of_nonneg_right hc1 hK
        _ = _ := by ring
    · have h1 : ‖z'‖ * ‖T v' - v‖ ≤ Z * (Q * (R ^ (p - β) * r ^ β * E₀)) := by
        refine mul_le_mul hz' ?_ (norm_nonneg _) hZ
        exact (hQ hz0 hrR).trans_eq (by ring)
      have h2 : ‖z' - z‖ * ‖v‖ ≤ Zβ * V * (R ^ (p - β) * r ^ β * E₀) := by
        have h4 : R ^ β * ‖z' - z‖ ≤ Zβ * r ^ β := hζ hrR
        calc ‖z' - z‖ * ‖v‖ ≤ ‖z' - z‖ * (V * R ^ p * E₀) :=
              mul_le_mul_of_nonneg_left (hv hz0) (norm_nonneg _)
          _ = R ^ β * ‖z' - z‖ * (V * R ^ (p - β) * E₀) := by rw [hRp]; ring
          _ ≤ Zβ * r ^ β * (V * R ^ (p - β) * E₀) :=
              mul_le_mul_of_nonneg_right h4 (mul_nonneg (mul_nonneg hV hRpβ) hE₀)
          _ = Zβ * V * (R ^ (p - β) * r ^ β * E₀) := by ring
      calc ‖T (z' • v') - z • v‖ ≤ ‖z'‖ * ‖T v' - v‖ + ‖z' - z‖ * ‖v‖ :=
            norm_apply_smul_sub_smul_le T z' z v' v
        _ ≤ Z * (Q * (R ^ (p - β) * r ^ β * E₀)) + Zβ * V * (R ^ (p - β) * r ^ β * E₀) :=
            add_le_add h1 h2
        _ = (Z * Q + Zβ * V) * (R ^ (p - β) * r ^ β * E₀) := by ring
        _ ≤ (Q + 2 * V) * (Zβ + Z) * (R ^ (p - β) * r ^ β * E₀) :=
            mul_le_mul_of_nonneg_right hc2 hK
        _ = _ := by ring
  · have hRr : R ≤ r := (lt_of_not_ge hrR).le
    have h5 : R ^ p ≤ R ^ (p - β) * r ^ β := by
      rw [hRp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hRr hβ) hRpβ
    have h6 : Z * (V * R ^ p * E₀) ≤ Z * V * (R ^ (p - β) * r ^ β * E₀) := by
      have h7 : V * R ^ p * E₀ ≤ V * (R ^ (p - β) * r ^ β) * E₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hV) hE₀
      calc Z * (V * R ^ p * E₀) ≤ Z * (V * (R ^ (p - β) * r ^ β) * E₀) :=
            mul_le_mul_of_nonneg_left h7 hZ
        _ = Z * V * (R ^ (p - β) * r ^ β * E₀) := by ring
    calc ‖T (z' • v') - z • v‖ ≤ ‖T (z' • v')‖ + ‖z • v‖ := norm_sub_le _ _
      _ ≤ ‖z' • v'‖ + ‖z • v‖ := add_le_add (hT _) le_rfl
      _ = ‖z'‖ * ‖v'‖ + ‖z‖ * ‖v‖ := by rw [norm_smul, norm_smul]
      _ ≤ Z * (V * R ^ p * E₀) + Z * (V * R ^ p * E₀) := add_le_add (hprod z' v' hz' hv')
          (hprod z v hz hv)
      _ ≤ Z * V * (R ^ (p - β) * r ^ β * E₀) + Z * V * (R ^ (p - β) * r ^ β * E₀) :=
          add_le_add h6 h6
      _ = 2 * (Z * V) * (R ^ (p - β) * r ^ β * E₀) := by ring
      _ ≤ (Q + 2 * V) * (Zβ + Z) * (R ^ (p - β) * r ^ β * E₀) :=
          mul_le_mul_of_nonneg_right hc3 hK
      _ = _ := by ring

/-- **A comparable scale in a Hölder factor**: for `0 ≤ a ≤ L b`, `L ≥ 1` and `0 ≤ β ≤ 1`,
`a^{1-β} ≤ L b^{1-β}`. -/
theorem rpow_one_sub_le_mul_rpow_one_sub {a b L β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ L * b) (hL : 1 ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    a ^ (1 - β) ≤ L * b ^ (1 - β) := by
  have h1 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  calc a ^ (1 - β) ≤ (L * b) ^ (1 - β) := Real.rpow_le_rpow ha hab h1
    _ = L ^ (1 - β) * b ^ (1 - β) := Real.mul_rpow (by linarith) hb
    _ ≤ L * b ^ (1 - β) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hb _)
        calc L ^ (1 - β) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
          _ = L := Real.rpow_one L

/-- **A scale below a multiple of a length is bounded by its Hölder rescaling**: for `0 ≤ b ≤ L r`,
`L ≥ 1` and `0 ≤ β ≤ 1`, `b ≤ L b^{1-β} r^β`. -/
theorem le_mul_rpow_one_sub_mul_rpow {b L r β : ℝ} (hb : 0 ≤ b) (hbr : b ≤ L * r) (hL : 1 ≤ L)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : b ≤ L * b ^ (1 - β) * r ^ β := by
  have hL0 : 0 < L := by linarith
  have hr : 0 ≤ r := by
    by_contra h
    have : L * r < 0 := mul_neg_of_pos_of_neg hL0 (lt_of_not_ge h)
    linarith
  have hsplit : b = b ^ (1 - β) * b ^ β := by
    rw [← Real.rpow_add' hb (by norm_num : (1 - β) + β ≠ 0), sub_add_cancel, Real.rpow_one]
  have h1 : b ^ β ≤ L * r ^ β := by
    calc b ^ β ≤ (L * r) ^ β := Real.rpow_le_rpow hb hbr hβ0
      _ = L ^ β * r ^ β := Real.mul_rpow hL0.le hr
      _ ≤ L * r ^ β := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr _)
          calc L ^ β ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hβ1
            _ = L := Real.rpow_one L
  calc b = b ^ (1 - β) * b ^ β := hsplit
    _ ≤ b ^ (1 - β) * (L * r ^ β) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hb _)
    _ = L * b ^ (1 - β) * r ^ β := by ring

end Cutoff

section Observation

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The transported difference at the scale of an observation site**: let `f` obey
`‖f(z)‖ ≤ B ℓ(z) e^{-δ ρ_F(z)} H` everywhere and
`‖T_w f(x_w) - f(x)‖ ≤ B_H ℓ(x)^{1-β} |w|^β e^{-δ ρ_F(x)} H` for every word `w` of length at most
`ℓ(x)`, with `‖T_w a‖ ≤ ‖a‖`. Then for `x` within `r₁ ℓ(y)` of `y` (`2 (r₁ + 1) L ≤ ϱ`) and every
word of length at most `ℓ(y)`,
`‖T_w f(x_w) - f(x)‖ ≤ (B_H + 2 B L) L e^{δ (r₁ + 1) L} ℓ(y)^{1-β} |w|^β e^{-δ ρ_F(y)} H`: for
`|w| ≤ ℓ(x)` by the bound at `x` (`ℓ(x) ≤ L ℓ(y)`), otherwise by the two values
(`ℓ(y) ≤ L ℓ(x) < L |w|`; `local_layers_radius`). -/
theorem norm_apply_sub_le_of_torusDist_le_of_forall_le {E : Type*} [SeminormedAddCommGroup E]
    (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hϱ : 2 * (r₁ + 1) * L ≤ ϱ) {F : Finset (ι → ZMod n)}
    (hF : F.Nonempty) {f : (ι → ZMod n) → E} {T : (ι → ZMod n) → List (ι × Bool) → E → E}
    (hT : ∀ x w a, ‖T x w a‖ ≤ ‖a‖) {B BH δ H β : ℝ} (hB : 0 ≤ B) (hBH : 0 ≤ BH) (hδ : 0 ≤ δ)
    (hH : 0 ≤ H) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hf : ∀ z, ‖f z‖ ≤ B * layerScale L k Ω z * Real.exp (-(δ * infLayerDist L k Ω F hF z)) * H)
    (hfH : ∀ x (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ‖T x w (f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - f x‖ ≤
        BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H)
    {x y : ι → ZMod n} (hx : torusDist y x ≤ r₁ * layerScale L k Ω y) {w : List (ι × Bool)}
    (hw : (w.length : ℝ) ≤ layerScale L k Ω y) :
    ‖T x w (f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - f x‖ ≤
      (BH + 2 * B * L) * L * Real.exp (δ * ((r₁ + 1) * L)) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓy : 0 < layerScale L k Ω y := layerScale_pos (k := k) (Ω := Ω) (by omega) y
  have hℓx : 0 < layerScale L k Ω x := layerScale_pos (k := k) (Ω := Ω) (by omega) x
  have hr0 : 0 ≤ r₁ + 1 := by linarith
  have hx0 : torusDist y x ≤ (r₁ + 1) * layerScale L k Ω y :=
    hx.trans (mul_le_mul_of_nonneg_right (by linarith) hℓy.le)
  have hxw : torusDist y (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤
      (r₁ + 1) * layerScale L k Ω y := by
    have h1 := torusDist_triangle y x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)
    have h2 := torusDist_pathEnd_le x w
    rw [torusDist_comm] at h2
    calc _ ≤ _ := h1
      _ ≤ r₁ * layerScale L k Ω y + layerScale L k Ω y := add_le_add hx (h2.trans hw)
      _ = (r₁ + 1) * layerScale L k Ω y := by ring
  obtain ⟨h1, h2, h3⟩ := local_layers_radius hL hΩ hsep hr0 hϱ hx0
  have hℓxy : layerScale L k Ω x ≤ L * layerScale L k Ω y := by
    unfold layerScale
    calc (L : ℝ) ^ layer k Ω x ≤ (L : ℝ) ^ (layer k Ω y + 1) := pow_le_pow_right₀ hL1 h2
      _ = L * (L : ℝ) ^ layer k Ω y := by ring
  have hℓyx : layerScale L k Ω y ≤ L * layerScale L k Ω x := by
    unfold layerScale
    calc (L : ℝ) ^ layer k Ω y ≤ (L : ℝ) ^ (layer k Ω x + 1) := pow_le_pow_right₀ hL1 (by omega)
      _ = L * (L : ℝ) ^ layer k Ω x := by ring
  have he : Real.exp (-(δ * infLayerDist L k Ω F hF x)) ≤
      Real.exp (δ * ((r₁ + 1) * L)) * Real.exp (-(δ * infLayerDist L k Ω F hF y)) := by
    have h4 := (abs_le.1 (abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
      hF y x)).2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) hδ
    linarith
  have hwβ : 0 ≤ (w.length : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) β
  have hey : 0 ≤ Real.exp (δ * ((r₁ + 1) * L)) := (Real.exp_pos _).le
  have hρy : 0 ≤ Real.exp (-(δ * infLayerDist L k Ω F hF y)) := (Real.exp_pos _).le
  have hℓyβ : 0 ≤ layerScale L k Ω y ^ (1 - β) := Real.rpow_nonneg hℓy.le _
  have hBL : 0 ≤ 2 * B * L := mul_nonneg (mul_nonneg zero_le_two hB) (by linarith)
  have hK : 0 ≤ L * Real.exp (δ * ((r₁ + 1) * L)) * layerScale L k Ω y ^ (1 - β) *
      (w.length : ℝ) ^ β * Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hey) hℓyβ) hwβ)
      hρy) hH
  by_cases hwx : (w.length : ℝ) ≤ layerScale L k Ω x
  · have h6 := rpow_one_sub_le_mul_rpow_one_sub hℓx.le hℓy.le hℓxy hL1 hβ0 hβ1
    calc _ ≤ BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H := hfH x w hwx
      _ = BH * (w.length : ℝ) ^ β * H *
          (layerScale L k Ω x ^ (1 - β) * Real.exp (-(δ * infLayerDist L k Ω F hF x))) := by ring
      _ ≤ BH * (w.length : ℝ) ^ β * H * ((L * layerScale L k Ω y ^ (1 - β)) *
          (Real.exp (δ * ((r₁ + 1) * L)) * Real.exp (-(δ * infLayerDist L k Ω F hF y)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h6 he (Real.exp_pos _).le
          (mul_nonneg (by linarith) hℓyβ)) (mul_nonneg (mul_nonneg hBH hwβ) hH)
      _ = BH * (L * Real.exp (δ * ((r₁ + 1) * L)) * layerScale L k Ω y ^ (1 - β) *
          (w.length : ℝ) ^ β * Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) := by ring
      _ ≤ (BH + 2 * B * L) * (L * Real.exp (δ * ((r₁ + 1) * L)) * layerScale L k Ω y ^ (1 - β) *
          (w.length : ℝ) ^ β * Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) :=
        mul_le_mul_of_nonneg_right (by linarith) hK
      _ = _ := by ring
  · have hwx' : layerScale L k Ω x < w.length := lt_of_not_ge hwx
    have hv1 := norm_le_mul_exp_of_torusDist_le_of_forall_norm_le hL hΩ hsep hr0 hϱ hF hB hδ hH
      hf hx0
    have hv2 := norm_le_mul_exp_of_torusDist_le_of_forall_norm_le hL hΩ hsep hr0 hϱ hF hB hδ hH
      hf hxw
    have h7 : layerScale L k Ω y ≤ L * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β :=
      le_mul_rpow_one_sub_mul_rpow hℓy.le
        (hℓyx.trans (mul_le_mul_of_nonneg_left hwx'.le (by linarith))) hL1 hβ0 hβ1
    have hc : 0 ≤ 2 * (B * L * Real.exp (δ * ((r₁ + 1) * L)) *
        Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) :=
      mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB (by linarith))
        hey) hρy) hH)
    calc _ ≤ ‖T x w (f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w))‖ + ‖f x‖ :=
          norm_sub_le _ _
      _ ≤ ‖f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)‖ + ‖f x‖ :=
          add_le_add (hT _ _ _) le_rfl
      _ ≤ 2 * (B * L * Real.exp (δ * ((r₁ + 1) * L)) *
          Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) * layerScale L k Ω y := by
        linarith
      _ ≤ 2 * (B * L * Real.exp (δ * ((r₁ + 1) * L)) *
          Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) *
            (L * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_left h7 hc
      _ = 2 * B * L * (L * Real.exp (δ * ((r₁ + 1) * L)) * layerScale L k Ω y ^ (1 - β) *
          (w.length : ℝ) ^ β * Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) := by ring
      _ ≤ (BH + 2 * B * L) * (L * Real.exp (δ * ((r₁ + 1) * L)) * layerScale L k Ω y ^ (1 - β) *
          (w.length : ℝ) ^ β * Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) :=
        mul_le_mul_of_nonneg_right (by linarith) hK
      _ = _ := by ring

/-- **The transported Hölder quotient of a cut product at the scale of an observation site**
(with the bounds of `norm_apply_sub_le_of_torusDist_le_of_forall_le`): for `f`, `T` as there
with `T` `ℂ`-linear, and a scalar `ζ` with `‖ζ‖ ≤ Z`, vanishing outside `r₁ ℓ(y)` of `y` and with
`ℓ(y)^β ‖ζ(z') - ζ(z)‖ ≤ Z_β d(z, z')^β` whenever `d(z, z') ≤ ℓ(y)` (`d` the torus distance), at
every site `x` and for every word `w` from `x`:
`‖T_w (ζ f)(x_w) - (ζ f)(x)‖ ≤ (Q + 2 V) (Z_β + Z) ℓ(y)^{1-β} |w|^β e^{-δ ρ_F(y)} H` with
`Q = (B_H + 2 B L) L e^{δ (r₁ + 1) L}`, `V = B L e^{δ (r₁ + 1) L}`
(`norm_apply_smul_sub_smul_le_rpow` at `R = ℓ(y)`, `p = 1`). -/
theorem norm_apply_smul_sub_smul_le_of_torusDist_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hϱ : 2 * (r₁ + 1) * L ≤ ϱ) {F : Finset (ι → ZMod n)}
    (hF : F.Nonempty) {f : (ι → ZMod n) → E}
    {T : (ι → ZMod n) → List (ι × Bool) → E →L[ℂ] E} (hT : ∀ x w a, ‖T x w a‖ ≤ ‖a‖)
    {B BH δ H β : ℝ} (hB : 0 ≤ B) (hBH : 0 ≤ BH) (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1)
    (hf : ∀ z, ‖f z‖ ≤ B * layerScale L k Ω z * Real.exp (-(δ * infLayerDist L k Ω F hF z)) * H)
    (hfH : ∀ x (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ‖T x w (f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - f x‖ ≤
        BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * infLayerDist L k Ω F hF x)) * H)
    {y : ι → ZMod n} {ζ : (ι → ZMod n) → ℂ} {Z Zβ : ℝ} (hZβ : 0 ≤ Zβ) (hζZ : ∀ z, ‖ζ z‖ ≤ Z)
    (hζy : ∀ z, ζ z ≠ 0 → torusDist y z ≤ r₁ * layerScale L k Ω y)
    (hζβ : ∀ z z', torusDist z z' ≤ layerScale L k Ω y →
      layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β)
    (x : ι → ZMod n) (w : List (ι × Bool)) :
    ‖T x w (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
        f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • f x‖ ≤
      ((BH + 2 * B * L) * L * Real.exp (δ * ((r₁ + 1) * L)) +
          2 * (B * L * Real.exp (δ * ((r₁ + 1) * L)))) * (Zβ + Z) *
        layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓy : 0 < layerScale L k Ω y := layerScale_pos (k := k) (Ω := Ω) (by omega) y
  have hr0 : 0 ≤ r₁ + 1 := by linarith
  have hey : 0 ≤ Real.exp (δ * ((r₁ + 1) * L)) := (Real.exp_pos _).le
  have hnear : ∀ z, ζ z ≠ 0 → torusDist y z ≤ (r₁ + 1) * layerScale L k Ω y := fun z hz ↦
    (hζy z hz).trans (mul_le_mul_of_nonneg_right (by linarith) hℓy.le)
  have hval : ∀ z, ζ z ≠ 0 → ‖f z‖ ≤ B * L * Real.exp (δ * ((r₁ + 1) * L)) *
      layerScale L k Ω y ^ (1 : ℝ) * (Real.exp (-(δ * infLayerDist L k Ω F hF y)) * H) := by
    intro z hz
    refine (norm_le_mul_exp_of_torusDist_le_of_forall_norm_le hL hΩ hsep hr0 hϱ hF hB hδ hH hf
      (hnear z hz)).trans_eq ?_
    rw [Real.rpow_one]
    ring
  refine norm_apply_smul_sub_smul_le_rpow (T x w) (hT x w) hℓy (Nat.cast_nonneg _) hβ0 hZβ
    (mul_nonneg (mul_nonneg hB (by linarith)) hey)
    (mul_nonneg (mul_nonneg (add_nonneg hBH (mul_nonneg (mul_nonneg zero_le_two hB)
      (by linarith))) (by linarith)) hey)
    (mul_nonneg (Real.exp_pos _).le hH) (hζZ _) (hζZ _) (hval _) (hval _) ?_ ?_
  · intro hx hw
    exact (norm_apply_sub_le_of_torusDist_le_of_forall_le (T := fun x w a ↦ T x w a) hL hΩ hsep
      hr₁ hϱ hF (fun x w a ↦ hT x w a) hB hBH hδ hH hβ0 hβ1 hf hfH (hζy x hx) hw).trans_eq (by ring)
  · intro hw
    have hd : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ w.length := by
      rw [torusDist_comm]
      exact torusDist_pathEnd_le x w
    have hd0 : 0 ≤ torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) := by
      unfold torusDist
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    calc _ ≤ Zβ * torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ^ β :=
          hζβ _ _ (hd.trans hw)
      _ ≤ Zβ * (w.length : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 hd hβ0) hZβ

end Observation

/-- **The transported Hölder bound of a cut product `ζ G′ D* J` at the scale of an observation
site, with constants chosen first** (the cutoff form of
`exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le`): for fixed `ι`, colours
`κ`, `L`, couplings `0 ≤ a₀ ≤ a₁`, `γ > 0`, an exponent bound `β₀ < 1` and a support radius
`r₁ ≥ 0` there are `ε_H > 0`, `B_H ≥ 0`, `δ > 0` and `ϱ_H` such that on every torus, for every
depth, multiscale geometry separated by `ϱ ≥ ϱ_H`, unitary field `U` with
`‖U(∂p) - 1‖ ≤ ε_H ℓ(p)⁻²` for the plaquettes based in `Ω 1`, averaging `Q` of the cells with lower
bound `γ` at `a₀`, cell weights `cellWeight a₀ ≤ W ≤ cellWeight a₁`, Dirichlet set `S ⊇ Ω 1`, cell
of a corner `c`, bond field `J` read only on bonds whose initial site lies in that cell with
`‖J_b‖ ≤ H`, `0 ≤ β ≤ β₀`, observation site `y` and scalar `ζ` with `‖ζ‖ ≤ Z`, vanishing outside
`r₁ ℓ(y)` of `y` and with `ℓ(y)^β ‖ζ(z') - ζ(z)‖ ≤ Z_β d(z, z')^β` whenever `d(z, z') ≤ ℓ(y)`, the
extension `u` by `0` of `A_S⁻¹ (D P_S)ᴴ J` obeys, at every site `x` and for every word `w` from `x`
(of any length),
`‖T_w (ζ u)(x_w) - (ζ u)(x)‖ ≤ B_H (Z_β + Z) ℓ(y)^{1-β} |w|^β e^{-δ ρ_c(y)} H`. The proof:
`norm_apply_smul_sub_smul_le_of_torusDist_le` with the bound of
`exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le` and the value bound of
`exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell`, both at the smaller of
their two rates; `ϱ_H` is the largest of their two thresholds and `2 (r₁ + 1) L`. -/
theorem exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (L : ℕ)
    {a₀ a₁ γ β₀ r₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀₁ : a₀ ≤ a₁) (hγ : 0 < γ) (hβ₀ : β₀ < 1)
    (hr₁ : 0 ≤ r₁) :
    ∃ εH > 0, ∃ BH δ ϱH : ℝ, 0 ≤ BH ∧ 0 < δ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ϱH ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ), IsCellAverage L k Ω U Q a₀ γ →
      ∀ W : (ι → ZMod n) → ℝ, (∀ c, cellWeight L k Ω a₀ c ≤ W c) →
        (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ p : LatticePlaquette (ι → ZMod n) ι, p.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          εH / layerScale L k Ω p.site ^ 2) →
      ∀ (c : ι → ZMod n) (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ r₁ * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (Function.extend Subtype.val
                (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
                  Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S}
                    ℂ)⁻¹ *ᵥ (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            ζ x • euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          BH * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              y)) * H := by
  obtain ⟨εH, hεH, BH, δ₁, ϱH, hBH, hδ₁, hA3⟩ :=
    exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le ι κ L ha₀ ha₀₁ hγ hβ₀
  obtain ⟨B, δ₂, ϱ₀, hB, hδ₂, hend⟩ :=
    exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell ι κ L ha₀ ha₀₁ hγ
  refine ⟨εH, hεH, (BH + 2 * B * L) * L * Real.exp (min δ₁ δ₂ * ((r₁ + 1) * L)) +
      2 * (B * L * Real.exp (min δ₁ δ₂ * ((r₁ + 1) * L))), min δ₁ δ₂,
    max ϱH (max ϱ₀ (2 * (r₁ + 1) * L)), by positivity, lt_min hδ₁ hδ₂,
    fun n _ k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ S hS hU c hC J H hH hJc hJH β hβ0 hβ y ζ Z Zβ
      hZβ hζZ hζy hζβ x w ↦ ?_⟩
  have hδ0 : 0 ≤ min δ₁ δ₂ := (lt_min hδ₁ hδ₂).le
  have hϱH : ϱH ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₀ : ϱ₀ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ₂ : 2 * (r₁ + 1) * L ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hv := hend n k Ω ϱ hgeom hϱ₀ hsep U Q hQ W hW₀ hW₁ S c hC J H hH hJc hJH
  have hH3 := fun (x : ι → ZMod n) (w : List (ι × Bool))
      (hw : (w.length : ℝ) ≤ layerScale L k Ω x) ↦
    hA3 n k Ω ϱ hgeom hϱH hsep U Q hQ W hW₀ hW₁ S hS hU c hC J H hH hJc hJH x w hw β hβ0 hβ
  generalize Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0 = u at hv hH3 ⊢
  have hexp : ∀ {δ' : ℝ}, min δ₁ δ₂ ≤ δ' → ∀ z,
      Real.exp (-(δ' * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC z)) ≤
        Real.exp (-(min δ₁ δ₂ *
          infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC z)) :=
    fun h z ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h
      (infLayerDist_nonneg hC z)))
  have hf : ∀ z, ‖euclideanField u z‖ ≤ B * layerScale L k Ω z *
      Real.exp (-(min δ₁ δ₂ *
        infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC z)) * H :=
    fun z ↦ (hv z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hexp (min_le_right _ _) z) (mul_nonneg hB (layerScale_pos hgeom.one_le z).le)) hH)
  have hfH : ∀ x (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField u (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
          euclideanField u x‖ ≤
        BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(min δ₁ δ₂ *
            infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC x)) * H :=
    fun x w hw ↦ (hH3 x w hw).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hexp (min_le_left _ _) x) (mul_nonneg (mul_nonneg hBH
        (Real.rpow_nonneg (layerScale_pos hgeom.one_le x).le _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hH)
  exact (norm_apply_smul_sub_smul_le_of_torusDist_le
    (T := fun x w ↦ ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    hgeom.one_le hgeom.nested hsep hr₁ hϱ₂ hC (fun x w a ↦ (Unitary.norm_map _ a).le) hB hBH
    hδ0 hH hβ0 (hβ.trans hβ₀.le) hf hfH hZβ hζZ hζy hζβ x w).trans_eq (by ring)


section Sources

/-- **The extension by `0` of a finite sum is the sum of the extensions**. -/
theorem extend_sum_zero {α β γ ι' : Type*} [AddCommMonoid γ] (f : α → β) (s : Finset ι')
    (g : ι' → α → γ) :
    Function.extend f (∑ c ∈ s, g c) 0 = ∑ c ∈ s, Function.extend f (g c) 0 := by
  classical
  funext b
  rw [Finset.sum_apply]
  by_cases h : ∃ a, f a = b
  · simp only [Function.extend_def, dite_eq_left h, Finset.sum_apply]
  · simp only [Function.extend_def, dite_eq_right h, Pi.zero_apply, Finset.sum_const_zero]

end Sources

/-- **The transported Hölder bound of `G′ D*` for a source on every cell, with constants chosen
first**: with `ε_H`, `B_H`, `δ`, `ϱ_H` of
`exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le`, for every bond field `J`
with `‖J_b‖ ≤ H_c` on the bonds whose initial site lies in the cell of the corner `c`, the extension
`u` by `0` of `A_S⁻¹ (D P_S)ᴴ J` obeys, at every site `x`, for every word `w` of length at most
`ℓ(x)` and every `0 ≤ β ≤ β₀`:
`‖T_w u(x_w) - u(x)‖ ≤ B_H ℓ(x)^{1-β} |w|^β ∑_c e^{-δ ρ_c(x)} H_c`, the sum over the nonempty
cells. The proof: `J = ∑_c 1_{C_c} J`, the solution is additive (`extend_sum_zero`), and each
cell is bounded by the cell form. -/
theorem exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le_sum
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (L : ℕ)
    {a₀ a₁ γ β₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀₁ : a₀ ≤ a₁) (hγ : 0 < γ) (hβ₀ : β₀ < 1) :
    ∃ εH > 0, ∃ BH δ ϱH : ℝ, 0 ≤ BH ∧ 0 < δ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ϱH ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ), IsCellAverage L k Ω U Q a₀ γ →
      ∀ W : (ι → ZMod n) → ℝ, (∀ c, cellWeight L k Ω a₀ c ≤ W c) →
        (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ p : LatticePlaquette (ι → ZMod n) ι, p.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          εH / layerScale L k Ω p.site ^ 2) →
      ∀ (J : ((ι → ZMod n) × ι) × κ → ℂ) (Hc : (ι → ZMod n) → ℝ),
        (∀ b, ‖euclideanField J b‖ ≤ Hc (layerCorner L k Ω b.1)) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
            ∑ c, (if hc : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty then
              Real.exp (-(δ * infLayerDist L k Ω _ hc x)) * Hc c else 0) := by
  obtain ⟨εH, hεH, BH, δ, ϱH, hBH, hδ, hA3⟩ :=
    exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le ι κ L ha₀ ha₀₁ hγ hβ₀
  refine ⟨εH, hεH, BH, δ, ϱH, hBH, hδ,
    fun n _ k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ S hS hU J Hc hJH x w hw β hβ0 hβ ↦ ?_⟩
  have hcell := fun (c : ι → ZMod n)
      (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
      (J' : ((ι → ZMod n) × ι) × κ → ℂ) (H' : ℝ) (hH' : 0 ≤ H')
      (hJc' : ∀ b, J' b ≠ 0 → layerCorner L k Ω b.1.1 = c)
      (hJH' : ∀ b, ‖euclideanField J' b‖ ≤ H') ↦
    hA3 n k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ S hS hU c hC J' H' hH' hJc' hJH' x w hw β hβ0 hβ
  generalize ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
      Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ = A
    at hcell ⊢
  generalize ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ = M at hcell ⊢
  generalize ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) = V at hcell ⊢
  have hJ : J = ∑ c, fun b ↦ if layerCorner L k Ω b.1.1 = c then J b else 0 := by
    funext b
    rw [Finset.sum_apply]
    simp
  have hkey : ∀ z, euclideanField (Function.extend Subtype.val (A *ᵥ (M *ᵥ J)) 0) z =
      ∑ c, euclideanField (Function.extend Subtype.val
        (A *ᵥ (M *ᵥ fun b ↦ if layerCorner L k Ω b.1.1 = c then J b else 0)) 0) z := by
    intro z
    conv_lhs => rw [hJ]
    rw [mulVec_sum, mulVec_sum, extend_sum_zero, euclideanField_sum]
  rw [hkey, hkey, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  by_cases hc : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty
  · rw [dite_eq_left hc]
    have hH0 : 0 ≤ Hc c := by
      obtain ⟨z, hz⟩ := hc
      have h1 := hJH (z, Classical.arbitrary ι)
      rw [(mem_filter.1 hz).2] at h1
      exact (norm_nonneg _).trans h1
    refine (hcell c hc _ (Hc c) hH0 (fun b hb ↦ ?_) (fun b ↦ ?_)).trans_eq (by ring)
    · by_contra h
      exact hb (ite_eq_right h)
    · by_cases h : layerCorner L k Ω b.1 = c
      · have h2 : euclideanField (fun b ↦ if layerCorner L k Ω b.1.1 = c then J b else 0) b =
            euclideanField J b := by
          ext i
          simp [euclideanField, h]
        rw [h2, ← h]
        exact hJH b
      · have h2 :
            euclideanField (fun b ↦ if layerCorner L k Ω b.1.1 = c then J b else 0) b = 0 := by
          ext i
          simp [euclideanField, h]
        rw [h2, norm_zero]
        exact hH0
  · rw [dite_eq_right hc, mul_zero]
    have h0 : (fun b : ((ι → ZMod n) × ι) × κ ↦
        if layerCorner L k Ω b.1.1 = c then J b else 0) = 0 := by
      funext b
      rw [ite_eq_right]
      · rfl
      · intro h
        exact hc ⟨b.1.1, mem_filter.2 ⟨mem_univ _, h⟩⟩
    have h3 : ∀ z, euclideanField (Function.extend Subtype.val
        (A *ᵥ (M *ᵥ (0 : ((ι → ZMod n) × ι) × κ → ℂ))) 0) z = 0 := by
      intro z
      ext i
      simp [euclideanField, Function.extend_def]
    rw [h0, h3, h3, map_zero, sub_zero, norm_zero]

/-- **The transported Hölder bound of a cut product `ζ G′ D* J` for a source on every cell, with
constants chosen first**: with `ε_H`, `B_H`, `δ`, `ϱ_H` of
`exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le`, for every bond field `J`
with `‖J_b‖ ≤ H_c` on the bonds whose initial site lies in the cell of the corner `c`, every
scalar `ζ` as there, every site `x` and every word `w` from `x`:
`‖T_w (ζ u)(x_w) - (ζ u)(x)‖ ≤ B_H (Z_β + Z) ℓ(y)^{1-β} |w|^β ∑_c e^{-δ ρ_c(y)} H_c`, the sum
over the nonempty cells. The proof: `J = ∑_c 1_{C_c} J`, the solution is additive
(`extend_sum_zero`), and each cell is bounded by the cell form. -/
theorem exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le_sum
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (L : ℕ)
    {a₀ a₁ γ β₀ r₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀₁ : a₀ ≤ a₁) (hγ : 0 < γ) (hβ₀ : β₀ < 1)
    (hr₁ : 0 ≤ r₁) :
    ∃ εH > 0, ∃ BH δ ϱH : ℝ, 0 ≤ BH ∧ 0 < δ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ϱH ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ), IsCellAverage L k Ω U Q a₀ γ →
      ∀ W : (ι → ZMod n) → ℝ, (∀ c, cellWeight L k Ω a₀ c ≤ W c) →
        (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ p : LatticePlaquette (ι → ZMod n) ι, p.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          εH / layerScale L k Ω p.site ^ 2) →
      ∀ (J : ((ι → ZMod n) × ι) × κ → ℂ) (Hc : (ι → ZMod n) → ℝ),
        (∀ b, ‖euclideanField J b‖ ≤ Hc (layerCorner L k Ω b.1)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ r₁ * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (Function.extend Subtype.val
                (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
                  Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S}
                    ℂ)⁻¹ *ᵥ (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            ζ x • euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          BH * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            ∑ c, (if hc : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty then
              Real.exp (-(δ * infLayerDist L k Ω _ hc y)) * Hc c else 0) := by
  obtain ⟨εH, hεH, BH, δ, ϱH, hBH, hδ, hK4⟩ :=
    exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le ι κ L ha₀ ha₀₁ hγ hβ₀ hr₁
  refine ⟨εH, hεH, BH, δ, ϱH, hBH, hδ,
    fun n _ k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ S hS hU J Hc hJH β hβ0 hβ y ζ Z Zβ hZβ hζZ hζy
      hζβ x w ↦ ?_⟩
  have hcell := fun (c : ι → ZMod n)
      (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
      (J' : ((ι → ZMod n) × ι) × κ → ℂ) (H' : ℝ) (hH' : 0 ≤ H')
      (hJc' : ∀ b, J' b ≠ 0 → layerCorner L k Ω b.1.1 = c)
      (hJH' : ∀ b, ‖euclideanField J' b‖ ≤ H') ↦
    hK4 n k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ S hS hU c hC J' H' hH' hJc' hJH' β hβ0 hβ y ζ Z
      Zβ hZβ hζZ hζy hζβ x w
  generalize ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
      Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ = A
    at hcell ⊢
  generalize ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ = M at hcell ⊢
  generalize ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) = V at hcell ⊢
  have hJ : J = ∑ c, fun b ↦ if layerCorner L k Ω b.1.1 = c then J b else 0 := by
    funext b
    rw [Finset.sum_apply]
    simp
  have hkey : ∀ z, euclideanField (Function.extend Subtype.val (A *ᵥ (M *ᵥ J)) 0) z =
      ∑ c, euclideanField (Function.extend Subtype.val
        (A *ᵥ (M *ᵥ fun b ↦ if layerCorner L k Ω b.1.1 = c then J b else 0)) 0) z := by
    intro z
    conv_lhs => rw [hJ]
    rw [mulVec_sum, mulVec_sum, extend_sum_zero, euclideanField_sum]
  rw [hkey, hkey, Finset.smul_sum, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  by_cases hc : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty
  · rw [dite_eq_left hc]
    have hH0 : 0 ≤ Hc c := by
      obtain ⟨z, hz⟩ := hc
      have h1 := hJH (z, Classical.arbitrary ι)
      rw [(mem_filter.1 hz).2] at h1
      exact (norm_nonneg _).trans h1
    refine (hcell c hc _ (Hc c) hH0 (fun b hb ↦ ?_) (fun b ↦ ?_)).trans_eq (by ring)
    · by_contra h
      exact hb (ite_eq_right h)
    · by_cases h : layerCorner L k Ω b.1 = c
      · have h2 : euclideanField (fun b ↦ if layerCorner L k Ω b.1.1 = c then J b else 0) b =
            euclideanField J b := by
          ext i
          simp [euclideanField, h]
        rw [h2, ← h]
        exact hJH b
      · have h2 :
            euclideanField (fun b ↦ if layerCorner L k Ω b.1.1 = c then J b else 0) b = 0 := by
          ext i
          simp [euclideanField, h]
        rw [h2, norm_zero]
        exact hH0
  · rw [dite_eq_right hc, mul_zero]
    have h0 : (fun b : ((ι → ZMod n) × ι) × κ ↦
        if layerCorner L k Ω b.1.1 = c then J b else 0) = 0 := by
      funext b
      rw [ite_eq_right]
      · rfl
      · intro h
        exact hc ⟨b.1.1, mem_filter.2 ⟨mem_univ _, h⟩⟩
    have h3 : ∀ z, euclideanField (Function.extend Subtype.val
        (A *ᵥ (M *ᵥ (0 : ((ι → ZMod n) × ι) × κ → ℂ))) 0) z = 0 := by
      intro z
      ext i
      simp [euclideanField, Function.extend_def]
    rw [h0, h3, h3, smul_zero, smul_zero, map_zero, sub_zero, norm_zero]

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mem_one_of_torusDist_le_of_two_le_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mem_one_of_torusDist_le_of_two_le_layer

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_two_le_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_two_le_layer

/-- info:
'LatticeGauge.Multiscale.norm_le_mul_exp_of_torusDist_le_of_forall_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_le_mul_exp_of_torusDist_le_of_forall_norm_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_exp_mul_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_exp_mul_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_averagingTermW_le_mul_exp_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_averagingTermW_le_mul_exp_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_apply_sub_le_of_two_le_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_apply_sub_le_of_two_le_layer

/-- info:
'LatticeGauge.Multiscale.rpow_neg_mul_add_mul_rpow_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.rpow_neg_mul_add_mul_rpow_eq

/-- info:
'LatticeGauge.Multiscale.le_mul_rpow_mul_rpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_mul_rpow_mul_rpow_of_le

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_layer_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_layer_le_one

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le

/-- info:
'LatticeGauge.Multiscale.norm_apply_smul_sub_smul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_smul_sub_smul_le

/-- info:
'LatticeGauge.Multiscale.norm_apply_smul_sub_smul_le_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_smul_sub_smul_le_rpow

/-- info:
'LatticeGauge.Multiscale.rpow_one_sub_le_mul_rpow_one_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.rpow_one_sub_le_mul_rpow_one_sub

/-- info:
'LatticeGauge.Multiscale.le_mul_rpow_one_sub_mul_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_mul_rpow_one_sub_mul_rpow

/-- info:
'LatticeGauge.Multiscale.norm_apply_sub_le_of_torusDist_le_of_forall_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_sub_le_of_torusDist_le_of_forall_le

/-- info:
'LatticeGauge.Multiscale.norm_apply_smul_sub_smul_le_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_smul_sub_smul_le_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le

/-- info:
'LatticeGauge.Multiscale.extend_sum_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_sum_zero

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le_sum

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_extend_inv_multiscaleOperatorW_sub_le_sum
