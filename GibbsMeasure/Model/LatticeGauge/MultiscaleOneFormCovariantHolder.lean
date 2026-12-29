/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwiseBackground
public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianLocalHolderLift
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDivergenceHolder

/-!
# Transported Hölder bounds of the covariant gradient of a `1`-form

For a `1`-form `u` on a multiscale geometry of the torus, at a background `U` whose plaquettes are
within `κ₀ ℓ(p)⁻²` of `1`, the pointwise bounds of the value, of the covariant gradient and of the
Hodge Laplacian `Δ₁(U) = ½ Cᴴ C + D Dᴴ` (the forms of the endpoints of
`MultiscaleOneFormPointwiseBackground`) give a transported Hölder bound of the covariant gradient
`D_μ u_ν` of each component at the scale of an observation site, and of its product with a scalar
cutoff. The engine is the plaquette-only local bound on every torus
(`norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift`); the curvature term of the
Weitzenböck formula turns the Hodge Laplacian into the covariant Laplacian of each component.

* `norm_euclideanField_covariantLaplacian_component_le`: `Dᴴ D u_ν = (Δ₁(U) u)_ν - (𝒦 u)_ν`, so
  `‖Dᴴ D u_ν‖ ≤ (N₀ + d L² κ₀ e^{r (2 d + 2)} N₂) e^{-r D(r(x), c)}`;
* `layerScale_le_and_exp_neg_layerDist_layerCorner_le`: within `ρ₀ ℓ(y)` of `y`, `ℓ(z) ≤ L ℓ(y)`
  and the corner decay moves by at most `e^{r (ρ₀ L + 2 d)}`;
* `rpow_mul_rpow_mul_lift_eq`: the scale algebra of the bound of the lift;
* `exists_norm_pathHolonomy_covariantDiff_component_sub_le`: for an observation radius `R` there
  are `ε₀ > 0`, `C ≥ 0` (from `d`, the colours and `R` only) such that, if `L² κ₀ ≤ ε₀`,
  `‖T_w (D_μ u_ν)(x_w) - (D_μ u_ν)(x)‖ ≤ Q e E ℓ(y)^{1-γ} |w|^γ` for `x` within `R ℓ(y)` of `y` and
  `|w| ≤ ℓ(y)`, `Q` explicit, `e = e^{r (r_* L + 2 d)}`, `E = e^{-r D(r(y), c)}`;
* `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le`: the same for the product with a
  scalar `ζ` supported within `R ℓ(y)` of `y`, at every site and for every word,
  `≤ (Q + 2 N₁ L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`;
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_oneFormOperator_sub_le` (REDUCTION of the first
  entry of (3.43) of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, on the torus, premises named):
  the cut bound at `u = T⁻¹ f` for the operator of record `T = G⁻¹ + E + E_loc`, the three bounds
  at the rate `μ/4` from `norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local` and
  `norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local`.

The first five are bounds for any `1`-form with the three pointwise bounds; for the inverse of the
operator of record those bounds are the conclusions of the endpoint reductions of
`MultiscaleOneFormPointwiseBackground`, whose premises are named there, and the sixth theorem is
that composition. For a colour field (a component of a `1`-form) solving a divergence-form equation:

* `layerScale_le_mul_layerScale_of_torusDist_le`: within `ρ₀ ℓ(y)` of `y`, `ℓ(y) ≤ L ℓ(z)`;
* `exists_norm_pathHolonomy_apply_sub_le_of_codiff_decay`: if `Dᴴ D v = Dᴴ J + f` at every site,
  `‖v(z)‖ ≤ N₁ ℓ(z) e^{-r D}`, `‖J(z, μ)‖ ≤ H e^{-r D}` and `ℓ(z) ‖f(z)‖ ≤ F e^{-r D}`, then
  `‖T_w v(x_w) - v(x)‖ ≤ (A_U N₁ L + A_J H + 6 F L) ℓ(y)^{1-γ} |w|^γ e E` for `x` within `R ℓ(y)`
  of `y` and `|w| ≤ ℓ(y)` (the value lift of `CovariantLaplacianLocalHolderLift` at the side
  `ℓ(y)`);
* `exists_norm_pathHolonomy_smul_apply_sub_le_of_codiff_decay`: its cutoff form, every site and
  every word, `≤ (Q + 2 N₁ L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`;
* `euclideanField_conjTranspose_componentwise_mulVec_apply`: the component `ν` of the
  componentwise adjoint covariant difference `Xᴴ J` of a two-index source is `Dᴴ J_ν`;
* `euclideanField_covariantLaplacian_component_eq_codiff_sub`: if `(Δ₁(U) + M) u = Xᴴ J`, every
  component solves `Dᴴ D u_ν = Dᴴ J_ν - ((M u)_ν + (𝒦 u)_ν)`, the equation of the two theorems above
  with `f = -((M u)_ν + (𝒦 u)_ν)`;
* `mul_norm_euclideanField_curvature_mulVec_le_of_decay_one`: the curvature term of a field
  decaying at weight one, `ℓ(x) ‖(𝒦 u)(x, ν)‖ ≤ d L² κ₀ e^{r (2 d + 2)} N e^{-r D}` when
  `‖u(z, μ)‖ ≤ N ℓ(z) e^{-r D}`;
* `sqrt_sum_norm_sq_cell_le_of_star_dotProduct_le`: the cell norms of any vector from its weighted
  pairings with test vectors away from a cell (`sqrt_sum_norm_sq_cell_mulVec_le` is the instance
  `v = G f`, `Φ = ‖S f‖`);
* `mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le`: a row-to-cell mass `V` at such a
  vector with `Φ ≤ Φ₀ ℓ(c)^{d/2}`,
  `ℓ(x) ‖(V u)(x, ν)‖ ≤ C e^{2 d t} v κ_{μ/2} L^{d/2} e^{-(μ/4) D(r(x), c)} Φ₀` (the cell sum of
  `norm_euclideanField_mulVec_inv_cell_le` at a vector of weight one);
* `sqrt_sum_norm_sq_two_index_le_of_cell`: `‖J‖ ≤ d ℓ(c)^{d/2} H` for a two-index source on one
  cell with colour vectors of norm at most `H`;
* `norm_euclideanField_mulVec_le_of_scale_mul_norm_le`: a scalar Green operator with the pointwise
  value bound on cell sources maps a field with `ℓ(z) ‖F(z)‖ ≤ A e^{-r D}` to one with
  `‖(G_s F)(x)‖ ≤ c_p L κ_r A ℓ(x) e^{-r D(r(x), c)}`;
* `norm_euclideanField_le_of_eq_add_componentwise_sub`: the bootstrap at weight one, for
  `u_ν = R_ν + G_s (F - K u)_ν` with `‖R‖ ≤ B ℓ e^{-r D}`, `ℓ ‖F‖ ≤ A e^{-r D}` and a small `K` of
  weight one, `‖u(x, ν)‖ ≤ 2 (B + c_p L κ_r A) ℓ(x) e^{-r D(r(x), c)}`;
* `norm_euclideanField_inv_oneFormLaplacian_add_conjTranspose_le_local` (REDUCTION, premises named
  there): the value endpoint of `T⁻¹ ∇_U*` at weight one, for `T = Δ₁(U) + M` and a two-index source
  `J` on one cell with colour vectors of norm at most `H`,
  `‖(T⁻¹ Xᴴ J)(x, ν)‖ ≤ 2 (B_s H + c_p L κ_{μ/4} F_E) ℓ(x) e^{-(μ/4) D(r(x), c)}`: the weighted
  pairing bound `norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le`, the four lemmas
  above and the component equation;
* `mul_norm_euclideanField_mulVec_le_of_decay_one_of_local`: a local matrix with
  `∑_{b'} ‖M_loc(b, b')‖ ℓ(b')² ≤ e` and range `R` between corners maps a field with
  `‖w(z, μ)‖ ≤ N ℓ(z) e^{-r D}` to one with
  `ℓ(z) ‖(M_loc w)(z, ν)‖ ≤ |κ| e L e^{θ R} e^{r R} N e^{-r D(r(z), c)}`, `θ = log L / (ϱ - 1)`
  (the premise on `M_loc` of the value endpoint above);
* `norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_of_extend`,
  `exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell`: the rough-divergence
  bound of the scalar operator `A = Dᴴ D + Qᴴ W Q` on the torus in the corner distance,
  `‖(A⁻¹ Dᴴ J)(x)‖ ≤ B ℓ(x) e^{-δ D(r(x), c)} H` for `J` on the cell of `c` with `‖J_b‖ ≤ H`, the
  latter with `B`, `δ`, `ϱ₀` chosen first (the premise on `G_s Dᴴ` of the value endpoint above at
  `G_s = A⁻¹`);
* `mul_norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_one`: the scalar mass
  `Qᴴ W_a Q` of a cell kernel of contractions at weight one,
  `ℓ(x) ‖(Qᴴ W_a Q v)(x)‖ ≤ a N e^{-r D(r(x), c)}` when `‖v(z)‖ ≤ N ℓ(z) e^{-r D(r(z), c)}`;
* `exists_norm_pathHolonomy_smul_component_sub_le_of_oneFormLaplacian_add_eq`: for a solution of
  `(Δ₁(U) + M) u = Xᴴ J` with `J` on one cell, `‖u‖ ≤ N₁ ℓ e^{-r D}` and
  `ℓ ‖M u‖ ≤ F e^{-r D}`, the cut transported Hölder bound of every component
  `‖T_w (ζ u_ν)(x_w) - (ζ u_ν)(x)‖ ≤ (Q + 2 N₁ L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`, the forcing
  `-((M u)_ν + (𝒦 u)_ν)` bounded at weight one with `F + d L² κ₀ e^{r (2 d + 2)} N₁`;
* `mulVec_inv_submatrix_bondOn_univ_mulVec_eq`: `T u = f` at every bond for `u = T_s⁻¹ f` read on
  every bond, `T_s` the compression of `T` to `BondOn univ κ`;
* `exists_norm_pathHolonomy_smul_inv_oneFormLaplacian_add_codiff_sub_le` (REDUCTION, premises
  named there): the cut transported Hölder bound of every component of `T⁻¹ ∇_U* J`,
  `‖T_w (ζ u_ν)(x_w) - (ζ u_ν)(x)‖ ≤ (Q + 2 U₁ L) (Z_β + Z) ℓ(y)^{1-β} |w|^β e E`, from the value
  endpoint above (constant `U₁`), the weight-one bound `F_E + (c_loc + c_s) U₁` of `M u` and the
  Hölder bound of a solution above;
* `exists_norm_pathHolonomy_smul_inv_oneFormOperator_codiff_sub_le` (REDUCTION of the second entry
  of (3.43) of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, on the torus, premises named): the
  same bound for the operator of record `T = G⁻¹ + E + E_loc`, with `T` Hermitian, the scalar
  Green operator, its rough-divergence bound (constants chosen first), the local part and the
  scalar mass at weight one discharged.

For the premise on the averages `Q` of the `1`-forms:

* `norm_euclideanField_scale_lineMass_scale_mulVec_le_of_rows`: the row-to-cell bound of
  `S Qᴴ W Q S` for any `Q` from four local facts (at most `m` rows of bonds of the levels read a
  fine bond; the blocks of `W^{1/2} Q S` at a fine bond `(x, ν)` at most `β₁ ℓ(x)^{-d/2}` and at
  a cell at most `β₂`; the bonds read by one row within `R`), with `v_Q = m β₁ β₂ e^{μ R}`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The covariant Laplacian of a component of a `1`-form, from the Hodge Laplacian**: if the
plaquettes of `U` are within `κ₀ ℓ(p)⁻²` of `1`, `‖u(z, μ)‖ ≤ N₂ ℓ(z)² e^{-r D(r(z), c)}` and
`‖(Δ₁(U) u)(z, ν)‖ ≤ N₀ e^{-r D(r(z), c)}` at every bond (`Δ₁(U) = ½ Cᴴ C + D Dᴴ`), then the
component `u_ν = u(·, ν)` has
`‖(Dᴴ D u_ν)(x)‖ ≤ (N₀ + d L² κ₀ e^{r (2 d + 2)} N₂) e^{-r D(r(x), c)}`:
`Dᴴ D u_ν = (Δ₁(U) u)_ν - (𝒦 u)_ν` (the componentwise Laplacian `sum_ite_component_mul`), and the
curvature term of a decaying field (`norm_euclideanField_curvature_mulVec_le_of_decay`). -/
theorem norm_euclideanField_covariantLaplacian_component_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {u : ((ι → ZMod n) × ι) × κ → ℂ} {N₂ N₀ : ℝ}
    (hN₂ : 0 ≤ N₂)
    (hu : ∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N₂ * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hΔ : ∀ z ν, ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        u) (z, ν)‖ ≤ N₀ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        fun s ↦ u ((s.1, ν), s.2)) x‖ ≤
      (N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N₂) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hK := norm_euclideanField_curvature_mulVec_le_of_decay hgeom hadj hκ₀ hU hr hN₂ hu x ν
  have hc : euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        fun s ↦ u ((s.1, ν), s.2)) x =
      euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        u) (x, ν) -
      euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (x, ν) := by
    ext i
    simp only [euclideanField, PiLp.toLp_apply, PiLp.sub_apply, sub_mulVec, Pi.sub_apply]
    have hci : ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ u)
          ((x, ν), i) =
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ fun r ↦ u ((r.1, ν), r.2)) (x, i) := by
      rw [← sum_ite_component_mul]
      simp only [mulVec, dotProduct, of_apply]
      refine sum_congr rfl fun b' _ ↦ ?_
      simp only [@eq_comm _ ν]
    rw [hci]
    ring
  rw [hc]
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ N₀ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) +
        Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N₂ *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
        add_le_add (hΔ x ν) hK
    _ = _ := by ring

/-- **Scales and corner decay on a ball**: within `ρ₀ ℓ(y)` of `y` (`2 ρ₀ L ≤ ϱ`), every site `z`
has `ℓ(z) ≤ L ℓ(y)`, and for every `c` and `r ≥ 0`,
`e^{-r D(r(z), c)} ≤ e^{r (ρ₀ L + 2 d)} e^{-r D(r(y), c)}`, `r(z)` the corner of `z`
(`local_layers_radius`, `layerDist_layerCorner_le`). -/
theorem layerScale_le_and_exp_neg_layerDist_layerCorner_le (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hϱ : 2 * ρ₀ * L ≤ ϱ) {r : ℝ} (hr : 0 ≤ r) (c : ι → ZMod n)
    {y z : ι → ZMod n} (hz : torusDist y z ≤ ρ₀ * layerScale L k Ω y) :
    layerScale L k Ω z ≤ L * layerScale L k Ω y ∧
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) ≤
        Real.exp (r * (ρ₀ * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨-, h2, h3⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep hρ₀ hϱ hz
  refine ⟨?_, ?_⟩
  · unfold layerScale
    calc (L : ℝ) ^ layer k Ω z ≤ (L : ℝ) ^ (layer k Ω y + 1) := pow_le_pow_right₀ hL1 h2
      _ = L * (L : ℝ) ^ layer k Ω y := by ring
  · have hy := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block y
    have hzc := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
    rw [layerDist_comm hL0] at hzc
    have t1 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 (layerCorner L k Ω y)
      (layerCorner L k Ω z) c
    have t2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 (layerCorner L k Ω y) y
      (layerCorner L k Ω z)
    have t3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 y z (layerCorner L k Ω z)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c ≤
        ρ₀ * L + 2 * Fintype.card ι + layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hr
    linarith

/-- **The scale algebra of the transported gradient bound**: for `m > 0`, at `U_v = U₀ m² e E`,
`V = V₀ m e E` and `W = W₀ e E`,
`m^{1-γ} w^γ (32/(1-γ) (W + a V/m + a₁ U_v/m²) + a' V/m + a₂ U_v/m²)`
equals `(32/(1-γ) (W₀ + a V₀ + a₁ U₀) + a' V₀ + a₂ U₀) e E m^{1-γ} w^γ`. -/
theorem rpow_mul_rpow_mul_lift_eq {m w γ W₀ V₀ U₀ a a₁ a₂ a' e E : ℝ} (hm : 0 < m) :
    m ^ (1 - γ) * w ^ γ *
        (32 / (1 - γ) * (W₀ * e * E + a * (V₀ * m * e * E) / m +
            a₁ * (U₀ * m ^ 2 * e * E) / m ^ 2) +
          a' * (V₀ * m * e * E) / m + a₂ * (U₀ * m ^ 2 * e * E) / m ^ 2) =
      (32 / (1 - γ) * (W₀ + a * V₀ + a₁ * U₀) + a' * V₀ + a₂ * U₀) * e * E * m ^ (1 - γ) *
        w ^ γ := by
  have hm0 : m ≠ 0 := hm.ne'
  have h1 : ∀ b : ℝ, b * (V₀ * m * e * E) / m = b * V₀ * e * E := fun b ↦ by
    rw [show b * (V₀ * m * e * E) = b * V₀ * e * E * m by ring, mul_div_cancel_right₀ _ hm0]
  have h2 : ∀ b : ℝ, b * (U₀ * m ^ 2 * e * E) / m ^ 2 = b * U₀ * e * E := fun b ↦ by
    rw [show b * (U₀ * m ^ 2 * e * E) = b * U₀ * e * E * m ^ 2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hm0)]
  rw [h1, h1, h2, h2]
  ring

/-- **The transported Hölder bound of the covariant gradient of a component of a `1`-form, near
an observation site**: for an observation radius `R` there are `ε₀ > 0` and `C ≥ 0`, depending on
`d`, the colours and `R` only, such that for every `L`, `0 ≤ γ < 1`, torus, multiscale geometry
whose layers grow by at most one per step, separated by `ϱ ≥ 2 r_* L`
(`r_* = d (3 (d (R + 3) + 6) + 2)`), unitary field `U` with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` on every
plaquette and `L² κ₀ ≤ ε₀`, and `1`-form `u` with `‖u(z, μ)‖ ≤ N₂ ℓ(z)² e^{-r D(r(z), c)}`,
`‖D u_ν(z, μ)‖ ≤ N₁ ℓ(z) e^{-r D(r(z), c)}` and `‖(Δ₁(U) u)(z, ν)‖ ≤ N₀ e^{-r D(r(z), c)}`
(`Δ₁(U) = ½ Cᴴ C + D Dᴴ`, `r(z)` the corner of `z`), at every site `x` within `R ℓ(y)` of `y` and
for every word `w` from `x` of length at most `ℓ(y)`:
`‖T_w (D_μ u_ν)(x_w) - (D_μ u_ν)(x)‖ ≤ Q e^{r (r_* L + 2 d)} e^{-r D(r(y), c)} ℓ(y)^{1-γ} |w|^γ`,
`Q` explicit below. The proof: `norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift` at the
side `m = ℓ(y)` with `ε = L² κ₀`, the three bounds read on its box by
`layerScale_le_and_exp_neg_layerDist_layerCorner_le`, the Laplacian of the component by
`norm_euclideanField_covariantLaplacian_component_le`, the plaquettes of the box by
`div_layerScale_sq_le_of_torusDist_le`. -/
theorem exists_norm_pathHolonomy_covariantDiff_component_sub_le [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → (∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (u : ((ι → ZMod n) × ι) × κ → ℂ) (c : ι → ZMod n) (r N₀ N₁ N₂ : ℝ), 0 ≤ r →
        0 ≤ N₁ → 0 ≤ N₂ →
        (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N₂ * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z ν μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (z, μ)‖ ≤
          N₁ * layerScale L k Ω z * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
        (∀ z ν, ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
            covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
          u) (z, ν)‖ ≤ N₀ * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
      ∀ (y x : ι → ZMod n) (w : List (ι × Bool)), torusDist y x ≤ R * layerScale L k Ω y →
        (w.length : ℝ) ≤ layerScale L k Ω y → ∀ ν μ : ι,
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2))
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
        (32 / (1 - γ) * ((N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
              Real.exp (r * (2 * Fintype.card ι + 2)) * N₂) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
          ((C * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (N₂ * (L : ℝ) ^ 2)) *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) *
          layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ := by
  obtain ⟨ε₀, hε₀, C, hC, H⟩ :=
    norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ hγ0 hγ1 n _ k Ω ϱ hgeom hadj hϱ hsep U κ₀ hκ₀ hLκ hU u c r N₀
    N₁ N₂ hr hN₁ hN₂ hu hDu hΔ y x w hx hw ν μ ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hm1 : 1 ≤ L ^ layer k Ω y := Nat.one_le_pow _ _ hgeom.one_le
  have hmℓ : ((L ^ layer k Ω y : ℕ) : ℝ) = layerScale L k Ω y := by
    unfold layerScale
    push_cast
    rfl
  have hℓ0 : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hℓ1 : (1 : ℝ) ≤ layerScale L k Ω y := by rw [← hmℓ]; exact_mod_cast hm1
  have hN₀ : 0 ≤ N₀ := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (norm_nonneg _).trans (hΔ y ν)) (Real.exp_pos _)
  have hrs : ((Fintype.card ι * (R + 3) : ℕ) : ℝ) + 1 ≤
      ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) := by
    push_cast
    nlinarith [hd1, (Nat.cast_nonneg R : (0 : ℝ) ≤ R), mul_nonneg
      (by linarith : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1)
      (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * ((R : ℝ) + 3))]
  have hball : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 → torusDist y z ≤
        ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          layerScale L k Ω y := by
    intro z hz
    rw [torusDist_comm, hmℓ] at hz
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hrs hℓ0.le]
  have hT := fun z (hz : torusDist y z ≤
      ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
        layerScale L k Ω y) ↦
    layerScale_le_and_exp_neg_layerDist_layerCorner_le hgeom hsep (Nat.cast_nonneg _) hϱ hr c hz
  -- the plaquettes of the box of the lift
  have hbox : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox (fun ν ↦ y ν - (((Fintype.card ι * (R + 3) + 4 + 2) *
          L ^ layer k Ω y : ℕ) : ZMod n))
        (2 * ((Fintype.card ι * (R + 3) + 4 + 2) * L ^ layer k Ω y) + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (L : ℝ) ^ 2 * κ₀ / ((L ^ layer k Ω y : ℕ) : ℝ) ^ 2 := by
    intro p hp
    have hd := torusDist_site_le_of_inCornerBox_sub hp
    have hd' : torusDist y p.site ≤
        ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          layerScale L k Ω y := by
      refine hd.trans ?_
      rw [← hmℓ]
      push_cast
      have hm1' : (1 : ℝ) ≤ ((L ^ layer k Ω y : ℕ) : ℝ) := by exact_mod_cast hm1
      push_cast at hm1'
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ι) (sub_nonneg.2 hm1')]
    refine (hU p).trans ?_
    rw [hmℓ]
    exact div_layerScale_sq_le_of_torusDist_le hgeom.one_le hgeom.nested hsep (Nat.cast_nonneg _)
      hϱ hd' hκ₀
  -- the value, gradient and Laplacian bounds on the balls of the lift
  have hv : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 →
      ‖euclideanField (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν), s.2)) z‖ ≤
        N₂ * (L : ℝ) ^ 2 * ((L ^ layer k Ω y : ℕ) : ℝ) ^ 2 *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hT z (hball z hz)
    have hsq : layerScale L k Ω z ^ 2 ≤ (L * layerScale L k Ω y) ^ 2 :=
      pow_le_pow_left₀ (layerScale_pos hgeom.one_le z).le h1 2
    calc ‖euclideanField (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν), s.2)) z‖ =
          ‖euclideanField u (z, ν)‖ := rfl
      _ ≤ _ := hu z ν
      _ ≤ N₂ * (L * layerScale L k Ω y) ^ 2 *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hN₂) h2 (Real.exp_pos _).le
          (mul_nonneg hN₂ (sq_nonneg _))
      _ = _ := by rw [hmℓ]; ring
  have hDv : ∀ z ν', torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 →
      ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
        fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν), s.2)) (z, ν')‖ ≤
        N₁ * L * ((L ^ layer k Ω y : ℕ) : ℝ) *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z ν' hz
    obtain ⟨h1, h2⟩ := hT z (hball z hz)
    calc _ ≤ _ := hDu z ν ν'
      _ ≤ N₁ * (L * layerScale L k Ω y) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hN₁) h2 (Real.exp_pos _).le
          (mul_nonneg hN₁ (mul_nonneg (by linarith) hℓ0.le))
      _ = _ := by rw [hmℓ]; ring
  have hWv : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) →
      ‖euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ
          fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν), s.2)) z‖ ≤
        (N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N₂) *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z hz
    obtain ⟨-, h2⟩ := hT z (hball z (hz.trans (le_add_of_nonneg_right zero_le_one)))
    have h3 := norm_euclideanField_covariantLaplacian_component_le hgeom hadj hκ₀ hU hr hN₂ hu hΔ
      z ν
    have hN : 0 ≤ N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
        Real.exp (r * (2 * Fintype.card ι + 2)) * N₂ := by positivity
    calc _ ≤ _ := h3
      _ ≤ (N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) *
          N₂) * (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) :
            ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul_of_nonneg_left h2 hN
      _ = _ := (mul_assoc _ _ _).symm
  have key := H γ hγ0 hγ1 n (L ^ layer k Ω y) hm1 y U ((L : ℝ) ^ 2 * κ₀) (by positivity) hLκ
    hbox (fun s ↦ u ((s.1, ν), s.2)) _ _ _ hv hDv hWv μ x w
    (hx.trans_eq (by rw [hmℓ])) (hw.trans_eq hmℓ.symm)
  have hm0 : (0 : ℝ) < ((L ^ layer k Ω y : ℕ) : ℝ) := by rw [hmℓ]; exact hℓ0
  refine key.trans_eq ?_
  rw [rpow_mul_rpow_mul_lift_eq hm0, hmℓ]

/-- **The transported Hölder bound of a cut covariant gradient of a component of a `1`-form**
(the cutoff form of `exists_norm_pathHolonomy_covariantDiff_component_sub_le`, with its constants
`ε₀`, `C`): under the same hypotheses, for every observation site `y` and scalar `ζ` with
`‖ζ‖ ≤ Z`, vanishing outside `R ℓ(y)` of `y` and with `ℓ(y)^γ ‖ζ(z') - ζ(z)‖ ≤ Z_γ d(z, z')^γ`
whenever `d(z, z') ≤ ℓ(y)`, at every site `x` and for every word `w` from `x` (of any length):
`‖T_w (ζ D_μ u_ν)(x_w) - (ζ D_μ u_ν)(x)‖ ≤ (Q + 2 N₁ L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`, `Q` the
constant of that theorem, `e = e^{r (r_* L + 2 d)}`, `E = e^{-r D(r(y), c)}`
(`norm_apply_smul_sub_smul_le_rpow` at `R = ℓ(y)`, `p = 1`; the values of `D_μ u_ν` where `ζ ≠ 0`
by `layerScale_le_and_exp_neg_layerDist_layerCorner_le`). -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → (∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (u : ((ι → ZMod n) × ι) × κ → ℂ) (c : ι → ZMod n) (r N₀ N₁ N₂ : ℝ), 0 ≤ r →
        0 ≤ N₁ → 0 ≤ N₂ →
        (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N₂ * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z ν μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (z, μ)‖ ≤
          N₁ * layerScale L k Ω z * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
        (∀ z ν, ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
            covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
          u) (z, ν)‖ ≤ N₀ * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ γ * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ γ) →
      ∀ (ν μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
        ((32 / (1 - γ) * ((N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
              Real.exp (r * (2 * Fintype.card ι + 2)) * N₂) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
          ((C * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (N₁ * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨ε₀, hε₀, C, hC, H⟩ :=
    exists_norm_pathHolonomy_covariantDiff_component_sub_le (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ hγ0 hγ1 n _ k Ω ϱ hgeom hadj hϱ hsep U κ₀ hκ₀ hLκ hU u c r N₀
    N₁ N₂ hr hN₁ hN₂ hu hDu hΔ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ x w ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ0 : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have h1γ : 0 < 1 - γ := by linarith
  have hN₀ : 0 ≤ N₀ := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (norm_nonneg _).trans (hΔ y ν)) (Real.exp_pos _)
  have hRr : (R : ℝ) ≤ ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) := by
    have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    have hd2 : (1 : ℝ) ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hval : ∀ z, ζ z ≠ 0 →
      ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (z, μ)‖ ≤
        N₁ * L * layerScale L k Ω y ^ (1 : ℝ) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
    intro z hz
    obtain ⟨h1, h2⟩ := layerScale_le_and_exp_neg_layerDist_layerCorner_le hgeom hsep
      (Nat.cast_nonneg _) hϱ hr c ((hζy z hz).trans (mul_le_mul_of_nonneg_right hRr hℓ0.le))
    calc _ ≤ _ := hDu z ν μ
      _ ≤ N₁ * (L * layerScale L k Ω y) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hN₁) h2 (Real.exp_pos _).le
          (mul_nonneg hN₁ (mul_nonneg (by linarith) hℓ0.le))
      _ = _ := by rw [Real.rpow_one]; ring
  refine norm_apply_smul_sub_smul_le_rpow
    (((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼)) (fun a ↦ (Unitary.norm_map _ a).le) hℓ0 (Nat.cast_nonneg _) hγ0 hZβ
    (mul_nonneg hN₁ (by linarith)) (by positivity)
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (hζZ _) (hζZ _) (hval _) (hval _) ?_ ?_
  · intro hx hw
    exact (H L γ hγ0 hγ1 n k Ω ϱ hgeom hadj hϱ hsep U κ₀ hκ₀ hLκ hU u c r N₀ N₁ N₂ hr hN₁ hN₂
      hu hDu hΔ y x w (hζy x hx) hw ν μ).trans_eq (by ring)
  · intro hw
    have hd : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ w.length := by
      rw [torusDist_comm]
      exact torusDist_pathEnd_le x w
    have hd0 : 0 ≤ torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) := by
      unfold torusDist
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    calc _ ≤ Zβ * torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ^ γ :=
          hζβ _ _ (hd.trans hw)
      _ ≤ Zβ * (w.length : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 hd hγ0) hZβ
open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The transported Hölder bound of the cut covariant gradient of a component of `T⁻¹ f`, for
the operator of record** (REDUCTION at one geometry, premises named: those of
`norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local`; AGAINST THE PRINT, FIRST:
T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states the first entry of (3.43) (p. 398),
`‖ζ ∇_U G λ‖_β ≤ B₀(β₀) (L^j η)^{1-β} (‖ζ‖^ξ_β + |ζ|) e^{-δ₀ d(y, y')} |λ|`, for `G` on a domain
`Ω₀` with Dirichlet conditions on `Ω₀ᶜ` under the regularity conditions (3.35); here the torus,
unit spacing, the plaquettes only in the place of (3.35), and `T = G⁻¹ + E + E_loc` on the fixed
route, whose averaged and local parts `E`, `E_loc` enter only through the named premises): for an
observation radius `R` and the constants `ε₀`, `C` of
`exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le` at `R`, if `L² κ₀ ≤ ε₀`, the
separation holds at `ϱ ≥ 2 r_* L` (`r_* = d (3 (d (R + 3) + 6) + 2)`) and the premises of
`norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local` hold for `f` on the cell of
a corner `c` with colour vectors of norm at most `M₀`, then `u = T⁻¹ f` (read on every bond) has,
for every scalar `ζ` with `‖ζ‖ ≤ Z`, vanishing outside `R ℓ(y)` of `y` and with
`ℓ(y)^γ ‖ζ(z') - ζ(z)‖ ≤ Z_γ d(z, z')^γ` whenever `d(z, z') ≤ ℓ(y)`, at every site `x`, for every
word `w` from `x` and all directions `ν`, `μ'`:
`‖T_w (ζ D_μ' u_ν)(x_w) - (ζ D_μ' u_ν)(x)‖ ≤ (Q + 2 F L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`, with
`e = e^{(μ/4) (r_* L + 2 d)}`, `E = e^{-(μ/4) D(r(y), c)}`, `F = 2 c_p κ_{μ/4} F₀ M₀` the constant
of the value and covariant-gradient bounds of that theorem, `N₀` the constant of
`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local` (the Hodge-Laplace
bound, derived here from the same premises and used only as an intermediate) and `Q` the
constant of `exists_norm_pathHolonomy_covariantDiff_component_sub_le` at `(N₀, F, F)` and rate
`μ/4`. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_oneFormOperator_sub_le [Nonempty ι]
    (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → (∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) →
      1 < ϱ → 2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼), (∀ c x, ‖Mk c x‖ ≤ 1) →
      ∀ (a : ℝ), 0 ≤ a → IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a) →
      ∀ (Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
        (E Eloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ),
        IsUnit (multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
          (E + Eloc).submatrix Subtype.val Subtype.val).det →
      ∀ (t C' : ℝ), 0 ≤ C' →
        (∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
          (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
          (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
          ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
              (E + Eloc).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)‖ ≤ C' * Real.exp (-D₀) *
            (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
              √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) →
      ∀ (c_p δ : ℝ), 0 ≤ c_p →
        (∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
          (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
          ‖euclideanField ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)
              x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
              Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
          ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
              ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
            c_p * layerScale L k Ω x *
              Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M) →
      ∀ (vQ vE μ : ℝ), 0 ≤ vQ → 0 ≤ vE → 0 < μ → μ ≤ t →
        (∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
              (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                  ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
              diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
              (x, ν)‖ ≤
            vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
              ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
                √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
                  layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
        (∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
              diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
              (x, ν)‖ ≤
            vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
              ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
                √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
                  layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      ∀ (Rl e : ℝ), 0 ≤ e →
        (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω b.1.1)
            (layerCorner L k Ω b'.1.1) ≤ Rl) →
        (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e) →
      ∀ (c_K lamK b_g r_B : ℝ), 0 ≤ c_K → 0 ≤ b_g →
        (∀ c c' : ι → ZMod n,
          blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
            (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
            (diagonal (fun i : CornerIndex L k Ω univ κ ↦
                (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
              (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
              diagonal (fun i : CornerIndex L k Ω univ κ ↦
                (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
            c_K * Real.exp (-(lamK * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω c c'))) →
        (∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
          blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
            (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
              (torusDiffMatrix U).submatrix id Subtype.val *
              (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
              (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
              diagonal fun i : CornerIndex L k Ω univ κ ↦
                (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
            b_g * Real.exp (-(r_B * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c))) →
        2 * μ ≤ lamK → 2 * μ ≤ r_B → 8 * μ ≤ δ →
        ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
        2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
        c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
          (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
            Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      ∀ (c : ι → ZMod n), layerCorner L k Ω c = c → ∀ (f : BondOn univ κ → ℂ),
        (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ (M₀ : ℝ),
        (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ γ * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ γ) →
      ∀ (ν μ' : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        let F₀ : ℝ := 1 + √(Fintype.card ι) * (C' * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
        let F : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀)
        let N₀ : ℝ := (1 + √(Fintype.card ι) * (C' * Real.exp (2 * Fintype.card ι * t)) *
            (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
              layerSumConst (Fintype.card ι) L μ ^ 2 + vE) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl) *
            (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀)) * M₀
        let u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ ((multiscaleOneFormOperator univ L k Ω U
          (cellKernelMatrix L k Ω Mk) Qd a + (E + Eloc).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          f) ⟨b, Or.inl (mem_univ _)⟩
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ')‖ ≤
        ((32 / (1 - γ) * ((N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
              Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) * F) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * κ₀)) * (F * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (F * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * κ₀)) * (F * L) +
          ((C * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (F * (L : ℝ) ^ 2)) +
          2 * (F * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (Real.exp (μ / 4 *
            (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L +
              2 * Fintype.card ι)) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨ε₀, hε₀, C, hC, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ hγ0 hγ1 n _ k Ω ϱ hgeom hadj hϱ1 hϱ hsep U κ₀ hκ₀ hLκ hU Mk hMk
    a ha hunit Qd E Eloc hT t C' hC' hL2 c_p δ hcp hG vQ vE μ hvQ hvE hμ hμt hQ hE Rl e he hsupp
    hrow c_K lamK b_g r_B hcK hbg hJ hB hlamK hrB hδ hθ hcond hsmall c hc f hf M₀ hM y ζ Z Zβ hZβ
    hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  intro F₀ F N₀ u
  have h1 := fun z ν' ↦ norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local hgeom
    hadj hϱ1 hsep hκ₀ hU hMk ha hunit hT hC' hL2 hcp hG hvQ hvE hμ hμt hQ hE he hsupp hrow hcK hbg
    hJ hB hlamK hrB hδ hθ hcond hsmall hc hf hM z ν'
  have h2 := fun z ν' ↦ norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local
    hgeom hadj hϱ1 hsep hκ₀ hU hMk ha hunit hT hC' hL2 hcp hG hvQ hvE hμ hμt hQ hE he hsupp hrow
    hcK hbg hJ hB hlamK hrB hδ hθ hcond hsmall hc hf hM z ν'
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  have hF₀ : 0 ≤ F₀ :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (mul_nonneg hC' (Real.exp_pos _).le)) (add_nonneg (add_nonneg
        (add_nonneg hvQ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcp (Real.sqrt_nonneg _))
          hcK) hbg) (sq_nonneg _))) hvE) ha)) (layerSumConst_nonneg _ _ _)) (Real.sqrt_nonneg _))
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hcp)
    (layerSumConst_nonneg _ _ _)) (mul_nonneg hF₀ hM0)
  exact H L γ hγ0 hγ1 n k Ω ϱ hgeom hadj hϱ hsep U κ₀ hκ₀ hLκ hU u c (μ / 4) N₀ F F
    (by linarith) hF hF (fun z μ'' ↦ (h1 z μ'').1) (fun z ν' μ'' ↦ (h1 z ν').2 μ'') h2
    y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
/-- **Scales on a ball, from below**: within `ρ₀ ℓ(y)` of `y` (`2 ρ₀ L ≤ ϱ`), every site `z` has
`ℓ(y) ≤ L ℓ(z)` (`local_layers_radius`). -/
theorem layerScale_le_mul_layerScale_of_torusDist_le (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hϱ : 2 * ρ₀ * L ≤ ϱ) {y z : ι → ZMod n}
    (hz : torusDist y z ≤ ρ₀ * layerScale L k Ω y) :
    layerScale L k Ω y ≤ L * layerScale L k Ω z := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  obtain ⟨h1, -, -⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep hρ₀ hϱ hz
  unfold layerScale
  calc (L : ℝ) ^ layer k Ω y ≤ (L : ℝ) ^ (layer k Ω z + 1) := pow_le_pow_right₀ hL1 (by omega)
    _ = L * (L : ℝ) ^ layer k Ω z := by ring
/-- **The transported Hölder bound of a colour field solving a divergence-form equation with
decaying data, at the scale of an observation site**: for an observation radius `R` there are
`ε₀ > 0`, `C ≥ 0` (from `d`, the colours and `R` only) such that, on a multiscale geometry
separated at `ϱ ≥ 2 r_* L` (`r_* = d (3 (d (R + 3) + 6) + 2)`), at a background whose plaquettes
are within `κ₀ ℓ(p)⁻²` of `1` with `L² κ₀ ≤ ε₀`, if `Dᴴ D v = Dᴴ J + f` at every site,
`‖v(z)‖ ≤ N₁ ℓ(z) e^{-r D(r(z), c)}`, `‖J(z, μ)‖ ≤ H e^{-r D(r(z), c)}` and
`ℓ(z) ‖f(z)‖ ≤ F e^{-r D(r(z), c)}`, then for `x` within `R ℓ(y)` of `y` and `|w| ≤ ℓ(y)`,
`‖T_w v(x_w) - v(x)‖ ≤ (A_U N₁ L + A_J H + 6 F L) ℓ(y)^{1-γ} |w|^γ e E`, with `A_U`, `A_J` the
constants of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift` at `R` and
`ε = L² κ₀`, `e = e^{r (r_* L + 2 d)}` and `E = e^{-r D(r(y), c)}`. The proof: that theorem at the
side `m = ℓ(y)`, the three bounds read on its box by
`layerScale_le_and_exp_neg_layerDist_layerCorner_le` and
`layerScale_le_mul_layerScale_of_torusDist_le`, the plaquettes of the box by
`div_layerScale_sq_le_of_torusDist_le`, the scale algebra `rpow_neg_mul_add_mul_rpow_eq`. -/
theorem exists_norm_pathHolonomy_apply_sub_le_of_codiff_decay [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
        (c : ι → ZMod n) (r N₁ H F : ℝ), 0 ≤ r → 0 ≤ N₁ → 0 ≤ H → 0 ≤ F →
        (∀ z, euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z =
          euclideanField ((torusDiffMatrix U)ᴴ *ᵥ J) z + f z) →
        (∀ z, ‖euclideanField v z‖ ≤ N₁ * layerScale L k Ω z *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z μ, ‖euclideanField J (z, μ)‖ ≤ H *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z, layerScale L k Ω z * ‖f z‖ ≤ F *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ (y x : ι → ZMod n) (w : List (ι × Bool)), torusDist y x ≤ R * layerScale L k Ω y →
        (w.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            euclideanField v x‖ ≤
        ((Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ((L : ℝ) ^ 2 * κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀))) + C * ((L : ℝ) ^ 2 * κ₀)) *
            (N₁ * L) +
          (Fintype.card ι * (32 / (1 - γ)) +
            6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 * (F * L)) *
          layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
  obtain ⟨ε₀, hε₀, C, hC, H₀⟩ :=
    norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ hγ0 hγ1 n _ k Ω ϱ hgeom hϱ hsep U κ₀ hκ₀ hLκ hU v J f c r N₁ H
    F hr hN₁ hH hF heq hv hJ hf y x w hx hw ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hm1 : 1 ≤ L ^ layer k Ω y := Nat.one_le_pow _ _ hgeom.one_le
  have hmℓ : ((L ^ layer k Ω y : ℕ) : ℝ) = layerScale L k Ω y := by
    unfold layerScale
    push_cast
    rfl
  have hℓ0 : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hrs : ((Fintype.card ι * (R + 3) : ℕ) : ℝ) + 1 ≤
      ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) := by
    push_cast
    nlinarith [hd1, (Nat.cast_nonneg R : (0 : ℝ) ≤ R), mul_nonneg
      (by linarith : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1)
      (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * ((R : ℝ) + 3))]
  have hball : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 → torusDist y z ≤
        ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          layerScale L k Ω y := by
    intro z hz
    rw [torusDist_comm, hmℓ] at hz
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hℓ1 : (1 : ℝ) ≤ layerScale L k Ω y := by rw [← hmℓ]; exact_mod_cast hm1
    nlinarith [mul_le_mul_of_nonneg_right hrs hℓ0.le]
  have hT := fun z (hz : torusDist y z ≤
      ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
        layerScale L k Ω y) ↦
    layerScale_le_and_exp_neg_layerDist_layerCorner_le hgeom hsep (Nat.cast_nonneg _) hϱ hr c hz
  have hTl := fun z (hz : torusDist y z ≤
      ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
        layerScale L k Ω y) ↦
    layerScale_le_mul_layerScale_of_torusDist_le hgeom hsep (Nat.cast_nonneg _) hϱ hz
  -- the plaquettes of the box of the lift
  have hbox : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox (fun ν ↦ y ν - (((Fintype.card ι * (R + 3) + 4 + 2) *
          L ^ layer k Ω y : ℕ) : ZMod n))
        (2 * ((Fintype.card ι * (R + 3) + 4 + 2) * L ^ layer k Ω y) + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (L : ℝ) ^ 2 * κ₀ / ((L ^ layer k Ω y : ℕ) : ℝ) ^ 2 := by
    intro p hp
    have hd := torusDist_site_le_of_inCornerBox_sub hp
    have hd' : torusDist y p.site ≤
        ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          layerScale L k Ω y := by
      refine hd.trans ?_
      rw [← hmℓ]
      push_cast
      have hm1' : (1 : ℝ) ≤ ((L ^ layer k Ω y : ℕ) : ℝ) := by exact_mod_cast hm1
      push_cast at hm1'
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ι) (sub_nonneg.2 hm1')]
    refine (hU p).trans ?_
    rw [hmℓ]
    exact div_layerScale_sq_le_of_torusDist_le hgeom.one_le hgeom.nested hsep (Nat.cast_nonneg _)
      hϱ hd' hκ₀
  -- the value, source and forcing bounds on the balls of the lift
  have hvb : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 →
      ‖euclideanField v z‖ ≤ N₁ * L * ((L ^ layer k Ω y : ℕ) : ℝ) *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hT z (hball z hz)
    calc _ ≤ _ := hv z
      _ ≤ N₁ * (L * layerScale L k Ω y) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hN₁) h2 (Real.exp_pos _).le
          (mul_nonneg hN₁ (mul_nonneg (by linarith) hℓ0.le))
      _ = _ := by rw [hmℓ]; ring
  have hJb : ∀ z μ, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 →
      ‖euclideanField J (z, μ)‖ ≤ H *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z μ hz
    obtain ⟨-, h2⟩ := hT z (hball z hz)
    calc _ ≤ _ := hJ z μ
      _ ≤ H * (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) :
            ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul_of_nonneg_left h2 hH
      _ = _ := (mul_assoc _ _ _).symm
  have hfb : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) →
      ‖f z‖ ≤ F * L / ((L ^ layer k Ω y : ℕ) : ℝ) *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z hz
    have hz' := hball z (hz.trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨-, h2⟩ := hT z hz'
    have h1 := hTl z hz'
    have hℓz : 0 < layerScale L k Ω z := layerScale_pos hgeom.one_le z
    have h3 : ‖f z‖ ≤ F *
        (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) /
        layerScale L k Ω z := by
      rw [le_div_iff₀ hℓz, mul_comm]
      exact (hf z).trans (mul_le_mul_of_nonneg_left h2 hF)
    refine h3.trans ?_
    rw [hmℓ, div_le_iff₀ hℓz]
    have h4 : 1 ≤ L * layerScale L k Ω z / layerScale L k Ω y := by
      rw [le_div_iff₀ hℓ0, one_mul]
      exact h1
    calc _ ≤ F *
        (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) *
          (L * layerScale L k Ω z / layerScale L k Ω y) :=
          le_mul_of_one_le_right (mul_nonneg hF (by positivity)) h4
      _ = _ := by ring
  have hm0 : (0 : ℝ) < ((L ^ layer k Ω y : ℕ) : ℝ) := by rw [hmℓ]; exact hℓ0
  have key := H₀ γ hγ0 hγ1 n (L ^ layer k Ω y) hm1 y U ((L : ℝ) ^ 2 * κ₀) (by positivity) hLκ
    hbox v J f _ _ _ (mul_nonneg (mul_nonneg hH (Real.exp_pos _).le) (Real.exp_pos _).le)
    (fun z _ ↦ heq z) hvb hJb hfb x w (hx.trans_eq (by rw [hmℓ])) (hw.trans_eq hmℓ.symm)
  refine key.trans_eq ?_
  rw [rpow_neg_mul_add_mul_rpow_eq hm0, hmℓ]
/-- **The transported Hölder bound of a cut colour field solving a divergence-form equation with
decaying data** (the cutoff form of `exists_norm_pathHolonomy_apply_sub_le_of_codiff_decay`, with
its constants `ε₀`, `C`): under the same hypotheses, for every observation site `y` and scalar `ζ`
with `‖ζ‖ ≤ Z`, vanishing outside `R ℓ(y)` of `y` and with
`ℓ(y)^γ ‖ζ(z') - ζ(z)‖ ≤ Z_γ d(z, z')^γ` whenever `d(z, z') ≤ ℓ(y)`, at every site `x` and for
every word `w` from `x` (of any length):
`‖T_w (ζ v)(x_w) - (ζ v)(x)‖ ≤ (Q + 2 N₁ L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`, `Q` the constant of
that theorem, `e = e^{r (r_* L + 2 d)}`, `E = e^{-r D(r(y), c)}` (`norm_apply_smul_sub_smul_le_rpow`
at `R = ℓ(y)`, `p = 1`; the values of `v` where `ζ ≠ 0` by
`layerScale_le_and_exp_neg_layerDist_layerCorner_le`). -/
theorem exists_norm_pathHolonomy_smul_apply_sub_le_of_codiff_decay [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
        (c : ι → ZMod n) (r N₁ H F : ℝ), 0 ≤ r → 0 ≤ N₁ → 0 ≤ H → 0 ≤ F →
        (∀ z, euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z =
          euclideanField ((torusDiffMatrix U)ᴴ *ᵥ J) z + f z) →
        (∀ z, ‖euclideanField v z‖ ≤ N₁ * layerScale L k Ω z *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z μ, ‖euclideanField J (z, μ)‖ ≤ H *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z, layerScale L k Ω z * ‖f z‖ ≤ F *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ γ * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ γ) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
          ζ x • euclideanField v x‖ ≤
        (((Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ((L : ℝ) ^ 2 * κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀))) + C * ((L : ℝ) ^ 2 * κ₀)) *
            (N₁ * L) +
          (Fintype.card ι * (32 / (1 - γ)) +
            6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 * (F * L)) +
          2 * (N₁ * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨ε₀, hε₀, C, hC, H₀⟩ :=
    exists_norm_pathHolonomy_apply_sub_le_of_codiff_decay (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ hγ0 hγ1 n _ k Ω ϱ hgeom hϱ hsep U κ₀ hκ₀ hLκ hU v J f c r N₁ H
    F hr hN₁ hH hF heq hv hJ hf y ζ Z Zβ hZβ hζZ hζy hζβ x w ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ0 : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have h1γ : 0 < 1 - γ := by linarith
  have hRr : (R : ℝ) ≤ ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) := by
    have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    have hd2 : (1 : ℝ) ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hval : ∀ z, ζ z ≠ 0 →
      ‖euclideanField v z‖ ≤ N₁ * L * layerScale L k Ω y ^ (1 : ℝ) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
    intro z hz
    obtain ⟨h1, h2⟩ := layerScale_le_and_exp_neg_layerDist_layerCorner_le hgeom hsep
      (Nat.cast_nonneg _) hϱ hr c ((hζy z hz).trans (mul_le_mul_of_nonneg_right hRr hℓ0.le))
    calc _ ≤ _ := hv z
      _ ≤ N₁ * (L * layerScale L k Ω y) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hN₁) h2 (Real.exp_pos _).le
          (mul_nonneg hN₁ (mul_nonneg (by linarith) hℓ0.le))
      _ = _ := by rw [Real.rpow_one]; ring
  have hQ0 : 0 ≤ (Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ((L : ℝ) ^ 2 * κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀))) + C * ((L : ℝ) ^ 2 * κ₀)) *
            (N₁ * L) +
          (Fintype.card ι * (32 / (1 - γ)) +
            6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 * (F * L) := by
    have hCε : 0 ≤ C * ((L : ℝ) ^ 2 * κ₀) := mul_nonneg hC (by positivity)
    have h32 : 0 ≤ 32 / (1 - γ) := div_nonneg (by norm_num) h1γ.le
    have hNL : 0 ≤ N₁ * L := mul_nonneg hN₁ (by linarith)
    have hFL : 0 ≤ F * L := mul_nonneg hF (by linarith)
    positivity
  refine norm_apply_smul_sub_smul_le_rpow
    (((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼)) (fun a ↦ (Unitary.norm_map _ a).le) hℓ0 (Nat.cast_nonneg _) hγ0 hZβ
    (mul_nonneg hN₁ (by linarith)) hQ0
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (hζZ _) (hζZ _) (hval _) (hval _) ?_ ?_
  · intro hx hw
    exact (H₀ L γ hγ0 hγ1 n k Ω ϱ hgeom hϱ hsep U κ₀ hκ₀ hLκ hU v J f c r N₁ H F hr hN₁ hH hF heq
      hv hJ hf y x w (hζy x hx) hw).trans_eq (by ring)
  · intro hw
    have hd : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ w.length := by
      rw [torusDist_comm]
      exact torusDist_pathEnd_le x w
    have hd0 : 0 ≤ torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) := by
      unfold torusDist
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    calc _ ≤ Zβ * torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ^ γ :=
          hζβ _ _ (hd.trans hw)
      _ ≤ Zβ * (w.length : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 hd hγ0) hZβ
/-- **The componentwise adjoint covariant difference, read on one component**: for a two-index
source `J` (an output direction and a bond), the component `ν` of `Xᴴ J`, `X` the componentwise
covariant difference `X((μ, b), (b', i)) = [μ = ν'] D(b, (b'.site, i))` read on `BondOn univ κ`,
is the adjoint covariant difference of the component `J_ν = J(ν, ·)`:
`(Xᴴ J)(x, ν) = (Dᴴ J_ν)(x)`. -/
theorem euclideanField_conjTranspose_componentwise_mulVec_apply
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ) (x : ι → ZMod n) (ν : ι) :
    euclideanField (fun b ↦ (((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
        (b : ((ι → ZMod n) × ι) × κ) ↦ if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2)
          else 0 : Matrix _ _ ℂ).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
          J) ⟨b, Or.inl (mem_univ _)⟩) (x, ν) =
      euclideanField ((torusDiffMatrix U)ᴴ *ᵥ fun r ↦ J (ν, r)) x := by
  ext j
  change (∑ r : ι × (((ι → ZMod n) × ι) × κ), star (((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
      (b : ((ι → ZMod n) × ι) × κ) ↦ if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2)
        else 0 : Matrix _ _ ℂ)) r ((x, ν), j)) * J r) = _
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single ν]
  · simp only [of_apply, ite_true]
    rfl
  · intro η hη
    simp only [of_apply, ite_eq_right hη, star_zero, zero_mul, sum_const_zero]
/-- **The covariant Laplace equation of a component of a solution with a derivative source**: if
`(Δ₁(U) + M) u = Xᴴ J` at every bond (`Δ₁(U) = ½ Cᴴ C + D Dᴴ`, `X` the componentwise covariant
difference read on `BondOn univ κ`, `J` a two-index source), then every component `u_ν` solves
`Dᴴ D u_ν = Dᴴ J_ν - ((M u)_ν + (𝒦 u)_ν)` at every site, `J_ν = J(ν, ·)` and
`𝒦 = Δ₁(U) - Δ_c(U)` the curvature term (`sum_ite_component_mul`,
`euclideanField_conjTranspose_componentwise_mulVec_apply`). -/
theorem euclideanField_covariantLaplacian_component_eq_codiff_sub
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {u : ((ι → ZMod n) × ι) × κ → ℂ} {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *ᵥ
        u = fun b ↦ (((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (b : ((ι → ZMod n) × ι) × κ) ↦ if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2)
            else 0 : Matrix _ _ ℂ).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
            J) ⟨b, Or.inl (mem_univ _)⟩)
    (x : ι → ZMod n) (ν : ι) :
    euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        fun s ↦ u ((s.1, ν), s.2)) x =
      euclideanField ((torusDiffMatrix U)ᴴ *ᵥ fun r ↦ J (ν, r)) x +
        -(euclideanField (M *ᵥ u) (x, ν) +
          euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
              covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
            of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
              ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
            u) (x, ν)) := by
  have hc : euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        fun s ↦ u ((s.1, ν), s.2)) x =
      euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        u) (x, ν) -
      euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (x, ν) := by
    ext i
    simp only [euclideanField, PiLp.toLp_apply, PiLp.sub_apply, sub_mulVec, Pi.sub_apply]
    have hci : ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ u)
          ((x, ν), i) =
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ fun r ↦ u ((r.1, ν), r.2)) (x, i) := by
      rw [← sum_ite_component_mul]
      simp only [mulVec, dotProduct, of_apply]
      refine sum_congr rfl fun b' _ ↦ ?_
      simp only [@eq_comm _ ν]
    rw [hci]
    ring
  have hΔ : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ u =
      (fun b ↦ (((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (b : ((ι → ZMod n) × ι) × κ) ↦ if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2)
            else 0 : Matrix _ _ ℂ).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
            J) ⟨b, Or.inl (mem_univ _)⟩) - M *ᵥ u := by
    rw [← hu, eq_sub_iff_add_eq]
    exact (add_mulVec _ _ _).symm
  rw [hc, hΔ, euclideanField_sub, euclideanField_conjTranspose_componentwise_mulVec_apply]
  abel
/-- **The curvature term of a field decaying at weight one**: on a geometry whose layers grow by at
most one per step, if the plaquettes of `U` are within `κ₀ ℓ(p)⁻²` of `1` and
`‖u(z, μ)‖ ≤ N ℓ(z) e^{-r D(r(z), c)}` (`r ≥ 0`), then
`ℓ(x) ‖(𝒦 u)(x, ν)‖ ≤ d L² κ₀ e^{r (2 d + 2)} N e^{-r D(r(x), c)}`
(`norm_euclideanField_curvature_mulVec_le`; `ℓ(x) ≤ L ℓ(x - e_μ)`,
`ℓ(x + e_ν - e_μ) ≤ L ℓ(x - e_μ)`, and the corners of `x` and of `x + e_ν - e_μ` are within layer
distance `2 d + 2`). -/
theorem mul_norm_euclideanField_curvature_mulVec_le_of_decay_one
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {u : ((ι → ZMod n) × ι) × κ → ℂ} {N : ℝ}
    (hN : 0 ≤ N)
    (hu : ∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    layerScale L k Ω x * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (x, ν)‖ ≤
      Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  have hDt : ∀ p q r, D p r ≤ D p q + D q r := fun p q r ↦
    layerDist_triangle torus_connected hL0' p q r
  have hDc : ∀ p q, D p q = D q p := fun p q ↦ layerDist_comm hL0' p q
  have hscale (z : ι → ZMod n) (μ : ι) :
      layerScale L k Ω (z + Pi.single μ 1) ≤ L * layerScale L k Ω z := by
    rw [layerScale, layerScale, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (hadj z μ)
  have hstep (z : ι → ZMod n) (μ : ι) : D z (z + Pi.single μ 1) ≤ 1 :=
    (layerDist_add_single_le hgeom.one_le z μ).1.trans
      (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le z))
  have hcorner (z : ι → ZMod n) : D (layerCorner L k Ω z) z ≤ Fintype.card ι :=
    layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
  have hterm (μ : ι) : layerScale L k Ω x * (κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 *
      ‖euclideanField u (x + Pi.single ν 1 - Pi.single μ 1, μ)‖) ≤
      (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
        Real.exp (-(r * D (layerCorner L k Ω x) c)) := by
    set y := x - Pi.single μ 1 with hy
    set z := x + Pi.single ν 1 - Pi.single μ 1 with hz
    have hyx : y + Pi.single μ 1 = x := sub_add_cancel x _
    have hyz : y + Pi.single ν 1 = z := by rw [hy, hz]; abel
    have hℓy := layerScale_pos (n := n) (k := k) (Ω := Ω) hL0 y
    have hℓz : layerScale L k Ω z ≤ L * layerScale L k Ω y := by
      rw [← hyz]
      exact hscale y ν
    have hℓx : layerScale L k Ω x ≤ L * layerScale L k Ω y := by
      rw [← hyx]
      exact hscale y μ
    have hxy : D x y ≤ 1 := by
      rw [hDc, ← hyx]
      exact hstep y μ
    have hyz' : D y z ≤ 1 := by
      rw [← hyz]
      exact hstep y ν
    have hzc : D z (layerCorner L k Ω z) ≤ Fintype.card ι := by
      rw [hDc]
      exact hcorner z
    have hD : D (layerCorner L k Ω x) (layerCorner L k Ω z) ≤ 2 * Fintype.card ι + 2 := by
      have h1 := hDt (layerCorner L k Ω x) x (layerCorner L k Ω z)
      have h2 := hDt x y (layerCorner L k Ω z)
      have h3 := hDt y z (layerCorner L k Ω z)
      have hxc := hcorner x
      linarith
    have hexp : Real.exp (-(r * D (layerCorner L k Ω z) c)) ≤
        Real.exp (r * (2 * Fintype.card ι + 2)) *
          Real.exp (-(r * D (layerCorner L k Ω x) c)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left (hDt (layerCorner L k Ω x) (layerCorner L k Ω z) c) hr
      have h2 := mul_le_mul_of_nonneg_left hD hr
      rw [mul_add] at h1
      linarith
    calc layerScale L k Ω x * (κ₀ / layerScale L k Ω y ^ 2 * ‖euclideanField u (z, μ)‖)
        ≤ (L * layerScale L k Ω y) * (κ₀ / layerScale L k Ω y ^ 2 * (N * layerScale L k Ω z *
            Real.exp (-(r * D (layerCorner L k Ω z) c)))) :=
          mul_le_mul hℓx (mul_le_mul_of_nonneg_left (hu z μ) (by positivity)) (by positivity)
            (by positivity)
      _ ≤ (L * layerScale L k Ω y) * (κ₀ / layerScale L k Ω y ^ 2 *
            (N * (L * layerScale L k Ω y) * (Real.exp (r * (2 * Fintype.card ι + 2)) *
              Real.exp (-(r * D (layerCorner L k Ω x) c))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hℓz hN) hexp (Real.exp_pos _).le (by positivity))
            (by positivity)) (by positivity)
      _ = (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
            Real.exp (-(r * D (layerCorner L k Ω x) c)) := by
          field_simp
  refine (mul_le_mul_of_nonneg_left (norm_euclideanField_curvature_mulVec_le hκ₀ hU u x ν)
    (layerScale_pos hL0 x).le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun μ _ ↦ hterm μ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring
omit [DecidableEq κ] in
/-- **The cell norms of a vector from its weighted pairings** (the cell step of the pointwise
endpoints, for any source): if a vector `v` on the bonds has `|⟨g, v⟩| ≤ C e^{-D₀} ‖S g‖ Φ` for
every `g` with `t · dist(·, C_c) ≥ D₀` on its support (`C_c` the cell of the corner `c`,
distances at the base sites, `t ≥ 0`), then the coordinates of `v` on the bonds based in the cell
of a corner `z` have `ℓ²` norm at most `C e^{2 d t} e^{-t D(z, c)} ℓ(z) Φ`
(`sub_le_infLayerDist_cellSites`; the test vector is `v` on that cell). -/
theorem sqrt_sum_norm_sq_cell_le_of_star_dotProduct_le (hgeom : IsMultiscaleGeometry L k Ω)
    {t C Φ : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (hΦ : 0 ≤ Φ) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) {v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    (hv : ∀ (D₀ : ℝ) (g : BondOn univ κ → ℂ),
      (∀ i, g i ≠ 0 →
        D₀ ≤ t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) i.1.1.1) →
      ‖star g ⬝ᵥ v‖ ≤
        C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * Φ))
    (z : ι → ZMod n) :
    √(∑ i ∈ univ.filter (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        layerCorner L k Ω i.1.1.1 = z), ‖v i‖ ^ 2) ≤
      C * Real.exp (2 * Fintype.card ι * t) * Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω z c)) *
        layerScale L k Ω z * Φ := by
  have hL : 0 < L := hgeom.one_le
  set N := √(∑ i ∈ univ.filter (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    layerCorner L k Ω i.1.1.1 = z), ‖v i‖ ^ 2) with hN
  set g : BondOn univ κ → ℂ := fun i ↦ if layerCorner L k Ω i.1.1.1 = z then v i else 0
    with hg
  set D₀ := t * (layerDist 𝕋 (L : ℝ) k Ω z c - 2 * Fintype.card ι)
  have hℓz := layerScale_pos (n := n) (k := k) (Ω := Ω) hL z
  have h1 := hv D₀ g (fun i hi ↦ by
    have hiz : layerCorner L k Ω i.1.1.1 = z := by
      by_contra h
      exact hi (by simp [hg, h])
    have := sub_le_infLayerDist_cellSites hgeom hc i.1.1.1
    rw [hiz] at this
    exact mul_le_mul_of_nonneg_left this ht)
  -- the form of `g` against `v` is `N²`
  have hgg : star g ⬝ᵥ v = ((N ^ 2 : ℝ) : ℂ) := by
    rw [hN, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), dotProduct, sum_filter]
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : layerCorner L k Ω i.1.1.1 = z
    · simp only [hg, hi, ↓reduceIte, Pi.star_apply]
      rw [RCLike.star_def, RCLike.conj_mul]
      norm_cast
    · simp [hg, hi]
  have hgS : √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) = layerScale L k Ω z * N := by
    rw [hN, ← Real.sqrt_sq hℓz.le, ← Real.sqrt_mul (sq_nonneg _), mul_sum, sum_filter]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : layerCorner L k Ω i.1.1.1 = z
    · simp only [hg, hi, ↓reduceIte]
      rw [← hi, layerScale_layerCorner hgeom]
    · simp [hg, hi]
  rw [hgg, hgS, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hE : Real.exp (-D₀) = Real.exp (2 * Fintype.card ι * t) *
      Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω z c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rcases hN0.lt_or_eq with hpos | h0
  · have h2 : N * N ≤ (C * Real.exp (-D₀) * layerScale L k Ω z * Φ) * N := by
      nlinarith [h1]
    have h3 := le_of_mul_le_mul_right h2 hpos
    rw [hE] at h3
    calc N ≤ C * (Real.exp (2 * Fintype.card ι * t) *
          Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω z c))) * layerScale L k Ω z * Φ := h3
      _ = _ := by ring
  · rw [← h0]
    positivity
/-- **The row-to-cell mass at a vector with weighted pairings** (the cell sum of the pointwise
endpoints at a derivative source): if `V` obeys the row-to-cell bound with constant `v` at rate
`μ ≤ t`, a vector `u` on the bonds has `|⟨g, u⟩| ≤ C e^{-D₀} ‖S g‖ Φ` for every `g` with
`t · dist(·, C_c) ≥ D₀` on its support (`C_c` the cell of the corner `c`) and
`Φ ≤ Φ₀ ℓ(c)^{d/2}`, then, under `(d/2) θ ≤ μ/4` (`θ = log L / (ϱ - 1)`) and the counting
condition at `μ/2`, `ℓ(x) ‖(V u)(x, ν)‖ ≤ C e^{2 d t} v κ_{μ/2} L^{d/2} e^{-(μ/4) D(r(x), c)} Φ₀`
(`sqrt_sum_norm_sq_cell_le_of_star_dotProduct_le` on every cell, the chain of two exponentials,
and `ℓ(c) ≤ L e^{θ D(r(x), c)} ℓ(x)`). -/
theorem mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {t C Φ Φ₀ : ℝ} (hC : 0 ≤ C) (hΦ : 0 ≤ Φ) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    {u : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    (hu : ∀ (D₀ : ℝ) (g : BondOn univ κ → ℂ),
      (∀ i, g i ≠ 0 →
        D₀ ≤ t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) i.1.1.1) →
      ‖star g ⬝ᵥ u‖ ≤
        C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * Φ))
    (hΦ₀ : Φ ≤ Φ₀ * √(layerScale L k Ω c ^ Fintype.card ι))
    {V : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {v μ : ℝ} (hv : 0 ≤ v)
    (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          V * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hθ : (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1))
    (x : ι → ZMod n) (ν : ι) :
    layerScale L k Ω x *
        ‖euclideanField (V *ᵥ fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      C * Real.exp (2 * Fintype.card ι * t) * v * layerSumConst (Fintype.card ι) L (μ / 2) *
        √((L : ℝ) ^ Fintype.card ι) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) * Φ₀ := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have ht : 0 ≤ t := hμ.le.trans hμt
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hL0
  have hΦ₀0 : 0 ≤ Φ₀ := by
    have h := hΦ.trans hΦ₀
    have hs : 0 < √(layerScale L k Ω c ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos (hℓ c) _)
    exact nonneg_of_mul_nonneg_left h hs
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x with hy
  set T := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c with hT
  set θ := Real.log L / (ϱ - 1) with hθdef
  set ut : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩ with hut
  set w : ((ι → ZMod n) × ι) × κ → ℂ :=
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℂ))⁻¹) *ᵥ ut with hw
  set A := C * Real.exp (2 * Fintype.card ι * t) with hA
  have hA0 : 0 ≤ A := by positivity
  have hSw : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *ᵥ w =
      ut := by
    rw [hw, mulVec_mulVec, diagonal_mul_diagonal]
    convert one_mulVec ut
    rw [← diagonal_one]
    congr 1
    funext b
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hℓ b.1.1).ne')
  have hrow := hV w x ν
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hSw,
    euclideanField_diagonal_mulVec (fun p : (ι → ZMod n) × ι ↦ layerScale L k Ω p.1), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (hℓ x).le] at hrow
  have hD0 : ∀ p q, 0 ≤ D p q := fun p q ↦ layerDist_nonneg hL0' p q
  have hDt : ∀ p q r, D p r ≤ D p q + D q r := fun p q r ↦
    layerDist_triangle torus_connected hL0' p q r
  -- the cells of `w = S⁻¹ u`
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
    layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  have hNwle : ∀ z, Nw z ≤ A * Real.exp (-(t * D z c)) * Φ := fun z ↦ by
    have hcell := sqrt_sum_norm_sq_cell_le_of_star_dotProduct_le hgeom ht hC hΦ hc hu z
    have heq : ∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
        ‖w b‖ ^ 2 = (layerScale L k Ω z)⁻¹ ^ 2 *
          ∑ i ∈ univ.filter (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            layerCorner L k Ω i.1.1.1 = z), ‖u i‖ ^ 2 := by
      rw [mul_sum, sum_filter, sum_filter]
      refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
        (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))) _ _ fun i ↦ ?_).symm
      change _ = if layerCorner L k Ω i.1.1.1 = z then ‖w i.1‖ ^ 2 else 0
      split_ifs with h
      · rw [hw, mulVec_diagonal, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hℓ _).le, ← layerScale_layerCorner hgeom i.1.1.1, h, mul_pow]
      · rfl
    rw [hNw]
    dsimp only
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 (hℓ z).le)]
    calc (layerScale L k Ω z)⁻¹ * √(∑ i ∈ univ.filter (fun i : BondOn (univ : Finset
          (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1 = z), ‖u i‖ ^ 2)
        ≤ (layerScale L k Ω z)⁻¹ * (A * Real.exp (-(t * D z c)) * layerScale L k Ω z * Φ) :=
          mul_le_mul_of_nonneg_left hcell (inv_nonneg.2 (hℓ z).le)
      _ = _ := by
        have := (hℓ z).ne'
        field_simp
  have hNw0 : ∀ z, z ∉ T → Nw z = 0 := fun z hz ↦ by
    have : ∀ b : ((ι → ZMod n) × ι) × κ, layerCorner L k Ω b.1.1 ≠ z := fun b h ↦
      hz (mem_filter.2 ⟨mem_univ _, h ▸ layerCorner_layerCorner hL0 hgeom.nested hgeom.block _⟩)
    simp only [hNw, filter_false_of_mem fun b _ ↦ this b, sum_empty, Real.sqrt_zero]
  -- the sum over the cells
  have hκ : ∑ z ∈ T, Real.exp (-(μ / 2 * D y z)) ≤ layerSumConst (Fintype.card ι) L (μ / 2) :=
    sum_exp_neg_layerDist_corner_le hgeom hϱ hsep (half_pos hμ) le_rfl
      (by rw [show μ / 2 / 2 = μ / 4 by ring]; exact hcond) y
  have hsum : ∑ z, Real.exp (-(μ * D y z)) * Nw z ≤
      A * Φ * (layerSumConst (Fintype.card ι) L (μ / 2) * Real.exp (-(μ / 2 * D y c))) := by
    rw [← sum_filter_of_ne (p := fun z ↦ layerCorner L k Ω z = z) fun z _ h ↦ by
      by_contra hz
      exact h (by rw [hNw0 z (by simpa [hT] using hz), mul_zero])]
    calc ∑ z ∈ T, Real.exp (-(μ * D y z)) * Nw z
        ≤ ∑ z ∈ T, A * Φ * (Real.exp (-(μ * D y z)) * Real.exp (-(t * D z c))) :=
          sum_le_sum fun z _ ↦ by
            nlinarith [mul_le_mul_of_nonneg_left (hNwle z) (Real.exp_pos (-(μ * D y z))).le]
      _ = A * Φ * ∑ z ∈ T, Real.exp (-(μ * D y z)) * Real.exp (-(t * D z c)) := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_exp_neg_mul_exp_neg_le hD0 hDt T hμ.le le_rfl hμt y c hκ) (by positivity)
  -- the ratio of the scales
  have hratio : √(layerScale L k Ω c ^ Fintype.card ι) ≤
      √((L : ℝ) ^ Fintype.card ι) * Real.exp ((Fintype.card ι : ℝ) / 2 * (θ * D y c)) *
        √(layerScale L k Ω x ^ Fintype.card ι) := by
    have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep y c
    rw [layerScale_layerCorner hgeom x] at h
    have h' : layerScale L k Ω c ≤ (L * Real.exp (θ * D y c)) * layerScale L k Ω x := by
      calc _ ≤ _ := h
        _ = _ := by ring
    calc √(layerScale L k Ω c ^ Fintype.card ι)
        ≤ √(((L * Real.exp (θ * D y c)) * layerScale L k Ω x) ^ Fintype.card ι) :=
          Real.sqrt_le_sqrt (pow_le_pow_left₀ (hℓ c).le h' _)
      _ = _ := by
          rw [mul_pow, Real.sqrt_mul (pow_nonneg (by positivity) _), sqrt_mul_exp_pow hL0']
  -- assembly
  have hκ0 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hQ : 0 < √(layerScale L k Ω x ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos (hℓ x) _)
  have hexp : Real.exp ((Fintype.card ι : ℝ) / 2 * (θ * D y c)) *
      Real.exp (-(μ / 2 * D y c)) ≤ Real.exp (-(μ / 4 * D y c)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hθ (hD0 y c), hD0 y c]
  have hrow' : layerScale L k Ω x * ‖euclideanField (V *ᵥ ut) (x, ν)‖ ≤
      v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * D y z)) * Nw z := hrow
  calc layerScale L k Ω x * ‖euclideanField (V *ᵥ ut) (x, ν)‖
      ≤ v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * (A * Φ *
        (layerSumConst (Fintype.card ι) L (μ / 2) * Real.exp (-(μ / 2 * D y c)))) :=
        hrow'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ ≤ v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * (A * (Φ₀ *
        (√((L : ℝ) ^ Fintype.card ι) * Real.exp ((Fintype.card ι : ℝ) / 2 * (θ * D y c)) *
          √(layerScale L k Ω x ^ Fintype.card ι))) *
        (layerSumConst (Fintype.card ι) L (μ / 2) * Real.exp (-(μ / 2 * D y c)))) := by
        gcongr
        exact hΦ₀.trans (mul_le_mul_of_nonneg_left hratio hΦ₀0)
    _ = A * v * layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ Fintype.card ι) *
        (Real.exp ((Fintype.card ι : ℝ) / 2 * (θ * D y c)) * Real.exp (-(μ / 2 * D y c))) *
        Φ₀ := by
        field_simp
    _ ≤ _ := by
        gcongr
omit [DecidableEq κ] in
/-- **The norm of a two-index source on one cell**: if `J` (an output direction and a bond) is
supported on the bonds based in the cell of a corner `c` and every colour vector
`J(ν, (x, μ), ·)` has norm at most `H`, then `‖J‖ ≤ d ℓ(c)^{d/2} H`
(`sqrt_sum_norm_sq_le_of_layerCorner_eq` on each output direction). -/
theorem sqrt_sum_norm_sq_two_index_le_of_cell [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hJ : ∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) {H : ℝ}
    (hH : ∀ ν p, ‖euclideanField (fun s ↦ J (ν, s)) p‖ ≤ H) :
    √(∑ r, ‖J r‖ ^ 2) ≤ Fintype.card ι * √(layerScale L k Ω c ^ Fintype.card ι) * H := by
  have hH0 : 0 ≤ H :=
    (norm_nonneg _).trans (hH (Classical.arbitrary ι) (0, Classical.arbitrary ι))
  have hℓc := layerScale_pos (n := n) (k := k) (Ω := Ω) hgeom.one_le c
  have h2 : ∀ ν, ∑ b, ‖J (ν, b)‖ ^ 2 ≤
      Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι * H ^ 2 := fun ν ↦ by
    have h1 := sqrt_sum_norm_sq_le_of_layerCorner_eq hgeom hc (J := fun b ↦ J (ν, b))
      (fun b hb ↦ hJ _ hb) hH0 (hH ν)
    calc ∑ b, ‖J (ν, b)‖ ^ 2 = √(∑ b, ‖J (ν, b)‖ ^ 2) ^ 2 :=
          (Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      _ ≤ (√(Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι) * H) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h3 : ∑ r, ‖J r‖ ^ 2 ≤
      (Fintype.card ι * H) ^ 2 * layerScale L k Ω c ^ Fintype.card ι := by
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun ν _ ↦ h2 ν).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  calc √(∑ r, ‖J r‖ ^ 2)
      ≤ √((Fintype.card ι * H) ^ 2 * layerScale L k Ω c ^ Fintype.card ι) :=
        Real.sqrt_le_sqrt h3
    _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
omit [DecidableEq κ] in
/-- **A scalar Green operator on a field of envelope `ℓ⁻¹`**: on a geometry separated by `ϱ > 1`,
if `G_s` maps every colour field on the cell of a corner `c'` with values of norm at most `M` to a
field of norm at most `c_p ℓ(x)² e^{-δ D(r(x), c')} M` at `x`, and
`ℓ(z) ‖F(z)‖ ≤ A e^{-r D(r(z), c)}`, then under `2 r + θ ≤ δ` (`θ = log L / (ϱ - 1)`) and the
counting condition at `r`,
`‖(G_s F)(x)‖ ≤ c_p L κ_r A ℓ(x) e^{-r D(r(x), c)}` (`norm_le_of_cells` at the field `ℓ F`;
`ℓ(r(x)) ≤ L e^{θ D(r(x), c')} ℓ(c')`). -/
theorem norm_euclideanField_mulVec_le_of_scale_mul_norm_le (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {Gs : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : 2 * r + Real.log L / (ϱ - 1) ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 * (ϱ - 1)) (c : ι → ZMod n)
    {F : (ι → ZMod n) × κ → ℂ} {A : ℝ}
    (hF : ∀ z, layerScale L k Ω z * ‖euclideanField F z‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) :
    ‖euclideanField (Gs *ᵥ F) x‖ ≤ c_p * L * layerSumConst (Fintype.card ι) L r * A *
      layerScale L k Ω x * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hL0
  have hℓx := hℓ x
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x with hy
  set θ := Real.log L / (ϱ - 1) with hθdef
  have hκ : ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c'),
      Real.exp (-((δ - θ - r) * D y c')) ≤ layerSumConst (Fintype.card ι) L r :=
    sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hr (by linarith) hcond y
  -- the scaled field and the map reading it back
  set Si := diagonal (fun p : (ι → ZMod n) × κ ↦ ((layerScale L k Ω p.1 : ℂ))⁻¹) with hSi
  let Ψ : ((ι → ZMod n) → EuclideanSpace ℂ κ) →+ EuclideanSpace ℂ κ := AddMonoidHom.mk'
    (fun g ↦ euclideanField (Gs *ᵥ (Si *ᵥ fun q ↦ g q.1 q.2)) x) (fun g h ↦ by
      rw [← euclideanField_add, ← mulVec_add, ← mulVec_add]
      rfl)
  have hSg : ∀ (g : (ι → ZMod n) → EuclideanSpace ℂ κ) (z : ι → ZMod n),
      euclideanField (Si *ᵥ fun q ↦ g q.1 q.2) z = ((layerScale L k Ω z : ℂ))⁻¹ • g z :=
    fun g z ↦ by
      ext i
      simp [hSi, euclideanField, mulVec_diagonal]
  have hK : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) → EuclideanSpace ℂ κ) (M : ℝ),
      (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) →
      ‖Ψ g‖ ≤ c_p * L * layerScale L k Ω x * Real.exp (-((δ - θ) * D y c')) * M := by
    intro c' hc' g M hg hgM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hgM 0)
    have hℓc := hℓ c'
    have hsupp : ∀ q : (ι → ZMod n) × κ, (Si *ᵥ fun q ↦ g q.1 q.2) q ≠ 0 →
        layerCorner L k Ω q.1 = c' := fun q hq ↦ hg q.1 fun h0 ↦ hq (by
          rw [hSi, mulVec_diagonal]
          simp [h0])
    have hbd : ∀ z, ‖euclideanField (Si *ᵥ fun q ↦ g q.1 q.2) z‖ ≤
        (layerScale L k Ω c')⁻¹ * M := fun z ↦ by
      rw [hSg g z, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hℓ z).le]
      by_cases hz : layerCorner L k Ω z = c'
      · rw [← layerScale_layerCorner hgeom z, hz]
        exact mul_le_mul_of_nonneg_left (hgM z) (inv_nonneg.2 hℓc.le)
      · have h0 : g z = 0 := by
          by_contra h
          exact hz (hg z h)
        rw [h0, norm_zero, mul_zero]
        positivity
    have hsc : layerScale L k Ω x ≤ L * layerScale L k Ω c' * Real.exp (θ * D y c') := by
      have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep c' y
      rw [layerScale_layerCorner hgeom x, layerDist_comm hL0' c' y] at h
      exact h
    have h1 : layerScale L k Ω x / layerScale L k Ω c' ≤ L * Real.exp (θ * D y c') := by
      rw [div_le_iff₀ hℓc]
      exact hsc.trans_eq (by ring)
    calc ‖Ψ g‖ = ‖euclideanField (Gs *ᵥ (Si *ᵥ fun q ↦ g q.1 q.2)) x‖ := rfl
      _ ≤ c_p * layerScale L k Ω x ^ 2 * Real.exp (-(δ * D y c')) *
          ((layerScale L k Ω c')⁻¹ * M) := hG c' hc' _ _ hsupp hbd x
      _ = c_p * layerScale L k Ω x * (layerScale L k Ω x / layerScale L k Ω c') *
          Real.exp (-(δ * D y c')) * M := by ring
      _ ≤ c_p * layerScale L k Ω x * (L * Real.exp (θ * D y c')) *
          Real.exp (-(δ * D y c')) * M := by gcongr
      _ = c_p * L * layerScale L k Ω x * Real.exp (-((δ - θ) * D y c')) * M := by
          rw [show -((δ - θ) * D y c') = θ * D y c' + -(δ * D y c') by ring, Real.exp_add]
          ring
  have hF' : ∀ z, ‖euclideanField (diagonal (fun p : (ι → ZMod n) × κ ↦
      (layerScale L k Ω p.1 : ℂ)) *ᵥ F) z‖ ≤ A * Real.exp (-(r * D (layerCorner L k Ω z) c)) :=
    fun z ↦ by
      rw [euclideanField_diagonal_mulVec (fun z : ι → ZMod n ↦ layerScale L k Ω z), norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (hℓ z).le]
      exact hF z
  have hΨ : Ψ (fun z ↦ euclideanField (diagonal (fun p : (ι → ZMod n) × κ ↦
      (layerScale L k Ω p.1 : ℂ)) *ᵥ F) z) = euclideanField (Gs *ᵥ F) x := by
    have hDD : Si *ᵥ (diagonal (fun p : (ι → ZMod n) × κ ↦ (layerScale L k Ω p.1 : ℂ)) *ᵥ F) =
        F := by
      rw [hSi, mulVec_mulVec, diagonal_mul_diagonal]
      convert one_mulVec F
      rw [← diagonal_one]
      congr 1
      funext p
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hℓ p.1).ne')
    change euclideanField (Gs *ᵥ (Si *ᵥ (diagonal (fun p : (ι → ZMod n) × κ ↦
      (layerScale L k Ω p.1 : ℂ)) *ᵥ F))) x = _
    rw [hDD]
  have h := norm_le_of_cells hgeom Ψ hℓx.le (mul_nonneg hcp hL0') (y := y) hK hr.le le_rfl hκ c
    hF'
  rw [hΨ] at h
  exact h.trans_eq (by ring)
omit [DecidableEq κ] in
/-- **The bootstrap for the pointwise value at weight one** (the value endpoint of `G ∇*` at a
background): if every component of `u` is `u_ν = R_ν + G_s (F - K u)_ν` with
`‖R(z, ν)‖ ≤ B ℓ(z) e^{-r D(r(z), c)}`, `ℓ(z) ‖F(z, ν)‖ ≤ A e^{-r D(r(z), c)}`, `G_s` with the
pointwise value bound at `(c_p, δ)` on sources on one cell, `K` mapping every `u` with
`‖u(z, μ)‖ ≤ N ℓ(z) e^{-r D(r(z), c)}` to `ℓ(z) ‖(K u)(z, ν)‖ ≤ c_K N e^{-r D(r(z), c)}`, and
`c_p L κ_r c_K ≤ 1/2` (`2 r + θ ≤ δ`, `θ = log L / (ϱ - 1)`, the counting condition at `r`), then
`‖u(x, ν)‖ ≤ 2 (B + c_p L κ_r A) ℓ(x) e^{-r D(r(x), c)}`
(`norm_euclideanField_mulVec_le_of_scale_mul_norm_le`, `le_two_mul_of_forall_le_add_mul`). -/
theorem norm_euclideanField_le_of_eq_add_componentwise_sub (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {Gs : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : 2 * r + Real.log L / (ϱ - 1) ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 * (ϱ - 1)) {c : ι → ZMod n}
    {K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {c_K : ℝ} (hcK : 0 ≤ c_K)
    {u : ((ι → ZMod n) × ι) × κ → ℂ}
    (hK : ∀ N : ℝ, 0 ≤ N → (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ν, layerScale L k Ω z * ‖euclideanField (K *ᵥ u) (z, ν)‖ ≤
        c_K * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hsmall : c_p * L * layerSumConst (Fintype.card ι) L r * c_K ≤ 1 / 2)
    {R : ((ι → ZMod n) × ι) × κ → ℂ} {B : ℝ}
    (hR : ∀ z ν, ‖euclideanField R (z, ν)‖ ≤ B * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    {F : ((ι → ZMod n) × ι) × κ → ℂ} {A : ℝ}
    (hF : ∀ z ν, layerScale L k Ω z * ‖euclideanField F (z, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hu : ∀ ν, (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν), s.2)) =
      (fun s ↦ R ((s.1, ν), s.2)) + Gs *ᵥ fun s ↦ (F - K *ᵥ u) ((s.1, ν), s.2))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField u (x, ν)‖ ≤ 2 * (B + c_p * L * layerSumConst (Fintype.card ι) L r * A) *
      layerScale L k Ω x * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hL0
  have hκ0 := layerSumConst_nonneg (Fintype.card ι) L r
  have hB0 : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hR x ν)
    rw [mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h (mul_pos (hℓ x) (Real.exp_pos _))
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((mul_nonneg (hℓ x).le (norm_nonneg _)).trans (hF x ν)) (Real.exp_pos _)
  -- the forcing of the scalar equation decays when `u` does
  have hW : ∀ N : ℝ, 0 ≤ N → (∀ p : (ι → ZMod n) × ι, ‖euclideanField u p‖ ≤
      N * (layerScale L k Ω p.1 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω p.1) c)))) →
      ∀ ν' z, layerScale L k Ω z *
        ‖euclideanField (fun s : (ι → ZMod n) × κ ↦ (F - K *ᵥ u) ((s.1, ν'), s.2)) z‖ ≤
        (A + c_K * N) * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro N hN hle ν' z
    change layerScale L k Ω z * ‖euclideanField (F - K *ᵥ u) (z, ν')‖ ≤ _
    rw [euclideanField_sub, add_mul]
    calc layerScale L k Ω z * ‖euclideanField F (z, ν') - euclideanField (K *ᵥ u) (z, ν')‖
        ≤ layerScale L k Ω z * (‖euclideanField F (z, ν')‖ +
            ‖euclideanField (K *ᵥ u) (z, ν')‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hℓ z).le
      _ = layerScale L k Ω z * ‖euclideanField F (z, ν')‖ +
            layerScale L k Ω z * ‖euclideanField (K *ᵥ u) (z, ν')‖ := mul_add _ _ _
      _ ≤ _ := add_le_add (hF z ν')
          (hK N hN (fun z' μ ↦ (hle (z', μ)).trans_eq (mul_assoc _ _ _).symm) z ν')
  -- one step of the bootstrap
  have hval : ∀ N : ℝ, 0 ≤ N → (∀ p : (ι → ZMod n) × ι, ‖euclideanField u p‖ ≤
      N * (layerScale L k Ω p.1 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω p.1) c)))) →
      ∀ p : (ι → ZMod n) × ι, ‖euclideanField u p‖ ≤
        (B + c_p * L * layerSumConst (Fintype.card ι) L r * A +
          c_p * L * layerSumConst (Fintype.card ι) L r * c_K * N) *
        (layerScale L k Ω p.1 *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω p.1) c))) := by
    intro N hN hle p
    obtain ⟨z, ν'⟩ := p
    have hGF := norm_euclideanField_mulVec_le_of_scale_mul_norm_le hgeom hϱ hsep hcp hG hr hrδ
      hcond c (F := fun s : (ι → ZMod n) × κ ↦ (F - K *ᵥ u) ((s.1, ν'), s.2))
      (hW N hN hle ν') z
    have hup : euclideanField u (z, ν') = euclideanField R (z, ν') +
        euclideanField (Gs *ᵥ fun s ↦ (F - K *ᵥ u) ((s.1, ν'), s.2)) z :=
      congrArg (fun v ↦ euclideanField v z) (hu ν')
    rw [hup]
    calc ‖euclideanField R (z, ν') +
          euclideanField (Gs *ᵥ fun s ↦ (F - K *ᵥ u) ((s.1, ν'), s.2)) z‖
        ≤ ‖euclideanField R (z, ν')‖ +
          ‖euclideanField (Gs *ᵥ fun s ↦ (F - K *ᵥ u) ((s.1, ν'), s.2)) z‖ := norm_add_le _ _
      _ ≤ B * layerScale L k Ω z *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) +
          c_p * L * layerSumConst (Fintype.card ι) L r * (A + c_K * N) * layerScale L k Ω z *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) :=
          add_le_add (hR z ν') hGF
      _ = _ := by ring
  -- the bootstrap
  have hb := le_two_mul_of_forall_le_add_mul (a := fun p ↦ ‖euclideanField u p‖)
    (w := fun p : (ι → ZMod n) × ι ↦ layerScale L k Ω p.1 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω p.1) c)))
    (fun p ↦ mul_pos (hℓ p.1) (Real.exp_pos _)) (by positivity) (by positivity) hsmall
    (fun N hN hle ↦ hval N hN hle) (x, ν)
  exact hb.trans_eq (by ring)
open scoped Matrix.Norms.L2Operator in
/-- **The value endpoint of `T⁻¹ ∇_U*` at weight one, with the local part of the mass absorbed in
the bootstrap** (REDUCTION at one geometry, premises named: the lower bound and block Schur
premises of `norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le`, `T` Hermitian, the
row-to-cell bound of `S (M - M_loc - M_s ⊗ 1) S`, the decay of the local part `M_loc` at weight one,
and the pointwise value and rough-divergence bounds of a left inverse `G_s` of `Dᴴ D + M_s`): for
`T = Δ₁(U) + M` read on `BondOn univ κ` and invertible, a two-index source `J` on the bonds based
in the cell of a corner `c` with colour vectors of norm at most `H`, and
`u = T⁻¹ Xᴴ J` read on every bond (`X` the componentwise covariant difference),
`‖u(x, ν)‖ ≤ 2 (B_s H + c_p L κ_{μ/4} F_E) ℓ(x) e^{-(μ/4) D(r(x), c)}`,
`F_E = C_E e^{2 d t} v κ_{μ/2} L^{d/2} d H`, `C_E = 2 b_t / √γ` the constant of the weighted pairing
bound: the pairing bound and `‖J‖ ≤ d ℓ(c)^{d/2} H` give the averaged part
(`mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le`), the component equation
`u_ν = G_s Dᴴ J_ν + G_s (-(M - M_loc - M_s ⊗ 1) u - (𝒦 + M_loc) u)_ν`, the curvature at weight
one (`mul_norm_euclideanField_curvature_mulVec_le_of_decay_one`) and the bootstrap
(`norm_euclideanField_le_of_eq_add_componentwise_sub`). -/
theorem norm_euclideanField_inv_oneFormLaplacian_add_conjTranspose_le_local [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M Mloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).det)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    {νM m₀ : ℝ} (hνM : 0 < νM)
    (hM : (blockSchurNorm (expWeight νM (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ νM / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * νM) * (2 * Fintype.card ι + 2 / νM)) * m₀ ≤ γ / 4)
    (hHerm : (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).IsHermitian)
    {Ms Gs : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hGs : Gs * ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) = 1) {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {v μ : ℝ} (hv : 0 ≤ v) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (M - Mloc - of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {c_loc : ℝ} (hcloc : 0 ≤ c_loc)
    (hloc : ∀ (c' : ι → ZMod n) (N : ℝ), 0 ≤ N → ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      (∀ z μ', ‖euclideanField w (z, μ')‖ ≤ N * layerScale L k Ω z *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c'))) →
      ∀ z ν', layerScale L k Ω z * ‖euclideanField (Mloc *ᵥ w) (z, ν')‖ ≤
        c_loc * N * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c')))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {B_s δ_s : ℝ} (hBs : 0 ≤ B_s)
    (hGd : ∀ (J' : ((ι → ZMod n) × ι) × κ → ℂ) (H' : ℝ), 0 ≤ H' →
      (∀ b, J' b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J' b‖ ≤ H') →
      ∀ z, ‖euclideanField (Gs *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J')) z‖ ≤ B_s * layerScale L k Ω z *
        Real.exp (-(δ_s * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * H')
    (hδs : μ / 4 ≤ δ_s)
    (hθ : (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hδ : 2 * (μ / 4) + Real.log L / (ϱ - 1) ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1))
    (hsmall : c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) + c_loc) ≤
        1 / 2)
    {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ} (hJ : ∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c)
    {H : ℝ} (hJH : ∀ ν p, ‖euclideanField (fun s ↦ J (ν, s)) p‖ ≤ H) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (fun b ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
          J)) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      2 * (B_s * H + c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
        (2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
            √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
          Real.exp (2 * Fintype.card ι * t) * v * layerSumConst (Fintype.card ι) L (μ / 2) *
          √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H))) *
        layerScale L k Ω x *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hL0
  have hH0 : 0 ≤ H :=
    (norm_nonneg _).trans (hJH (Classical.arbitrary ι) (0, Classical.arbitrary ι))
  set Tf := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M
    with hTf
  set Ts := Matrix.submatrix Tf
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) with hTs
  set fX : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
      if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
      id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J
    with hfX
  set u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ (Ts⁻¹ *ᵥ fX) ⟨b, Or.inl (mem_univ _)⟩ with hu
  set jt : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ fX ⟨b, Or.inl (mem_univ _)⟩ with hjt
  set Mc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0 with hMc
  set Δc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.2 = b'.1.2 then
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0 with hΔc
  set Kc := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ - Δc
    with hKc
  set R : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦
    (Gs *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ fun r ↦ J (b.1.2, r))) (b.1.1, b.2) with hR
  -- `T u = Xᴴ J` on all bonds
  have hTu : Tf *ᵥ u = jt := by
    funext b
    have h1 : (Ts *ᵥ (Ts⁻¹ *ᵥ fX)) ⟨b, Or.inl (mem_univ _)⟩ = fX ⟨b, Or.inl (mem_univ _)⟩ := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
    rw [hjt]
    dsimp only
    rw [← h1]
    simp only [mulVec, dotProduct, hu, hTs, submatrix_apply]
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm _ _ fun _ ↦ rfl)
  -- reading one component through a componentwise matrix
  have hcomp : ∀ (A : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
      (w : ((ι → ZMod n) × ι) × κ → ℂ) (ν' : ι) (s : (ι → ZMod n) × κ),
      ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        A (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ w) ((s.1, ν'), s.2) =
        (A *ᵥ fun r ↦ w ((r.1, ν'), r.2)) s := fun A w ν' s ↦ by
    rw [← sum_ite_component_mul]
    simp only [mulVec, dotProduct, of_apply]
    refine sum_congr rfl fun b' _ ↦ ?_
    simp only [@eq_comm _ ν']
  -- the component equation `u_ν = G_s Dᴴ J_ν + G_s (F - (𝒦 + M_loc) u)_ν`
  have hsplit : (Δc + Mc) *ᵥ u =
      jt + (-((M - Mloc - Mc) *ᵥ u) - (Kc + Mloc) *ᵥ u) := by
    rw [← hTu, ← neg_mulVec, ← sub_mulVec, ← add_mulVec]
    congr 1
    rw [hTf, hKc]
    abel
  have hres : ∀ ν', (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν'), s.2)) =
      (fun s ↦ R ((s.1, ν'), s.2)) +
        Gs *ᵥ fun s ↦ (-((M - Mloc - Mc) *ᵥ u) - (Kc + Mloc) *ᵥ u) ((s.1, ν'), s.2) := by
    intro ν'
    have h2 : (fun s : (ι → ZMod n) × κ ↦ ((Δc + Mc) *ᵥ u) ((s.1, ν'), s.2)) =
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ u ((s.1, ν'), s.2) := by
      funext s
      rw [add_mulVec, Pi.add_apply, hΔc, hMc, hcomp, hcomp, add_mulVec, Pi.add_apply]
    have hj : (fun s : (ι → ZMod n) × κ ↦ jt ((s.1, ν'), s.2)) =
        (torusDiffMatrix U)ᴴ *ᵥ fun r ↦ J (ν', r) := funext fun s ↦
      congrArg (fun w : 𝔼 ↦ w s.2) (euclideanField_conjTranspose_componentwise_mulVec_apply U J
        s.1 ν')
    have h3 : (fun s : (ι → ZMod n) × κ ↦ ((Δc + Mc) *ᵥ u) ((s.1, ν'), s.2)) =
        (torusDiffMatrix U)ᴴ *ᵥ (fun r ↦ J (ν', r)) +
          fun s ↦ (-((M - Mloc - Mc) *ᵥ u) - (Kc + Mloc) *ᵥ u) ((s.1, ν'), s.2) := by
      rw [hsplit, ← hj]
      rfl
    calc (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν'), s.2))
        = Gs *ᵥ (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ
            fun s ↦ u ((s.1, ν'), s.2)) := by
          rw [mulVec_mulVec, hGs, one_mulVec]
      _ = Gs *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ (fun r ↦ J (ν', r)) +
            fun s ↦ (-((M - Mloc - Mc) *ᵥ u) - (Kc + Mloc) *ᵥ u) ((s.1, ν'), s.2)) := by
          rw [← h2, h3]
      _ = _ := by
          rw [mulVec_add]
  -- the rough-divergence part
  have hRb : ∀ z ν', ‖euclideanField R (z, ν')‖ ≤ B_s * H * layerScale L k Ω z *
      Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν'
    have h := hGd (fun b ↦ J (ν', b)) H hH0 (fun b hb ↦ hJ _ hb) (hJH ν') z
    have he : Real.exp (-(δ_s * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) ≤
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδs
        (layerDist_nonneg hL0' _ _)))
    have hℓz := hℓ z
    calc ‖euclideanField R (z, ν')‖
        = ‖euclideanField (Gs *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ fun b ↦ J (ν', b))) z‖ := rfl
      _ ≤ B_s * layerScale L k Ω z *
          Real.exp (-(δ_s * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * H := h
      _ ≤ B_s * layerScale L k Ω z *
          Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * H := by
          gcongr
      _ = _ := by ring
  -- the averaged part at the energy-weighted field
  have hCE : 0 ≤ 2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
      √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ := by positivity
  have hpair : ∀ (D₀ : ℝ) (g : BondOn univ κ → ℂ),
      (∀ i, g i ≠ 0 →
        D₀ ≤ t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) i.1.1.1) →
      ‖star g ⬝ᵥ (Ts⁻¹ *ᵥ fX)‖ ≤
        2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) :=
    fun D₀ g hg ↦ norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le hB hγ hgeom hadj
      hκ₀ hU hνM hM ht ht1 htν hbud hHerm (cellSites_nonempty hc)
      (fun r hr ↦ by unfold cellSites; exact mem_filter.2 ⟨mem_univ _, hJ r hr⟩) hg
  have hΦ₀ : √(∑ r, ‖J r‖ ^ 2) ≤
      (Fintype.card ι * H) * √(layerScale L k Ω c ^ Fintype.card ι) :=
    (sqrt_sum_norm_sq_two_index_le_of_cell hgeom hc hJ hJH).trans_eq (by ring)
  have hc' : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hFb : ∀ z ν', layerScale L k Ω z *
      ‖euclideanField (-((M - Mloc - Mc) *ᵥ u)) (z, ν')‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
        Real.exp (2 * Fintype.card ι * t) * v * layerSumConst (Fintype.card ι) L (μ / 2) *
        √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν'
    have hneg : euclideanField (-((M - Mloc - Mc) *ᵥ u)) (z, ν') =
        -euclideanField ((M - Mloc - Mc) *ᵥ u) (z, ν') := rfl
    rw [hneg, norm_neg]
    exact (mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le hgeom hϱ hsep hCE
      (Real.sqrt_nonneg _) hc hpair hΦ₀ hv hμ hμt hV hθ hc' z ν').trans_eq (by ring)
  -- the small terms at weight one
  have hK : ∀ N : ℝ, 0 ≤ N → (∀ z μ', ‖euclideanField u (z, μ')‖ ≤ N * layerScale L k Ω z *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ν', layerScale L k Ω z * ‖euclideanField ((Kc + Mloc) *ᵥ u) (z, ν')‖ ≤
        (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          c_loc) * N *
          Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro N hN hle z ν'
    rw [add_mulVec, euclideanField_add]
    calc layerScale L k Ω z * ‖euclideanField (Kc *ᵥ u) (z, ν') +
          euclideanField (Mloc *ᵥ u) (z, ν')‖
        ≤ layerScale L k Ω z * ‖euclideanField (Kc *ᵥ u) (z, ν')‖ +
          layerScale L k Ω z * ‖euclideanField (Mloc *ᵥ u) (z, ν')‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hℓ z).le
      _ ≤ Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) * N *
            Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) +
          c_loc * N *
            Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) :=
          add_le_add (mul_norm_euclideanField_curvature_mulVec_le_of_decay_one hgeom hadj hκ₀ hU
            (by positivity) hN hle z ν') (hloc c N hN u hle z ν')
      _ = _ := by ring
  exact norm_euclideanField_le_of_eq_add_componentwise_sub hgeom hϱ hsep hcp hG
    (by positivity : 0 < μ / 4) hδ hcond (by positivity) hK hsmall hRb hFb hres x ν

omit [DecidableEq κ] in
/-- **A local part of the mass at weight one** (the form of
`norm_euclideanField_mulVec_le_of_decay_of_local` for fields of weight one; the witness of the
premise on `M_loc` of `norm_euclideanField_inv_oneFormLaplacian_add_conjTranspose_le_local`): if
the entries of `M_loc` vanish between bonds whose corners are at layer distance more than `R`, every
row has `∑_{b'} ‖M_loc(b, b')‖ ℓ(b')² ≤ e`, and the domains are separated with `ϱ > 1`, then a field
with `‖w(z, μ)‖ ≤ N ℓ(z) e^{-r D(r(z), c)}` (`r ≥ 0`) is mapped to one with
`ℓ(z) ‖(M_loc w)(z, ν)‖ ≤ |κ| e L e^{θ R} e^{r R} N e^{-r D(r(z), c)}`, `θ = log L / (ϱ - 1)`: at
every nonzero entry `ℓ(z) ≤ L ℓ(b') e^{θ R}` (`layerScale_le_mul_exp_layerDist` between the
corners) and the decay moves by at most `e^{r R}`. -/
theorem mul_norm_euclideanField_mulVec_le_of_decay_one_of_local
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {Mloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {R e : ℝ}
    (hsupp : ∀ b b', Mloc b b' ≠ 0 →
      layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ R)
    (hrow : ∀ b, ∑ b', ‖Mloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {N : ℝ} (hN : 0 ≤ N)
    {w : ((ι → ZMod n) × ι) × κ → ℂ}
    (hw : ∀ z μ, ‖euclideanField w (z, μ)‖ ≤ N * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (z : ι → ZMod n) (ν : ι) :
    layerScale L k Ω z * ‖euclideanField (Mloc *ᵥ w) (z, ν)‖ ≤
      Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * R) * Real.exp (r * R) * N *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hgeom.one_le
  have hθ : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg (Real.log_nonneg hL1) (by linarith)
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  have hDt : ∀ p q s, D p s ≤ D p q + D q s := fun p q s ↦
    layerDist_triangle torus_connected hL0' p q s
  have hX : 0 ≤ (L : ℝ) * Real.exp (Real.log L / (ϱ - 1) * R) * (Real.exp (r * R) * N *
      Real.exp (-(r * D (layerCorner L k Ω z) c))) :=
    mul_nonneg (mul_nonneg hL0' (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le hN) (Real.exp_pos _).le)
  have hentry : ∀ i : κ, layerScale L k Ω z * ‖(Mloc *ᵥ w) ((z, ν), i)‖ ≤
      e * ((L : ℝ) * Real.exp (Real.log L / (ϱ - 1) * R) * (Real.exp (r * R) * N *
        Real.exp (-(r * D (layerCorner L k Ω z) c)))) := by
    intro i
    have hterm : ∀ b', layerScale L k Ω z * ‖Mloc ((z, ν), i) b' * w b'‖ ≤
        ‖Mloc ((z, ν), i) b'‖ * layerScale L k Ω b'.1.1 ^ 2 *
          ((L : ℝ) * Real.exp (Real.log L / (ϱ - 1) * R) * (Real.exp (r * R) * N *
            Real.exp (-(r * D (layerCorner L k Ω z) c)))) := by
      intro b'
      rw [norm_mul]
      by_cases h0 : Mloc ((z, ν), i) b' = 0
      · simp [h0]
      have hd : D (layerCorner L k Ω z) (layerCorner L k Ω b'.1.1) ≤ R := hsupp ((z, ν), i) b' h0
      have hwb : ‖w b'‖ ≤ N * layerScale L k Ω b'.1.1 *
          Real.exp (-(r * D (layerCorner L k Ω b'.1.1) c)) :=
        (PiLp.norm_apply_le (euclideanField w b'.1) b'.2).trans (hw b'.1.1 b'.1.2)
      have hexp : Real.exp (-(r * D (layerCorner L k Ω b'.1.1) c)) ≤
          Real.exp (r * R) * Real.exp (-(r * D (layerCorner L k Ω z) c)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 := mul_le_mul_of_nonneg_left
          (hDt (layerCorner L k Ω z) (layerCorner L k Ω b'.1.1) c) hr
        have h2 := mul_le_mul_of_nonneg_left hd hr
        rw [mul_add] at h1
        linarith
      have hwb' : ‖w b'‖ ≤ N * layerScale L k Ω b'.1.1 *
          (Real.exp (r * R) * Real.exp (-(r * D (layerCorner L k Ω z) c))) :=
        hwb.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hN (hℓ _).le))
      have hsc : layerScale L k Ω z ≤
          L * layerScale L k Ω b'.1.1 * Real.exp (Real.log L / (ϱ - 1) * R) := by
        have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep
          (layerCorner L k Ω b'.1.1) (layerCorner L k Ω z)
        rw [layerScale_layerCorner hgeom z, layerScale_layerCorner hgeom b'.1.1,
          layerDist_comm hL0' (layerCorner L k Ω b'.1.1)] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd hθ))
          (mul_nonneg hL0' (hℓ _).le))
      calc layerScale L k Ω z * (‖Mloc ((z, ν), i) b'‖ * ‖w b'‖)
          ≤ (L * layerScale L k Ω b'.1.1 * Real.exp (Real.log L / (ϱ - 1) * R)) *
              (‖Mloc ((z, ν), i) b'‖ * (N * layerScale L k Ω b'.1.1 *
                (Real.exp (r * R) * Real.exp (-(r * D (layerCorner L k Ω z) c))))) :=
            mul_le_mul hsc (mul_le_mul_of_nonneg_left hwb' (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (mul_nonneg hL0' (hℓ _).le) (Real.exp_pos _).le)
        _ = _ := by ring
    calc layerScale L k Ω z * ‖(Mloc *ᵥ w) ((z, ν), i)‖ =
          layerScale L k Ω z * ‖∑ b', Mloc ((z, ν), i) b' * w b'‖ := rfl
      _ ≤ layerScale L k Ω z * ∑ b', ‖Mloc ((z, ν), i) b' * w b'‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hℓ z).le
      _ = ∑ b', layerScale L k Ω z * ‖Mloc ((z, ν), i) b' * w b'‖ := by rw [mul_sum]
      _ ≤ ∑ b', ‖Mloc ((z, ν), i) b'‖ * layerScale L k Ω b'.1.1 ^ 2 *
            ((L : ℝ) * Real.exp (Real.log L / (ϱ - 1) * R) * (Real.exp (r * R) * N *
              Real.exp (-(r * D (layerCorner L k Ω z) c)))) :=
          sum_le_sum fun b' _ ↦ hterm b'
      _ = (∑ b', ‖Mloc ((z, ν), i) b'‖ * layerScale L k Ω b'.1.1 ^ 2) *
            ((L : ℝ) * Real.exp (Real.log L / (ϱ - 1) * R) * (Real.exp (r * R) * N *
              Real.exp (-(r * D (layerCorner L k Ω z) c)))) := by
          rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow ((z, ν), i)) hX
  calc layerScale L k Ω z * ‖euclideanField (Mloc *ᵥ w) (z, ν)‖ ≤
        layerScale L k Ω z * ∑ i, ‖(Mloc *ᵥ w) ((z, ν), i)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (hℓ z).le
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun i _ ↦ norm_nonneg _, ?_⟩
        exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    _ = ∑ i, layerScale L k Ω z * ‖(Mloc *ᵥ w) ((z, ν), i)‖ := by rw [mul_sum]
    _ ≤ ∑ _i : κ, e * ((L : ℝ) * Real.exp (Real.log L / (ϱ - 1) * R) * (Real.exp (r * R) * N *
          Real.exp (-(r * D (layerCorner L k Ω z) c)))) :=
        sum_le_sum fun i _ ↦ hentry i
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **The rough-divergence bound of `G_s Dᴴ` on the torus in the corner distance**: if the
extension by `0` of `A_S⁻¹ (D P_S)ᴴ J` at `S = univ`, `A = multiscaleOperatorW U Q W`, obeys
`‖u(x)‖ ≤ B ℓ(x) e^{-δ ρ_c(x)} H` at every site, `ρ_c` the layer distance to the cell of a corner
`c` and `δ ≥ 0` (the form of `norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell`), then
`‖(A⁻¹ Dᴴ J)(x)‖ ≤ B e^{2 d δ} ℓ(x) e^{-δ D(r(x), c)} H`: at `S = univ` the extension is
`A⁻¹ Dᴴ J` (`inv_submatrix_equiv` along `Equiv.subtypeUnivEquiv`), and
`ρ_c(x) ≥ D(r(x), c) - 2 d` (`sub_le_infLayerDist_cellSites`). -/
theorem norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_of_extend
    (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {W : (ι → ZMod n) → ℝ}
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {B δ H : ℝ} (hδ : 0 ≤ δ)
    {J : ((ι → ZMod n) × ι) × κ → ℂ}
    (h : ∀ x, ‖euclideanField (Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
      B * layerScale L k Ω x *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) * H)
    (x : ι → ZMod n) :
    ‖euclideanField ((multiscaleOperatorW U Q W)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J)) x‖ ≤
      B * Real.exp (2 * Fintype.card ι * δ) * layerScale L k Ω x *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) * H := by
  have hext : Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0 =
      (multiscaleOperatorW U Q W)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J) := by
    obtain ⟨e, he⟩ : ∃ e : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ≃
        (ι → ZMod n) × κ, ⇑e = Subtype.val :=
      ⟨Equiv.subtypeUnivEquiv fun x ↦ mem_univ x.1, rfl⟩
    have hw : ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J =
        ((torusDiffMatrix U)ᴴ *ᵥ J) ∘ e := by
      rw [he]
      rfl
    have hcomp : (((torusDiffMatrix U)ᴴ *ᵥ J) ∘ e) ∘ e.symm = (torusDiffMatrix U)ᴴ *ᵥ J := by
      funext q
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hw, ← he, inv_submatrix_equiv, submatrix_mulVec_equiv, hcomp]
    funext p
    have h1 := e.injective.extend_apply (((multiscaleOperatorW U Q W)⁻¹ *ᵥ
      ((torusDiffMatrix U)ᴴ *ᵥ J)) ∘ e) 0 (e.symm p)
    rw [e.apply_symm_apply] at h1
    rw [h1]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hx := h x
  rw [hext] at hx
  have hD := sub_le_infLayerDist_cellSites hgeom hc x
  have hexp : Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) ≤
      Real.exp (2 * Fintype.card ι * δ) *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 := mul_le_mul_of_nonneg_left hD hδ
    rw [mul_sub] at h2
    linarith
  have hBH : 0 ≤ B * layerScale L k Ω x * H := by
    have h0 := (norm_nonneg _).trans hx
    have h3 : B * layerScale L k Ω x *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) * H =
        B * layerScale L k Ω x * H *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) := by
      ring
    rw [h3] at h0
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h0
  calc ‖euclideanField ((multiscaleOperatorW U Q W)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J)) x‖
      ≤ B * layerScale L k Ω x * H *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) :=
        hx.trans_eq (by ring)
    _ ≤ B * layerScale L k Ω x * H * (Real.exp (2 * Fintype.card ι * δ) *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c))) :=
        mul_le_mul_of_nonneg_left hexp hBH
    _ = _ := by ring

/-- **The rough-divergence bound of `G_s Dᴴ` on the torus in the corner distance, with constants
chosen first**: for fixed `ι`, colours `κ`, `L`, couplings `0 ≤ a₀ ≤ a₁` and `γ > 0` there are
`B ≥ 0`, `δ > 0` and `ϱ₀` such that on every torus, for every depth, multiscale geometry separated
by `ϱ ≥ ϱ₀`, unitary field `U`, averaging `Q` of the cells with lower bound `γ` at `a₀`, cell
weights `cellWeight a₀ ≤ W ≤ cellWeight a₁`, corner `c` and bond field `J` read only on bonds whose
initial site lies in the cell of `c` with `‖J_b‖ ≤ H`, at every site `x`
`‖(A⁻¹ Dᴴ J)(x)‖ ≤ B ℓ(x) e^{-δ D(r(x), c)} H`, `A = multiscaleOperatorW U Q W`
(`exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell` at `S = univ` and
`norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_of_extend`; `B` is the constant of
the first times `e^{2 d δ}`). -/
theorem exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (L : ℕ)
    {a₀ a₁ γ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀₁ : a₀ ≤ a₁) (hγ : 0 < γ) :
    ∃ B δ ϱ₀ : ℝ, 0 ≤ B ∧ 0 < δ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ), IsCellAverage L k Ω U Q a₀ γ →
      ∀ W : (ι → ZMod n) → ℝ, (∀ c, cellWeight L k Ω a₀ c ≤ W c) →
        (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
      ∀ (J : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ x : ι → ZMod n,
        ‖euclideanField ((multiscaleOperatorW U Q W)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J)) x‖ ≤
          B * layerScale L k Ω x *
            Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * H := by
  obtain ⟨B, δ, ϱ₀, hB, hδ, h⟩ :=
    exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell ι κ L ha₀ ha₀₁ hγ
  refine ⟨B * Real.exp (2 * Fintype.card ι * δ), δ, ϱ₀, mul_nonneg hB (Real.exp_pos _).le, hδ,
    fun n _ k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ c hc J H hH hJc hJH x ↦ ?_⟩
  exact norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_of_extend hgeom hc hδ.le
    (fun x' ↦ h n k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ univ c (cellSites_nonempty hc) J H hH hJc
      hJH x') x

/-- **The actual scalar mass at weight one**: for a cell kernel of contractions and `a ≥ 0`, a
colour field with `‖v(z)‖ ≤ N ℓ(z) e^{-r D(r(z), c)}` at every site has
`ℓ(x) ‖(Qᴴ W_a Q v)(x)‖ ≤ a N e^{-r D(r(x), c)}`, `Q = cellKernelMatrix`, `W_a = cellWeight a`
(`norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le`: the mass reads only the cell of
`x`, whose `ℓ(x)^d` sites have the scale and the corner of `x`). -/
theorem mul_norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_one
    (hgeom : IsMultiscaleGeometry L k Ω) {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼}
    (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) {r : ℝ} {c : ι → ZMod n} {N : ℝ}
    (hN : 0 ≤ N) {v : (ι → ZMod n) × κ → ℂ}
    (hv : ∀ z, ‖euclideanField v z‖ ≤ N * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) :
    layerScale L k Ω x * ‖euclideanField (((cellKernelMatrix L k Ω Mk)ᴴ *
        diagonal (fun b ↦ (cellWeight L k Ω a b.1 : ℂ)) * cellKernelMatrix L k Ω Mk) *ᵥ v) x‖ ≤
      a * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hc := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x
  set E := Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hNE : 0 ≤ N * layerScale L k Ω x * E := mul_nonneg (mul_nonneg hN hℓ.le) hE0.le
  have hcell : ∀ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
      ‖euclideanField v y‖ ^ 2 ≤ (N * layerScale L k Ω x * E) ^ 2 := by
    intro y hy
    have hyc : layerCorner L k Ω y = layerCorner L k Ω x := (mem_filter.1 hy).2
    have hℓy : layerScale L k Ω y = layerScale L k Ω x := by
      rw [← layerScale_layerCorner hgeom y, hyc, layerScale_layerCorner hgeom x]
    have h := hv y
    rw [hℓy, hyc] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsum : ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
      ‖euclideanField v y‖ ^ 2 ≤
        layerScale L k Ω x ^ Fintype.card ι * (N * layerScale L k Ω x * E) ^ 2 := by
    refine (sum_le_card_nsmul _ _ _ hcell).trans_eq ?_
    rw [nsmul_eq_mul, card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd hgeom.nested
      hgeom.block hc, layerScale_layerCorner hgeom x]
  have hsq : √(∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
      ‖euclideanField v y‖ ^ 2) ≤
        √(layerScale L k Ω x ^ Fintype.card ι) * (N * layerScale L k Ω x * E) := by
    calc √(∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          ‖euclideanField v y‖ ^ 2)
        ≤ √(layerScale L k Ω x ^ Fintype.card ι * (N * layerScale L k Ω x * E) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = √(layerScale L k Ω x ^ Fintype.card ι) * (N * layerScale L k Ω x * E) := by
          rw [Real.sqrt_mul (pow_nonneg hℓ.le _), Real.sqrt_sq hNE]
  have hs : 0 < √(layerScale L k Ω x ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos hℓ _)
  have hmass := norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le hgeom hMk ha v x
  have hA : 0 ≤ a / (layerScale L k Ω x ^ 2 * √(layerScale L k Ω x ^ Fintype.card ι)) :=
    div_nonneg ha (mul_nonneg (pow_nonneg hℓ.le 2) hs.le)
  refine (mul_le_mul_of_nonneg_left (hmass.trans (mul_le_mul_of_nonneg_left hsq hA))
    hℓ.le).trans_eq ?_
  calc layerScale L k Ω x * (a / (layerScale L k Ω x ^ 2 *
          √(layerScale L k Ω x ^ Fintype.card ι)) *
          (√(layerScale L k Ω x ^ Fintype.card ι) * (N * layerScale L k Ω x * E)))
      = a * N * E * (layerScale L k Ω x ^ 2 * √(layerScale L k Ω x ^ Fintype.card ι) /
          (layerScale L k Ω x ^ 2 * √(layerScale L k Ω x ^ Fintype.card ι))) := by ring
    _ = a * N * E := by rw [div_self (mul_pos (pow_pos hℓ 2) hs).ne', mul_one]

/-- **The transported Hölder bound of a cut component of a solution of the `1`-form equation with
a derivative source** (the cutoff form of `exists_norm_pathHolonomy_apply_sub_le_of_codiff_decay`
at a component, with its constants `ε₀`, `C`): if `(Δ₁(U) + M) u = Xᴴ J` at every bond (`X` the
componentwise covariant difference read on `BondOn univ κ`, `J` a two-index source read only on
bonds based in the cell of a corner `c` with colour vectors of norm at most `H`),
`‖u(z, μ)‖ ≤ N₁ ℓ(z) e^{-r D(r(z), c)}` and `ℓ(z) ‖(M u)(z, ν)‖ ≤ F e^{-r D(r(z), c)}`, then under
the hypotheses of that theorem, on a geometry whose layers grow by at most one per step, every
component `u_ν` obeys, for every observation site `y`, scalar `ζ` as there, site `x` and word `w`,
`‖T_w (ζ u_ν)(x_w) - (ζ u_ν)(x)‖ ≤ (Q + 2 N₁ L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`, `Q` the constant
of that theorem at `(N₁, H, F')`, `F' = F + d L² κ₀ e^{r (2 d + 2)} N₁`: the component equation
`Dᴴ D u_ν = Dᴴ J_ν - ((M u)_ν + (𝒦 u)_ν)`
(`euclideanField_covariantLaplacian_component_eq_codiff_sub`), the curvature at weight one
(`mul_norm_euclideanField_curvature_mulVec_le_of_decay_one`) and
`exists_norm_pathHolonomy_smul_apply_sub_le_of_codiff_decay`. -/
theorem exists_norm_pathHolonomy_smul_component_sub_le_of_oneFormLaplacian_add_eq [Nonempty ι]
    (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → (∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
        (u : ((ι → ZMod n) × ι) × κ → ℂ) (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
            M) *ᵥ u = (fun b ↦ (((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (b : ((ι → ZMod n) × ι) × κ) ↦ if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2)
            else 0 : Matrix _ _ ℂ).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
            J) ⟨b, Or.inl (mem_univ _)⟩) →
      ∀ (c : ι → ZMod n) (r N₁ H F : ℝ), 0 ≤ r → 0 ≤ N₁ → 0 ≤ H → 0 ≤ F →
        (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N₁ * layerScale L k Ω z *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
        (∀ ν p, ‖euclideanField (fun s ↦ J (ν, s)) p‖ ≤ H) →
        (∀ z ν, layerScale L k Ω z * ‖euclideanField (M *ᵥ u) (z, ν)‖ ≤ F *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ γ * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ γ) →
      ∀ (ν : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        let F' : ℝ := F + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
          Real.exp (r * (2 * Fintype.card ι + 2)) * N₁
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (fun s ↦ u ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν), s.2)) x‖ ≤
        (((Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ((L : ℝ) ^ 2 * κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀))) + C * ((L : ℝ) ^ 2 * κ₀)) *
            (N₁ * L) +
          (Fintype.card ι * (32 / (1 - γ)) +
            6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 * (F' * L)) +
          2 * (N₁ * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨ε₀, hε₀, C, hC, H₀⟩ :=
    exists_norm_pathHolonomy_smul_apply_sub_le_of_codiff_decay (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ hγ0 hγ1 n _ k Ω ϱ hgeom hadj hϱ hsep U κ₀ hκ₀ hLκ hU M u J heq
    c r N₁ H F hr hN₁ hH hF hu hJ hJH hM y ζ Z Zβ hZβ hζZ hζy hζβ ν x w ↦ ?_⟩
  intro F'
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hF' : 0 ≤ F + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
      Real.exp (r * (2 * Fintype.card ι + 2)) * N₁ :=
    add_nonneg hF (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hL0' 2)) hκ₀) (Real.exp_pos _).le) hN₁)
  have heq' := fun z ↦ euclideanField_covariantLaplacian_component_eq_codiff_sub U heq z ν
  have hJ' : ∀ z μ, ‖euclideanField (fun s ↦ J (ν, s)) (z, μ)‖ ≤ H *
      Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z μ
    by_cases hz : layerCorner L k Ω z = c
    · rw [hz, layerDist_self hL0', mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact hJH ν (z, μ)
    · have h0 : euclideanField (fun s ↦ J (ν, s)) (z, μ) = 0 := by
        ext i
        have hi : J (ν, ((z, μ), i)) = 0 := by
          by_contra hne
          exact hz (hJ _ hne)
        simp only [euclideanField, PiLp.zero_apply]
        exact hi
      rw [h0, norm_zero]
      exact mul_nonneg hH (Real.exp_pos _).le
  have hf : ∀ z, layerScale L k Ω z * ‖-(euclideanField (M *ᵥ u) (z, ν) +
      euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
        of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
          ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (z, ν))‖ ≤
      (F + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N₁) *
        Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z
    have hK := mul_norm_euclideanField_curvature_mulVec_le_of_decay_one hgeom hadj hκ₀ hU hr hN₁
      hu z ν
    rw [norm_neg]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (layerScale_pos hgeom.one_le z).le).trans ?_
    rw [mul_add]
    refine (add_le_add (hM z ν) hK).trans_eq ?_
    ring
  exact H₀ L γ hγ0 hγ1 n k Ω ϱ hgeom hϱ hsep U κ₀ hκ₀ hLκ hU (fun s ↦ u ((s.1, ν), s.2))
    (fun s ↦ J (ν, s)) _ c r N₁ H _ hr hN₁ hH hF' heq' (fun z ↦ hu z ν) hJ' hf y ζ Z Zβ hZβ hζZ
    hζy hζβ x w

/-- **The inverse on `BondOn univ κ`, read on every bond, solves the equation at every bond**: for
a matrix `T` on the bonds whose compression `T_s` to `BondOn univ κ` is invertible and a vector `f`
on `BondOn univ κ`, `u(b) = (T_s⁻¹ f)(b)` has `(T u)(b) = f(b)` at every bond. -/
theorem mulVec_inv_submatrix_bondOn_univ_mulVec_eq
    {T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (Matrix.submatrix T
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).det)
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    T *ᵥ (fun b ↦ ((Matrix.submatrix T
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ f)
        ⟨b, Or.inl (mem_univ _)⟩) = fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩ := by
  funext b
  have h1 : (Matrix.submatrix T
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *ᵥ
      ((Matrix.submatrix T
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        f)) ⟨b, Or.inl (mem_univ _)⟩ = f ⟨b, Or.inl (mem_univ _)⟩ := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
  rw [← h1]
  simp only [mulVec, dotProduct, submatrix_apply]
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
    (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm _ _ fun _ ↦ rfl)

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder bound of a cut component of `T⁻¹ ∇_U* J`** (REDUCTION at one
geometry, with the constants `ε₀`, `C` of
`exists_norm_pathHolonomy_smul_component_sub_le_of_oneFormLaplacian_add_eq` at `R` chosen first;
premises named: those of `norm_euclideanField_inv_oneFormLaplacian_add_conjTranspose_le_local`, and
the weight-one bound of the scalar mass `M_s` at the rate `μ/4` with constant `c_s`): for
`T = Δ₁(U) + M` read on `BondOn univ κ` and invertible, a two-index source `J` on the bonds based
in the cell of a corner `c` with colour vectors of norm at most `H`, and `u = T⁻¹ Xᴴ J` read on
every bond, every component obeys, for every observation site `y`, scalar `ζ` as in that theorem,
site `x` and word `w`,
`‖T_w (ζ u_ν)(x_w) - (ζ u_ν)(x)‖ ≤ (Q + 2 U₁ L) (Z_β + Z) ℓ(y)^{1-β} |w|^β e E`, with
`U₁ = 2 (B_s H + c_p L κ_{μ/4} F_E)` the constant of that value endpoint, `F_M = F_E + (c_loc + c_s)
U₁` the weight-one bound of `M u` (`mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le` for
`M - M_loc - M_s ⊗ 1` at the weighted pairing bound
`norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le`, and the premises on `M_loc` and
`M_s` at `U₁`), `Q` the constant of the first theorem at `(U₁, H, F_M + d L² κ₀ e^{(μ/4)(2 d + 2)}
U₁)`, `e = e^{(μ/4)(r_* L + 2 d)}` and `E = e^{-(μ/4) D(r(y), c)}`. -/
theorem exists_norm_pathHolonomy_smul_inv_oneFormLaplacian_add_codiff_sub_le [Nonempty ι]
    (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (β : ℝ), 0 ≤ β → β < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → (∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) →
      1 < ϱ → 2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (M Mloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ),
        IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).det →
      ∀ γ : ℝ, 0 < γ →
        (∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
          γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
            RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
              covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
              M) *ᵥ w))) →
      ∀ νM m₀ : ℝ, 0 < νM →
        (blockSchurNorm (expWeight νM (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ νM / 2 →
        2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
          t * (Real.exp (2 * Fintype.card ι * νM) * (2 * Fintype.card ι + 2 / νM)) * m₀ ≤ γ / 4 →
        Matrix.IsHermitian (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)) →
      ∀ Ms Gs : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ,
        Gs * ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) = 1 →
      ∀ c_p δ : ℝ, 0 ≤ c_p →
        (∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
          (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
          ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M) →
      ∀ v μ : ℝ, 0 ≤ v → 0 < μ → μ ≤ t →
        (∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (M - Mloc - of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
              Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
            (x, ν)‖ ≤
          v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      ∀ c_loc : ℝ, 0 ≤ c_loc →
        (∀ (c' : ι → ZMod n) (N : ℝ), 0 ≤ N → ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
          (∀ z μ', ‖euclideanField w (z, μ')‖ ≤ N * layerScale L k Ω z *
            Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c'))) →
          ∀ z ν', layerScale L k Ω z * ‖euclideanField (Mloc *ᵥ w) (z, ν')‖ ≤
            c_loc * N * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c'))) →
      ∀ c_s : ℝ, 0 ≤ c_s →
        (∀ (c' : ι → ZMod n) (N : ℝ), 0 ≤ N → ∀ w : (ι → ZMod n) × κ → ℂ,
          (∀ z, ‖euclideanField w z‖ ≤ N * layerScale L k Ω z *
            Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c'))) →
          ∀ z, layerScale L k Ω z * ‖euclideanField (Ms *ᵥ w) z‖ ≤
            c_s * N * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c'))) →
      ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
      ∀ B_s δ_s : ℝ, 0 ≤ B_s →
        (∀ (J' : ((ι → ZMod n) × ι) × κ → ℂ) (H' : ℝ), 0 ≤ H' →
          (∀ b, J' b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J' b‖ ≤ H') →
          ∀ z, ‖euclideanField (Gs *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J')) z‖ ≤
            B_s * layerScale L k Ω z * Real.exp (-(δ_s * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c)) * H') →
        μ / 4 ≤ δ_s →
        (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
        2 * (μ / 4) + Real.log L / (ϱ - 1) ≤ δ →
        2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
        c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
          (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
            c_loc) ≤ 1 / 2 →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ, (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ ν p, ‖euclideanField (fun s ↦ J (ν, s)) p‖ ≤ H) →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        let F_E : ℝ := 2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
            √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
          Real.exp (2 * Fintype.card ι * t) * v * layerSumConst (Fintype.card ι) L (μ / 2) *
          √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H)
        let U₁ : ℝ := 2 * (B_s * H + c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) * F_E)
        let F_M : ℝ := F_E + (c_loc + c_s) * U₁
        let u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
            torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
            if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
            id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
            J)) ⟨b, Or.inl (mem_univ _)⟩
        let F' : ℝ := F_M + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) * U₁
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (fun s ↦ u ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν), s.2)) x‖ ≤
        (((Fintype.card ι * (32 / (1 - β)) * (2 * (C * ((L : ℝ) ^ 2 * κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀))) + C * ((L : ℝ) ^ 2 * κ₀)) *
            (U₁ * L) +
          (Fintype.card ι * (32 / (1 - β)) +
            6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 * (F' * L)) +
          2 * (U₁ * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (μ / 4 * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨ε₀, hε₀, C, hC, H₀⟩ :=
    exists_norm_pathHolonomy_smul_component_sub_le_of_oneFormLaplacian_add_eq (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L β hβ0 hβ1 n _ k Ω ϱ hgeom hadj hϱ1 hϱ hsep U κ₀ hκ₀ hLκ hU M Mloc
    hT γ hγ hB νM m₀ hνM hM t ht ht1 htν hbud hHerm Ms Gs hGs c_p δ hcp hG v μ hv hμ hμt hV c_loc
    hcloc hloc c_s hcs hMs c hc B_s δ_s hBs hGd hδs hθ hδ hcond hsmall J hJ H hJH y ζ Z Zβ hZβ hζZ
    hζy hζβ ν x w ↦ ?_⟩
  set Ts := Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
      ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
      torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) with hTs
  set fX : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
      if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
      id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J
    with hfX
  set Mc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0 with hMc
  intro F_E U₁ F_M u F'
  have hFE_def : F_E = 2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
      √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
    Real.exp (2 * Fintype.card ι * t) * v * layerSumConst (Fintype.card ι) L (μ / 2) *
    √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H) := rfl
  have hFM_def : F_M = F_E + (c_loc + c_s) * U₁ := rfl
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hL0
  have hH0 : 0 ≤ H :=
    (norm_nonneg _).trans (hJH (Classical.arbitrary ι) (0, Classical.arbitrary ι))
  have hCE : 0 ≤ 2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
      √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ := by positivity
  have hFE : 0 ≤ F_E := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCE
    (Real.exp_pos _).le) hv) (layerSumConst_nonneg _ _ _)) (Real.sqrt_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) hH0)
  have hU1 : 0 ≤ U₁ := mul_nonneg zero_le_two (add_nonneg (mul_nonneg hBs hH0)
    (mul_nonneg (mul_nonneg (mul_nonneg hcp hL0') (layerSumConst_nonneg _ _ _)) hFE))
  have hFM : 0 ≤ F_M := add_nonneg hFE (mul_nonneg (add_nonneg hcloc hcs) hU1)
  -- the value endpoint at weight one
  have hval : ∀ z μ', ‖euclideanField u (z, μ')‖ ≤ U₁ * layerScale L k Ω z *
      Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) :=
    fun z μ' ↦ norm_euclideanField_inv_oneFormLaplacian_add_conjTranspose_le_local hgeom hadj hϱ1
      hsep hκ₀ hU hT hγ hB hνM hM ht ht1 htν hbud hHerm hGs hcp hG hv hμ hμt hV hcloc hloc hc hBs
      hGd hδs hθ hδ hcond hsmall hJ hJH z μ'
  -- the equation on every bond
  have heq := mulVec_inv_submatrix_bondOn_univ_mulVec_eq hT fX
  -- the averaged part of the mass at weight one
  have hpair : ∀ (D₀ : ℝ) (g : BondOn univ κ → ℂ),
      (∀ i, g i ≠ 0 →
        D₀ ≤ t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) i.1.1.1) →
      ‖star g ⬝ᵥ (Ts⁻¹ *ᵥ fX)‖ ≤
        2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) :=
    fun D₀ g hg ↦ norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le hB hγ hgeom hadj
      hκ₀ hU hνM hM ht ht1 htν hbud hHerm (cellSites_nonempty hc)
      (fun r hr ↦ by unfold cellSites; exact mem_filter.2 ⟨mem_univ _, hJ r hr⟩) hg
  have hΦ₀ : √(∑ r, ‖J r‖ ^ 2) ≤
      (Fintype.card ι * H) * √(layerScale L k Ω c ^ Fintype.card ι) :=
    (sqrt_sum_norm_sq_two_index_le_of_cell hgeom hc hJ hJH).trans_eq (by ring)
  have hc' : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hFb : ∀ z ν', layerScale L k Ω z *
      ‖euclideanField ((M - Mloc - Mc) *ᵥ u) (z, ν')‖ ≤ F_E *
        Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν'
    refine (mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le hgeom hϱ1 hsep hCE
      (Real.sqrt_nonneg _) hc hpair hΦ₀ hv hμ hμt hV hθ hc' z ν').trans_eq ?_
    rw [hFE_def]
    ring
  -- reading one component through a componentwise matrix
  have hcomp : ∀ (A : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
      (w' : ((ι → ZMod n) × ι) × κ → ℂ) (ν' : ι) (s : (ι → ZMod n) × κ),
      ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        A (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ w') ((s.1, ν'), s.2) =
        (A *ᵥ fun r ↦ w' ((r.1, ν'), r.2)) s := fun A w' ν' s ↦ by
    rw [← sum_ite_component_mul]
    simp only [mulVec, dotProduct, of_apply]
    refine sum_congr rfl fun b' _ ↦ ?_
    simp only [@eq_comm _ ν']
  -- the whole mass at weight one
  have hMu : ∀ z ν', layerScale L k Ω z * ‖euclideanField (M *ᵥ u) (z, ν')‖ ≤ F_M *
      Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν'
    have hsplit : M *ᵥ u = (M - Mloc - Mc) *ᵥ u + Mloc *ᵥ u + Mc *ᵥ u := by
      rw [sub_mulVec, sub_mulVec]
      abel
    have hMcz : euclideanField (Mc *ᵥ u) (z, ν') =
        euclideanField (Ms *ᵥ fun s ↦ u ((s.1, ν'), s.2)) z := by
      ext i
      exact hcomp Ms u ν' (z, i)
    have h2 := hloc c U₁ hU1 u hval z ν'
    have h3 := hMs c U₁ hU1 (fun s ↦ u ((s.1, ν'), s.2)) (fun z' ↦ hval z' ν') z
    rw [hsplit, euclideanField_add, euclideanField_add, hMcz]
    refine (mul_le_mul_of_nonneg_left norm_add₃_le (hℓ z).le).trans ?_
    rw [mul_add, mul_add]
    refine (add_le_add (add_le_add (hFb z ν') h2) h3).trans_eq ?_
    rw [hFM_def]
    ring
  exact H₀ L β hβ0 hβ1 n k Ω ϱ hgeom hadj hϱ hsep U κ₀ hκ₀ hLκ hU M u J heq c (μ / 4) U₁ H F_M
    (by positivity) hU1 hH0 hFM hval hJ hJH hMu y ζ Z Zβ hZβ hζZ hζy hζβ ν x w

open scoped Matrix.Norms.L2Operator ComplexOrder in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The transported Hölder bound of a cut component of `T⁻¹ ∇_U* J`, for the operator of record**
(REDUCTION at one geometry, premises named: the lower bound and the block Schur bound of the mass
of `T` and the budget of `norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le`, the cell
coercivity `IsCellAverage` of the cell kernel at `a₀`, and those of
`norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local` except `hL2`; AGAINST THE
PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states the second entry of
(3.43) (p. 398), `‖ζ G ∇_U* λ‖_β ≤ B₀(β₀) (L^j η)^{1-β} (‖ζ‖^ξ_β + |ζ|) e^{-δ₀ d(y, y')} |λ|`, for
`G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` under the regularity conditions (3.35);
here the torus, unit spacing, the plaquettes only in the place of (3.35), and
`T = G⁻¹ + E + E_loc` on the fixed route, whose averaged and local parts `E`, `E_loc` enter only
through the named premises): with the constants `ε₀`, `C` of
`exists_norm_pathHolonomy_smul_inv_oneFormLaplacian_add_codiff_sub_le` at `R` and `B_s`, `δ_s`,
`ϱ₀` of `exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell` at
`(L, a₀, a₁, γ_Q)` chosen first, for `a ∈ [a₀, a₁]`, a two-index source `J` on the bonds based in
the cell of a corner `c` with colour vectors of norm at most `H` and `u = T⁻¹ Xᴴ J` read on every
bond, every component obeys, for every observation site `y`, scalar `ζ` as there, site `x` and
word `w`, `‖T_w (ζ u_ν)(x_w) - (ζ u_ν)(x)‖ ≤ (Q + 2 U₁ L) (Z_β + Z) ℓ(y)^{1-β} |w|^β e E`, the
constants of that theorem at the mass `M = Qᴴ W Q - X (1 - R) Xᴴ + E + E_loc` of
`submatrix_oneFormLaplacian_add_oneFormMass_eq`, `M_s = Q'ᴴ W_a Q'` (`c_s = a`,
`mul_norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_one`),
`c_loc = |κ| e L e^{θ R_l} e^{(μ/4) R_l}`
(`mul_norm_euclideanField_mulVec_le_of_decay_one_of_local`),
`G_s = (Dᴴ D + M_s)⁻¹` with its rough-divergence bound at `(B_s, δ_s)`, `T` Hermitian from
`posSemidef_multiscaleOneFormOperator` (`0 ≤ a`) and `E + E_loc` Hermitian, and the row-to-cell
bound of `S (M - M_loc - M_s ⊗ 1) S` from
`norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le`
with `v = v_Q + c_p L^{(d+4)/2} c_K b_g κ_μ² + v_E + a`. -/
theorem exists_norm_pathHolonomy_smul_inv_oneFormOperator_codiff_sub_le [Nonempty ι] (R L : ℕ)
    {a₀ a₁ γQ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀₁ : a₀ ≤ a₁) (hγQ : 0 < γQ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∃ B_s δ_s ϱ₀ : ℝ, 0 ≤ B_s ∧ 0 < δ_s ∧ ∀ (β : ℝ), 0 ≤ β → β < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → (∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) →
      1 < ϱ → 2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼), (∀ c x, ‖Mk c x‖ ≤ 1) →
      ∀ (a : ℝ), a₀ ≤ a → a ≤ a₁ →
        IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a) →
        IsCellAverage L k Ω U (cellKernelMatrix L k Ω Mk) a₀ γQ →
      ∀ (Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
        (E Eloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ),
        (E + Eloc).IsHermitian →
        IsUnit (multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
          (E + Eloc).submatrix Subtype.val Subtype.val).det →
      ∀ γ : ℝ, 0 < γ →
        (∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
          γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
            RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
              covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
              (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                  ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd -
                (torusDiffMatrix U).submatrix id
                    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                      (ι → ZMod n) × κ) *
                  (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
                  ((torusDiffMatrix U).submatrix id
                    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                      (ι → ZMod n) × κ))ᴴ + (E + Eloc))) *ᵥ w))) →
      ∀ νM m₀ : ℝ, 0 < νM →
        (blockSchurNorm (expWeight νM (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd -
              (torusDiffMatrix U).submatrix id
                  (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                    (ι → ZMod n) × κ) *
                (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
                ((torusDiffMatrix U).submatrix id
                  (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                    (ι → ZMod n) × κ))ᴴ + (E + Eloc)) *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ νM / 2 →
        2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
          t * (Real.exp (2 * Fintype.card ι * νM) * (2 * Fintype.card ι + 2 / νM)) * m₀ ≤ γ / 4 →
      ∀ (c_p δ : ℝ), 0 ≤ c_p →
        (∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
          (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
          ‖euclideanField ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)
              x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
              Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
          ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
              ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
            c_p * layerScale L k Ω x *
              Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M) →
      ∀ (vQ vE μ : ℝ), 0 ≤ vQ → 0 ≤ vE → 0 < μ → μ ≤ t →
        (∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
              (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                  ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
              diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
              (x, ν)‖ ≤
            vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
              ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
                √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
                  layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
        (∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
              diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
              (x, ν)‖ ≤
            vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
              ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
                √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
                  layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      ∀ (Rl e : ℝ), 0 ≤ e →
        (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω b.1.1)
            (layerCorner L k Ω b'.1.1) ≤ Rl) →
        (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e) →
      ∀ (c_K lamK b_g r_B : ℝ), 0 ≤ c_K → 0 ≤ b_g →
        (∀ c c' : ι → ZMod n,
          blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
            (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
            (diagonal (fun i : CornerIndex L k Ω univ κ ↦
                (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
              (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
              diagonal (fun i : CornerIndex L k Ω univ κ ↦
                (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
            c_K * Real.exp (-(lamK * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω c c'))) →
        (∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
          blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
            (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
              (torusDiffMatrix U).submatrix id Subtype.val *
              (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
              (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
              diagonal fun i : CornerIndex L k Ω univ κ ↦
                (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
            b_g * Real.exp (-(r_B * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c))) →
        2 * μ ≤ lamK → 2 * μ ≤ r_B → 8 * μ ≤ δ →
        ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
        2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
        μ / 4 ≤ δ_s →
        c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
          (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
            Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * Rl) *
              Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ, (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ ν p, ‖euclideanField (fun s ↦ J (ν, s)) p‖ ≤ H) →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        let F_E : ℝ := 2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
            √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
          Real.exp (2 * Fintype.card ι * t) * (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            c_K * b_g * layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) *
          √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H)
        let U₁ : ℝ := 2 * (B_s * H + c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) * F_E)
        let F_M : ℝ := F_E + (Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * Rl) *
          Real.exp (μ / 4 * Rl) + a) * U₁
        let u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ ((multiscaleOneFormOperator univ L k Ω U
            (cellKernelMatrix L k Ω Mk) Qd a + (E + Eloc).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
            if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
            id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
            J)) ⟨b, Or.inl (mem_univ _)⟩
        let F' : ℝ := F_M + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) * U₁
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (fun s ↦ u ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν), s.2)) x‖ ≤
        (((Fintype.card ι * (32 / (1 - β)) * (2 * (C * ((L : ℝ) ^ 2 * κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀))) + C * ((L : ℝ) ^ 2 * κ₀)) *
            (U₁ * L) +
          (Fintype.card ι * (32 / (1 - β)) +
            6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 * (F' * L)) +
          2 * (U₁ * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (μ / 4 * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨ε₀, hε₀, C, hC, H5⟩ :=
    exists_norm_pathHolonomy_smul_inv_oneFormLaplacian_add_codiff_sub_le (κ := κ) (ι := ι) R
  obtain ⟨B, δB, ϱB, hB0, hδB, HB⟩ :=
    exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell ι κ L ha₀ ha₀₁ hγQ
  refine ⟨ε₀, hε₀, C, hC, B, δB, ϱB, hB0, hδB, fun β hβ0 hβ1 n _ k Ω ϱ hgeom hadj hϱ1 hϱ hϱB
    hsep U κ₀ hκ₀ hLκ hU Mk hMk a ha₀a haa₁ hunit hcell Qd E Eloc hEh hT γ hγ hBl νM m₀ hνM hM t ht
    ht1 htν hbud c_p δ hcp hG vQ vE μ hvQ hvE hμ hμt hQ hE Rl e he hsupp hrow c_K lamK b_g r_B hcK
    hbg hJk hBg hlamK hrB hδ hθ hcond hδs hsmall c hc J hJ H hJH y ζ Z Zβ hZβ hζZ hζy hζβ ν x w ↦
    ?_⟩
  have ha : 0 ≤ a := ha₀.trans ha₀a
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq U (cellKernelMatrix L k Ω Mk) Qd a
    (E + Eloc)
  have hGs : (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + (cellKernelMatrix L k Ω Mk)ᴴ *
        diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
        cellKernelMatrix L k Ω Mk) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) :=
    div_nonneg (Real.log_natCast_nonneg L) (sub_pos.2 hϱ1).le
  have hdθ : 0 ≤ (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) := by positivity
  have hθ' : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
    linarith only [hθ, hδ, hθ0, hdθ, hμ]
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) := by
    linarith only [hcond, mul_pos hμ (sub_pos.2 hϱ1)]
  have hθS : (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 4 := by
    linarith only [hθ, hθ0]
  have hδS : 2 * (μ / 4) + Real.log L / (ϱ - 1) ≤ δ := by
    linarith only [hθ, hδ, hθ0, hdθ, hμ]
  have hV := norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le hgeom hϱ1 hsep U hMk ha
    hQ hE hcp hcK hbg hμ hδ hθ' hlamK hrB hcond' (fun c' hc' g m hg hm x' μ' ↦
      (hG c' hc' g m hg hm x').2 μ') hJk hBg
  have hHerm : (multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
      (E + Eloc).submatrix Subtype.val Subtype.val).IsHermitian :=
    (posSemidef_multiscaleOneFormOperator univ U (cellKernelMatrix L k Ω Mk) Qd ha).isHermitian.add
      (hEh.submatrix Subtype.val)
  have h := H5 L β hβ0 hβ1 n k Ω ϱ hgeom hadj hϱ1 hϱ hsep U κ₀ hκ₀ hLκ hU
    (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd -
      (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ + (E + Eloc)) Eloc
    (by rw [hId]; exact hT) γ hγ hBl νM m₀ hνM hM t ht ht1 htν hbud (by rw [hId]; exact hHerm)
    _ _ hGs c_p δ hcp (fun c' hc' g m hg hm x' ↦ (hG c' hc' g m hg hm x').1)
    (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
      layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) μ
    (add_nonneg (add_nonneg (add_nonneg hvQ (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hcp (Real.sqrt_nonneg _)) hcK) hbg) (sq_nonneg _))) hvE) ha) hμ hμt
    (fun w' x' ν' ↦ by
      rw [← add_assoc, add_sub_cancel_right]
      exact hV w' x' ν')
    (Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * Rl) * Real.exp (μ / 4 * Rl))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he) (Nat.cast_nonneg _))
      (Real.exp_pos _).le) (Real.exp_pos _).le)
    (fun c' N hN w' hw' z ν' ↦ mul_norm_euclideanField_mulVec_le_of_decay_one_of_local hgeom hϱ1
      hsep hsupp hrow (by positivity : (0 : ℝ) ≤ μ / 4) (c := c') hN hw' z ν')
    a ha (fun c' N hN w' hw' z ↦
      mul_norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_one hgeom hMk ha hN
        hw' z)
    c hc B δB hB0 (fun J' H' hH' hJc hJH' z ↦ HB n k Ω ϱ hgeom hϱB hsep U
      (cellKernelMatrix L k Ω Mk) hcell (cellWeight L k Ω a)
      (fun c' ↦ (cellWeight_le_cellWeight_iff hgeom.one_le c').2 ha₀a)
      (fun c' ↦ (cellWeight_le_cellWeight_iff hgeom.one_le c').2 haa₁) c hc J' H' hH' hJc hJH' z)
    hδs hθS hδS hcond hsmall J hJ H hJH y ζ Z Zβ hZβ hζZ hζy hζβ ν x w
  rw [hId] at h
  exact h
open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The rows of a line mass from local facts on its averages** (the generic form of
`norm_euclideanField_scale_lineMass_scale_mulVec_le`, whose four steps - the count of the rows
reading a bond, the two block bounds and the range - are the premises here; the row-to-cell
premise on `S Qᴴ W Q S` of the endpoint reductions, for any matrix `Q` of averages of the
`1`-forms): let `Y = W^{1/2} Q S`, `W` the weights of the bonds of the levels at the
coupling `a ≥ 0` and `S` the scale. If the bonds of the levels whose rows of `Q` read a fine bond
are at most `m`, the block of `Y` between the rows of a bond of the levels and a fine bond
`(x, ν)` has norm at most `β₁ ℓ(x)^{-d/2}`, the block between the rows of a bond of the levels
and the bonds based in one cell has norm at most `β₂`, and any two fine bonds read by the rows of
one bond of the levels have corners at layer distance at most `R`, then for every rate `μ ≥ 0`
the row of `S Qᴴ W Q S` at the bond `(x, ν)` maps a `1`-form `w` to a colour vector of norm at
most `m β₁ β₂ e^{μ R} ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`, `y` the corner of `x` and `w_z` the
coordinates of `w` on the bonds based in the cell of `z`. -/
theorem norm_euclideanField_scale_lineMass_scale_mulVec_le_of_rows
    (Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) {a β₁ β₂ μ R : ℝ}
    (m : ℕ) (ha : 0 ≤ a) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hμ : 0 ≤ μ)
    (hcol : ∀ (x : ι → ZMod n) (ν : ι), ∃ Rx : Finset (LevelBond univ L k Ω), Rx.card ≤ m ∧
      ∀ r b, b.1 = (x, ν) → Qd r b ≠ 0 → r.1 ∈ Rx)
    (hbond : ∀ (c : LevelBond univ L k Ω) (x : ι → ZMod n) (ν : ι),
      blockNorm (fun r : LevelBond univ L k Ω × κ ↦
          (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
        (diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Qd *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))
        (Sum.inr c) (Sum.inl (x, ν)) ≤ β₁ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹)
    (hcell : ∀ (c : LevelBond univ L k Ω) (z : ι → ZMod n),
      blockNorm (fun r : LevelBond univ L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Qd *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))
        (Sum.inr c) (Sum.inl z) ≤ β₂)
    (hloc : ∀ r b r' b', r.1 = r'.1 → Qd r b ≠ 0 → Qd r' b' ≠ 0 →
      layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ R)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      m * β₁ * β₂ * Real.exp (μ * R) * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x
  set Y := diagonal (fun r : LevelBond univ L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Qd *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  have hstar (t : ℝ) : star (t : ℂ) = t := Complex.conj_ofReal t
  have hYY : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
      (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) = Yᴴ * Y := by
    have hW : diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) =
        diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
        diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext r
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold levelBondWeight; positivity)]
    rw [hYdef, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
      diagonal_conjTranspose, hW]
    simp only [Pi.star_def, hstar, Matrix.mul_assoc]
  rw [hYY, ← mulVec_mulVec, norm_euclideanField_eq_sqrt_sum_filter]
  set u := Y *ᵥ w
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter
    (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  set Nu : LevelBond univ L k Ω → ℝ := fun c ↦ √(∑ r ∈ univ.filter
    (fun r : LevelBond univ L k Ω × κ ↦ r.1 = c), ‖u r‖ ^ 2) with hNu
  set sx := (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹
  set E := Real.exp (μ * R)
  obtain ⟨Rx, hRxm, hRx⟩ := hcol x ν
  -- step 1: the bond row of `Y*`
  have h1 := Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul
    (fun b : ((ι → ZMod n) × ι) × κ ↦ (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
    (fun r : LevelBond univ L k Ω × κ ↦
      (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Yᴴ u (Sum.inl (x, ν))
  simp only [Sum.inl.injEq, Fintype.sum_sum_type, reduceCtorEq, filter_false, sum_empty,
    Real.sqrt_zero, mul_zero, sum_const_zero, zero_add, Sum.inr.injEq,
    Matrix.l2_blockNorm_conjTranspose] at h1
  refine h1.trans ?_
  have hsx : 0 ≤ sx := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hNw0 : ∀ z, 0 ≤ Nw z := fun z ↦ Real.sqrt_nonneg _
  set Sw := ∑ z, Real.exp (-(μ * D y z)) * Nw z
  have hSw : 0 ≤ Sw := sum_nonneg fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hNw0 z)
  have hRHS : 0 ≤ β₁ * sx * (β₂ * (E * Sw)) :=
    mul_nonneg (mul_nonneg hβ₁ hsx) (mul_nonneg hβ₂ (mul_nonneg hE0 hSw))
  -- the rows of the bonds of the levels that do not read `(x, ν)` vanish
  have hzeroB : ∀ c, c ∉ Rx → blockNorm (fun r : LevelBond univ L k Ω × κ ↦
      (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Y
      (Sum.inr c) (Sum.inl (x, ν)) = 0 := fun c hc ↦
    Matrix.l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ by
      have hQ0 : Qd r b = 0 := by
        by_contra hq
        refine hc ?_
        rw [← Sum.inr_injective hr]
        exact hRx r b (Sum.inl_injective hb) hq
      rw [hYdef, mul_diagonal, diagonal_mul, hQ0, mul_zero, zero_mul]
  -- one bond of the levels
  have hterm : ∀ c, blockNorm (fun r : LevelBond univ L k Ω × κ ↦
      (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Y
      (Sum.inr c) (Sum.inl (x, ν)) * Nu c ≤ β₁ * sx * (β₂ * (E * Sw)) := fun c ↦ by
    by_cases h0 : ∀ r b, r.1 = c → b.1 = (x, ν) → Qd r b = 0
    · have hz : blockNorm (fun r : LevelBond univ L k Ω × κ ↦
          (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦
            (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Y
          (Sum.inr c) (Sum.inl (x, ν)) = 0 :=
        Matrix.l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ by
          rw [hYdef, mul_diagonal, diagonal_mul,
            h0 r b (Sum.inr_injective hr) (Sum.inl_injective hb), mul_zero, zero_mul]
      rw [hz, zero_mul]
      exact hRHS
    · obtain ⟨r₀, b₀, hr₀, hb₀, hQ₀⟩ : ∃ r b, r.1 = c ∧ b.1 = (x, ν) ∧ Qd r b ≠ 0 := by
        by_contra hne
        exact h0 fun r b hr hb ↦ by
          by_contra hq
          exact hne ⟨r, b, hr, hb, hq⟩
      have hNuc : Nu c ≤ β₂ * (E * Sw) := by
        have h2 := Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul
          (fun r : LevelBond univ L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦
            (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Y w
          (Sum.inr c)
        simp only [Sum.inr.injEq, Fintype.sum_sum_type, reduceCtorEq, filter_false, sum_empty,
          Real.sqrt_zero, mul_zero, sum_const_zero, add_zero, Sum.inl.injEq] at h2
        refine h2.trans ?_
        calc _ ≤ ∑ z, β₂ * (E * (Real.exp (-(μ * D y z)) * Nw z)) := sum_le_sum fun z _ ↦ ?_
          _ = β₂ * (E * Sw) := by rw [← mul_sum, ← mul_sum]
        by_cases h1 : ∀ r b, r.1 = c → layerCorner L k Ω b.1.1 = z → Qd r b = 0
        · have hz : blockNorm (fun r : LevelBond univ L k Ω × κ ↦
              (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
              (fun b : ((ι → ZMod n) × ι) × κ ↦
                (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Y
              (Sum.inr c) (Sum.inl z) = 0 :=
            Matrix.l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ by
              rw [hYdef, mul_diagonal, diagonal_mul,
                h1 r b (Sum.inr_injective hr) (Sum.inl_injective hb), mul_zero, zero_mul]
          rw [hz, zero_mul]
          exact mul_nonneg hβ₂ (mul_nonneg hE0 (mul_nonneg (Real.exp_pos _).le (hNw0 z)))
        · obtain ⟨r₁, b₁, hr₁, hb₁, hQ₁⟩ :
              ∃ r b, r.1 = c ∧ layerCorner L k Ω b.1.1 = z ∧ Qd r b ≠ 0 := by
            by_contra hne
            exact h1 fun r b hr hb ↦ by
              by_contra hq
              exact hne ⟨r, b, hr, hb, hq⟩
          have hd : D y z ≤ R := by
            have h := hloc r₀ b₀ r₁ b₁ (hr₀.trans hr₁.symm) hQ₀ hQ₁
            rw [hb₀, hb₁] at h
            exact h
          have hE1 : 1 ≤ Real.exp (μ * R) * Real.exp (-(μ * D y z)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hd hμ])
          calc _ ≤ β₂ * Nw z := mul_le_mul_of_nonneg_right (hcell c z) (hNw0 z)
            _ ≤ β₂ * ((E * Real.exp (-(μ * D y z))) * Nw z) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hNw0 z) hE1) hβ₂
            _ = β₂ * (E * (Real.exp (-(μ * D y z)) * Nw z)) := by ring
      exact mul_le_mul (hbond c x ν) hNuc (Real.sqrt_nonneg _) (mul_nonneg hβ₁ hsx)
  calc ∑ c, blockNorm (fun r : LevelBond univ L k Ω × κ ↦
          (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Y
        (Sum.inr c) (Sum.inl (x, ν)) * Nu c
      = ∑ c ∈ Rx, blockNorm (fun r : LevelBond univ L k Ω × κ ↦
          (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Y
        (Sum.inr c) (Sum.inl (x, ν)) * Nu c :=
        (sum_subset (subset_univ Rx) fun c _ hc ↦ by rw [hzeroB c hc, zero_mul]).symm
    _ ≤ ∑ _c ∈ Rx, β₁ * sx * (β₂ * (E * Sw)) := sum_le_sum fun c _ ↦ hterm c
    _ = Rx.card * (β₁ * sx * (β₂ * (E * Sw))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ m * (β₁ * sx * (β₂ * (E * Sw))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRxm) hRHS
    _ = m * β₁ * β₂ * E * sx * Sw := by ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_component_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_component_le

/-- info:
'LatticeGauge.Multiscale.layerScale_le_and_exp_neg_layerDist_layerCorner_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerScale_le_and_exp_neg_layerDist_layerCorner_le

/-- info:
'LatticeGauge.Multiscale.rpow_mul_rpow_mul_lift_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.rpow_mul_rpow_mul_lift_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_component_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_component_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_oneFormOperator_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_oneFormOperator_sub_le

/-- info:
'LatticeGauge.Multiscale.layerScale_le_mul_layerScale_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerScale_le_mul_layerScale_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_apply_sub_le_of_codiff_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_apply_sub_le_of_codiff_decay

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_apply_sub_le_of_codiff_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_apply_sub_le_of_codiff_decay

/-- info:
'LatticeGauge.Multiscale.euclideanField_conjTranspose_componentwise_mulVec_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_conjTranspose_componentwise_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantLaplacian_component_eq_codiff_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_covariantLaplacian_component_eq_codiff_sub

/-- info:
'LatticeGauge.Multiscale.mul_norm_euclideanField_curvature_mulVec_le_of_decay_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_norm_euclideanField_curvature_mulVec_le_of_decay_one

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_sq_cell_le_of_star_dotProduct_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_sq_cell_le_of_star_dotProduct_le

/-- info:
'LatticeGauge.Multiscale.mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_sq_two_index_le_of_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_sq_two_index_le_of_cell

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_scale_mul_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_scale_mul_norm_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_eq_add_componentwise_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_eq_add_componentwise_sub

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_inv_oneFormLaplacian_add_conjTranspose_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_inv_oneFormLaplacian_add_conjTranspose_le_local

/-- info:
'LatticeGauge.Multiscale.mul_norm_euclideanField_mulVec_le_of_decay_one_of_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_norm_euclideanField_mulVec_le_of_decay_one_of_local

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_of_extend'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_of_extend

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell

/-- info:
'LatticeGauge.Multiscale.mul_norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_one

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_component_sub_le_of_oneFormLaplacian_add_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_component_sub_le_of_oneFormLaplacian_add_eq

/-- info:
'LatticeGauge.Multiscale.mulVec_inv_submatrix_bondOn_univ_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mulVec_inv_submatrix_bondOn_univ_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_oneFormLaplacian_add_codiff_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_oneFormLaplacian_add_codiff_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_oneFormOperator_codiff_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_oneFormOperator_codiff_sub_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_lineMass_scale_mulVec_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_scale_lineMass_scale_mulVec_le_of_rows
