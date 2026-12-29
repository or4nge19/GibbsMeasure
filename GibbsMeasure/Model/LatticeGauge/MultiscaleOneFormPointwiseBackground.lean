/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwiseGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormEndpointBackground

/-!
# Pointwise endpoints of the `1`-form Green operator at a background

AGAINST THE PRINT'S SETTING, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3 (p. 399) states the
pointwise inequalities (3.42) for `G = Δ_a⁻¹` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`;
here the domain is the torus and the background enters through its plaquettes only
(`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, in the place of (3.35)). The flat counterparts (at `U = 1`) are in
`MultiscaleOneFormPointwiseGreen`; at a background the componentwise scalar Green operator is not a
real kernel and the Weitzenböck formula leaves the curvature term `𝒦(U)`, which is local and small
but carries no averaging gain, so it is absorbed by a bootstrap. The labels (25.17) and
(27.1)-(27.10) below name the steps of the flat argument of `MultiscaleOneFormPointwiseGreen` and
of their background forms here (each is stated where it is used); they are not displays of the
print.

* `le_two_mul_of_forall_le_add_mul`: the bootstrap: a bound `a ≤ (A + q N) w` valid whenever
  `a ≤ N w` gives `a ≤ 2 A w` for `0 ≤ q ≤ 1/2` (finite index, `w > 0`).
* `norm_le_of_cells`: the cell summation from (27.8) to (27.9) for any additive output functional
  `Ψ` and any output rate `s ≤ r` (the flat `norm_sum_smul_le_of_cells` is the case of a real
  kernel, `s = r / 2`).
* `norm_euclideanField_curvature_mulVec_le`: the curvature term `𝒦(U) = Δ₁(U) - Δ_c(U)` at a bond,
  `‖(𝒦 u)(x, ν)‖ ≤ ∑_μ κ₀ ℓ(x - e_μ)⁻² ‖u(x + e_ν - e_μ, μ)‖`;
  `norm_euclideanField_curvature_mulVec_le_of_decay` its form on a field decaying like
  `N ℓ² e^{-r D}`: `‖𝒦 u‖ ≤ d L² κ₀ e^{r (2 d + 2)} N e^{-r D}` (no scale factor).
* `norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds` (REDUCTION of the first two
  inequalities of CMP 99b (3.42) for `G`, Theorem 3.3, p. 399, at a background, on the torus): for
  `T = Δ₁(U) + M` invertible on `BondOn univ κ`, from the weighted `L²` bound of `T⁻¹`, the scalar
  pointwise bounds of a left inverse `G_s` of `Δ_U + M_s` and the row-to-cell bound (27.5) of
  `S (M - M_s ⊗ 1) S`: `‖(T⁻¹ f)(x, ν)‖ ≤ 2 c_p κ_{μ/4} F₀ M₀ ℓ(x)² e^{-(μ/4) D}` and the same with
  `ℓ(x)` for `∇_U`, `f` on one cell with colour vectors of norm at most `M₀`.
* `norm_euclideanField_mulVec_le_of_decay_of_local`: a local matrix (entries only between corners
  at layer distance `≤ R`, row sums `∑ ‖M_loc(b, b')‖ ℓ(b')² ≤ e`) maps a field decaying like
  `N ℓ² e^{-r D}` to one bounded by `|κ| e e^{r R} N e^{-r D}` (the print's local `Δ'(U)`, (3.10)).
* `norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds_local` (the FIXED ROUTE;
  REDUCTION at one geometry, premises named): the first two inequalities of (3.42) with the mass
  split as `(M - M_loc - M_s ⊗ 1) + M_loc`, the row-to-cell bound (a') asked only of the first, the
  local part `M_loc` absorbed in the bootstrap next to `𝒦(U)`.
* `norm_euclideanField_le_of_eq_componentwise_sub`: the bootstrap form of (27.9) at a
  background: `u_ν = G_s (F - K u)_ν` with `G_s` a matrix on the colour fields obeying the pointwise
  value and covariant-gradient bounds (27.1), `F` decaying at rate `r` and `K` small
  (`c_p κ_r c_K ≤ 1/2`) give `‖u‖ ≤ 2 c_p κ_r A ℓ² e^{-r D}` and `‖∇_U u‖ ≤ 2 c_p κ_r A ℓ e^{-r D}`.
* `norm_euclideanField_mul_mul_conjTranspose_mulVec_le_of_rows`: the row-to-cell bound (the
  counting of (27.3)) of `B J Bᴴ` for any `B` and `J`, from the row bound of `B`, the blocks
  of `J` and the blocks of `B`.
* `norm_euclideanField_scale_torusDiff_inv_averageOn_cellKernel_mulVec_le`: (27.2) at a
  background, the row of `B = S D G' Q'ᴴ` for a cell kernel of contractions, from the covariant
  gradient bound of the scalar Green operator on cell sources.
* `norm_euclideanField_scale_cellKernelMass_scale_mulVec_le`: the row-to-cell bound
  `a ℓ(x)^{-d/2} ‖w_y‖` of the componentwise scalar cell mass `Q'ᴴ W_a Q'` at every field.
* `norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le`: the row-to-cell premise (a') of
  `norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds` for the operator of record,
  `S (Qᴴ W Q - X(1 - R)Xᴴ + E - M_s ⊗ 1) S` at `v = v_Q + p_∞ + v_E + a`, from the row-to-cell
  premises of `S Qᴴ W Q S` and `S E S`, the Landau rows and the cell mass.
* `norm_euclideanField_inv_multiscaleOneFormOperator_add_le_of_cellKernel` (REDUCTION at one
  geometry (premises named), of the first two inequalities of CMP 99b (3.42), p. 397, Theorem 3.3,
  p. 399; REDUCTION on (a'_E); the local part Δ'(U) of (3.10) does not meet (a'_E) uniformly in k):
  for `T = G⁻¹ + E` with a cell kernel of contractions, the value and covariant gradient bounds of
  `T⁻¹ f`, `f` on one cell.
* `norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local` (the ROUTE FIX at
  one geometry, REDUCTION at one geometry, premises named): the same for `T = G⁻¹ + E + E_loc`,
  (a') asked of the averaged part `E` only, the local part `E_loc` (locality `R`, row sums `e`)
  absorbed in the bootstrap.
* `norm_euclideanField_scale_oneFormMass_mulVec_le`: the row-to-cell bound of `S M S` for the mass
  part `M = Qᴴ W Q - X(1 - R)Xᴴ + E` of the operator of record (no cell mass), at
  `v = v_Q + p_∞ + v_E`.
* `norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds` (REDUCTION of the `Δ_U G`
  inequality, the fourth entry of CMP 99b (3.42), p. 397, for `G`, Theorem 3.3, p. 399, at a
  background, on the torus): for `T = Δ₁(U) + M`, `‖(Δ₁(U) T⁻¹ f)(x, ν)‖ ≤ (1 + F₁) M₀ e^{-(μ/4) D}`
  from `Δ₁(U) u = f - M u` and (27.7) for `M`; no bootstrap, no smallness of the curvature.
  PP. 421-422 LABEL: the print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b
  pp. 421-422) and says it does not hold for `G`, `G₁` (Theorem 3.12, p. 423); this form goes
  beyond the print at every `M` other than the mass of `G₀`.
* `norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel` (REDUCTION at one geometry
  (premises named), of the same entry; REDUCTION on (a'_E); the local part Δ'(U) of (3.10) does not
  meet (a'_E) uniformly in k): for `T = G⁻¹ + E` with a cell kernel of contractions.
  PP. 421-422 LABEL: the print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b
  pp. 421-422) and says it does not hold for `G`, `G₁` (Theorem 3.12, p. 423); this form goes
  beyond the print at every `E ≠ 0`.
* `norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds_local` and
  `norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local` (the `Δ_U G` entry on
  the FIXED ROUTE; REDUCTION at one geometry, premises named; PP. 421-422 LABEL as
  above, beyond the print at every `E + E_loc ≠ 0`):
  the mass split as `M = (M - M_loc) + M_loc`, (27.7) for `M - M_loc` (for the operator of record:
  (a') of the averaged part `E` only) and the local estimate for `M_loc = E_loc` at the value
  bound, `‖(Δ₁(U) T⁻¹ f)(x, ν)‖ ≤ (1 + F₁ + |κ| e e^{(μ/4) R} N₁) M₀ e^{-(μ/4) D}`.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The bootstrap** (the absorption of a small term in a pointwise bound): on a finite index set
with weights `w > 0`, if every bound `a ≤ N w` (`N ≥ 0`) implies `a ≤ (A + q N) w`, with
`0 ≤ q ≤ 1/2` and `A ≥ 0`, then `a ≤ 2 A w`. -/
theorem le_two_mul_of_forall_le_add_mul {P : Type*} [Finite P] {a w : P → ℝ}
    (hw : ∀ p, 0 < w p) {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (h : ∀ N : ℝ, 0 ≤ N → (∀ p, a p ≤ N * w p) → ∀ p, a p ≤ (A + q * N) * w p) (p : P) :
    a p ≤ 2 * A * w p := by
  let _ : Fintype P := Fintype.ofFinite P
  have hne : (univ : Finset P).Nonempty := ⟨p, mem_univ p⟩
  set N := univ.sup' hne fun p' ↦ max (a p' / w p') 0 with hN
  have hN0 : 0 ≤ N :=
    (le_max_right _ _).trans (le_sup' (fun p' ↦ max (a p' / w p') 0) (mem_univ p))
  have hle : ∀ p', a p' ≤ N * w p' := fun p' ↦ by
    have h1 : a p' / w p' ≤ N :=
      (le_max_left _ _).trans (le_sup' (fun p' ↦ max (a p' / w p') 0) (mem_univ p'))
    exact (div_le_iff₀ (hw p')).1 h1
  have h2 := h N hN0 hle
  have hNle : N ≤ A + q * N := by
    refine sup'_le hne _ fun p' _ ↦ max_le ?_ (by positivity)
    exact (div_le_iff₀ (hw p')).2 (h2 p')
  have hN2 : N ≤ 2 * A := by nlinarith only [hNle, hN0, hq, hq0]
  exact (hle p).trans (mul_le_mul_of_nonneg_right hN2 (hw p).le)

omit [Fintype κ] [DecidableEq κ] in
/-- **(27.1) summed over the cells, for any additive output functional and any output rate**
(the step from (27.8) to (27.9), generalised): if an additive map `Ψ` of fields on the
torus sends every field on the cell of a corner `c'` with values of norm at most `M` to a vector of
norm at most `c_p ω e^{-δ D(y, c')} M`, then a field with `‖F(z)‖ ≤ A e^{-r D(r(z), c)}` (`r(z)` the
corner of `z`) is sent to a vector of norm at most `c_p K ω A e^{-s D(y, c)}`, for every output rate
`0 ≤ s ≤ r` with `∑_{corners c'} e^{-(δ - s) D(y, c')} ≤ K`
(`Finset.sum_exp_neg_mul_exp_neg_le_sub`). The flat `norm_sum_smul_le_of_cells` is the case of a
real kernel at `s = r / 2`. -/
theorem norm_le_of_cells (hgeom : IsMultiscaleGeometry L k Ω) {E E' : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] (Ψ : ((ι → ZMod n) → E) →+ E')
    {ω c_p δ : ℝ} (hω : 0 ≤ ω) (hcp : 0 ≤ c_p) {y : ι → ZMod n}
    (hK : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) → E) (M : ℝ),
      (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) →
      ‖Ψ g‖ ≤ c_p * ω * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y c')) * M)
    {r s K : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hκ : ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c'),
      Real.exp (-((δ - s) * layerDist 𝕋 (L : ℝ) k Ω y c')) ≤ K)
    (c : ι → ZMod n) {F : (ι → ZMod n) → E} {A : ℝ}
    (hF : ∀ z, ‖F z‖ ≤ A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) :
    ‖Ψ F‖ ≤ c_p * K * ω * A * Real.exp (-(s * layerDist 𝕋 (L : ℝ) k Ω y c)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set T := univ.filter fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c' with hT
  have hD0 : ∀ p q, 0 ≤ D p q := fun p q ↦ layerDist_nonneg hL0' p q
  have hDt : ∀ p q r, D p r ≤ D p q + D q r := fun p q r ↦
    layerDist_triangle torus_connected hL0' p q r
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF 0)) (Real.exp_pos _)
  -- the decomposition of `F` by the cells
  set g : (ι → ZMod n) → (ι → ZMod n) → E := fun c' z ↦
    if layerCorner L k Ω z = c' then F z else 0 with hg
  have hdec : F = ∑ c' ∈ T, g c' := by
    funext z
    rw [Finset.sum_apply, hg]
    dsimp only
    have hz : layerCorner L k Ω z ∈ T :=
      mem_filter.2 ⟨mem_univ _, layerCorner_layerCorner hL0 hgeom.nested hgeom.block z⟩
    rw [sum_ite_eq]
    simp only [hz, ↓reduceIte]
  have hcell : ∀ c' ∈ T, ‖Ψ (g c')‖ ≤
      c_p * ω * Real.exp (-(δ * D y c')) * (A * Real.exp (-(r * D c' c))) := fun c' hc' ↦ by
    refine hK c' (mem_filter.1 hc').2 (g c') _ (fun z hz ↦ ?_) (fun z ↦ ?_)
    · by_contra h
      exact hz (by simp [hg, h])
    · by_cases h : layerCorner L k Ω z = c'
      · simpa [hg, h] using hF z
      · simp only [hg, h, ↓reduceIte, norm_zero]
        positivity
  have hrs : ∀ c' ∈ T, Real.exp (-(δ * D y c')) * Real.exp (-(r * D c' c)) ≤
      Real.exp (-(δ * D y c')) * Real.exp (-(s * D c' c)) := fun c' _ ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hsr (hD0 c' c)))) (Real.exp_pos _).le
  rw [hdec, map_sum]
  calc ‖∑ c' ∈ T, Ψ (g c')‖
      ≤ ∑ c' ∈ T, c_p * ω * Real.exp (-(δ * D y c')) * (A * Real.exp (-(r * D c' c))) :=
        (norm_sum_le _ _).trans (sum_le_sum hcell)
    _ = c_p * ω * A * ∑ c' ∈ T, Real.exp (-(δ * D y c')) * Real.exp (-(r * D c' c)) := by
        rw [mul_sum]
        exact sum_congr rfl fun c' _ ↦ by ring
    _ ≤ c_p * ω * A * ∑ c' ∈ T, Real.exp (-(δ * D y c')) * Real.exp (-(s * D c' c)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hrs) (by positivity)
    _ ≤ c_p * ω * A * (K * Real.exp (-(s * D y c))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_exp_neg_mul_exp_neg_le_sub T hDt hs y c hκ)
          (by positivity)
    _ = _ := by ring

/-- **The curvature term at a bond** (the order-zero part `𝒦(U) = Δ₁(U) - Δ_c(U)` of the
Weitzenböck formula `half_curl_add_diff_mulVec_apply`, read at one bond): if the plaquettes of `U`
are within `κ₀ ℓ(p)⁻²` of `1`, then `‖(𝒦 u)(x, ν)‖ ≤ ∑_μ κ₀ ℓ(x - e_μ)⁻² ‖u(x + e_ν - e_μ, μ)‖`
(`norm_euclideanField_curvatureTerm_le`; the plaquette based at `x - e_μ` spanned by `μ`, `ν`). -/
theorem norm_euclideanField_curvature_mulVec_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (x, ν)‖ ≤
      ∑ μ, κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 *
        ‖euclideanField u (x + Pi.single ν 1 - Pi.single μ 1, μ)‖ := by
  have hK : euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (x, ν) =
      euclideanField (curvatureTerm (Pi.single · 1) U (fun μ r ↦ u ((r.1, μ), r.2)) ν) x := by
    ext i
    simp only [euclideanField, PiLp.toLp_apply]
    have hc : ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ u)
          ((x, ν), i) =
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ fun r ↦ u ((r.1, ν), r.2)) (x, i) := by
      rw [← sum_ite_component_mul]
      simp only [mulVec, dotProduct, of_apply]
      refine sum_congr rfl fun b' _ ↦ ?_
      simp only [@eq_comm _ ν]
    rw [sub_mulVec, Pi.sub_apply, half_curl_add_diff_mulVec_apply, hc]
    exact add_sub_cancel_left _ _
  rw [hK]
  refine (norm_euclideanField_curvatureTerm_le (Pi.single · 1) U
    (fun μ r ↦ u ((r.1, μ), r.2)) ν x).trans (sum_le_sum fun μ _ ↦ ?_)
  refine mul_le_mul ?_ le_rfl (norm_nonneg _) (by positivity)
  by_cases hμν : μ = ν
  · subst hμν
    have h0 : squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ μ = 1 := by
      simp [squareHolonomy]
    rw [h0]
    simpa using div_nonneg hκ₀ (sq_nonneg (layerScale L k Ω (x - Pi.single μ 1)))
  · exact norm_squareHolonomy_sub_one_le_of_site (fun p hp ↦ by rw [← hp]; exact hU p) hμν

/-- **The curvature term of a decaying field** (the small term of the bootstrap): on a geometry
whose layers grow by at most one per step, if the plaquettes of `U` are within `κ₀ ℓ(p)⁻²` of `1`
and `‖u(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` (`r(z)` the corner of `z`, `r ≥ 0`), then
`‖(𝒦 u)(x, ν)‖ ≤ d L² κ₀ e^{r (2 d + 2)} N e^{-r D(r(x), c)}`, with no scale factor
(`norm_euclideanField_curvature_mulVec_le`; `ℓ(x + e_ν - e_μ) ≤ L ℓ(x - e_μ)`, and the corners of
`x` and of `x + e_ν - e_μ` are within layer distance `2 d + 2`). -/
theorem norm_euclideanField_curvature_mulVec_le_of_decay (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {u : ((ι → ZMod n) × ι) × κ → ℂ} {N : ℝ}
    (hN : 0 ≤ N)
    (hu : ∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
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
  have hterm (μ : ι) : κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 *
      ‖euclideanField u (x + Pi.single ν 1 - Pi.single μ 1, μ)‖ ≤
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
    have hsq : layerScale L k Ω z ^ 2 ≤ (L * layerScale L k Ω y) ^ 2 :=
      pow_le_pow_left₀ (layerScale_pos hL0 z).le hℓz 2
    calc κ₀ / layerScale L k Ω y ^ 2 * ‖euclideanField u (z, μ)‖
        ≤ κ₀ / layerScale L k Ω y ^ 2 * (N * layerScale L k Ω z ^ 2 *
            Real.exp (-(r * D (layerCorner L k Ω z) c))) :=
          mul_le_mul_of_nonneg_left (hu z μ) (by positivity)
      _ ≤ κ₀ / layerScale L k Ω y ^ 2 * (N * (L * layerScale L k Ω y) ^ 2 *
            (Real.exp (r * (2 * Fintype.card ι + 2)) *
              Real.exp (-(r * D (layerCorner L k Ω x) c)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsq hN) hexp
            (Real.exp_pos _).le (by positivity)) (by positivity)
      _ = (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
            Real.exp (-(r * D (layerCorner L k Ω x) c)) := by
          field_simp
  refine (norm_euclideanField_curvature_mulVec_le hκ₀ hU u x ν).trans
    ((sum_le_sum fun μ _ ↦ hterm μ).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The bootstrap for the pointwise value and covariant gradient at a background** ((27.9)
with a small order-zero term `K`: at a background the componentwise scalar Green operator `G_s` is a
matrix on the colour fields, and the curvature term carries no averaging gain): if every component
of `u` is `u_ν = G_s (F - K u)_ν`, `G_s` has the pointwise value and covariant-gradient bounds
(27.1) at `(c_p, δ)` on sources on one cell, `‖F(z, ν)‖ ≤ A e^{-r D(r(z), c)}`, `K` maps every
`u` with `‖u(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` to `‖(K u)(z, ν)‖ ≤ c_K N e^{-r D(r(z), c)}`, and
`c_p κ_r c_K ≤ 1/2` (`2 r ≤ δ`, the counting condition at `r`), then
`‖u(x, ν)‖ ≤ 2 c_p κ_r A ℓ(x)² e^{-r D(r(x), c)}` and
`‖(∇_U u_ν)(x, μ)‖ ≤ 2 c_p κ_r A ℓ(x) e^{-r D(r(x), c)}` (`le_two_mul_of_forall_le_add_mul`;
`norm_le_of_cells` at the output rate `r`). -/
theorem norm_euclideanField_le_of_eq_componentwise_sub (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Gs : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ (Gs *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : 2 * r ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 * (ϱ - 1)) {c : ι → ZMod n}
    {K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {c_K : ℝ} (hcK : 0 ≤ c_K)
    {u : ((ι → ZMod n) × ι) × κ → ℂ}
    (hK : ∀ N : ℝ, 0 ≤ N → (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ν, ‖euclideanField (K *ᵥ u) (z, ν)‖ ≤
        c_K * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hsmall : c_p * layerSumConst (Fintype.card ι) L r * c_K ≤ 1 / 2)
    {F : ((ι → ZMod n) × ι) × κ → ℂ} {A : ℝ}
    (hF : ∀ z ν, ‖euclideanField F (z, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hu : ∀ ν, (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν), s.2)) =
      Gs *ᵥ fun s ↦ (F - K *ᵥ u) ((s.1, ν), s.2))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField u (x, ν)‖ ≤ 2 * c_p * layerSumConst (Fintype.card ι) L r * A *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L r * A * layerScale L k Ω x *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set κr := layerSumConst (Fintype.card ι) L r with hκr
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF 0 ν)) (Real.exp_pos _)
  have hκ : ∀ y, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c'),
      Real.exp (-((δ - r) * D y c')) ≤ κr := fun y ↦
    sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hr (by linarith) hcond y
  have hκ0 : 0 ≤ κr := (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hκ 0)
  -- the field `F - K u` decays when `u` does
  have hW : ∀ N : ℝ, 0 ≤ N → (∀ p : (ι → ZMod n) × ι, ‖euclideanField u p‖ ≤
      N * (layerScale L k Ω p.1 ^ 2 * Real.exp (-(r * D (layerCorner L k Ω p.1) c)))) →
      ∀ z ν', ‖euclideanField (F - K *ᵥ u) (z, ν')‖ ≤
        (A + c_K * N) * Real.exp (-(r * D (layerCorner L k Ω z) c)) := fun N hN hle z ν' ↦ by
    rw [euclideanField_sub, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hF z ν')
      (hK N hN (fun z' μ ↦ (hle (z', μ)).trans_eq (mul_assoc _ _ _).symm) z ν'))
  -- the cell bound of `G_s` read on the fields with values in the colour space
  have hcol : ∀ (g : (ι → ZMod n) → 𝔼) (z : ι → ZMod n),
      euclideanField (fun p : (ι → ZMod n) × κ ↦ g p.1 p.2) z = g z := fun _ _ ↦ rfl
  have hsupp : ∀ c' (g : (ι → ZMod n) → 𝔼), (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') →
      ∀ y : (ι → ZMod n) × κ, g y.1 y.2 ≠ 0 → layerCorner L k Ω y.1 = c' :=
    fun c' g hg y hy ↦ hg y.1 fun h0 ↦ hy (by simp [h0])
  -- the value
  have hval : ∀ N : ℝ, 0 ≤ N → (∀ p : (ι → ZMod n) × ι, ‖euclideanField u p‖ ≤
      N * (layerScale L k Ω p.1 ^ 2 * Real.exp (-(r * D (layerCorner L k Ω p.1) c)))) →
      ∀ p : (ι → ZMod n) × ι, ‖euclideanField u p‖ ≤ (c_p * κr * A + c_p * κr * c_K * N) *
        (layerScale L k Ω p.1 ^ 2 * Real.exp (-(r * D (layerCorner L k Ω p.1) c))) := by
    intro N hN hle p
    let Ψ : ((ι → ZMod n) → 𝔼) →+ 𝔼 := AddMonoidHom.mk'
      (fun g ↦ euclideanField (Gs *ᵥ fun q ↦ g q.1 q.2) p.1) (fun g h ↦ by
        rw [← euclideanField_add, ← mulVec_add]
        rfl)
    have h := norm_le_of_cells hgeom Ψ (by positivity : 0 ≤ layerScale L k Ω p.1 ^ 2) hcp
      (fun c' hc' g M hg hgM ↦ (hG c' hc' (fun q ↦ g q.1 q.2) M (hsupp c' g hg)
        (fun z ↦ (congrArg norm (hcol g z)).trans_le (hgM z)) p.1).1) hr.le le_rfl (hκ _) c
      (F := fun z ↦ euclideanField (F - K *ᵥ u) (z, p.2)) (fun z ↦ hW N hN hle z p.2)
    have hΨ : Ψ (fun z ↦ euclideanField (F - K *ᵥ u) (z, p.2)) = euclideanField u p := by
      change euclideanField (Gs *ᵥ fun s ↦ (F - K *ᵥ u) ((s.1, p.2), s.2)) p.1 = _
      rw [← hu p.2]
      rfl
    rw [hΨ] at h
    exact h.trans_eq (by ring)
  -- the covariant gradient
  have hgrad : ∀ N : ℝ, 0 ≤ N → (∀ p : (ι → ZMod n) × ι, ‖euclideanField u p‖ ≤
      N * (layerScale L k Ω p.1 ^ 2 * Real.exp (-(r * D (layerCorner L k Ω p.1) c)))) →
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
        (c_p * κr * A + c_p * κr * c_K * N) *
          (layerScale L k Ω x * Real.exp (-(r * D (layerCorner L k Ω x) c))) := by
    intro N hN hle μ
    let Ψ : ((ι → ZMod n) → 𝔼) →+ 𝔼 := AddMonoidHom.mk'
      (fun g ↦ euclideanField (torusDiffMatrix U *ᵥ (Gs *ᵥ fun q ↦ g q.1 q.2)) (x, μ))
      (fun g h ↦ by
        rw [← euclideanField_add, ← mulVec_add, ← mulVec_add]
        rfl)
    have h := norm_le_of_cells hgeom Ψ (layerScale_pos hgeom.one_le x).le hcp
      (fun c' hc' g M hg hgM ↦ (hG c' hc' (fun q ↦ g q.1 q.2) M (hsupp c' g hg)
        (fun z ↦ (congrArg norm (hcol g z)).trans_le (hgM z)) x).2 μ) hr.le le_rfl (hκ _) c
      (F := fun z ↦ euclideanField (F - K *ᵥ u) (z, ν)) (fun z ↦ hW N hN hle z ν)
    have hΨ : Ψ (fun z ↦ euclideanField (F - K *ᵥ u) (z, ν)) =
        euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ) := by
      change euclideanField (torusDiffMatrix U *ᵥ
        (Gs *ᵥ fun s ↦ (F - K *ᵥ u) ((s.1, ν), s.2))) (x, μ) = _
      rw [← hu ν]
    rw [hΨ] at h
    exact h.trans_eq (by ring)
  -- the bootstrap
  have hq : c_p * κr * c_K ≤ 1 / 2 := hsmall
  have hb : ∀ p : (ι → ZMod n) × ι, ‖euclideanField u p‖ ≤ (2 * (c_p * κr * A)) *
      (layerScale L k Ω p.1 ^ 2 * Real.exp (-(r * D (layerCorner L k Ω p.1) c))) := fun p ↦
    (le_two_mul_of_forall_le_add_mul (a := fun p ↦ ‖euclideanField u p‖)
      (w := fun p ↦ layerScale L k Ω p.1 ^ 2 * Real.exp (-(r * D (layerCorner L k Ω p.1) c)))
      (fun p ↦ by have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le p.1; positivity)
      (by positivity) (by positivity) hq (fun N hN hle ↦ hval N hN hle) p).trans_eq
      (by ring)
  have hX : 0 ≤ c_p * κr * A := by positivity
  have hqX : c_p * κr * A + c_p * κr * c_K * (2 * (c_p * κr * A)) ≤ 2 * (c_p * κr * A) := by
    have h2 : c_p * κr * c_K * (2 * (c_p * κr * A)) ≤ 1 * (c_p * κr * A) := by
      rw [show c_p * κr * c_K * (2 * (c_p * κr * A)) = (2 * (c_p * κr * c_K)) * (c_p * κr * A)
        by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hX
    linarith
  refine ⟨(hb (x, ν)).trans_eq (by ring), fun μ ↦ (hgrad _ (by positivity) hb μ).trans ?_⟩
  have hw : 0 ≤ layerScale L k Ω x * Real.exp (-(r * D (layerCorner L k Ω x) c)) := by
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
    positivity
  exact (mul_le_mul_of_nonneg_right hqX hw).trans_eq (by ring)

/-- **Reduction of the first two inequalities of CMP 99b (3.42) for `G` at a background**
(REDUCTION; AGAINST THE PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states
(3.42) (p. 397) for `G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the torus, the
plaquettes only, in the
place of (3.35); the premises named first are the weighted `L²` bound of `T⁻¹` and the row-to-cell
bound of `S (M - M_s) S`): for `T = Δ₁(U) + M` read on `BondOn univ κ` and invertible, if `T⁻¹`
obeys the first estimate of (25.17) at rate `t` with constant `C`, the scalar operator
`Δ_U + M_s` (`Δ_U = D(U)ᴴ D(U)`, any matrix `M_s` on the colour fields) has a left inverse `G_s`
with the pointwise value and covariant-gradient bounds (27.1) at `(c_p, δ)`, the rows of
`S (M - M_s ⊗ 1) S` obey the row-to-cell bound (27.5) with constant `v` at rate `μ ≤ t`, and
`c_p κ_{μ/4} d L² κ₀ e^{(μ/4)(2 d + 2)} ≤ 1/2` (`μ/2 ≤ δ`, `(d/2 + 1) θ ≤ μ/4`, the counting
condition at `μ/4`), then for `f` on the cell of a corner `c` with colour vectors of norm at most
`M₀`, `u = T⁻¹ f` read on the bonds has
`‖u(x, ν)‖ ≤ 2 c_p κ_{μ/4} F₀ M₀ ℓ(x)² e^{-(μ/4) D(r(x), c)}` and
`‖(∇_U u_ν)(x, μ')‖ ≤ 2 c_p κ_{μ/4} F₀ M₀ ℓ(x) e^{-(μ/4) D(r(x), c)}`,
`F₀ = 1 + √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2}`: the resolvent identity `u_ν = G_s (F - 𝒦 u)_ν`,
`F = f - (M - M_s ⊗ 1) u` (Weitzenböck), (27.7) for `F` (`norm_euclideanField_mulVec_inv_cell_le`),
the curvature term (`norm_euclideanField_curvature_mulVec_le_of_decay`) and the bootstrap
(`norm_euclideanField_le_of_eq_componentwise_sub`). -/
theorem norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).det)
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {Ms Gs : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hGs : Gs * ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) = 1) {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ (Gs *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {v μ : ℝ} (hv : 0 ≤ v) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (M - of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1)) (hδ : μ / 2 ≤ δ)
    (hsmall : c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2))) ≤ 1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (fun b ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀) *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀) *
        layerScale L k Ω x *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  set Tf := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M
    with hTf
  set Ts := Matrix.submatrix Tf
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) with hTs
  set u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ (Ts⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩ with hu
  set ft : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩ with hft
  set Mc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0 with hMc
  set Δc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.2 = b'.1.2 then
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0 with hΔc
  set Kc := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ - Δc
    with hKc
  set F₁ := √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
    layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) with hF₁
  -- `T u = f` on all bonds
  have hTu : Tf *ᵥ u = ft := by
    funext b
    have h1 : (Ts *ᵥ (Ts⁻¹ *ᵥ f)) ⟨b, Or.inl (mem_univ _)⟩ = f ⟨b, Or.inl (mem_univ _)⟩ := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
    rw [hft]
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
  -- the resolvent identity `u_ν = G_s (F - 𝒦 u)_ν`
  have hres : ∀ ν', (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν'), s.2)) =
      Gs *ᵥ fun s ↦ ((ft - (M - Mc) *ᵥ u) - Kc *ᵥ u) ((s.1, ν'), s.2) := fun ν' ↦ by
    have hsplit : (ft - (M - Mc) *ᵥ u) - Kc *ᵥ u = (Δc + Mc) *ᵥ u := by
      rw [← hTu, ← sub_mulVec, ← sub_mulVec]
      congr 1
      rw [hTf, hKc]
      abel
    rw [hsplit]
    have h2 : (fun s : (ι → ZMod n) × κ ↦ ((Δc + Mc) *ᵥ u) ((s.1, ν'), s.2)) =
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ
          fun s ↦ u ((s.1, ν'), s.2) := by
      funext s
      rw [add_mulVec, Pi.add_apply, hΔc, hMc, hcomp, hcomp, add_mulVec, Pi.add_apply]
    rw [h2, mulVec_mulVec, hGs, one_mulVec]
  -- the forcing `F = f - (M - M_s ⊗ 1) u` decays
  have hW : ∀ z ν', ‖euclideanField (-((M - Mc) *ᵥ u)) (z, ν')‖ ≤
      F₁ * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M₀ := by
    intro z ν'
    have hc' : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) :=
      hcond.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h := norm_euclideanField_mulVec_inv_cell_le hgeom hϱ hsep hC hL2 hv hμ hμt hV hθ hc'
      hc hf hM z ν'
    have hneg : euclideanField (-((M - Mc) *ᵥ u)) (z, ν') =
        -euclideanField ((M - Mc) *ᵥ u) (z, ν') := rfl
    rw [hneg, norm_neg]
    exact h
  have hF : ∀ z ν', ‖euclideanField (ft - (M - Mc) *ᵥ u) (z, ν')‖ ≤
      (1 + F₁) * M₀ * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν'
    rw [sub_eq_add_neg]
    refine (norm_euclideanField_add_le_of_cell (fun b hb ↦ hf _ hb) hM hW z ν').trans_eq ?_
    ring
  have hB := norm_euclideanField_le_of_eq_componentwise_sub hgeom hϱ hsep hcp hG
    (by positivity : 0 < μ / 4) (by linarith) hcond (by positivity)
    (fun N hN hle z ν' ↦ norm_euclideanField_curvature_mulVec_le_of_decay hgeom hadj hκ₀ hU
      (by positivity) hN hle z ν') hsmall hF hres x ν
  exact hB

omit [DecidableEq κ] in
/-- **A local part of the mass maps decaying fields to decaying fields** (the witness of the decay
premise on `M_loc` of `norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds_local`, the
estimate of `norm_euclideanField_curvature_mulVec_le_of_decay` for any local matrix): if the entries
of `M_loc` vanish between bonds whose corners are at layer distance more than `R`, and every row has
`∑_{b'} ‖M_loc(b, b')‖ ℓ(b')² ≤ e` (the row sums of `M_loc S²`; at the print's `Δ'(U)` of CMP 99b
(3.10), `hessianCurlDefect` of a background `W`, both are theorems: locality `R = 2 d + 2`
(`layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero`) and `e = 384 (d - 1) #κ L² κ₁`
under `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` (`sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul`), from
the entries of `Δ'` (`norm_hessianCurlDefect_apply_le_sum_plaquette`)), then a field with `‖w(z, μ)‖
≤ N ℓ(z)² e^{-r D(r(z), c)}` (`r ≥ 0`) is mapped to one with `‖(M_loc w)(z, ν)‖ ≤ |κ| e e^{r R} N
e^{-r D(r(z), c)}`, with no scale factor. -/
theorem norm_euclideanField_mulVec_le_of_decay_of_local
    {Mloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {R e : ℝ}
    (hsupp : ∀ b b', Mloc b b' ≠ 0 →
      layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ R)
    (hrow : ∀ b, ∑ b', ‖Mloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {N : ℝ} (hN : 0 ≤ N)
    {w : ((ι → ZMod n) × ι) × κ → ℂ}
    (hw : ∀ z μ, ‖euclideanField w (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (z : ι → ZMod n) (ν : ι) :
    ‖euclideanField (Mloc *ᵥ w) (z, ν)‖ ≤
      Fintype.card κ * e * Real.exp (r * R) * N *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  have hDt : ∀ p q s, D p s ≤ D p q + D q s := fun p q s ↦
    layerDist_triangle torus_connected hL0' p q s
  have hX : 0 ≤ Real.exp (r * R) * N * Real.exp (-(r * D (layerCorner L k Ω z) c)) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hN) (Real.exp_pos _).le
  have hentry : ∀ i : κ, ‖(Mloc *ᵥ w) ((z, ν), i)‖ ≤
      e * (Real.exp (r * R) * N * Real.exp (-(r * D (layerCorner L k Ω z) c))) := by
    intro i
    have hterm : ∀ b', ‖Mloc ((z, ν), i) b' * w b'‖ ≤ ‖Mloc ((z, ν), i) b'‖ *
        layerScale L k Ω b'.1.1 ^ 2 *
          (Real.exp (r * R) * N * Real.exp (-(r * D (layerCorner L k Ω z) c))) := by
      intro b'
      rw [norm_mul]
      by_cases h0 : Mloc ((z, ν), i) b' = 0
      · simp [h0]
      have hd : D (layerCorner L k Ω z) (layerCorner L k Ω b'.1.1) ≤ R := hsupp ((z, ν), i) b' h0
      have hwb : ‖w b'‖ ≤ N * layerScale L k Ω b'.1.1 ^ 2 *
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
      calc ‖Mloc ((z, ν), i) b'‖ * ‖w b'‖
          ≤ ‖Mloc ((z, ν), i) b'‖ * (N * layerScale L k Ω b'.1.1 ^ 2 *
              (Real.exp (r * R) * Real.exp (-(r * D (layerCorner L k Ω z) c)))) :=
            mul_le_mul_of_nonneg_left (hwb.trans (mul_le_mul_of_nonneg_left hexp
              (mul_nonneg hN (sq_nonneg _)))) (norm_nonneg _)
        _ = _ := by ring
    calc ‖(Mloc *ᵥ w) ((z, ν), i)‖ = ‖∑ b', Mloc ((z, ν), i) b' * w b'‖ := rfl
      _ ≤ ∑ b', ‖Mloc ((z, ν), i) b' * w b'‖ := norm_sum_le _ _
      _ ≤ ∑ b', ‖Mloc ((z, ν), i) b'‖ * layerScale L k Ω b'.1.1 ^ 2 *
            (Real.exp (r * R) * N * Real.exp (-(r * D (layerCorner L k Ω z) c))) :=
          sum_le_sum fun b' _ ↦ hterm b'
      _ = (∑ b', ‖Mloc ((z, ν), i) b'‖ * layerScale L k Ω b'.1.1 ^ 2) *
            (Real.exp (r * R) * N * Real.exp (-(r * D (layerCorner L k Ω z) c))) := by
          rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow ((z, ν), i)) hX
  calc ‖euclideanField (Mloc *ᵥ w) (z, ν)‖ ≤ ∑ i, ‖(Mloc *ᵥ w) ((z, ν), i)‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun i _ ↦ norm_nonneg _, ?_⟩
        exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    _ ≤ ∑ _i : κ, e * (Real.exp (r * R) * N * Real.exp (-(r * D (layerCorner L k Ω z) c))) :=
        sum_le_sum fun i _ ↦ hentry i
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **Reduction of the first two inequalities of CMP 99b (3.42) for `G` at a background, with the
local part of the mass absorbed in the bootstrap** (REDUCTION at one geometry (premises named); the
FIXED ROUTE: AGAINST THE PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3,
p. 399, states (3.42) (p. 397) for `G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the
torus, the plaquettes only, in the place of (3.35); the premises named first are the weighted `L²`
bound of `T⁻¹`, the row-to-cell bound (a') of `S (M - M_loc - M_s ⊗ 1) S` and the decay bound of a
LOCAL part `M_loc`): as `norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds`, but the mass
part is split as `M - M_s ⊗ 1 = (M - M_loc - M_s ⊗ 1) + M_loc`, the row-to-cell bound (a') is asked
only of the first (the part with an averaging gain, the print's `Δ'_π` via `G' R D*`, (3.120)), and
the local part `M_loc` (the print's `Δ'(U)` of (3.10), which does not meet (a') uniformly in the
depth) only maps every field with `‖w(z, μ)‖ ≤ N ℓ(z)² e^{-(μ/4) D(r(z), c')}` to one with
`‖(M_loc w)(z, ν)‖ ≤ c_loc N e^{-(μ/4) D(r(z), c')}`; it is absorbed in the bootstrap next to the
curvature term `𝒦(U)` under the smallness `c_p κ_{μ/4} (d L² κ₀ e^{(μ/4)(2 d + 2)} + c_loc) ≤ 1/2`.
The bounds are those of that theorem: `‖u(x, ν)‖ ≤ 2 c_p κ_{μ/4} F₀ M₀ ℓ(x)² e^{-(μ/4) D(r(x), c)}`
and the same with `ℓ(x)` for `∇_U`, `F₀ = 1 + √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2}`, `v` the
constant of (a') for the averaged part only (`norm_euclideanField_mulVec_inv_cell_le`,
`norm_euclideanField_curvature_mulVec_le_of_decay`, `norm_euclideanField_le_of_eq_componentwise_sub`
with `K = 𝒦(U) + M_loc`). -/
theorem norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds_local [Nonempty ι]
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
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {Ms Gs : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hGs : Gs * ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) = 1) {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ (Gs *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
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
      (∀ z μ', ‖euclideanField w (z, μ')‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c'))) →
      ∀ z ν', ‖euclideanField (Mloc *ᵥ w) (z, ν')‖ ≤
        c_loc * N * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c')))
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1)) (hδ : μ / 2 ≤ δ)
    (hsmall : c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) + c_loc) ≤
        1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (fun b ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀) *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀) *
        layerScale L k Ω x *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  set Tf := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M
    with hTf
  set Ts := Matrix.submatrix Tf
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) with hTs
  set u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ (Ts⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩ with hu
  set ft : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩ with hft
  set Mc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0 with hMc
  set Δc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.2 = b'.1.2 then
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0 with hΔc
  set Kc := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ - Δc
    with hKc
  set F₁ := √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
    layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) with hF₁
  -- `T u = f` on all bonds
  have hTu : Tf *ᵥ u = ft := by
    funext b
    have h1 : (Ts *ᵥ (Ts⁻¹ *ᵥ f)) ⟨b, Or.inl (mem_univ _)⟩ = f ⟨b, Or.inl (mem_univ _)⟩ := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
    rw [hft]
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
  -- the resolvent identity `u_ν = G_s (F - 𝒦 u)_ν`
  have hres : ∀ ν', (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν'), s.2)) =
      Gs *ᵥ fun s ↦ ((ft - (M - Mloc - Mc) *ᵥ u) - (Kc + Mloc) *ᵥ u) ((s.1, ν'), s.2) :=
        fun ν' ↦ by
    have hsplit : (ft - (M - Mloc - Mc) *ᵥ u) - (Kc + Mloc) *ᵥ u = (Δc + Mc) *ᵥ u := by
      rw [← hTu, ← sub_mulVec, ← sub_mulVec]
      congr 1
      rw [hTf, hKc]
      abel
    rw [hsplit]
    have h2 : (fun s : (ι → ZMod n) × κ ↦ ((Δc + Mc) *ᵥ u) ((s.1, ν'), s.2)) =
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ
          fun s ↦ u ((s.1, ν'), s.2) := by
      funext s
      rw [add_mulVec, Pi.add_apply, hΔc, hMc, hcomp, hcomp, add_mulVec, Pi.add_apply]
    rw [h2, mulVec_mulVec, hGs, one_mulVec]
  -- the forcing `F = f - (M - M_s ⊗ 1) u` decays
  have hW : ∀ z ν', ‖euclideanField (-((M - Mloc - Mc) *ᵥ u)) (z, ν')‖ ≤
      F₁ * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M₀ := by
    intro z ν'
    have hc' : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) :=
      hcond.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h := norm_euclideanField_mulVec_inv_cell_le hgeom hϱ hsep hC hL2 hv hμ hμt hV hθ hc'
      hc hf hM z ν'
    have hneg : euclideanField (-((M - Mloc - Mc) *ᵥ u)) (z, ν') =
        -euclideanField ((M - Mloc - Mc) *ᵥ u) (z, ν') := rfl
    rw [hneg, norm_neg]
    exact h
  have hF : ∀ z ν', ‖euclideanField (ft - (M - Mloc - Mc) *ᵥ u) (z, ν')‖ ≤
      (1 + F₁) * M₀ * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν'
    rw [sub_eq_add_neg]
    refine (norm_euclideanField_add_le_of_cell (fun b hb ↦ hf _ hb) hM hW z ν').trans_eq ?_
    ring
  have hB := norm_euclideanField_le_of_eq_componentwise_sub hgeom hϱ hsep hcp hG
    (by positivity : 0 < μ / 4) (by linarith) hcond (add_nonneg (by positivity) hcloc)
    (fun N hN hle z ν' ↦ by
      rw [add_mulVec, euclideanField_add]
      exact (norm_add_le _ _).trans ((add_le_add
        (norm_euclideanField_curvature_mulVec_le_of_decay hgeom hadj hκ₀ hU (by positivity) hN hle
          z ν') (hloc c N hN u hle z ν')).trans_eq (by ring))) hsmall hF hres x ν
  exact hB

/-- **The rows of `B J Bᴴ` from the rows of `B` and the blocks of `J` and `B`** (the counting of
(27.3), for any `B` and `J`; at a background the row bound of `B` is to come from the
covariant gradient bound of the scalar Green operator): if
the row of `B` at the bond `(x, ν)` maps a coarse field `v` to a colour vector of norm at most
`∑_c c_p ℓ(x)² ℓ(c)^{-(d+4)/2} e^{-δ D(y, c)} ‖v_c‖`, `|J|(c, c') ≤ c_K e^{-λ_K D(c, c')}` and
`|B|(z, c) ≤ b_g e^{-r_B D(z, c)}` between corners, then for `8 μ ≤ δ`, `(d/2 + 2) θ ≤ δ / 2`,
`2 μ ≤ λ_K`, `2 μ ≤ r_B` and the counting condition at `μ` the row of `B J Bᴴ` at `(x, ν)` maps a
`1`-form `w` to a colour vector of norm at most `p_∞ ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`,
`p_∞ = c_p L^{(d+4)/2} c_K b_g κ_μ²` (the constant of
`norm_euclideanField_scale_landau_mulVec_le`, whose proof this is with the row of `B` a premise). -/
theorem norm_euclideanField_mul_mul_conjTranspose_mulVec_le_of_rows [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {c_p δ c_K lamK b_g r_B μ : ℝ} (hcp : 0 ≤ c_p) (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hμ : 0 < μ) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2)
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1))
    {B : Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω univ κ) ℂ}
    {J : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ}
    (hrow : ∀ (v : CornerIndex L k Ω univ κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField (B *ᵥ v) (x, ν)‖ ≤
        ∑ c, c_p * layerScale L k Ω x ^ 2 *
          (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) *
          √(∑ c' ∈ univ.filter (fun c' : CornerIndex L k Ω univ κ ↦ c'.1.1 = c), ‖v c'‖ ^ 2))
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1) J c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1) B y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((B * J * Bᴴ) *ᵥ w) (x, ν)‖ ≤
      c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
        layerSumConst (Fintype.card ι) L μ ^ 2 * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x
  set T := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c with hT
  set θ := Real.log L / (ϱ - 1)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set u := Bᴴ *ᵥ w
  set v := J *ᵥ u
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
    layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  set Nu : (ι → ZMod n) → ℝ := fun c ↦ √(∑ c' ∈ univ.filter (fun c' : CornerIndex L k Ω univ κ ↦
    c'.1.1 = c), ‖u c'‖ ^ 2) with hNu
  set Nv : (ι → ZMod n) → ℝ := fun c ↦ √(∑ c' ∈ univ.filter (fun c' : CornerIndex L k Ω univ κ ↦
    c'.1.1 = c), ‖v c'‖ ^ 2) with hNv
  have hcorner : ∀ c, c ∉ T → ∀ c' : CornerIndex L k Ω univ κ, c'.1.1 ≠ c := fun c hc c' h ↦
    hc (mem_filter.2 ⟨mem_univ _, h ▸ c'.2.1⟩)
  have hNv0 : ∀ c, c ∉ T → Nv c = 0 := fun c hc ↦ by
    simp only [hNv, filter_false_of_mem fun c' _ ↦ hcorner c hc c', sum_empty, Real.sqrt_zero]
  have hNu0 : ∀ c, c ∉ T → Nu c = 0 := fun c hc ↦ by
    simp only [hNu, filter_false_of_mem fun c' _ ↦ hcorner c hc c', sum_empty, Real.sqrt_zero]
  have hNw0 : ∀ z, z ∉ T → Nw z = 0 := fun z hz ↦ by
    have : ∀ b : ((ι → ZMod n) × ι) × κ, layerCorner L k Ω b.1.1 ≠ z := fun b h ↦
      hz (mem_filter.2 ⟨mem_univ _, h ▸ layerCorner_layerCorner hL0 hgeom.nested hgeom.block _⟩)
    simp only [hNw, filter_false_of_mem fun b _ ↦ this b, sum_empty, Real.sqrt_zero]
  have hD0 : ∀ p q, 0 ≤ D p q := fun p q ↦ layerDist_nonneg hL0' p q
  have hDs : ∀ p q, D p q = D q p := fun p q ↦ layerDist_comm hL0' p q
  have hDt : ∀ p q r, D p r ≤ D p q + D q r := fun p q r ↦
    layerDist_triangle torus_connected hL0' p q r
  have hℓ : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  have hNvle : ∀ c, Nv c ≤ ∑ c' ∈ T, c_K * Real.exp (-(lamK * D c c')) * Nu c' := fun c ↦ by
    refine (Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul (fun i : CornerIndex L k Ω univ κ ↦
      i.1.1) (fun i : CornerIndex L k Ω univ κ ↦ i.1.1) J u c).trans ?_
    rw [← sum_filter_of_ne (p := fun c' ↦ layerCorner L k Ω c' = c') fun c' _ h ↦ by
      by_contra hc'
      exact h (mul_eq_zero_of_right _ (hNu0 c' (by simpa [hT] using hc')))]
    exact sum_le_sum fun c' _ ↦ mul_le_mul_of_nonneg_right (hJ c c') (Real.sqrt_nonneg _)
  have hNule : ∀ c' ∈ T, Nu c' ≤ ∑ z ∈ T, b_g * Real.exp (-(r_B * D z c')) * Nw z :=
    fun c' hc' ↦ by
    refine (Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul (fun i : CornerIndex L k Ω univ κ ↦
      i.1.1) (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) Bᴴ w c').trans ?_
    rw [← sum_filter_of_ne (p := fun z ↦ layerCorner L k Ω z = z) fun z _ h ↦ by
      by_contra hz
      exact h (mul_eq_zero_of_right _ (hNw0 z (by simpa [hT] using hz)))]
    refine sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Matrix.l2_blockNorm_conjTranspose]
    exact hB z c' (mem_filter.1 hz).2 (mem_filter.1 hc').2
  have hsrc : ∀ c ∈ T, c_p * layerScale L k Ω x ^ 2 *
      (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
      Real.exp (-(δ * D y c)) ≤ c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        Real.exp (-((δ - ((Fintype.card ι : ℝ) / 2 + 2) * θ) * D y c)) := fun c hc ↦ by
    have hc0 := layerScale_pos (n := n) (k := k) (Ω := Ω) hL0 c
    have hratio : layerScale L k Ω x ≤ L * Real.exp (θ * D y c) * layerScale L k Ω c := by
      have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep c y
      have hy : layerScale L k Ω y = layerScale L k Ω x := layerScale_layerCorner hgeom x
      have hd : layerDist 𝕋 (L : ℝ) k Ω c y = D y c := hDs c y
      rw [hy, hd] at h
      calc layerScale L k Ω x ≤ L * layerScale L k Ω c * Real.exp (θ * D y c) := h
        _ = L * Real.exp (θ * D y c) * layerScale L k Ω c := by ring
    have h1 := sq_mul_inv_sqrt_pow_le_of_le hℓ hc0 (by positivity) hratio (Fintype.card ι)
    rw [sqrt_mul_exp_pow_add_four hL0'] at h1
    calc c_p * layerScale L k Ω x ^ 2 * (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          Real.exp (-(δ * D y c))
        = c_p * (layerScale L k Ω x ^ 2 *
          (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹) *
          Real.exp (-(δ * D y c)) := by ring
      _ ≤ c_p * (√((L : ℝ) ^ (Fintype.card ι + 4)) *
          Real.exp (((Fintype.card ι : ℝ) / 2 + 2) * (θ * D y c)) *
          (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹) * Real.exp (-(δ * D y c)) := by gcongr
      _ = _ := by
        rw [show -((δ - ((Fintype.card ι : ℝ) / 2 + 2) * θ) * D y c) =
          ((Fintype.card ι : ℝ) / 2 + 2) * (θ * D y c) + -(δ * D y c) by ring, Real.exp_add]
        ring
  set A := c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹
  set a₁ := δ - ((Fintype.card ι : ℝ) / 2 + 2) * θ
  have hA : 0 ≤ A := by positivity
  have ha₁ : 2 * μ ≤ a₁ := by simp only [a₁]; linarith
  have hNw' : ∀ z, 0 ≤ Nw z := fun z ↦ Real.sqrt_nonneg _
  have hκ : ∀ y', ∑ c ∈ T, Real.exp (-(μ * D y' c)) ≤ layerSumConst (Fintype.card ι) L μ :=
    fun y' ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hμ le_rfl hcond y'
  have hchain := sum_sum_sum_exp_chain_le hD0 hDs hDt T hμ.le ha₁ hlamK hrB hκ hNw' y
  refine (hrow v x ν).trans ?_
  calc ∑ c, c_p * layerScale L k Ω x ^ 2 *
        (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ * Real.exp (-(δ * D y c)) *
          Nv c
      = ∑ c ∈ T, c_p * layerScale L k Ω x ^ 2 *
        (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ * Real.exp (-(δ * D y c)) *
          Nv c := by
        refine (sum_filter_of_ne fun c _ h ↦ ?_).symm
        by_contra hc
        exact h (by rw [hNv0 c (by simpa [hT] using hc), mul_zero])
    _ ≤ ∑ c ∈ T, A * Real.exp (-(a₁ * D y c)) * ∑ c' ∈ T, c_K * Real.exp (-(lamK * D c c')) *
          ∑ z ∈ T, b_g * Real.exp (-(r_B * D z c')) * Nw z := by
        refine sum_le_sum fun c hc ↦ mul_le_mul (hsrc c hc) ((hNvle c).trans
          (sum_le_sum fun c' hc' ↦ mul_le_mul_of_nonneg_left (hNule c' hc') (by positivity)))
          (Real.sqrt_nonneg _) (by positivity)
    _ = A * c_K * b_g * ∑ c ∈ T, ∑ c' ∈ T, ∑ z ∈ T, Real.exp (-(a₁ * D y c)) *
          Real.exp (-(lamK * D c c')) * Real.exp (-(r_B * D z c')) * Nw z := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun c' _ ↦ ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun z _ ↦ by ring
    _ ≤ A * c_K * b_g * (layerSumConst (Fintype.card ι) L μ ^ 2 *
          ∑ z ∈ T, Real.exp (-(μ * D y z)) * Nw z) :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
    _ = _ := by
        rw [sum_filter_of_ne fun z _ h ↦ by
          by_contra hz
          exact h (by rw [hNw0 z (by simpa [hT] using hz), mul_zero])]
        simp only [A]
        ring

/-- **Reduction of (27.2) at a background to the covariant gradient bound of the scalar Green
operator** (for a cell kernel of contractions `Mk`, `‖Mk c x‖ ≤ 1`, at every unitary field `U`):
if `G = (Dᴴ D + Q'ᴴ W Q')⁻¹`, `Q'` the cell kernel matrix of `Mk`, has the covariant gradient bound
`‖(D_U G g)(x, μ)‖ ≤ c_p ℓ(x) e^{-δ D(y, c)} m` for every source `g` on the cell of a corner `c`
with colour vectors of norm at most `m` (`y` the corner of `x`), then the row of
`B = S D G' Q'ᴴ ℓ^{-(d+4)/2}` at the bond `(x, μ)` maps a coarse field `v` to a colour vector of
norm at most `∑_c c_p ℓ(x)² ℓ(c)^{-(d+4)/2} e^{-δ D(y, c)} ‖v_c‖`, `v_c` the coordinates of `v` at
the corner `c`: the source `Q'ᴴ ℓ^{-(d+4)/2} v_c` lives on the cell of `c` with colour vectors
`Mk(c, z)⋆ ℓ(c)^{-(d+4)/2} v_c` (`euclideanField_conjTranspose_cellKernelMatrix_mulVec`). At
`U = 1` and the axial cell sums this is the premise of
`norm_euclideanField_scale_torusDiff_inv_averageOn_mulVec_le`. -/
theorem norm_euclideanField_scale_torusDiff_inv_averageOn_cellKernel_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) (a : ℝ)
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) →
      ∀ (x : ι → ZMod n) (μ : ι), ‖euclideanField (torusDiffMatrix U *ᵥ
        ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * m)
    (v : CornerIndex L k Ω univ κ → ℂ) (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (torusDiffMatrix U).submatrix id Subtype.val *
        (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
        (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
        diagonal fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹ :
        Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω univ κ) ℂ) *ᵥ v) (x, μ)‖ ≤
      ∑ c, c_p * layerScale L k Ω x ^ 2 *
        (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) *
        √(∑ c' ∈ univ.filter (fun c' : CornerIndex L k Ω univ κ ↦ c'.1.1 = c), ‖v c'‖ ^ 2) := by
  classical
  set Q := cellKernelMatrix L k Ω Mk with hQdef
  set G := (multiscaleOperator L k Ω U Q a)⁻¹ with hGdef
  set vc : (ι → ZMod n) → CornerIndex L k Ω univ κ → ℂ := fun c c' ↦
    if c'.1.1 = c then v c' else 0 with hvc
  have hv : v = ∑ c, vc c := by
    funext c'
    rw [Finset.sum_apply]
    simp only [hvc]
    exact (Fintype.sum_ite_eq c'.1.1 fun _ ↦ v c').symm
  have hX : ∀ h : (ι → ZMod n) × κ → ℂ,
      (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ) *ᵥ (fun y ↦ h y.1) = torusDiffMatrix U *ᵥ h := fun h ↦ by
    funext b
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      _ _ fun _ ↦ rfl
  have hGon : ∀ h : (ι → ZMod n) × κ → ℂ,
      (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ (fun y ↦ h y.1) = fun y ↦ (G *ᵥ h) y.1 :=
    fun h ↦ by
    let e : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ≃
        (ι → ZMod n) × κ := Equiv.subtypeUnivEquiv (fun x ↦ mem_univ x.1)
    change ((multiscaleOperator L k Ω U Q a).submatrix e e)⁻¹ *ᵥ (h ∘ e) = _
    rw [inv_submatrix_equiv, submatrix_mulVec_equiv]
    rfl
  conv_lhs => rw [hv, mulVec_sum, euclideanField_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
  by_cases hc : layerCorner L k Ω c = c
  swap
  · have h0 : vc c = 0 := by
      funext c'
      have hne : c'.1.1 ≠ c := fun h ↦ hc (h ▸ c'.2.1)
      simp [hvc, hne]
    rw [h0, mulVec_zero]
    have hz : euclideanField (0 : ((ι → ZMod n) × ι) × κ → ℂ) (x, μ) = 0 := by
      ext i
      simp [euclideanField]
    rw [hz, norm_zero]
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
    positivity
  set e : κ → CornerIndex L k Ω univ κ := fun j ↦ ⟨(c, j), hc, mem_univ c⟩ with he
  have heinj : Function.Injective e := fun j j' h ↦ by
    have := congrArg (fun c' : CornerIndex L k Ω univ κ ↦ c'.1.2) h
    simpa [he] using this
  have hfilt : univ.filter (fun c' : CornerIndex L k Ω univ κ ↦ c'.1.1 = c) =
      univ.map ⟨e, heinj⟩ := by
    ext c'
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      exact ⟨c'.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩
    · rintro ⟨j, rfl⟩
      rfl
  set w : (ι → ZMod n) × κ → ℂ := fun r ↦
    if r.1 = c then ((Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)) : ℂ))⁻¹ * v (e r.2)
    else 0 with hw
  set g := Qᴴ *ᵥ w with hg
  have hA : (averageOn univ L k Ω Q)ᴴ *ᵥ (diagonal (fun i : CornerIndex L k Ω univ κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) *ᵥ vc c) =
      fun y ↦ g y.1 := by
    funext y
    rw [show diagonal (fun i : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) *ᵥ vc c =
        fun i ↦ (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹ * vc c i from
      funext fun i ↦ mulVec_diagonal _ _ i]
    simp only [hg, mulVec, dotProduct, conjTranspose_apply, averageOn, submatrix_apply]
    have hzero : ∀ c' ∈ (univ : Finset (CornerIndex L k Ω univ κ)), c' ∉ univ.map ⟨e, heinj⟩ →
        star (Q c'.1 y.1) *
          ((Real.sqrt (layerScale L k Ω c'.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹ * vc c c') = 0 :=
      fun c' _ h ↦ by
      have hne : c'.1.1 ≠ c := fun h' ↦ h (hfilt ▸ mem_filter.2 ⟨mem_univ _, h'⟩)
      simp [hvc, hne]
    refine (sum_subset (subset_univ _) hzero).symm.trans ?_
    rw [sum_map, Fintype.sum_prod_type,
      sum_eq_single c (fun z _ hz ↦ sum_eq_zero fun j _ ↦ by simp [hw, hz]) (by simp)]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [hvc, hw, he]
  have hB : (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (torusDiffMatrix U).submatrix id Subtype.val *
        (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *
        (averageOn univ L k Ω Q)ᴴ *
        diagonal (fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) :
        Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω univ κ) ℂ) *ᵥ vc c =
      fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * (torusDiffMatrix U *ᵥ (G *ᵥ g)) b := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hA, hGon, hX]
    funext b
    exact mulVec_diagonal _ _ b
  rw [hB]
  have hsmul : euclideanField (fun b : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω b.1.1 : ℂ) * (torusDiffMatrix U *ᵥ (G *ᵥ g)) b) (x, μ) =
      (layerScale L k Ω x : ℂ) • euclideanField (torusDiffMatrix U *ᵥ (G *ᵥ g)) (x, μ) := by
    ext i
    simp [euclideanField]
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hσ0 : 0 ≤ Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)) := Real.sqrt_nonneg _
  set m := (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
    √(∑ c' ∈ univ.filter (fun c' : CornerIndex L k Ω univ κ ↦ c'.1.1 = c), ‖v c'‖ ^ 2) with hm
  have hwc : ∀ z, ‖euclideanField w z‖ ≤ m := fun z ↦ by
    by_cases hz : z = c
    · rw [hz]
      have h1 : euclideanField w c = ((Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)) :
          ℂ))⁻¹ • WithLp.toLp 2 (fun j ↦ v (e j)) := by
        ext j
        simp [euclideanField, hw]
      rw [h1, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ0, hm,
        EuclideanSpace.norm_eq, hfilt, sum_map]
      exact le_rfl
    · have h1 : euclideanField w z = 0 := by
        ext j
        simp [euclideanField, hw, hz]
      rw [h1, norm_zero, hm]
      positivity
  have hgc : ∀ z, euclideanField g z = star (Mk (layerCorner L k Ω z) z)
      (euclideanField w (layerCorner L k Ω z)) := fun z ↦
    euclideanField_conjTranspose_cellKernelMatrix_mulVec w z
  have hsupp : ∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c := fun y hy ↦ by
    by_contra hne
    have h1 : euclideanField w (layerCorner L k Ω y.1) = 0 := by
      ext j
      simp [euclideanField, hw, hne]
    have h2 := hgc y.1
    rw [h1, map_zero] at h2
    exact hy (by simpa [euclideanField] using congrArg (fun F : 𝔼 ↦ F y.2) h2)
  have hnorm : ∀ z, ‖euclideanField g z‖ ≤ m := fun z ↦ by
    rw [hgc z]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    exact (mul_le_mul (hMk _ z) (hwc _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hgrad := hG c hc g m hsupp hnorm x μ
  rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
  calc layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ (G *ᵥ g)) (x, μ)‖
      ≤ layerScale L k Ω x * (c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) * m) :=
        mul_le_mul_of_nonneg_left hgrad hℓ.le
    _ = _ := by
        rw [hm]
        ring

/-- **The componentwise scalar cell mass of a cell kernel at a background** ((27.4), the scalar
cell mass, for a cell kernel of contractions at every unitary field): the row at the bond `(x, ν)`
of `S M_s S`, `M_s = [ν = ν'] Q'ᴴ W_a Q'` (`Q'` the cell kernel matrix of `Mk`, `‖Mk c x‖ ≤ 1`,
`W_a = cellWeight`, coupling `a ≥ 0`), maps a `1`-form `w` to a colour vector of norm at most
`a ℓ(x)^{-d/2} ‖w_y‖`, `y` the corner of `x`: the scalar row bound
`norm_euclideanField_cellKernelMatrix_mass_mulVec_le` on the cell of `x` (`ℓ` is constant on a
cell, which has `ℓ^d` sites). The case `U = 1` and the axial cell sums is
`norm_euclideanField_scale_cellMass_scale_mulVec_le`. -/
theorem norm_euclideanField_scale_cellKernelMass_scale_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
          ((cellKernelMatrix L k Ω Mk)ᴴ *
            diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
            cellKernelMatrix L k Ω Mk : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
            (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      a * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
          layerCorner L k Ω b.1.1 = layerCorner L k Ω x), ‖w b‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  set y := layerCorner L k Ω x with hydef
  set C := univ.filter fun z : ι → ZMod n ↦ layerCorner L k Ω z = y with hCdef
  set Ms := ((cellKernelMatrix L k Ω Mk)ᴴ *
    diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
    cellKernelMatrix L k Ω Mk : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) with hMs
  have hℓ := layerScale_pos (n := n) (k := k) (Ω := Ω) hL x
  have hℓy : layerScale L k Ω y = layerScale L k Ω x := layerScale_layerCorner hgeom x
  have hrow : euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (layerScale L k Ω b.1.1 : ℂ)) *
        (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν) =
      (layerScale L k Ω x : ℂ) • euclideanField (Ms *ᵥ fun s : (ι → ZMod n) × κ ↦
        (layerScale L k Ω s.1 : ℂ) * w ((s.1, ν), s.2)) x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    change ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          ((x, ν), i) = (layerScale L k Ω x : ℂ) * (Ms *ᵥ fun s : (ι → ZMod n) × κ ↦
        (layerScale L k Ω s.1 : ℂ) * w ((s.1, ν), s.2)) (x, i)
    simp only [mulVec, dotProduct, mul_diagonal, diagonal_mul, of_apply, Fintype.sum_prod_type,
      mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [sum_eq_single ν (fun μ _ hμ ↦ sum_eq_zero fun j _ ↦ by simp [Ne.symm hμ]) (by simp)]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [ite_true]
    ring
  rw [hrow, norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
  have hmass := norm_euclideanField_cellKernelMatrix_mass_mulVec_le (L := L) (k := k) (Ω := Ω)
    hMk (cellWeight L k Ω a) (fun s : (ι → ZMod n) × κ ↦
      (layerScale L k Ω s.1 : ℂ) * w ((s.1, ν), s.2)) x
  dsimp only at hmass
  have hcard : (C.card : ℝ) = layerScale L k Ω x ^ Fintype.card ι := by
    rw [← hℓy]
    exact card_filter_layerCorner_eq hL hgeom.pow_dvd hgeom.nested hgeom.block
      (layerCorner_layerCorner hL hgeom.nested hgeom.block x)
  have hef : ∀ z, euclideanField (fun s : (ι → ZMod n) × κ ↦
      (layerScale L k Ω s.1 : ℂ) * w ((s.1, ν), s.2)) z =
      (layerScale L k Ω z : ℂ) • euclideanField w (z, ν) := fun z ↦ by
    ext j
    simp [euclideanField]
  have hfib : ∑ z ∈ C, ‖euclideanField w (z, ν)‖ ^ 2 ≤ ∑ b ∈ univ.filter
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = y), ‖w b‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, euclideanField]
    rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_le_sum fun z _ ↦ ?_
    split_ifs with hz
    · exact single_le_sum (f := fun μ ↦ ∑ i, ‖w ((z, μ), i)‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ ν)
    · simp
  have hsum : ∑ z ∈ C, ‖euclideanField (fun s : (ι → ZMod n) × κ ↦
      (layerScale L k Ω s.1 : ℂ) * w ((s.1, ν), s.2)) z‖ ^ 2 =
      layerScale L k Ω x ^ 2 * ∑ z ∈ C, ‖euclideanField w (z, ν)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    have hℓz : layerScale L k Ω z = layerScale L k Ω x := by
      rw [← layerScale_layerCorner hgeom z, (mem_filter.1 hz).2, hℓy]
    rw [hef z, norm_smul, Complex.norm_real, Real.norm_of_nonneg (layerScale_pos hL z).le, hℓz]
    ring
  have hW : cellWeight L k Ω a y = a / layerScale L k Ω x ^ (2 + Fintype.card ι) := by
    rw [cellWeight, hℓy]
  have hW0 : 0 ≤ cellWeight L k Ω a y := by
    rw [hW]
    positivity
  set S := ∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = y),
    ‖w b‖ ^ 2 with hSdef
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : √(∑ z ∈ C, ‖euclideanField (fun s : (ι → ZMod n) × κ ↦
      (layerScale L k Ω s.1 : ℂ) * w ((s.1, ν), s.2)) z‖ ^ 2) ≤ layerScale L k Ω x * √S := by
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hℓ.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfib) hℓ.le
  have hsx : 0 < √(layerScale L k Ω x ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos hℓ _)
  calc layerScale L k Ω x * ‖euclideanField (Ms *ᵥ fun s : (ι → ZMod n) × κ ↦
        (layerScale L k Ω s.1 : ℂ) * w ((s.1, ν), s.2)) x‖
      ≤ layerScale L k Ω x * (cellWeight L k Ω a y * √(layerScale L k Ω x ^ Fintype.card ι) *
          (layerScale L k Ω x * √S)) := by
        refine mul_le_mul_of_nonneg_left (hmass.trans ?_) hℓ.le
        rw [← hydef, ← hCdef, abs_of_nonneg hW0, hcard]
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hW0 (Real.sqrt_nonneg _))
    _ = layerScale L k Ω x ^ 2 * (a / layerScale L k Ω x ^ (2 + Fintype.card ι)) *
          (√(layerScale L k Ω x ^ Fintype.card ι) * √S) := by
        rw [hW]
        ring
    _ = _ := by
        rw [pow_add]
        field_simp
        rw [Real.sq_sqrt (pow_nonneg hℓ.le _)]

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The row-to-cell bound (27.5) of the mass part of the `1`-form operator at a background, minus
the componentwise scalar cell mass** (REDUCTION at one geometry; the premises named first are the
row-to-cell bounds of `S Qᴴ W Q S` and of `S E S`, for the matrix `Q` of the averages of the
`1`-forms and the part `E`): for the cell kernel `Q'` of contractions `Mk` at a unitary field `U`,
`M = Qᴴ W Q - X (1 - R) Xᴴ + E` (the mass part of the operator of record,
`submatrix_oneFormLaplacian_add_oneFormMass_eq`, `R` the Landau projection of `Q'`) and
`M_s = Q'ᴴ W_a Q'`, the row at the bond `(x, ν)` of `S (M - M_s ⊗ 1) S` maps a `1`-form `w` to a
colour vector of norm at most `(v_Q + p_∞ + v_E + a) ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`,
`p_∞ = c_p L^{(d+4)/2} c_K b_g κ_μ²`: the Landau rows
(`norm_euclideanField_mul_mul_conjTranspose_mulVec_le_of_rows` with the rows of `B` from the
covariant gradient bound of the scalar Green operator,
`norm_euclideanField_scale_torusDiff_inv_averageOn_cellKernel_mulVec_le`, and the blocks of `J`
and `B`), the cell mass (`norm_euclideanField_scale_cellKernelMass_scale_mulVec_le`). This is the
premise (a') of `norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds` with `M_s` the cell
mass of the scalar operator `Dᴴ D + Q'ᴴ W_a Q'`. -/
theorem norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) {Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {vQ vE μ : ℝ}
    (hQ : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hE : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          E * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {c_p δ c_K lamK b_g r_B : ℝ} (hcp : 0 ≤ c_p) (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hμ : 0 < μ) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2)
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1))
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) →
      ∀ (x : ι → ZMod n) (μ : ι), ‖euclideanField (torusDiffMatrix U *ᵥ
        ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * m)
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E) -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((cellKernelMatrix L k Ω Mk)ᴴ *
              diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
              cellKernelMatrix L k Ω Mk : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
              (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
          layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hL0 : 0 < L := hgeom.one_le
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
    layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  set Sw := ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) * Nw z
    with hSw
  set s := (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ with hs
  have hs0 : 0 ≤ s := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hy : Nw (layerCorner L k Ω x) ≤ Sw := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun z ↦ Real.exp (-(μ * layerDist 𝕋
      (L : ℝ) k Ω (layerCorner L k Ω x) z)) * Nw z) (fun z _ ↦ mul_nonneg (Real.exp_pos _).le
        (Real.sqrt_nonneg _)) (mem_univ (layerCorner L k Ω x)))
    rw [layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero, Real.exp_zero, one_mul]
  set P := (torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ) *
    (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
    ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ))ᴴ with hP
  have hPb : ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω b.1.1 : ℂ)) * P *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
      c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
        layerSumConst (Fintype.card ι) L μ ^ 2 * s * Sw := by
    have h1 := norm_euclideanField_mul_mul_conjTranspose_mulVec_le_of_rows hgeom hϱ hsep hcp hcK
      hbg hμ hδ hθ hlamK hrB hcond (fun v x' ν' ↦
        norm_euclideanField_scale_torusDiff_inv_averageOn_cellKernel_mulVec_le hgeom U hMk a hcp
          hG v x' ν') hJ hB w x ν
    rw [← scale_torusDiff_mul_one_sub_multiscaleLandauProjection hL0 univ] at h1
    rw [hP]
    simpa only [Matrix.mul_assoc] using h1
  have hFb := norm_euclideanField_scale_cellKernelMass_scale_mulVec_le hgeom hMk ha w x ν
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
    Matrix.sub_mul, sub_mulVec, add_mulVec, sub_mulVec, euclideanField_sub, euclideanField_add,
    euclideanField_sub]
  calc _ ≤ ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
            (x, ν)‖ +
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * P *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
            (x, ν)‖ +
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
            (x, ν)‖ +
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
              if b.1.2 = b'.1.2 then
              ((cellKernelMatrix L k Ω Mk)ᴴ *
                diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
                cellKernelMatrix L k Ω Mk : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
                (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
            (x, ν)‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ vQ * s * Sw + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
          layerSumConst (Fintype.card ι) L μ ^ 2 * s * Sw + vE * s * Sw + a * s * Sw :=
        add_le_add (add_le_add (add_le_add (hQ w x ν) hPb) (hE w x ν))
          (hFb.trans (mul_le_mul_of_nonneg_left hy (mul_nonneg ha hs0)))
    _ = _ := by ring

attribute [local instance] instDecidableEqLevelBondRows in
/-- **Reduction of the first two inequalities of CMP 99b (3.42) for the operator of record with a
cell kernel of contractions** (REDUCTION at one geometry (premises named); REDUCTION on (a'_E); the
local part Δ'(U) of (3.10) does not meet (a'_E) uniformly in k (at the local part
of the print's `E` the constant `v_E` grows like `ε L^{kd/2}` and `F₀` is linear in `v_E`; only an
`E` with an averaging gain, the print's `Δ'_π` via `G' R D*` (3.120), can meet it); AGAINST THE
PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states (3.42) (p. 397) for `G` on
a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the torus, the plaquettes only in the place
of (3.35); the premises named first are the row-to-cell bounds (a') of `S Qᴴ W Q S` and of `S E S`,
for the matrix `Q` of the averages of the `1`-forms and the part `E`): for `T = G⁻¹ + E`, the
operator of record `multiscaleOneFormOperator` with the cell kernel `Q'` of contractions `Mk` and
the averages `Q`, if the scalar operator `Dᴴ D + Q'ᴴ W_a Q'` is invertible and its inverse has the
pointwise value and covariant-gradient bounds (27.1) at `(c_p, δ)`, `T` is invertible with the
weighted `L²` bound of `T⁻¹` at rate `t` with constant `C`, the blocks of `J` and of `B` (the Landau
factors) decay at the rates `λ_K`, `r_B ≥ 2 μ`, `8 μ ≤ δ`, `μ ≤ t`, and the smallness `c_p κ_{μ/4} d
L² κ₀ e^{(μ/4)(2 d + 2)} ≤ 1/2` holds, then for `f` on the cell of a corner `c` with colour vectors
of norm at most `M₀`, `‖(T⁻¹ f)(x, ν)‖ ≤ 2 c_p κ_{μ/4} F₀ M₀ ℓ(x)² e^{-(μ/4) D}` and the same with
`ℓ(x)` for `∇_U`, `F₀ = 1 + √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2}`, `v = v_Q + c_p L^{(d+4)/2} c_K
b_g κ_μ² + v_E + a`: `norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds` with `M_s = Q'ᴴ W_a
Q'`, `G_s` the inverse of the scalar operator and the premise (a') from
`norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le`
(`submatrix_oneFormLaplacian_add_oneFormMass_eq`). -/
theorem norm_euclideanField_inv_multiscaleOneFormOperator_add_le_of_cellKernel [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (hunit : IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a))
    {Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
      E.submatrix Subtype.val Subtype.val).det)
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g) x‖ ≤
          c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {vQ vE μ : ℝ} (hvQ : 0 ≤ vQ) (hvE : 0 ≤ vE) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hQ : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hE : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          E * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {c_K lamK b_g r_B : ℝ} (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1))
    (hsmall : c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2))) ≤ 1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω U
          (cellKernelMatrix L k Ω Mk) Qd a + E.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀) *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ ((multiscaleOneFormOperator univ L k Ω U
          (cellKernelMatrix L k Ω Mk) Qd a + E.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀) *
        layerScale L k Ω x *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq U (cellKernelMatrix L k Ω Mk) Qd a E
  have hGs : (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + (cellKernelMatrix L k Ω Mk)ᴴ *
        diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
        cellKernelMatrix L k Ω Mk) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) :=
    div_nonneg (Real.log_natCast_nonneg L) (sub_pos.2 hϱ).le
  have hdθ : 0 ≤ (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) := by positivity
  have hθ' : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
    linarith only [hθ, hδ, hθ0, hdθ, hμ]
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) := by
    linarith only [hcond, mul_pos hμ (sub_pos.2 hϱ)]
  have hV := norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le hgeom hϱ hsep U hMk ha
    hQ hE hcp hcK hbg hμ hδ hθ' hlamK hrB hcond' (fun c' hc' g m hg hm x' μ' ↦
      (hG c' hc' g m hg hm x').2 μ') hJ hB
  have h := norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds hgeom hadj hϱ hsep hκ₀ hU
    (by rw [hId]; exact hT) hC (by rw [hId]; exact hL2) hGs hcp hG
    (by exact add_nonneg (add_nonneg (add_nonneg hvQ (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hcp (Real.sqrt_nonneg _)) hcK) hbg) (sq_nonneg _))) hvE) ha) hμ hμt hV hθ hcond
    (by linarith only [hδ, hμ]) hsmall hc hf hM x ν
  rw [hId] at h
  exact h

attribute [local instance] instDecidableEqLevelBondRows in
/-- **Reduction of the first two inequalities of CMP 99b (3.42) for the operator of record with a
cell kernel of contractions, the part of the operator split into an averaged part `E` and a local
part `E_loc`** (REDUCTION at one geometry (premises named); the FIXED ROUTE; AGAINST THE
PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states (3.42) (p. 397) for `G` on
a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the torus, the plaquettes only in the place
of (3.35); the premises named first are the row-to-cell bounds (a') of `S Qᴴ W Q S` and of `S E S`
for the AVERAGED part `E` only (the print's `Δ'_π`, (3.120), has an averaging gain), and the
locality and row sums of the LOCAL part `E_loc` (the print's `Δ'(U)` of (3.10), which does not meet
(a') uniformly in the depth; at `E_loc = Δ'` (`hessianCurlDefect` of a background `W`) both are
theorems: locality `R = 2 d + 2` (`layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero`)
and `e = 384 (d - 1) #κ L² κ₁` under `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²`
(`sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul`), from the entries of `Δ'`
(`norm_hessianCurlDefect_apply_le_sum_plaquette`))): for
`T = G⁻¹ + E + E_loc` the hypotheses of
`norm_euclideanField_inv_multiscaleOneFormOperator_add_le_of_cellKernel` with `E + E_loc` in the
place of `E`, `E_loc` vanishing between bonds whose corners are at layer distance more than `R`,
`∑_{b'} ‖E_loc(b, b')‖ ℓ(b')² ≤ e`, and the smallness `c_p κ_{μ/4} (d L² κ₀ e^{(μ/4)(2 d + 2)} + |κ|
e e^{(μ/4) R}) ≤ 1/2`, give the same value and covariant-gradient bounds, `v = v_Q + c_p L^{(d+4)/2}
c_K b_g κ_μ² + v_E + a` with `v_E` the constant of (a') of the averaged part only
(`norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds_local` with `M_loc = E_loc`, its decay
premise from `norm_euclideanField_mulVec_le_of_decay_of_local`, the row-to-cell premise from
`norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le` at `E`). -/
theorem norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (hunit : IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a))
    {Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {E Eloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
      (E + Eloc).submatrix Subtype.val Subtype.val).det)
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
          (E + Eloc).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g) x‖ ≤
          c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {vQ vE μ : ℝ} (hvQ : 0 ≤ vQ) (hvE : 0 ≤ vE) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hQ : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hE : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          E * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {Rl e : ℝ} (he : 0 ≤ e)
    (hsupp : ∀ b b', Eloc b b' ≠ 0 →
      layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl)
    (hrow : ∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e)
    {c_K lamK b_g r_B : ℝ} (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1))
    (hsmall : c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω U
          (cellKernelMatrix L k Ω Mk) Qd a + (E + Eloc).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀) *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ ((multiscaleOneFormOperator univ L k Ω U
          (cellKernelMatrix L k Ω Mk) Qd a + (E + Eloc).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀) *
        layerScale L k Ω x *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq U (cellKernelMatrix L k Ω Mk) Qd a
    (E + Eloc)
  have hGs : (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U + (cellKernelMatrix L k Ω Mk)ᴴ *
        diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
        cellKernelMatrix L k Ω Mk) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) :=
    div_nonneg (Real.log_natCast_nonneg L) (sub_pos.2 hϱ).le
  have hdθ : 0 ≤ (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) := by positivity
  have hθ' : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
    linarith only [hθ, hδ, hθ0, hdθ, hμ]
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) := by
    linarith only [hcond, mul_pos hμ (sub_pos.2 hϱ)]
  have hV := norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le hgeom hϱ hsep U hMk ha
    hQ hE hcp hcK hbg hμ hδ hθ' hlamK hrB hcond' (fun c' hc' g m hg hm x' μ' ↦
      (hG c' hc' g m hg hm x').2 μ') hJ hB
  have h := norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds_local hgeom hadj hϱ hsep hκ₀
    hU (M := Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd -
      (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ + (E + Eloc)) (Mloc := Eloc)
    (v := vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
      layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a)
    (by rw [hId]; exact hT) hC (by rw [hId]; exact hL2) hGs hcp hG
    (by exact add_nonneg (add_nonneg (add_nonneg hvQ (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hcp (Real.sqrt_nonneg _)) hcK) hbg) (sq_nonneg _))) hvE) ha) hμ hμt
    (fun w x' ν' ↦ by
      rw [← add_assoc, add_sub_cancel_right]
      exact hV w x' ν')
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he) (Real.exp_pos _).le)
    (fun c' N hN w hw z ν' ↦ norm_euclideanField_mulVec_le_of_decay_of_local hsupp hrow
      (by positivity : (0 : ℝ) ≤ μ / 4) hN hw z ν') hθ hcond
    (by linarith only [hδ, hμ]) hsmall hc hf hM x ν
  rw [hId] at h
  exact h

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The row-to-cell bound (27.5) of the mass part of the `1`-form operator at a background**
(REDUCTION at one geometry; the premises named first are the row-to-cell bounds of `S Qᴴ W Q S` and
of `S E S`, for the matrix `Q` of the averages of the `1`-forms and the part `E`): for the cell
kernel `Q'` of contractions `Mk` at a unitary field `U` and `M = Qᴴ W Q - X (1 - R) Xᴴ + E`
(the mass part of the operator of record, `submatrix_oneFormLaplacian_add_oneFormMass_eq`, `R`
the Landau projection of `Q'`), the row at the bond `(x, ν)` of `S M S` maps a `1`-form `w` to a
colour vector of norm at most `(v_Q + p_∞ + v_E) ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`,
`p_∞ = c_p L^{(d+4)/2} c_K b_g κ_μ²` (the Landau rows as in
`norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le`, without the cell mass). This is the
row-to-cell premise of (27.7) for `M` itself, read by the `Δ₁` entry of (3.42)
(`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds`). -/
theorem norm_euclideanField_scale_oneFormMass_mulVec_le [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ}
    {Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {vQ vE μ : ℝ}
    (hQ : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hE : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          E * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {c_p δ c_K lamK b_g r_B : ℝ} (hcp : 0 ≤ c_p) (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hμ : 0 < μ) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2)
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1))
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) →
      ∀ (x : ι → ZMod n) (μ : ι), ‖euclideanField (torusDiffMatrix U *ᵥ
        ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * m)
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
          layerSumConst (Fintype.card ι) L μ ^ 2 + vE) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hL0 : 0 < L := hgeom.one_le
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
    layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  set Sw := ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) * Nw z
    with hSw
  set s := (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ with hs
  set P := (torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ) *
    (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
    ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ))ᴴ with hP
  have hPb : ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω b.1.1 : ℂ)) * P *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
      c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
        layerSumConst (Fintype.card ι) L μ ^ 2 * s * Sw := by
    have h1 := norm_euclideanField_mul_mul_conjTranspose_mulVec_le_of_rows hgeom hϱ hsep hcp hcK
      hbg hμ hδ hθ hlamK hrB hcond (fun v x' ν' ↦
        norm_euclideanField_scale_torusDiff_inv_averageOn_cellKernel_mulVec_le hgeom U hMk a hcp
          hG v x' ν') hJ hB w x ν
    rw [← scale_torusDiff_mul_one_sub_multiscaleLandauProjection hL0 univ] at h1
    rw [hP]
    simpa only [Matrix.mul_assoc] using h1
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, add_mulVec, sub_mulVec,
    euclideanField_add, euclideanField_sub]
  calc _ ≤ ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
            (x, ν)‖ +
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * P *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
            (x, ν)‖ +
          ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
            (x, ν)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ vQ * s * Sw + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
          layerSumConst (Fintype.card ι) L μ ^ 2 * s * Sw + vE * s * Sw :=
        add_le_add (add_le_add (hQ w x ν) hPb) (hE w x ν)
    _ = _ := by ring

/-- **Reduction of the `Δ_U G` inequality of CMP 99b (3.42) for `G` at a background** (REDUCTION;
the print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says
it does not hold for `G`, `G₁` (Theorem 3.12, p. 423): this form goes beyond the print at every
`M` other than the mass of `G₀`; AGAINST THE PRINT,
FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states (3.42)
(p. 397, its fourth entry `|(Δ_U G J)(x)| ≤ B₀ e^{-δ₀ d(y, y')} |J|`) for `G` on a domain `Ω₀`
with Dirichlet conditions on `Ω₀ᶜ`; here the torus; the premises named first are the weighted `L²`
bound of `T⁻¹` and the row-to-cell bound of `S M S`): for `T = Δ₁(U) + M` read on `BondOn univ κ`
and invertible (`Δ₁(U) = ½ curlᴴ curl + D Dᴴ`, any matrix `M`), if `T⁻¹` obeys the first estimate
of (25.17) at rate `t` with constant `C` and the rows of `S M S` obey the row-to-cell bound (27.5)
with constant `v` at rate `μ ≤ t`, then under `(d/2 + 1) θ ≤ μ/4` and the counting condition at
`μ/4`, for `f` on the cell of a corner `c` with colour vectors of norm at most `M₀`, `u = T⁻¹ f`
read on the bonds has `‖(Δ₁(U) u)(x, ν)‖ ≤ (1 + F₁) M₀ e^{-(μ/4) D(r(x), c)}`,
`F₁ = √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2}`, with no scale factor: `Δ₁(U) u = f - M u` and (27.7)
for `M` (`norm_euclideanField_mulVec_inv_cell_le`, `norm_euclideanField_add_le_of_cell`); the
case `U = 1` is the third bound of `norm_euclideanField_inv_multiscaleOneFormOperator_le_of_bounds`
((27.10)). -/
theorem norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).det)
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {v μ : ℝ} (hv : 0 ≤ v) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          M * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        fun b ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀ *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  set Δ₁ := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ with hΔ₁
  set Tf := Δ₁ + M with hTf
  set Ts := Matrix.submatrix Tf
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) with hTs
  set u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ (Ts⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩ with hu
  set ft : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩ with hft
  -- `T u = f` on all bonds
  have hTu : Tf *ᵥ u = ft := by
    funext b
    have h1 : (Ts *ᵥ (Ts⁻¹ *ᵥ f)) ⟨b, Or.inl (mem_univ _)⟩ = f ⟨b, Or.inl (mem_univ _)⟩ := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
    rw [hft]
    dsimp only
    rw [← h1]
    simp only [mulVec, dotProduct, hu, hTs, submatrix_apply]
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm _ _ fun _ ↦ rfl)
  -- `Δ₁(U) u = f - M u`
  have hΔ : Δ₁ *ᵥ u = ft + -(M *ᵥ u) := by
    rw [← hTu, hTf, add_mulVec Δ₁ M u, add_neg_cancel_right]
  -- (27.7) for `M`
  have hW : ∀ z ν', ‖euclideanField (-(M *ᵥ u)) (z, ν')‖ ≤
      √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M₀ := by
    intro z ν'
    have h := norm_euclideanField_mulVec_inv_cell_le hgeom hϱ hsep hC hL2 hv hμ hμt hV hθ hcond
      hc hf hM z ν'
    have hneg : euclideanField (-(M *ᵥ u)) (z, ν') = -euclideanField (M *ᵥ u) (z, ν') := rfl
    rw [hneg, norm_neg]
    exact h
  rw [hΔ]
  exact (norm_euclideanField_add_le_of_cell (fun b hb ↦ hf _ hb) hM hW x ν).trans_eq (by ring)

attribute [local instance] instDecidableEqLevelBondRows in
/-- **Reduction of the `Δ_U G` inequality of CMP 99b (3.42) for the operator of record with a cell
kernel of contractions** (REDUCTION at one geometry (premises named); the print states this
entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says it does not hold for
`G`, `G₁` (Theorem 3.12, p. 423): this form goes beyond the print at every `E ≠ 0`;
REDUCTION on (a'_E); the local
part Δ'(U) of (3.10) does not meet (a'_E) uniformly in k (at the local part of
the print's `E` the constant `v_E` grows like `ε L^{kd/2}` and `F₀` is linear in `v_E`; only an `E`
with an averaging gain, the print's `Δ'_π` via `G' R D*` (3.120), can meet it); AGAINST THE PRINT,
FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states (3.42) (p. 397, its fourth entry)
for `G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the torus; the premises named
first are the row-to-cell bounds (a') of `S Qᴴ W Q S` and of `S E S`, for the matrix `Q` of the
averages of the `1`-forms and the part `E`): for `T = G⁻¹ + E`, the operator of record
`multiscaleOneFormOperator` with the cell kernel `Q'` of contractions `Mk` and the averages `Q`, if
`T` is invertible with the weighted `L²` bound of `T⁻¹` at rate `t` with constant `C`, the inverse
of the scalar operator `Dᴴ D + Q'ᴴ W_a Q'` has the covariant-gradient bound (27.1) at `(c_p, δ)`
(the Landau rows), the blocks of `J` and of `B` decay at the rates `λ_K`, `r_B ≥ 2 μ`, `8 μ ≤ δ` and
`μ ≤ t`, then for `f` on the cell of a corner `c` with colour vectors of norm at most `M₀`, `‖(Δ₁(U)
T⁻¹ f)(x, ν)‖ ≤ (1 + √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2}) M₀ e^{-(μ/4) D(r(x), c)}`, `v = v_Q + c_p
L^{(d+4)/2} c_K b_g κ_μ² + v_E`, with no scale factor and with no smallness of the curvature:
`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds` with the row-to-cell bound of `S
M S` from `norm_euclideanField_scale_oneFormMass_mulVec_le`
(`submatrix_oneFormLaplacian_add_oneFormMass_eq`). -/
theorem norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ}
    {Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
      E.submatrix Subtype.val Subtype.val).det)
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) →
      ∀ (x : ι → ZMod n) (μ : ι), ‖euclideanField (torusDiffMatrix U *ᵥ
        ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * m)
    {vQ vE μ : ℝ} (hvQ : 0 ≤ vQ) (hvE : 0 ≤ vE) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hQ : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hE : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          E * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {c_K lamK b_g r_B : ℝ} (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        fun b ↦ ((multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀ *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq U (cellKernelMatrix L k Ω Mk) Qd a E
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) :=
    div_nonneg (Real.log_natCast_nonneg L) (sub_pos.2 hϱ).le
  have hdθ : 0 ≤ (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) := by positivity
  have hθ' : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
    linarith only [hθ, hδ, hθ0, hdθ, hμ]
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) := by
    linarith only [hcond, mul_pos hμ (sub_pos.2 hϱ)]
  have hcond4 : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) := by
    linarith only [hcond, mul_pos hμ (sub_pos.2 hϱ)]
  have hV := norm_euclideanField_scale_oneFormMass_mulVec_le hgeom hϱ hsep U hMk hQ hE hcp hcK hbg
    hμ hδ hθ' hlamK hrB hcond' hG hJ hB
  have h := norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds hgeom hϱ hsep U
    (by rw [hId]; exact hT) hC (by rw [hId]; exact hL2)
    (by exact add_nonneg (add_nonneg hvQ (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hcp (Real.sqrt_nonneg _)) hcK) hbg) (sq_nonneg _))) hvE) hμ hμt hV hθ hcond4
    hc hf hM x ν
  rw [hId] at h
  exact h

/-- **Reduction of the `Δ_U G` inequality of CMP 99b (3.42) at a background on the fixed route**
(REDUCTION; the print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b
pp. 421-422) and says it does not hold for `G`, `G₁` (Theorem 3.12, p. 423): this form goes beyond
the print at every `M` other than the mass of `G₀` (for the operator of record: at every
`E + E_loc ≠ 0`); the FIXED ROUTE;
AGAINST THE PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states
(3.42) (p. 397, its fourth entry `|(Δ_U G J)(x)| ≤ B₀ e^{-δ₀ d(y, y')} |J|`) for `G` on a domain
`Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the torus; the premises named first are the weighted
`L²` bound of `T⁻¹`, the row-to-cell bound of `S (M - M_loc) S`, the locality and row sums of
`M_loc` and the value bound of `T⁻¹ f`): for `T = Δ₁(U) + M` read on `BondOn univ κ` and
invertible, with the mass split as `M = (M - M_loc) + M_loc`, if `T⁻¹` obeys the first estimate of
(25.17) at rate `t` with constant `C`, the rows of `S (M - M_loc) S` obey the row-to-cell bound
(27.5) with constant `v` at rate `μ ≤ t`, `M_loc` vanishes between bonds whose corners are at layer
distance more than `R` and has row sums `∑_{b'} ‖M_loc(b, b')‖ ℓ(b')² ≤ e`, and `u = T⁻¹ f` has the
value bound `‖u(z, ν)‖ ≤ N₁ M₀ ℓ(z)² e^{-(μ/4) D(r(z), c)}` (the first entry of (3.42), from the
bootstrap), then under `(d/2 + 1) θ ≤ μ/4` and the counting condition at `μ/4`, for `f` on the cell
of a corner `c` with colour vectors of norm at most `M₀`, `‖(Δ₁(U) u)(x, ν)‖ ≤ (1 + F₁ + |κ| e
e^{(μ/4) R} N₁) M₀ e^{-(μ/4) D(r(x), c)}`, `F₁ = √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2}`, with no
scale factor: `Δ₁(U) u = f - (M - M_loc) u - M_loc u`, (27.7) for `M - M_loc`
(`norm_euclideanField_mulVec_inv_cell_le`) and the local estimate for `M_loc`
(`norm_euclideanField_mulVec_le_of_decay_of_local`). The case `M_loc = 0` (`e = 0`, `R = 0`) is
`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds`: this form implies it after a
finite-volume choice of `N₁` (`M₀ = 0` forces `u = 0`; otherwise the largest ratio on the finite
torus), the value bound entering multiplied by `e = 0`;
`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds` is kept as the `hval`-free
form. -/
theorem norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds_local [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M Mloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).det)
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {v μ : ℝ} (hv : 0 ≤ v) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (M - Mloc) * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1))
    {Rl e : ℝ}
    (hsupp : ∀ b b', Mloc b b' ≠ 0 →
      layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl)
    (hrow : ∀ b, ∑ b', ‖Mloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ N₁ : ℝ} (hN₁ : 0 ≤ N₁)
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (hval : ∀ z ν, ‖euclideanField (fun b ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f) ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
        N₁ * M₀ * layerScale L k Ω z ^ 2 *
          Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        fun b ↦ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
          f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl) * N₁) * M₀ *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  set Δ₁ := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ with hΔ₁
  set Tf := Δ₁ + M with hTf
  set Ts := Matrix.submatrix Tf
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) with hTs
  set u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ (Ts⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩ with hu
  set ft : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩ with hft
  -- `T u = f` on all bonds
  have hTu : Tf *ᵥ u = ft := by
    funext b
    have h1 : (Ts *ᵥ (Ts⁻¹ *ᵥ f)) ⟨b, Or.inl (mem_univ _)⟩ = f ⟨b, Or.inl (mem_univ _)⟩ := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
    rw [hft]
    dsimp only
    rw [← h1]
    simp only [mulVec, dotProduct, hu, hTs, submatrix_apply]
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm _ _ fun _ ↦ rfl)
  -- `Δ₁(U) u = f - ((M - M_loc) u + M_loc u)`
  have hΔ : Δ₁ *ᵥ u = ft + -((M - Mloc) *ᵥ u + Mloc *ᵥ u) := by
    rw [← add_mulVec (M - Mloc) Mloc u, sub_add_cancel M Mloc, ← hTu, hTf, add_mulVec Δ₁ M u,
      add_neg_cancel_right]
  -- (27.7) for `M - M_loc` and the local estimate for `M_loc` at the value bound
  have hW : ∀ z ν', ‖euclideanField (-((M - Mloc) *ᵥ u + Mloc *ᵥ u)) (z, ν')‖ ≤
      (√(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) * N₁) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M₀ := by
    intro z ν'
    have h1 := norm_euclideanField_mulVec_inv_cell_le hgeom hϱ hsep hC hL2 hv hμ hμt hV hθ hcond
      hc hf hM z ν'
    have h2 := norm_euclideanField_mulVec_le_of_decay_of_local hsupp hrow
      (by positivity : (0 : ℝ) ≤ μ / 4) (mul_nonneg hN₁ hM0) hval z ν'
    have hneg : euclideanField (-((M - Mloc) *ᵥ u + Mloc *ᵥ u)) (z, ν') =
        -(euclideanField ((M - Mloc) *ᵥ u) (z, ν') + euclideanField (Mloc *ᵥ u) (z, ν')) :=
      calc euclideanField (-((M - Mloc) *ᵥ u + Mloc *ᵥ u)) (z, ν')
          = -euclideanField ((M - Mloc) *ᵥ u + Mloc *ᵥ u) (z, ν') := rfl
        _ = _ := by rw [euclideanField_add]
    rw [hneg, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have e1 : (√(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) * N₁) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M₀ =
        √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) *
          Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M₀ +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) * (N₁ * M₀) *
          Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by ring
    rw [e1]
    exact add_le_add h1 h2
  rw [hΔ]
  exact (norm_euclideanField_add_le_of_cell (fun b hb ↦ hf _ hb) hM hW x ν).trans_eq (by ring)

attribute [local instance] instDecidableEqLevelBondRows in
/-- **Reduction of the `Δ_U G` inequality of CMP 99b (3.42) for the operator of record with a cell
kernel of contractions on the fixed route, the part split into an averaged part `E` and a local part
`E_loc`** (REDUCTION at one geometry (premises named); the print states this entry only for `G₀ =
(Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says it does not hold for `G`, `G₁` (Theorem
3.12, p. 423): this form goes beyond the print at every `E + E_loc ≠ 0`; the FIXED
ROUTE, (a'_E) asked of the averaged part `E` only; AGAINST THE PRINT, FIRST: T. Bałaban, CMP
99 (1985), 389, Theorem 3.3, p. 399, states (3.42) (p. 397, its fourth entry) for `G` on a domain
`Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the torus, the plaquettes only in the place of
(3.35)): under the hypotheses of
`norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local` (`T = G⁻¹ + E + E_loc`, the
row-to-cell bounds (a') of `S Qᴴ W Q S` and of `S E S`, `E_loc` local with row sums `e`, the
smallness of the bootstrap with the local part), for `f` on the cell of a corner `c` with colour
vectors of norm at most `M₀`, `‖(Δ₁(U) T⁻¹ f)(x, ν)‖ ≤ (1 + F₁ + |κ| e e^{(μ/4) R} N₁) M₀
e^{-(μ/4) D(r(x), c)}` with no scale factor, `F₁ = √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2}`, `v = v_Q
+ c_p L^{(d+4)/2} c_K b_g κ_μ² + v_E` (no cell mass) and `N₁ = 2 c_p κ_{μ/4} F₀` the constant of
the value bound (`F₀ = 1 + √d C e^{2 d t} (v + a) κ_{μ/2} L^{(d+2)/2}`):
`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds_local` with `M_loc = E_loc`, the
row-to-cell bound of `S (M - E_loc) S` from `norm_euclideanField_scale_oneFormMass_mulVec_le` at
`E`, and the value bound from
`norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local`. -/
theorem norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local
    [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (hunit : IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a))
    {Qd : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {E Eloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
      (E + Eloc).submatrix Subtype.val Subtype.val).det)
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
          (E + Eloc).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g) x‖ ≤
          c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {vQ vE μ : ℝ} (hvQ : 0 ≤ vQ) (hvE : 0 ≤ vE) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hQ : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hE : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          E * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {Rl e : ℝ} (he : 0 ≤ e)
    (hsupp : ∀ b b', Eloc b b' ≠ 0 →
      layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl)
    (hrow : ∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e)
    {c_K lamK b_g r_B : ℝ} (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω Mk) a)⁻¹ *
          (averageOn univ L k Ω (cellKernelMatrix L k Ω Mk))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1))
    (hsmall : c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        fun b ↦ ((multiscaleOneFormOperator univ L k Ω U (cellKernelMatrix L k Ω Mk) Qd a +
          (E + Eloc).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
            (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
              (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
                layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
              layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))))) *
          M₀ * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq U (cellKernelMatrix L k Ω Mk) Qd a
    (E + Eloc)
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) :=
    div_nonneg (Real.log_natCast_nonneg L) (sub_pos.2 hϱ).le
  have hdθ : 0 ≤ (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) := by positivity
  have hθ' : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
    linarith only [hθ, hδ, hθ0, hdθ, hμ]
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) := by
    linarith only [hcond, mul_pos hμ (sub_pos.2 hϱ)]
  have hcond4 : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) := by
    linarith only [hcond, mul_pos hμ (sub_pos.2 hϱ)]
  have hv0 : 0 ≤ vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
      layerSumConst (Fintype.card ι) L μ ^ 2 + vE :=
    add_nonneg (add_nonneg hvQ (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hcp (Real.sqrt_nonneg _)) hcK) hbg) (sq_nonneg _))) hvE
  have hN₁ : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
        (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
          layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hcp) (layerSumConst_nonneg _ _ _))
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.sqrt_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)) (add_nonneg hv0 ha))
        (layerSumConst_nonneg _ _ _)) (Real.sqrt_nonneg _)))
  -- the value bound (the first entry of (3.42)) on the fixed route
  have hR2 := fun z ν' ↦ (norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local hgeom
    hadj hϱ hsep hκ₀ hU hMk ha hunit hT hC hL2 hcp hG hvQ hvE hμ hμt hQ hE he hsupp hrow hcK hbg
    hJ hB hlamK hrB hδ hθ hcond hsmall hc hf hM z ν').1
  -- the row-to-cell bound of `S (M - E_loc) S` (the averaged part `E` only, no cell mass)
  have hV := norm_euclideanField_scale_oneFormMass_mulVec_le hgeom hϱ hsep U hMk hQ hE hcp hcK hbg
    hμ hδ hθ' hlamK hrB hcond' (fun c' hc' g m hg hm x' μ' ↦ (hG c' hc' g m hg hm x').2 μ') hJ hB
  have h := norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds_local hgeom hϱ hsep U
    (M := Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd -
      (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (1 - multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω Mk) a) *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ + (E + Eloc)) (Mloc := Eloc)
    (by rw [hId]; exact hT) hC (by rw [hId]; exact hL2) hv0 hμ hμt
    (fun w x' ν' ↦ by
      rw [← add_assoc, add_sub_cancel_right]
      exact hV w x' ν') hθ hcond4 hsupp hrow hc hf hN₁ hM
    (fun z ν' ↦ by
      rw [hId]
      exact (hR2 z ν').trans_eq (by ring)) x ν
  rw [hId] at h
  exact h

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.le_two_mul_of_forall_le_add_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_two_mul_of_forall_le_add_mul

/-- info:
'LatticeGauge.Multiscale.norm_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_le_of_cells

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_curvature_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_curvature_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_curvature_mulVec_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_curvature_mulVec_le_of_decay

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_eq_componentwise_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_eq_componentwise_sub

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mul_mul_conjTranspose_mulVec_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mul_mul_conjTranspose_mulVec_le_of_rows

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_torusDiff_inv_averageOn_cellKernel_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_scale_torusDiff_inv_averageOn_cellKernel_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_cellKernelMass_scale_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_scale_cellKernelMass_scale_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_inv_multiscaleOneFormOperator_add_le_of_cellKernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_inv_multiscaleOneFormOperator_add_le_of_cellKernel

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_oneFormMass_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_scale_oneFormMass_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_decay_of_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_decay_of_local

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_inv_oneFormLaplacian_add_le_of_bounds_local

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_bounds_local

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local
