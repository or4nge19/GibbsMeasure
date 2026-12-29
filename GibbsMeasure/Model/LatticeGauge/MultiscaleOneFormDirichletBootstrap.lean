/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwiseBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichlet
public import GibbsMeasure.Mathlib.Analysis.Matrix.ExtendZero

/-!
# The bootstrap of the `1`-form Green operator with Dirichlet conditions

T. Bałaban, CMP 99 (1985), 389, (3.42), entries 1 and 2: the pointwise bootstrap of
`MultiscaleOneFormPointwiseBackground` on a set `S'` with Dirichlet conditions outside it. The
componentwise scalar operator is inverted by the Dirichlet solution of `S'`, and the curvature term
is read only at the bonds based in `S'`.

* `eq_dirichletSolution_of_mulVec_eq`: a field supported in `S` is the Dirichlet solution of its
  image;
* `norm_euclideanField_curvature_mulVec_le_local`,
  `norm_euclideanField_curvature_mulVec_le_of_decay_local`: the curvature term at a bond from the
  plaquettes at that bond;
* `norm_euclideanField_le_of_eq_componentwise_sub_on`: the bootstrap with Dirichlet conditions
  outside `S'`;
* `norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le_of_decay`: the covariant
  Laplacian of a decaying field at a site;
* `norm_euclideanField_le_of_mulVec_eq_on`: a `1`-form solving the equation of a domain at the
  bonds based in `S'`, with a priori bounds outside `S'`, has the pointwise bounds;
* `norm_star_dotProduct_of_extend_mulVec_le`: the weighted decay of an operator of a domain passes
  to its extension by zero.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Dirichlet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **A field supported in `S` is the Dirichlet solution of its image**: if `v` vanishes outside
`S`, the Dirichlet operator of `S` is invertible and `g` agrees with `(Dᴴ D + Qᴴ W Q) v` on `S`,
then `v = G'(U) g` (`dirichletSolution`), whatever `g` is outside `S`. -/
theorem eq_dirichletSolution_of_mulVec_eq {S : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hU : IsUnit (multiscaleOperatorOn S L k Ω U Q a)) {v g : (ι → ZMod n) × κ → ℂ}
    (hv : ∀ p, p.1 ∉ S → v p = 0)
    (hg : ∀ p, p.1 ∈ S → (multiscaleOperator L k Ω U Q a *ᵥ v) p = g p) :
    v = dirichletSolution S L k Ω U Q a g := by
  have hvw : v = Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)
      (fun q ↦ v q.1) 0 := by
    funext p
    by_cases hp : p.1 ∈ S
    · exact (Subtype.val_injective.extend_apply
        (fun q : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ v q.1) 0 ⟨p, hp⟩).symm
    · rw [hv p hp, Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hp (hq ▸ q.2)]
      rfl
  have h1 : multiscaleOperatorOn S L k Ω U Q a *ᵥ
      (fun q : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ v q.1) = fun q ↦ g q.1 := by
    rw [multiscaleOperatorOn, submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, ← hvw]
    funext q
    exact hg q.1 q.2
  rw [dirichletSolution, ← h1, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hU), one_mulVec]
  exact hvw

end Dirichlet

section Bootstrap

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The curvature term at a bond from the plaquettes at the bond**: the bound of
`norm_euclideanField_curvature_mulVec_le` at `(x, ν)` from the plaquettes based at the sites
`x - e_μ` only. -/
theorem norm_euclideanField_curvature_mulVec_le_local
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (x : ι → ZMod n) (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ μ, p.site = x - Pi.single μ 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) (ν : ι) :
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
  · exact norm_squareHolonomy_sub_one_le_of_site (fun p hp ↦ by rw [← hp]; exact hU p ⟨μ, hp⟩) hμν

/-- **The curvature term of a decaying field from the plaquettes at the bond**: the bound of
`norm_euclideanField_curvature_mulVec_le_of_decay` at `(x, ν)` from the plaquettes based at the
sites `x - e_μ` only. -/
theorem norm_euclideanField_curvature_mulVec_le_of_decay_local
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (x : ι → ZMod n) (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ μ, p.site = x - Pi.single μ 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {u : ((ι → ZMod n) × ι) × κ → ℂ} {N : ℝ}
    (hN : 0 ≤ N)
    (hu : ∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (ν : ι) :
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
  refine (norm_euclideanField_curvature_mulVec_le_local hκ₀ x hU u ν).trans
    ((sum_le_sum fun μ _ ↦ hterm μ).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The bootstrap with Dirichlet conditions outside `S'`**: the bounds of
`norm_euclideanField_le_of_eq_componentwise_sub` for a field `u` vanishing on the bonds based
outside `S'`, when `G_s` inverts `Dᴴ D + M_s` on the fields supported in `S'` and the components of
`u` solve `(Dᴴ D + M_s) u_ν = (F - K u)_ν` at the sites of `S'`, with `F` and `K u` bounded there
only. -/
theorem norm_euclideanField_le_of_eq_componentwise_sub_on (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Gs Ms : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {S' : Finset (ι → ZMod n)}
    (hGs : ∀ v g : (ι → ZMod n) × κ → ℂ, (∀ p, p.1 ∉ S' → v p = 0) →
      (∀ p, p.1 ∈ S' → (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ v) p = g p) →
      v = Gs *ᵥ g)
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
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
    {u : ((ι → ZMod n) × ι) × κ → ℂ} (hu0 : ∀ b, b.1.1 ∉ S' → u b = 0)
    (hK : ∀ N : ℝ, 0 ≤ N → (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν, ‖euclideanField (K *ᵥ u) (z, ν)‖ ≤
        c_K * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hsmall : c_p * layerSumConst (Fintype.card ι) L r * c_K ≤ 1 / 2)
    {F : ((ι → ZMod n) × ι) × κ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ z ∈ S', ∀ ν, ‖euclideanField F (z, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (heq : ∀ ν, ∀ p : (ι → ZMod n) × κ, p.1 ∈ S' →
      (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ u ((s.1, ν), s.2)) p =
        (F - K *ᵥ u) ((p.1, ν), p.2))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField u (x, ν)‖ ≤ 2 * c_p * layerSumConst (Fintype.card ι) L r * A *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
      2 * c_p * layerSumConst (Fintype.card ι) L r * A * layerScale L k Ω x *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  set K' : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.1 ∈ S' then K b b' else 0 with hK'
  set F' : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ if b.1.1 ∈ S' then F b else 0 with hF'
  have hK'u : ∀ b, (K' *ᵥ u) b = if b.1.1 ∈ S' then (K *ᵥ u) b else 0 := fun b ↦ by
    by_cases hb : b.1.1 ∈ S'
    · simp [hK', mulVec, dotProduct, hb]
    · simp [hK', mulVec, dotProduct, hb]
  have hKb : ∀ N : ℝ, 0 ≤ N → (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ν, ‖euclideanField (K' *ᵥ u) (z, ν)‖ ≤
        c_K * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro N hN hle z ν
    by_cases hz : z ∈ S'
    · have e : euclideanField (K' *ᵥ u) (z, ν) = euclideanField (K *ᵥ u) (z, ν) := by
        ext i
        simp [euclideanField, hK'u, hz]
      rw [e]
      exact hK N hN hle z hz ν
    · have e : euclideanField (K' *ᵥ u) (z, ν) = 0 := by
        ext i
        simp [euclideanField, hK'u, hz]
      rw [e, norm_zero]
      positivity
  have hFb : ∀ z ν, ‖euclideanField F' (z, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν
    by_cases hz : z ∈ S'
    · have e : euclideanField F' (z, ν) = euclideanField F (z, ν) := by
        ext i
        simp [euclideanField, hF', hz]
      rw [e]
      exact hF z hz ν
    · have e : euclideanField F' (z, ν) = 0 := by
        ext i
        simp [euclideanField, hF', hz]
      rw [e, norm_zero]
      positivity
  have hres : ∀ ν', (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν'), s.2)) =
      Gs *ᵥ fun s ↦ (F' - K' *ᵥ u) ((s.1, ν'), s.2) := fun ν' ↦
    hGs _ _ (fun p hp ↦ hu0 ((p.1, ν'), p.2) hp) fun p hp ↦ by
      rw [heq ν' p hp]
      simp only [Pi.sub_apply, hF', hK'u, hp, ↓reduceIte]
  exact norm_euclideanField_le_of_eq_componentwise_sub hgeom hϱ hsep hcp hG hr hrδ hcond hcK hKb
    hsmall hFb hres x ν

/-- **The corner decay at a neighbour**: if `D(z, y) ≤ 1` and `r ≥ 0`, then
`e^{-r D(r(y), c)} ≤ e^{r (2 d + 1)} e^{-r D(r(z), c)}`, `r(y)` the corner of the cell of `y`. -/
theorem exp_neg_mul_layerDist_layerCorner_le_of_layerDist_le_one
    (hgeom : IsMultiscaleGeometry L k Ω) {r : ℝ} (hr : 0 ≤ r) (c : ι → ZMod n)
    {z y : ι → ZMod n} (hzy : layerDist 𝕋 (L : ℝ) k Ω z y ≤ 1) :
    Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) ≤
      Real.exp (r * (2 * Fintype.card ι + 1)) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hDt : ∀ p q s, layerDist 𝕋 (L : ℝ) k Ω p s ≤
      layerDist 𝕋 (L : ℝ) k Ω p q + layerDist 𝕋 (L : ℝ) k Ω q s := fun p q s ↦
    layerDist_triangle torus_connected hL0' p q s
  have h3 : layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) z ≤ Fintype.card ι :=
    layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
  have h4 : layerDist 𝕋 (L : ℝ) k Ω y (layerCorner L k Ω y) ≤ Fintype.card ι :=
    (layerDist_comm hL0' _ _).trans_le
      (layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block y)
  have h1 := hDt (layerCorner L k Ω z) z (layerCorner L k Ω y)
  have h2 := hDt z y (layerCorner L k Ω y)
  have hD : layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) (layerCorner L k Ω y) ≤
      2 * Fintype.card ι + 1 := by
    linarith
  rw [← Real.exp_add, Real.exp_le_exp]
  have h5 := mul_le_mul_of_nonneg_left (hDt (layerCorner L k Ω z) (layerCorner L k Ω y) c) hr
  have h6 := mul_le_mul_of_nonneg_left hD hr
  rw [mul_add] at h5
  linarith

/-- **The covariant Laplacian of a decaying component at a site**: if the component `w_ν` of a
`1`-form has `‖w(y, ν)‖ ≤ A e^{-r D(r(y), c)}` at every site (`r ≥ 0`), then
`‖(Dᴴ D w_ν)(z)‖ ≤ 4 d e^{r (2 d + 1)} A e^{-r D(r(z), c)}`. -/
theorem norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le_of_decay
    (hgeom : IsMultiscaleGeometry L k Ω) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {w : ((ι → ZMod n) × ι) × κ → ℂ} {ν : ι} {A : ℝ}
    (hg : ∀ y, ‖euclideanField w (y, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    (z : ι → ZMod n) :
    ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        fun s ↦ w ((s.1, ν), s.2)) z‖ ≤
      Fintype.card ι * (2 * (2 * (Real.exp (r * (2 * Fintype.card ι + 1)) * A *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))))) := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg z)) (Real.exp_pos _)
  have hg' : ∀ y, ‖euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) y‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) := fun y ↦ by
    rw [show euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) y =
      euclideanField w (y, ν) from rfl]
    exact hg y
  have hnb : ∀ y, layerDist 𝕋 (L : ℝ) k Ω z y ≤ 1 →
      ‖euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) y‖ ≤
        Real.exp (r * (2 * Fintype.card ι + 1)) * A *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := fun y hy ↦
    (hg' y).trans ((mul_le_mul_of_nonneg_left
      (exp_neg_mul_layerDist_layerCorner_le_of_layerDist_le_one hgeom hr c hy) hA).trans_eq
        (by ring))
  have hz0 := hnb z (by rw [layerDist_self hL0']; exact zero_le_one)
  rw [← mulVec_mulVec]
  refine norm_euclideanField_conjTranspose_covariantDiffMatrix_mulVec_le (Pi.single · 1) U
    (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, ν), s.2)) z (fun μ ↦ ?_) (fun μ ↦ ?_)
  · rw [euclideanField_covariantDiffMatrix_mulVec, sub_add_cancel]
    have h2 := (layerDist_add_single_le (k := k) (Ω := Ω) hgeom.one_le (z - Pi.single μ 1) μ).1
    rw [sub_add_cancel] at h2
    have h3 := hnb _ ((layerDist_comm hL0' _ _).trans_le
      (h2.trans (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le _))))
    refine (norm_sub_le _ _).trans ?_
    rw [Unitary.norm_map]
    exact (add_le_add hz0 h3).trans_eq (two_mul _).symm
  · rw [euclideanField_covariantDiffMatrix_mulVec]
    have h3 := hnb _ ((layerDist_add_single_le (k := k) (Ω := Ω) hgeom.one_le z μ).1.trans
      (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le z)))
    refine (norm_sub_le _ _).trans ?_
    rw [Unitary.norm_map]
    exact (add_le_add h3 hz0).trans_eq (two_mul _).symm

omit [DecidableEq κ] in
/-- **A componentwise matrix read at a bond**: `(⊕_ν A) g` at `((z, ν), i)` is `A g_ν` at
`(z, i)`, `g_ν = g(·, ν)`. -/
theorem of_ite_component_mulVec_apply (A : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (g : ((ι → ZMod n) × ι) × κ → ℂ) (ν : ι) (z : ι → ZMod n) (i : κ) :
    ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
      A (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ g) ((z, ν), i) =
      (A *ᵥ fun q ↦ g ((q.1, ν), q.2)) (z, i) := by
  rw [← sum_ite_component_mul]
  simp only [mulVec, dotProduct, of_apply]
  refine sum_congr rfl fun b' _ ↦ ?_
  simp only [@eq_comm _ ν]

/-- **The equation of the part of a `1`-form in `S'`** (the Weitzenböck split at the bonds based in
`S'`): if `(Δ₁(U) + M) u = f` at those bonds and `u = v + w`, the components of `v` solve
`(Dᴴ D + M_s) v_ν = (f - (M - M_s ⊗ 1) u - 𝒦 w - (Dᴴ D + M_s)^⊕ w - 𝒦 v)_ν` at the sites of `S'`,
`𝒦 = Δ₁(U) - (Dᴴ D)^⊕` the curvature term. -/
theorem mulVec_component_eq_of_mulVec_eq_on
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {S' : Finset (ι → ZMod n)}
    {M Mc Δc Kc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {Ms : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hMc : Mc = of fun b b' ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0)
    (hΔc : Δc = of fun b b' ↦ if b.1.2 = b'.1.2 then
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0)
    (hKc : Kc = ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ - Δc)
    {u v w f : ((ι → ZMod n) × ι) × κ → ℂ} (huvw : u = v + w)
    (hTu : ∀ b : ((ι → ZMod n) × ι) × κ, b.1.1 ∈ S' →
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ u) b = f b)
    (ν : ι) (p : (ι → ZMod n) × κ) (hp : p.1 ∈ S') :
    (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ v ((s.1, ν), s.2)) p =
      (f - (M - Mc) *ᵥ u - Kc *ᵥ w - (Δc + Mc) *ᵥ w - Kc *ᵥ v) ((p.1, ν), p.2) := by
  have hmat : ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M =
      Kc + (Δc + Mc) + (M - Mc) := by
    rw [hKc]
    abel
  have hvec : (Δc + Mc) *ᵥ v = (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *ᵥ u -
      (M - Mc) *ᵥ u - Kc *ᵥ w - (Δc + Mc) *ᵥ w - Kc *ᵥ v := by
    rw [hmat, huvw]
    simp only [add_mulVec, mulVec_add, sub_mulVec]
    abel
  obtain ⟨z, i⟩ := p
  have h1 : ((Δc + Mc) *ᵥ v) ((z, ν), i) =
      (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ v ((s.1, ν), s.2)) (z, i) := by
    rw [add_mulVec, Pi.add_apply, hΔc, hMc, of_ite_component_mulVec_apply,
      of_ite_component_mulVec_apply, add_mulVec, Pi.add_apply]
  rw [← h1, hvec]
  simp only [Pi.sub_apply]
  rw [hTu ((z, ν), i) hp]

/-- **The componentwise operator on the part outside `S'`, at the sites of `S'`**: if `w`
vanishes at the bonds based in `S'`, `‖w(y, ν)‖ ≤ A e^{-r D(r(y), c)}` everywhere and `M_s` does
not couple `S'` to its complement, then at `z ∈ S'` the componentwise `Dᴴ D + M_s` of `w` is at
most `4 d e^{r (2 d + 1)} A e^{-r D(r(z), c)}`. -/
theorem norm_euclideanField_componentwise_mulVec_le_of_decay (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {S' : Finset (ι → ZMod n)}
    {Ms : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hMs : ∀ p q : (ι → ZMod n) × κ, p.1 ∈ S' → q.1 ∉ S' → Ms p q = 0)
    {Mc Δc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hMc : Mc = of fun b b' ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0)
    (hΔc : Δc = of fun b b' ↦ if b.1.2 = b'.1.2 then
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {w : ((ι → ZMod n) × ι) × κ → ℂ}
    (hw0 : ∀ b, b.1.1 ∈ S' → w b = 0) {A : ℝ}
    (hwb : ∀ y ν, ‖euclideanField w (y, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    {z : ι → ZMod n} (hz : z ∈ S') (ν : ι) :
    ‖euclideanField ((Δc + Mc) *ᵥ w) (z, ν)‖ ≤
      Fintype.card ι * (2 * (2 * (Real.exp (r * (2 * Fintype.card ι + 1)) * A *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))))) := by
  have e : euclideanField ((Δc + Mc) *ᵥ w) (z, ν) =
      euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        fun s ↦ w ((s.1, ν), s.2)) z := by
    ext i
    have h1 : ((Δc + Mc) *ᵥ w) ((z, ν), i) =
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ
          fun s ↦ w ((s.1, ν), s.2)) (z, i) := by
      rw [add_mulVec, Pi.add_apply, hΔc, hMc, of_ite_component_mulVec_apply,
        of_ite_component_mulVec_apply, add_mulVec, Pi.add_apply]
    have h2 : (Ms *ᵥ fun s ↦ w ((s.1, ν), s.2)) (z, i) = 0 := by
      simp only [mulVec, dotProduct]
      refine sum_eq_zero fun q _ ↦ ?_
      by_cases hq : q.1 ∈ S'
      · rw [hw0 ((q.1, ν), q.2) hq, mul_zero]
      · rw [hMs (z, i) q hz hq, zero_mul]
    simp only [euclideanField, PiLp.toLp_apply]
    rw [h1, add_mulVec, Pi.add_apply, h2, add_zero]
  rw [e]
  exact norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le_of_decay hgeom U hr
    (fun y ↦ hwb y ν) z

/-- **The bounds of a sum from the bounds of its parts**: if `u = v + w`, `v` has the value and
covariant gradient bounds with constant `C_v` at `(x, ν)` and `‖w(y, ν)‖ ≤ A e^{-r D(r(y), c)}` at
every site, then `u` has them with `C_v + 2 e^{r (2 d + 2)} A`. -/
theorem norm_euclideanField_le_of_eq_add (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {r : ℝ} (hr : 0 ≤ r)
    {c : ι → ZMod n} {u v w : ((ι → ZMod n) × ι) × κ → ℂ} (huvw : u = v + w) {Cv A : ℝ}
    (hA : 0 ≤ A) (x : ι → ZMod n) (ν : ι)
    (hwb : ∀ y, ‖euclideanField w (y, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    (hv : ‖euclideanField v (x, ν)‖ ≤ Cv * layerScale L k Ω x ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ v ((s.1, ν), s.2)) (x, μ)‖ ≤
        Cv * layerScale L k Ω x *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c))) :
    ‖euclideanField u (x, ν)‖ ≤ (Cv + 2 * Real.exp (r * (2 * Fintype.card ι + 2)) * A) *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
      (Cv + 2 * Real.exp (r * (2 * Fintype.card ι + 2)) * A) * layerScale L k Ω x *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hx1 : 1 ≤ layerScale L k Ω x := one_le_layerScale hgeom.one_le x
  have hE' : Real.exp (r * (2 * Fintype.card ι + 1)) ≤
      Real.exp (r * (2 * Fintype.card ι + 2)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only) hr)
  have hnb : ∀ y, layerDist 𝕋 (L : ℝ) k Ω x y ≤ 1 → ‖euclideanField w (y, ν)‖ ≤
      Real.exp (r * (2 * Fintype.card ι + 2)) * A *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := fun y hy ↦ by
    refine (hwb y).trans ?_
    calc A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) ≤
          A * (Real.exp (r * (2 * Fintype.card ι + 1)) *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c))) :=
          mul_le_mul_of_nonneg_left
            (exp_neg_mul_layerDist_layerCorner_le_of_layerDist_le_one hgeom hr c hy) hA
      _ ≤ A * (Real.exp (r * (2 * Fintype.card ι + 2)) *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c))) := by gcongr
      _ = _ := by ring
  have hxx : layerDist 𝕋 (L : ℝ) k Ω x x ≤ 1 := by
    rw [layerDist_self (Nat.cast_nonneg L)]
    exact zero_le_one
  have hst : ∀ μ : ι, layerDist 𝕋 (L : ℝ) k Ω x (x + Pi.single μ 1) ≤ 1 := fun μ ↦
    (layerDist_add_single_le hgeom.one_le x μ).1.trans
      (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le x))
  have h0 : 0 ≤ Real.exp (r * (2 * Fintype.card ι + 2)) * A *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by positivity
  refine ⟨?_, fun μ ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ 2 * layerScale L k Ω x ^ 2 := by
      have := one_le_pow₀ (n := 2) hx1
      linarith only [this]
    have h2 : Real.exp (r * (2 * Fintype.card ι + 2)) * A *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ≤
        2 * Real.exp (r * (2 * Fintype.card ι + 2)) * A * layerScale L k Ω x ^ 2 *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
      (le_mul_of_one_le_right h0 h1).trans_eq (by ring)
    rw [huvw, euclideanField_add]
    exact (norm_add_le _ _).trans ((add_le_add hv.1 ((hnb x hxx).trans h2)).trans_eq (by ring))
  · have hgw : ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, ν), s.2)) (x, μ)‖ ≤
        2 * Real.exp (r * (2 * Fintype.card ι + 2)) * A * layerScale L k Ω x *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
      have hw1 : ‖euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2))
          (x + Pi.single μ 1)‖ ≤ Real.exp (r * (2 * Fintype.card ι + 2)) * A *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
        rw [show euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) (x + Pi.single μ 1) =
          euclideanField w (x + Pi.single μ 1, ν) from rfl]
        exact hnb _ (hst μ)
      have hw2 : ‖euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) x‖ ≤
          Real.exp (r * (2 * Fintype.card ι + 2)) * A *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
        rw [show euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) x =
          euclideanField w (x, ν) from rfl]
        exact hnb x hxx
      rw [euclideanField_covariantDiffMatrix_mulVec]
      refine (norm_sub_le _ _).trans ?_
      rw [Unitary.norm_map]
      refine (add_le_add hw1 hw2).trans ?_
      · calc Real.exp (r * (2 * Fintype.card ι + 2)) * A *
              Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) +
            Real.exp (r * (2 * Fintype.card ι + 2)) * A *
              Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ≤
            Real.exp (r * (2 * Fintype.card ι + 2)) * A *
              Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) *
                (2 * layerScale L k Ω x) := by
              have h2 : (2 : ℝ) ≤ 2 * layerScale L k Ω x := by linarith only [hx1]
              exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h2 h0)
          _ = _ := by ring
    have e2 : (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν), s.2)) =
        (fun s ↦ v ((s.1, ν), s.2)) + fun s ↦ w ((s.1, ν), s.2) := by
      rw [huvw]
      rfl
    rw [e2, mulVec_add, euclideanField_add]
    exact (norm_add_le _ _).trans ((add_le_add (hv.2 μ) hgw).trans_eq (by ring))

/-- **A `1`-form solving the equation of a domain, pointwise, from the Dirichlet bootstrap** (one
geometry; the premises named): if `(Δ₁(U) + M) u = f` at the bonds based in `S'`, `G_s` inverts
`Dᴴ D + M_s` with Dirichlet conditions outside `S'` and has the bounds (27.1) on sources on one
cell, `M_s` does not couple `S'` to its complement, the plaquettes at the bonds based in `S'` are
within `κ₀ ℓ(p)⁻²` of `1`, the forcing `f - (M - M_s ⊗ 1) u` is at most `A₀ e^{-r D(r(z), c)}` at
the sites `z` of `S'` and `u` is at most `A₁ e^{-r D(r(y), c)}` at the sites `y` outside `S'`, then
`‖u(x, ν)‖ ≤ C_u ℓ(x)² e^{-r D(r(x), c)}` and `‖(∇_U u_ν)(x, μ)‖ ≤ C_u ℓ(x) e^{-r D(r(x), c)}` at
every site, `C_u = 2 c_p κ_r (A₀ + (d L² κ₀ + 4 d) E A₁) + 2 E A₁`, `E = e^{r (2 d + 2)}`. -/
theorem norm_euclideanField_le_of_mulVec_eq_on (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {S' : Finset (ι → ZMod n)}
    (hU : ∀ x ∈ S', ∀ p : LatticePlaquette (ι → ZMod n) ι, (∃ μ, p.site = x - Pi.single μ 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {Gs Ms : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hGs : ∀ v g : (ι → ZMod n) × κ → ℂ, (∀ p, p.1 ∉ S' → v p = 0) →
      (∀ p, p.1 ∈ S' → (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ v) p = g p) →
      v = Gs *ᵥ g)
    (hMs : ∀ p q : (ι → ZMod n) × κ, p.1 ∈ S' → q.1 ∉ S' → Ms p q = 0)
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ (Gs *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : 2 * r ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 * (ϱ - 1))
    (hsmall : c_p * layerSumConst (Fintype.card ι) L r *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2))) ≤ 1 / 2)
    {c : ι → ZMod n} {u f : ((ι → ZMod n) × ι) × κ → ℂ}
    (hTu : ∀ b : ((ι → ZMod n) × ι) × κ, b.1.1 ∈ S' →
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ u) b = f b)
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hf : ∀ z ∈ S', ∀ ν, ‖euclideanField (f - (M - of fun b b' : ((ι → ZMod n) × ι) × κ ↦
        if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ u) (z, ν)‖ ≤
      A₀ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hw : ∀ y ∉ S', ∀ ν, ‖euclideanField u (y, ν)‖ ≤
      A₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField u (x, ν)‖ ≤
        (2 * c_p * layerSumConst (Fintype.card ι) L r * (A₀ + (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ +
          4 * Fintype.card ι) * Real.exp (r * (2 * Fintype.card ι + 2)) * A₁) +
          2 * Real.exp (r * (2 * Fintype.card ι + 2)) * A₁) * layerScale L k Ω x ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
      (2 * c_p * layerSumConst (Fintype.card ι) L r * (A₀ + (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ +
          4 * Fintype.card ι) * Real.exp (r * (2 * Fintype.card ι + 2)) * A₁) +
          2 * Real.exp (r * (2 * Fintype.card ι + 2)) * A₁) * layerScale L k Ω x *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  obtain ⟨Mc, hMc⟩ : ∃ Mc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Mc = of fun b b' ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨Δc, hΔc⟩ : ∃ Δc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Δc = of fun b b' ↦ if b.1.2 = b'.1.2 then
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Kc = ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ - Δc :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ((ι → ZMod n) × ι) × κ → ℂ,
      v = fun b ↦ if b.1.1 ∈ S' then u b else 0 := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : ((ι → ZMod n) × ι) × κ → ℂ,
      w = fun b ↦ if b.1.1 ∈ S' then 0 else u b := ⟨_, rfl⟩
  rw [← hMc] at hf
  have huvw : u = v + w := by
    funext b
    by_cases hb : b.1.1 ∈ S' <;> simp [hv, hw', hb]
  have hw0 : ∀ b, b.1.1 ∈ S' → w b = 0 := fun b hb ↦ by simp [hw', hb]
  have hwb : ∀ y ν', ‖euclideanField w (y, ν')‖ ≤
      A₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro y ν'
    by_cases hy : y ∈ S'
    · have e : euclideanField w (y, ν') = 0 := by
        ext i
        simp [euclideanField, hw', hy]
      rw [e, norm_zero]
      positivity
    · have e : euclideanField w (y, ν') = euclideanField u (y, ν') := by
        ext i
        simp [euclideanField, hw', hy]
      rw [e]
      exact hw y hy ν'
  have hwb2 : ∀ z μ, ‖euclideanField w (z, μ)‖ ≤ A₁ * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := fun z μ ↦ by
    have h1 : 1 ≤ layerScale L k Ω z ^ 2 := one_le_pow₀ (one_le_layerScale hgeom.one_le z)
    calc ‖euclideanField w (z, μ)‖ ≤
          A₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := hwb z μ
      _ = A₁ * 1 * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
        rw [mul_one]
      _ ≤ A₁ * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by gcongr
  have hKv : ∀ (g : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ), 0 ≤ N → (∀ z μ,
      ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν', ‖euclideanField (Kc *ᵥ g) (z, ν')‖ ≤
        Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro g N hN hle z hz ν'
    have h := norm_euclideanField_curvature_mulVec_le_of_decay_local hgeom hadj hκ₀ z (hU z hz)
      hr.le hN hle ν'
    rw [← hΔc, ← hKc] at h
    exact h
  have hFb : ∀ z ∈ S', ∀ ν', ‖euclideanField (f - (M - Mc) *ᵥ u - Kc *ᵥ w - (Δc + Mc) *ᵥ w)
      (z, ν')‖ ≤ (A₀ + (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ + 4 * Fintype.card ι) *
        Real.exp (r * (2 * Fintype.card ι + 2)) * A₁) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z hz ν'
    have hE' : Real.exp (r * (2 * Fintype.card ι + 1)) ≤
        Real.exp (r * (2 * Fintype.card ι + 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only) hr.le)
    have h3 : ‖euclideanField ((Δc + Mc) *ᵥ w) (z, ν')‖ ≤
        Fintype.card ι * (4 * (Real.exp (r * (2 * Fintype.card ι + 2)) * A₁)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
      refine (norm_euclideanField_componentwise_mulVec_le_of_decay hgeom U hMs hMc hΔc hr.le hw0
        hwb hz ν').trans ?_
      calc Fintype.card ι * (2 * (2 * (Real.exp (r * (2 * Fintype.card ι + 1)) * A₁ *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))))) =
          Fintype.card ι * (4 * (Real.exp (r * (2 * Fintype.card ι + 1)) * A₁)) *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by ring
        _ ≤ _ := by gcongr
    rw [euclideanField_sub, euclideanField_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
      ((add_le_add (add_le_add (hf z hz ν') (hKv w A₁ hA₁ hwb2 z hz ν')) h3).trans_eq ?_))
    ring
  have hcore := norm_euclideanField_le_of_eq_componentwise_sub_on hgeom hϱ hsep hGs hcp hG hr
    hrδ hcond (K := Kc)
    (c_K := Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)))
    (by positivity) (u := v) (fun b hb ↦ by simp [hv, hb]) (hKv v) hsmall
    (F := f - (M - Mc) *ᵥ u - Kc *ᵥ w - (Δc + Mc) *ᵥ w) (by positivity) hFb
    (fun ν' p hp ↦ mulVec_component_eq_of_mulVec_eq_on hMc hΔc hKc huvw hTu ν' p hp) x ν
  exact norm_euclideanField_le_of_eq_add hgeom hr.le huvw hA₁ x ν (fun y ↦ hwb y ν) hcore

omit [DecidableEq κ] in
/-- **The first estimate of (25.17) for the extension by zero of an operator of a domain**: if `G`
on the bonds of `S` has the weighted decay bound at rate `t` with constant `C`, its extension by
zero along an injection `e` into the bonds of the torus that keeps the bond has the same bound. -/
theorem norm_star_dotProduct_of_extend_mulVec_le {S : Finset (ι → ZMod n)}
    {G : Matrix (BondOn S κ) (BondOn S κ) ℂ} {t C : ℝ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn S κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ (G *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    (hC : 0 ≤ C) {e : BondOn S κ → BondOn (univ : Finset (ι → ZMod n)) κ}
    (he : Function.Injective e) (hev : ∀ a, (e a).1 = a.1)
    (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ)
    (f g : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) :
    ‖star g ⬝ᵥ ((Matrix.of fun i j ↦ Function.extend e (fun a ↦ Function.extend e (G a) 0 j) 0 i) *ᵥ
      f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hsum : ∀ h : BondOn (univ : Finset (ι → ZMod n)) κ → ℝ, (∀ j, 0 ≤ h j) →
      ∑ a, h (e a) ≤ ∑ j, h j := fun h h0 ↦
    (le_of_eq (sum_map univ ⟨e, he⟩ h).symm).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ h0 j)
  have hw : ∀ w : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ a, layerScale L k Ω a.1.1.1 ^ 2 * ‖(w ∘ e) a‖ ^ 2 ≤
        ∑ j, layerScale L k Ω j.1.1.1 ^ 2 * ‖w j‖ ^ 2 := fun w ↦
    (le_of_eq (sum_congr rfl fun a _ ↦ by rw [Function.comp_apply, ← hev a])).trans
      (hsum (fun j ↦ layerScale L k Ω j.1.1.1 ^ 2 * ‖w j‖ ^ 2) fun j ↦ by positivity)
  rw [Matrix.star_dotProduct_of_extend_mulVec he]
  refine (hG F hF D₀ (f ∘ e) (g ∘ e) (fun i hi ↦ by rw [← hev i]; exact hf _ hi)
    fun i hi ↦ by rw [← hev i]; exact hg _ hi).trans ?_
  have hg' := hw g
  have hf' := hw f
  gcongr

end Bootstrap

/-- info:
'LatticeGauge.Multiscale.eq_dirichletSolution_of_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.eq_dirichletSolution_of_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_curvature_mulVec_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_curvature_mulVec_le_local

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_curvature_mulVec_le_of_decay_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_curvature_mulVec_le_of_decay_local

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_eq_componentwise_sub_on'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_eq_componentwise_sub_on

/-- info:
'LatticeGauge.Multiscale.exp_neg_mul_layerDist_layerCorner_le_of_layerDist_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exp_neg_mul_layerDist_layerCorner_le_of_layerDist_le_one

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le_of_decay

/-- info:
'LatticeGauge.Multiscale.of_ite_component_mulVec_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.of_ite_component_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.mulVec_component_eq_of_mulVec_eq_on'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mulVec_component_eq_of_mulVec_eq_on

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_componentwise_mulVec_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_componentwise_mulVec_le_of_decay

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_eq_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_eq_add

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_mulVec_eq_on'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_mulVec_eq_on

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_of_extend_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_of_extend_mulVec_le

end LatticeGauge.Multiscale
