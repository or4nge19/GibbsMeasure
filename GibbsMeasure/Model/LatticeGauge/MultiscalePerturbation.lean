/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePointwise
public import GibbsMeasure.Model.LatticeGauge.CellPathAverage

/-!
# The local comparison of the multiscale covariant operator near the trivial field

The input of T. Bałaban, CMP 99 (1985) Corollary 3.5 for the pointwise bounds (3.42) of the
multiscale covariant Green function `G'(U)`: the local comparison of
`LatticeGauge.Multiscale.MultiscalePointwise` with the flat single-layer operators, for vector
fields and a gauge field `U` close to `1` at the scale of the layers, with the averaging
`Q = cellKernelMatrix M` of an averaging kernel `M` within `δ` of the axial cell sum (the axial
cell sum itself, `δ = 0`, or the average of gauge transformations of CMP 98 (78)–(80),
`LatticeGauge.Multiscale.isAveragingKernel_gaugeAverageKernel`).

For a colour `j` and the test field `χ K e_j` (`colourField`), the form of `B_U`
(`star_dotProduct_multiscaleOperator_mulVec`) differs from the flat one
(`sum_mul_flatMultiscaleOperator_mulVec`) by

* the defect of the links (`norm_covariantDefect_le`): after a summation by parts it is the
  divergence of `U - 1` (`linkDivergence`) against `u`, plus `U - 1` against the differences of
  `u` and against `D_U u`;
* the defect of the cells (`norm_cellKernelDefect_le`, from one pair of a cell,
  `norm_inner_kernel_sub_le`): the transports `T - 1` and `2 δ` against `u`, the transports near
  `1` if the links are (`norm_layerTransport_sub_one_le`).

With the complex comparison identity (`sum_mul_layerForm_mulVec_mul_eq`) and the weighted `L²`
bounds of `B_U⁻¹` and `D_U B_U⁻¹`, `norm_sum_layerForm_mulVec_covariant_le` bounds the row of the
comparison by the flat terms of the local estimate plus `c' (α + δ) A ℓ^p Y`, when near `x` the
links are within `α ℓ⁻¹` of `1`, the divergence within `α ℓ⁻²` of `0`, `‖u‖ ≤ ℓ² Y` and
`‖D_U u‖ ≤ ℓ Y`; the local lemmas are `norm_covariantDefect_le_of_local`,
`norm_cellDefect_le_of_local` and `norm_sum_linkTransport_le`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-! ### The comparison identity over a commutative ring -/

section Algebra

variable {X Y R : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [CommRing R]

/-- **The comparison identity**, for any difference matrix `D` (`(D w)(l) = w(t l) - w(s l)`) and
penalties `P`, `P'`: `⟨K, (DᵀD + P')(χ u)⟩ = ⟨χ K, (DᵀD + P) u⟩ + ⟨Mᵀ K + K DᵀD χ, u⟩ -
⟨(K ∘ s + K ∘ t) D χ, D u⟩`, `M = P' χ - χ P`. -/
theorem dotProduct_comparison_eq (D : Matrix Y X R) (s t : Y → X)
    (hD : ∀ w l, (D *ᵥ w) l = w (t l) - w (s l)) (P P' : Matrix X X R) (K χ u : X → R) :
    K ⬝ᵥ ((Dᵀ * D + P') *ᵥ fun z ↦ χ z * u z) =
      (fun z ↦ χ z * K z) ⬝ᵥ ((Dᵀ * D + P) *ᵥ u) +
        (((P' * diagonal χ - diagonal χ * P)ᵀ *ᵥ K) + fun z ↦ K z * ((Dᵀ * D) *ᵥ χ) z) ⬝ᵥ u -
        (fun l ↦ (K (s l) + K (t l)) * (D *ᵥ χ) l) ⬝ᵥ (D *ᵥ u) := by
  have hgram : ∀ a b : X → R, a ⬝ᵥ ((Dᵀ * D) *ᵥ b) = (D *ᵥ a) ⬝ᵥ (D *ᵥ b) := fun a b ↦ by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hd : ∀ w, diagonal χ *ᵥ w = fun z ↦ χ z * w z := fun w ↦
    funext fun z ↦ mulVec_diagonal _ _ _
  have hpen : K ⬝ᵥ (P' *ᵥ fun z ↦ χ z * u z) - (fun z ↦ χ z * K z) ⬝ᵥ (P *ᵥ u) =
      ((P' * diagonal χ - diagonal χ * P)ᵀ *ᵥ K) ⬝ᵥ u := by
    rw [mulVec_transpose, ← dotProduct_mulVec, sub_mulVec, dotProduct_sub, ← mulVec_mulVec,
      ← mulVec_mulVec, hd, hd]
    congr 1
    simp only [dotProduct]
    exact sum_congr rfl fun z _ ↦ by ring
  have hlap : K ⬝ᵥ ((Dᵀ * D) *ᵥ fun z ↦ χ z * u z) -
      (fun z ↦ χ z * K z) ⬝ᵥ ((Dᵀ * D) *ᵥ u) =
      (fun z ↦ K z * ((Dᵀ * D) *ᵥ χ) z) ⬝ᵥ u -
        (fun l ↦ (K (s l) + K (t l)) * (D *ᵥ χ) l) ⬝ᵥ (D *ᵥ u) := by
    have e2 : (fun z ↦ K z * ((Dᵀ * D) *ᵥ χ) z) ⬝ᵥ u =
        (fun z ↦ K z * u z) ⬝ᵥ ((Dᵀ * D) *ᵥ χ) := by
      simp only [dotProduct]
      exact sum_congr rfl fun z _ ↦ by ring
    rw [e2, hgram, hgram, hgram]
    simp only [dotProduct, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [hD]
    ring
  rw [add_mulVec, dotProduct_add, add_mulVec, dotProduct_add, add_dotProduct]
  linear_combination hpen + hlap

end Algebra

/-! ### The form of the multiscale operator on vector fields -/

section Form

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The form of the multiscale operator**:
`⟨w, B u⟩ = ⟨D w, D u⟩ + ∑_b W(b) conj((Q w)(b)) (Q u)(b)`. -/
theorem star_dotProduct_multiscaleOperator_mulVec
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (w v : (ι → ZMod n) × κ → ℂ) :
    star w ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v) =
      star (torusDiffMatrix U *ᵥ w) ⬝ᵥ (torusDiffMatrix U *ᵥ v) +
        ∑ b, (cellWeight L k Ω a b.1 : ℂ) * (star ((Q *ᵥ w) b) * (Q *ᵥ v) b) := by
  rw [multiscaleOperator, multiscaleOperatorW, add_mulVec, dotProduct_add, ← mulVec_mulVec,
    star_dotProduct_conjTranspose_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    star_dotProduct_conjTranspose_mulVec]
  congr 1
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  exact sum_congr rfl fun b _ ↦ by ring

/-- The covariant difference of a field, as a vector of the colour space. -/
theorem euclideanField_torusDiffMatrix_mulVec
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (v : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    euclideanField (torusDiffMatrix U *ᵥ v) (y, μ) =
      (U ⟨y, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField v (y + Pi.single μ 1)) - euclideanField v y := by
  ext i
  simp only [euclideanField, torusDiffMatrix, covariantDiffMatrix_mulVec, ite_true]

omit [DecidableEq κ] in
/-- A pairing of fields on pairs `(·, colour)` is the sum of the inner products of the colour
vectors. -/
theorem star_dotProduct_eq_sum_inner {Z : Type*} [Fintype Z] (w v : Z × κ → ℂ) :
    star w ⬝ᵥ v = ∑ z, inner ℂ (euclideanField w z) (euclideanField v z) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, PiLp.inner_apply,
    euclideanField, RCLike.inner_apply, RCLike.star_def]
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

end Form

/-! ### The defects of the links and of the cells -/

section Defect

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The field `c e_j` of the colour `j` with real amplitude `c`. -/
def colourField {X : Type*} (c : X → ℝ) (j : κ) : X × κ → ℂ :=
  fun p ↦ if p.2 = j then (c p.1 : ℂ) else 0

omit [Fintype κ] in
theorem euclideanField_colourField {X : Type*} (c : X → ℝ) (j : κ) (z : X) :
    euclideanField (colourField c j) z = (c z : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
  ext i
  simp only [euclideanField, colourField, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **The defect of one link**: for `V` and real amplitudes `c_t`, `c_s`,
`⟨c_t V e_j - c_s e_j, V φ_t - φ_s⟩ - (c_t - c_s)(φ_t - φ_s)_j =
(c_t - c_s) ((V - 1) φ_t)_j + c_t ⟨(V - 1) e_j, V φ_t - φ_s⟩`. -/
theorem inner_link_sub_eq (V : 𝔼 →L[ℂ] 𝔼) (ct cs : ℝ) (j : κ) (φt φs : 𝔼) :
    inner ℂ ((ct : ℂ) • V (EuclideanSpace.single j 1) - (cs : ℂ) • EuclideanSpace.single j 1)
        (V φt - φs) - ((ct - cs : ℝ) : ℂ) * (φt j - φs j) =
      ((ct - cs : ℝ) : ℂ) * ((V φt - φt) j) +
        (ct : ℂ) * inner ℂ (V (EuclideanSpace.single j 1) - EuclideanSpace.single j 1)
          (V φt - φs) := by
  have e : (ct : ℂ) • V (EuclideanSpace.single j 1) - (cs : ℂ) • EuclideanSpace.single j 1 =
      ((ct - cs : ℝ) : ℂ) • EuclideanSpace.single j 1 +
        (ct : ℂ) • (V (EuclideanSpace.single j 1) - EuclideanSpace.single j 1) := by
    push_cast
    rw [smul_sub, sub_smul]
    abel
  rw [e, inner_add_left, inner_smul_left, inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [Complex.conj_ofReal, map_one, one_mul, PiLp.sub_apply]
  ring

/-- The lattice divergence `∑_μ (U(z - e_μ, μ) - U(z, μ))` of a gauge field. -/
noncomputable def linkDivergence (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (z : ι → ZMod n) : 𝔼 →L[ℂ] 𝔼 :=
  LatticeGauge.divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) z

omit [NeZero n] [DecidableEq κ] in
theorem linkDivergence_apply
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (z : ι → ZMod n) :
    linkDivergence U z =
      ∑ μ, ((U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - U ⟨z, μ⟩) :=
  LatticeGauge.divergence_apply (Pi.single · 1) _ z

/-- The flat pairing `∑_{(y, μ)} (c(y + e_μ) - c(y)) (u_j(y + e_μ) - u_j(y))`. -/
noncomputable def flatLinkPairing (c : (ι → ZMod n) → ℝ) (j : κ)
    (u : (ι → ZMod n) × κ → ℂ) : ℂ :=
  ∑ p : (ι → ZMod n) × ι, ((c (p.1 + Pi.single p.2 1) - c p.1 : ℝ) : ℂ) *
    (u (p.1 + Pi.single p.2 1, j) - u (p.1, j))

/-- **The defect of the links.** The covariant pairing of the colour field `c e_j` with `u`
differs from the flat pairing by at most
`∑_z |c| ‖div U‖ ‖u‖ + ∑_{(y, μ)} |c(y)| ‖U - 1‖ ‖u(y + e_μ) - u(y)‖ +
∑_{(y, μ)} |c(y + e_μ)| ‖U - 1‖ ‖D_U u‖`. -/
theorem norm_covariantDefect_le (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (c : (ι → ZMod n) → ℝ) (j : κ) (u : (ι → ZMod n) × κ → ℂ) :
    ‖star (torusDiffMatrix U *ᵥ colourField c j) ⬝ᵥ (torusDiffMatrix U *ᵥ u) -
        flatLinkPairing c j u‖ ≤
      ∑ z, |c z| * ‖linkDivergence U z‖ * ‖euclideanField u z‖ +
        ∑ p : (ι → ZMod n) × ι, |c p.1| * ‖(U ⟨p.1, p.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ *
          ‖euclideanField u (p.1 + Pi.single p.2 1) - euclideanField u p.1‖ +
        ∑ p : (ι → ZMod n) × ι, |c (p.1 + Pi.single p.2 1)| *
          ‖(U ⟨p.1, p.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ *
          ‖euclideanField (torusDiffMatrix U *ᵥ u) p‖ := by
  set φ := euclideanField u
  set e := EuclideanSpace.single j (1 : ℂ)
  set V : (ι → ZMod n) × ι → 𝔼 →L[ℂ] 𝔼 := fun p ↦ (U ⟨p.1, p.2⟩ : 𝔼 →L[ℂ] 𝔼)
  set Dφ := euclideanField (torusDiffMatrix U *ᵥ u)
  have hDφ : ∀ p : (ι → ZMod n) × ι, Dφ p = V p (φ (p.1 + Pi.single p.2 1)) - φ p.1 :=
    fun p ↦ euclideanField_torusDiffMatrix_mulVec U u p.1 p.2
  -- the pairing bond by bond
  have hpair : star (torusDiffMatrix U *ᵥ colourField c j) ⬝ᵥ (torusDiffMatrix U *ᵥ u) -
      flatLinkPairing c j u = ∑ p : (ι → ZMod n) × ι,
        ((((c (p.1 + Pi.single p.2 1) - c p.1 : ℝ) : ℂ) *
          ((V p (φ (p.1 + Pi.single p.2 1)) - φ (p.1 + Pi.single p.2 1)) j)) +
        (c (p.1 + Pi.single p.2 1) : ℂ) * inner ℂ (V p e - e) (Dφ p)) := by
    rw [star_dotProduct_eq_sum_inner, flatLinkPairing, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [euclideanField_torusDiffMatrix_mulVec, euclideanField_torusDiffMatrix_mulVec,
      euclideanField_colourField, euclideanField_colourField, map_smul, hDφ]
    have := inner_link_sub_eq (V p) (c (p.1 + Pi.single p.2 1)) (c p.1) j
      (φ (p.1 + Pi.single p.2 1)) (φ p.1)
    simp only [φ, euclideanField] at this ⊢
    exact this
  -- summation by parts of the first term
  have hparts : ∑ p : (ι → ZMod n) × ι, ((c (p.1 + Pi.single p.2 1) - c p.1 : ℝ) : ℂ) *
      ((V p (φ (p.1 + Pi.single p.2 1)) - φ (p.1 + Pi.single p.2 1)) j) =
      ∑ z, (c z : ℂ) * ((linkDivergence U z) (φ z)) j -
        ∑ p : (ι → ZMod n) × ι, (c p.1 : ℂ) *
          ((V p - 1) (φ (p.1 + Pi.single p.2 1) - φ p.1)) j := by
    have hshift : ∀ μ : ι, ∑ y, (c (y + Pi.single μ 1) : ℂ) *
        ((V (y, μ) (φ (y + Pi.single μ 1)) - φ (y + Pi.single μ 1)) j) =
        ∑ z, (c z : ℂ) * (((U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (φ z) - φ z) j) := fun μ ↦
      Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun y ↦ by
        simp only [Equiv.coe_addRight, add_sub_cancel_right, V]
    have hsplit : ∀ p : (ι → ZMod n) × ι,
        ((c (p.1 + Pi.single p.2 1) - c p.1 : ℝ) : ℂ) *
          ((V p (φ (p.1 + Pi.single p.2 1)) - φ (p.1 + Pi.single p.2 1)) j) =
        (c (p.1 + Pi.single p.2 1) : ℂ) *
            ((V p (φ (p.1 + Pi.single p.2 1)) - φ (p.1 + Pi.single p.2 1)) j) -
          (c p.1 : ℂ) * ((V p (φ p.1) - φ p.1) j) -
          (c p.1 : ℂ) * ((V p - 1) (φ (p.1 + Pi.single p.2 1) - φ p.1)) j := fun p ↦ by
      simp only [_root_.sub_apply, one_apply_eq_self, map_sub, PiLp.sub_apply]
      push_cast
      ring
    set F : (ι → ZMod n) → ι → ℂ := fun y μ ↦ (c (y + Pi.single μ 1) : ℂ) *
      ((V (y, μ) (φ (y + Pi.single μ 1)) - φ (y + Pi.single μ 1)) j)
    set G : (ι → ZMod n) → ι → ℂ := fun y μ ↦ (c y : ℂ) * ((V (y, μ) (φ y) - φ y) j)
    have hA : ∑ p : (ι → ZMod n) × ι, F p.1 p.2 =
        ∑ μ, ∑ z, (c z : ℂ) * (((U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (φ z) - φ z) j) := by
      rw [Fintype.sum_prod_type', sum_comm]
      exact sum_congr rfl fun μ _ ↦ hshift μ
    have hB : ∑ p : (ι → ZMod n) × ι, G p.1 p.2 =
        ∑ μ, ∑ z, (c z : ℂ) * (((U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (φ z) - φ z) j) := by
      rw [Fintype.sum_prod_type', sum_comm]
    rw [sum_congr rfl fun p _ ↦ hsplit p, sum_sub_distrib, sum_sub_distrib]
    change ∑ p : (ι → ZMod n) × ι, F p.1 p.2 - ∑ p : (ι → ZMod n) × ι, G p.1 p.2 - _ = _
    rw [hA, hB]
    congr 1
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [← mul_sub]
    rw [← mul_sum, linkDivergence_apply]
    congr 1
    rw [_root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [_root_.sub_apply, PiLp.sub_apply]
    ring
  rw [hpair, sum_add_distrib, hparts]
  -- the bounds
  have hcomp : ∀ v : 𝔼, ‖v j‖ ≤ ‖v‖ := fun v ↦ PiLp.norm_apply_le v j
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : ‖∑ z, (c z : ℂ) * ((linkDivergence U z) (φ z)) j‖ ≤
      ∑ z, |c z| * ‖linkDivergence U z‖ * ‖φ z‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hcomp _).trans (ContinuousLinearMap.le_opNorm _ _))
      (abs_nonneg _)
  have h2 : ‖∑ p : (ι → ZMod n) × ι, (c p.1 : ℂ) *
      ((V p - 1) (φ (p.1 + Pi.single p.2 1) - φ p.1)) j‖ ≤
      ∑ p : (ι → ZMod n) × ι, |c p.1| * ‖(U ⟨p.1, p.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ *
        ‖φ (p.1 + Pi.single p.2 1) - φ p.1‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hcomp _).trans (ContinuousLinearMap.le_opNorm _ _))
      (abs_nonneg _)
  have h3 : ‖∑ p : (ι → ZMod n) × ι, (c (p.1 + Pi.single p.2 1) : ℂ) *
      inner ℂ (V p e - e) (Dφ p)‖ ≤
      ∑ p : (ι → ZMod n) × ι, |c (p.1 + Pi.single p.2 1)| *
        ‖(U ⟨p.1, p.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ * ‖Dφ p‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : V p e - e = ((U ⟨p.1, p.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1) e := by
      simp [V]
    rw [this]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [he, mul_one])
  calc ‖∑ z, (c z : ℂ) * ((linkDivergence U z) (φ z)) j -
        ∑ p : (ι → ZMod n) × ι, (c p.1 : ℂ) * ((V p - 1) (φ (p.1 + Pi.single p.2 1) - φ p.1)) j +
        ∑ p : (ι → ZMod n) × ι, (c (p.1 + Pi.single p.2 1) : ℂ) * inner ℂ (V p e - e) (Dφ p)‖
      ≤ ‖∑ z, (c z : ℂ) * ((linkDivergence U z) (φ z)) j‖ +
        ‖∑ p : (ι → ZMod n) × ι, (c p.1 : ℂ) *
          ((V p - 1) (φ (p.1 + Pi.single p.2 1) - φ p.1)) j‖ +
        ‖∑ p : (ι → ZMod n) × ι, (c (p.1 + Pi.single p.2 1) : ℂ) *
          inner ℂ (V p e - e) (Dφ p)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

omit [LinearOrder ι] in
/-- The kernel average of a field, as a vector of the colour space. -/
theorem euclideanField_cellKernelMatrix_mulVec [DecidableEq ι]
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (v : (ι → ZMod n) × κ → ℂ)
    (c : ι → ZMod n) :
    euclideanField (cellKernelMatrix L k Ω M *ᵥ v) c =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), M c x (euclideanField v x) := by
  ext i
  simp only [euclideanField]
  rw [cellKernelMatrix_mulVec]
  rfl

omit [Fintype ι] [LinearOrder ι] [NeZero n] [DecidableEq κ] in
/-- **One pair of a cell**: for kernels within `δ` of `W T`, `W`, `T` unitary and `‖M_y‖ ≤ 1`,
`‖⟨M_z e, M_y φ⟩ - ⟨e, φ⟩‖ ≤ (‖T_y - 1‖ + ‖T_z - 1‖ + 2 δ) ‖φ‖` for a unit vector `e`. -/
theorem norm_inner_kernel_sub_le (W Tz Ty : unitary (𝔼 →L[ℂ] 𝔼)) {Mz My : 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hMy : ‖My‖ ≤ 1) (hz : ‖Mz - (W : 𝔼 →L[ℂ] 𝔼) * Tz‖ ≤ δ)
    (hy : ‖My - (W : 𝔼 →L[ℂ] 𝔼) * Ty‖ ≤ δ) {e : 𝔼} (he : ‖e‖ = 1) (φ : 𝔼) :
    ‖inner ℂ (Mz e) (My φ) - inner ℂ e φ‖ ≤
      (‖(Ty : 𝔼 →L[ℂ] 𝔼) - 1‖ + ‖(Tz : 𝔼 →L[ℂ] 𝔼) - 1‖ + 2 * δ) * ‖φ‖ := by
  set Ez := Mz - (W : 𝔼 →L[ℂ] 𝔼) * Tz
  set Ey := My - (W : 𝔼 →L[ℂ] 𝔼) * Ty
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hz
  have h1 : Mz e = Ez e + ((W : 𝔼 →L[ℂ] 𝔼) * Tz) e := by simp [Ez]
  have h2 : My φ = Ey φ + ((W : 𝔼 →L[ℂ] 𝔼) * Ty) φ := by simp [Ey]
  have i1 : inner ℂ (Mz e) (My φ) =
      inner ℂ (Ez e) (My φ) + inner ℂ (((W : 𝔼 →L[ℂ] 𝔼) * Tz) e) (My φ) := by
    rw [h1, inner_add_left]
  have i2 : inner ℂ (((W : 𝔼 →L[ℂ] 𝔼) * Tz) e) (My φ) =
      inner ℂ (((W : 𝔼 →L[ℂ] 𝔼) * Tz) e) (Ey φ) +
        inner ℂ (((W : 𝔼 →L[ℂ] 𝔼) * Tz) e) (((W : 𝔼 →L[ℂ] 𝔼) * Ty) φ) := by
    rw [h2, inner_add_right]
  have hWT : inner ℂ (((W : 𝔼 →L[ℂ] 𝔼) * Tz) e) (((W : 𝔼 →L[ℂ] 𝔼) * Ty) φ) =
      inner ℂ ((Tz : 𝔼 →L[ℂ] 𝔼) e) ((Ty : 𝔼 →L[ℂ] 𝔼) φ) := Unitary.inner_map_map W _ _
  have hTT : inner ℂ e φ = inner ℂ ((Tz : 𝔼 →L[ℂ] 𝔼) e) ((Tz : 𝔼 →L[ℂ] 𝔼) φ) :=
    (Unitary.inner_map_map Tz e φ).symm
  have i3 : inner ℂ ((Tz : 𝔼 →L[ℂ] 𝔼) e) (((Ty : 𝔼 →L[ℂ] 𝔼) - Tz) φ) =
      inner ℂ ((Tz : 𝔼 →L[ℂ] 𝔼) e) ((Ty : 𝔼 →L[ℂ] 𝔼) φ) -
        inner ℂ ((Tz : 𝔼 →L[ℂ] 𝔼) e) ((Tz : 𝔼 →L[ℂ] 𝔼) φ) := by
    rw [_root_.sub_apply, inner_sub_right]
  have e1 : inner ℂ (Mz e) (My φ) - inner ℂ e φ =
      inner ℂ (Ez e) (My φ) + inner ℂ (((W : 𝔼 →L[ℂ] 𝔼) * Tz) e) (Ey φ) +
        inner ℂ ((Tz : 𝔼 →L[ℂ] 𝔼) e) (((Ty : 𝔼 →L[ℂ] 𝔼) - Tz) φ) := by
    rw [i1, i2, hWT, hTT, i3]
    ring
  have hTz1 : ‖(Tz : 𝔼 →L[ℂ] 𝔼) e‖ = 1 := by rw [Unitary.norm_map, he]
  have hWTz1 : ‖((W : 𝔼 →L[ℂ] 𝔼) * Tz) e‖ = 1 := by
    rw [mul_apply_eq_comp, Unitary.norm_map, Unitary.norm_map,
      he]
  rw [e1]
  have b1 : ‖inner ℂ (Ez e) (My φ)‖ ≤ δ * ‖φ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1' : ‖Ez e‖ ≤ δ := (Ez.le_opNorm e).trans (by rw [he, mul_one]; exact hz)
    have h2' : ‖My φ‖ ≤ ‖φ‖ := (My.le_opNorm φ).trans (by nlinarith [norm_nonneg φ])
    exact mul_le_mul h1' h2' (norm_nonneg _) hδ0
  have b2 : ‖inner ℂ (((W : 𝔼 →L[ℂ] 𝔼) * Tz) e) (Ey φ)‖ ≤ δ * ‖φ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hWTz1, one_mul]
    exact (Ey.le_opNorm φ).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have b3 : ‖inner ℂ ((Tz : 𝔼 →L[ℂ] 𝔼) e) (((Ty : 𝔼 →L[ℂ] 𝔼) - Tz) φ)‖ ≤
      (‖(Ty : 𝔼 →L[ℂ] 𝔼) - 1‖ + ‖(Tz : 𝔼 →L[ℂ] 𝔼) - 1‖) * ‖φ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hTz1, one_mul]
    refine ((((Ty : 𝔼 →L[ℂ] 𝔼) - Tz)).le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc ‖(Ty : 𝔼 →L[ℂ] 𝔼) - Tz‖ = ‖((Ty : 𝔼 →L[ℂ] 𝔼) - 1) - ((Tz : 𝔼 →L[ℂ] 𝔼) - 1)‖ := by
          congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  calc ‖inner ℂ (Ez e) (My φ) + inner ℂ (((W : 𝔼 →L[ℂ] 𝔼) * Tz) e) (Ey φ) +
        inner ℂ ((Tz : 𝔼 →L[ℂ] 𝔼) e) (((Ty : 𝔼 →L[ℂ] 𝔼) - Tz) φ)‖
      ≤ δ * ‖φ‖ + δ * ‖φ‖ + (‖(Ty : 𝔼 →L[ℂ] 𝔼) - 1‖ + ‖(Tz : 𝔼 →L[ℂ] 𝔼) - 1‖) * ‖φ‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)
    _ = _ := by ring

/-- **The defect of the cells.** For an averaging kernel `M` within `δ` of the axial cell sum,
the cell pairing of the colour field `c e_j` with `u` differs from the flat one,
`∑_z c(z) W(z) ∑_{y ∈ cell z} u_j(y)`, by at most
`∑_z |c(z)| W(z) ∑_{y ∈ cell z} (‖T y - 1‖ + ‖T z - 1‖ + 2 δ) ‖u(y)‖`, `T` the axial
transports. -/
theorem norm_cellKernelDefect_le {o : List ι} (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ}
    (ha : 0 ≤ a) (c : (ι → ZMod n) → ℝ) (j : κ) (u : (ι → ZMod n) × κ → ℂ) :
    ‖∑ b, (cellWeight L k Ω a b.1 : ℂ) *
        (star ((cellKernelMatrix L k Ω M *ᵥ colourField c j) b) *
          (cellKernelMatrix L k Ω M *ᵥ u) b) -
      ∑ z, (c z : ℂ) * ((cellWeight L k Ω a (layerCorner L k Ω z) : ℂ) *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z), u (y, j))‖ ≤
      ∑ z, |c z| * (cellWeight L k Ω a (layerCorner L k Ω z) *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z),
          (‖((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ +
            ‖((layerTransport o L k Ω U z : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ + 2 * δ) *
            ‖euclideanField u y‖) := by
  set Q := cellKernelMatrix L k Ω M
  set φ := euclideanField u
  set e := EuclideanSpace.single j (1 : ℂ)
  set W : (ι → ZMod n) → ℝ := fun z ↦ cellWeight L k Ω a z
  set fib : (ι → ZMod n) → Finset (ι → ZMod n) := fun c' ↦
    univ.filter fun y ↦ layerCorner L k Ω y = c'
  have hL0 : 0 < L := hgeom.one_le
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by
    simp only [W, cellWeight, layerScale]
    positivity
  -- the cell pairing as a sum over the sites
  have hcell : ∑ b, (W b.1 : ℂ) * (star ((Q *ᵥ colourField c j) b) * (Q *ᵥ u) b) =
      ∑ z, (c z : ℂ) * ((W (layerCorner L k Ω z) : ℂ) *
        inner ℂ (M (layerCorner L k Ω z) z e)
          (euclideanField (Q *ᵥ u) (layerCorner L k Ω z))) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ c' : ι → ZMod n, ∑ i, (W c' : ℂ) * (star ((Q *ᵥ colourField c j) (c', i)) *
        (Q *ᵥ u) (c', i)) = (W c' : ℂ) * inner ℂ (euclideanField (Q *ᵥ colourField c j) c')
          (euclideanField (Q *ᵥ u) c') := fun c' ↦ by
      rw [← mul_sum, PiLp.inner_apply]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [euclideanField, RCLike.inner_apply, RCLike.star_def]
      ring
    simp only [h1]
    have h2 : ∀ c' : ι → ZMod n, (W c' : ℂ) * inner ℂ (euclideanField (Q *ᵥ colourField c j) c')
        (euclideanField (Q *ᵥ u) c') = ∑ z ∈ fib c', (c z : ℂ) * ((W (layerCorner L k Ω z) : ℂ) *
          inner ℂ (M (layerCorner L k Ω z) z e)
            (euclideanField (Q *ᵥ u) (layerCorner L k Ω z))) := fun c' ↦ by
      rw [euclideanField_cellKernelMatrix_mulVec, sum_inner, mul_sum]
      refine sum_congr rfl fun z hz ↦ ?_
      have hzc : layerCorner L k Ω z = c' := (mem_filter.1 hz).2
      rw [euclideanField_colourField, map_smul, inner_smul_left, Complex.conj_ofReal, hzc]
      ring
    simp only [h2]
    exact sum_fiberwise univ (layerCorner L k Ω) _
  rw [hcell, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
  set cz := layerCorner L k Ω z
  have hcz : layerCorner L k Ω cz = cz := layerCorner_layerCorner hL0 hgeom.nested hgeom.block z
  obtain ⟨Wz, hWz⟩ := hM.near cz hcz
  rw [← mul_sub, ← mul_sub, euclideanField_cellKernelMatrix_mulVec, inner_sum, ← sum_sub_distrib,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hW0 _)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hW0 _)) (abs_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy ↦ ?_)
  have hyc : layerCorner L k Ω y = cz := (mem_filter.1 hy).2
  have he : ‖e‖ = 1 := by simp [e]
  have hval : u (y, j) = inner ℂ e (φ y) := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  rw [hval]
  exact norm_inner_kernel_sub_le Wz (layerTransport o L k Ω U z) (layerTransport o L k Ω U y)
    (hM.norm_le cz y) (hWz z rfl) (hWz y hyc) he (φ y)

end Defect

/-! ### The comparison identity for complex fields -/

section Complex

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

theorem torusGradient_apply (l : LatticeLink (ι → ZMod n) ι) (y : ι → ZMod n) :
    torusGradient ι n l y =
      (if l.site + Pi.single l.dir 1 = y then 1 else 0) - (if l.site = y then 1 else 0) := by
  simp only [torusGradient, LinearMap.toMatrix'_apply, gradient_apply, LatticeLink.target,
    Pi.single_apply]

/-- The complexified gradient acts by differences. -/
theorem map_torusGradient_mulVec (v : (ι → ZMod n) → ℂ) (l : LatticeLink (ι → ZMod n) ι) :
    ((torusGradient ι n).map Complex.ofRealHom *ᵥ v) l =
      v (l.site + Pi.single l.dir 1) - v l.site := by
  simp only [mulVec, dotProduct, map_apply, torusGradient_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, sub_mul,
    ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]

/-- **The comparison identity for complex fields**: with the complexified comparison form,
`∑_z K(z) (B_m (χ v))(z) = ∑_z χ K (B v)(z) + ∑_y g(y) v(y) - ∑_l h(l) (v(t l) - v(s l))`,
`g`, `h` the test functions of the comparison. -/
theorem sum_mul_layerForm_mulVec_mul_eq [NeZero L] (x : ι → ZMod n) {N : ℕ} [NeZero N]
    (hN : n = L ^ layer k Ω x * N) (a : ℝ) (K : (ι → ZMod n) → ℝ) (v : (ι → ZMod n) → ℂ) :
    ∑ z, (K z : ℂ) * (((layerForm ι L (layer k Ω x) N hN a).map Complex.ofRealHom) *ᵥ
        fun z ↦ (comparisonCutoff L x (layer k Ω x) z : ℂ) * v z) z =
      ∑ z, ((comparisonCutoff L x (layer k Ω x) z * K z : ℝ) : ℂ) *
          (((flatMultiscaleOperator L k Ω a).map Complex.ofRealHom) *ᵥ v) z +
        ∑ y, (comparisonSiteTest L k Ω a x K y : ℂ) * v y -
        ∑ l, (comparisonLinkTest L x (layer k Ω x) K l : ℂ) *
          (v (l.site + Pi.single l.dir 1) - v l.site) := by
  set m := layer k Ω x
  set χ := comparisonCutoff L x m
  set f := Complex.ofRealHom
  set Dc := (torusGradient ι n).map f
  set Pc := (flatCellPenalty L k Ω a).map f
  set P'c := (layerPenalty ι n L m a).map f
  have hB' : (layerForm ι L m N hN a).map f = Dcᵀ * Dc + P'c := by
    rw [layerForm_eq, Matrix.map_add _ (map_add f), Matrix.map_mul, transpose_map]
  have hB : (flatMultiscaleOperator L k Ω a).map f = Dcᵀ * Dc + Pc := by
    rw [flatMultiscaleOperator, Matrix.map_add _ (map_add f), Matrix.map_mul, transpose_map]
  have hid := dotProduct_comparison_eq Dc (fun l ↦ l.site) (fun l ↦ l.site + Pi.single l.dir 1)
    (fun w l ↦ map_torusGradient_mulVec w l) Pc P'c (f ∘ K) (f ∘ χ) v
  have hg : ((P'c * diagonal (f ∘ χ) - diagonal (f ∘ χ) * Pc)ᵀ *ᵥ (f ∘ K) +
      fun z ↦ (f ∘ K) z * ((Dcᵀ * Dc) *ᵥ (f ∘ χ)) z) =
      fun y ↦ (comparisonSiteTest L k Ω a x K y : ℂ) := by
    funext y
    have hM : (layerPenalty ι n L m a * diagonal χ - diagonal χ * flatCellPenalty L k Ω a).map f =
        P'c * diagonal (f ∘ χ) - diagonal (f ∘ χ) * Pc := by
      rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero f)]
      rfl
    have h1 : (((layerPenalty ι n L m a * diagonal χ - diagonal χ * flatCellPenalty L k Ω a)ᵀ *ᵥ
        K) y : ℂ) = ((P'c * diagonal (f ∘ χ) - diagonal (f ∘ χ) * Pc)ᵀ *ᵥ (f ∘ K)) y := by
      rw [← hM, ← transpose_map]
      exact RingHom.map_mulVec f _ K y
    have h2 : ((((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ χ) y : ℂ) =
        ((Dcᵀ * Dc) *ᵥ (f ∘ χ)) y := by
      rw [show Dcᵀ * Dc = ((torusGradient ι n)ᵀ * torusGradient ι n).map f by
        rw [Matrix.map_mul, transpose_map]]
      exact RingHom.map_mulVec f _ χ y
    simp only [comparisonSiteTest, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul]
    rw [h1, h2]
    rfl
  have hh : (fun l : LatticeLink (ι → ZMod n) ι ↦ ((f ∘ K) l.site +
      (f ∘ K) (l.site + Pi.single l.dir 1)) * (Dc *ᵥ (f ∘ χ)) l) =
      fun l ↦ (comparisonLinkTest L x m K l : ℂ) := by
    funext l
    rw [map_torusGradient_mulVec]
    simp only [comparisonLinkTest, torusGradient_mulVec, Function.comp_apply, f,
      Complex.ofRealHom_eq_coe]
    push_cast
    ring
  rw [hg, hh] at hid
  rw [hB', hB]
  have hDv : ∀ l, (Dc *ᵥ v) l = v (l.site + Pi.single l.dir 1) - v l.site := fun l ↦
    map_torusGradient_mulVec v l
  simp only [dotProduct, Function.comp_apply, f, Complex.ofRealHom_eq_coe, hDv] at hid
  rw [hid]
  simp only [Complex.ofReal_mul]
  rfl

end Complex

/-! ### The cell transports near the trivial field -/

section Transport

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The links of a path stay within its length.** -/
theorem torusDist_le_of_mem_pathLinks {x : ι → ZMod n} {w : List (ι × Bool)}
    {l : LatticeLink (ι → ZMod n) ι} (hl : l ∈ pathLinks (Pi.single · 1) x w) :
    torusDist x l.site ≤ w.length := by
  induction w generalizing x with
  | nil => simp at hl
  | cons s w ih =>
    have hstep : torusDist x (stepTarget (Pi.single · 1) x s) ≤ 1 := by
      obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTarget, Bool.false_eq_true, ite_false]
        rw [show x - Pi.single μ 1 = x + Pi.single μ (-1) by rw [Pi.single_neg, sub_eq_add_neg]]
        exact torusDist_add_single_neg_le x μ
      · simp only [stepTarget, ite_true]
        exact torusDist_add_single_le x μ
    rw [pathLinks_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · obtain ⟨μ, _ | _⟩ := s
      · simp only [stepLink, Bool.false_eq_true, ite_false]
        simp only [stepTarget, Bool.false_eq_true, ite_false] at hstep
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [Nat.cast_nonneg (α := ℝ) w.length]
      · simp only [stepLink, ite_true, torusDist_self, List.length_cons]
        positivity
    · have h1 := ih hl
      have h2 := torusDist_triangle x (stepTarget (Pi.single · 1) x s) l.site
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

omit [DecidableEq κ] in
/-- **The cell transports near the trivial field**: if the links within `d ℓ(y)` of the corner of
the cell of `y` are within `η` of `1`, the axial transport `T(y)` is within `d ℓ(y) η` of `1`. -/
theorem norm_layerTransport_sub_one_le (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (y : ι → ZMod n) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist (layerCorner L k Ω y) l.site ≤
      Fintype.card ι * (L : ℝ) ^ layer k Ω y → ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η) :
    ‖((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      Fintype.card ι * (L : ℝ) ^ layer k Ω y * η := by
  have hL0 : 0 < L := hgeom.one_le
  have hc : layerCorner L k Ω (layerCorner L k Ω y) = layerCorner L k Ω y :=
    layerCorner_layerCorner hL0 hgeom.nested hgeom.block y
  have hly : layer k Ω (layerCorner L k Ω y) = layer k Ω y :=
    layer_layerCorner hL0 hgeom.nested hgeom.block y
  set w := axialWord o fun μ ↦ (((y μ - layerCorner L k Ω y μ).val : ℕ) : ℤ)
  have hlen : w.length ≤ Fintype.card ι * L ^ layer k Ω y := by
    refine length_axialWord_le ho fun ν ↦ ?_
    have := val_sub_lt_of_layerCorner_eq hgeom hc rfl ν
    rw [hly] at this
    simp only [Int.natAbs_natCast]
    exact this.le
  have hlen' : (w.length : ℝ) ≤ Fintype.card ι * (L : ℝ) ^ layer k Ω y := by
    exact_mod_cast hlen
  have hlinks : ∀ l ∈ pathLinks (Pi.single · 1) (layerCorner L k Ω y) w,
      ‖((U l : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η := fun l hl ↦
    h l ((torusDist_le_of_mem_pathLinks hl).trans hlen')
  rw [layerTransport]
  exact (norm_pathHolonomy_sub_one_le hlinks).trans (mul_le_mul_of_nonneg_right hlen' hη)

end Transport

/-! ### Colour fields -/

section Colour

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Z : Type*} [Fintype Z]

theorem star_colourField_dotProduct (c : Z → ℝ) (j : κ) (v : Z × κ → ℂ) :
    star (colourField c j) ⬝ᵥ v = ∑ z, (c z : ℂ) * v (z, j) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, colourField]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp [Complex.conj_ofReal]

theorem sum_norm_colourField_sq_mul (c : Z → ℝ) (j : κ) (w : Z → ℝ) :
    ∑ p, ‖colourField c j p‖ ^ 2 * w p.1 = ∑ z, c z ^ 2 * w z := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_eq_single j (fun i _ hi ↦ by simp [colourField, hi]) (by simp)]
  simp [colourField, Complex.norm_real, sq_abs]

end Colour

/-! ### The flat form on complex fields -/

section FlatForm

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The form of the flat multiscale operator on complex fields**: the flat link pairing plus
the cell sums. -/
theorem sum_mul_flatMultiscaleOperator_mulVec (a : ℝ) (c : (ι → ZMod n) → ℝ)
    (v : (ι → ZMod n) → ℂ) :
    ∑ z, (c z : ℂ) * (((flatMultiscaleOperator L k Ω a).map Complex.ofRealHom) *ᵥ v) z =
      ∑ p : (ι → ZMod n) × ι, ((c (p.1 + Pi.single p.2 1) - c p.1 : ℝ) : ℂ) *
          (v (p.1 + Pi.single p.2 1) - v p.1) +
        ∑ z, (c z : ℂ) * ((cellWeight L k Ω a (layerCorner L k Ω z) : ℂ) *
          ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z), v y) := by
  set f := Complex.ofRealHom
  set Dc := (torusGradient ι n).map f
  have hB : (flatMultiscaleOperator L k Ω a).map f =
      Dcᵀ * Dc + (flatCellPenalty L k Ω a).map f := by
    rw [flatMultiscaleOperator, Matrix.map_add _ (map_add f), Matrix.map_mul, transpose_map]
  have hDv : ∀ (w : (ι → ZMod n) → ℂ) l, (Dc *ᵥ w) l = w (l.site + Pi.single l.dir 1) - w l.site :=
    fun w l ↦ map_torusGradient_mulVec w l
  rw [hB, add_mulVec]
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
  congr 1
  · have h1 : ∑ z, (c z : ℂ) * ((Dcᵀ * Dc) *ᵥ v) z = (Dc *ᵥ (f ∘ c)) ⬝ᵥ (Dc *ᵥ v) := by
      rw [← mulVec_mulVec]
      change (f ∘ c) ⬝ᵥ (Dcᵀ *ᵥ (Dc *ᵥ v)) = _
      rw [dotProduct_mulVec, vecMul_transpose]
    rw [h1, dotProduct]
    refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
    rw [hDv, hDv]
    simp [f]
  · refine sum_congr rfl fun z _ ↦ ?_
    congr 1
    simp only [mulVec, dotProduct, map_apply, flatCellPenalty, of_apply, f,
      Complex.ofRealHom_eq_coe, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
      ← sum_filter, mul_sum]
    refine sum_congr (by ext y; simp [eq_comm]) fun y _ ↦ rfl

end FlatForm

/-! ### The local estimate near the trivial field -/

section Estimate

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The constant of the perturbation terms**:
`1 + 3 d + 2 a d L^{3+2d} + 2 a L^{2+2d} + 2 d e 4^d R₀^d`. -/
noncomputable abbrev perturbConst (d L : ℕ) (a : ℝ) : ℝ :=
  1 + 3 * d + 2 * a * d * (L : ℝ) ^ (3 + 2 * d) + 2 * a * (L : ℝ) ^ (2 + 2 * d) +
    2 * d * Real.exp 1 * 4 ^ d * comparisonRadius d L ^ d

/-- A sum over the pairs `(y, μ)` of a function vanishing off `y ∈ S` and bounded by `B`. -/
theorem sum_pair_le_of_support {S : Finset (ι → ZMod n)} {F : (ι → ZMod n) × ι → ℝ} {B : ℝ}
    (hS : ∀ p, F p ≠ 0 → p.1 ∈ S) (hF : ∀ p, F p ≤ B) :
    ∑ p, F p ≤ Fintype.card ι * #S * B := by
  rw [Fintype.sum_prod_type]
  rw [← sum_subset (subset_univ S) fun y _ hy ↦ sum_eq_zero fun μ _ ↦ by
    by_contra hne; exact hy (hS _ hne)]
  calc ∑ y ∈ S, ∑ μ, F (y, μ) ≤ ∑ _y ∈ S, ∑ _μ : ι, B :=
        sum_le_sum fun y _ ↦ sum_le_sum fun μ _ ↦ hF _
    _ = Fintype.card ι * #S * B := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- **The defect of the links near the trivial field**: if `|c| ≤ |K|` is supported where the
links are within `α ℓ⁻¹` of `1`, the divergence within `α ℓ⁻²` of `0`, `‖u‖ ≤ ℓ² Y` and
`‖D_U u‖ ≤ ℓ Y`, the covariant and the flat link pairings differ by at most
`(1 + 3 d) α Y ∑ |K|`. -/
theorem norm_covariantDefect_le_of_local
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (c : (ι → ZMod n) → ℝ) (j : κ)
    (u : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) {K : (ι → ZMod n) → ℝ} {ℓ r α Y : ℝ}
    (hℓ0 : 0 < ℓ) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hY : 0 ≤ Y) (hc : ∀ z, |c z| ≤ |K z|)
    (hcS : ∀ z, c z ≠ 0 → torusDist x z + 1 ≤ r)
    (hUreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤ r →
      ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / ℓ)
    (hUdiv : ∀ z, torusDist x z ≤ r → ‖linkDivergence U z‖ ≤ α / ℓ ^ 2)
    (huY : ∀ y, torusDist x y ≤ r → ‖euclideanField u y‖ ≤ ℓ ^ 2 * Y)
    (hDuY : ∀ (y : ι → ZMod n) (μ : ι), torusDist x y ≤ r →
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ ≤ ℓ * Y) :
    ‖star (torusDiffMatrix U *ᵥ colourField c j) ⬝ᵥ (torusDiffMatrix U *ᵥ u) -
        flatLinkPairing c j u‖ ≤ (1 + 3 * Fintype.card ι) * (α * Y) * ∑ z, |K z| := by
  set d := Fintype.card ι
  set φ := euclideanField u
  set Dφ := euclideanField (torusDiffMatrix U *ᵥ u)
  have hαY : 0 ≤ α * Y := mul_nonneg hα hY
  refine (norm_covariantDefect_le U c j u).trans ?_
  have hSa : ∑ z, |c z| * ‖linkDivergence U z‖ * ‖φ z‖ ≤ ∑ z, α * Y * |K z| :=
    sum_le_sum fun z _ ↦ by
      by_cases hz : c z = 0
      · rw [hz, abs_zero, zero_mul, zero_mul]; positivity
      · have hz3 : torusDist x z ≤ r := by linarith [hcS z hz]
        calc |c z| * ‖linkDivergence U z‖ * ‖φ z‖ ≤ |K z| * (α / ℓ ^ 2) * (ℓ ^ 2 * Y) :=
              mul_le_mul (mul_le_mul (hc z) (hUdiv z hz3) (norm_nonneg _) (abs_nonneg _))
                (huY z hz3) (norm_nonneg _) (by positivity)
          _ = α * Y * |K z| := by field_simp
  have hSb : ∑ q : (ι → ZMod n) × ι, |c q.1| * ‖(U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ *
      ‖φ (q.1 + Pi.single q.2 1) - φ q.1‖ ≤
      ∑ q : (ι → ZMod n) × ι, 2 * (α * Y) * |K q.1| := sum_le_sum fun q _ ↦ by
    by_cases hz : c q.1 = 0
    · rw [hz, abs_zero, zero_mul, zero_mul]; positivity
    · have hzd := hcS _ hz
      have hz3 : torusDist x q.1 ≤ r := by linarith
      have ht := torusDist_add_single_le q.1 q.2
      have htri := torusDist_triangle x q.1 (q.1 + Pi.single q.2 1)
      have ht3 : torusDist x (q.1 + Pi.single q.2 1) ≤ r := by linarith
      have hU := hUreg ⟨q.1, q.2⟩ hz3
      have hdiff : ‖φ (q.1 + Pi.single q.2 1) - φ q.1‖ ≤ 2 * (ℓ * Y) := by
        have e : φ (q.1 + Pi.single q.2 1) - φ q.1 = Dφ (q.1, q.2) -
            ((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (φ (q.1 + Pi.single q.2 1)) := by
          have hD : Dφ (q.1, q.2) = (U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) -
              φ q.1 := euclideanField_torusDiffMatrix_mulVec U u q.1 q.2
          rw [hD]
          simp only [_root_.sub_apply, one_apply_eq_self]
          abel
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have h1 := hDuY q.1 q.2 hz3
        have h2 : ‖((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (φ (q.1 + Pi.single q.2 1))‖ ≤
            α / ℓ * (ℓ ^ 2 * Y) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hU (huY _ ht3) (norm_nonneg _) (by positivity))
        have h3 : α / ℓ * (ℓ ^ 2 * Y) ≤ ℓ * Y := by
          rw [show α / ℓ * (ℓ ^ 2 * Y) = α * (ℓ * Y) by field_simp]
          exact mul_le_of_le_one_left (by positivity) hα1
        linarith
      calc |c q.1| * ‖(U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ *
            ‖φ (q.1 + Pi.single q.2 1) - φ q.1‖ ≤ |K q.1| * (α / ℓ) * (2 * (ℓ * Y)) :=
            mul_le_mul (mul_le_mul (hc _) hU (norm_nonneg _) (abs_nonneg _)) hdiff
              (norm_nonneg _) (by positivity)
        _ = 2 * (α * Y) * |K q.1| := by field_simp
  have hSc : ∑ q : (ι → ZMod n) × ι, |c (q.1 + Pi.single q.2 1)| *
      ‖(U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ * ‖Dφ q‖ ≤
      ∑ q : (ι → ZMod n) × ι, α * Y * |K (q.1 + Pi.single q.2 1)| := sum_le_sum fun q _ ↦ by
    by_cases hz : c (q.1 + Pi.single q.2 1) = 0
    · rw [hz, abs_zero, zero_mul, zero_mul]; positivity
    · have hzd := hcS _ hz
      have ht := torusDist_add_single_le q.1 q.2
      have htri := torusDist_triangle x (q.1 + Pi.single q.2 1) q.1
      rw [torusDist_comm (q.1 + Pi.single q.2 1) q.1] at htri
      have hz3 : torusDist x q.1 ≤ r := by linarith
      calc |c (q.1 + Pi.single q.2 1)| * ‖(U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ * ‖Dφ q‖
          ≤ |K (q.1 + Pi.single q.2 1)| * (α / ℓ) * (ℓ * Y) :=
            mul_le_mul (mul_le_mul (hc _) (hUreg ⟨q.1, q.2⟩ hz3) (norm_nonneg _)
              (abs_nonneg _)) (hDuY q.1 q.2 hz3) (norm_nonneg _) (by positivity)
        _ = α * Y * |K (q.1 + Pi.single q.2 1)| := by field_simp
  have hpairs : ∀ G : (ι → ZMod n) → ℝ, ∑ q : (ι → ZMod n) × ι, G q.1 = d * ∑ z, G z :=
    fun G ↦ by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [d]
  have hshift : ∑ q : (ι → ZMod n) × ι, |K (q.1 + Pi.single q.2 1)| = d * ∑ z, |K z| := by
    rw [Fintype.sum_prod_type, sum_comm]
    have : ∀ μ : ι, ∑ y, |K (y + Pi.single μ 1)| = ∑ z, |K z| := fun μ ↦
      Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun y ↦ rfl
    simp only [this, sum_const, card_univ, nsmul_eq_mul, d]
  calc ∑ z, |c z| * ‖linkDivergence U z‖ * ‖φ z‖ +
        ∑ q : (ι → ZMod n) × ι, |c q.1| * ‖(U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ *
          ‖φ (q.1 + Pi.single q.2 1) - φ q.1‖ +
        ∑ q : (ι → ZMod n) × ι, |c (q.1 + Pi.single q.2 1)| *
          ‖(U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ * ‖Dφ q‖
      ≤ ∑ z, α * Y * |K z| + ∑ q : (ι → ZMod n) × ι, 2 * (α * Y) * |K q.1| +
        ∑ q : (ι → ZMod n) × ι, α * Y * |K (q.1 + Pi.single q.2 1)| :=
        add_le_add (add_le_add hSa hSb) hSc
    _ = (1 + 3 * d) * (α * Y) * ∑ z, |K z| := by
        rw [← mul_sum, ← mul_sum, ← mul_sum, hpairs (fun z ↦ |K z|), hshift]
        ring

/-- **The defect of the cells near the trivial field**: if `|c| ≤ |K|` is supported on sites of
layers `m - 1, m, m + 1` (`m = j(x)`, `ℓ = L^m`) within `r - 2 d L ℓ` of `x`, where the links
are within `α ℓ⁻¹` of `1` and `‖u‖ ≤ ℓ² Y`, the covariant and the flat cell pairings differ by at
most `(2 a d L^{3+2d} α + 2 a L^{2+2d} δ) Y ∑ |K|`, for an averaging kernel `M` within `δ` of the
axial cell sum. -/
theorem norm_cellDefect_le_of_local (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (hδ : 0 ≤ δ) {a : ℝ} (ha : 0 < a)
    (c : (ι → ZMod n) → ℝ) (j : κ) (u : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n)
    {K : (ι → ZMod n) → ℝ} {r α Y : ℝ} (hα : 0 ≤ α) (hY : 0 ≤ Y) (hc : ∀ z, |c z| ≤ |K z|)
    (hcS : ∀ z, c z ≠ 0 → layer k Ω x - 1 ≤ layer k Ω z ∧ layer k Ω z ≤ layer k Ω x + 1 ∧
      torusDist x z + 2 * (Fintype.card ι * L * (L : ℝ) ^ layer k Ω x) ≤ r)
    (hUreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤ r →
      ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer k Ω x)
    (huY : ∀ y, torusDist x y ≤ r → ‖euclideanField u y‖ ≤ ((L : ℝ) ^ layer k Ω x) ^ 2 * Y) :
    ‖∑ b, (cellWeight L k Ω a b.1 : ℂ) *
        (star ((cellKernelMatrix L k Ω M *ᵥ colourField c j) b) *
          (cellKernelMatrix L k Ω M *ᵥ u) b) -
      ∑ z, (c z : ℂ) * ((cellWeight L k Ω a (layerCorner L k Ω z) : ℂ) *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z), u (y, j))‖ ≤
      (2 * a * Fintype.card ι * (L : ℝ) ^ (3 + 2 * Fintype.card ι) * α +
        2 * a * (L : ℝ) ^ (2 + 2 * Fintype.card ι) * δ) * Y * ∑ z, |K z| := by
  set d := Fintype.card ι
  set m := layer k Ω x
  set ℓ : ℝ := (L : ℝ) ^ m
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hLr0 : (0 : ℝ) < L := by linarith
  have hℓ0 : 0 < ℓ := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hαY : 0 ≤ α * Y := mul_nonneg hα hY
  have hdLℓ : 0 ≤ (d : ℝ) * L * ℓ := by positivity
  have hcoef : 0 ≤ 2 * a * d * (L : ℝ) ^ (3 + 2 * d) * α + 2 * a * (L : ℝ) ^ (2 + 2 * d) * δ :=
    add_nonneg (mul_nonneg (by positivity) hα) (mul_nonneg (by positivity) hδ)
  refine (norm_cellKernelDefect_le U hM hgeom ha.le c j u).trans ?_
  have hterm : ∀ z, |c z| * (cellWeight L k Ω a (layerCorner L k Ω z) *
      ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z),
        (‖((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ +
          ‖((layerTransport o L k Ω U z : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ + 2 * δ) *
          ‖euclideanField u y‖) ≤
      (2 * a * d * (L : ℝ) ^ (3 + 2 * d) * α + 2 * a * (L : ℝ) ^ (2 + 2 * d) * δ) * Y * |K z| :=
      fun z ↦ by
    by_cases hz : c z = 0
    · rw [hz, abs_zero, zero_mul]; exact mul_nonneg (mul_nonneg hcoef hY) (abs_nonneg _)
    obtain ⟨hlz, hlz', hzr⟩ := hcS z hz
    set ℓz : ℝ := (L : ℝ) ^ layer k Ω z
    have hℓz : ℓz ≤ L * ℓ := by
      calc ℓz ≤ (L : ℝ) ^ (m + 1) := pow_le_pow_right₀ hL1 hlz'
        _ = L * ℓ := by rw [pow_succ, mul_comm]
    have hℓz' : ℓ ≤ L * ℓz :=
      (pow_le_mul_pow_sub_one hL1 m).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hlz) hLr0.le)
    have hℓz0 : 0 < ℓz := by positivity
    -- the weight
    have hW : cellWeight L k Ω a (layerCorner L k Ω z) ≤ (L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d) := by
      rw [cellWeight, layerScale, layer_layerCorner hL0 hgeom.nested hgeom.block]
      have hb' : ℓ ^ (2 + d) ≤ ((L : ℝ) * ℓz) ^ (2 + d) := pow_le_pow_left₀ hℓ0.le hℓz' _
      rw [mul_pow] at hb'
      change a / ℓz ^ (2 + d) ≤ (L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc a * ℓ ^ (2 + d) ≤ a * ((L : ℝ) ^ (2 + d) * ℓz ^ (2 + d)) :=
            mul_le_mul_of_nonneg_left hb' ha.le
        _ = (L : ℝ) ^ (2 + d) * a * ℓz ^ (2 + d) := by ring
    -- the transports
    have hcz : torusDist z (layerCorner L k Ω z) ≤ d * ℓz :=
      torusDist_le_of_layerCorner_eq hgeom
        (layerCorner_layerCorner hL0 hgeom.nested hgeom.block z).symm
    have hT : ∀ y, layerCorner L k Ω y = layerCorner L k Ω z →
        ‖((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ d * L * α := by
      intro y hy
      have hly : layer k Ω y = layer k Ω z := by
        rw [← layer_layerCorner hL0 hgeom.nested hgeom.block y, hy,
          layer_layerCorner hL0 hgeom.nested hgeom.block z]
      refine (norm_layerTransport_sub_one_le hgeom ho U y (η := α / ℓ) (by positivity)
        fun l hl ↦ ?_).trans ?_
      · refine hUreg l ?_
        rw [hly, hy] at hl
        have hl' : torusDist (layerCorner L k Ω z) l.site ≤ d * ℓz := hl
        have t1 := torusDist_triangle x z (layerCorner L k Ω z)
        have t2 := torusDist_triangle x (layerCorner L k Ω z) l.site
        have h3 : (d : ℝ) * ℓz ≤ d * L * ℓ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hℓz hd0
        have hcz' := hcz
        linarith
      · rw [hly]
        calc (d : ℝ) * ℓz * (α / ℓ) ≤ d * (L * ℓ) * (α / ℓ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓz hd0) (by positivity)
          _ = d * L * α := by field_simp
    -- the field on the cell
    have hφ : ∀ y, layerCorner L k Ω y = layerCorner L k Ω z → ‖euclideanField u y‖ ≤ ℓ ^ 2 * Y :=
      fun y hy ↦ by
        refine huY y ?_
        have t1 := torusDist_triangle x z y
        have t2 : torusDist z y ≤ d * ℓz := torusDist_le_of_layerCorner_eq hgeom hy.symm
        have h3 : (d : ℝ) * ℓz ≤ d * L * ℓ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hℓz hd0
        linarith
    have hcell : (#(univ.filter fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z) : ℝ) =
        ℓz ^ d := by
      have := card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block
        (layerCorner_layerCorner hL0 hgeom.nested hgeom.block z)
      rw [this, layerScale, layer_layerCorner hL0 hgeom.nested hgeom.block]
    have hsum : ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z),
        (‖((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ +
          ‖((layerTransport o L k Ω U z : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ + 2 * δ) *
          ‖euclideanField u y‖ ≤ ℓz ^ d * ((2 * (d * L * α) + 2 * δ) * (ℓ ^ 2 * Y)) := by
      rw [← hcell, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun y hy ↦ ?_
      have hy' := (mem_filter.1 hy).2
      exact mul_le_mul (by linarith [hT y hy', hT z rfl]) (hφ y hy') (norm_nonneg _)
        (by positivity)
    have hW0 : 0 ≤ cellWeight L k Ω a (layerCorner L k Ω z) := by
      simp only [cellWeight, layerScale]; positivity
    calc |c z| * (cellWeight L k Ω a (layerCorner L k Ω z) *
          ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z),
            (‖((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ +
              ‖((layerTransport o L k Ω U z : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ + 2 * δ) *
              ‖euclideanField u y‖)
        ≤ |K z| * ((L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d) *
            (ℓz ^ d * ((2 * (d * L * α) + 2 * δ) * (ℓ ^ 2 * Y)))) :=
          mul_le_mul (hc z) (mul_le_mul hW hsum (sum_nonneg fun _ _ ↦ by positivity)
            (by positivity)) (by positivity) (abs_nonneg _)
      _ ≤ |K z| * ((L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d) *
            ((L * ℓ) ^ d * ((2 * (d * L * α) + 2 * δ) * (ℓ ^ 2 * Y)))) := by
          gcongr
      _ = (2 * a * d * (L : ℝ) ^ (3 + 2 * d) * α + 2 * a * (L : ℝ) ^ (2 + 2 * d) * δ) * Y *
            |K z| := by
          field_simp
          ring
  calc ∑ z, |c z| * (cellWeight L k Ω a (layerCorner L k Ω z) *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z),
          (‖((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ +
            ‖((layerTransport o L k Ω U z : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ + 2 * δ) *
            ‖euclideanField u y‖)
      ≤ ∑ z, (2 * a * d * (L : ℝ) ^ (3 + 2 * d) * α + 2 * a * (L : ℝ) ^ (2 + 2 * d) * δ) * Y *
          |K z| := sum_le_sum fun z _ ↦ hterm z
    _ = (2 * a * d * (L : ℝ) ^ (3 + 2 * d) * α + 2 * a * (L : ℝ) ^ (2 + 2 * d) * δ) * Y *
          ∑ z, |K z| := by rw [mul_sum]

omit [DecidableEq κ] in
/-- **The transport correction of the link test function**: for `h` bounded by `B` and
supported on links with initial site in `S` within `r - 1` of `x`, where the links are within
`α ℓ⁻¹` of `1` and `‖u‖ ≤ ℓ² Y`,
`‖∑_{(y, μ)} h(y, μ) ((U - 1) u(y + e_μ))_j‖ ≤ d #S B α ℓ Y`. -/
theorem norm_sum_linkTransport_le (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (u : (ι → ZMod n) × κ → ℂ) (j : κ) (x : ι → ZMod n) {h₂ : (ι → ZMod n) × ι → ℝ}
    {S : Finset (ι → ZMod n)} {ℓ r α Y B : ℝ} (hℓ0 : 0 < ℓ) (hα : 0 ≤ α) (hY : 0 ≤ Y)
    (hB : ∀ q, |h₂ q| ≤ B) (hS : ∀ q, h₂ q ≠ 0 → q.1 ∈ S ∧ torusDist x q.1 + 1 ≤ r)
    (hUreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤ r →
      ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / ℓ)
    (huY : ∀ y, torusDist x y ≤ r → ‖euclideanField u y‖ ≤ ℓ ^ 2 * Y) :
    ‖∑ q : (ι → ZMod n) × ι, (h₂ q : ℂ) *
      (((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField u (q.1 + Pi.single q.2 1)) -
        euclideanField u (q.1 + Pi.single q.2 1)) j)‖ ≤
      Fintype.card ι * #S * (B * (α * ℓ * Y)) := by
  set φ := euclideanField u
  have hcomp : ∀ v : 𝔼, ‖v j‖ ≤ ‖v‖ := fun v ↦ PiLp.norm_apply_le v j
  refine (norm_sum_le _ _).trans ?_
  have hBq : ∀ q : (ι → ZMod n) × ι, ‖(h₂ q : ℂ) *
      (((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) -
        φ (q.1 + Pi.single q.2 1)) j)‖ ≤ B * (α * ℓ * Y) := fun q ↦ by
    by_cases hq : h₂ q = 0
    · rw [hq, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hB q)) (by positivity)
    · have hs := (hS q hq).2
      have ht := torusDist_add_single_le q.1 q.2
      have htri := torusDist_triangle x q.1 (q.1 + Pi.single q.2 1)
      have ht3 : torusDist x (q.1 + Pi.single q.2 1) ≤ r := by linarith
      have hs3 : torusDist x q.1 ≤ r := by linarith [torusDist_nonneg' x q.1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hB q) ((hcomp _).trans ?_) (norm_nonneg _)
        ((abs_nonneg _).trans (hB q))
      have e : (U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) -
          φ (q.1 + Pi.single q.2 1) =
          ((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (φ (q.1 + Pi.single q.2 1)) := by
        simp only [_root_.sub_apply, one_apply_eq_self]
      rw [e]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul (hUreg ⟨q.1, q.2⟩ hs3) (huY _ ht3) (norm_nonneg _) (by positivity)).trans
          (le_of_eq ?_))
      field_simp
  have hsupp : ∀ q : (ι → ZMod n) × ι, ‖(h₂ q : ℂ) *
      (((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) -
        φ (q.1 + Pi.single q.2 1)) j)‖ ≠ 0 → q.1 ∈ S := fun q hq ↦ by
    have hq' : h₂ q ≠ 0 := by
      intro h0; apply hq; rw [h0, Complex.ofReal_zero, zero_mul, norm_zero]
    exact (hS q hq').1
  exact sum_pair_le_of_support hsupp hBq

/-- **The local estimate near the trivial field.** Let `u` solve `B_U u = f` for the multiscale
covariant operator with the axial cell sum, with the weighted `L²` bounds of `B_U⁻¹` and
`D_U B_U⁻¹` at rate `ε` and constant `C`. Near `x` (within `3 R₀ ℓ`, `ℓ = L^{j(x)}`) let the links
be within `α ℓ⁻¹` of `1`, the divergence of `U` within `α ℓ⁻²` of `0`, `‖u‖ ≤ ℓ² Y` and
`‖D_U u‖ ≤ ℓ Y`. Then for every colour `j` and `K` as in the flat estimate,
`‖∑_z K(z) (B_m (χ u_j))(z)‖ ≤ ∑ |K| χ ‖f‖ + 2 C e^{-ε (ρ(x) - R₀ L)} (c X)^{1/2} ‖f‖_ℓ +
c' α A ℓ^p Y`. -/
theorem norm_sum_layerForm_mulVec_covariant_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * comparisonRadius (Fintype.card ι) L * L ≤ ϱ) {a : ℝ} (ha : 0 < a) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {o : List ι}
    (ho : o.Nodup) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (hδ : 0 ≤ δ) {u f : (ι → ZMod n) × κ → ℂ}
    (x : ι → ZMod n)
    (hu : ∀ z, comparisonCutoff L x (layer k Ω x) z ≠ 0 → ∀ i,
      (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ u) (z, i) = f (z, i))
    (hR1 : ∀ (D₀ : ℝ) (g : (ι → ZMod n) × κ → ℂ),
      (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF y.1) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (hR2 : ∀ (D₀ : ℝ) (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) →
      ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖h b‖ ^ 2) * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    {N : ℕ} [NeZero N] (hN : n = L ^ layer k Ω x * N)
    {K : (ι → ZMod n) → ℝ} {A : ℝ} {p : ℕ} (hA : 0 ≤ A)
    (hKsum : ∑ z, |K z| ≤ A * ((L : ℝ) ^ layer k Ω x) ^ p)
    (hKfar : ∀ z, (L : ℝ) ^ layer k Ω x ≤ torusDist x z →
      |K z| ≤ A * (((L : ℝ) ^ layer k Ω x) ^ p / ((L : ℝ) ^ layer k Ω x) ^ Fintype.card ι))
    {α Y : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hY : 0 ≤ Y)
    (hUreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
      3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
        ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer k Ω x)
    (hUdiv : ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
      ‖linkDivergence U z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2)
    (huY : ∀ y, torusDist x y ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
      ‖euclideanField u y‖ ≤ ((L : ℝ) ^ layer k Ω x) ^ 2 * Y)
    (hDuY : ∀ (y : ι → ZMod n) (μ : ι),
      torusDist x y ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ ≤ (L : ℝ) ^ layer k Ω x * Y)
    (j : κ) :
    haveI : NeZero L := ⟨by have := hgeom.one_le; omega⟩
    ‖∑ z, (K z : ℂ) * (((layerForm ι L (layer k Ω x) N hN a).map Complex.ofRealHom) *ᵥ
        fun z ↦ (comparisonCutoff L x (layer k Ω x) z : ℂ) * u (z, j)) z‖ ≤
      ∑ z, |K z| * (comparisonCutoff L x (layer k Ω x) z * ‖euclideanField f z‖) +
        2 * C * Real.exp (-(ε * (infLayerDist L k Ω F hF x -
          comparisonRadius (Fintype.card ι) L * L))) *
          (Real.sqrt (comparisonConst (Fintype.card ι) L a *
            (A ^ 2 * (((L : ℝ) ^ layer k Ω x) ^ p) ^ 2 /
              ((L : ℝ) ^ layer k Ω x) ^ (Fintype.card ι + 2))) *
            Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)) +
        perturbConst (Fintype.card ι) L a * (α + δ) * A * ((L : ℝ) ^ layer k Ω x) ^ p * Y := by
  have : NeZero L := ⟨by have := hgeom.one_le; omega⟩
  set d := Fintype.card ι
  set m := layer k Ω x
  set ℓ : ℝ := (L : ℝ) ^ m
  set χ := comparisonCutoff L x m
  set R := comparisonRadius d L
  set ρ := infLayerDist L k Ω F hF
  set c : (ι → ZMod n) → ℝ := fun z ↦ χ z * K z
  set φ := euclideanField u
  set Dφ := euclideanField (torusDiffMatrix U *ᵥ u)
  set Q := cellKernelMatrix L k Ω M
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hLr0 : (0 : ℝ) < L := by linarith
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ hL1
  have hℓ0 : 0 < ℓ := by linarith
  have hR := comparisonRadius_pos d L
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hRd : 4 * d * ℓ + d * L * ℓ + 1 ≤ R * ℓ := by
    simp only [R, comparisonRadius]; nlinarith
  have hdLℓ : 0 ≤ (d : ℝ) * L * ℓ := by positivity
  have hR3 : R * ℓ + 1 ≤ 3 * R * ℓ := by nlinarith
  have hR3' : 4 * d * ℓ + 2 * (d * L * ℓ) + 1 ≤ 3 * R * ℓ := by
    simp only [R, comparisonRadius]; nlinarith
  -- the test functions
  obtain ⟨hgS, hg2, hhS, hh2, hhB⟩ := comparisonTest_bounds hgeom hsep hϱ ha x hA hKsum hKfar
  set g := comparisonSiteTest L k Ω a x K
  set h := comparisonLinkTest L x m K
  set X := A ^ 2 * (ℓ ^ p) ^ 2 / ℓ ^ (d + 2)
  replace hgS : ∀ y, g y ≠ 0 → torusDist x y ≤ R * ℓ := hgS
  replace hg2 : ∑ y, g y ^ 2 * layerScale L k Ω y ^ 2 ≤ comparisonConst d L a * X := hg2
  replace hhS : ∀ l, h l ≠ 0 → torusDist x l.site ≤ R * ℓ := hhS
  replace hh2 : ∑ l, h l ^ 2 ≤ comparisonConst d L a * X := hh2
  replace hhB : ∀ l, |h l| ≤ 2 * A * ℓ ^ p / ℓ ^ (d + 1) := hhB
  have hloc : ∀ y, torusDist x y ≤ R * ℓ → m - 1 ≤ layer k Ω y ∧ layer k Ω y ≤ m + 1 ∧
      layerDist 𝕋 (L : ℝ) k Ω x y ≤ R * L := fun y hy ↦
    local_layers hgeom.one_le hgeom.nested hsep hϱ hy
  have hdecay : ∀ y, torusDist x y ≤ R * ℓ → ε * (ρ x - R * L) ≤ ε * ρ y := fun y hy ↦ by
    have h1 := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω) hF x y
    have h2 := (hloc y hy).2.2
    refine mul_le_mul_of_nonneg_left ?_ hε
    rw [abs_le] at h1
    simp only [ρ]
    linarith [h1.2]
  have hχ0 : ∀ z, 0 ≤ χ z := fun z ↦ torusCutoff_nonneg _ _ _ _
  have hχ1 : ∀ z, χ z ≤ 1 := fun z ↦ torusCutoff_le_one (pow_pos hL0 m) _ _ _
  have hχS : ∀ z, χ z ≠ 0 → torusDist x z ≤ 4 * d * ℓ := fun z hz ↦
    torusDist_le_of_comparisonCutoff_ne_zero hz
  have hc : ∀ z, |c z| ≤ |K z| := fun z ↦ by
    simp only [c, abs_mul, abs_of_nonneg (hχ0 z)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 z)
  have hcS : ∀ z, c z ≠ 0 → torusDist x z ≤ 4 * d * ℓ := fun z hz ↦
    hχS z (left_ne_zero_of_mul hz)
  -- the decomposition
  set w := colourField (κ := κ) c j
  have hΛ := sum_mul_layerForm_mulVec_mul_eq x hN a K fun z ↦ u (z, j)
  have hflat := sum_mul_flatMultiscaleOperator_mulVec (L := L) (k := k) (Ω := Ω) a c
    fun z ↦ u (z, j)
  have hform := star_dotProduct_multiscaleOperator_mulVec (L := L) (k := k) (Ω := Ω) U Q a w u
  have hwB : star w ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ u) = star w ⬝ᵥ f := by
    rw [star_colourField_dotProduct, star_colourField_dotProduct]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases hz : c z = 0
    · rw [hz, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [hu z (left_ne_zero_of_mul hz) j]
  rw [hwB] at hform
  have hwf : star w ⬝ᵥ f = ∑ z, (c z : ℂ) * f (z, j) := star_colourField_dotProduct c j f
  set E₁ := star (torusDiffMatrix U *ᵥ w) ⬝ᵥ (torusDiffMatrix U *ᵥ u) - flatLinkPairing c j u
  set E₂ := ∑ b, (cellWeight L k Ω a b.1 : ℂ) * (star ((Q *ᵥ w) b) * (Q *ᵥ u) b) -
    ∑ z, (c z : ℂ) * ((cellWeight L k Ω a (layerCorner L k Ω z) : ℂ) *
      ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z), u (y, j))
  set h₂ : (ι → ZMod n) × ι → ℝ := fun q ↦ h ⟨q.1, q.2⟩
  have hA₃ : ∑ l, (h l : ℂ) * (u (l.site + Pi.single l.dir 1, j) - u (l.site, j)) =
      star (colourField (κ := κ) h₂ j) ⬝ᵥ (torusDiffMatrix U *ᵥ u) -
        ∑ q : (ι → ZMod n) × ι, (h₂ q : ℂ) *
          (((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) -
            φ (q.1 + Pi.single q.2 1)) j) := by
    rw [star_colourField_dotProduct, ← sum_sub_distrib]
    refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
    have hD := congrArg (fun v : 𝔼 ↦ v j) (euclideanField_torusDiffMatrix_mulVec U u l.site l.dir)
    simp only [euclideanField, PiLp.sub_apply] at hD
    simp only [LatticeLink.equivProd_apply, h₂, φ, euclideanField, PiLp.sub_apply]
    rw [hD]
    ring
  have hsplit : ∑ z, (K z : ℂ) * (((layerForm ι L m N hN a).map Complex.ofRealHom) *ᵥ
      fun z ↦ (χ z : ℂ) * u (z, j)) z =
      star w ⬝ᵥ f - E₁ - E₂ + ∑ y, (g y : ℂ) * u (y, j) -
        (star (colourField (κ := κ) h₂ j) ⬝ᵥ (torusDiffMatrix U *ᵥ u) -
          ∑ q : (ι → ZMod n) × ι, (h₂ q : ℂ) *
            (((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) -
              φ (q.1 + Pi.single q.2 1)) j)) := by
    rw [hΛ, ← hA₃]
    have hflat' : ∑ z, ((χ z * K z : ℝ) : ℂ) *
        (((flatMultiscaleOperator L k Ω a).map Complex.ofRealHom) *ᵥ fun z ↦ u (z, j)) z =
        flatLinkPairing c j u + ∑ z, (c z : ℂ) * ((cellWeight L k Ω a (layerCorner L k Ω z) : ℂ) *
          ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω z), u (y, j)) :=
      hflat
    rw [hflat']
    simp only [E₁, E₂]
    rw [hform]
    ring
  rw [hsplit]
  set S := univ.filter fun y ↦ torusDist x y ≤ R * ℓ
  have hcard : (#S : ℝ) ≤ Real.exp 1 * 4 ^ d * (R * ℓ) ^ d :=
    card_filter_torusDist_le_pow x (by nlinarith)
  set D₀ := ε * (ρ x - R * L)
  set Fn := Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)
  have hFn : 0 ≤ Fn := Real.sqrt_nonneg _
  have hCe : 0 ≤ C * Real.exp (-D₀) := by positivity
  have hsumK : ∑ z, |K z| ≤ A * ℓ ^ p := hKsum
  have hK0 : 0 ≤ ∑ z, |K z| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hαY : 0 ≤ α * Y := mul_nonneg hα hY
  have hcomp : ∀ v : 𝔼, ‖v j‖ ≤ ‖v‖ := fun v ↦ PiLp.norm_apply_le v j
  -- the source term
  have hA₁ : ‖star w ⬝ᵥ f‖ ≤ ∑ z, |K z| * (χ z * ‖euclideanField f z‖) := by
    rw [hwf]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [c, abs_mul, abs_of_nonneg (hχ0 z)]
    have : ‖f (z, j)‖ ≤ ‖euclideanField f z‖ := hcomp (euclideanField f z)
    calc χ z * |K z| * ‖f (z, j)‖ ≤ χ z * |K z| * ‖euclideanField f z‖ :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (hχ0 z) (abs_nonneg _))
      _ = |K z| * (χ z * ‖euclideanField f z‖) := by ring
  -- the `L²` terms
  have hA₂ : ‖∑ y, (g y : ℂ) * u (y, j)‖ ≤ C * Real.exp (-D₀) *
      (Real.sqrt (comparisonConst d L a * X) * Fn) := by
    rw [← star_colourField_dotProduct]
    refine (hR1 D₀ _ fun y hy ↦ ?_).trans ?_
    · have hgy : g y.1 ≠ 0 := by
        intro h0
        apply hy
        simp only [colourField, h0, Complex.ofReal_zero, ite_self]
      exact hdecay _ (hgS _ hgy)
    · rw [sum_norm_colourField_sq_mul g j fun z ↦ layerScale L k Ω z ^ 2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg2) hFn) hCe
  have hA₃ : ‖star (colourField (κ := κ) h₂ j) ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ ≤
      C * Real.exp (-D₀) * (Real.sqrt (comparisonConst d L a * X) * Fn) := by
    refine (hR2 D₀ _ fun b hb ↦ ?_).trans ?_
    · have hhb : h ⟨b.1.1, b.1.2⟩ ≠ 0 := by
        intro h0
        apply hb
        have h0' : h₂ b.1 = 0 := h0
        simp only [colourField, h0', Complex.ofReal_zero, ite_self]
      have hb1 : torusDist x b.1.1 ≤ R * ℓ := hhS ⟨b.1.1, b.1.2⟩ hhb
      exact hdecay b.1.1 hb1
    · have hs : ∑ b, ‖colourField (κ := κ) h₂ j b‖ ^ 2 = ∑ l, h l ^ 2 := by
        have := sum_norm_colourField_sq_mul (κ := κ) h₂ j fun _ ↦ (1 : ℝ)
        simp only [mul_one] at this
        rw [this]
        exact (Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ rfl).symm
      rw [hs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hh2) hFn) hCe
  -- the defect of the links
  have hE₁ : ‖E₁‖ ≤ (1 + 3 * d) * (α * Y) * (A * ℓ ^ p) := by
    refine (norm_covariantDefect_le_of_local U c j u x hℓ0 hα hα1 hY hc
      (fun z hz ↦ by linarith [hcS z hz]) hUreg hUdiv huY hDuY).trans ?_
    exact mul_le_mul_of_nonneg_left hsumK (mul_nonneg (by positivity) hαY)
  -- the defect of the cells
  have hE₂ : ‖E₂‖ ≤ (2 * a * d * (L : ℝ) ^ (3 + 2 * d) * α +
      2 * a * (L : ℝ) ^ (2 + 2 * d) * δ) * Y * (A * ℓ ^ p) := by
    refine (norm_cellDefect_le_of_local hgeom ho U hM hδ ha c j u x hα hY hc (fun z hz ↦ ?_)
      hUreg huY).trans ?_
    · have hzd := hcS z hz
      obtain ⟨h1, h2, -⟩ := hloc z (by linarith)
      exact ⟨h1, h2, by linarith⟩
    · have hcoef : 0 ≤ 2 * a * d * (L : ℝ) ^ (3 + 2 * d) * α +
          2 * a * (L : ℝ) ^ (2 + 2 * d) * δ :=
        add_nonneg (mul_nonneg (by positivity) hα) (mul_nonneg (by positivity) hδ)
      exact mul_le_mul_of_nonneg_left hsumK (mul_nonneg hcoef hY)
  -- the transport correction of the link test function
  have hA₄ : ‖∑ q : (ι → ZMod n) × ι, (h₂ q : ℂ) *
      (((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) - φ (q.1 + Pi.single q.2 1)) j)‖ ≤
      2 * d * Real.exp 1 * 4 ^ d * R ^ d * (α * Y) * (A * ℓ ^ p) := by
    refine (norm_sum_linkTransport_le U u j x hℓ0 hα hY (B := 2 * A * ℓ ^ p / ℓ ^ (d + 1))
      (S := S) (fun q ↦ hhB ⟨q.1, q.2⟩) (fun q hq ↦ ?_) hUreg huY).trans ?_
    · have hs : torusDist x q.1 ≤ R * ℓ := hhS ⟨q.1, q.2⟩ hq
      exact ⟨mem_filter.2 ⟨mem_univ _, hs⟩, by linarith⟩
    · calc (d : ℝ) * #S * (2 * A * ℓ ^ p / ℓ ^ (d + 1) * (α * ℓ * Y))
          ≤ d * (Real.exp 1 * 4 ^ d * (R * ℓ) ^ d) *
              (2 * A * ℓ ^ p / ℓ ^ (d + 1) * (α * ℓ * Y)) := by
            gcongr
        _ = 2 * d * Real.exp 1 * 4 ^ d * R ^ d * (α * Y) * (A * ℓ ^ p) := by
            field_simp
            ring_nf
  -- assembly
  calc ‖star w ⬝ᵥ f - E₁ - E₂ + ∑ y, (g y : ℂ) * u (y, j) -
        (star (colourField (κ := κ) h₂ j) ⬝ᵥ (torusDiffMatrix U *ᵥ u) -
          ∑ q : (ι → ZMod n) × ι, (h₂ q : ℂ) *
            (((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) -
              φ (q.1 + Pi.single q.2 1)) j))‖
      ≤ ‖star w ⬝ᵥ f‖ + ‖E₁‖ + ‖E₂‖ + ‖∑ y, (g y : ℂ) * u (y, j)‖ +
          ‖star (colourField (κ := κ) h₂ j) ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ +
          ‖∑ q : (ι → ZMod n) × ι, (h₂ q : ℂ) *
            (((U ⟨q.1, q.2⟩ : 𝔼 →L[ℂ] 𝔼) (φ (q.1 + Pi.single q.2 1)) -
              φ (q.1 + Pi.single q.2 1)) j)‖ := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) (norm_sub_le _ _) |>.trans ?_
        linarith
    _ ≤ ∑ z, |K z| * (χ z * ‖euclideanField f z‖) +
          (1 + 3 * d) * (α * Y) * (A * ℓ ^ p) +
          (2 * a * d * (L : ℝ) ^ (3 + 2 * d) * α + 2 * a * (L : ℝ) ^ (2 + 2 * d) * δ) * Y *
            (A * ℓ ^ p) +
          C * Real.exp (-D₀) * (Real.sqrt (comparisonConst d L a * X) * Fn) +
          C * Real.exp (-D₀) * (Real.sqrt (comparisonConst d L a * X) * Fn) +
          2 * d * Real.exp 1 * 4 ^ d * R ^ d * (α * Y) * (A * ℓ ^ p) := by
        gcongr
    _ ≤ _ := by
        set Z := A * ℓ ^ p * Y
        have hZ : 0 ≤ Z := by positivity
        set c3 := 2 * a * d * (L : ℝ) ^ (3 + 2 * d)
        set c2 := 2 * a * (L : ℝ) ^ (2 + 2 * d)
        set c4 := 2 * d * Real.exp 1 * 4 ^ d * R ^ d
        have hc3 : 0 ≤ c3 := by positivity
        have hc2 : 0 ≤ c2 := by positivity
        have hc4 : 0 ≤ c4 := by positivity
        have h3d : (0 : ℝ) ≤ 1 + 3 * d := by positivity
        have hP : perturbConst d L a = 1 + 3 * d + c3 + c2 + c4 := rfl
        have hkey : (1 + 3 * d) * (α * Y) * (A * ℓ ^ p) + (c3 * α + c2 * δ) * Y * (A * ℓ ^ p) +
            c4 * (α * Y) * (A * ℓ ^ p) ≤ perturbConst d L a * (α + δ) * A * ℓ ^ p * Y := by
          have e1 : (1 + 3 * d) * (α * Y) * (A * ℓ ^ p) + (c3 * α + c2 * δ) * Y * (A * ℓ ^ p) +
              c4 * (α * Y) * (A * ℓ ^ p) = ((1 + 3 * d + c3 + c4) * α + c2 * δ) * Z := by
            simp only [Z]; ring
          have e2 : perturbConst d L a * (α + δ) * A * ℓ ^ p * Y =
              ((1 + 3 * d + c3 + c2 + c4) * α + (1 + 3 * d + c3 + c2 + c4) * δ) * Z := by
            rw [hP]; simp only [Z]; ring
          rw [e1, e2]
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hZ
          · exact mul_le_mul_of_nonneg_right (by linarith) hα
          · exact mul_le_mul_of_nonneg_right (by linarith) hδ
        linarith [hkey]

end Estimate


end LatticeGauge.Multiscale
