/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.MatrixConjUnitary

/-!
# The Landau gauge condition at a background

T. Bałaban, CMP 99 (1985), 75, (1.27) and (1.38): with `R(U₀)` the Landau projection of the
multiscale averaging at the background `U₀` (CMP 99 (1985), 389, (3.21)–(3.25),
`Multiscale.multiscaleLandauProjection`, the orthogonal projection onto `Δ_{U₀} N(Q′(U₀))`), a
Lie-algebra valued 1-form `A` is in the Landau gauge when

  `R(U₀) D_{U₀}* A = 0` on `Ω₀`.

* `Multiscale.IsLandauGauge`: the condition for colour 1-forms, `D_{U₀}` the covariant difference
  of the colour fields (`Multiscale.torusDiffMatrix`, `(D λ)(b) = U₀(b) λ(b₊) - λ(b₋)`); witness
  `A = 0` (`Multiscale.isLandauGauge_zero`); it removes the component of `D_{U₀}* A` in the range
  `Δ_{U₀} N(Q′)` of `R(U₀)` (`Multiscale.IsLandauGauge.eq_zero_of_mulVec_eq_self`);
* `Multiscale.multiscaleLandauGauge` (rs17 §14.4; CMP 99 (1985), 389, (3.21)–(3.25)): the gauge
  function `λ v = G' R D* v` of a 1-form `v`, the only one in `N(Q′)` with `Δ λ = R D* v`
  (`Multiscale.multiscaleLandauGauge_mulVec_spec`, `Multiscale.eq_multiscaleLandauGauge_mulVec`),
  and `v - D λ v` is in the Landau gauge
  (`Multiscale.isLandauGauge_sub_multiscaleLandauGauge_mulVec`);
* `Multiscale.adjointField`, `Multiscale.linkColour`: Bałaban's matrix-valued fields as colour
  fields, through the adjoint representation `Matrix.conjUnitary` (`R(U) = Ad U`, CMP 99 (1.17)) on
  the matrices with the Hilbert–Schmidt inner product, so that `D_{U₀}` is Bałaban's covariant
  derivative `R(U₀(b)) A(b₊) - A(b₋)` (`Multiscale.torusDiffMatrix_adjointField_mulVec`).

## Reading

The carrier's `R(U₀)` uses the averaging matrix `Q` it is given and the constant weight `a` of
`cellWeight`; Bałaban's uses the gauge-average kernel of CMP 98 (78) (`gaugeAverageKernel`) and the
recursive couplings `a_j` (Wave 2A's note `FROM_WAVE2A_2026-10-28_to_W94_cell-sum-vs-gauge-average`:
equal at `U₀ = 1` up to the base point, comparable forms otherwise). The predicate takes `Q` and
`a` as data, so both readings are instances.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **The Landau gauge condition** (T. Bałaban, CMP 99 (1985), 75, (1.27), (1.38)): the colour
1-form `A` satisfies `R(U₀) D_{U₀}* A = 0` on the sites of `S = Ω₀`, `R(U₀)` the Landau projection
of the averaging `Q` with weight `a` at the background `U₀`. -/
def IsLandauGauge (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U₀ : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) : Prop :=
  multiscaleLandauProjection S L k Ω U₀ Q a *ᵥ
    (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ ((torusDiffMatrix U₀)ᴴ *ᵥ A) x.1) = 0

variable {S : Finset (ι → ZMod n)} {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U₀ : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- **Witness**: the zero 1-form is in the Landau gauge. -/
theorem isLandauGauge_zero : IsLandauGauge S L k Ω U₀ Q a 0 := by
  unfold IsLandauGauge
  rw [Matrix.mulVec_zero]
  exact Matrix.mulVec_zero _

/-- **The condition is forcing**: if `D_{U₀}* A` on `S` lies in the range `Δ_{U₀} N(Q′)` of the
projection `R(U₀)` (`multiscaleLandauProjection_mulVec_eq_self_iff`), the Landau gauge makes it
vanish. -/
theorem IsLandauGauge.eq_zero_of_mulVec_eq_self {A : ((ι → ZMod n) × ι) × κ → ℂ}
    (hA : IsLandauGauge S L k Ω U₀ Q a A)
    (hR : multiscaleLandauProjection S L k Ω U₀ Q a *ᵥ
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ ((torusDiffMatrix U₀)ᴴ *ᵥ A) x.1) =
        fun x ↦ ((torusDiffMatrix U₀)ᴴ *ᵥ A) x.1) :
    ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, ((torusDiffMatrix U₀)ᴴ *ᵥ A) x.1 = 0 :=
  fun x ↦ by
    have h := congrFun (hR.symm.trans hA) x
    exact h

/-! ### The Landau gauge function -/

/-- **The Landau gauge function of a `1`-form** (rs17 §14.4; T. Bałaban, CMP 99 (1985), 389,
(3.21)–(3.25)): `λ v = G' R D* v` on the fields of `S`, `G' = (Ω₀ (Δ_U + Q'* a Q') Ω₀)⁻¹`, `R` the
Landau projection and `D` the covariant differences read on the fields of `S`. -/
noncomputable def multiscaleLandauGauge (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U₀ : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} (((ι → ZMod n) × ι) × κ) ℂ :=
  (multiscaleOperatorOn S L k Ω U₀ Q a)⁻¹ * multiscaleLandauProjection S L k Ω U₀ Q a *
    ((torusDiffMatrix U₀).submatrix id Subtype.val)ᴴ

/-- **The Landau gauge function is the only gauge function of `N(Q')` with `Δ λ = R D* v`**, on a
union of cells with `G'` invertible. -/
theorem eq_multiscaleLandauGauge_mulVec (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U₀ Q a))
    {v : ((ι → ZMod n) × ι) × κ → ℂ} {l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ}
    (hl : averageOn S L k Ω Q *ᵥ l = 0)
    (hΔ : laplacianOn S U₀ *ᵥ l = multiscaleLandauProjection S L k Ω U₀ Q a *ᵥ
      (((torusDiffMatrix U₀).submatrix id Subtype.val)ᴴ *ᵥ v)) :
    l = multiscaleLandauGauge S L k Ω U₀ Q a *ᵥ v := by
  rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hsupp S hS hB hl
    (by rw [mulVec_mulVec, ← laplacianOn_eq_conjTranspose_mul, hΔ])]
  simp only [multiscaleLandauGauge, ← mulVec_mulVec]

/-- **The Landau gauge function lies in `N(Q')` and solves `Δ λ = R D* v`** (CMP 99 (3.21): the
range of `R` is `Δ_U N(Q')`). -/
theorem multiscaleLandauGauge_mulVec_spec (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U₀ Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U₀ Q a)) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    averageOn S L k Ω Q *ᵥ (multiscaleLandauGauge S L k Ω U₀ Q a *ᵥ v) = 0 ∧
      laplacianOn S U₀ *ᵥ (multiscaleLandauGauge S L k Ω U₀ Q a *ᵥ v) =
        multiscaleLandauProjection S L k Ω U₀ Q a *ᵥ
          (((torusDiffMatrix U₀).submatrix id Subtype.val)ᴴ *ᵥ v) := by
  have hRR := (isStarProjection_multiscaleLandauProjection S hK).isIdempotentElem.eq
  obtain ⟨l, hl, hΔ⟩ := (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S hS hB hK
    (multiscaleLandauProjection S L k Ω U₀ Q a *ᵥ
      (((torusDiffMatrix U₀).submatrix id Subtype.val)ᴴ *ᵥ v))).1 (by rw [mulVec_mulVec, hRR])
  rw [← eq_multiscaleLandauGauge_mulVec hgeom hsupp S hS hB hl hΔ]
  exact ⟨hl, hΔ⟩

/-- **The Landau gauge fixing** (rs17 §14.4): `v - D λ v` is in the Landau gauge,
`R D* (v - D λ v) = 0`. -/
theorem isLandauGauge_sub_multiscaleLandauGauge_mulVec (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U₀ Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U₀ Q a)) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    IsLandauGauge S L k Ω U₀ Q a (v - (torusDiffMatrix U₀).submatrix id Subtype.val *ᵥ
      (multiscaleLandauGauge S L k Ω U₀ Q a *ᵥ v)) := by
  obtain ⟨-, hΔ⟩ := multiscaleLandauGauge_mulVec_spec hgeom hsupp S hS hB hK v
  have hRR := (isStarProjection_multiscaleLandauProjection S hK).isIdempotentElem.eq
  have e : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ, (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
      ((torusDiffMatrix U₀)ᴴ *ᵥ w) x.1) = ((torusDiffMatrix U₀).submatrix id Subtype.val)ᴴ *ᵥ w :=
    fun w ↦ rfl
  unfold IsLandauGauge
  rw [e, mulVec_sub, mulVec_mulVec _ ((torusDiffMatrix U₀).submatrix id Subtype.val)ᴴ,
    ← laplacianOn_eq_conjTranspose_mul, hΔ, mulVec_sub,
    mulVec_mulVec _ (multiscaleLandauProjection S L k Ω U₀ Q a)
      (multiscaleLandauProjection S L k Ω U₀ Q a), hRR, sub_self]

/-! ### Matrix-valued fields as colour fields -/

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The background in the adjoint representation**: `R(U₀(b)) = Ad U₀(b)` on the matrices with
the Hilbert–Schmidt inner product (CMP 99 (1985), 75, (1.17)). -/
def adjointField (U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ) :
    LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)) :=
  fun l ↦ conjUnitary (U₀ l)

/-- **A matrix-valued 1-form as a colour 1-form**: the entries of `A(b)` are its colours. -/
def linkColour (A : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) :
    ((ι → ZMod n) × ι) × (m × m) → ℂ :=
  fun b ↦ A ⟨b.1.1, b.1.2⟩ b.2.1 b.2.2

/-- **The colour covariant difference at the adjoint background is Bałaban's covariant
derivative**: for a matrix-valued 0-form `λ`,
`(D_{U₀} λ)(b) = U₀(b) λ(b₊) U₀(b)ᴴ - λ(b₋)` entrywise. -/
theorem torusDiffMatrix_adjointField_mulVec (U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ)
    (lam : (ι → ZMod n) → Matrix m m ℂ) (b : ((ι → ZMod n) × ι) × (m × m)) :
    (torusDiffMatrix (adjointField U₀) *ᵥ fun y : (ι → ZMod n) × (m × m) ↦ lam y.1 y.2.1 y.2.2)
        b =
      ((U₀ ⟨b.1.1, b.1.2⟩ : Matrix m m ℂ) * lam (b.1.1 + Pi.single b.1.2 1) *
        star (U₀ ⟨b.1.1, b.1.2⟩ : Matrix m m ℂ)) b.2.1 b.2.2 - lam b.1.1 b.2.1 b.2.2 := by
  obtain ⟨⟨x, μ⟩, p⟩ := b
  have hof : ∀ z, ofHilbertSchmidt (euclideanField
      (fun y : (ι → ZMod n) × (m × m) ↦ lam y.1 y.2.1 y.2.2) z) = lam z := fun z ↦ by
    ext i j
    rfl
  rw [torusDiffMatrix, covariantDiffMatrix_mulVec]
  simp only [↓reduceIte, PiLp.sub_apply, adjointField, conjUnitary_apply, hof]
  rfl

end LatticeGauge.Multiscale
