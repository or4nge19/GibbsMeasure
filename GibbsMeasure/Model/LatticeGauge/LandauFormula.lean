/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LandauTrick
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjection

/-!
# The Landau projection is Bałaban's formula (3.25)

The Landau projection of an averaged complex, `Matrix.landauProjectionOf G Q′ = K (Kᵀ K)⁻¹ Kᵀ`
with `K = Gᵀ G E` (`E` a basis matrix of `ker Q′`), is the orthogonal projection onto
`Δ (ker Q′)`, `Δ = Gᵀ G`. T. Bałaban, CMP 99 (1985), 389, (3.25), writes the same projection as

  `R = I - G′ Q′ᵀ (Q′ G′² Q′ᵀ)⁻¹ Q′ G′`, `G′ = (Δ + a Q′ᵀ Q′)⁻¹`.

**Theorem** (`Matrix.landauProjectionOf_eq_one_sub`). If a potential with zero gradient in
`ker Q′` vanishes, `Q′` has independent rows and `a > 0`, the two are equal. So there is one
Landau projection: W94's `landauProjectionOf` with `Q′` the block mean is Bałaban's `R(1)`.
Proof: both are star projections (`Matrix.isStarProjection_mul_inv_mul_conjTranspose`); `R`
fixes the columns of `K`, since `Q′ G′ Gᵀ G E = Q′ E - a Q′ G′ Q′ᵀ Q′ E = 0`; and every vector
fixed by `R` is `Δ λ` with `Q′ λ = 0`, i.e. a column combination of `K`, which `K (Kᵀ K)⁻¹ Kᵀ`
fixes (`Matrix.eq_of_isStarProjection_of_mul_eq`).

**The Landau form of an averaged complex** (T. Bałaban, CMP 95 (1984), (1.69)):
`𝒜_a = ∂*∂ + ∂ R ∂* + a Q*Q` with `R = landauProjectionOf ∂ Q′` (`Matrix.landauFormOf`), for every
averaged complex `IsAveragedComplex D ∂ Q Q′`. It is positive definite
(`Matrix.IsAveragedComplex.posDef_landauFormOf`), its propagator stays in the Landau gauge,
`R ∂* 𝒜_a⁻¹ Q* = 0` ((1.95)), it solves the minimisation of `‖D x‖²` on `{Q x = b}` ((1.47),
(1.103), `Matrix.IsAveragedComplex.isLeast_landauFormOf`), it obeys
`Q (Δ_v + a Q*Q)⁻¹ Q* ≤ Q 𝒜_a⁻¹ Q* ≤ a⁻¹` ((1.100), `Matrix.IsAveragedComplex.landau_bounds`),
and gives the `𝒜_a`-orthogonal projection onto `{Q x = 0, R ∂* x = 0}` ((1.104)–(1.107)).

**The Landau gauge of block means.** The `k`-step straight-line average with the block mean is an
averaged complex (`Abelian.isAveragedComplex_iterLineAverage`), so all of the above hold for
Bałaban's block-mean `Q′` (`Abelian.lineLandau_bounds`), and its Landau projection is
`R(1)` of CMP 99 (3.25) (`Abelian.landauProjectionOf_iterSiteAverage_eq`). The closed form
(1.99) of `Q 𝒜_a⁻¹ Q*` through `φ = 1 + a Q Δ⁻¹ Q*` needs `Δ` invertible, which fails on the
torus (constant fields); it is not stated here.
-/

@[expose] public section

open Matrix Function

namespace Matrix

variable {σ β ζ : Type*} [Fintype σ] [Fintype β] [Fintype ζ]

/-- **The Landau projection is Bałaban's formula** (T. Bałaban, CMP 99 (1985), 389, (3.25)):
if a potential in `ker Q′` with zero gradient vanishes, `Q′` has independent rows and `a > 0`,
then with `G′ = (Gᵀ G + a Q′ᵀ Q′)⁻¹`,
`landauProjectionOf G Q′ = 1 - G′ Q′ᵀ (Q′ G′ G′ Q′ᵀ)⁻¹ Q′ G′`. -/
theorem landauProjectionOf_eq_one_sub [DecidableEq σ] [DecidableEq ζ] (G : Matrix β σ ℝ)
    (Q' : Matrix ζ σ ℝ)
    (hGQ : ∀ χ, G *ᵥ χ = 0 → Q' *ᵥ χ = 0 → χ = 0) (hQ : Injective Q'.vecMul) {a : ℝ}
    (ha : 0 < a) :
    landauProjectionOf G Q' =
      1 - (Gᵀ * G + a • (Q'ᵀ * Q'))⁻¹ * Q'ᵀ *
        (Q' * (Gᵀ * G + a • (Q'ᵀ * Q'))⁻¹ * (Gᵀ * G + a • (Q'ᵀ * Q'))⁻¹ * Q'ᵀ)⁻¹ *
        (Q' * (Gᵀ * G + a • (Q'ᵀ * Q'))⁻¹) := by
  set B := Gᵀ * G + a • (Q'ᵀ * Q') with hBdef
  have hBpd : B.PosDef := posDef_transpose_mul_add_smul_transpose_mul hGQ ha
  have hBd : IsUnit B.det := hBpd.det_pos.ne'.isUnit
  have hBs : B⁻¹ᵀ = B⁻¹ := by
    have h := hBpd.isHermitian.inv
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  -- the Gram projection of `X = B⁻¹ Q′ᵀ`
  set X := B⁻¹ * Q'ᵀ with hXdef
  have hXH : Xᴴ = Q' * B⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, hXdef, transpose_mul, transpose_transpose, hBs]
  have hXinj : Injective X.mulVec := fun v w h ↦ by
    have h' : B⁻¹ *ᵥ (Q'ᵀ *ᵥ v) = B⁻¹ *ᵥ (Q'ᵀ *ᵥ w) := by
      simpa only [hXdef, mulVec_mulVec] using h
    have hB' : Injective (B⁻¹).mulVec :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hBd))
    have h'' := hB' h'
    rw [mulVec_transpose, mulVec_transpose] at h''
    exact hQ h''
  have hXX : IsUnit (Xᴴ * X) :=
    (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self X hXinj).det_pos.ne'.isUnit
  have hRHS : 1 - B⁻¹ * Q'ᵀ * (Q' * B⁻¹ * B⁻¹ * Q'ᵀ)⁻¹ * (Q' * B⁻¹) =
      1 - X * (Xᴴ * X)⁻¹ * Xᴴ := by
    rw [hXH, hXdef]
    simp only [Matrix.mul_assoc]
  rw [hRHS]
  set R := 1 - X * (Xᴴ * X)⁻¹ * Xᴴ with hRdef
  have hR : IsStarProjection R := (isStarProjection_mul_inv_mul_conjTranspose hXX).one_sub
  -- the Gram projection of `K = Gᵀ G E`
  set E := kerBasis Q'
  set K := Gᵀ * G * E with hKdef
  have hKinj : Injective K.mulVec := injective_mulVec_transpose_mul_mul_kerBasis hGQ
  have hKH : Kᴴ = Kᵀ := conjTranspose_eq_transpose_of_trivial K
  have hKK : IsUnit (Kᴴ * K) :=
    (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self K hKinj).det_pos.ne'.isUnit
  have hPdef : landauProjectionOf G Q' = K * (Kᴴ * K)⁻¹ * Kᴴ := by
    rw [hKH]
    rfl
  rw [hPdef]
  have hP : IsStarProjection (K * (Kᴴ * K)⁻¹ * Kᴴ) :=
    isStarProjection_mul_inv_mul_conjTranspose hKK
  -- `R` fixes the columns of `K`
  have hQE : Q' * E = 0 := by
    rw [ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, mulVec_kerBasis_mulVec, zero_mulVec]
  have hXK : Xᴴ * K = 0 := by
    have hGG : Gᵀ * G = B - a • (Q'ᵀ * Q') := by rw [hBdef]; abel
    have e1 : B⁻¹ * (Gᵀ * G) = 1 - a • (B⁻¹ * Q'ᵀ * Q') := by
      rw [hGG, Matrix.mul_sub, nonsing_inv_mul _ hBd, Matrix.mul_smul, Matrix.mul_assoc]
    calc Xᴴ * K = Q' * (B⁻¹ * (Gᵀ * G)) * E := by
          rw [hXH, hKdef]; simp only [Matrix.mul_assoc]
      _ = Q' * E - a • (Q' * B⁻¹ * Q'ᵀ * (Q' * E)) := by
          rw [e1, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQE, Matrix.mul_zero, smul_zero, sub_zero]
  have hRK : R * K = K := by
    rw [hRdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ Xᴴ, hXK, Matrix.mul_zero,
      sub_zero]
  have h₁ : R * (K * (Kᴴ * K)⁻¹ * Kᴴ) = K * (Kᴴ * K)⁻¹ * Kᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRK]
  -- every vector fixed by `R` is a column combination of `K`
  have h₂ : K * (Kᴴ * K)⁻¹ * Kᴴ * R = R := by
    rw [ext_iff_mulVec]
    intro f
    set g := R *ᵥ f
    have hg : R *ᵥ g = g := by
      simp only [g, mulVec_mulVec]
      rw [hR.isIdempotentElem.eq]
    have hXg : Xᴴ *ᵥ g = 0 := by
      have h0 : (X * (Xᴴ * X)⁻¹ * Xᴴ) *ᵥ g = 0 := by
        have := hg
        rw [hRdef, sub_mulVec, one_mulVec, sub_eq_self] at this
        exact this
      exact (mul_inv_mul_conjTranspose_mulVec_eq_zero_iff hXX g).1 h0
    set l := B⁻¹ *ᵥ g
    have hl : Q' *ᵥ l = 0 := by
      rw [hXH, ← mulVec_mulVec] at hXg
      exact hXg
    have hBl : B *ᵥ l = g := by
      simp only [l, mulVec_mulVec, mul_nonsing_inv _ hBd, one_mulVec]
    have hΔl : (Gᵀ * G) *ᵥ l = g := by
      have hQQ : (Q'ᵀ * Q') *ᵥ l = 0 := by rw [← mulVec_mulVec, hl, mulVec_zero]
      have e : B *ᵥ l = (Gᵀ * G) *ᵥ l := by
        rw [hBdef, add_mulVec, smul_mulVec, hQQ, smul_zero, add_zero]
      rw [← e, hBl]
    obtain ⟨c, hc⟩ := exists_kerBasis_mulVec_eq Q' hl
    have hgK : g = K *ᵥ c := by
      rw [← hΔl, ← hc, hKdef, mulVec_mulVec]
    rw [← mulVec_mulVec]
    change (K * (Kᴴ * K)⁻¹ * Kᴴ) *ᵥ g = g
    rw [hgK, mulVec_mulVec, mul_inv_mul_conjTranspose_mul_self hKK]
  exact (eq_of_isStarProjection_of_mul_eq hP hR h₁ h₂)

/-! ### The Landau form of an averaged complex (CMP 95 (1.69), (1.95), (1.100), (1.103)–(1.107)) -/

section LandauForm

variable {π κ : Type*} [Fintype π] [Fintype κ]
  {D : Matrix π β ℝ} {G : Matrix β σ ℝ} {Q : Matrix κ β ℝ} {Q' : Matrix ζ σ ℝ}

omit [Fintype ζ] in
/-- **The Landau projection is a star projection** if a potential in `ker Q′` with zero gradient
vanishes. -/
theorem isStarProjection_landauProjectionOf (hGQ : ∀ χ, G *ᵥ χ = 0 → Q' *ᵥ χ = 0 → χ = 0) :
    IsStarProjection (landauProjectionOf G Q') := by
  set K := Gᵀ * G * kerBasis Q'
  have hKinj : Injective K.mulVec := injective_mulVec_transpose_mul_mul_kerBasis hGQ
  have hKH : Kᴴ = Kᵀ := conjTranspose_eq_transpose_of_trivial K
  have hKK : IsUnit (Kᴴ * K) :=
    (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self K hKinj).det_pos.ne'.isUnit
  have e : landauProjectionOf G Q' = K * (Kᴴ * K)⁻¹ * Kᴴ := by rw [hKH]; rfl
  rw [e]
  exact isStarProjection_mul_inv_mul_conjTranspose hKK

variable (G Q') in
/-- **The Landau gauge-fixing map** `R ∂*` of an averaged complex (`∂ = G`, `∂* = Gᵀ`). -/
noncomputable def landauGaugeOf : Matrix σ β ℝ :=
  landauProjectionOf G Q' * Gᵀ

variable (D G Q Q') in
/-- **The Landau form** `𝒜_a = ∂*∂ + ∂ R ∂* + a Q* Q` of an averaged complex (T. Bałaban,
CMP 95 (1984), (1.69)), written `Dᵀ D + Fᵀ F + a Qᵀ Q` with `F = R ∂*`. -/
noncomputable def landauFormOf (a : ℝ) : Matrix β β ℝ :=
  Dᵀ * D + (landauGaugeOf G Q')ᵀ * landauGaugeOf G Q' + a • (Qᵀ * Q)

variable (D G Q) in
/-- **The vector Laplacian form** `Δ_v + a Q* Q = ∂*∂ + ∂∂* + a Q* Q`. -/
noncomputable def laplacianFormOf (a : ℝ) : Matrix β β ℝ :=
  Dᵀ * D + G * Gᵀ + a • (Qᵀ * Q)

omit [Fintype ζ] in
/-- `(R ∂*)ᵀ (R ∂*) = ∂ R ∂*`. -/
theorem transpose_landauGaugeOf_mul_self (hGQ : ∀ χ, G *ᵥ χ = 0 → Q' *ᵥ χ = 0 → χ = 0) :
    (landauGaugeOf G Q')ᵀ * landauGaugeOf G Q' = G * landauProjectionOf G Q' * Gᵀ := by
  have hR := isStarProjection_landauProjectionOf hGQ
  have hRs : (landauProjectionOf G Q')ᵀ = landauProjectionOf G Q' := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact hR.isSelfAdjoint
  have hRR : landauProjectionOf G Q' * landauProjectionOf G Q' = landauProjectionOf G Q' :=
    hR.isIdempotentElem
  rw [landauGaugeOf, transpose_mul, transpose_transpose, hRs, Matrix.mul_assoc,
    ← Matrix.mul_assoc (landauProjectionOf G Q'), hRR, Matrix.mul_assoc]

omit [Fintype ζ] in
/-- The Landau gauge-fixing map and the averaged-complex gauge map have the same values:
`R ∂* = K (Kᵀ K)⁻¹ F₀` and `F₀ = Kᵀ R ∂*`, `F₀ = landauGaugeMatrix G Q′`. -/
theorem landauGaugeOf_eq_and (hGQ : ∀ χ, G *ᵥ χ = 0 → Q' *ᵥ χ = 0 → χ = 0) :
    landauGaugeOf G Q' = (Gᵀ * G * kerBasis Q') *
        ((Gᵀ * G * kerBasis Q')ᵀ * (Gᵀ * G * kerBasis Q'))⁻¹ * landauGaugeMatrix G Q' ∧
      landauGaugeMatrix G Q' = (Gᵀ * G * kerBasis Q')ᵀ * landauGaugeOf G Q' := by
  set K := Gᵀ * G * kerBasis Q'
  have hKinj : Injective K.mulVec := injective_mulVec_transpose_mul_mul_kerBasis hGQ
  have hKH : Kᴴ = Kᵀ := conjTranspose_eq_transpose_of_trivial K
  have hKK : IsUnit (Kᴴ * K) :=
    (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self K hKinj).det_pos.ne'.isUnit
  have hF : landauGaugeMatrix G Q' = Kᵀ * Gᵀ := rfl
  constructor
  · change (K * (Kᵀ * K)⁻¹ * Kᵀ) * Gᵀ = K * (Kᵀ * K)⁻¹ * (Kᵀ * Gᵀ)
    exact Matrix.mul_assoc _ _ _
  · have h := conjTranspose_mul_mul_inv_mul_conjTranspose hKK
    rw [hKH] at h
    rw [landauGaugeOf, hF, ← Matrix.mul_assoc]
    change Kᵀ * Gᵀ = Kᵀ * (K * (Kᵀ * K)⁻¹ * Kᵀ) * Gᵀ
    rw [h]

namespace IsAveragedComplex

variable (h : IsAveragedComplex D G Q Q')
include h

omit [Fintype ζ] [Fintype π] in
/-- Every value of `R ∂*` is attained by a gauge direction (`ker D ∩ ker Q`). -/
theorem exists_gauge_landauGaugeOf (x : β → ℝ) :
    ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ landauGaugeOf G Q' *ᵥ v = landauGaugeOf G Q' *ᵥ x := by
  obtain ⟨v, hD, hQ, hF⟩ := h.exists_gauge x
  refine ⟨v, hD, hQ, ?_⟩
  rw [(landauGaugeOf_eq_and h.eq_zero).1, ← mulVec_mulVec, hF, mulVec_mulVec]

omit [Fintype ζ] in
/-- **The Landau form is positive definite** for `a > 0` (CMP 95 (1.72)–(1.74)). -/
theorem posDef_landauFormOf {a : ℝ} (ha : 0 < a) : (landauFormOf D G Q Q' a).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, landauFormOf, transpose_add,
      transpose_add, transpose_smul, transpose_mul, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, transpose_transpose]
  simp only [landauFormOf, ← conjTranspose_eq_transpose_of_trivial]
  rw [dotProduct_gaugeFixed_mulVec]
  simp only [star_trivial]
  have h₁ : 0 ≤ (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by simpa using dotProduct_star_self_nonneg (D *ᵥ x)
  have h₂ : 0 ≤ (landauGaugeOf G Q' *ᵥ x) ⬝ᵥ (landauGaugeOf G Q' *ᵥ x) := by
    simpa using dotProduct_star_self_nonneg (landauGaugeOf G Q' *ᵥ x)
  have h₃ : 0 ≤ (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by simpa using dotProduct_star_self_nonneg (Q *ᵥ x)
  by_contra hle
  have hD : D *ᵥ x = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hR : landauGaugeOf G Q' *ᵥ x = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hQ : Q *ᵥ x = 0 := dotProduct_self_eq_zero.1 (by nlinarith [mul_nonneg ha.le h₃])
  have hF : landauGaugeMatrix G Q' *ᵥ x = 0 := by
    rw [(landauGaugeOf_eq_and h.eq_zero).2, ← mulVec_mulVec, hR, mulVec_zero]
  exact hx (h.eq_zero_of_mulVec_eq_zero hD hF hQ)

omit [Fintype ζ] in
/-- **The propagator does not leave the Landau gauge** (CMP 95 (1.95)): `R ∂* G Q* = 0`,
`G = 𝒜_a⁻¹`. -/
theorem landauGaugeOf_mul_inv_landauFormOf_mul_transpose [DecidableEq β] {a : ℝ} (ha : 0 < a) :
    landauGaugeOf G Q' * (landauFormOf D G Q Q' a)⁻¹ * Qᵀ = 0 :=
  mul_inv_mul_transpose_eq_zero (h.posDef_landauFormOf ha) h.exists_gauge_landauGaugeOf

omit [Fintype ζ] in
/-- **The Landau minimiser** (CMP 95 (1.47), (1.103)): the least value of `‖D x‖²` on
`{Q x = b}` is `⟨b, ((Q G Q*)⁻¹ - a) b⟩`, `G = 𝒜_a⁻¹`. -/
theorem isLeast_landauFormOf [DecidableEq β] [DecidableEq κ] {a : ℝ} (ha : 0 < a)
    (b : κ → ℝ) :
    IsLeast ((fun x ↦ (D *ᵥ x) ⬝ᵥ (D *ᵥ x)) '' {x | Q *ᵥ x = b})
      (b ⬝ᵥ ((Q * (landauFormOf D G Q Q' a)⁻¹ * Qᵀ)⁻¹ - a • 1) *ᵥ b) :=
  isLeast_dotProduct_mulVec_gaugeFixed (h.posDef_landauFormOf ha) h.injective_vecMul
    h.exists_gauge_landauGaugeOf b

omit [Fintype ζ] in
/-- **The bounds on the Landau propagator** (CMP 95 (1.100)):
`Q (Δ_v + a Q*Q)⁻¹ Q* ≤ Q G Q* ≤ a⁻¹`, `G = 𝒜_a⁻¹`, with `Δ_v + a Q*Q` positive definite. -/
theorem landau_bounds [DecidableEq β] [DecidableEq κ] {a : ℝ} (ha : 0 < a) :
    (a⁻¹ • (1 : Matrix κ κ ℝ) - Q * (landauFormOf D G Q Q' a)⁻¹ * Qᵀ).PosSemidef ∧
      (laplacianFormOf D G Q a).PosDef ∧
      (Q * (landauFormOf D G Q Q' a)⁻¹ * Qᵀ - Q * (laplacianFormOf D G Q a)⁻¹ * Qᵀ).PosSemidef := by
  classical
  have hM := h.posDef_landauFormOf ha
  have hR := isStarProjection_landauProjectionOf h.eq_zero
  set P := 1 - landauProjectionOf G Q'
  have hP : IsStarProjection P := hR.one_sub
  have hPsymm : Pᵀ = P := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact hP.isSelfAdjoint
  have hPP : P * P = P := hP.isIdempotentElem
  have hdiff : laplacianFormOf D G Q a - landauFormOf D G Q Q' a = (G * P) * (G * P)ᵀ := by
    rw [transpose_mul, hPsymm, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP, laplacianFormOf,
      landauFormOf, transpose_landauGaugeOf_mul_self h.eq_zero]
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hpsd : (laplacianFormOf D G Q a - landauFormOf D G Q Q' a).PosSemidef := by
    rw [hdiff]
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (G * P)
  have hM₀ : (laplacianFormOf D G Q a).PosDef := by
    simpa using hM.add_posSemidef hpsd
  exact ⟨posSemidef_inv_smul_one_sub_gaugeFixed hM ha, hM₀,
    hM.posSemidef_mul_inv_mul_transpose_sub hM₀ hpsd Q⟩

omit [Fintype ζ] in
/-- **The `𝒜_a`-orthogonal projection onto the Landau-gauge fields with zero average** (CMP 95
(1.104)–(1.107)). -/
theorem landau_projection [DecidableEq β] [DecidableEq κ] {a : ℝ} (ha : 0 < a) (x : β → ℝ) :
    Q *ᵥ (x - (landauFormOf D G Q Q' a)⁻¹ *ᵥ ((landauGaugeOf G Q')ᵀ *ᵥ
        (landauGaugeOf G Q' *ᵥ x)) - constrainedMinimizer (landauFormOf D G Q Q' a)⁻¹ Q *ᵥ
          (Q *ᵥ x)) = 0 ∧
      landauGaugeOf G Q' *ᵥ (x - (landauFormOf D G Q Q' a)⁻¹ *ᵥ ((landauGaugeOf G Q')ᵀ *ᵥ
        (landauGaugeOf G Q' *ᵥ x)) - constrainedMinimizer (landauFormOf D G Q Q' a)⁻¹ Q *ᵥ
          (Q *ᵥ x)) = 0 ∧
      ∀ y, Q *ᵥ y = 0 → landauGaugeOf G Q' *ᵥ y = 0 →
        y ⬝ᵥ landauFormOf D G Q Q' a *ᵥ ((landauFormOf D G Q Q' a)⁻¹ *ᵥ
          ((landauGaugeOf G Q')ᵀ *ᵥ (landauGaugeOf G Q' *ᵥ x)) +
            constrainedMinimizer (landauFormOf D G Q Q' a)⁻¹ Q *ᵥ (Q *ᵥ x)) = 0 :=
  gaugeFixed_projection (h.posDef_landauFormOf ha) h.injective_vecMul
    h.exists_gauge_landauGaugeOf x

end IsAveragedComplex

end LandauForm

end Matrix

/-! ### The Landau gauge of block means: the `k`-step straight-line average -/

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **CMP 95 (1.100) in the Landau gauge of block means** (`k` steps, `Q` the straight-line
average, `Q′` the block mean, `R = Matrix.landauProjectionOf ∂ Q′`):
`Q (Δ_v + a Q*Q)⁻¹ Q* ≤ Q 𝒜_a⁻¹ Q* ≤ a⁻¹`, `𝒜_a = ∂*∂ + ∂ R ∂* + a Q*Q`. -/
theorem lineLandau_bounds (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (a⁻¹ • (1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ) -
      LinearMap.toMatrix' (iterLineAverage L N k) *
        (Matrix.landauFormOf (curlMatrix ι (towerSize L N k))
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))
          (LinearMap.toMatrix' (iterLineAverage L N k))
          (LinearMap.toMatrix' (iterSiteAverage L N k)) a)⁻¹ *
        (LinearMap.toMatrix' (iterLineAverage L N k))ᵀ).PosSemidef ∧
    (Matrix.laplacianFormOf (curlMatrix ι (towerSize L N k))
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))
      (LinearMap.toMatrix' (iterLineAverage L N k)) a).PosDef ∧
    (LinearMap.toMatrix' (iterLineAverage L N k) *
        (Matrix.landauFormOf (curlMatrix ι (towerSize L N k))
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))
          (LinearMap.toMatrix' (iterLineAverage L N k))
          (LinearMap.toMatrix' (iterSiteAverage L N k)) a)⁻¹ *
        (LinearMap.toMatrix' (iterLineAverage L N k))ᵀ -
      LinearMap.toMatrix' (iterLineAverage L N k) *
        (Matrix.laplacianFormOf (curlMatrix ι (towerSize L N k))
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))
          (LinearMap.toMatrix' (iterLineAverage L N k)) a)⁻¹ *
        (LinearMap.toMatrix' (iterLineAverage L N k))ᵀ).PosSemidef :=
  (isAveragedComplex_iterLineAverage k).landau_bounds ha

/-- **The Landau projection of block means is Bałaban's `R(1)`** (CMP 99 (1985), 389, (3.25), at
`U = 1`, `k` steps): `Matrix.landauProjectionOf ∂ Q′_k = 1 - G′ Q′ᵀ (Q′ G′² Q′ᵀ)⁻¹ Q′ G′`,
`G′ = (Δ + a Q′ᵀ Q′)⁻¹`, `Q′` the block mean, for every `a > 0`. -/
theorem landauProjectionOf_iterSiteAverage_eq (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Matrix.landauProjectionOf
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)) =
      1 - ((LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))ᵀ *
            LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)) +
          a • ((LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ *
            LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)))⁻¹ *
          (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ *
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k) *
          ((LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))ᵀ *
            LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)) +
          a • ((LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ *
            LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)))⁻¹ *
          ((LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))ᵀ *
            LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)) +
          a • ((LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ *
            LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)))⁻¹ *
          (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ)⁻¹ *
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k) *
          ((LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))ᵀ *
            LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)) +
          a • ((LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ *
            LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)))⁻¹) :=
  Matrix.landauProjectionOf_eq_one_sub _ _ (isAveragedComplex_iterLineAverage k).eq_zero
    (injective_vecMul_toMatrix' (iterSiteAverage_surjective (ι := ι) k)) ha

end LatticeGauge.Abelian
