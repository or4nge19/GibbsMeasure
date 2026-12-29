/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizerGauge

/-!
# The gauge clause of the print's `H` at a background on a domain with Dirichlet conditions

T. Bałaban, CMP 99 (1985), 389, p. 420: with `G⁻¹ = Δ_π + D R D* + Q* a Q` (3.122), "RD*GQ* = 0,
hence QGDR = 0" (3.124), proved in the print by the Gaussian integral (3.125) from the facts that
`QA` is gauge invariant under the gauge transformations with `Q′λ = 0` ((3.115), p. 418, and its
sentence on p. 420) and that `⟨A, Δ_π A⟩` is invariant under `λ ∈ N(Q′)` (p. 419, (3.118)–(3.119));
with `H B = G Q* (Q G Q*)⁻¹ B` (3.126) it gives the second clause of CMP 102 (1985), 277, (45),
p. 285, `R D* H B = 0`. Here at the carrier's objects on the `1`-forms of a domain `S` with
Dirichlet conditions on `Sᶜ`, at EVERY background `U`: `D` the covariant differences
`torusDiffMatrix U` read on the `1`-forms of `S` (the links with an end point in `S`) and the
fields of `S`, `R = multiscaleLandauProjection S L k Ω U Q′ a` (CMP 99 (3.21)–(3.25), p. 394),
any constraint `Q` and any Hermitian weight `W` on its rows, and the print's `Δ_π` a Hermitian
matrix `Δπ` on the `1`-forms of `S`.

* `conjTranspose_mul_torusDiffMatrix_submatrix_bondOn_eq_laplacianOn`: `D* D = Δ_U` on the
  fields of `S` (the links without an end point in `S` do not see them);
* `exists_averageOn_mulVec_eq_zero_and_landau_torusDiff_mulVec_eq`: every value of `R D*` is the
  value at a gauge direction `D λ`, `Q′ λ = 0` (the range of `R` is `Δ_U N(Q′)`,
  `multiscaleLandauProjection_mulVec_eq_self_iff`);
* `landau_mul_torusDiff_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero` (REDUCTION, the
  premises named first: (3.115) on `N(Q′)` and the invariance of `Δ_π` on `D N(Q′)`): (3.124) in
  both forms and the second clause of (45) for `H = G Q* (Q G Q*)⁻¹`.

NOT HERE, said first: (3.115) and the invariance of `Δ_π` for the carrier's averages and for an
operator `Δ_π` built from the background (premises); the bound (46).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.21)–(3.25), p. 394, (3.115)–(3.126), pp. 418–420.
* T. Bałaban, *Variational problem and background fields for lattice gauge theories*, Comm.
  Math. Phys. 102 (1985), 277–309, (45), p. 285.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The covariant Laplacian with Dirichlet conditions is `D* D` with `D` read on the `1`-forms
of the domain** (T. Bałaban, CMP 99 (1985), 389, (3.23), p. 394, on the fields of `Ω₀ = S` with
Dirichlet conditions): for `D` the covariant differences `torusDiffMatrix U` on the rows of the
links with an end point in `S` (`BondOn S κ`) and the columns of the fields of `S`,
`D* D = laplacianOn S U`, at every background: a link without an end point in `S` does not read
the fields of `S` (`torusDiffMatrix_apply_eq_zero`). -/
theorem conjTranspose_mul_torusDiffMatrix_submatrix_bondOn_eq_laplacianOn
    (S : Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
      (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) =
      laplacianOn S U := by
  ext x y
  have h0 : ∑ b : {b : ((ι → ZMod n) × ι) × κ // ¬(b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S)},
      (torusDiffMatrix U)ᴴ x.1 b.1 * torusDiffMatrix U b.1 y.1 = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      obtain ⟨h₀, h₁⟩ := not_or.1 b.2
      rw [conjTranspose_apply, torusDiffMatrix_apply_eq_zero U (fun h ↦ h₀ (h ▸ x.2))
        (fun h ↦ h₁ (h ▸ x.2)), star_zero, zero_mul]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S)
    (fun b ↦ (torusDiffMatrix U)ᴴ x.1 b * torusDiffMatrix U b y.1)
  rw [h0, add_zero] at hsplit
  exact hsplit

/-- **Every value of the gauge condition is attained at a gauge direction** (T. Bałaban, CMP 99
(1985), 389, (3.21)–(3.25), p. 394, and p. 419: "RD*(A − Dλ) = RD*A − RΔλ = RD*A − Δλ"; on the
fields of `Ω₀ = S` with Dirichlet conditions): on a multiscale geometry, for an averaging `Q′` of
the cells, a union of cells `S`, the units `G′` and `Q′ G′² Q′*`, at every background `U`, for `D`
the covariant differences on the `1`-forms of `S` and `R` the Landau projection: for every
`1`-form `x` there is a gauge function `λ` with `Q′ λ = 0` and `R D* D λ = R D* x` (`R D* x` is
in the range `Δ_U N(Q′)` of `R`, `multiscaleLandauProjection_mulVec_eq_self_iff`, and
`D* D = Δ_U`). -/
theorem exists_averageOn_mulVec_eq_zero_and_landau_torusDiff_mulVec_eq
    (hgeom : IsMultiscaleGeometry L k Ω) {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q' b y ≠ 0 → layerCorner L k Ω y.1 = b.1) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {a : ℝ}
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q' a)) (x : BondOn S κ → ℂ) :
    ∃ l, averageOn S L k Ω Q' *ᵥ l = 0 ∧
      multiscaleLandauProjection S L k Ω U Q' a *ᵥ
          (((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *ᵥ
          ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l)) =
        multiscaleLandauProjection S L k Ω U Q' a *ᵥ
          (((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *ᵥ x) := by
  have hRR := (isStarProjection_multiscaleLandauProjection' S U Q' a (L := L) (k := k)
    (Ω := Ω)).isIdempotentElem.eq
  have hf : multiscaleLandauProjection S L k Ω U Q' a *ᵥ (multiscaleLandauProjection S L k Ω U Q' a
      *ᵥ (((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *ᵥ x)) =
      multiscaleLandauProjection S L k Ω U Q' a *ᵥ
        (((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *ᵥ x) := by
    rw [mulVec_mulVec, hRR]
  obtain ⟨l, hl, hΔl⟩ := (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S hS hB hK
    _).1 hf
  refine ⟨l, hl, ?_⟩
  rw [mulVec_mulVec l, conjTranspose_mul_torusDiffMatrix_submatrix_bondOn_eq_laplacianOn, hΔl,
    hf]

/-- REDUCTION, THE PREMISES NAMED FIRST: `h3115`, the print's (3.115) on `N(Q′)` (T. Bałaban,
CMP 99 (1985), 389, p. 420: "QA is gauge invariant with respect to gauge transformations
satisfying this condition", `Q′λ = 0`), here `Q D λ = 0` for every `λ` with `Q′ λ = 0`; and `hπ`,
the invariance of `⟨A, Δ_π A⟩` under `λ ∈ N(Q′)` (p. 419), here `Δπ D λ = 0` for the same `λ`.
THE PRINT'S SETTING: the operators on `Ω₀ = S` with Dirichlet conditions on `Sᶜ` (p. 417). The
operator `Δπ` and the constraint `Q` are binders; the background `U` is any; the averaging `Q′`
reads each cell only on its sites, `S` is a union of cells, `G′` and `Q′ G′² Q′*` are units (the
inverses the print uses). WEAKER THAN THE PRINT: the two premises are not shown for the carrier's
averages nor for an operator `Δ_π` built from the background; the print's Gaussian integral
(3.125) is replaced by linear algebra.

**CMP 99 (3.124) and the second clause of CMP 102 (45) at a background**: with
`G⁻¹ = Δπ + D R D* + Q* W Q` (the print's (3.122), `W` Hermitian), `D` the covariant differences on
the `1`-forms of `S`, `R` the Landau projection: `R D* G Q* = 0` and `Q G D R = 0` ("RD*GQ* = 0,
hence QGDR = 0", (3.124), p. 420), and `R D* H = 0` for `H = G Q* (Q G Q*)⁻¹` ((3.126); CMP 102
(45), p. 285, "RD*HB = 0"): the propagator of a gauge-fixed form stays in the gauge
(`Matrix.mul_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero`) with the gauge directions
`D λ` of `exists_averageOn_mulVec_eq_zero_and_landau_torusDiff_mulVec_eq`. -/
theorem landau_mul_torusDiff_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero
    (hgeom : IsMultiscaleGeometry L k Ω) {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q' b y ≠ 0 → layerCorner L k Ω y.1 = b.1) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {a : ℝ}
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q' a))
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {Q : Matrix ρ (BondOn S κ) ℂ} {W : Matrix ρ ρ ℂ}
    (hW : Wᴴ = W) {Δπ : Matrix (BondOn S κ) (BondOn S κ) ℂ} (hΔπ : Δπᴴ = Δπ)
    {D : Matrix (BondOn S κ) {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ}
    (hD : D = (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))
    {R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ}
    (hR : R = multiscaleLandauProjection S L k Ω U Q' a)
    (h3115 : ∀ l, averageOn S L k Ω Q' *ᵥ l = 0 → Q *ᵥ (D *ᵥ l) = 0)
    (hπ : ∀ l, averageOn S L k Ω Q' *ᵥ l = 0 → Δπ *ᵥ (D *ᵥ l) = 0) :
    R * Dᴴ * (Δπ + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ * Qᴴ = 0 ∧
      Q * (Δπ + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ * D * R = 0 ∧
      R * Dᴴ * Matrix.constrainedMinimizer (Δπ + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ Q = 0 := by
  have hP := isStarProjection_multiscaleLandauProjection' S U Q' a (L := L) (k := k) (Ω := Ω)
  rw [← hR] at hP
  have hRh : Rᴴ = R := hP.isSelfAdjoint
  have hRR : R * R = R := hP.isIdempotentElem.eq
  have hdir : ∀ x, ∃ v, Δπ *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ R *ᵥ (Dᴴ *ᵥ v) = R *ᵥ (Dᴴ *ᵥ x) := by
    intro x
    obtain ⟨l, hl, hRl⟩ :=
      exists_averageOn_mulVec_eq_zero_and_landau_torusDiff_mulVec_eq hgeom hsupp hS hB hK x
    rw [← hD, ← hR] at hRl
    exact ⟨D *ᵥ l, hπ l hl, h3115 l hl, hRl⟩
  have h1 := Matrix.mul_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero (W := W) hΔπ
    hRh hRR hdir
  have hM : (Δπ + D * R * Dᴴ + Qᴴ * W * Q)ᴴ = Δπ + D * R * Dᴴ + Qᴴ * W * Q := by
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, hΔπ, hRh, hW,
      Matrix.mul_assoc]
  have h2 := congrArg conjTranspose h1
  rw [conjTranspose_zero, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hM, conjTranspose_conjTranspose,
    hRh] at h2
  refine ⟨h1, ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc]
    exact h2
  · rw [Matrix.constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
      Matrix.zero_mul]

end LatticeGauge.Multiscale
