/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BasicEstimate
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLaplacianCost
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurlFormTrace
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceRegularity
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Frobenius

/-!
# CMP 99a (1.55) at the flat background from the corrected basic estimate

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), the extract `10.1007@BF01466594/sections` (not a scan),
C.md:145–163: the basic estimate (1.54) "on `Ω_j`" (C.md:145), "derived under the assumption (0.1)
for `U₀` and (1.41) for `U₁`" (C.md:147), gives with (1.40) (C.md:149: "the term on the left-hand
side and the first term on the right-hand side can be estimated by `α₀(L^jη)^{-3}η²`")
"`D*_{U₀}D_{U₀}A = J`" (C.md:153) and (1.55) (C.md:157),
"`|J| ≤ (2α₀ + 36dα₂(L^jη)²|∇A| + 50dα₂³ + 10dα₀α₂)(L^jη)^{-3}`".

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. WEAKER
THAN THE PRINT, said first: (1.55) (CMP 99a extract C.md:157) with `36 d L³` and `50 d L³` in the
place of `36 d` and `50 d`; a bond carries the scale of its base point, in the hypotheses and in the
conclusion (the print: a bond belongs to `Ω_j` when one of its end-points does, A.md:27); of (1.40)
only the bound (1.9) of `D*∂U₁` enters; `Ω₀` is the torus; unit spacing. WHERE THE `L³` COMES FROM:
(1.55) is the triangle inequality on (1.54) and (1.9) (C.md:149–157), and that step is the print's.
(1.54) on the bonds of `Ω_j` at the constants `36 d`, `50 d`, `10 d` does not follow from (1.41) on
the bonds of `Ω_j`: a plaquette of a bond of `Ω_j` can have a bond with no end-point in `Ω_j`
(A.md:27), and the bounds between (1.43) and (1.54) read the twist on all four bonds (C.md:73). The
carrier's (1.54) (`norm_plaquetteDivergence_twistField_sub_sub_le`) asks its bounds on the complete
stencil of the link, and a stencil site in the layer below carries one more factor `L`. NOT DECIDED:
(1.54) and (1.55) at the printed constants under (1.41) at every layer with `Ω₀` the torus; the
compiled negation of (1.54) (`not_forall_norm_plaquetteDivergence_twistField_sub_sub_le_of_meets`)
has nothing assumed off the links meeting the domain.

* `curlForm_mulVec_vec_apply`: `Δ₁ vec Z = vec (∂*∂ Z)` entry by entry (`Δ₁ = ½ Cᴴ C`).
* `norm_curlAdjointCurl_le_of_twistField_layer`: (1.55) in the operator norm of a C⋆-algebra
  (every compact Lie algebra in a matrix algebra), with `36 d L³`, `50 d L³`, and `α₀` in place
  of `2 α₀ + 10 d α₀ α₂` (flat background).
* `forall_norm_curlForm_vec_le_of_twistField`: (1.55) in the form of premise (i) of
  `exists_norm_le_card_mul_of_curlForm_eq_source_reset` for the vectorised field
  `A = vec Y`, `J = Δ₁ A`, at `α₂′ = L³ |m| α₂` (`|m|` from the entrywise gradient of that
  premise against the operator norm of (1.54)).

-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Vec

variable {n : ℕ} [NeZero n] {m : Type*} [Fintype m] [DecidableEq m]

/-- **The flat curl form of a vectorised matrix field is its curl-curl** (CMP 99a C.md:153,
"`D*_{U₀}D_{U₀}A = J`", at `U₀ = 1` and unit spacing; the extract): with
`vec Z((x, ν), (a, c)) = Z(x, ν)_{ac}` on the `1`-forms `BondOn univ` of the torus,
`(Δ₁ vec Z)((x, ν), (a, c)) = (∂*∂ Z)(x, ν)_{ac}`, `Δ₁ = ½ Cᴴ C` (`C` counts each plaquette with
both orientations) and `∂*∂ = curlAdjointCurl` at the flat background. -/
theorem curlForm_mulVec_vec_apply (Z : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ)
    (x : ι → ZMod n) (ν : ι) (a c : m) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _) *ᵥ
        fun b : BondOn (univ : Finset (ι → ZMod n)) (m × m) ↦
          Z ⟨b.1.1.1, b.1.1.2⟩ b.1.2.1 b.1.2.2) ⟨((x, ν), (a, c)), Or.inl (mem_univ _)⟩ =
      curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (Matrix m m ℂ)) 1 Z ⟨x, ν⟩ a c := by
  have hall : ∀ r : ((ι → ZMod n) × ι) × (m × m), r.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (ι → ZMod n)) := fun r ↦ Or.inl (mem_univ _)
  have hsub : ∀ (M : Matrix (((ι → ZMod n) × ι) × (m × m)) (((ι → ZMod n) × ι) × (m × m)) ℂ)
      (u : ((ι → ZMod n) × ι) × (m × m) → ℂ) (i : BondOn (univ : Finset (ι → ZMod n)) (m × m)),
      (M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _) *ᵥ
        fun b : BondOn (univ : Finset (ι → ZMod n)) (m × m) ↦ u b.1) i = (M *ᵥ u) i.1 := by
    intro M u i
    simp only [mulVec, dotProduct, submatrix_apply]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ ↦ rfl
  refine (hsub _ (fun r : ((ι → ZMod n) × ι) × (m × m) ↦ Z ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2)
    ⟨((x, ν), (a, c)), Or.inl (mem_univ _)⟩).trans ?_
  rw [smul_mulVec, ← mulVec_mulVec, Pi.smul_apply, conjTranspose_covariantCurlMatrix_mulVec]
  simp only [conjTranspose_covariantStep_one_mulVec, covariantCurlMatrix_one_mulVec_vec,
    curlAdjointCurl_eq, covariantSquareCurl_apply, Pi.one_apply, inv_one, unitaryConj_apply,
    OneMemClass.coe_one, star_one, one_mul, mul_one, one_pow, one_smul, Matrix.sum_apply,
    smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply]
  push_cast
  ring

end Vec

section Layer

variable {n : ℕ} [NeZero n]

/-- `b⁻¹ ≤ L a⁻¹` from `a ≤ L b` for positive `a`, `b`. -/
theorem inv_le_mul_inv_of_le_mul {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ L * b) :
    b⁻¹ ≤ L * a⁻¹ := by
  rw [le_mul_inv_iff₀ ha, inv_mul_le_iff₀ hb]
  linarith [mul_comm L b]

/-- **The layer scale of the stencil of a link** (the radius-`2` case of `local_layers_radius`):
for nested domains separated by `ϱ ≥ 4 L`, every site within distance `2` of `x` has scale at
least `ℓ(x) / L`. -/
theorem layerScale_le_mul_of_torusDist_le_two {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) {x y : ι → ZMod n} (hy : torusDist x y ≤ 2) :
    layerScale L k Ω x ≤ L * layerScale L k Ω y := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow : (1 : ℝ) ≤ (L : ℝ) ^ layer k Ω x := one_le_pow₀ hL1
  have hy' : torusDist x y ≤ 2 * (L : ℝ) ^ layer k Ω x := by linarith
  obtain ⟨h1, -, -⟩ := local_layers_radius hL hΩ hsep (r₀ := 2) (by norm_num) (by linarith) hy'
  exact (pow_le_mul_pow_sub_one hL1 _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 h1) (by positivity))

/-- The sites of the complete stencil of a link are within distance `2` of its site. -/
theorem torusDist_stencil_le_two (x : ι → ZMod n) (μ ν : ι) :
    torusDist x x ≤ 2 ∧ torusDist x (x + Pi.single μ 1) ≤ 2 ∧
      torusDist x (x + Pi.single ν 1) ≤ 2 ∧ torusDist x (x - Pi.single ν 1) ≤ 2 ∧
      torusDist x (x + Pi.single μ 1 - Pi.single ν 1) ≤ 2 := by
  have h1 (y : ι → ZMod n) (α : ι) : torusDist y (y + Pi.single α 1) ≤ 1 :=
    torusDist_add_single_le y α
  have h2 (y : ι → ZMod n) (α : ι) : torusDist y (y - Pi.single α 1) ≤ 1 := by
    have h := h1 (y - Pi.single α 1) α
    rw [sub_add_cancel, torusDist_comm] at h
    exact h
  refine ⟨by rw [torusDist_self]; norm_num, (h1 x μ).trans (by norm_num),
    (h1 x ν).trans (by norm_num), (h2 x ν).trans (by norm_num), ?_⟩
  have h3 := torusDist_triangle x (x + Pi.single μ 1) (x + Pi.single μ 1 - Pi.single ν 1)
  linarith [h1 x μ, h2 (x + Pi.single μ 1) ν]

variable (ι) in
/-- **CMP 99a (1.55) at the flat background, in the operator norm** (C.md:145–157, the extract;
at `U₀ = 1`, unit spacing, `Ω₀` the torus).
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. WEAKER
THAN THE PRINT, said first: (1.55) (CMP 99a extract C.md:157) with `36 d L³` and `50 d L³` in the
place of `36 d` and `50 d`; a bond carries the scale of its base point, in the hypotheses and in the
conclusion (the print: a bond belongs to `Ω_j` when one of its end-points does, A.md:27); of (1.40)
only the bound (1.9) of `D*∂U₁` enters; `Ω₀` is the torus; unit spacing. WHERE THE `L³` COMES FROM:
(1.55) is the triangle inequality on (1.54) and (1.9) (C.md:149–157), and that step is the print's.
(1.54) on the bonds of `Ω_j` at the constants `36 d`, `50 d`, `10 d` does not follow from (1.41) on
the bonds of `Ω_j`: a plaquette of a bond of `Ω_j` can have a bond with no end-point in `Ω_j`
(A.md:27), and the bounds between (1.43) and (1.54) read the twist on all four bonds (C.md:73). The
carrier's (1.54) (`norm_plaquetteDivergence_twistField_sub_sub_le`) asks its bounds on the complete
stencil of the link, and a stencil site in the layer below carries one more factor `L`. NOT DECIDED:
(1.54) and (1.55) at the printed constants under (1.41) at every layer with `Ω₀` the torus; the
compiled negation of (1.54) (`not_forall_norm_plaquetteDivergence_twistField_sub_sub_le_of_meets`)
has nothing assumed off the links meeting the domain.
STRONGER: `α₀` in place of `2 α₀ + 10 d α₀ α₂` (the background terms vanish at `U₀ = 1`), every
C⋆-algebra.
For nested domains separated by `ϱ ≥ 4 L` and a self-adjoint field `Y` (`U₁ = e^{iY}`,
`twistField 1 Y`) with `|D*∂U₁(l)| ≤ α₀ ℓ(l₋)^{-3}`, `|Y(l)| ≤ b ℓ(l₋)^{-1}` ((1.41) with
`α₂ = b`) and `|∇_μ Y(x, ν)| ≤ G ℓ(x)^{-2}` on every link,
`|∂*∂ Y(l)| ≤ (α₀ + d (36 L³ b G + 50 L³ b³)) ℓ(l₋)^{-3}`: (1.55) for `J = ∂*∂ Y` (C.md:153 at
`U₀ = 1`). A THEOREM: `norm_plaquetteDivergence_twistField_sub_sub_le` on the stencil set
`{x′ | ℓ(x) ≤ L ℓ(x′)}` with `r = L b ℓ(x)^{-1}`, `γ = L² G ℓ(x)^{-2}`, `ε = 0`. Witness of the
hypotheses: `Y = 0`, all constants `0`. -/
theorem norm_curlAdjointCurl_le_of_twistField_layer {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (A : Type*) [CStarAlgebra A]
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) {α₀ b G : ℝ} (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hD : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField 1 Y) l‖ ≤
        α₀ * (layerScale L k Ω l.site ^ 3)⁻¹)
    (hY : ∀ l : LatticeLink (ι → ZMod n) ι, ‖(Y l : A)‖ ≤ b * (layerScale L k Ω l.site)⁻¹)
    (hg : ∀ (x : ι → ZMod n) (ν μ : ι),
      ‖(Y ⟨x + Pi.single μ 1, ν⟩ : A) - Y ⟨x, ν⟩‖ ≤ G * (layerScale L k Ω x ^ 2)⁻¹)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary A) 1 (fun l ↦ (Y l : A)) l‖ ≤
      (α₀ + Fintype.card ι * (36 * (L : ℝ) ^ 3 * b * G + 50 * (L : ℝ) ^ 3 * b ^ 3)) *
        (layerScale L k Ω l.site ^ 3)⁻¹ := by
  have hpos (z : ι → ZMod n) : 0 < layerScale L k Ω z := layerScale_pos (by omega) z
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (layerScale L k Ω l.site)⁻¹ := ⟨_, rfl⟩
  -- the stencil set and the scale comparison on it
  have hΞ : ∀ ν, l.site ∈ {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} ∧
      l.site + (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) l.dir ∈
        {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} ∧
      l.site + (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) ν ∈
        {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} ∧
      l.site - (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) ν ∈
        {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} ∧
      l.site + (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) l.dir -
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) ν ∈
        {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} := by
    intro ν
    obtain ⟨d0, d1, d2, d3, d4⟩ := torusDist_stencil_le_two l.site l.dir ν
    exact ⟨layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d0,
      layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d1,
      layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d2,
      layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d3,
      layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d4⟩
  have hinv : ∀ z : ι → ZMod n, layerScale L k Ω l.site ≤ L * layerScale L k Ω z →
      (layerScale L k Ω z)⁻¹ ≤ L * t := fun z hz ↦ by
    rw [ht]
    exact inv_le_mul_inv_of_le_mul (hpos _) (hpos _) hz
  have hY' : ∀ l' : LatticeLink (ι → ZMod n) ι,
      l'.site ∈ {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} →
      ‖(Y l' : A)‖ ≤ b * (L * t) := fun l' hl' ↦
    (hY l').trans (mul_le_mul_of_nonneg_left (hinv _ hl') hb)
  have hg' : ∀ (ν : ι) (l' : LatticeLink (ι → ZMod n) ι),
      l'.site ∈ {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} →
      |(1 : ℝ)| * ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1
        (1 : LatticeLink (ι → ZMod n) ι → unitary A) (fun l ↦ (Y l : A)) ν l'‖ ≤
        G * (L * t) ^ 2 := by
    intro ν l' hl'
    rw [covariantGrad_one, latticeGrad_apply, abs_one, one_mul, inv_one, one_smul]
    have h1 := hg l'.site l'.dir ν
    have h2 : (layerScale L k Ω l'.site ^ 2)⁻¹ ≤ (L * t) ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_pos.2 (hpos _)).le (hinv _ hl') 2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hG)
  have key := norm_plaquetteDivergence_twistField_sub_sub_le
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 Y one_pos l hΞ le_rfl hY' hg'
    (fun p _ ↦ by simp [plaquetteHolonomy, squareHolonomy])
  have h0 : plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1
      (1 : LatticeLink (ι → ZMod n) ι → unitary A) l = 0 := by
    simp [plaquetteDivergence_apply, squareHolonomy]
  rw [h0, sub_zero] at key
  have hI : ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary A) 1 (fun l ↦ (Y l : A)) l‖ =
      ‖Complex.I • (((1 : ℝ) ^ 2) • curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary A) 1 (fun l ↦ (Y l : A)) l)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, one_pow, one_smul]
  have htri := norm_sub_le
    (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField 1 Y) l)
    (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField 1 Y) l -
      Complex.I • (((1 : ℝ) ^ 2) • curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary A) 1 (fun l ↦ (Y l : A)) l))
  rw [sub_sub_cancel] at htri
  have e1 : (1 : ℝ)⁻¹ * (Fintype.card ι * (36 * (b * (L * t)) * (G * (L * t) ^ 2) +
      50 * (b * (L * t)) ^ 3 + 10 * (b * (L * t)) * 0)) =
      Fintype.card ι * (36 * (L : ℝ) ^ 3 * b * G + 50 * (L : ℝ) ^ 3 * b ^ 3) *
        (layerScale L k Ω l.site ^ 3)⁻¹ := by
    rw [← inv_pow, ← ht]
    ring
  have key2 := key.trans_eq e1
  have hD' := hD l
  rw [hI]
  have hsplit : (α₀ + Fintype.card ι * (36 * (L : ℝ) ^ 3 * b * G + 50 * (L : ℝ) ^ 3 * b ^ 3)) *
      (layerScale L k Ω l.site ^ 3)⁻¹ = α₀ * (layerScale L k Ω l.site ^ 3)⁻¹ +
      Fintype.card ι * (36 * (L : ℝ) ^ 3 * b * G + 50 * (L : ℝ) ^ 3 * b ^ 3) *
        (layerScale L k Ω l.site ^ 3)⁻¹ := by ring
  rw [hsplit]
  exact htri.trans (add_le_add hD' key2)

/-- **The `L²` operator norm of a square matrix is at most `|m|` times a bound of its entries**:
`‖M‖² ≤ ∑ |M_ij|² ≤ |m|² g²` (`Matrix.sq_l2_opNorm_le_re_trace_star_mul_self`). -/
theorem l2_opNorm_le_card_mul_of_forall_norm_apply_le {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} {g : ℝ} (hg : 0 ≤ g) (h : ∀ i j, ‖M i j‖ ≤ g) :
    ‖M‖ ≤ Fintype.card m * g := by
  have h1 := Matrix.sq_l2_opNorm_le_re_trace_star_mul_self M
  rw [Matrix.re_trace_star_mul_self_eq_sum] at h1
  have h2 : ∑ j, ∑ i, ‖M i j‖ ^ 2 ≤ ∑ _j : m, ∑ _i : m, g ^ 2 :=
    sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h2
  have e : ((Fintype.card m : ℝ) * g) ^ 2 =
      (Fintype.card m : ℝ) * ((Fintype.card m : ℝ) * g ^ 2) := by ring
  have h3 : ‖M‖ ^ 2 ≤ ((Fintype.card m : ℝ) * g) ^ 2 := by
    rw [e]
    exact h1.trans h2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hg)).1 h3

variable (ι) in
/-- **CMP 99a (1.55) at the flat background, in the form of premise (i) of
`exists_norm_le_card_mul_of_curlForm_eq_source_reset`** (C.md:145–163, the extract; at `U₀ = 1`,
unit spacing, `Ω₀` the torus, `m × m` matrix fields vectorised entrywise).
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. WEAKER
THAN THE PRINT, said first: (1.55) (CMP 99a extract C.md:157) with `36 d L³` and `50 d L³` in the
place of `36 d` and `50 d`; a bond carries the scale of its base point, in the hypotheses and in the
conclusion (the print: a bond belongs to `Ω_j` when one of its end-points does, A.md:27); of (1.40)
only the bound (1.9) of `D*∂U₁` enters; `Ω₀` is the torus; unit spacing. WHERE THE `L³` COMES FROM:
(1.55) is the triangle inequality on (1.54) and (1.9) (C.md:149–157), and that step is the print's.
(1.54) on the bonds of `Ω_j` at the constants `36 d`, `50 d`, `10 d` does not follow from (1.41) on
the bonds of `Ω_j`: a plaquette of a bond of `Ω_j` can have a bond with no end-point in `Ω_j`
(A.md:27), and the bounds between (1.43) and (1.54) read the twist on all four bonds (C.md:73). The
carrier's (1.54) (`norm_plaquetteDivergence_twistField_sub_sub_le`) asks its bounds on the complete
stencil of the link, and a stencil site in the layer below carries one more factor `L`. NOT DECIDED:
(1.54) and (1.55) at the printed constants under (1.41) at every layer with `Ω₀` the torus; the
compiled negation of (1.54) (`not_forall_norm_plaquetteDivergence_twistField_sub_sub_le_of_meets`)
has nothing assumed off the links meeting the domain.
Also: the constant `α₂` of (1.55) enters as `α₂′ = L³ |m| α₂` (`|m|` from the entrywise gradient of
the premise against the operator norm of (1.54)). For nested domains separated by
`ϱ ≥ 4 L`, a self-adjoint `m × m` field `Y` with `|D*∂ e^{iY}(l)| ≤ α₀ ℓ(l₋)^{-3}` and
`|Y(l)| ≤ b ℓ(l₋)^{-1}`, the vectorised `A = vec Y` and `J = Δ₁ A` satisfy, for every `G ≥ 0`
with `|A(x + e_μ, ν, i) - A(x, ν, i)| ≤ G ℓ(x)^{-2}` entry by entry,
`|J(x, ν, i)| ≤ (2 α₀ + 36 d α₂′ G + 50 d α₂′³ + 10 d α₀ α₂′) ℓ(x)^{-3}`. A THEOREM
(`curlForm_mulVec_vec_apply`, `Matrix.norm_apply_le_l2_opNorm`). Witness of the hypotheses:
`Y = 0`, `A = 0`, `J = 0`, `α₀ = b = 0`. -/
theorem forall_norm_curlForm_vec_le_of_twistField {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) {m : Type*} [Fintype m] [DecidableEq m]
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ)) {α₀ b : ℝ} (hα₀ : 0 ≤ α₀)
    (hb : 0 ≤ b)
    (hD : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField 1 Y) l‖ ≤
        α₀ * (layerScale L k Ω l.site ^ 3)⁻¹)
    (hY : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖(Y l : Matrix m m ℂ)‖ ≤ b * (layerScale L k Ω l.site)⁻¹)
    (A J : BondOn (univ : Finset (ι → ZMod n)) (m × m) → ℂ)
    (hA : ∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix m m ℂ) c.1.2.1 c.1.2.2)
    (hJ : ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)) *ᵥ A = J) :
    ∀ G : ℝ, 0 ≤ G → (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
        A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ G * (layerScale L k Ω x ^ 2)⁻¹) →
      ∀ x ν i, ‖J ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (2 * α₀ + 36 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) * G +
          50 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 3 +
          10 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * b)) *
          (layerScale L k Ω x ^ 3)⁻¹ := by
  intro G hG hgrad x ν i
  obtain ⟨a, c⟩ := i
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hm : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hgop : ∀ (x' : ι → ZMod n) (ν' μ : ι),
      ‖(Y ⟨x' + Pi.single μ 1, ν'⟩ : Matrix m m ℂ) - Y ⟨x', ν'⟩‖ ≤
        (Fintype.card m * G) * (layerScale L k Ω x' ^ 2)⁻¹ := by
    intro x' ν' μ
    have hpos2 : 0 ≤ (layerScale L k Ω x' ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    rw [mul_assoc]
    refine l2_opNorm_le_card_mul_of_forall_norm_apply_le (mul_nonneg hG hpos2) fun i j ↦ ?_
    have h := hgrad x' ν' μ (i, j)
    rw [hA, hA] at h
    simpa only [Matrix.sub_apply] using h
  have key : ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (1 : LatticeLink (ι → ZMod n) ι → unitary (Matrix m m ℂ)) 1
      (fun l ↦ (Y l : Matrix m m ℂ)) ⟨x, ν⟩‖ ≤
      (α₀ + Fintype.card ι * (36 * (L : ℝ) ^ 3 * b * (Fintype.card m * G) +
        50 * (L : ℝ) ^ 3 * b ^ 3)) * (layerScale L k Ω x ^ 3)⁻¹ :=
    norm_curlAdjointCurl_le_of_twistField_layer ι hL hΩ hsep hϱ (Matrix m m ℂ) Y hb
      (mul_nonneg (Nat.cast_nonneg _) hG) hD hY hgop ⟨x, ν⟩
  have hJx : J ⟨((x, ν), (a, c)), Or.inl (mem_univ _)⟩ =
      curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (Matrix m m ℂ)) 1
        (fun l ↦ (Y l : Matrix m m ℂ)) ⟨x, ν⟩ a c := by
    have hAf : A = fun c ↦ (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix m m ℂ) c.1.2.1 c.1.2.2 := funext hA
    rw [← hJ, hAf]
    exact curlForm_mulVec_vec_apply (fun l ↦ (Y l : Matrix m m ℂ)) x ν a c
  have hcube : (L : ℝ) ^ 3 * b ^ 3 ≤ ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 3 := by
    have e : ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 3 =
        (L : ℝ) ^ 3 * b ^ 3 * ((L : ℝ) ^ 6 * (Fintype.card m : ℝ) ^ 3) := by ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 3) (pow_nonneg hb 3))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_pow₀ hm))
  have hpoly : α₀ + Fintype.card ι * (36 * (L : ℝ) ^ 3 * b * (Fintype.card m * G) +
        50 * (L : ℝ) ^ 3 * b ^ 3) ≤
      2 * α₀ + 36 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) * G +
        50 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 3 +
        10 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * b) := by
    have e : 2 * α₀ + 36 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) * G +
        50 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 3 +
        10 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * b) -
        (α₀ + Fintype.card ι * (36 * (L : ℝ) ^ 3 * b * (Fintype.card m * G) +
          50 * (L : ℝ) ^ 3 * b ^ 3)) =
        α₀ + 50 * (Fintype.card ι : ℝ) * (((L : ℝ) ^ 3 * Fintype.card m * b) ^ 3 -
          (L : ℝ) ^ 3 * b ^ 3) +
          10 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * b) := by ring
    have p1 : 0 ≤ 50 * (Fintype.card ι : ℝ) * (((L : ℝ) ^ 3 * Fintype.card m * b) ^ 3 -
        (L : ℝ) ^ 3 * b ^ 3) := mul_nonneg (by positivity) (sub_nonneg.2 hcube)
    have p2 : 0 ≤ 10 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * b) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hα₀)
        (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 3) (Nat.cast_nonneg _)) hb)
    linarith
  have hℓ : 0 ≤ (layerScale L k Ω x ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (layerScale_pos (by omega) x).le 3)
  rw [hJx]
  exact (Matrix.norm_apply_le_l2_opNorm _ a c).trans
    (key.trans (mul_le_mul_of_nonneg_right hpoly hℓ))

end Layer

end LatticeGauge.Multiscale
