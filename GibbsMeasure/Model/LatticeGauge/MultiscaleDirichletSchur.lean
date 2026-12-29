/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovariance
public import GibbsMeasure.Mathlib.Analysis.Matrix.PrincipalCovariance
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# Flat Dirichlet compression and the full operator upper bound

Research reconstruction rs58 (3.4), (6.1a). Zero extension preserves the flat
averaging energy; the proved Landau range transport gives the actual one-form
compression. The full upper constant is `8(d-1) + 4d + 2a/(1-L⁻²)`, independently
of colours, volume, depth and domains. REG-X still owes the omitted covariance
inverse decay and Schur endpoints, actual mixed finite-cover descent and rs60
(9.1). The full-output Schur identity and reciprocal omitted-covariance lower
bound below retain the periodic coercivity theorem's large-period restriction.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

/-- The finite torus curl has the incidence upper bound `8(d-1)` on its
half-energy, in any normed additive colour space. Periodic coincidences
are counted with their actual multiplicity. -/
theorem half_sum_norm_torusCurl_sq_le {E : Type*} [NormedAddCommGroup E]
    (A : ι → (ι → ZMod n) → E) :
    1 / 2 * (∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2) ≤
      8 * (Fintype.card ι - 1 : ℕ) * ∑ μ, ∑ x, ‖A μ x‖ ^ 2 := by
  have hstep (f : (ι → ZMod n) → E) (μ : ι) :
      ∑ x, ‖f (x + Pi.single μ 1) - f x‖ ^ 2 ≤ 4 * ∑ x, ‖f x‖ ^ 2 := by
    have hs : ∑ x, ‖f (x + Pi.single μ 1)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ (fun _ ↦ rfl)
    have h := sum_norm_sub_sq_le_two_mul_add univ (fun x ↦ f (x + Pi.single μ 1)) f
    rw [hs] at h
    linarith only [h]
  let B : ι → ℝ := fun μ ↦ ∑ x, ‖A μ x‖ ^ 2
  have hrow (μ ν : ι) : ∑ x, ‖torusCurl A μ ν x‖ ^ 2 ≤
      if μ = ν then 0 else 8 * (B ν + B μ) := by
    by_cases h : μ = ν
    · subst ν
      simp [torusCurl]
    · rw [ite_eq_right h]
      have hc := sum_norm_sub_sq_le_two_mul_add univ
        (fun x ↦ A ν (x + Pi.single μ 1) - A ν x)
        (fun x ↦ A μ (x + Pi.single ν 1) - A μ x)
      change ∑ x, ‖torusCurl A μ ν x‖ ^ 2 ≤ _ at hc
      have h1 := hstep (A ν) μ
      have h2 := hstep (A μ) ν
      dsimp only [B]
      linarith only [hc, h1, h2]
  have hcount (μ : ι) : ∑ ν : ι, (if μ = ν then 0 else B μ) =
      (Fintype.card ι - 1 : ℕ) * B μ := by
    have he : (fun ν ↦ if μ = ν then 0 else B μ) =
        (fun ν : ι ↦ if ν ≠ μ then B μ else 0) := by
      funext ν
      by_cases h : μ = ν <;> simp [h, eq_comm]
    rw [he, ← sum_filter]
    have hf : univ.filter (fun ν : ι ↦ ν ≠ μ) = univ.erase μ := by ext ν; simp
    rw [hf, sum_const, card_erase_of_mem (mem_univ μ), card_univ, nsmul_eq_mul]
  have hsum : (∑ μ, ∑ ν, if μ = ν then 0 else 8 * (B ν + B μ)) =
      16 * (Fintype.card ι - 1 : ℕ) * ∑ μ, B μ := by
    have he (μ ν : ι) : (if μ = ν then 0 else 8 * (B ν + B μ)) =
        8 * (if ν = μ then 0 else B ν) + 8 * (if μ = ν then 0 else B μ) := by
      by_cases h : μ = ν <;> simp [h, eq_comm, mul_add]
    simp only [he, sum_add_distrib, ← mul_sum]
    rw [sum_comm (f := fun μ ν ↦ if ν = μ then 0 else B ν)]
    simp only [hcount, ← mul_sum]
    ring
  have h : (∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2) ≤
      ∑ μ, ∑ ν, if μ = ν then 0 else 8 * (B ν + B μ) :=
    sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hrow μ ν
  rw [hsum] at h
  change 1 / 2 * _ ≤ 8 * (Fintype.card ι - 1 : ℕ) * ∑ μ, B μ
  linarith only [h]

/-- Flat covariant curl in the native complex coordinates, with the exact
incidence constant and no colour, volume or depth factor. -/
theorem half_sum_norm_covariantCurlMatrix_one_mulVec_sq_le
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *ᵥ v) p‖ ^ 2 ≤
      8 * (Fintype.card ι - 1 : ℕ) * ∑ b, ‖v b‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_norm_plaquette_sq, sum_norm_sq_eq_sum_norm_link_sq]
  simp only [euclideanField_covariantCurlMatrix_one_mulVec]
  exact half_sum_norm_torusCurl_sq_le _

/-- The flat scalar gradient has squared norm at most `4d`. -/
theorem sum_norm_torusDiffMatrix_one_mulVec_sq_le
    (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, ‖(torusDiffMatrix
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *ᵥ v) b‖ ^ 2 ≤
      4 * Fintype.card ι * ∑ x, ‖v x‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_norm_link_sq, sum_norm_sq_eq_sum_norm_euclideanField_sq]
  simp only [euclideanField_torusDiffMatrix_one_mulVec]
  have hstep (μ : ι) :
      ∑ x, ‖euclideanField v (x + Pi.single μ 1) - euclideanField v x‖ ^ 2 ≤
        4 * ∑ x, ‖euclideanField v x‖ ^ 2 := by
    have hs : ∑ x, ‖euclideanField v (x + Pi.single μ 1)‖ ^ 2 =
        ∑ x, ‖euclideanField v x‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ (fun _ ↦ rfl)
    have h := sum_norm_sub_sq_le_two_mul_add univ
      (fun x ↦ euclideanField v (x + Pi.single μ 1)) (euclideanField v)
    rw [hs] at h
    linarith only [h]
  calc
    _ ≤ ∑ μ : ι, 4 * ∑ x, ‖euclideanField v x‖ ^ 2 := sum_le_sum fun μ _ ↦ hstep μ
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Duality gives the same `4d` bound for the flat covariant divergence. -/
theorem sum_norm_conjTranspose_torusDiffMatrix_one_mulVec_sq_le
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ x, ‖((torusDiffMatrix
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *ᵥ v) x‖ ^ 2 ≤
      4 * Fintype.card ι * ∑ b, ‖v b‖ ^ 2 := by
  simpa only [one_mul, div_one] using
    (Matrix.sum_norm_conjTranspose_mulVec_sq_div_le
      (A := torusDiffMatrix (κ := κ) 1) (w₁ := fun _ ↦ 1) (w₂ := fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (by positivity)
      (fun ζ ↦ by simpa only [one_mul] using sum_norm_torusDiffMatrix_one_mulVec_sq_le ζ) v)

/-- Research reconstruction rs58 (6.1a), with its full upper constant.
The actual flat cell-average Landau projection is used. The bond rows
are the native flat line sums, identified with the flat corrected derivative
by `toMatrix_towerBlockSumAverage_one_mulVec_levelBond`. -/
theorem re_star_dotProduct_multiscaleOneFormOperator_one_le (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    {a : ℝ} (ha : 0 ≤ a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    RCLike.re (star (fun i : BondOn univ κ ↦ v i.1) ⬝ᵥ
        (multiscaleOneFormOperator univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix univ o L k Ω 1) a *ᵥ fun i ↦ v i.1)) ≤
      (8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
        2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)) * ∑ b, ‖v b‖ ^ 2 := by
  let Q' := layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
  have h := re_star_dotProduct_multiscaleOneFormOperator_univ_le 1 Q'
    (levelLineSumMatrix univ o L k Ω 1) a v
  rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq] at h
  have hc := half_sum_norm_covariantCurlMatrix_one_mulVec_sq_le v
  have hD := sum_norm_conjTranspose_torusDiffMatrix_one_mulVec_sq_le v
  have hQ := lineAverageEnergy_le_div_one_sub_inv_sq hL hgeom univ o 1 ha v
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
  have hpos : 0 ≤ a / (1 - ((L : ℝ) ^ 2)⁻¹) * ∑ b, ‖v b‖ ^ 2 :=
    mul_nonneg (div_nonneg ha hden.le) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine (h.trans (add_le_add (add_le_add hc hD) hQ)).trans ?_
  calc
    _ ≤ _ + a / (1 - ((L : ℝ) ^ 2)⁻¹) * ∑ b, ‖v b‖ ^ 2 :=
      le_add_of_nonneg_right hpos
    _ = _ := by ring

open scoped MatrixOrder in
/-- Research reconstruction rs58 (6.1a) in the native matrix order, for the
flat cell-average Landau projection and the identified corrected flat rows. -/
theorem multiscaleOneFormOperator_one_le_smul_one (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) {a : ℝ} (ha : 0 ≤ a) :
    multiscaleOneFormOperator (κ := κ) univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
        (levelLineSumMatrix univ o L k Ω 1) a ≤
      (((8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
        2 * a / (1 - ((L : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) • 1) := by
  let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
    2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
  let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
    (levelLineSumMatrix univ o L k Ω 1) a
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK : K.PosSemidef := posSemidef_multiscaleOneFormOperator univ 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) ha
  have hHerm : ((C : ℂ) • (1 : Matrix (BondOn univ κ) (BondOn univ κ) ℂ) - K).IsHermitian :=
    ((PosSemidef.one.smul (Complex.zero_le_real.2 hC)).isHermitian).sub hK.isHermitian
  apply Matrix.le_iff.2
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ (((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val, (fun b ↦ ⟨b, Or.inl (mem_univ _)⟩), (fun _ ↦ rfl), (fun _ ↦ rfl)⟩
  let w := v ∘ e.symm
  have hw : (fun i : BondOn univ κ ↦ w i.1) = v := by funext i; rfl
  have hs : (∑ b, ‖w b‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 :=
    (Fintype.sum_equiv e (fun i ↦ ‖v i‖ ^ 2) (fun b ↦ ‖w b‖ ^ 2)
      (fun _ ↦ rfl)).symm
  have hu := re_star_dotProduct_multiscaleOneFormOperator_one_le hL hgeom o ha w
  rw [hw, hs] at hu
  apply Complex.nonneg_iff.2
  refine ⟨?_, (hHerm.im_star_dotProduct_mulVec_self v).symm⟩
  change 0 ≤ RCLike.re (star v ⬝ᵥ (((C : ℂ) • 1 - K) *ᵥ v))
  simp only [sub_mulVec, dotProduct_sub, map_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]
  rw [star_dotProduct_self_eq]
  change 0 ≤ ((C : ℂ) * ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ)).re -
    RCLike.re (star v ⬝ᵥ (K *ᵥ v))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact sub_nonneg.2 hu

omit [DecidableEq κ] in
/-- Zero extension changes no flat averaging energy. Every removed row has
level zero and reads an omitted fine bond; every positive-level row is retained. -/
theorem lineAverageEnergy_one_eq_univ_of_support
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x μ, x ∉ S → x + Pi.single μ 1 ∉ S → euclideanField v (x, μ) = 0) :
    lineAverageEnergy S o L k Ω 1 a v = lineAverageEnergy univ o L k Ω 1 a v := by
  classical
  unfold lineAverageEnergy
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun μ _ ↦ ?_
  have hpromote : IsLevelBond S L k Ω j y μ → IsLevelBond univ L k Ω j y μ :=
    fun hb ↦ ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, Or.inl (mem_univ _)⟩
  by_cases hT : IsLevelBond univ L k Ω j y μ
  · rw [ite_eq_left hT]
    by_cases hA : IsLevelBond S L k Ω j y μ
    · rw [ite_eq_left hA]
    · rw [ite_eq_right hA]
      have hj : j = 0 := by
        by_contra hj
        exact hA ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
          IsLevelBond.meets_of_pos hgeom hS (Nat.pos_of_ne_zero hj) hT⟩
      have hends : y ∉ S ∧ y + Pi.single μ 1 ∉ S := by
        have hn : ¬ (y ∈ S ∨ y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) ∈ S) :=
          fun hh ↦ hA ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hh⟩
        simpa only [hj, pow_zero, one_smul, not_or] using hn
      rw [hj, levelLineSum_one_zero, hv y μ hends.1 hends.2, norm_zero, zero_pow two_ne_zero,
        mul_zero]
  · rw [ite_eq_right hT, ite_eq_right (fun hA ↦ hT (hpromote hA))]

/-- Research reconstruction rs58 (3.4): the actual flat native Dirichlet
operator is the principal compression of its periodic operator. The original
outer separation is used only for the proved Landau range transport. -/
theorem multiscaleOneFormOperator_one_eq_restrict_univ [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (o : List ι) {a : ℝ} (ha : 0 < a) :
    multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
        (levelLineSumMatrix S o L k Ω 1) a =
      (multiscaleOneFormOperator univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
        (levelLineSumMatrix univ o L k Ω 1) a).submatrix
          (fun b : BondOn S κ ↦ (⟨b.1, Or.inl (mem_univ _)⟩ : BondOn univ κ))
          (fun b : BondOn S κ ↦ (⟨b.1, Or.inl (mem_univ _)⟩ : BondOn univ κ)) := by
  let M (T : Finset (ι → ZMod n)) :=
    (levelLineSumMatrix T o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
        diagonal (fun b : LevelBond T L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
        levelLineSumMatrix T o L k Ω 1
  have hMpos (T : Finset (ι → ZMod n)) : (M T).PosSemidef := by
    have hd : (diagonal fun b : LevelBond T L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)).PosSemidef :=
      posSemidef_diagonal_iff.2 fun b ↦ Complex.zero_le_real.2
        (by unfold levelBondWeight; exact div_nonneg ha.le (by positivity))
    exact hd.conjTranspose_mul_mul_same (levelLineSumMatrix T o L k Ω 1)
  have hMform (T : Finset (ι → ZMod n)) (w : ((ι → ZMod n) × ι) × κ → ℂ) :
      RCLike.re (star w ⬝ᵥ (M T *ᵥ w)) = lineAverageEnergy T o L k Ω 1 a w := by
    rw [← sum_mul_norm_levelLineSumMatrix_mulVec_sq T o L k Ω 1 a w]
    dsimp only [M]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum, RCLike.star_def]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow]
    change (((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ) *
      ((‖(levelLineSumMatrix T o L k Ω 1 *ᵥ w) b‖ ^ 2 : ℝ) : ℂ)).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hMeq : (M S).submatrix (Subtype.val : BondOn S κ → _)
        (Subtype.val : BondOn S κ → _) =
      (M univ).submatrix (Subtype.val : BondOn S κ → _)
        (Subtype.val : BondOn S κ → _) := by
    have hMS := (hMpos S).isHermitian.submatrix (Subtype.val : BondOn S κ → _)
    have hMT := (hMpos univ).isHermitian.submatrix (Subtype.val : BondOn S κ → _)
    apply IsHermitian.ext_of_dotProduct_mulVec hMS hMT
    intro v
    apply Complex.ext
    · rw [star_dotProduct_submatrix_mulVec Subtype.val_injective,
        star_dotProduct_submatrix_mulVec Subtype.val_injective]
      let w := Function.extend (Subtype.val : BondOn S κ → _) v 0
      change RCLike.re (star w ⬝ᵥ (M S *ᵥ w)) = RCLike.re (star w ⬝ᵥ (M univ *ᵥ w))
      rw [hMform, hMform]
      apply lineAverageEnergy_one_eq_univ_of_support hgeom hS o a
      intro x μ hx ht
      ext i
      exact Function.extend_apply' _ _ _ (by
        rintro ⟨z, hz⟩
        have hm := z.2
        rw [hz] at hm
        exact hm.elim hx ht)
    · exact (hMS.im_star_dotProduct_mulVec_self v).trans
        (hMT.im_star_dotProduct_mulVec_self v).symm
  unfold multiscaleOneFormOperator
  rw [torusDiffMatrix_mul_multiscaleLandauProjection_one_eq hgeom hS hsep o ha]
  simp only [submatrix_add]
  exact congrArg (fun Z ↦ _ + Z) hMeq

/-- The actual flat cell-average one-form operator is positive definite
under the periodic coercivity theorem's geometry hypotheses. The threshold
precedes the period, depth and domains; finite-cover removal of the period
restriction remains part of REG-X. -/
theorem exists_posDef_multiscaleOneFormOperator_layerCellSumMatrix_one
    [Nonempty ι] [Nonempty κ] (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ : ℝ, ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      (multiscaleOneFormOperator (κ := κ) univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
        (levelLineSumMatrix univ o L k Ω 1) a).PosDef := by
  classical
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain ⟨K, ϱ₀, hK, H⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι κ hL ha
  refine ⟨ϱ₀, fun n _ k Ω o hgeom ho ho' hsep ↦ ?_⟩
  have hγ : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hB := isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ univ
  exact posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hK
    (H n k Ω o hgeom ho ho' ϱ₀ le_rfl hsep) hγ hQ
      (isUnit_cornerGreenSq_layerCellSumMatrix univ hB) (fun _ ↦ Iff.rfl)

open scoped Classical in
/-- Flat native Schur identity and the reciprocal lower bound on the actual
omitted covariance. The separation threshold precedes the period and domains.
Every volume allowed by the geometry is included. This lemma supplies the
algebraic step of research reconstruction rs58 (6.1d); REG-X still owes the
complete Dirichlet decay endpoints and the nonflat source identification. -/
theorem exists_multiscaleOneFormOperator_one_dirichlet_schur [Nonempty ι] [Nonempty κ]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ : ℝ, ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let T := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let F := T⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ)
        (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ)
      let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
        2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
      (∀ x : {x // x ∉ Set.range e}, layerScale L k Ω x.1.1.1.1 = 1) ∧
      F.PosDef ∧
      (∀ f : {x // x ∉ Set.range e} → ℂ,
        C⁻¹ * ∑ i, ‖f i‖ ^ 2 ≤ RCLike.re (star f ⬝ᵥ (F *ᵥ f))) ∧
      (fun x y ↦ Function.extend e (fun z ↦
        (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix S o L k Ω 1) a)⁻¹ z y) 0 x) =
        T⁻¹.submatrix id e -
          T⁻¹.submatrix id (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ) * F⁻¹ *
            T⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ) e := by
  classical
  obtain ⟨ϱ₀, H⟩ :=
    exists_posDef_multiscaleOneFormOperator_layerCellSumMatrix_one (ι := ι) (κ := κ)
      (L := L) (by omega) ha
  refine ⟨ϱ₀, fun n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  let T := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
  have he : Function.Injective e := by
    intro b c h
    apply Subtype.ext
    exact congrArg (fun z : BondOn univ κ ↦ z.1) h
  have hT : T.PosDef := H n k Ω o hgeom ho ho' hsep
  let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
    2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
  have hC : 0 < C := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos))) (by positivity)
  have hupper (v : BondOn univ κ → ℂ) :
      RCLike.re (star v ⬝ᵥ (T *ᵥ v)) ≤ C * RCLike.re (star v ⬝ᵥ v) := by
    have h := re_star_dotProduct_multiscaleOneFormOperator_one_le hL hgeom o ha.le
      (fun b ↦ v ⟨b, Or.inl (mem_univ _)⟩)
    let r : BondOn univ κ ≃ (((ι → ZMod n) × ι) × κ) :=
      { toFun := Subtype.val
        invFun := fun b ↦ ⟨b, Or.inl (mem_univ _)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hs : (∑ b, ‖v ⟨b, Or.inl (mem_univ _)⟩‖ ^ 2) =
        ∑ b : BondOn univ κ, ‖v b‖ ^ 2 :=
      (Fintype.sum_equiv r _ _ (fun _ ↦ rfl)).symm
    rw [re_star_dotProduct_self]
    change RCLike.re (star v ⬝ᵥ (T *ᵥ v)) ≤ C *
      ∑ b, ‖v ⟨b, Or.inl (mem_univ _)⟩‖ ^ 2 at h
    rw [hs] at h
    exact h
  refine ⟨?_, hT.inv.submatrix Subtype.val_injective, ?_, ?_⟩
  · intro x
    have hxS : x.1.1.1.1 ∉ S := by
      intro hx
      exact x.2 ⟨⟨x.1.1, Or.inl hx⟩, Subtype.ext rfl⟩
    have hl : layer k Ω x.1.1.1.1 = 0 := by
      by_contra hl
      exact hxS (hS (mem_of_le_layer hgeom.nested (by omega) (by omega)))
    simp only [layerScale, hl, pow_zero]
  · intro f
    exact inv_mul_sum_norm_sq_le_re_inv_submatrix_mulVec hT hC hupper _
      Subtype.val_injective f
  · have hcomp : multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
        (levelLineSumMatrix S o L k Ω 1) a = T.submatrix e e :=
      multiscaleOneFormOperator_one_eq_restrict_univ hgeom hS houter o ha
    rw [hcomp]
    change (fun x y ↦ Function.extend e (fun z ↦ (T.submatrix e e)⁻¹ z y) 0 x) =
      T⁻¹.submatrix id e -
        T⁻¹.submatrix id (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ) *
          (T⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ)
            (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ))⁻¹ *
              T⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ) e
    clear_value T e
    exact extend_inv_submatrix_eq_sub
      (ι := BondOn (univ : Finset (ι → ZMod n)) κ) (κ := BondOn S κ) (R := ℂ)
      (K := T) e (dec := Classical.decPred _)
      he hT.isUnit
      (hT.inv.submatrix
        (e := (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ))
        Subtype.val_injective).isUnit


end LatticeGauge.Multiscale
