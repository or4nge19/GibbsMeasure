/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapSeparated

/-!
# P6 in functional form: `𝔇*(A′) H*` paired with a family of continuous linear maps

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (90) (D.md:107–110): the second line `𝔇*(A′) H* F` of (90),
tested on `δ_l u`, is `Σ_{l′} F(l′) (H D′(A′) δ_l u)(l′)`. P6
(`exists_norm_sum_mul_towerFlatVariationalH_fderiv_le`) bounds it for an `A`-valued field `F`
acting by multiplication. Here the field is a family `φ` of continuous linear maps
`φ l′ : A →L[ℂ] E` into ANY normed complex space `E`, of size `(-3)`:
`‖φ l′‖ ≤ M ℓ(l′)⁻³`. For `E = ℂ` this is a field of functionals (the derivative of a scalar
functional, link by link), and the bound carries no trace of a matrix: it is the form in which
(98) has no factor `n` (`TowerActionDerivativeBoundFunctional`). For `E = A` and `φ l′` the left
multiplication by `F(l′)` it gives P6 back (`‖φ l′‖ ≤ ‖F(l′)‖`). The constants are those of P6
and are chosen BEFORE `E` and `φ`.

The proof is the one of `norm_sum_mul_matrix_towerFlatVariationalH_le_of_mul`: that proof uses the
field only through `‖X(l′) v‖ ≤ ‖X(l′)‖ ‖v‖` and the product hypothesis, and
`‖φ l′ v‖ ≤ ‖φ l′‖ ‖v‖` is the operator-norm bound.

* `norm_sum_clm_matrix_towerFlatVariationalH_le`: the pairing of `φ` with `Δ H w` under the
  product hypothesis (a GENERALISATION of `norm_sum_mul_matrix_towerFlatVariationalH_le_of_mul`,
  same conclusion);
* `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le` (**P6 in functional form**), with the
  witness `…_separated` on a domain sequence with a non-vacuous separation.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

universe uE

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

section Tower

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The pairing of a family of continuous linear maps with `Δ H w`** (CMP 102b (87)–(90), the
transpose of the composite `Δ H`; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): for `φ l′ : A →L[ℂ] E` (any normed complex space `E`) with
`‖φ l′‖ ‖(Δ H)((x, ν), c)‖ ≤ M B₁ ℓ(x)⁻³ m_c^{-d} e^{-δ₁ D(x̄, c₋)} m_c⁻¹` (`hφΔ`), the
conclusion of `norm_sum_mul_matrix_towerFlatVariationalH_le_of_mul` holds for
`‖Σ_{l′} φ l′ ((Δ H w)(l′))‖`. A GENERALISATION of that lemma (its case `E = A`,
`φ l′ = F(l′) · _`), same proof with `‖φ l′ v‖ ≤ ‖φ l′‖ ‖v‖`. -/
theorem norm_sum_clm_matrix_towerFlatVariationalH_le [Nonempty ι] [FiniteDimensional ℂ A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ1 : 1 < ϱ) (o : List ι)
    (Δ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
      (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) {B₁ δ₁ : ℝ} (hB₁ : 0 ≤ B₁)
    {ν b δ : ℝ} (hν : 0 < ν)
    (hνδ₁ : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₁)
    (hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (hb : 0 < b) (hθb : Real.log L / (ϱ - 1) ≤ b / 2)
    (hbδ : b + ((Fintype.card ι : ℝ) + 4) * (Real.log L / (ϱ - 1)) ≤ δ)
    (hcondb : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 4 / 2 * (ϱ - 1))
    (φ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A →L[ℂ] E) {M : ℝ} (hM : 0 ≤ M)
    (hφΔ : ∀ (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
      ‖φ l'‖ * ‖(Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
          (c, ())) ((l'.site, l'.dir), ())‖ ≤
        M * B₁ * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site)
            (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (x : ι → ZMod (towerSize L N K))
    {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ j c, ‖w j c‖ ≤ W * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K))
      (L : ℝ) K Ω
      (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
        towerCorner L N K j c.1.site
      else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
        (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
      (Multiscale.layerCorner L K Ω x)))) :
    ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, φ l'
        (∑ b' : ((ι → ZMod (towerSize L N K)) × ι) × Unit, Δ ((l'.site, l'.dir), ()) b' •
          ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b'.1.1, b'.1.2⟩)‖ ≤
      B₁ * M * W * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
        Multiscale.layerSumConst (Fintype.card ι) L ν)) * ((L : ℝ) ^ (Fintype.card ι + 4) *
        (Multiscale.layerScale L K Ω x ^ Fintype.card ι *
          (Multiscale.layerScale L K Ω x ^ 4)⁻¹) *
        (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))))) := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  -- the anchors, scales and decay factors of the rows
  obtain ⟨y, hy⟩ : ∃ y : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
      ι → ZMod (towerSize L N K), ∀ p, y p =
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ,
      ∀ p, m p = (L : ℝ) ^ (K - (p.1 : ℕ)) := ⟨_, fun _ ↦ rfl⟩
  have hm0 : ∀ p, 0 < m p := fun p ↦ by rw [hm]; exact pow_pos hL0 _
  -- the transpose of the composite `Δ H`
  have hZ : ∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ∑ b' : ((ι → ZMod (towerSize L N K)) × ι) × Unit, Δ ((l'.site, l'.dir), ()) b' •
          ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b'.1.1, b'.1.2⟩ =
        ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) *
            (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())) • w p.1 p.2 := by
    intro l'
    have e1 : ∀ b' : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b'.1.1, b'.1.2⟩ =
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            (((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
              Multiscale.flatVariationalH Unit o L K Ω ⟨b', Or.inl (mem_univ _)⟩
                (retainedLevelBond hΩ p.1 p.2, ())) • w p.1 p.2 := fun b' ↦
      (towerFlatVariationalH_apply hΩ o w ⟨b'.1.1, b'.1.2⟩).trans (Fintype.sum_sigma
        (fun p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦
          (((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
            Multiscale.flatVariationalH Unit o L K Ω ⟨b', Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ p.1 p.2, ())) • w p.1 p.2)).symm
    simp only [e1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ by ring
  -- the entries of the transpose, with the field
  have hcoef : ∀ (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ‖φ l'‖ * ‖(((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) *
          (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
            (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())‖ ≤
        M * B₁ * ((Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site) (y p))) * (m p)⁻¹) := by
    intro l' p
    have hk := hφΔ l' (retainedLevelBond hΩ p.1 p.2)
    change _ ≤ M * B₁ * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
        (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω l'.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ at hk
    rw [← hy p, ← hm p] at hk
    have hmd : m p ^ Fintype.card ι ≠ 0 := (pow_pos (hm0 p) _).ne'
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast, ← hm p, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hk (pow_pos (hm0 p) _).le).trans (le_of_eq ?_)
    rw [show ∀ a b c e f : ℝ, a * (b * c * a⁻¹ * e * f) = (a * a⁻¹) * (b * (c * e * f)) from
      fun a b c e f ↦ by ring, mul_inv_cancel₀ hmd, one_mul]
  -- the fine-site sum at the anchor of each row
  have hlink : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site) (y p))) ≤
        Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          (m p ^ Fintype.card ι * (m p ^ 3)⁻¹) *
          Multiscale.layerSumConst (Fintype.card ι) L ν) := by
    intro p
    have hb' := isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2
    have hla := Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1) hb'
    have hsa : Multiscale.layerScale L K Ω (y p) = m p := by
      rw [hy p, hm p, Multiscale.layerScale, hla.1]
    have h := Multiscale.sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le hgeom hϱ1 hsep
      hν hνδ₁ hcondν (y p)
    rw [hsa] at h
    rw [Fintype.sum_equiv LatticeLink.equivProd
      (fun l' : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site) (y p))))
      (fun q : (ι → ZMod (towerSize L N K)) × ι ↦
        (Multiscale.layerScale L K Ω q.1 ^ 3)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω q.1) (y p)))) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  -- the coarse sum
  have hcoarse := sum_pow_mul_inv_pow_mul_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 hb hθb
    (Fintype.card ι) 4 (by exact_mod_cast hbδ) hcondb x
  simp only [← hy, ← hm] at hcoarse
  have hw' : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ‖w p.1 p.2‖ ≤
      W * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω (y p)
        (Multiscale.layerCorner L K Ω x))) := fun p ↦ by
    rw [hy p]
    exact hw p.1 p.2
  simp only [hZ]
  calc ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, φ l'
        (∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) *
            (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())) • w p.1 p.2)‖
      ≤ ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ‖φ l'‖ * (‖(((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) *
            (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())‖ * ‖w p.1 p.2‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun l' _ ↦ ?_)
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_))
          (norm_nonneg _)
        rw [norm_smul]
    _ ≤ ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          (M * B₁ * ((Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
              Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω l'.site) (y p))) * (m p)⁻¹)) *
            (W * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω (y p)
              (Multiscale.layerCorner L K Ω x)))) := by
        refine sum_le_sum fun l' _ ↦ sum_le_sum fun p _ ↦ ?_
        have hm' := hm0 p
        have hℓ' := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
          l'.site
        rw [← mul_assoc]
        exact mul_le_mul (hcoef l' p) (hw' p) (norm_nonneg _) (by positivity)
    _ = B₁ * M * W * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((m p)⁻¹ * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (y p) (Multiscale.layerCorner L K Ω x)))) *
          ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
              Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω l'.site) (y p))) := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun l' _ ↦ ?_
        ring
    _ ≤ B₁ * M * W * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((m p)⁻¹ * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (y p) (Multiscale.layerCorner L K Ω x)))) *
          (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
            (m p ^ Fintype.card ι * (m p ^ 3)⁻¹) *
            Multiscale.layerSumConst (Fintype.card ι) L ν)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (hlink p) ?_) (by positivity)
        have hm' := hm0 p
        positivity
    _ = B₁ * M * W * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          Multiscale.layerSumConst (Fintype.card ι) L ν)) *
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            m p ^ Fintype.card ι * (m p ^ 4)⁻¹ *
              Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (y p) (Multiscale.layerCorner L K Ω x))) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        ring
    _ ≤ _ := by
        have hS := Multiscale.layerSumConst_pos (Fintype.card ι) L
          (Nat.pos_of_ne_zero (NeZero.ne L)) hν
        exact mul_le_mul_of_nonneg_left hcoarse (by positivity)

/-- **CMP 102b P6 in functional form: `𝔇*(A′) H*` on a family of continuous linear maps of size
`(-3)`** (D.md:107–110; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): there are `a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2`
and `A` only (those of P6, `exists_norm_sum_mul_towerFlatVariationalH_fderiv_le`), such that for
every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every
complete axial order, every `A′` of the layered ball of radius `a`, EVERY normed complex space `E`,
every family `φ l′ : A →L[ℂ] E` with `‖φ l′‖ ≤ M ℓ(l′)⁻³` (size `(-3)`), every fine link `l` and
value `u`, `‖Σ_{l′} φ l′ ((H D′(A′)(δ_l u))(l′))‖ ≤ B M ‖A′‖ ℓ(l)^{-3} ‖u‖`. The constants are
chosen before `E` and `φ`. At `E = ℂ` the family is the link-by-link derivative of a scalar
functional: the second line of (90) without a trace of a matrix (no factor `n` at
`A = Matrix n n ℂ`). Same inputs and constants as P6; witness
`exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_separated`. -/
theorem exists_norm_sum_clm_towerFlatVariationalH_fderiv_le [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
          (F : LatticeLink (ι → ZMod (towerSize L N K)) ι → A →L[ℂ] E) (M : ℝ), 0 ≤ M →
        (∀ l', ‖F l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            F l' (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
              (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
                (ScaledSup.ofFun _ (Pi.single l u)))) l')‖ ≤
            B * M * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, K₄, hK₄, δ, hδ, ϱb, Hb⟩ :=
    exists_norm_fderiv_towerFlatLinearizingMap_single_le (ι := ι) (A := A) hL
  obtain ⟨B₁, δ₁, ϱ₁, hB₁, hδ₁, H1⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hCν := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₁ / 2) (by linarith)
  have hCb := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ / 2 / 2 / 4) (by linarith)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    have h2 : 0 ≤ 1 + 2 / (δ / 2 / 2) := by
      have : 0 < δ / 2 / 2 := by linarith
      positivity
    positivity
  refine ⟨a, ha, B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
      ((L : ℝ) ^ (Fintype.card ι + 4) * S), by positivity,
    max (max ϱb ϱ₁) (max (max 2 (1 + 2 * (Fintype.card ι + 3) * Real.log L / δ₁))
      (max (1 + 8 * Fintype.card ι * Real.log L / δ₁)
        (1 + 64 * (Fintype.card ι + 4) * Real.log L / δ))),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' E _ _ F M hM hF l u ↦ ?_⟩
  have hϱb : ϱb ≤ ϱ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hϱ
  have hϱ₁ : ϱ₁ ≤ ϱ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hϱ
  have hϱa : 1 + 2 * (Fintype.card ι + 3) * Real.log L / δ₁ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hϱ
  have hϱc : 1 + 8 * Fintype.card ι * Real.log L / δ₁ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱd : 1 + 64 * (Fintype.card ι + 4) * Real.log L / δ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have hϱ1' : 0 < ϱ - 1 := by linarith
  have hνδ₁ : δ₁ / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₁ := by
    have h := le_sub_iff_add_le'.2 hϱa
    rw [div_le_iff₀ hδ₁] at h
    have h' : ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₁ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hϱ1']
      nlinarith
    linarith
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ δ₁ / 2 / 2 * (ϱ - 1) := by
    have h := le_sub_iff_add_le'.2 hϱc
    rw [div_le_iff₀ hδ₁] at h
    nlinarith
  have h64 := le_sub_iff_add_le'.2 hϱd
  rw [div_le_iff₀ hδ] at h64
  have hdl := mul_nonneg hd.le hlog
  have hθb : Real.log L / (ϱ - 1) ≤ δ / 2 / 2 := by
    rw [div_le_iff₀ hϱ1']
    nlinarith
  have hbδ : δ / 2 + ((Fintype.card ι : ℝ) + 4) * (Real.log L / (ϱ - 1)) ≤ δ := by
    have h' : ((Fintype.card ι : ℝ) + 4) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hϱ1']
      nlinarith
    linarith
  have hcondb : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 / 4 / 2 * (ϱ - 1) := by
    nlinarith
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hker := fun x ν c ↦ ((H1 ϱ hϱ₁ (towerSize L N K) K Ω o hgeom ho ho' hsep).2.2 x ν c).1
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hW : 0 ≤ K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
      Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖ := by positivity
  have hw : ∀ j c, ‖fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
      (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      (K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
        Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖) *
      Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site))) := fun j c ↦
    (Hb ϱ hϱb N K Mc Ω hΩ hN o ho ho' A' hA' l u j c).trans (le_of_eq (by ring))
  have hXΔ : ∀ (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
      ‖F l'‖ * ‖((1 : Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
          (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) *ᵥ
          fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
          ((l'.site, l'.dir), ())‖ ≤
        M * B₁ * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site)
            (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := fun l' c ↦ by
    rw [one_mulVec]
    have hℓ3 : 0 ≤ M * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ := by
      have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
        l'.site
      positivity
    exact (mul_le_mul (hF l') (hker l'.site l'.dir c) (norm_nonneg _) hℓ3).trans
      (le_of_eq (by ring))
  have key := norm_sum_clm_matrix_towerFlatVariationalH_le hΩ hϱ1 o 1 hB₁
    (by linarith : (0 : ℝ) < δ₁ / 2) hνδ₁ hcondν (by linarith : (0 : ℝ) < δ / 2) hθb hbδ hcondb
    F hM hXΔ _ l.site hW hw
  have hsum1 : ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, F l'
      (∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
        (1 : Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
          (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
          (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
            (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩) =
      ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, F l'
        (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
          (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
            (ScaledSup.ofFun _ (Pi.single l u)))) l') :=
    Finset.sum_congr rfl fun l' _ ↦ congrArg (F l') (by simp [Matrix.one_apply])
  rw [← hsum1]
  refine key.trans (le_of_eq ?_)
  have hℓ' : Multiscale.layerScale L K Ω l.site ≠ 0 := hℓ.ne'
  have e : Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
      Fintype.card ι * (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι *
        (Multiscale.layerScale L K Ω l.site ^ 4)⁻¹) =
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
    have h4 : Multiscale.layerScale L K Ω l.site ^ 4 =
        Multiscale.layerScale L K Ω l.site * Multiscale.layerScale L K Ω l.site ^ 3 := by ring
    calc Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
          Fintype.card ι * (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι *
            (Multiscale.layerScale L K Ω l.site ^ 4)⁻¹)
        = (Multiscale.layerScale L K Ω l.site * (Multiscale.layerScale L K Ω l.site)⁻¹) *
            (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ *
            (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) := by
          rw [h4, mul_inv]
          ring
      _ = (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
          rw [mul_inv_cancel₀ hℓ', div_self (pow_ne_zero _ hℓ'), one_mul, mul_one]
  rw [← e, hS]
  ring

/-- **Witness of `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le`** (P6 in functional form;
at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, a site of
`Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained rows of both levels, the guard, a complete axial order). -/
theorem exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_separated [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
          (F : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A →L[ℂ] E) (M : ℝ), 0 ≤ M →
        (∀ l', ‖F l'‖ ≤ M * (Multiscale.layerScale L 1 Ω l'.site ^ 3)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            F l' (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
              (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                (ScaledSup.ofFun _ (Pi.single l u)))) l')‖ ≤
            B * M * ‖A'‖ * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sum_clm_towerFlatVariationalH_fderiv_le (ι := ι) (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
