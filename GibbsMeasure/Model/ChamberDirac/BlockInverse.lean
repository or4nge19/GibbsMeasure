/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellBloch
public import GibbsMeasure.Model.ChamberDirac.CellInverse
public import GibbsMeasure.Model.ChamberDirac.BlockedSmallField

/-!
# Uniform inverses of the block torus operator

Bloch decomposition transfers the cell inverse bound to the whole torus, uniformly in the mesh,
volume, nonnegative mass, and arbitrary real constant connection. Exponential conjugation gives
weighted `L²` estimates on the same inverse, with a decay rate independent of the mesh and volume.
-/

@[expose] public section

noncomputable section

open Function Matrix Finset Real LatticeGauge
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- The inverse is uniformly bounded for every torus size, mesh, real constant connection,
and nonnegative mass, when the block penalty stays in a fixed positive interval. -/
theorem exists_isUnit_blockTorusOperator_and_l2_opNorm_inv_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ K > 0, ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → bl ≤ b → b ≤ bu →
      IsUnit (blockTorusOperator p γ w ρ μ b θ) ∧
        ‖(blockTorusOperator p γ w ρ μ b θ)⁻¹‖ ≤ K := by
  obtain ⟨K, hK, hcell⟩ :=
    exists_isUnit_cellOperator_and_l2_opNorm_inv_le (bu := bu) hγ hγγ hw hρ hw0 hbl
  refine ⟨K, hK, fun ℓ J _ _ p hp θ μ b hμ hb hb' ↦ ?_⟩
  let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
    (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
  have hq : ∀ ν, (q.comp p) (Pi.single ν 1) = Pi.single ν 1 := by
    intro ν
    ext ξ
    by_cases h : ξ = ν <;> simp [AddMonoidHom.comp_apply, hp, q, h]
  have hc (k : Fin (n + 1) → ZMod J) :=
    hcell ℓ (q.comp p) hq (fun ν ↦ θ ν + 2 * π * (k ν).val / J) μ b hμ hb hb'
  have hu : IsUnit (blockTorusOperator p γ w ρ μ b θ) :=
    (isUnit_blockTorusOperator_iff p hp γ w ρ μ b θ).mpr fun k ↦ (hc k).1
  refine ⟨hu, ?_⟩
  rw [l2_opNorm_inv_blockTorusOperator_eq_iSup p hp γ w ρ μ b θ hu]
  exact ciSup_le fun k ↦ (hc k).2

/-- The block torus operator is invertible, including at zero mass, for positive block penalty. -/
theorem isUnit_blockTorusOperator {ℓ J : ℕ} [NeZero ℓ] [NeZero J]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ μ b : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hμ : 0 ≤ μ) (hb : 0 < b) (θ : Fin (n + 1) → ℝ) :
    IsUnit (blockTorusOperator p γ w ρ μ b θ) := by
  obtain ⟨_, _, h⟩ := exists_isUnit_blockTorusOperator_and_l2_opNorm_inv_le
    (bl := b) (bu := b) hγ hγγ hw hρ hw0 hb
  exact (h ℓ J p hp θ μ b hμ le_rfl le_rfl).1

/-- The inverse remains uniformly bounded after conjugation by any real weight whose
variation is at most `a / ℓ` times the fine torus distance. The constants are independent of
both torus sizes and of the constant connection, including its holonomy. -/
theorem exists_l2_opNorm_exp_conj_blockTorusOperator_inv_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ a > 0, ∃ C > 0, ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → bl ≤ b → b ≤ bu →
      ∀ ψ : (Fin (n + 1) → ZMod (ℓ * J)) → ℝ,
      (∀ x y, |ψ x - ψ y| ≤ a / ℓ * torusDist x y) →
      ‖diagonal (fun z : ((Fin (n + 1) → ZMod (ℓ * J)) ×
          SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (ψ z.1.1) : ℂ)) *
        (blockTorusOperator p γ w ρ μ b θ)⁻¹ *
        diagonal (fun z : ((Fin (n + 1) → ZMod (ℓ * J)) ×
          SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (-ψ z.1.1) : ℂ))‖ ≤ C := by
  obtain ⟨K, hK, hbound⟩ := exists_isUnit_blockTorusOperator_and_l2_opNorm_inv_le
    (bu := bu) hγ hγγ hw hρ hw0 hbl
  let cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1)
  have hcw : 0 ≤ cw := by positivity
  let X := K * (Real.exp 1 * cw + |bu| * (n + 1) * Real.exp (n + 1))
  have hX : 0 ≤ X := by positivity
  let a := min 1 (1 / (2 * (X + 1)))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haX : a * X ≤ 1 / 2 := by
    calc a * X ≤ (1 / (2 * (X + 1))) * X :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hexp (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    have he : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  refine ⟨a, ha, 2 * K, by positivity, fun ℓ J _ _ p hp θ μ b hμ hb hb' ψ hψ ↦ ?_⟩
  obtain ⟨hu, hnorm⟩ := hbound ℓ J p hp θ μ b hμ hb hb'
  have hb0 : 0 ≤ b := (hbl.trans_le hb).le
  have hbabs : b ≤ |bu| := hb'.trans (le_abs_self _)
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast NeZero.pos ℓ
  let δ := a / ℓ
  have hδ : 0 ≤ δ := div_nonneg ha.le hℓ.le
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (ha1.trans hℓ1) hℓ.le
  have hext (x : (Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) :
      |ψ (chamberNeighbor p x (Fin.last (n + 1))).1 - ψ x.1| ≤ δ := by
    rw [abs_sub_comm]
    exact (hψ _ _).trans (mul_le_of_le_one_right hδ (torusDist_chamberNeighbor_last_le hp x))
  let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
  have hblock (v v' : (Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1)))
      (hv : (e v).1 = (e v').1) : |ψ v.1 - ψ v'.1| ≤ a * (n + 1) := by
    have hβ : torusBlockIndex ℓ J v.1 = torusBlockIndex ℓ J v'.1 := hv
    have hd := torusDist_torusBlockSite_le (torusBlockIndex ℓ J v.1)
      (torusBlockPos ℓ J v.1) (torusBlockPos ℓ J v'.1)
    rw [torusBlockSite_torusBlockIndex_torusBlockPos, hβ,
      torusBlockSite_torusBlockIndex_torusBlockPos] at hd
    calc |ψ v.1 - ψ v'.1| ≤ δ * torusDist v.1 v'.1 := hψ _ _
      _ ≤ δ * ((n + 1) * ℓ) := mul_le_mul_of_nonneg_left (by simpa using hd) hδ
      _ = a * (n + 1) := by dsimp [δ]; field_simp
  let T := blockTorusOperator p γ w ρ μ b θ
  let D := chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) (constantLink fun ν ↦ θ ν / ℓ)
  let P := blockMean (s := s) (fun v ↦ (e v).1) (fun v ↦ cellPhaseCircle ℓ θ (e v).2)
  let W := diagonal (fun z : ((Fin (n + 1) → ZMod (ℓ * J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (ψ z.1.1) : ℂ))
  let W' := diagonal (fun z : ((Fin (n + 1) → ZMod (ℓ * J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (-ψ z.1.1) : ℂ))
  have hWW : W * W' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hT : T = (ℓ : ℂ) • D + (μ : ℂ) • 1 + (b : ℂ) • P := by
    simp only [T, blockTorusOperator, D, P, e, cellPhase_ofReal, blockMean]
  have hD := l2_opNorm_exp_conj_chamberDirac_sub_le p w ρ (ρ / 2 * ∑ i, w i)
    (constantLink fun ν ↦ θ ν / ℓ) hγ hγγ ψ hδ hext
  have hP := l2_opNorm_exp_conj_blockMean_sub_le (s := s) (fun v ↦ (e v).1)
    (fun v ↦ cellPhaseCircle ℓ θ (e v).2) (fun v ↦ ψ v.1) (by positivity) hblock
  have hsplit : W * T * W' - T =
      (ℓ : ℂ) • (W * D * W' - D) + (b : ℂ) • (W * P * W' - P) := by
    rw [hT]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hWW, smul_sub]
    abel
  have herr : ‖W * T * W' - T‖ ≤
      ℓ * ((Real.exp δ - 1) * cw) + b * (Real.exp (a * (n + 1)) - 1) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hb0]
    exact add_le_add (mul_le_mul_of_nonneg_left hD hℓ.le)
      (mul_le_mul_of_nonneg_left hP hb0)
  have hsmall : ‖W * T * W' - T‖ * K ≤ 1 / 2 := by
    have h1 : Real.exp δ - 1 ≤ δ * Real.exp 1 :=
      (hexp δ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ1) hδ)
    have h2 : Real.exp (a * (n + 1)) - 1 ≤ a * (n + 1) * Real.exp (n + 1) :=
      (hexp _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_of_le_one_left (by positivity) ha1)) (by positivity))
    have h3 : b * (Real.exp (a * (n + 1)) - 1) ≤
        |bu| * (a * (n + 1) * Real.exp (n + 1)) :=
      (mul_le_mul_of_nonneg_left h2 hb0).trans
        (mul_le_mul_of_nonneg_right hbabs (by positivity))
    calc ‖W * T * W' - T‖ * K
        ≤ (ℓ * (δ * Real.exp 1 * cw) + |bu| * (a * (n + 1) * Real.exp (n + 1))) * K :=
          mul_le_mul_of_nonneg_right (herr.trans (add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hcw) hℓ.le) h3)) hK.le
      _ = a * X := by dsimp [δ, X]; field_simp
      _ ≤ 1 / 2 := haX
  have hlow (v) : ∑ i, ‖v i‖ ^ 2 ≤ K ^ 2 * ∑ i, ‖(T *ᵥ v) i‖ ^ 2 := by
    have h := sum_norm_mulVec_sq_le T⁻¹ (T *ᵥ v)
    rw [mulVec_mulVec, nonsing_inv_mul T ((isUnit_iff_isUnit_det _).mp hu), one_mulVec] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hi := (isUnit_and_l2_opNorm_inv_le_of_l2_opNorm_sub_le hK.le hlow hsmall).2
  have heq : (W * T * W')⁻¹ = W * T⁻¹ * W' := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv hWW,
      inv_eq_left_inv hWW, Matrix.mul_assoc]
  rwa [heq] at hi

end AffineSignedPerm
