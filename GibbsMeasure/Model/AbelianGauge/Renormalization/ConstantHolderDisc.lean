/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantDisc
public import GibbsMeasure.Model.ChamberDirac.InteriorHolderMatrix
public import GibbsMeasure.Model.ChamberDirac.ComplexNorm

/-!
# Covariant Hölder bounds on the complex contour disc

The complex mean field has a bounded source under the real-background Dirac operator.
Interior regularity and the contour-length estimate then bound its transported Hölder rows
at separations up to the block scale, uniformly in mesh, volume, and real holonomy.
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac LatticeGauge

namespace AffineSignedPerm

/-- The actual complex contour field has uniformly bounded covariant Hölder rows on pairs
separated by at most one block scale. Both the nested block phases and the pair transport
are evaluated on the perturbed connection. The constants precede all lattice parameters. -/
theorem exists_sum_norm_holderQuotient_mul_meanFieldC_constant_contour_le
    {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ α : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl : ℝ} (hbl : 0 < bl)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ K ≥ 1, ∃ C ≥ 0, ∀ (L : ℕ) [NeZero L], Odd L →
      ∀ (k J : ℕ) [NeZero J]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin 3 → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ 1 →
      ∀ ε : ℝ, 0 < ε →
      ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * J)) (Fin 3) → ℝ,
      (∀ l, ‖A l‖ ≤ ε / (L : ℝ) ^ k) →
      ∀ t : ℂ, t ∈ ball (0 : ℂ) (292 * ε * K)⁻¹ →
      let β := torusBlockIndex (L ^ k) J (ι := Fin 3)
      let z := fun l ↦ (constantLink (fun ν ↦ θ ν / (L ^ k : ℕ)) l : ℂ)
      let c := fun l ↦ Complex.I *
        (A ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ)
      let ψ := fun x ↦ Circle.toUnits (Circle.exp
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ))))
      let U := fun x ↦ Units.mk0 (Complex.exp (t * (Complex.I *
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ)) A : ℂ))))
          (Complex.exp_ne_zero _)
      let H := meanFieldC p γ w ρ β (L ^ k : ℕ)⁻¹ b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U)
      ∀ {Q : Type*} (fst snd : Q → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (q : Q × s),
      max ‖(fst q.1).1 - (snd q.1).1‖ 1 ≤ (L ^ k : ℕ) →
      ∑ j, ‖(Matrix.holderQuotient (s := s)
        (fun q ↦ (p (fst q).1, (fst q).2)) (fun q ↦ (p (snd q).1, (snd q).2))
        (fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / (L ^ k : ℕ)) ^ α)
        (fun q ↦ (Circle.exp (∑ ν, θ ν / (L ^ k : ℕ) *
          ((snd q).1 ν - (fst q).1 ν)) : ℂ) * Complex.exp (t * (Complex.I *
            (Abelian.contourSumₗ (fun ν ↦ p (Pi.single ν 1)) (p (fst q).1)
              ((snd q).1 - (fst q).1) A : ℂ)))) * H) q j‖ ≤ b * C := by
  classical
  obtain ⟨K, hK, hdisc⟩ := exists_meanFieldC_constant_contour_disc_bounds
    (by norm_num) (by norm_num) hγ hγγ hw hρ hw0 hbl
  obtain ⟨C₀, hC₀, hholder⟩ := exists_sum_norm_holderQuotient_mul_le_of_source
    hγ hγγ hw hρ hw0 hα0 hα1
  let h := (Fintype.card s : ℝ) * (|w (Fin.last 3)| / 2 * (|ρ| + 1))
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hhop (r : SignedPerm (Fin 3)) (σ : s) :
      ∑ τ, ‖bondHopping γ w ρ r (Fin.last 3) σ τ‖ ≤ h := by
    calc
      _ ≤ ∑ _τ : s, |w (Fin.last 3)| / 2 * (|ρ| + 1) :=
        sum_le_sum fun τ _ ↦ (norm_apply_le_l2_opNorm _ σ τ).trans
          (l2_opNorm_bondHopping_le hγ hγγ w ρ r (Fin.last 3))
      _ = h := by simp [h]
  refine ⟨K, hK, C₀ * (2 + 15 * K + 6 * h * K) + 18 * K, by positivity, ?_⟩
  intro L _ hL k J _ p hp θ μ b hμ hμ1 hb hb1 ε hε A hA t ht β z c ψ U H Q fst snd q hshort
  let ℓ := L ^ k
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast pow_pos hL.pos k
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ from Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (NeZero.ne L)))
  have hb0 : 0 ≤ b := (hbl.trans_le hb).le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have htε : ‖t‖ * ε ≤ 1 / 4 := by
    have ht' : ‖t‖ < (292 * ε * K)⁻¹ := by simpa only [mem_ball, dist_zero_right] using ht
    have hp' : 0 < 292 * ε * K := by positivity
    have hprod : ‖t‖ * (292 * ε * K) < 1 := by
      calc _ < (292 * ε * K)⁻¹ * (292 * ε * K) :=
          mul_lt_mul_of_pos_right ht' hp'
        _ = 1 := inv_mul_cancel₀ hp'.ne'
    nlinarith [mul_le_mul_of_nonneg_left hK (mul_nonneg (norm_nonneg t) hε.le)]
  let := LinearOrder.lift' (Fintype.equivFin ((Fin 3 → ZMod J) × s))
    (Fintype.equivFin _).injective
  have hresult := hdisc L hL k J p hp θ μ b hμ hμ1 hb hb1 ε hε A hA 0 le_rfl t ht
  have hF : IsUnit (blockedOperatorC p γ w ρ β (ℓ : ℝ)⁻¹ b μ
      (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U)).det := hresult.1
  have hH (i) : ∑ j, ‖H i j‖ ≤ 3 * b * K := hresult.2.1 i
  have htd (x : Fin 3 → ZMod (L ^ k * J)) : ‖t * (Complex.I *
      (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ)) A : ℂ))‖ ≤
        3 / 2 * (‖t‖ * ε) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    have hd := Abelian.norm_nestedContourSumₗ_le_of_le_div_pow p hL k
      (fun ν ↦ ((x ν).val : ℤ)) hε.le hA
    simp only [Fintype.card_fin] at hd
    nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg t)]
  have hphase (x) : ‖((ψ * U) x : ℂ)‖ ≤ 2 := by
    simp only [Pi.mul_apply, Units.val_mul, norm_mul, ψ, Circle.toUnits_apply,
      Units.val_mk0, Circle.norm_coe, one_mul, U]
    exact ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      ((htd x).trans_eq (by ring)))).trans ((exp_three_mul_div_two_le htε).trans (by norm_num))
  have hphase' (x) : ‖((((ψ * U) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 2 := by
    simp only [Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val,
      U, Units.val_mk0, ← Complex.exp_neg, norm_mul, norm_inv, ψ, Circle.toUnits_apply,
      Circle.norm_coe, inv_one, mul_one]
    exact ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      (by simpa only [norm_neg] using (htd x).trans_eq (by ring)))).trans
        ((exp_three_mul_div_two_le htε).trans (by norm_num))
  let lift := blockLiftUnits (s := s)
    (fun v : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3) ↦ β v.1)
    (fun v ↦ (ψ * U) v.1)
  let avg := blockAverageUnits (s := s)
    (fun v : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3) ↦ β v.1)
    (fun v ↦ (ψ * U) v.1)
  have hlift (i) : ∑ j, ‖lift i j‖ ≤ 2 :=
    (sum_norm_le_blockMajorantNorm (w := fun _ _ ↦ 1)
      (p := fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦ β a.1.1)
      (q := Prod.fst) (fun _ _ ↦ le_rfl) lift i).trans
      (blockMajorantNorm_blockLiftUnits_le _ (fun _ ↦ le_rfl) _ (by norm_num)
        (fun v ↦ hphase' v.1))
  have havg (i) : ∑ j, ‖avg i j‖ ≤ 2 :=
    (sum_norm_le_blockMajorantNorm (w := fun _ _ ↦ 1) (p := Prod.fst)
      (q := fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦ β a.1.1)
      (fun _ _ ↦ le_rfl) avg i).trans
      (blockMajorantNorm_blockAverageUnits_le _ (fun _ ↦ le_rfl) _ (by norm_num)
        (fun v ↦ hphase v.1))
  let Dt := chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + (ℓ : ℝ)⁻¹ * μ)
    (fun l ↦ z l * Complex.exp (t * c l))
  let D₀ := chamberDirac p γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
    (constantLink fun ν ↦ θ ν / ℓ)
  have hDH : Dt * H = ((ℓ : ℂ)⁻¹ * b) • (lift - lift * avg * H) := by
    have he : blockedOperatorC p γ w ρ β (ℓ : ℝ)⁻¹ b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U) * H = (b : ℂ) • lift := by
      change _ * ((b : ℂ) • ((blockedOperatorC p γ w ρ β (ℓ : ℝ)⁻¹ b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U))⁻¹ * lift)) = _
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hF, Matrix.one_mul]
    rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β _ b μ _ _ hw
      (inv_ne_zero hℓ.ne')] at he
    change ((↑((ℓ : ℝ)⁻¹) : ℂ)⁻¹ • (Dt + (↑((ℓ : ℝ)⁻¹ * b) : ℂ) • (lift * avg))) * H =
      (b : ℂ) • lift at he
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast, inv_inv, Complex.ofReal_mul,
      smul_add, smul_smul, mul_inv_cancel_left₀ (show (ℓ : ℂ) ≠ 0 by exact_mod_cast hℓ.ne'),
      Matrix.add_mul, Matrix.smul_mul] at he
    have he' := eq_sub_of_add_eq he
    rw [← smul_sub] at he'
    have he'' := congrArg (fun B ↦ (ℓ : ℂ)⁻¹ • B) he'
    simpa only [smul_smul, inv_mul_cancel₀ (show (ℓ : ℂ) ≠ 0 by exact_mod_cast hℓ.ne'),
      one_smul] using he''
  have hsource (i) : ∑ j, ‖(D₀ * H) i j‖ ≤ b * (2 + 12 * K + 6 * h * K) / ℓ := by
    have hcharge (x) : ‖bondChargeC p c x (Fin.last 3)‖ ≤ ε / ℓ := by
      simp only [bondChargeC, c, ↓reduceIte, Equiv.symm_apply_apply]
      split_ifs <;> simpa only [norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, ℓ, Nat.cast_pow] using hA _
    have hph (x) : ‖bondPhaseC p z x (Fin.last 3) -
        bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last 3)‖ ≤
          2 * ‖t‖ * (ε / ℓ) := by
      rw [norm_sub_rev, bondPhaseC_mul_exp, ← mul_sub_one, norm_mul]
      have hz : ‖bondPhaseC p z x (Fin.last 3)‖ = 1 := by simp [z, bondPhaseC_coe]
      rw [hz, one_mul]
      have htcharge : ‖t * bondChargeC p c x (Fin.last 3)‖ ≤ ‖t‖ * (ε / ℓ) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hcharge x) (norm_nonneg t)
      have htone : ‖t‖ * (ε / ℓ) ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hℓ]
        linarith
      exact (Complex.norm_exp_sub_one_le (htcharge.trans htone)).trans
        (by nlinarith only [htcharge])
    have hdiff (a) : ∑ j, ‖(D₀ - Dt) a j‖ ≤ (2 * ‖t‖ * (ε / ℓ)) * h := by
      have hd := sum_norm_chamberDiracC_sub_le p γ w ρ
        (ρ / 2 * ∑ i, w i + (ℓ : ℝ)⁻¹ * μ) (by positivity) hph hhop a
      rw [chamberDiracC_coe] at hd
      simpa only [D₀, Dt, z, div_eq_mul_inv, mul_comm μ, add_comm] using hd
    have hPH (a) : ∑ j, ‖(lift * avg * H) a j‖ ≤ 12 * b * K := by
      rw [Matrix.mul_assoc]
      have havgH (e) : ∑ j, ‖(avg * H) e j‖ ≤ 6 * b * K := by
        exact (sum_norm_mul_apply_le_of_row_sum_le avg H hH e).trans
          (by nlinarith [mul_le_mul_of_nonneg_right (havg e) (by positivity : 0 ≤ 3 * b * K)])
      exact (sum_norm_mul_apply_le_of_row_sum_le lift _ havgH a).trans
        (by nlinarith [mul_le_mul_of_nonneg_right (hlift a) (by positivity : 0 ≤ 6 * b * K)])
    have hDtH : ∑ j, ‖(Dt * H) i j‖ ≤ (ℓ : ℝ)⁻¹ * b * (2 + 12 * b * K) := by
      rw [hDH]
      simp only [Matrix.smul_apply, norm_smul, norm_mul, norm_inv, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hb0, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ j, (‖lift i j‖ + ‖(lift * avg * H) i j‖) :=
          sum_le_sum fun j _ ↦ norm_sub_le _ _
        _ ≤ 2 + 12 * b * K := by rw [sum_add_distrib]; exact add_le_add (hlift i) (hPH i)
    have he : D₀ * H = Dt * H + (D₀ - Dt) * H := by rw [Matrix.sub_mul]; abel
    calc
      _ ≤ ∑ j, ‖(Dt * H) i j‖ + ∑ j, ‖((D₀ - Dt) * H) i j‖ := by
        rw [he, ← sum_add_distrib]
        exact sum_le_sum fun j _ ↦ norm_add_le _ _
      _ ≤ (ℓ : ℝ)⁻¹ * b * (2 + 12 * b * K) +
          (2 * ‖t‖ * (ε / ℓ) * h) * (3 * b * K) :=
        add_le_add hDtH ((sum_norm_mul_apply_le_of_row_sum_le _ H hH i).trans
          (mul_le_mul_of_nonneg_right (hdiff i) (by positivity)))
      _ = b * (2 + 12 * b * K + 6 * (‖t‖ * ε) * h * K) / ℓ := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hℓ.le
        apply mul_le_mul_of_nonneg_left _ hb0
        have hbK : 12 * b * K ≤ 12 * K := by
          nlinarith only [mul_le_mul_of_nonneg_right hb1 (by positivity : 0 ≤ 12 * K)]
        have htK : 6 * (‖t‖ * ε) * h * K ≤ 6 * h * K := by
          have ht1 : ‖t‖ * ε ≤ 1 := htε.trans (by norm_num)
          nlinarith only [mul_le_mul_of_nonneg_right ht1 (by positivity : 0 ≤ 6 * h * K)]
        linarith only [hbK, htK]
  have href := hholder p (fun ν ↦ θ ν / ℓ) (μ / ℓ) (div_nonneg hμ hℓ.le)
    ((div_le_one hℓ).mpr (hμ1.trans hℓ1)) ℓ (by exact_mod_cast hℓ) H
    (b * (2 + 12 * K + 6 * h * K) / ℓ) (3 * b * K) (by positivity) (by positivity)
    hH hsource fst snd q
  have href' : ∑ j, ‖(Matrix.holderQuotient (s := s)
      (fun q ↦ (p (fst q).1, (fst q).2)) (fun q ↦ (p (snd q).1, (snd q).2))
      (fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / (ℓ : ℝ)) ^ α)
      (fun q ↦ (Circle.exp (∑ ν, θ ν / ℓ * ((snd q).1 ν - (fst q).1 ν)) : ℂ)) * H) q j‖ ≤
        b * (C₀ * (2 + 15 * K + 6 * h * K)) := by
    convert href using 1
    field_simp
    ring
  let r := max ‖(fst q.1).1 - (snd q.1).1‖ 1 / (ℓ : ℝ)
  have hr : 0 < r := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hℓ
  have hr1 : r ≤ 1 := (div_le_one hℓ).mpr hshort
  let a := Abelian.contourSumₗ (fun ν ↦ p (Pi.single ν 1)) (p (fst q.1).1)
    ((snd q.1).1 - (fst q.1).1) A
  have ha : ‖a‖ ≤ 3 * ε * r := by
    have hc := Abelian.norm_contourSumₗ_le (fun ν ↦ p (Pi.single ν 1)) (p (fst q.1).1)
      ((snd q.1).1 - (fst q.1).1) hA
    have hlen : ((∑ ν, (((snd q.1).1 - (fst q.1).1) ν).natAbs : ℕ) : ℝ) ≤
        3 * max ‖(fst q.1).1 - (snd q.1).1‖ 1 := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ _ν : Fin 3, max ‖(fst q.1).1 - (snd q.1).1‖ 1 := by
          apply sum_le_sum
          intro ν _
          have hn := norm_le_pi_norm ((snd q.1).1 - (fst q.1).1) ν
          rw [norm_sub_rev] at hn
          have hn' : ((((snd q.1).1 - (fst q.1).1) ν).natAbs : ℝ) ≤
              ‖(fst q.1).1 - (snd q.1).1‖ := by
            rw [← NNReal.coe_natCast, NNReal.natCast_natAbs, coe_nnnorm]
            exact hn
          exact hn'.trans (le_max_left _ _)
        _ = _ := by simp
    have hbnd := mul_le_mul_of_nonneg_right hlen (div_nonneg hε.le (by positivity : 0 ≤ (L : ℝ)^k))
    exact hc.trans (hbnd.trans_eq (by dsimp only [r, ℓ]; push_cast; ring))
  have hta : ‖t * (Complex.I * (a : ℂ))‖ ≤ 3 * (‖t‖ * ε) * r := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    nlinarith [mul_le_mul_of_nonneg_left ha (norm_nonneg t)]
  have htransport : ‖Complex.exp (t * (Complex.I * (a : ℂ))) - 1‖ ≤ 6 * r ^ α := by
    have hta1 : ‖t * (Complex.I * (a : ℂ))‖ ≤ 1 := hta.trans (by
      nlinarith [mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 3 * (‖t‖ * ε))])
    have hrpow := Real.self_le_rpow_of_le_one hr.le hr1 hα1.le
    have hsmall := mul_le_mul_of_nonneg_right (htε.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) hr.le
    exact (Complex.norm_exp_sub_one_le hta1).trans (by nlinarith)
  let u : ℂ := Circle.exp (∑ ν, θ ν / ℓ * ((snd q.1).1 ν - (fst q.1).1 ν))
  have hd : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hcoeff : ‖(u * (Complex.exp (t * (Complex.I * (a : ℂ))) - 1)) /
      ((r ^ α : ℝ) : ℂ)‖ ≤ 6 := by
    rw [norm_div, norm_mul, show ‖u‖ = 1 from Circle.norm_coe _, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ hd]
    exact htransport
  simp only [Matrix.holderQuotient_mul_apply] at href' ⊢
  change ∑ j, ‖((u * Complex.exp (t * (Complex.I * (a : ℂ)))) *
      H ((p (snd q.1).1, (snd q.1).2), q.2) j -
        H ((p (fst q.1).1, (fst q.1).2), q.2) j) / ((r ^ α : ℝ) : ℂ)‖ ≤ _
  calc
    _ ≤ ∑ j, (‖(u * H ((p (snd q.1).1, (snd q.1).2), q.2) j -
          H ((p (fst q.1).1, (fst q.1).2), q.2) j) / ((r ^ α : ℝ) : ℂ)‖ +
          6 * ‖H ((p (snd q.1).1, (snd q.1).2), q.2) j‖) := by
      apply sum_le_sum
      intro j _
      have he : ((u * Complex.exp (t * (Complex.I * (a : ℂ)))) *
          H ((p (snd q.1).1, (snd q.1).2), q.2) j -
          H ((p (fst q.1).1, (fst q.1).2), q.2) j) / ((r ^ α : ℝ) : ℂ) =
          (u * H ((p (snd q.1).1, (snd q.1).2), q.2) j -
          H ((p (fst q.1).1, (fst q.1).2), q.2) j) / ((r ^ α : ℝ) : ℂ) +
          (u * (Complex.exp (t * (Complex.I * (a : ℂ))) - 1) / ((r ^ α : ℝ) : ℂ)) *
            H ((p (snd q.1).1, (snd q.1).2), q.2) j := by ring
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)))
    _ ≤ b * (C₀ * (2 + 15 * K + 6 * h * K)) + 6 * (3 * b * K) := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add href' (mul_le_mul_of_nonneg_left (hH _) (by norm_num))
    _ = _ := by ring

end AffineSignedPerm
