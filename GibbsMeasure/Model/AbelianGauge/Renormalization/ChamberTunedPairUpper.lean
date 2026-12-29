/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedMassUpper

/-!
# The upper bound at every cutoff of the native tuned pair

The `10⁻⁴` bound of QED3_supplement.tex Theorem 5.16 (b), l.4466–4470, for the
native `chamberTunedPair`, including its zero convention below the construction cutoff.
The terminal charge is written from the stopping depth, independently of the cutoff.
The construction exponent is `r = 2`, as in QED3.tex prop:ordered-constants.

The ceiling is a positive witness chosen before the physical mass, charge and cutoff.
It has not been identified with the fixed source construction's calibrated ceiling.
No claim about that identification or the other parts of Theorem 5.16 is made here.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- Every cutoff of the native pair satisfies the terminal upper rate, with the exact
coefficient `10⁻⁴` and a terminal charge independent of the cutoff. The common positive
ceiling precedes `mbar`, `e` and `N`. It is a fresh carrier ceiling, not an identification
with the fixed source calibrated ceiling. -/
theorem exists_chargeCeiling_chamberTunedPair_fst_le_terminalRate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hLo : Odd L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, 1 ≤ p0 → ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      let vK := -Real.log (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ))
      ∀ N : ℕ, (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 ≤
        1 / 10 ^ 4 * Real.exp (-depthLogCharge L vK
          (stopDepth L m 2 (m + depthSizeExp L 2 vK 0) vK)) ^ (3 / 4 - 10 * ε) *
          mbar * (L : ℝ) ^ (-(N : ℤ)) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num)
    (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL : 1 < L := by omega
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hcfl : orderedFluctuationConstant = 61 * (sizeConst * count₀) := by
    rw [count₀_eq]
    unfold orderedFluctuationConstant orderedVolumeConstant orderedKZero sizeConst
    ring
  intro κd hκ1 hκ2 ε hε hεbar hα p0 hp0
  filter_upwards
    [exists_chargeCeiling_chamberTunedFlowPair_fst_le_terminalRate hρ hρ1 L hLo hα0 hα1 bE hbE
      hLfl κd hκ1 hκ2 ε hε hεbar hα p0 hp0 2 le_rfl] with m H
  obtain ⟨ēU, hēU, HU⟩ := H
  obtain ⟨V, -, HV⟩ := exists_terminalChargeThreshold (ε := ε) (L := (L : ℝ))
    (M := (L : ℝ) ^ m) (C0 := 0) (bMinus := 1) (cKappa := 0) (CSigma := 0)
    (gammaSigma := 1) (NStar := 0) hε (by simpa only [orderedEpsilon] using hεbar) hLr
  refine ⟨min ēU (Real.exp (-max 15 V)), lt_min hēU (Real.exp_pos _), ?_⟩
  intro mbar hmbar hbar e he hcharge
  dsimp only
  let jh := (Int.log L mbar⁻¹).toNat
  let vK := -Real.log (e * Real.sqrt (L ^ jh : ℕ))
  let T := m + depthSizeExp L 2 vK 0
  let s := stopDepth L m 2 T vK
  have hq : 0 < e * Real.sqrt (L ^ jh : ℕ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) jh)))
  have hvK : max 15 V ≤ vK := by
    have H := Real.log_le_log hq (hcharge.trans (min_le_right _ _))
    rw [Real.log_exp] at H
    dsimp only [vK]
    linarith only [H]
  have hvK15 : 15 ≤ vK := (le_max_left _ _).trans hvK
  have hvK0 : 0 < vK := by linarith
  have hvKV : V ≤ vK := (le_max_right _ _).trans hvK
  have hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L := by
    intro v hv
    exact scaleRatio_sq_lt hLr (by linarith)
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by
    have H := (HV vK hvKV).2.1
    nlinarith only [H, hvK15, sq_nonneg (vK - 1)]
  have hT : depthSizeIndex L m 2 T vK 0 ≤ 0 := by simp [depthSizeIndex, T]
  have hs01 := stopDepth_top hL hvK0 hscale (show T = m + depthSizeExp L 2 vK 0 from rfl)
  have heK : Real.exp (-vK) = e * Real.sqrt (L ^ jh : ℕ) := by
    dsimp only [vK]
    rw [neg_neg, Real.exp_log hq]
  have hstar : vK ≤ depthLogCharge L vK s := le_depthLogCharge hL.le s
  have hstopU : Real.exp (-depthLogCharge L vK s) ≤ ēU :=
    ((Real.exp_le_exp.2 (neg_le_neg hstar)).trans_eq heK).trans
      (hcharge.trans (min_le_left _ _))
  have hbudget := (HV (depthLogCharge L vK s) (hvKV.trans hstar)).2.2.2.2.2.1
  have hpower : Real.exp (-depthLogCharge L vK s) ^ ε =
      Real.exp (-ε * depthLogCharge L vK s) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hinv : (1 : ℝ) ≤ mbar⁻¹ := by simpa only [inv_one] using inv_anti₀ hmbar hbar
  have hlog : 0 ≤ Int.log L mbar⁻¹ := by
    rw [Int.log_of_one_le_right L hinv]
    exact Nat.cast_nonneg _
  intro N
  by_cases hN : 3 ≤ N + jh
  · let K := N + jh
    have hKs : s < K := by
      rcases hs01 with hs0 | hs1 <;> dsimp only [s] <;> omega
    have hk := stopLevel_eq hL hvK0 hscale hT hKs
    have hdepth : K - stopLevel L m 2 T K vK = s := by dsimp only [s]; omega
    let qe : ℕ → ℝ := fun i ↦ Real.exp (-depthLogCharge L vK (K - i))
    have hsum : (61 * (sizeConst * count₀) + 2) * qe (stopLevel L m 2 T K vK) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 := by
      dsimp only [qe]
      rw [hdepth, hpower, ← hcfl]
      nlinarith only [hbudget]
    have HB := HU T K vK mbar qe rfl hsum hvK15 hscale h31 hT hKs hmbar
      (by simpa only [qe, hdepth] using hstopU)
    have hmass : depthMass L mbar K = mbar * (L : ℝ) ^ (-(N : ℤ)) := by
      have hcast : ((jh : ℕ) : ℤ) = Int.log L mbar⁻¹ := by dsimp [jh]; omega
      unfold depthMass
      dsimp only [K]
      rw [Nat.cast_add, hcast]
      congr 2
      omega
    rw [chamberTunedPair, ite_eq_left hN]
    have heStar : qe (stopLevel L m 2 T K vK) = Real.exp (-depthLogCharge L vK s) := by
      dsimp only [qe]
      rw [hdepth]
    rw [heStar, hmass] at HB
    simpa only [mul_assoc] using HB
  · rw [chamberTunedPair, ite_eq_right hN]
    dsimp only
    positivity

/-- **The upper half of QCM1 Theorem 6.1 (a) for the native pair** (QED3_supplement.tex
l.4879–4883, upper bound `μ_N ≤ 2 m̄η`; its proof, Step 1, l.5385: the upper bound is Theorem
5.16 (b), l.4466–4470): in the frame of
`exists_chargeCeiling_chamberTunedPair_fst_le_terminalRate`, below a positive ceiling on `e √h`
chosen before `m̄`, `e` and `N`, every cutoff satisfies `m̄ L^{-N} + m_{0,N}(e) ≤ 2 m̄ L^{-N}`,
since the terminal factor `10⁻⁴ e_⋆^{3/4-10ε}` is at most `1` (`e_⋆ ≤ e √h ≤ 1`). Stronger than
the print in the cutoffs: every `N`, not only `N ≥ N₁(e)`. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_fst_le_mul
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hLo : Odd L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, 1 ≤ p0 → ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ N : ℕ, mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 ≤
        2 * mbar * (L : ℝ) ^ (-(N : ℤ)) := by
  intro κd hκ1 hκ2 ε hε hεbar hα p0 hp0
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  filter_upwards [exists_chargeCeiling_chamberTunedPair_fst_le_terminalRate hρ hρ1 L hLo hα0
    hα1 bE hbE hLfl κd hκ1 hκ2 ε hε hεbar hα p0 hp0] with m H
  obtain ⟨ē, hē, HU⟩ := H
  refine ⟨min ē 1, lt_min hē one_pos, fun mbar hm hm1 e he hce N ↦ ?_⟩
  have HB := HU mbar hm hm1 e he (hce.trans (min_le_left _ _)) N
  have hq : 0 < e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _)))
  have hvK : 0 ≤ -Real.log (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ)) :=
    neg_nonneg.2 (Real.log_nonpos hq.le (hce.trans (min_le_right _ _)))
  obtain ⟨d, hd, hdd⟩ : ∃ d : ℝ, d = depthLogCharge L
      (-Real.log (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ)))
      (stopDepth L m 2 (m + depthSizeExp L 2
        (-Real.log (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ))) 0)
        (-Real.log (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ)))) ∧ 0 ≤ d :=
    ⟨_, rfl, hvK.trans (le_depthLogCharge hL1.le _)⟩
  rw [← hd] at HB
  have hX1 : Real.exp (-d) ^ (3 / 4 - 10 * ε) ≤ 1 :=
    Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 hdd))
      (by linarith)
  have hη : 0 ≤ mbar * (L : ℝ) ^ (-(N : ℤ)) := by positivity
  have hX := mul_le_mul_of_nonneg_right hX1 hη
  nlinarith

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberTunedPair_fst_le_terminalRate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_chamberTunedPair_fst_le_terminalRate

/-- info:
'AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_fst_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_fst_le_mul
