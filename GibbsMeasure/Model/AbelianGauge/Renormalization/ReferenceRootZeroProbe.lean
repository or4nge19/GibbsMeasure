/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.HermiteZeroVariance
public import GibbsMeasure.Model.AbelianGauge.ReferenceCellCurvature
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailProbeSets
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The reference roots at a vanishing lattice probe

QED3.tex 31a47c5 treats the vanishing lattice probe apart: its probe sets are empty and
`d_sep = ∞` (l.17293–17294), all marked derivatives vanish (l.18547–18548, l.18759–18760), and in
the proof of prop:interacting-mixed-logarithm `𝒢 = 0` and the first separation error is read as
zero (l.19024–19026). This file proves that case of thm:interacting-reference-error
(eq:interacting-Theta-bound, l.19335–19345) in the form of the reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`): if one copy `ĉ_c` of the
placed probe vanishes, every copy vanishes, the cell samples `d â_c` and the probe variance `v_η`
vanish, the coefficients `c_m = N_0^{(m)}(0)` vanish (the free logarithm does not see the marks),
and the reference root `Θ_m^{(0)}` (eq:interacting-reference-error, l.17907–17913) is zero. The
frame itself is applied only at a nonzero lattice probe, where its probe-set premises hold
(`referenceTail_probeSets_nonempty_admittedPlacement`); none of its premises changes.

* `AbelianGauge.referenceCellSample_eq_zero_of_periodizedSource_eq_zero`: a vanishing copy has the
  zero cell sample (`coboundary_periodizedSource`).
* `AbelianGauge.latticeVariance_eq_zero_of_periodizedSource_eq_zero`: and the zero probe variance
  (`normSq_referenceCellSample`).
* `AbelianGauge.referenceRoot_eq_zero_of_periodizedSource_eq_zero`: the reference roots of every
  order `m ≥ 1` at the coefficient `0` vanish.
* `AbelianGauge.forall_order_referenceRoot_le_of_copy_eq_zero`: the conclusion of the reference
  frame at a vanishing lattice probe.
* `AbelianGauge.centeredDiff_neg`, `AbelianGauge.centeredDiff_comm`: centred differences are odd
  in the function and commute.
* `AbelianGauge.forall_order_referenceRoot_le_of_copy_eq_zero_witness`: a NONZERO smooth
  antisymmetric two-form of compact support whose lattice probe vanishes (a co-closed form), at
  which every hypothesis of the previous statement holds.

## References

* QED3.tex 31a47c5: l.17144–17156, l.17254, l.17293–17294, l.17907–17913, l.18547–18548,
  l.18759–18760, l.19024–19026, l.19335–19345.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain LatticeGauge
open scoped ContDiff

namespace AbelianGauge

/-- **The cell sample of a vanishing copy vanishes** (QED3.tex 31a47c5 eq:cells-source-curvature
periodized, l.17144–17146 and l.17254: `d â_c` is the periodized plaquette sample): on the torus
`(ℤ/n)³`, for a continuous probe `β` supported in `‖y - z‖ ≤ r` and `η > 0`, if the periodized
source of the copy of `β` placed at `v` in the cell `c` vanishes on every link, the periodized
plaquette sample `referenceCellSample n p η v β c` is zero (`coboundary_periodizedSource`). -/
theorem referenceCellSample_eq_zero_of_periodizedSource_eq_zero
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, Continuous (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) (n p : ℕ)
    (v : ProbeSpace) (c : Fin 3 → ℕ)
    (h0 : ∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3), periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) = 0) :
    referenceCellSample n p η v β c = 0 := by
  have hS : ⇑(periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)) = 0 := by
    funext b
    obtain ⟨l, rfl⟩ := LatticeLink.equivCubicalCell.surjective b
    exact h0 l
  have h := coboundary_periodizedSource (m := fun _ ↦ n) hη
    (continuous_referenceCellForm hβ p η v c) (referenceCellForm_support hsupp p η v c)
  rw [hS, map_zero] at h
  refine Finsupp.ext fun b ↦ ?_
  have hb := congrFun h b
  rw [Pi.zero_apply] at hb
  rw [Finsupp.coe_zero, Pi.zero_apply]
  exact hb.symm

/-- **A vanishing copy has zero probe variance** (QED3.tex 31a47c5 l.17254, `v_η = ‖d â‖²`): for
a smooth probe `β` supported in `‖y - z‖ ≤ r`, placed on the mesh at `η w`, on a torus of physical
side `n η > 2(r + 2η)`, if the periodized source of one copy vanishes on every link then
`v_η = 0` (`normSq_referenceCellSample`). -/
theorem latticeVariance_eq_zero_of_periodizedSource_eq_zero
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hfit : 2 * (r + η + η) < η * n) (p : ℕ) (w : ProbeLattice) (c : Fin 3 → ℕ)
    (h0 : ∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3), periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η (latticePoint η w) β c) (LatticeLink.equivCubicalCell l) = 0) :
    latticeVariance η β = 0 := by
  rw [← normSq_referenceCellSample hβ hsupp hη hfit p w c,
    referenceCellSample_eq_zero_of_periodizedSource_eq_zero (fun μ ν ↦ (hβ μ ν).continuous)
      hsupp hη n p _ c h0]
  simp [RandomField.normSq]

/-- **The reference roots of a vanishing lattice probe vanish** (QED3.tex 31a47c5
eq:interacting-reference-error l.17907–17913 at a zero lattice probe, l.17293–17294): on the
reference torus `(ℤ/n)³`, `n η > 2(r + 2η)`, for a smooth probe `β` supported in `‖y - z‖ ≤ r`
placed at `η w`, if the periodized source of one copy vanishes on every link, then for every
order `m ≥ 1` the root at the coefficient `0` is zero: every copy vanishes
(`periodizedSource_referenceCellForm_eq_zero_iff`), so every `X_c = ⟨d â_c, F⟩` is `0`, `v_η = 0`,
`H_m(0; 0) = 0` (`scaledHermite_zero_variance`) and the product over the `(2L)³` cells is `0`. -/
theorem referenceRoot_eq_zero_of_periodizedSource_eq_zero {n p L : ℕ} [NeZero n] [NeZero L]
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) {η : ℝ} (hη : 0 < η) (e : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (hfit : 2 * (r + η + η) < η * n)
    (wl : ProbeLattice) (c₀ : Fin 3 → ℕ)
    (h0 : ∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3), periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η (latticePoint η wl) β c₀) (LatticeLink.equivCubicalCell l) = 0)
    {d : ℕ} (hd : d ≠ 0) :
    referenceRoot n p L w ρ μ q η e 0 (latticePoint η wl) β d = 0 := by
  have hall : ∀ c, referenceCellSample n p η (latticePoint η wl) β c = 0 := fun c ↦
    referenceCellSample_eq_zero_of_periodizedSource_eq_zero (fun μ ν ↦ (hβ μ ν).continuous)
      hsupp hη n p _ c ((periodizedSource_referenceCellForm_eq_zero_iff p η _ β c).2
        ((periodizedSource_referenceCellForm_eq_zero_iff p η _ β c₀).1 h0))
  have hv : latticeVariance η β = 0 :=
    latticeVariance_eq_zero_of_periodizedSource_eq_zero hβ hsupp hη hfit p wl c₀ h0
  have hL : 0 < 2 * L := Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne L))
  have hprod : referenceProduct n p L w ρ μ q η e 0 (latticePoint η wl) β d = 0 := by
    have h : ∀ F : CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 2 → ℝ,
        ∏ a : Fin 3 → Fin (2 * L), (e⁻¹ ^ d * scaledHermite d (latticeVariance η β)
          (RandomField.pairing (referenceCellSample n p η (latticePoint η wl) β fun i ↦ a i) F)
            - 0) = 0 := fun F ↦
      Finset.prod_eq_zero (Finset.mem_univ fun _ ↦ ⟨0, hL⟩) (by
        rw [hall, hv, RandomField.pairing_zero_left, scaledHermite_zero_variance, zero_pow hd,
          mul_zero, sub_zero])
    rw [referenceProduct]
    simp only [h, integral_zero]
  have hN : (1 / ((2 * L : ℕ) : ℝ) ^ 3) ≠ 0 :=
    one_div_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.2 hL.ne'))
  rw [referenceRoot, hprod, abs_zero, Real.zero_rpow hN]

/-- **The reference frame's conclusion at a vanishing lattice probe** (QED3.tex 31a47c5
thm:interacting-reference-error, eq:interacting-Theta-bound l.19335–19345, in the case the print
sets apart at l.17293–17294, l.18547–18548 and l.19024–19026), a THEOREM in the form of the
conclusion of `exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`, with the
facts it uses as hypotheses. STRONGER THAN THE PRINT, said first: every order `m ≥ 1`, not only
`m = 2, 4`, and the root is `0`. On the reference torus `(ℤ/n)³`, `n η > 2(r + 2η)`, for a smooth
probe `β` supported in `‖y - z‖ ≤ r` placed at `η w`, copies `ĉ_c = κ S_c` (`κ ≠ 0`, `S_c` the
periodized source of `referenceCellForm p η (η w) β c`; the frame's `κ = e⁻¹ L^{-k/2}`) of which
one vanishes, a free logarithm `ℓ_0` that does not depend on the mark at the zero copy
(l.18759–18760: "there is no mark dependence"), and `r_t ≥ 0`, `κ̄_1 ≥ 0`,
`0 ≤ λ ≤ κ̄_1^s`: for every order `m ≥ 1` and `c_m = (e^{ℓ_0(ĉ_{c₁})})^{(m)}(0)`,
`Θ_m^{(0)} ≤ m! r_t^{-m} (2 e κ̄_1^s + λ) ≤ 8 m! r_t^{-m} κ̄_1^s`. -/
theorem forall_order_referenceRoot_le_of_copy_eq_zero {n p L : ℕ} [NeZero n] [NeZero L]
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) {η : ℝ} (hη : 0 < η) (e : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (hfit : 2 * (r + η + η) < η * n)
    (wl : ProbeLattice) {κ : ℝ} (hκ : κ ≠ 0)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = κ * periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l))
    {c' : Fin 3 → ℕ} (hz : ĉ c' = 0)
    (ℓ₀ : (LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ) → ℂ → ℂ) (hℓ₀ : ∀ s, ℓ₀ 0 s = ℓ₀ 0 0)
    (c₁ : Fin 3 → ℕ) {rt κ₁ sκ ν : ℝ} (hrt : 0 ≤ rt) (hκ₁ : 0 ≤ κ₁) (hν0 : 0 ≤ ν)
    (hν : ν ≤ κ₁ ^ sκ) :
    ∀ dd : ℕ, dd ≠ 0 → ∀ c₀ : ℝ,
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) 0 →
      referenceRoot n p L w ρ μ q η e c₀ (latticePoint η wl) β dd ≤
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
          8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  intro dd hdd c₀ hc₀
  have h' : ∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3), periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η (latticePoint η wl) β c') (LatticeLink.equivCubicalCell l) = 0 :=
    fun l ↦ by
      have h1 := congrFun hz l
      rw [hĉ, Pi.zero_apply] at h1
      exact (mul_eq_zero.1 h1).resolve_left hκ
  have hS : ∀ c (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)), periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l) = 0 :=
    fun c ↦ (periodizedSource_referenceCellForm_eq_zero_iff p η _ β c).2
      ((periodizedSource_referenceCellForm_eq_zero_iff p η _ β c').1 h')
  have hc₁ : ĉ c₁ = 0 := funext fun l ↦ by rw [hĉ, hS c₁ l, mul_zero, Pi.zero_apply]
  have hconst : (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) = fun _ ↦ Complex.exp (ℓ₀ 0 0) := by
    funext sκ
    rw [hc₁, hℓ₀]
  have hc0 : c₀ = 0 := by
    rw [hconst, iteratedDeriv_const] at hc₀
    simpa [hdd] using hc₀
  subst hc0
  rw [referenceRoot_eq_zero_of_periodizedSource_eq_zero w ρ μ q hη e hβ hsupp hfit wl c₁ (hS c₁)
    hdd]
  have hK : 0 ≤ κ₁ ^ sκ := Real.rpow_nonneg hκ₁ sκ
  have hA : 0 ≤ (dd.factorial : ℝ) / rt ^ dd := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hrt dd)
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h6 : Real.exp 1 * κ₁ ^ sκ ≤ 3 * κ₁ ^ sκ := mul_le_mul_of_nonneg_right he3 hK
  refine ⟨mul_nonneg hA (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le) hK)
    hν0), ?_⟩
  calc (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν)
      ≤ (dd.factorial : ℝ) / rt ^ dd * (8 * κ₁ ^ sκ) :=
        mul_le_mul_of_nonneg_left (by linarith) hA
    _ = 8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by ring

/-- **The centred difference is odd in the function**: `δ_{η,μ}(-g) = -δ_{η,μ} g`. -/
theorem centeredDiff_neg (η : ℝ) (μ : Fin 3) (g : ProbeSpace → ℝ) :
    centeredDiff η μ (-g) = -centeredDiff η μ g := by
  funext y
  simp only [centeredDiff, Pi.neg_apply]
  ring

/-- **Centred differences commute**: `δ_{η,μ} δ_{η,ν} g = δ_{η,ν} δ_{η,μ} g` (the four sample
points `y ± ηe_μ/2 ± ηe_ν/2` are the same). -/
theorem centeredDiff_comm (η : ℝ) (μ ν : Fin 3) (g : ProbeSpace → ℝ) :
    centeredDiff η μ (centeredDiff η ν g) = centeredDiff η ν (centeredDiff η μ g) := by
  funext y
  simp only [centeredDiff]
  rw [add_right_comm y ((η / 2) • unitVec μ) ((η / 2) • unitVec ν),
    sub_right_comm y ((η / 2) • unitVec μ) ((η / 2) • unitVec ν),
    show y + (η / 2) • unitVec μ - (η / 2) • unitVec ν =
      y - (η / 2) • unitVec ν + (η / 2) • unitVec μ by abel,
    show y - (η / 2) • unitVec μ + (η / 2) • unitVec ν =
      y + (η / 2) • unitVec ν - (η / 2) • unitVec μ by abel]
  ring

/-- **Witness at non-constant data** for `forall_order_referenceRoot_le_of_copy_eq_zero`: a
NONZERO smooth antisymmetric two-form of compact support whose lattice probe vanishes, so the case
of a vanishing lattice probe is not only the probe `β = 0`. With `φ` the smooth bump at `0`
(radii `1`, `2`), `η = 4` and `D_κ = δ_{η,κ} φ`, the co-closed form `β_{01} = D_2`,
`β_{02} = -D_1`, `β_{12} = D_0` (antisymmetric) has the smooth potential
`a'_ν = -∑_{μ ≠ ν} δ_μ β_{μν} = 0` (`centeredDiff_comm`), so every copy has the zero periodized
source on every torus, while `β_{01}(2e_2) = -1/4`. At this probe, on `(ℤ/8)³`
(`8 · 4 > 2(4 + 2 · 4)`), with the copies `ĉ_c = S_c`, the free logarithm
`ℓ_0(ĉ)(s) = s ∑_l ĉ(l)`, `r_t = κ̄_1 = s = 1`, `λ = 1/2`, every hypothesis holds and the
conclusion holds for every order and every coefficient equation. -/
theorem forall_order_referenceRoot_le_of_copy_eq_zero_witness :
    ∃ β : Fin 3 → Fin 3 → ProbeSpace → ℝ, β ≠ 0 ∧ (∀ μ ν, β ν μ = -β μ ν) ∧
      (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) ∧ (∀ μ ν y, β μ ν y ≠ 0 → ‖y - 0‖ ≤ 4) ∧
      (∀ (n p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ) (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)),
        periodizedSource (fun _ ↦ n) 4 (referenceCellForm p 4 v β c)
          (LatticeLink.equivCubicalCell l) = 0) ∧
      ∀ (w : Fin 4 → ℝ) (ρ μ q e : ℝ) (dd : ℕ), dd ≠ 0 → ∀ c₀ : ℝ,
        (c₀ : ℂ) = iteratedDeriv dd (fun s : ℂ ↦ Complex.exp (s *
          ∑ l : LatticeLink (Fin 3 → ZMod 8) (Fin 3), ((periodizedSource (fun _ ↦ 8) 4
            (referenceCellForm 1 4 (latticePoint 4 0) β 0) (LatticeLink.equivCubicalCell l) :
              ℝ) : ℂ))) 0 →
        referenceRoot 8 1 1 w ρ μ q 4 e c₀ (latticePoint 4 0) β dd ≤
            (dd.factorial : ℝ) / 1 ^ dd * (2 * Real.exp 1 * 1 ^ (1 : ℝ) + 1 / 2) ∧
          (dd.factorial : ℝ) / 1 ^ dd * (2 * Real.exp 1 * 1 ^ (1 : ℝ) + 1 / 2) ≤
            8 * (dd.factorial : ℝ) / 1 ^ dd * 1 ^ (1 : ℝ) := by
  let φ : ContDiffBump (0 : ProbeSpace) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin 3 → Fin 3 → ProbeSpace → ℝ, β = fun μ ν ↦
      if μ = 0 ∧ ν = 1 then centeredDiff 4 2 φ else if μ = 1 ∧ ν = 0 then -centeredDiff 4 2 φ
      else if μ = 0 ∧ ν = 2 then -centeredDiff 4 1 φ else if μ = 2 ∧ ν = 0 then
        centeredDiff 4 1 φ else if μ = 1 ∧ ν = 2 then centeredDiff 4 0 φ
      else if μ = 2 ∧ ν = 1 then -centeredDiff 4 0 φ else 0 := ⟨_, rfl⟩
  have e01 : β 0 1 = centeredDiff 4 2 φ := by rw [hβ]; simp
  have e10 : β 1 0 = -centeredDiff 4 2 φ := by rw [hβ]; simp
  have e02 : β 0 2 = -centeredDiff 4 1 φ := by rw [hβ]; simp
  have e20 : β 2 0 = centeredDiff 4 1 φ := by rw [hβ]; simp
  have e12 : β 1 2 = centeredDiff 4 0 φ := by rw [hβ]; simp
  have e21 : β 2 1 = -centeredDiff 4 0 φ := by rw [hβ]; simp
  have h0 : probePotential 4 β 0 = 0 := by
    funext y
    simp only [probePotential, Pi.zero_apply, neg_eq_zero]
    rw [show (Finset.univ.filter fun μ : Fin 3 ↦ μ ≠ 0) = {1, 2} by decide,
      Finset.sum_pair (by decide), e10, e20, centeredDiff_neg, centeredDiff_comm 4 2 1,
      Pi.neg_apply, neg_add_cancel]
  have h1 : probePotential 4 β 1 = 0 := by
    funext y
    simp only [probePotential, Pi.zero_apply, neg_eq_zero]
    rw [show (Finset.univ.filter fun μ : Fin 3 ↦ μ ≠ 1) = {0, 2} by decide,
      Finset.sum_pair (by decide), e01, e21, centeredDiff_neg, centeredDiff_comm 4 2 0,
      Pi.neg_apply, add_neg_cancel]
  have h2 : probePotential 4 β 2 = 0 := by
    funext y
    simp only [probePotential, Pi.zero_apply, neg_eq_zero]
    rw [show (Finset.univ.filter fun μ : Fin 3 ↦ μ ≠ 2) = {0, 1} by decide,
      Finset.sum_pair (by decide), e02, e12, centeredDiff_neg, centeredDiff_comm 4 1 0,
      Pi.neg_apply, neg_add_cancel]
  have hpot : ∀ ν, probePotential 4 β ν = 0 := fun ν ↦ by
    fin_cases ν
    exacts [h0, h1, h2]
  have htr : ∀ (w : ProbeSpace) (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ),
      (∀ ν, probePotential 4 γ ν = 0) → ∀ ν, probePotential 4 (translateForm w γ) ν = 0 :=
    fun w γ h ν ↦ by
      rw [probePotential_translateForm, h ν]
      rfl
  have hlayer : ∀ (p : ℕ) (μ : Fin 3) (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ),
      ∃ w, wallLayer p (4 / 2) 0 μ γ = translateForm w γ := fun p μ γ ↦
    ⟨_, by unfold wallLayer; exact ite_eq_left (by simp)⟩
  have hcopy : ∀ (p : ℕ) (v : ProbeSpace) ν,
      probePotential 4 (referenceCellForm p 4 v β 0) ν = 0 := by
    intro p v
    obtain ⟨w0, hw0⟩ := hlayer p 0 (translateForm v β)
    obtain ⟨w1, hw1⟩ := hlayer p 1 (translateForm w0 (translateForm v β))
    obtain ⟨w2, hw2⟩ := hlayer p 2 (translateForm w1 (translateForm w0 (translateForm v β)))
    rw [referenceCellForm, wallForm, hw0, hw1, hw2]
    exact htr _ _ (htr _ _ (htr _ _ (htr _ _ hpot)))
  have hsrc : ∀ (p : ℕ) (v : ProbeSpace), probeSource 4 (referenceCellForm p 4 v β 0) = 0 :=
    fun p v ↦ by
      funext b
      simp only [probeSource, hcopy p v, Pi.zero_apply]
      simp [cubeAverage]
  have hper : ∀ (n p : ℕ) (v : ProbeSpace) (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)),
      periodizedSource (fun _ ↦ n) 4 (referenceCellForm p 4 v β 0)
        (LatticeLink.equivCubicalCell l) = 0 := by
    intro n p v l
    have hz : periodizedSource (fun _ ↦ n) 4 (referenceCellForm p 4 v β 0) = 0 := by
      unfold periodizedSource
      split_ifs with hfin
      · have hz' : Finsupp.ofSupportFinite _ hfin = 0 := by
          ext x
          simp [Finsupp.ofSupportFinite_coe, hsrc p v]
        rw [hz', Finsupp.mapDomain_zero]
      · rfl
    rw [hz, Finsupp.coe_zero, Pi.zero_apply]
  have hall : ∀ (n p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ)
      (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)), periodizedSource (fun _ ↦ n) 4
        (referenceCellForm p 4 v β c) (LatticeLink.equivCubicalCell l) = 0 :=
    fun n p v c ↦ (periodizedSource_referenceCellForm_eq_zero_iff p 4 v β c).2 (hper n p v)
  have hφs : ∀ y, φ y ≠ 0 → ‖y - 0‖ ≤ 2 := fun y hy ↦ by
    by_contra h
    exact hy (φ.zero_of_le_dist (by rw [dist_eq_norm]; exact (not_le.1 h).le))
  have hD : ∀ (κ : Fin 3) (y : ProbeSpace), centeredDiff 4 κ φ y ≠ 0 → ‖y - 0‖ ≤ 4 :=
    fun κ y hy ↦ by
      by_contra h
      exact hy (centeredDiff_eq_zero_of_far hφs (by norm_num) κ (by linarith [not_le.1 h]))
  have hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - 0‖ ≤ 4 := by
    intro μ ν y hy
    rw [hβ] at hy
    dsimp only at hy
    split_ifs at hy
    · exact hD 2 y hy
    · exact hD 2 y fun h ↦ hy (by rw [Pi.neg_apply, h, neg_zero])
    · exact hD 1 y fun h ↦ hy (by rw [Pi.neg_apply, h, neg_zero])
    · exact hD 1 y hy
    · exact hD 0 y hy
    · exact hD 0 y fun h ↦ hy (by rw [Pi.neg_apply, h, neg_zero])
    · exact absurd rfl hy
  have hcd : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) := by
    intro μ ν
    rw [hβ]
    dsimp only
    split_ifs
    · exact contDiff_centeredDiff φ.contDiff 4 2
    · exact (contDiff_centeredDiff φ.contDiff 4 2).neg
    · exact (contDiff_centeredDiff φ.contDiff 4 1).neg
    · exact contDiff_centeredDiff φ.contDiff 4 1
    · exact contDiff_centeredDiff φ.contDiff 4 0
    · exact (contDiff_centeredDiff φ.contDiff 4 0).neg
    · exact contDiff_const
  have hanti : ∀ μ ν, β ν μ = -β μ ν := by
    intro μ ν
    rw [hβ]
    fin_cases μ <;> fin_cases ν <;> simp
  have hne : β ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun (congrFun h 0) 1) ((4 / 2 : ℝ) • unitVec 2)
    rw [e01] at h1
    simp only [centeredDiff, sub_self, Pi.zero_apply] at h1
    have hfar : φ.rOut ≤ dist ((4 / 2 : ℝ) • unitVec 2 + (4 / 2 : ℝ) • unitVec 2) 0 := by
      change (2 : ℝ) ≤ _
      rw [dist_eq_norm, sub_zero, ← two_smul ℝ ((4 / 2 : ℝ) • unitVec 2), norm_smul, norm_smul,
        norm_unitVec]
      norm_num
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le),
      φ.zero_of_le_dist hfar] at h1
    norm_num at h1
  refine ⟨β, hne, hanti, hcd, hsupp, hall, fun w ρ μ q e dd hdd c₀ hc₀ ↦ ?_⟩
  exact forall_order_referenceRoot_le_of_copy_eq_zero (n := 8) (p := 1) (L := 1) w ρ μ q
    (by norm_num) e hcd hsupp (by norm_num) 0 one_ne_zero
    (fun c l ↦ periodizedSource (fun _ ↦ 8) 4 (referenceCellForm 1 4 (latticePoint 4 0) β c)
      (LatticeLink.equivCubicalCell l))
    (fun c l ↦ (one_mul _).symm) (c' := 0) (funext fun l ↦ hall 8 1 _ 0 l)
    (fun ĉ₀ s ↦ s * ∑ l, (ĉ₀ l : ℂ)) (fun s ↦ by simp) 0 (rt := 1) (κ₁ := 1) (sκ := 1)
    (ν := 1 / 2) zero_le_one zero_le_one (by norm_num) (by rw [Real.one_rpow]; norm_num) dd hdd
    c₀ hc₀

end AbelianGauge

/-- info: 'AbelianGauge.referenceCellSample_eq_zero_of_periodizedSource_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceCellSample_eq_zero_of_periodizedSource_eq_zero

/-- info: 'AbelianGauge.latticeVariance_eq_zero_of_periodizedSource_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.latticeVariance_eq_zero_of_periodizedSource_eq_zero

/-- info: 'AbelianGauge.referenceRoot_eq_zero_of_periodizedSource_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceRoot_eq_zero_of_periodizedSource_eq_zero

/-- info: 'AbelianGauge.forall_order_referenceRoot_le_of_copy_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.forall_order_referenceRoot_le_of_copy_eq_zero

/-- info: 'AbelianGauge.centeredDiff_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.centeredDiff_neg

/-- info: 'AbelianGauge.centeredDiff_comm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.centeredDiff_comm

/-- info: 'AbelianGauge.forall_order_referenceRoot_le_of_copy_eq_zero_witness' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.forall_order_referenceRoot_le_of_copy_eq_zero_witness
