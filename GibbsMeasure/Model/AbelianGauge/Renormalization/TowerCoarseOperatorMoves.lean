/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorZeroMode
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceSqrtInjective
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension
public import GibbsMeasure.Model.ChamberDirac.SampledVertex

/-!
# The coarse operator of the photon tower moves with the fluctuation

The coarse operator `𝒟(ζ)` of the photon tower depends on the fluctuation: at explicit data it
differs from its value at `ζ = 0`. At the zero terminal field and the zero character the phases
of an averaging map are `1`, so on a vector `1 ⊗ u` constant in the site the free eigenvalue
relation `𝒟(ζ) (1 ⊗ u) = d (1 ⊗ u)` holds only if the massless fine operator at the fine field of
the tower annihilates the constant vector, i.e. only if `(1 - z(x)) w(x) u = 0` at every chamber
site `x`, with `z(x)` the phase of the photon bond of `x` in the fine link field. A fluctuation
of the photon slice with a nonzero value on a link, scaled so that this phase is `-1`, breaks
the relation. This file owns:

* `AbelianGauge.towerStepPhase_zero_zero`, `AbelianGauge.towerSitePhase_one_zero_zero`: the
  phases of the tower at the zero terminal field and the zero character (one step: at every
  fluctuation);
* `AbelianGauge.towerCoarseOperator_one_ne_of_bondPhaseC_ne_one`: the criterion at one step: if
  `(1 - z(x)) (w(x) u)_α ≠ 0` at one chamber site, then `𝒟(ζ) ≠ 𝒟(0)`;
* `AbelianGauge.exists_towerCoarseOperator_one_ne`: THE INSTANCE: at the chamber spin matrices,
  the standard weights, `0 ≤ ρ < 1`, odd `L ≥ 3`, every `N`, a nonzero charge and a positive
  lattice mass there are photon coordinates `z` of the step with `𝒟(E z) ≠ 𝒟(0)`.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4439–4466) and its proof, Steps 3 and 7 (l.4517–4531,
  l.4577–4580).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

/-! ### The phases at the zero terminal field and the zero character -/

section Phase

variable (L : ℕ) [NeZero L]

/-- **The phases of an averaging map of the tower are one at the zero terminal field and the
zero character**: the photon field, the seam field and the gauge of the step are linear in
them. -/
theorem towerStepPhase_zero_zero (k N : ℕ) [NeZero N] (q : ℝ) (y : Fin 3 → ZMod (L * N)) :
    towerStepPhase L k N q 0 0 y = 1 := by
  have h : L ^ k * (L * N) = L ^ (k + 1) * N := by ring
  have hPF : chamberPhotonField L (k + 1) N (Eq.trans rfl h)
      (0 : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) = 0 := by
    have h1 := chamberPhotonField_smul L N (k + 1) (Eq.trans rfl h) 0 0
    simpa using h1
  have hB : ∀ z, chamberBlockPhase L k N q
      (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) z = 1 := fun z ↦ by
    have h1 := congrFun (chamberBlockPhase_mul L k N q 0
      (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)) z
    rw [mul_zero, chamberBlockPhase_charge_zero, smul_zero] at h1
    exact h1.symm
  have hU : ∀ z, chamberUnitGaugePhase L k N q
      (0 : (Fin 3 → ZMod (L ^ k * (L * N))) → ℝ) z = 1 := fun z ↦ by
    rw [chamberUnitGaugePhase, Pi.zero_apply, mul_zero, Circle.exp_zero, map_one]
  rw [towerStepPhase_eq L k N rfl h q 0 0]
  simp only [hPF, chamberSeamField_zero, add_zero, smul_zero, map_zero, hB, hU, inv_one, mul_one]

/-- **The site phases of the one-step tower are one at the zero terminal field and the zero
character**, at every fluctuation. -/
theorem towerSitePhase_one_zero_zero (N : ℕ) [NeZero N] (q : ℝ) (ζ : TowerFluct (Fin 3) L N 1)
    (x : Fin 3 → ZMod (towerSize L N 1)) : towerSitePhase L 1 N q 0 0 ζ x = 1 := by
  have h1 : towerSitePhase L 1 N q 0 0 ζ x =
      towerStepPhase L 0 N q 0 0 (towerBlockMap L 0 (L * N) (siteCast (towerSize_succ' 0) x)) :=
    (congrFun (towerSitePhase_succ L 0 N q 0 0 ζ) x).trans (mul_one _)
  rw [h1, towerStepPhase_zero_zero]

end Phase

/-! ### The criterion at one step -/

section Criterion

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The coarse operator of the one-step tower differs from its value at zero fluctuation where
a photon bond carries a phase** (QED3_supplement.tex l.4517–4531, l.4577–4580): for a Hermitian
spin family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1` and `m > 0`, at the zero terminal
field and the zero character: if at one chamber site `x` and one spin index `α` the number
`(1 - z(x)) (w(x) u)_α` is not zero - `z(x)` the phase of the photon bond of `x` in the fine
link field at the fluctuation `ζ`, `w(x)` its hopping block - then `𝒟(ζ) ≠ 𝒟(0)`. -/
theorem towerCoarseOperator_one_ne_of_bondPhaseC_ne_one (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) (N : ℕ) [NeZero N] (q : ℝ) {m : ℝ} (hm : 0 < m)
    (ζ : TowerFluct (Fin 3) L N 1) (u : s → ℂ)
    (x : (Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3)) (α : s)
    (hx : (1 - bondPhaseC (n := 2) (ZMod.torusCast (towerSize L N 1))
        (towerSeamLinkField L 1 N q 0 0 ζ) x (Fin.last (2 + 1))) *
      (bondHopping γ w ρ x.2 (Fin.last (2 + 1)) *ᵥ u) α ≠ 0) :
    towerCoarseOperator L γ w ρ 1 N q 0 m 0 ζ ≠ towerCoarseOperator L γ w ρ 1 N q 0 m 0 0 := by
  intro hD
  have hlift : ∀ ξ : TowerFluct (Fin 3) L N 1,
      blockLiftUnits (s := s)
          (fun x : (Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3) ↦
            towerBlockMap L 1 N x.1)
          (fun x ↦ towerSitePhase L 1 N q 0 0 ξ x.1) *ᵥ
        (fun e : (Fin 3 → ZMod N) × s ↦ u e.2) =
      fun a : ((Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3)) × s ↦ u a.2 := fun ξ ↦ by
    funext a
    rw [blockLiftUnits_mulVec_apply]
    simp [towerSitePhase_one_zero_zero]
  have hz0 : towerSeamLinkField L 1 N q 0 0 0 = fun _ ↦ 1 := by
    have hf : (fun l ↦ (towerField (Fin 3) L 1 N 0 0 l : ℂ)) +
        chamberSeamField (towerSize L N 1) 0 = 0 := by
      rw [towerField_zero, chamberSeamField_zero, add_zero]
      funext l
      simp
    rw [towerSeamLinkField, hf, linkPhaseC_zero]
  have h0 := towerCoarseOperator_mulVec_eq_smul_of_sum_bondDifferenceC_mulVec_eq_zero L γ w ρ hγ
    hw0 hwb hρ hL le_rfl N q 0 hm 0 0 (v := fun e : (Fin 3 → ZMod N) × s ↦ u e.2) (by
      rw [hlift, hz0]
      exact sum_bondDifferenceC_one_mulVec_const _ γ w ρ u)
  rw [← hD] at h0
  have h1 := sum_bondDifferenceC_mulVec_eq_zero_of_towerCoarseOperator_mulVec_eq_smul L γ w ρ hγ
    hw0 hwb hρ hL le_rfl N q 0 hm 0 ζ h0
  rw [hlift] at h1
  have h2 := congrFun h1 (x, α)
  rw [sum_bondDifferenceC_mulVec_const_apply] at h2
  exact hx h2

end Criterion

/-! ### The instance -/

section Instance

open Extraction

variable (L : ℕ) [NeZero L]

/-- **The coarse operator of the photon tower moves with the fluctuation** (QED3_supplement.tex
l.4439–4447: `𝒟(ζ)` is a function of the fluctuation): at the chamber spin matrices and the
standard weights, for `0 ≤ ρ < 1`, odd `L ≥ 3`, every coarse side `N`, a nonzero charge, a
positive lattice mass and every orthonormal basis of the block kernel, there are photon
coordinates `z` of the step such that the coarse operator of the one-step tower at the zero
terminal field, the zero character and the fluctuation `E z` differs from its value at zero
fluctuation. -/
theorem exists_towerCoarseOperator_one_ne (hLodd : Odd L) (hL3 : 3 ≤ L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ < 1) (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0) {m : ℝ} (hm : 0 < m) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ,
      towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N q 0 m 0
          (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0) ≠
        towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N q 0 m 0 0 := by
  classical
  have hL : 1 < L := by omega
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  -- a noncentral face, hence nonzero coordinates
  have hne : Nonempty (NoncentralFace (Fin 3) L N) := by
    rw [← Fintype.card_pos_iff]
    have hcard := card_noncentralFace (ι := Fin 3) (L := L) (N := N) hLodd
    rw [Fintype.card_fin] at hcard
    norm_num at hcard
    have hN0 : 0 < N ^ 3 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne N)) 3
    have h9 : N ^ 3 * 9 ≤ N ^ 3 * L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    linarith
  obtain ⟨f₀⟩ := hne
  have hz₀ : (Pi.single (Sum.inr f₀) 1 :
      (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) ≠ 0 := fun h ↦ by
    have h1 := congrFun h (Sum.inr f₀)
    simp at h1
  -- the fine field of the tower at these coordinates, and a link on which it does not vanish
  have hT : ∀ z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ,
      towerField (Fin 3) L 1 N 0 (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0) =
        sliceSqrt (Fin 3) L N 0 *ᵥ (sliceBasis N bE *ᵥ z) := fun z ↦ by
    rw [towerField_one_cons, map_zero, zero_add]
  have hsm : ∀ t : ℝ, sliceSqrt (Fin 3) L N 0 *ᵥ (sliceBasis N bE *ᵥ
      (t • (Pi.single (Sum.inr f₀) 1 :
        (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ))) =
      t • (sliceSqrt (Fin 3) L N 0 *ᵥ (sliceBasis N bE *ᵥ
        (Pi.single (Sum.inr f₀) 1 :
          (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ))) := fun t ↦ by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hF0 : towerField (Fin 3) L 1 N 0 (TowerFluct.cons (sliceBasis N bE *ᵥ
      (Pi.single (Sum.inr f₀) 1 :
        (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ)) 0) ≠ 0 := fun h ↦
    sliceSqrt_mulVec_sliceBasis_mulVec_ne_zero (N := N) hLodd 0 bE hz₀ ((hT _).symm.trans h)
  obtain ⟨⟨y, ν⟩, hl⟩ := Function.ne_iff.1 hF0
  have key : ∀ t : ℝ, towerField (Fin 3) L 1 N 0 (TowerFluct.cons (sliceBasis N bE *ᵥ
      (t • (Pi.single (Sum.inr f₀) 1 :
        (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ))) 0) ⟨y, ν⟩ =
      t * towerField (Fin 3) L 1 N 0 (TowerFluct.cons (sliceBasis N bE *ᵥ
        (Pi.single (Sum.inr f₀) 1 :
          (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ)) 0) ⟨y, ν⟩ := fun t ↦
    congrFun ((hT _).trans ((hsm t).trans (congrArg (t • ·) (hT _).symm))) ⟨y, ν⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, towerField (Fin 3) L 1 N 0 (TowerFluct.cons (sliceBasis N bE *ᵥ
      (Pi.single (Sum.inr f₀) 1 :
        (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ)) 0) ⟨y, ν⟩ = c := ⟨_, rfl⟩
  rw [hc] at hl key
  have hc0 : c ≠ 0 := hl
  -- the chamber site over that link, with the bond along `+e_ν`
  obtain ⟨r, hr0, hr1⟩ : ∃ r : SignedPerm (Fin 3), r.right 0 = ν ∧ r.left (r.right 0) = 1 :=
    ⟨⟨1, Equiv.swap 0 ν⟩, Equiv.swap_apply_left 0 ν, rfl⟩
  have hr1' : r.left ν = 1 := hr0 ▸ hr1
  -- its hopping block does not annihilate a nonzero spinor
  have hρ2 : ((1 : ℂ) - ρ * ρ) ≠ 0 := by
    have h1 : ((1 : ℂ) - ρ * ρ) = ((1 - ρ * ρ : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
    exact Complex.ofReal_ne_zero.2 (by nlinarith)
  have hinj : ∀ u : Fin 2 ⊕ Fin 2 → ℂ,
      ((ρ : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) - chamberGamma ν) *ᵥ u = 0 →
        u = 0 := fun u hu ↦ by
    have h1 : chamberGamma ν *ᵥ u = (ρ : ℂ) • u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu
      exact hu.symm
    have h2 : u = ((ρ : ℂ) * ρ) • u := by
      calc u = (chamberGamma ν * chamberGamma ν) *ᵥ u := by
            rw [chamberGamma_mul_self, Matrix.one_mulVec]
        _ = ((ρ : ℂ) * ρ) • u := by
            rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul]
    have h3 : ((1 : ℂ) - ρ * ρ) • u = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left hρ2
  have hu1 : (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℂ)) ≠ 0 := fun h ↦
    one_ne_zero (congrFun h (Sum.inl 0))
  have hhop : bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last (2 + 1)) *ᵥ
      (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℂ)) ≠ 0 := fun h0 ↦ by
    rw [bondHopping_last_eq chamberGamma _ ρ hr0 hr1, Matrix.smul_mulVec] at h0
    have h1 := (smul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2
      (div_pos (standardWeights_pos (Fin.last (2 + 1))) two_pos).ne')
    simp only [Units.val_one, Int.cast_one, one_smul] at h1
    exact hu1 (hinj _ h1)
  obtain ⟨α, hα⟩ := Function.ne_iff.1 hhop
  -- the coordinates scaled so that the phase of the bond is `-1`
  refine ⟨(Real.pi / (q * c)) • Pi.single (Sum.inr f₀) 1, ?_⟩
  have hval : towerField (Fin 3) L 1 N 0 (TowerFluct.cons (sliceBasis N bE *ᵥ
      ((Real.pi / (q * c)) • (Pi.single (Sum.inr f₀) 1 :
        (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ))) 0) ⟨y, ν⟩ = Real.pi / q := by
    rw [key]
    field_simp
  have hexp : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
    push_cast
    field_simp
  have hphase : bondPhaseC (n := 2) (ZMod.torusCast (towerSize L N 1))
      (towerSeamLinkField L 1 N q 0 0 (TowerFluct.cons (sliceBasis N bE *ᵥ
        ((Real.pi / (q * c)) • (Pi.single (Sum.inr f₀) 1 :
          (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ))) 0)) (y, r)
      (Fin.last (2 + 1)) = -1 := by
    rw [bondPhaseC_last]
    simp only [bondLink, hr0, hr1', ite_true]
    rw [towerSeamLinkField, linkPhaseC_linkEquiv]
    simp only [chamberSeamField_zero, add_zero]
    rw [hval, hexp, Complex.exp_pi_mul_I]
  refine towerCoarseOperator_one_ne_of_bondPhaseC_ne_one L chamberGamma _ ρ hγ
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL N q hm _
    (fun _ ↦ 1) (y, r) α ?_
  rw [hphase]
  exact mul_ne_zero (by norm_num) hα

end Instance

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerCoarseOperator_one_ne_of_bondPhaseC_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_one_ne_of_bondPhaseC_ne_one

/-- info:
'AbelianGauge.exists_towerCoarseOperator_one_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_towerCoarseOperator_one_ne
