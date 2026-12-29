/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCopySeparation

/-!
# The separation premises of the reference frame's tail at the placed probe cells

The tail of the reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`,
`ReferenceRootFlowStopOrders.lean`) asks `d_sep ≤ d(c, c')` for the distance `d` of distinct marks
(`hsep`) and `d_sep ≤ d_Y(z, z')` between the probe sets `Q_c`, `Q_{c'}` (`B_hsepQ`). At the
placed cells of QED3.tex 31a47c5 (eq:interacting-probe-separation, l.17279–17281) both are
consequences of `div_sub_one_le_setTorusSupDist_of_admittedPlacement`.

* `AbelianGauge.referenceTail_separation_admittedPlacement`: `hsep` and `B_hsepQ` in the frame's
  form, with `Q_c` the unit blocks of the endpoints of the supporting bonds of `ĉ_c`.
-/

@[expose] public section

noncomputable section

open Finset EuclideanSpace

namespace AbelianGauge

open LatticeGauge AffineSignedPerm Extraction

/-- **The separation premises of the reference frame's tail at the placed probe cells** (QED3.tex
31a47c5 eq:interacting-probe-separation, l.17279–17281, `d_sep ≥ ℓ_*/(8L) - 1`; the print's
`d(∅, ·) = ∞`, l.17293–17294). For the copies `ĉ_c = κ₀ S_c` (`S_c` the periodized source of
`referenceCellForm p η v β c`) of an admitted placement `v` on `(ℤ/(t N₁))³`, `t N₁ = L p`, marks
`c ∈ F` of `{0, …, 2L - 1}³` and `d_sep = N₁/(8L) - 1`: with `Q_c` the unit blocks of the endpoints
of the supporting bonds of `ĉ_c`, and `d(c, c') = d(Q_c, Q_{c'})` when both sets are nonempty and
`d_sep` otherwise (an empty set is at infinite distance in the print; a zero copy has no marked
derivative), the premises `hsep` (`d_sep ≤ d(c, c')` for `c ≠ c'`) and `B_hsepQ`
(`d_sep ≤ d_Y(z, z')` for `z ∈ Q_c`, `z' ∈ Q_{c'}`, `d_Y` the periodic sup distance) in the frame's
form. The frame's `d_sep = M r_*/(8L) - 1` is this one at `N₁ = M r_*`. The hypotheses are those
of `div_sub_one_le_setTorusSupDist_of_admittedPlacement` and the cell bound of the frame; they hold
together with two nonzero copies at the data of
`exists_componentBound_admittedPlacement_witness`. -/
theorem referenceTail_separation_admittedPlacement {L p t N₁ : ℕ} [NeZero t] [NeZero N₁]
    (hnp : t * N₁ = L * p) (hL : 0 < L) {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    {κ₀ : ℝ} (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (t * N₁)) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = κ₀ * periodizedSource (fun _ ↦ t * N₁) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L) {Ξ : Type*} (Ωsf : Set Ξ)
    {dsep : ℝ} (hdsep : dsep = (N₁ : ℝ) / (8 * L) - 1)
    (Q : (Fin 3 → ℕ) → Finset (Fin 3 → ZMod N₁))
    (hQ : ∀ c, Q c = ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
      ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁)) :
    (∀ c c' : F, c ≠ c' → dsep ≤ if (Q c).Nonempty ∧ (Q c').Nonempty then
      (ZMod.setTorusSupDist (Q c) (Q c') : ℝ) else dsep) ∧
    ∀ x ∈ Ωsf, ∀ c c' : F, c ≠ c' → ∀ y ∈ Q c, ∀ y' ∈ Q c',
      dsep ≤ ZMod.torusSupDist y y' := by
  have hz : ∀ c₁, (Q c₁).Nonempty → ĉ c₁ ≠ 0 := fun c₁ h h0 ↦ by
    rw [hQ] at h
    obtain ⟨y, hy⟩ := h
    obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hy
    obtain ⟨μ, hμ⟩ := (Finset.mem_filter.1 hx).2
    rcases hμ with h1 | h1 <;> exact h1 (congrFun h0 _)
  have key : ∀ c ∈ F, ∀ c' ∈ F, c ≠ c' → (Q c).Nonempty → (Q c').Nonempty →
      dsep ≤ ZMod.setTorusSupDist (Q c) (Q c') := by
    intro c hc c' hc' hcc hne hne'
    rw [hdsep, hQ c, hQ c']
    exact div_sub_one_le_setTorusSupDist_of_admittedPlacement hnp hL hη hη1 hr hβz v hadm ĉ
      hĉ (hF c hc) (hF c' hc') hcc (hz c hne) (hz c' hne')
  refine ⟨fun c c' hcc ↦ ?_, fun x _ c c' hcc y hy y' hy' ↦ ?_⟩
  · split_ifs with h
    · exact key c c.2 c' c'.2 (fun e ↦ hcc (Subtype.ext e)) h.1 h.2
    · exact le_rfl
  · exact (key c c.2 c' c'.2 (fun e ↦ hcc (Subtype.ext e)) ⟨y, hy⟩ ⟨y', hy'⟩).trans
      (by exact_mod_cast ZMod.setTorusSupDist_le hy hy')

end AbelianGauge

/-- info:
'AbelianGauge.referenceTail_separation_admittedPlacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_separation_admittedPlacement
