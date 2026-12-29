/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# Critical configurations of a multiple of the action

The carrier's action on a domain (`domainWilsonAction`, CMP 102b (5)) carries the normalised trace
`n⁻¹ tr`; Bałaban's pairing of (85) carries it too, while the flat consumers of the corrected
(165)–(167) (`Multiscale.exists_norm_le_max_of_isCriticalConfiguration_of_chart`) are written in
the `dotProduct` pairing of the matrix entries, the convention of the unnormalised action `n • 𝔉`
(review RV80 §4). A critical configuration of `S` is a critical configuration of `c • S` for
every `c`, and conversely for `c ≠ 0`, so the consumers apply to the unnormalised action.

* `IsCriticalConfiguration.const_mul`, `isCriticalConfiguration_const_mul_iff`.
-/

@[expose] public section

namespace LatticeGauge

variable {C D E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {j : C → E}
  {S : C → ℝ} {M : C → D} {R : Set C} {V : D} {U : C}

/-- **A critical configuration of `S` is critical for every multiple `c S`**: along a curve in the
class and the fibre, `(c S ∘ γ)′(0) = c (S ∘ γ)′(0) = 0`. -/
theorem IsCriticalConfiguration.const_mul (h : IsCriticalConfiguration j S M R V U) (c : ℝ) :
    IsCriticalConfiguration j (fun W ↦ c * S W) M R V U :=
  ⟨h.1, h.2.1, fun γ hγ hev hd ↦ by simpa using (h.2.2 γ hγ hev hd).const_mul c⟩

/-- **Criticality is unchanged by a nonzero factor of the action** (in particular the normalised
and the unnormalised Wilson actions, `n⁻¹ tr` and `tr`, have the same critical configurations). -/
theorem isCriticalConfiguration_const_mul_iff {c : ℝ} (hc : c ≠ 0) :
    IsCriticalConfiguration j (fun W ↦ c * S W) M R V U ↔ IsCriticalConfiguration j S M R V U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul c⟩
  have h' := h.const_mul c⁻¹
  have e : (fun W ↦ c⁻¹ * (c * S W)) = S := funext fun W ↦ by field_simp
  rwa [e] at h'

end LatticeGauge
