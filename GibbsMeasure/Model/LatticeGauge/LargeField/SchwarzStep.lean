/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.SchwarzCompletion

/-!
# Real values of the small-field step on domains

`LargeField.SmallFieldStepOnDomains` states that the small-field action on domains is the real
part of `domainAction D + boundaryAction B` up to a constant. Real values are not a further
clause: replacing `D` and `B` by their Schwarz completions (`EffectiveActionData.schwarzCompletion`,
RS12 (5.1)) keeps the data in the same classes with the same constants, on the `Θ`-cores of the
domains (`schwarzCompletion_mem_inductiveClass`, `schwarzCompletion_mem_boundaryClass`), and the
completed action on domains is the real part of the old one
(`domainAction_add_boundaryAction_schwarzCompletion`, RS12 (5.6)). Hence
`SmallFieldStepOnDomains.exists_im_eq_zero`: the statement with real values, for the completed
data on the `Θ`-cores `ClassDomains.schwarzCore 𝒰`, whenever the levels have cubes
(`cubeCount ≠ 0`).

The `SU(n)` hypotheses of the completion: `𝔰𝔩(n, ℂ)` is star-closed
(`star_mem_tracelessSubmodule`), `SL(n, ℂ)` is stable under `u ↦ (u^⋆)⁻¹`
(`unitsConjHom_mem_specialLinearUnits`), and the traceless part preserves self-adjoint matrices
(`Matrix.isSelfAdjoint_tracelessPartCLM`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `SL(n, ℂ)` is stable under `u ↦ (u^⋆)⁻¹`. -/
theorem unitsConjHom_mem_specialLinearUnits {u : (Matrix n n ℂ)ˣ}
    (hu : u ∈ specialLinearUnits n) : unitsConjHom u ∈ specialLinearUnits n := by
  rw [mem_specialLinearUnits_iff] at hu ⊢
  have h1 : ((star u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
    rw [Units.coe_star, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hu, star_one]
  have h2 := congrArg Matrix.det (Units.mul_inv (star u))
  rw [Matrix.det_mul, h1, one_mul, Matrix.det_one] at h2
  rw [unitsConjHom_apply]
  exact h2

namespace LargeField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- **The `Θ`-cores of class domains** (RS12 `notes_schwarz.md` (5.2)), level by level. -/
def ClassDomains.schwarzCore {L : ℕ} (𝒰 : ClassDomains ι n L) : ClassDomains ι n L :=
  fun N K M a b ↦ EffectiveActionData.schwarzCoreDomains (𝒰 N K M a b)

/-- **Real values from the Schwarz completion** (RS12 (5.5)–(5.6)): under
`SmallFieldStepOnDomains 𝒰`, with the same constants, for every tower whose levels have cubes,
the Schwarz completions of the data and of the boundary data are in the classes on the `Θ`-cores
`ClassDomains.schwarzCore 𝒰` and represent the small-field action on domains with vanishing
imaginary part. -/
theorem SmallFieldStepOnDomains.exists_im_eq_zero {L : ℕ} [NeZero L] {𝒰 : ClassDomains ι n L}
    (h : SmallFieldStepOnDomains ι n L 𝒰) :
    ∃ (κ₀ : ℝ) (Mκ : ℝ → ℕ) (ε₀ ε₁ α₀ α₁ ϱ : ℕ → ℝ) (γ E₀ B₀ : ℝ → ℕ → ℝ) (r ε : ℝ) (w : ℕ),
      0 < κ₀ ∧ 0 < r ∧ 0 < ε ∧
      (∀ M, 0 < ε₀ M ∧ 0 < ε₁ M ∧ 0 < α₀ M ∧ 0 < α₁ M ∧ 0 ≤ ϱ M) ∧ (∀ κ M, 0 < γ κ M) ∧
      ∀ κ ≥ κ₀, ∀ M ≥ Mκ κ, ∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ),
        (∀ k ≤ K, 0 < g k ∧ g k ≤ γ κ M) →
        (∀ j, 1 ≤ j → j ≤ K → cubeCount (towerSize L N K) M L j ≠ 0) →
        ∃ D ∈ inductiveClass (specialLinearUnits n) (tracelessSubmodule n)
            (Matrix.tracelessPartCLM n) (ClassDomains.schwarzCore 𝒰 N K M (α₀ M) (α₁ M)) κ
            (E₀ κ M) (γ κ M) K,
          (∀ k ≤ K, D.coupling k = g k) ∧
          (∀ k < K, (g k ^ 2)⁻¹ = (g (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (g k)) ∧
          ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
          ∀ crit : (m : ℕ) → MixedField ι n L N K (truncatedDomains Ω (K - m)) →
              LevelField ι n L N (m + 1),
            (∀ m < K, IsDomainStepCritical r ε (ε₀ M) Ω m (crit m)) →
          ∃ B ∈ boundaryClass (specialLinearUnits n) (tracelessSubmodule n)
              (ClassDomains.schwarzCore 𝒰 N K M (α₀ M) (α₁ M)) κ (B₀ κ M) (γ κ M) K,
            (∀ k ≤ K, B.coupling k = g k) ∧
            ∀ k ≤ K, ∃ c : ℝ, ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains Ω k)),
              ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
                  (mixedData (truncatedDomains Ω k))
                  (domainSmallFieldSet (ε₀ M) (truncatedDomains Ω k) k) Φ U →
                domainSmallFieldAction r ε (ε₀ M) (ε₁ M) g Ω crit k Φ =
                  (((domainAction (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n) D w Ω k
                      (toUnitaryLevelField U) +
                    boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                      (toUnitaryLevelField U)).re + c : ℝ) : EReal) ∧
                (domainAction (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n) D w Ω k
                    (toUnitaryLevelField U) +
                  boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                    (toUnitaryLevelField U)).im = 0 := by
  obtain ⟨κ₀, Mκ, ε₀, ε₁, α₀, α₁, ϱ, γ, E₀, B₀, r, ε, w, h1, h2, h3, h4, h5, h⟩ := h
  refine ⟨κ₀, Mκ, ε₀, ε₁, α₀, α₁, ϱ, γ, E₀, B₀, r, ε, w, h1, h2, h3, h4, h5, ?_⟩
  intro κ hκ M hM N _ K g hg hcube
  obtain ⟨D, hD, hDg, hβ, hΩ⟩ := h κ hκ M hM N K g hg
  have hproj : ∀ a : Matrix n n ℂ, IsSelfAdjoint a → IsSelfAdjoint (Matrix.tracelessPartCLM n a) :=
    fun _ ha ↦ Matrix.isSelfAdjoint_tracelessPartCLM ha
  refine ⟨D.schwarzCompletion, EffectiveActionData.schwarzCompletion_mem_inductiveClass
      (fun _ hx ↦ star_mem_tracelessSubmodule hx)
      (fun _ hu ↦ unitsConjHom_mem_specialLinearUnits hu) hproj hcube hD,
    hDg, hβ, fun Ω hΩs crit hcrit ↦ ?_⟩
  obtain ⟨B, hB, hBg, hk⟩ := hΩ Ω hΩs crit hcrit
  refine ⟨B.schwarzCompletion, EffectiveActionData.schwarzCompletion_mem_boundaryClass
      (fun _ hx ↦ star_mem_tracelessSubmodule hx)
      (fun _ hu ↦ unitsConjHom_mem_specialLinearUnits hu) hB, hBg, fun k hkK ↦ ?_⟩
  obtain ⟨c, hc⟩ := hk k hkK
  refine ⟨c, hc.mono fun Φ hΦ U hU ↦ ?_⟩
  have e := EffectiveActionData.domainAction_add_boundaryAction_schwarzCompletion
    (normalizedWilsonEnergy n) hproj (D := D) (B := B) w Ω
    (fun j hj hjk ↦ hcube j hj (hjk.trans hkK)) (toUnitaryLevelField U)
  rw [e, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hΦ U hU, rfl⟩

end LargeField

end LatticeGauge
