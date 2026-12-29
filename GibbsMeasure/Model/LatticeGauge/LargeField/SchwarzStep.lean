/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.SchwarzCompletion
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStepStatement

/-!
# Real values of the small-field step on domains

`LargeField.SmallFieldStepOnDomains` states that the small-field action on domains is the real
part of `domainAction (D.mergeRemainder Rm) + boundaryAction B` plus the printed constant. Real
values are not a further clause: replacing `D`, `B` and the `𝐑`-made terms `Rm` by their Schwarz
completions (`EffectiveActionData.schwarzCompletion`, RS12 (5.1)) keeps the data in the same
classes with the same constants, on the `Θ`-cores of the domains
(`schwarzCompletion_mem_inductiveClass`, `schwarzCompletion_mem_boundaryClass`,
`schwarzCompletion_mem_remainderClass`), the completion of the merged family is the merged family
of the completions (`schwarzCompletion_mergeRemainder`), and the completed action on domains is
the real part of the old one (`domainAction_add_boundaryAction_schwarzCompletion`, RS12
(5.6)). Hence `SmallFieldStepOnDomains.exists_im_eq_zero`: the statement up to a constant with
real values, for the completed data on the `Θ`-cores `ClassDomains.schwarzCore` of Bałaban's
spaces, whenever the levels have cubes (`cubeCount ≠ 0`).

The classes are those of `G = SU(n)`; their completion needs `𝔤^c` star-closed and `G^c` stable
under `u ↦ (u^⋆)⁻¹`, which hold for every closed subgroup of the unitary group
(`Unitary.star_mem_complexLieAlgebra`, `unitsConjHom_mem_complexification`; for `SU(n)`:
`star_mem_tracelessSubmodule`, `unitsConjHom_mem_specialLinearUnits`), and the traceless part
preserves self-adjoint matrices (`Matrix.isSelfAdjoint_tracelessPartCLM`).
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
noncomputable def ClassDomains.schwarzCore {L : ℕ} (𝒰 : ClassDomains ι n L) : ClassDomains ι n L :=
  fun N K M a b ↦ EffectiveActionData.schwarzCoreDomains (𝒰 N K M a b)

/-- **Real values from the Schwarz completion** (RS12 (5.5)–(5.6)): under
`SmallFieldStepOnDomains`, in its form up to a constant (`SmallFieldStepOnDomains.exists_const`),
with the same constants, for every tower whose levels have cubes, the Schwarz completions of the
data, of the boundary data and of the `𝐑`-made terms are in the classes on the `Θ`-cores
`ClassDomains.schwarzCore` of Bałaban's spaces (for the `𝐑`-made terms, the cores of the spaces
at the running radii, `runningBalabanDomains`) and represent the small-field action on domains
with vanishing imaginary part, in the same order of choice (`p₀`, `q`, `κ_R`, then every odd
`L ≥ L₀`). -/
theorem SmallFieldStepOnDomains.exists_im_eq_zero [Nonempty n]
    (h : SmallFieldStepOnDomains ι n) :
    ∃ (p₀ q : ℕ) (κR : ℝ) (L₀ : ℕ), 0 < p₀ ∧ 1 < q ∧ 0 < κR ∧ ∀ L ≥ L₀, Odd L → ∀ [NeZero L],
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ (∃ ω, IsBarycentricThreshold ι n L r ε ω) ∧
    ∀ ω, IsBarycentricThreshold ι n L r ε ω →
    ∃ (ϱ : ℕ → ℝ) (w M₁ : ℕ) (R₁ κ₀ : ℝ) (Mκ : ℝ → ℕ),
      (∀ M, 0 ≤ ϱ M) ∧ 0 < M₁ ∧ (L : ℝ) ≤ R₁ ∧ 0 < κ₀ ∧
      ∀ κ ≥ κ₀, ∀ M ≥ Mκ κ, ∃ (cS : ℕ) (cG A₀ C₀ C₁ ε₀ ε₁ α₀ α₁ E₀ B₀ γ : ℝ), 0 < cS ∧
        0 < cG ∧ 0 < A₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < ε₀ ∧ 0 < ε₁ ∧ 0 < α₀ ∧ 0 < α₁ ∧ 0 < γ ∧
      ∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ), (∀ k ≤ K, 0 < g k ∧ g k ≤ γ) →
        (∀ j, 1 ≤ j → j ≤ K → cubeCount (towerSize L N K) M L j ≠ 0) →
        ∃ D ∈ inductiveClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
            (Matrix.tracelessPartCLM n)
              (ClassDomains.schwarzCore (balabanDomains ι n L ε₀ R₁ M₁ cS cG) N K M α₀ α₁)
              κ E₀ γ K,
          (∀ k ≤ K, D.coupling k = g k) ∧
          (∀ k < K, (g k ^ 2)⁻¹ = (g (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (g k)) ∧
          ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
          ∃ B ∈ boundaryClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (ClassDomains.schwarzCore (balabanDomains ι n L ε₀ R₁ M₁ cS cG) N K M α₀ α₁)
                κ B₀ γ K,
            (∀ k ≤ K, B.coupling k = g k) ∧
            ∃ Rm ∈ remainderClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (EffectiveActionData.schwarzCoreDomains
                (runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M)) κR κ γ K w Ω D,
            ∀ k ≤ K, ∃ c : ℝ, ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains Ω k)),
              ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
                  (fun U i b ↦ mixedData (truncatedDomains Ω k) U i b
                    fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
                  (((domainRegularSet (Pi.single · 1)
                      (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀)
                      (fun _ ↦ ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField))
                      Φ U →
                U ∈ ((domainRegularSet (Pi.single · 1)
                    (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦
                    smallFieldThreshold A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
                    Set.univ).preimage toUnitaryLevelField)
                    →
                domainSmallFieldAction ε₀ (smallFieldThreshold A₀ p₀) ε₁ g Ω k Φ
                  (fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) =
                  (((domainAction (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n)
                      (D.mergeRemainder Rm) w Ω k (toUnitaryLevelField U) +
                    boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                      (toUnitaryLevelField U)).re + c : ℝ) : EReal) ∧
                (domainAction (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n)
                    (D.mergeRemainder Rm) w Ω k (toUnitaryLevelField U) +
                  boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                    (toUnitaryLevelField U)).im = 0 := by
  obtain ⟨p₀, q, κR, L₀, h1, hq, h2, h⟩ := h.exists_const
  refine ⟨p₀, q, κR, L₀, h1, hq, h2, fun L hL hodd _ ↦ ?_⟩
  obtain ⟨r, ε, h3, h4, hω, h⟩ := h L hL hodd
  refine ⟨r, ε, h3, h4, hω, fun ω hω ↦ ?_⟩
  obtain ⟨ϱ, w, M₁, R₁, κ₀, Mκ, h5, hM₁, hR₁, h6, h⟩ := h ω hω
  refine ⟨ϱ, w, M₁, R₁, κ₀, Mκ, h5, hM₁, hR₁, h6, fun κ hκ M hM ↦ ?_⟩
  obtain ⟨cS, cG, A₀, C₀, C₁, ε₀, ε₁, α₀, α₁, E₀, B₀, γ, hcS, hcG, hA, hC₀, hC₁, h1, h2, h3, h4,
    h5, h⟩ := h κ hκ M hM
  refine ⟨cS, cG, A₀, C₀, C₁, ε₀, ε₁, α₀, α₁, E₀, B₀, γ, hcS, hcG, hA, hC₀, hC₁, h1, h2, h3, h4,
    h5, fun N _ K g hg hcube ↦ ?_⟩
  obtain ⟨D, hD, hDg, hβ, hΩ⟩ := h N K g hg
  have hproj : ∀ a : Matrix n n ℂ, IsSelfAdjoint a → IsSelfAdjoint (Matrix.tracelessPartCLM n a) :=
    fun _ ha ↦ Matrix.isSelfAdjoint_tracelessPartCLM ha
  refine ⟨D.schwarzCompletion, EffectiveActionData.schwarzCompletion_mem_inductiveClass
      hproj hcube hD, hDg, hβ, fun Ω hΩs ↦ ?_⟩
  obtain ⟨B, hB, hBg, Rm, hRm, hk⟩ := hΩ Ω hΩs
  refine ⟨B.schwarzCompletion, EffectiveActionData.schwarzCompletion_mem_boundaryClass hB,
    hBg, (D.withTerm Rm).schwarzCompletion.term,
    EffectiveActionData.schwarzCompletion_mem_remainderClass hRm, fun k hkK ↦ ?_⟩
  obtain ⟨c, hc⟩ := hk k hkK
  refine ⟨c, hc.mono fun Φ hΦ U hU hS ↦ ?_⟩
  have e := EffectiveActionData.domainAction_add_boundaryAction_schwarzCompletion
    (normalizedWilsonEnergy n) hproj (D := D.mergeRemainder Rm) (B := B) w Ω
    (fun j hj hjk ↦ hcube j hj (hjk.trans hkK)) (toUnitaryLevelField U)
  rw [EffectiveActionData.schwarzCompletion_mergeRemainder] at e
  rw [e, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hΦ U hU hS, rfl⟩

end LargeField

end LatticeGauge
