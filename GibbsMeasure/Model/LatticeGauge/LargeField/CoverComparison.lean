/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverCoercive
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverTangent

/-!
# Local comparison on the exact mixed fibre

At a uniform radius, compare a stationary field only with minima on its
relative axial slice in a controlled exponential ball. The boundary test
is equivalent to a bound on all minima on the closure.
-/

@[expose] public section

open Filter Topology Finset Matrix.specialUnitaryGroup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

local notation "𝔸" => Matrix n n ℂ
local notation "T" => gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))

/-- The two descent tests are equivalent to tightening every closure minimum
and equality in a local comparison with a minimum. The comparison needs
neither a quantifier over gauges nor a competitor away from the slice.
The same exponential ball works for all geometries and all data. -/
theorem exists_descent_iff_isMinOn_and_eq_of_isDomainRelativeAxial (hL : 2 ≤ L) :
    ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧
      ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      Ω 0 = univ → ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ c → b ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      let E := LatticeLink (ι → ZMod (towerSize L N K)) ι
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) W i b
      let S := domainWilsonAction (L := L) (N := N) (m := K) (ι := ι) (n := n) Set.univ
      let R := fun t ↦ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ t) (fun _ ↦ t)
        Ω k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      let J := fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸)
      let D := closure {W ∈ R a | F W = Φ}
      ((∀ U ∈ D, (U ∈ R b ∧ F U = Φ) ∨ ∃ W ∈ R a, F W = Φ ∧ S W < S U) ∧
        ∀ U ∈ R a, F U = Φ → ∀ V ∈ R b, F V = Φ → S V ≤ S U →
          (¬ ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
              u (towerLift L N K i z) = 1) ∧ U = T u V) →
          ∃ γ : ℝ → LevelField ι n L N K, γ 0 = U ∧
            (∀ᶠ t in 𝓝 0, γ t ∈ R a ∧ F (γ t) = Φ) ∧
            DifferentiableAt ℝ (fun t ↦ J (γ t)) 0 ∧
            ∃ d ≠ (0 : ℝ), HasDerivAt (fun t ↦ S (γ t)) d 0) ↔
      (∀ U ∈ D, IsMinOn S D U → U ∈ R b) ∧
        ∀ U ∈ R a, IsCriticalConfiguration J S F Set.univ Φ U →
          let ψ := fun (x : E → Matrix.tracelessSelfAdjoint n) (l : E) ↦
            expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
          ∀ x, ‖x‖ ≤ C * a → IsDomainRelativeAxial r (truncatedDomains Ω k) U (ψ x) →
            ψ x ∈ R b → IsMinimalConfiguration S F (R a) Φ (ψ x) → U = ψ x := by
  obtain ⟨p, C, r, hp, hC, hr, H⟩ :=
    exists_expTracelessPart_mul_eq_gaugeTransform_of_mixedData_eq (ι := ι) (n := n) hL
  obtain ⟨q, hq, G⟩ := exists_mixedData_eq_of_mem_closure (ι := ι) (n := n) hL
  obtain ⟨s, hs, A⟩ :=
    exists_mem_ker_fderiv_of_not_isCriticalConfiguration (ι := ι) (n := n) hL
  refine ⟨min p (min q s), C, r, lt_min hp (lt_min hq hs), hC, hr, ?_⟩
  intro N _ K M ϱ Ω hΩ hroot hϱ hsep k hk a b ha hac hba Φ E F S R J D
  obtain ⟨hap, h'⟩ := le_min_iff.mp hac
  obtain ⟨haq, has⟩ := le_min_iff.mp h'
  have hD : ∀ U ∈ D, F U = Φ :=
    G hΩ hsep hk (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1)
      (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ haq) Φ
  have hm : R b ⊆ R a :=
    Set.preimage_mono (domainRegularSet_mono (fun _ ↦ hba) (fun _ ↦ hba) _)
  have hc : Continuous S := continuous_domainWilsonAction _
  have compact : IsCompact D := isClosed_closure.isCompact
  have ht := isDomainSequence_truncatedDomains hΩ k
  have ht0 := (truncatedDomains_of_le (Ω := Ω) (Nat.zero_le k)).trans hroot
  have hP (U) (hu : U ∈ R a) (p) :
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) : 𝔸) - 1‖ ≤
        a * levelSpacing L (plaquetteLayer (Pi.single · 1) K (truncatedDomains Ω k) p) ^ 2 := by
    simp only [plaquetteLayer, layer_truncatedDomains hk, layer_truncatedDomains_self]
    have h := (hu.1 p (LatticePlaquette.meets_univ _ _)).le
    rw [plaquetteHolonomy_toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary] at h
    exact h
  have align (U V) (hu : U ∈ R a) (hv : V ∈ R a) (he : F V = F U) :=
    H ht ht0 hϱ a ha hap U V (hP U hu) (hP V hv) he
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro U hu hmin
      rcases h₁ U hu with h | ⟨V, hv, he, hl⟩
      · exact h.1
      exact (hl.not_ge (hmin (subset_closure ⟨hv, he⟩))).elim
    intro U hu hcrit ψ x _ hax hv hmin
    have he := hcrit.2.1
    apply (align U (ψ x) hu hmin.1 (hmin.2.1.trans he.symm)).1 hax
    by_contra hn
    obtain ⟨γ, h0, hγ, hj, d, hd, hd'⟩ :=
      h₂ U hu he (ψ x) hv hmin.2.1 (hmin.2.2 U hu he) hn
    exact hd (hd'.unique (hcrit.2.2 γ h0 (hγ.mono fun _ h ↦ ⟨trivial, h.2⟩) hj))
  rintro ⟨h₁, h₂⟩
  constructor
  · intro U hu
    by_cases hmin : IsMinOn S D U
    · exact Or.inl ⟨h₁ U hu hmin, hD U hu⟩
    obtain ⟨W, hw, hw'⟩ := compact.exists_isMinOn ⟨U, hu⟩ hc.continuousOn
    exact Or.inr ⟨W, hm (h₁ W hw hw'), hD W hw, lt_of_not_ge
      (fun h ↦ hmin fun V hv ↦ h.trans (hw' hv))⟩
  intro U hu he V hv hf hle hne
  have hn : ¬ IsCriticalConfiguration J S F Set.univ (F U) U := by
    rw [he]
    intro hcrit
    obtain ⟨W, hw, hw'⟩ := compact.exists_isMinOn ⟨U, subset_closure ⟨hu, he⟩⟩ hc.continuousOn
    have rep (Z) (hz : Z ∈ D) (hmin : IsMinOn S D Z) :
        ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
            u (towerLift L N K i z) = 1) ∧ U = T u Z := by
      have hb := h₁ Z hz hmin
      obtain ⟨-, x, hx, hxF, hax, u, hfix, heq⟩ :=
        align U Z hu (hm hb) ((hD Z hz).trans he.symm)
      have hg : T u Z ∈ R b ↔ Z ∈ R b :=
        gaugeTransform_mem_preimage_domainRegularSet_iff
          (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) u Z
      rw [heq] at hax hxF
      have hZ := hg.mpr hb
      have hminimal : IsMinimalConfiguration S F (R a) Φ (T u Z) :=
        ⟨hm hZ, hxF.trans he, fun Y hy hy' ↦ (domainWilsonAction_gaugeTransform _ u Z).trans_le
          (hmin (subset_closure ⟨hy, hy'⟩))⟩
      refine ⟨u, hfix, ?_⟩
      rw [← heq] at hax hZ hminimal ⊢
      exact h₂ U hu hcrit x hx hax hZ hminimal
    obtain ⟨u, -, hu'⟩ := rep W hw hw'
    have hS : S U = S W := by rw [hu']; exact domainWilsonAction_gaugeTransform _ u W
    exact hne (rep V (subset_closure ⟨hm hv, hf⟩)
      fun Y hy ↦ hle.trans (hS.trans_le (hw' hy)))
  obtain ⟨-, γ, h0, hγ, hj, hd⟩ :=
    A hΩ hsep hk (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ has) U hu hn (-1)
  exact ⟨γ, h0, hγ.mono (fun _ h ↦ ⟨h.1, h.2.trans he⟩), hj, -1, by norm_num, hd⟩

end LatticeGauge.LargeField
