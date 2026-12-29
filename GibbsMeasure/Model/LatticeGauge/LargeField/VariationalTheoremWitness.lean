/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryNotCommute
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverFluxWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.VariationalProblemTorusWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.VariationalTheorem
public import GibbsMeasure.Model.LatticeGauge.NoncommutingBackgroundWitness

/-!
# Witnesses of the variational problem with data of small curvature

* `LargeField.exists_minimal_and_unique_critical_noncommuting_witness`: constant coarse fields which
  do not commute, every volume and every depth, on `Ω_j = T`;
* `LargeField.exists_isCriticalConfiguration_curved_witness`: a proper `Ω₁`, depth two;
* `LargeField.not_exists_forall_gaugeTransform_eq_of_isCriticalConfiguration`: the constants depend
  on `n`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]

/-- **Witness of the variational problem at data which do not commute**, `SU(n)`, `n ≥ 2`, `L ≥ 2`,
`μ₀ < ν₀` two directions. For every `ε₁ > 0` there are `g_μ ∈ SU(n)`, `g_{μ₀}` and `g_{ν₀}` not
commuting, chosen before the volume `N ≥ 3` and the depth `K`, such that on `Ω_j = T`, a domain
sequence for all big blocks and separations, the constant coarse field `Φ(x, μ) = g_μ` satisfies (7)
at `ε₁`. Every field with the averages `Φ` has positive action, and for `ε₁` below the constant of
`exists_minimal_and_unique_critical_of_mixedCurvatureSmall` there is a minimal one in the space (8).
Not shown: a proper `Ω₁`, see `exists_isCriticalConfiguration_curved_witness`. -/
theorem exists_minimal_and_unique_critical_noncommuting_witness [Nontrivial n] (hL : 2 ≤ L)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ a₁ B₃ : ℝ, 0 < a₁ ∧ 0 < B₃ ∧ ∀ ε₁ : ℝ, 0 < ε₁ →
    ∃ g : ι → Matrix.specialUnitaryGroup n ℂ, g μ₀ * g ν₀ ≠ g ν₀ * g μ₀ ∧
    ∀ (N K : ℕ) [NeZero N], 3 ≤ N →
      let Ω := truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) K
      let Φ : MixedField ι n L N K Ω := levelMixedField L N 0 fun b ↦ g b.dir
      (∀ (M : ℕ) (ϱ : ℝ), IsDomainSequence L N K M ϱ Ω) ∧ MixedCurvatureSmall Ω ε₁ Φ ∧
      (∀ V, mixedData Ω V = Φ →
        (∀ b, finestAverage L N 0 V b = g b.dir) ∧ 0 < domainWilsonAction Set.univ V) ∧
      (ε₁ ≤ a₁ → ∃ U, IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) Ω K Set.univ).preimage toUnitaryLevelField) Φ U) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₀, a₀, a₁, B₃, -, ha₁, hB₃, -, H⟩ :=
    exists_minimal_and_unique_critical_of_mixedCurvatureSmall (ι := ι) (n := n) hL
  obtain ⟨C, ϖ, -, hϖ, Hav⟩ :=
    exists_norm_plaquetteHolonomy_finestAverage_torusSpecialUnitaryBlockAverageMap_sub_one_le
      (ι := ι) (n := n) hL
  refine ⟨a₁, B₃, ha₁, hB₃, fun ε₁ hε₁ ↦ ?_⟩
  obtain ⟨x, y, hx, hxy⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_lt_mul_ne (n := n)
    (by positivity : 0 < ε₁ / 4)
  obtain ⟨g, hg₀, hg₁, hg⟩ : ∃ g : ι → Matrix.specialUnitaryGroup n ℂ,
      g μ₀ = x ∧ g ν₀ = y ∧ ∀ κ, κ ≠ μ₀ → κ ≠ ν₀ → g κ = 1 :=
    ⟨fun κ ↦ if κ = μ₀ then x else if κ = ν₀ then y else 1, by simp, by simp [hμν.ne'],
      fun κ h₁ h₂ ↦ by simp [h₁, h₂]⟩
  refine ⟨g, by rwa [hg₀, hg₁], fun N K _ hN ↦ ?_⟩
  intro Ω Φ
  have h7 : MixedCurvatureSmall Ω ε₁ Φ :=
    (mixedCurvatureSmall_levelMixedField_iff (Nat.zero_le K) ε₁ _).2 fun p ↦ by
      rw [← coe_plaquetteHolonomy_comp_toUnitary]
      refine (norm_plaquetteHolonomy_dir_sub_one_le (Pi.single · 1)
        (fun κ ↦ Matrix.specialUnitaryGroup.toUnitary (g κ)) p).trans_lt ?_
      change 2 * ‖(g p.dir1 : Matrix n n ℂ) - 1‖ * ‖(g p.dir2 : Matrix n n ℂ) - 1‖ < ε₁
      have h := p.dir1_lt_dir2
      by_cases h₁ : p.dir1 = μ₀
      · by_cases h₂ : p.dir2 = ν₀
        · have hy : ‖(y : Matrix n n ℂ) - 1‖ ≤ 1 + 1 := (norm_sub_le _ _).trans (add_le_add
            (CStarRing.norm_of_mem_unitary (Matrix.mem_specialUnitaryGroup_iff.1 y.2).1).le
              CStarRing.norm_one.le)
          have hm := mul_le_mul_of_nonneg_left hy (norm_nonneg ((x : Matrix n n ℂ) - 1))
          rw [h₁, h₂, hg₀, hg₁]
          linarith
        · simp [hg p.dir2 (h₁ ▸ h.ne') h₂, hε₁]
      · by_cases h₂ : p.dir1 = ν₀
        · simp [hg p.dir2 (hμν.trans (h₂ ▸ h)).ne' (h₂ ▸ h.ne'), hε₁]
        · simp [hg p.dir1 h₁ h₂, hε₁]
  refine ⟨fun M ϱ ↦ isDomainSequence_truncatedDomains (isDomainSequence_univ K M ϱ) K, h7,
    fun V hV ↦ ?_, fun hε ↦ ?_⟩
  · have hav : (fun b ↦ finestAverage L N 0 V b) = fun b ↦ g b.dir :=
      levelMixedField_injective (K := K) (Nat.zero_le K)
        ((mixedData_truncatedDomains_univ (Nat.zero_le K) V).symm.trans hV)
    refine ⟨congrFun hav, ?_⟩
    by_contra hneg
    rw [domainWilsonAction_univ] at hneg
    have h := Hav N K 0 (Nat.zero_le _) hN V 0 le_rfl (by simp) (by simpa using hϖ.le)
      ⟨0, μ₀, ν₀, hμν⟩ fun q _ ↦ by
        rw [plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero (not_lt.1 hneg) q]
        simp
    rw [hav] at h
    simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    have h₁ : plaquetteHolonomy (Pi.single · 1)
        (fun b : LatticeLink (ι → ZMod (towerSize L N 0)) ι ↦ g b.dir) ⟨0, μ₀, ν₀, hμν⟩ = 1 :=
      Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _))))
    refine hxy ?_
    rw [← hg₀, ← hg₁]
    exact (plaquetteHolonomy_dir_eq_one_iff _ g _).1 h₁
  · obtain ⟨U, hU, -⟩ := H le_rfl (isDomainSequence_univ K 1 ϱ₀) K le_rfl ε₁ hε₁ hε Φ h7
    exact ⟨U, by rwa [coe_univ] at hU⟩

/-- **Witness of the regularity theorem at data with curvature**, `SU(n)`, `n ≥ 2`, `L ≥ 2`,
`μ₀ < ν₀` two directions. For all `B, a₀ > 0`, `ϱ_*`, `ν_*` there are a volume `N ≥ ν_*`, a domain
sequence of depth two with `Ω₀` the torus, `Ω₁` proper and `0 ∈ Ω₂`, `ϱ ≥ ϱ_*`, data `Φ` with (7)
at an `ε₁ > 0` with `B ε₁ < a₀ / 2`, and `U` critical in the class of threshold `a₀` with the data
`Φ`, such that every field with these data has positive action. So at the constants of the theorem
its premises hold and the class of its conclusion is smaller than that of the premise. The curvature
of the data is that of links off `Ω₁`, which the data prescribe. For curvature inside `Ω₁`, every
depth and non-commuting links see `exists_minimal_and_unique_critical_noncommuting_witness`. -/
theorem exists_isCriticalConfiguration_curved_witness [Nontrivial n] (hL : 2 ≤ L) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {B a₀ : ℝ} (hB : 0 < B) (ha₀ : 0 < a₀) (ϱs : ℝ) (νs : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N) (ϱ ε₁ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (Φ : MixedField ι n L N 2 (truncatedDomains Ω 2)) (U : LevelField ι n L N 2),
      νs ≤ N ∧ ϱs ≤ ϱ ∧ 0 < ε₁ ∧ B * ε₁ < a₀ / 2 ∧ IsDomainSequence L N 2 1 ϱ Ω ∧ Ω 0 = univ ∧
      (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧ MixedCurvatureSmall (truncatedDomains Ω 2) ε₁ Φ ∧
      IsCriticalConfiguration (fun (W : LevelField ι n L N 2) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N 2))))
        (mixedData (truncatedDomains Ω 2))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ a₀) (fun _ ↦ a₀) (truncatedDomains Ω 2) 2
          (Ω 0 : Set (ι → ZMod (towerSize L N 2)))).preimage toUnitaryLevelField) Φ U ∧
      ∀ V, mixedData (truncatedDomains Ω 2) V = Φ →
        0 < domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N 2))) V := by
  obtain ⟨E, hE, H⟩ := exists_minimal_and_unique_critical_curved_witness (n := n) hL hμν
  obtain ⟨a, ha, Hc⟩ :=
    exists_mixedCurvatureSmall_mixedData_of_mem_domainRegularSet (ι := ι) (n := n) hL
  have hE0 : 0 < E := one_pos.trans_le hE
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨N, hN0, ϱ, α, Ω, U₀, U, U', hN, hϱ, hα, hαa, hΩ, h0, hout, h02, hU₀, hU, -, hpos, -⟩ :=
    H (min a₀ (E * min a (a₀ / (8 * B * c)))) (by positivity)
      (max ϱs (2 * (Fintype.card ι : ℝ) * L)) (max νs 3)
  have hα1 := (mul_le_mul_iff_right₀ hE0).1 (hαa.trans (min_le_right _ _))
  have h1 : α ≤ a := hα1.trans (min_le_left _ _)
  have h2 : α * (8 * B * c) ≤ a₀ :=
    (le_div_iff₀ (by positivity)).1 (hα1.trans (min_le_right _ _))
  have hreg := hU₀
  rw [h0, coe_univ] at hreg
  refine ⟨N, hN0, ϱ, 2 * (c * α), Ω, mixedData (truncatedDomains Ω 2) U₀, U,
    (le_max_left _ _).trans hN, (le_max_left _ _).trans hϱ, by positivity, ?_, hΩ, h0, hout, h02,
    ?_, isCriticalConfiguration_of_isMinimalConfiguration_of_le (hαa.trans (min_le_left _ _)) hU,
    hpos⟩
  · nlinarith [mul_pos (mul_pos hB hc0) hα]
  · rw [hc]
    exact Hc ((le_max_right _ _).trans hN) ((le_max_right _ _).trans hϱ)
      (isDomainSequence_truncatedDomains hΩ 2) ((truncatedDomains_of_le (Nat.zero_le 2)).trans h0)
      α hα h1 U₀ hreg

/-- **The constants of the uniqueness depend on `n`** (against T. Bałaban, CMP 102 (1985), 277,
Theorem 1, p. 279, "depend on `d` and `L` only"), two directions, `L ≥ 2`: the statement of
`exists_gaugeTransform_eq_of_isCriticalConfiguration` with the colour type bound after the constant
is false, already at `Ω_j = T` and `ε₀ = a`. So is that of
`exists_minimal_and_unique_critical_of_mixedCurvatureSmall`, which implies it. The data are those of
the trivial field (`eventually_not_unique_critical_pullbackMixedField`). -/
theorem not_exists_forall_gaugeTransform_eq_of_isCriticalConfiguration (hL : 2 ≤ L) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) :
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (N K : ℕ) [NeZero N],
      let Ω := truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) K
      ∀ Φ : MixedField ι n L N K Ω, MixedCurvatureSmall Ω a Φ → ∀ U₁ U₂ : LevelField ι n L N K,
      let crit := IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction Set.univ) (mixedData Ω) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ a) (fun _ ↦ a)
          Ω K Set.univ).preimage toUnitaryLevelField) Φ
      crit U₁ → crit U₂ → ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        U₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₁ := by
  rintro ⟨a, ha, H⟩
  obtain ⟨m, hm, hno⟩ := (eventually_not_unique_critical_pullbackMixedField hμν hL le_rfl ha).exists
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨h7, hn⟩ := hno (Fin m) (Fintype.card_fin m) (N := 1) (P := 1) dvd_rfl 1 0
  replace h7 := (mixedCurvatureSmall_pullbackMixedField_iff dvd_rfl
    (isDomainSequence_truncatedDomains (isDomainSequence_univ 1 1 0) 1) a _).2 (h7 a ha)
  revert h7 hn
  generalize pullbackMixedField (ι := ι) (n := Fin m) (L := L) (N := 1) (P := 1) (K := 1) _ _ _ = Ψ
  revert Ψ
  rw [show (fun j ↦ univ.filter (Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L)
      (dvd_refl 1) 1) · ∈ truncatedDomains (fun _ ↦ univ) 1 j)) =
        truncatedDomains (fun _ ↦ univ) 1 by
    funext j
    by_cases hj : j ≤ 1 <;> simp [truncatedDomains, hj]]
  intro Ψ hn h7
  push Not at hn
  obtain ⟨V₀, h₀, -⟩ := hn 1
  obtain ⟨V, hV, hne⟩ := hn V₀
  obtain ⟨u, hu⟩ := H (Fin m) 1 1 Ψ h7 V₀ V h₀ hV
  exact hne u hu

end LatticeGauge.LargeField
