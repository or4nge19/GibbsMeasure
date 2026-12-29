/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedFieldSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationIffSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSolution
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerCurrentWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledMinimizerSubspaceWitness

/-!
# Witness of the critical equation on a colour subspace, at a nonzero current

* `exists_isDomainSequence_two_current_ne_zero`: for all values of the thresholds, a domain sequence
  of depth two and a background of the class of T. Bałaban, CMP 102 (1985), 277, (14), whose current
  is a nonzero multiple of a Pauli matrix;
* `criticalEquation_premises_pauli_witness`: at `su(2)`, for all values of the thresholds, the
  premises of the critical equation hold together with a nonzero constrained field, so its lift, its
  operator and its source are not zero;
* the statement for all self-adjoint elements is the instance `𝔤 = selfAdjoint.submodule ℝ A`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Matrix.Norms.L2Operator in
/-- **The regime at depth two with a nonzero current, for all values of the thresholds**: for
`L ≥ 1`, two directions `μ₀ < ν₀`, `α_* > 0`, `ϱ_*` and `ν_*` there are a volume `N ≥ ν_*`, a domain
sequence of depth two with separation `ϱ ≥ ϱ_*`, `Ω₁` proper and `Ω₂` nonempty, and a background of
`2 × 2` unitaries in the class `𝔘₂({Ω_j}, α_*)` whose current along `μ₀` is `r π(σ¹)`, `r ≠ 0`, for
every `π`. The theorems on the critical equation choose their thresholds before these data, so their
premises on the volume, the domains and the background hold together, with a source `≠ 0`. -/
theorem exists_isDomainSequence_two_current_ne_zero {L : ℕ} [NeZero L] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {αs : ℝ} (hαs : 0 < αs) (ϱs : ℝ) (νs : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (W : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (r : ℝ), νs ≤ N ∧ IsDomainSequence L N 2 1 ϱs Ω ∧ (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ αs) (fun _ ↦ αs) Ω 2 Set.univ ∧ r ≠ 0 ∧
      ∀ (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
        (x : ι → ZMod (towerSize L N 2)),
        current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) proj 1 W ⟨x, μ₀⟩ =
          (r : ℂ) • proj (Matrix.pauli 0) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := NeZero.one_le
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  -- the domains
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = νs + 4 * (⌈ϱs⌉₊ + 1) := ⟨_, rfl⟩
  have hN0 : NeZero N := ⟨by omega⟩
  obtain ⟨Ω, hgeom, hsep, ⟨x₁, hx₁⟩, h0⟩ :=
    exists_isMultiscaleGeometry_two_separated (ι := ι) (L := L) (N := N) (ϱ := ϱs) (by omega)
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (ι → ZMod (towerSize L N 2)),
      Ω' = fun j ↦ if j = 0 then univ else Ω j := ⟨_, rfl⟩
  have hΩ : IsDomainSequence L N 2 1 ϱs Ω' := by
    subst hΩ'
    refine ⟨fun j hj ↦ ?_, fun j hj x y hxy hx ↦ ?_, fun j hj x hx y hy ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | h
      · exact subset_univ _
      · simpa only [Nat.succ_ne_zero, h.ne', ite_false] using hgeom.nested j h hj
    · rcases Nat.eq_zero_or_pos j with rfl | h
      · exact mem_univ _
      · simp only [h.ne', ite_false] at hx ⊢
        exact hgeom.block j h hj x y ((blockCorner_eq_iff (NeZero.pos L)).2 fun μ ↦ by
          simpa only [one_mul] using hxy μ) hx
    · rcases Nat.eq_zero_or_pos j with rfl | h
      · exact absurd (mem_univ x) hx
      · simp only [Nat.succ_ne_zero, h.ne', ite_false] at hx hy
        exact hsep j h hj x hx y hy
  -- the size of the links
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((L : ℝ) ^ 2) ^ 3 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = αs / (4 * (Fintype.card ι + 1)) / P := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨s, hs0, hs1, hsη⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ η / 8 :=
    ⟨min 1 (η / 8), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hcos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  let g : unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨_, (Matrix.mem_specialUnitaryGroup_iff.1 (Matrix.pauliChar 0 s).2).1⟩
  let h : unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨_, (Matrix.mem_specialUnitaryGroup_iff.1 (Matrix.pauliChar 1 s).2).1⟩
  let F : ι → unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun γ ↦
    if γ = μ₀ then g else if γ = ν₀ then h else 1
  have hFμ : F μ₀ = g := ite_eq_left rfl
  have hFν : F ν₀ = h := (ite_eq_right hμν.ne').trans (ite_eq_left rfl)
  have hF1 : ∀ γ, γ ≠ μ₀ → γ ≠ ν₀ → F γ = 1 := fun γ h1 h2 ↦
    (ite_eq_right h1).trans (ite_eq_right h2)
  have hF : ∀ γ, ‖((F γ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * s := by
    intro γ
    by_cases h1 : γ = μ₀
    · rw [h1, hFμ]
      exact Matrix.norm_pauliChar_sub_one_le 0 hs0.le hs1
    · by_cases h2 : γ = ν₀
      · rw [h2, hFν]
        exact Matrix.norm_pauliChar_sub_one_le 1 hs0.le hs1
      · rw [hF1 γ h1 h2, OneMemClass.coe_one, sub_self, norm_zero]
        positivity
  have hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ F l.dir) p : unitary _) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ η := fun p ↦
    (norm_plaquetteHolonomy_const_sub_one_le _ F hF p).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hs1 hs0.le])
  -- the scale of a level of the sequence is at most `L²`
  have hlev : ∀ j ≤ 2, ∀ m ≤ 3, P⁻¹ ≤ levelSpacing L j ^ m := fun j hj m hm ↦ by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1R
    rw [levelSpacing, inv_pow, hP]
    refine inv_anti₀ (by positivity) ?_
    calc ((L : ℝ) ^ j) ^ m ≤ ((L : ℝ) ^ j) ^ 3 := pow_le_pow_right₀ h1 hm
      _ ≤ ((L : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL1R hj) 3
  have hαP : ∀ j ≤ 2, ∀ m ≤ 3, αs / P ≤ αs * levelSpacing L j ^ m := fun j hj m hm ↦ by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hlev j hj m hm) hαs.le
  have hη1 : η < αs / P := by
    rw [hη]
    exact div_lt_div_of_pos_right (div_lt_self hαs (by linarith)) hP0
  have hη2 : (Fintype.card ι : ℝ) * (2 * η) < αs / P := by
    have h1 : (Fintype.card ι : ℝ) * (2 * η) = αs * (2 * Fintype.card ι) /
        (4 * (Fintype.card ι + 1)) / P := by rw [hη]; ring
    rw [h1]
    refine div_lt_div_of_pos_right ?_ hP0
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) hαs
  refine ⟨N, hN0, Ω', fun l ↦ F l.dir, 4 * Real.cos s * Real.sin s ^ 3, by omega, hΩ,
    ⟨x₁, by rw [hΩ']; exact hx₁⟩, by rw [hΩ']; exact h0,
    mem_domainRegularSet_of_forall fun j hj ↦ ⟨fun p _ _ ↦ ?_, fun l _ _ ↦ ?_⟩, by positivity,
    fun proj x ↦ current_dir_pauliChar_apply _ (μ₀ := μ₀) (ν₀ := ν₀) proj s F
      (congrArg Subtype.val hFμ) (congrArg Subtype.val hFν) hF1 x⟩
  · exact (hW p).trans_lt (hη1.trans_le (hαP j hj 2 (by norm_num)))
  · exact (LargeField.norm_plaquetteDivergence_le_of_meets (Pi.single · 1) hη0.le _ l
      fun p _ _ ↦ hW p).trans_lt (hη2.trans_le (hαP j hj 3 le_rfl))

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ
local notation "𝔰" => Matrix.tracelessSelfAdjoint (Fin 2)
local notation "𝔟" => Matrix.pauliTracelessBasis

variable (τ : 𝕄 →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((𝔟 i : 𝕄) * 𝔟 j) =
      if i = j then 1 else 0)

/-- The real part of the trace functional. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The colour of `su(2)` in the Pauli basis. -/
local notation "ρ𝔤" => Submodule.invariantColour 𝔟
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **Joint witness of the premises of the critical equation at `su(2)`, for all values of the
thresholds**: for every `L ≥ 2`, `a > 0`, two directions, `α_* > 0`, `ϱ_*` and `ν_*` there are a
volume `N ≥ ν_*`, a domain sequence of depth two with separation `ϱ ≥ ϱ_*`, `Ω₁` proper and
`0 ∈ Ω₂`, and a background of the class `𝔘₂({Ω_j}, α)`, `0 < α ≤ α_*`, with current `s σ¹`, `s ≠ 0`,
along `μ₀`. So the premises of
`exists_isCriticalConfiguration_iff_criticalEquation_subrepresentation` hold together at its
constants, whatever they are. At these data the objects of its conclusion are not degenerate: the
space of the constrained fields is not zero, so every operator `𝔊` which inverts a form on it for
the trace pairing is `≠ 0`; every lift `H` with the data `X` on the rows is `≠ 0`; the source
`∇𝒜(0)` is `≠ 0`. A functional `τ` as in the hypotheses exists by
`Matrix.exists_positiveLinearMap_pauliTracelessBasis`. Not shown: a critical configuration, or
`𝔊 ∇𝒜(0) ≠ 0`; for the latter, at another background, see
`exists_constrainedField_fderiv_action_ne_zero_subrepresentation`. -/
theorem criticalEquation_premises_pauli_witness {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) {αs : ℝ} (hαs : 0 < αs) (ϱs : ℝ) (νs : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N) (ϱ α s : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (hΩ : IsDomainSequence L N 2 1 ϱ Ω)
      (W : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary 𝕄),
      νs ≤ N ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 2 Set.univ ∧
      (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧ s ≠ 0 ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))
        (ContinuousLinearMap.id ℂ 𝕄) 1 W ⟨x, μ₀⟩ = (s : ℂ) • Matrix.pauli 0) ∧
      let Q := levelBondAverageMatrix 𝔟 τᵣ (Matrix.tracelessSelfAdjoint_le_submodule (Fin 2)) W 2 Ω
      let Q' := cellKernelMatrix L 2 Ω
        (fun c z ↦ gaugeAverageKernel L N 2 contourFamily 2 Ω W c z ρ𝔤)
      let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × Fin 3 //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 2)))} → _)
      let R := multiscaleLandauProjection univ L 2 Ω (fun l ↦ ρ𝔤 (W l)) Q' a
      let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) 2 Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) 2 Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      let Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N 2)) ι) Empty 𝕄 :=
        ScaledSupData.ofScale (fun l ↦ layerScale L 2 Ω l.site)
          (fun l ↦ layerScale_pos (k := 2) (Ω := Ω) (NeZero.pos L) l.site) 3
          (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
      let c := fun (x : LatticeLink (ι → ZMod (towerSize L N 2)) ι → 𝕄)
        (p : ((ι → ZMod (towerSize L N 2)) × ι) × Fin 3) ↦ τ ((𝔟 p.2 : 𝕄) * x ⟨p.1.1, p.1.2⟩)
      let con := fun x : ScaledSup S ↦ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧
        (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 ∧
          ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔰 : Set 𝕄)
      (∃ x, con x ∧ x ≠ 0) ∧
      (∀ (β : ScaledSup S → ScaledSup S → ℂ) (𝔊 : ScaledSup Y →L[ℂ] ScaledSup S),
        (∀ δ, con δ → ∀ w, β δ (𝔊 w) = ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
          𝔊 ≠ 0) ∧
      (∀ Hl : ((j : Fin (2 + 1)) → retainedBonds L N 2 Ω j → 𝕄) →L[ℂ] ScaledSup S,
        (∀ X (p : Σ j : Fin (2 + 1), retainedBonds L N 2 Ω j) i,
          (Q *ᵥ c (ScaledSup.toFun (Hl X))) (retainedLevelBond hΩ p.1 p.2, i) =
            (L : ℂ) ^ (Fintype.card ι * (2 - (p.1 : ℕ))) * τ ((𝔟 i : 𝕄) * X p.1 p.2)) →
          Hl ≠ 0) ∧
      ScaledSup.toFun (ScaledSup.dualGradient S Y (fun i ↦ (𝔟 i : 𝕄))
        ((fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ) (fun _ ↦ 1) W) 0).comp
            (ScaledSup.equiv S).toContinuousLinearMap)) ⟨0, μ₀⟩ ≠ 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  have h𝔤 := Matrix.tracelessSelfAdjoint_le_submodule (Fin 2)
  have hre : ∀ i j, (τ ((𝔟 i : 𝕄) * 𝔟 j)).re = if i = j then 1 else 0 := hb
  have hself : ∀ i, τ ((𝔟 i : 𝕄) * 𝔟 i) = 1 := fun i ↦
    (PositiveLinearMap.map_mul_eq_ite_of_re (b := 𝔟) h𝔤 (fun i j ↦ htr (𝔟 i) (𝔟 j)) hre i
      i).trans (ite_eq_left rfl)
  have hτ0 := Matrix.re_map_mul_self_pos_of_tracial τ htr fun _ h ↦ by
    have h1 := hre 0 0
    rw [ite_eq_left rfl, h] at h1
    exact zero_ne_one h1
  obtain ⟨ε₀, ϱ₀, ν₀', hε₀, HC⟩ :=
    exists_constrainedField_ne_zero_subrepresentation (ι := ι) 𝔟 τ htr hb
      (Fintype.one_lt_card_iff.2 ⟨μ₀, ν₀, hμν.ne⟩) h𝔤 hτ0 hL ha
  have hα0 : 0 < min αs ε₀ := lt_min hαs hε₀
  obtain ⟨N, hN0, Ω, W, s, hN, hΩ, hout, h0, hW, hs, hcur⟩ :=
    exists_isDomainSequence_two_current_ne_zero (L := L) hμν hα0 (max ϱs ϱ₀) (max νs ν₀')
  rw [max_le_iff] at hN
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
        ε₀ / layerScale L 2 Ω p.site ^ 2 := fun p ↦
    (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ min αs ε₀) (εl := fun _ ↦ min αs ε₀) (c := min αs ε₀) NeZero.one_le hα0.le
      (fun _ _ ↦ le_rfl) hW p).trans
        (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  refine ⟨N, hN0, max ϱs ϱ₀, min αs ε₀, s, Ω, hΩ, W, hN.1, le_max_left _ _, hα0, min_le_left _ _,
    hW, hout, h0, hs, hcur _, ?_⟩
  intro Q
  obtain ⟨x, hx0, hx1, hx2, hx3⟩ := HC N 2 Ω le_rfl h0 hΩ.isMultiscaleGeometry hN.2 (max ϱs ϱ₀)
    (le_max_right _ _) hΩ.separated_of_one_le W hWp Q rfl
  intro Q' D R S Y c con
  have hx : con (ScaledSup.ofFun S x) := ⟨hx1, hx2, hx3⟩
  have hc0 : c 0 = 0 := funext fun p ↦ (congrArg τ (mul_zero (𝔟 p.2 : 𝕄))).trans (map_zero τ)
  refine ⟨⟨ScaledSup.ofFun S x, hx, fun h ↦ hx0 ((congrArg c h).trans hc0)⟩, fun β 𝔊 hinv h ↦ ?_,
    fun Hl hHQ h ↦ ?_, ?_⟩
  · -- the constrained field pairs with a source
    obtain ⟨⟨l, i⟩, hp⟩ := Function.ne_iff.1 hx0
    have h2 := hinv _ hx (ScaledSup.ofFun Y (Pi.single ⟨l.1, l.2⟩ (𝔟 i : 𝕄)))
    have h3 := hinv _ hx 0
    rw [h] at h2 h3
    refine hp ?_
    have h4 : ∑ l', τ (x l' * (Pi.single ⟨l.1, l.2⟩ (𝔟 i : 𝕄) :
        LatticeLink (ι → ZMod (towerSize L N 2)) ι → 𝕄) l') = 0 := by
      refine h2.symm.trans (h3.trans (Finset.sum_eq_zero fun l' _ ↦ ?_))
      exact (congrArg τ (mul_zero _)).trans (map_zero τ)
    rw [Finset.sum_eq_single (⟨l.1, l.2⟩ : LatticeLink (ι → ZMod (towerSize L N 2)) ι)
      (fun l' _ hl ↦ by rw [Pi.single_eq_of_ne hl, mul_zero, map_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, htr] at h4
    exact h4
  · -- a retained row of level `0`
    have h00 : (0 : ι → ZMod (towerSize L N 2)) ∈ Ω 0 :=
      hΩ.antitone_le (Nat.zero_le 2) le_rfl h0
    have hrow : (⟨0, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N ((0 : Fin (2 + 1)) : ℕ))) ι) ∈
        retainedBonds L N 2 Ω 0 := by
      have he : ∀ y, y ∉ levelInnerSites L N 2 Ω ((0 : Fin (2 + 1)) : ℕ) := fun y h ↦
        Finset.notMem_empty y ((Finset.ext_iff.1 (levelInnerSites_of_eq_zero (L := L) (N := N)
          (k := 2) (Ω := Ω) (i := ((0 : Fin (2 + 1)) : ℕ)) rfl) y).1 h)
      refine mem_retainedBonds.2 ⟨Or.inl ?_, he _, he _⟩
      have h1 := (mem_levelSites_towerIndex_iff hΩ (Nat.zero_le 2) 0).2
        ⟨h00, Nat.findGreatest_eq h0⟩
      rwa [towerIndex_zero] at h1
    have h1 := hHQ (fun _ _ ↦ (𝔟 0 : 𝕄)) ⟨0, ⟨_, hrow⟩⟩ 0
    have h2 : c (ScaledSup.toFun (Hl fun _ _ ↦ (𝔟 0 : 𝕄))) = 0 := by
      rw [h]
      exact hc0
    refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))) one_ne_zero
      ((congrArg (_ * ·) (hself 0)).symm.trans (h1.symm.trans ?_))
    exact (congrFun (congrArg (Q *ᵥ ·) h2) _).trans (congrFun (mulVec_zero Q) _)
  · -- the source is the current
    have h1 := congrFun (toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_sum τ htr 𝔟
      (Pi.single · 1) S Y W) ⟨0, μ₀⟩
    refine h1.trans_ne ?_
    have h2 : current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))
        (ContinuousLinearMap.id ℂ 𝕄) 1 W ⟨0, μ₀⟩ = (s : ℂ) • (𝔟 0 : 𝕄) :=
      (hcur _ 0).trans (congrArg _ (Matrix.coe_pauliTracelessBasis 0).symm)
    have h3 : ∑ i, τ ((𝔟 i : 𝕄) * (s : ℂ) • (𝔟 0 : 𝕄)) • (𝔟 i : 𝕄) = (s : ℂ) • (𝔟 0 : 𝕄) :=
      PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := 𝔟) h𝔤 (fun i j ↦ htr (𝔟 i) (𝔟 j)) hre
        (Submodule.smul_mem _ _ (Submodule.subset_span (𝔟 0).2))
    rw [h2]
    refine h3.trans_ne (smul_ne_zero (Complex.ofReal_ne_zero.2 hs) fun h ↦ ?_)
    have h4 := hself 0
    rw [h, mul_zero, map_zero] at h4
    exact zero_ne_one h4

end Witness

section SelfAdjoint

variable {A κ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

open scoped Matrix.Norms.L2Operator in
/-- The colour of all self-adjoint elements is the instance `𝔤 = selfAdjoint.submodule ℝ A` of the
equivalence, with the same basis for the values and for the current, here for `L ≥ 2`. -/
example [Nontrivial A] [Nonempty ι] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :=
  exists_isCriticalConfiguration_iff_criticalEquation_subrepresentation (ι := ι)
    (𝔤 := selfAdjoint.submodule ℝ A) b τ htr hb le_rfl
    (selfAdjoint.trace_mul_self_pos_of_basis b hb) hL ha

end SelfAdjoint

end LatticeGauge.Multiscale
