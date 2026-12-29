/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeInputLeaf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalReferenceRemainder

/-!
# Witnesses of the free input of the reference coefficients on the cutoff tori

QED3.tex 31a47c5 eq:transfer-free-input (l.19842–19847, "`C_β^fr` is independent of `e, N, T`
and placement"): one pair of constants `J, C_fr` serves two charges and, at one charge, two
cutoffs whose cell periods differ. A compiled `example` below applies
`exists_commonPair_referenceWick_le_of_referenceRemainder` with its free-input premise given by
`eventually_exists_abs_referenceFreeCoeff_le_of_probeClass`; a second one applies its named-pair
form `eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder` the same way; a third
one applies the free-input statement at the non-constant class of the multiples of an
antisymmetric bump two-form.

* `abs_referenceFreeCoeff_le_two_cutoffs_two_charges_witness`
* `exists_probeClass_smooth_antisymm_witness`

## References

* QED3.tex 31a47c5: l.19842–19858.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **Witness of the order of the constants of eq:transfer-free-input** (QED3.tex 31a47c5
l.19842–19847): under the hypotheses of
`eventually_exists_abs_referenceFreeCoeff_le_and_four_sub_sub_le`, ONE pair `J, C_fr` and ONE
ceiling `e_fr`, chosen before the charge, such that for two charges `e₁ < e₂ ≤ e_fr` with their
scale data there is one threshold `N₀` such that for every `N ≥ N₀`: the cell periods
`ℓ₁ L^N < ℓ₁ L^{N+1}` of the cutoffs `N` and `N + 1` at the charge `e₁` differ, and at every
lattice placement the first display holds at `(e₁, N + 1)` and `(e₂, N)` and the third at
`(e₁, N)`, `(e₁, N + 1)` and `(e₂, N)`. SAID FIRST, what it does not show: any value of the
coefficients or of `b(f)`; it exercises the order of the quantifiers only. -/
theorem abs_referenceFreeCoeff_le_two_cutoffs_two_charges_witness {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) :
    ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 →
    ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
      (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (r₀ B : ℝ),
      (∀ μ ν, β ν μ = -β μ ν) → 0 ≤ r₀ → (∀ μ ν y, β μ ν y ≠ 0 → ‖y‖ ≤ r₀) → 0 < B →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
    ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧
    ∀ e₁ e₂ : ℝ, 0 < e₁ → e₁ < e₂ → e₂ ≤ efr →
    ∀ (vK₁ : ℝ) (Tr₁ ℓ₁ : ℕ) [NeZero ℓ₁],
      vK₁ = -Real.log (e₁ * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr₁ + 1 = m + depthSizeExp L 2 vK₁ 0 → L * ℓ₁ = L ^ (Tr₁ + (Int.log L mbar⁻¹).toNat) →
    ∀ (vK₂ : ℝ) (Tr₂ ℓ₂ : ℕ) [NeZero ℓ₂],
      vK₂ = -Real.log (e₂ * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr₂ + 1 = m + depthSizeExp L 2 vK₂ 0 → L * ℓ₂ = L ^ (Tr₂ + (Int.log L mbar⁻¹).toNat) →
    ∀ σ : ℝ, σ ≤ 1 → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ℓ₁ * L ^ N < ℓ₁ * L ^ (N + 1) ∧
      ∀ x : ProbeLattice,
      |referenceFreeCoeff (L * (ℓ₁ * L ^ (N + 1))) (ℓ₁ * L ^ (N + 1)) ![6, 6 * √2, 6 * √2, 6]
          ρ mbar ((L : ℝ) ^ (-((N + 1 : ℕ) : ℤ)))
          (latticePoint ((L : ℝ) ^ (-((N + 1 : ℕ) : ℤ))) x) β 2| ≤ J * e₁ ^ (-6 * ε) ∧
      |referenceFreeCoeff (L * (ℓ₂ * L ^ N)) (ℓ₂ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2| ≤
        J * e₂ ^ (-6 * ε) ∧
      |referenceFreeCoeff (L * (ℓ₁ * L ^ N)) (ℓ₁ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 4 -
        3 * referenceFreeCoeff (L * (ℓ₁ * L ^ N)) (ℓ₁ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (Matrix.fromBlocks_neg_anticomm Matrix.pauli_mul_add_pauli_mul)) hm hβ).re| ≤
        (Cfr + 1) * e₁ ^ σ ∧
      |referenceFreeCoeff (L * (ℓ₁ * L ^ (N + 1))) (ℓ₁ * L ^ (N + 1)) ![6, 6 * √2, 6 * √2, 6]
          ρ mbar ((L : ℝ) ^ (-((N + 1 : ℕ) : ℤ)))
          (latticePoint ((L : ℝ) ^ (-((N + 1 : ℕ) : ℤ))) x) β 4 -
        3 * referenceFreeCoeff (L * (ℓ₁ * L ^ (N + 1))) (ℓ₁ * L ^ (N + 1))
          ![6, 6 * √2, 6 * √2, 6] ρ mbar ((L : ℝ) ^ (-((N + 1 : ℕ) : ℤ)))
          (latticePoint ((L : ℝ) ^ (-((N + 1 : ℕ) : ℤ))) x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (Matrix.fromBlocks_neg_anticomm Matrix.pauli_mul_add_pauli_mul)) hm hβ).re| ≤
        (Cfr + 1) * e₁ ^ σ ∧
      |referenceFreeCoeff (L * (ℓ₂ * L ^ N)) (ℓ₂ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 4 -
        3 * referenceFreeCoeff (L * (ℓ₂ * L ^ N)) (ℓ₂ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (Matrix.fromBlocks_neg_anticomm Matrix.pauli_mul_add_pauli_mul)) hm hβ).re| ≤
        (Cfr + 1) * e₂ ^ σ := by
  filter_upwards [eventually_exists_abs_referenceFreeCoeff_le_and_four_sub_sub_le hρ hρ1 L hL
    hL5 hε hε4] with m hev
  intro mbar hmbar hmbar1 β hβ r₀ B hanti hr₀ hβs hB hB₁ hB₂
  obtain ⟨J, Cfr, hJ, hCfr, efr, hefr, HF⟩ := hev mbar hmbar hmbar1 β hβ r₀ B hanti hr₀ hβs hB
    hB₁ hB₂
  refine ⟨J, Cfr, hJ, hCfr, efr, hefr, fun e₁ e₂ he₁ he₁₂ he₂ vK₁ Tr₁ ℓ₁ _ hv₁ hT₁ hℓ₁ vK₂ Tr₂ ℓ₂
    _ hv₂ hT₂ hℓ₂ σ hσ ↦ ?_⟩
  obtain ⟨N₁, H₁⟩ := HF e₁ he₁ (he₁₂.le.trans he₂) vK₁ Tr₁ ℓ₁ hv₁ hT₁ hℓ₁ σ hσ
  obtain ⟨N₂, H₂⟩ := HF e₂ (he₁.trans he₁₂) he₂ vK₂ Tr₂ ℓ₂ hv₂ hT₂ hℓ₂ σ hσ
  refine ⟨max N₁ N₂, fun N hN ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · exact mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self N))
      (NeZero.pos ℓ₁)
  · have hN₁ : N₁ ≤ N := le_of_max_le_left hN
    have hN₂ : N₂ ≤ N := le_of_max_le_right hN
    obtain ⟨-, -, h₁⟩ := H₁ N hN₁ x
    obtain ⟨h₁', -, h₁''⟩ := H₁ (N + 1) (hN₁.trans (Nat.le_succ N)) x
    obtain ⟨h₂', -, h₂⟩ := H₂ N hN₂ x
    exact ⟨h₁', h₂', h₁, h₁'', h₂⟩

-- The free-input premise of the leaf-shaped reduction, discharged: the compiled term applies
-- `exists_commonPair_referenceWick_le_of_referenceRemainder` with its premise `hfree` given by
-- `eventually_exists_abs_referenceFreeCoeff_le_of_probeClass` on the facts `hβ`, `hanti`, `hb` of
-- the class; `hsupp`, `hvar` are the reduction's own premises, the others stay binders.
example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {P : Type*} (adm : P → Prop)
    (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ) (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν))
    (hanti : ∀ p, adm p → ∀ μ ν, β p ν μ = -β p μ ν)
    (hsupp : ∀ p, adm p → ∃ r : ℝ, 0 ≤ r ∧ ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ r)
    (hb : ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p (hp : adm p), b mbar hm p =
      (probeFourthResponse ContinuousLinearMap.isCliffordFamily_doubledPauli hm (hβ p hp)).re) :=
  fun i₁ i₂ i₃ i₄ href hroot hvar ↦
    @exists_commonPair_referenceWick_le_of_referenceRemainder ρ hρ hρ1 i₁ i₂ i₃ i₄ P adm β b href
      hroot (eventually_exists_abs_referenceFreeCoeff_le_of_probeClass hρ hρ1 adm β b hβ hanti
        hb) hsupp hvar

-- The same premise discharged in the named-pair form: the compiled term applies
-- `eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder` with `hfree` given by
-- `eventually_exists_abs_referenceFreeCoeff_le_of_probeClass`; the other premises stay binders.
example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {P : Type*} (adm : P → Prop)
    (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ) (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν))
    (hanti : ∀ p, adm p → ∀ μ ν, β p ν μ = -β p μ ν)
    (hsupp : ∀ p, adm p → ∃ r : ℝ, 0 ≤ r ∧ ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ r)
    (hb : ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p (hp : adm p), b mbar hm p =
      (probeFourthResponse ContinuousLinearMap.isCliffordFamily_doubledPauli hm (hβ p hp)).re) :=
  fun i₁ i₂ i₃ i₄ href hroot hvar ↦
    @eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder ρ hρ hρ1 i₁ i₂ i₃ i₄ P adm
      β b href hroot (eventually_exists_abs_referenceFreeCoeff_le_of_probeClass hρ hρ1 adm β b hβ
        hanti hb) hsupp hvar

/-- **Witness of the premises `hβ`, `hanti` of
`eventually_exists_abs_referenceFreeCoeff_le_of_probeClass` at non-constant data**: the multiples
`t β₀`, `t ∈ ℝ`, of the antisymmetric bump two-form `β₀` (`β₀_{01} = φ`, `β₀_{10} = -φ`, the
other components `0`, `φ` the smooth bump at `0` with radii `1/2` and `1`) are smooth of compact
support and antisymmetric, and the class is not constant (`β₀_{01}(0) = φ(0) = 1`). The premise
`hb` holds at this class with `b m̄ t` the response of `t β₀` (the `example` below). SAID FIRST,
what it does not show: any value of `b(f)` or of the coefficients. -/
theorem exists_probeClass_smooth_antisymm_witness :
    ∃ β : ℝ → Fin 3 → Fin 3 → ProbeSpace → ℝ,
      (∀ t μ ν, ContDiff ℝ ∞ (β t μ ν) ∧ HasCompactSupport (β t μ ν)) ∧
      (∀ t μ ν, β t ν μ = -β t μ ν) ∧ β 0 ≠ β 1 := by
  let φ : ContDiffBump (0 : ProbeSpace) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  let β₀ : Fin 3 → Fin 3 → ProbeSpace → ℝ := fun μ ν ↦
    if μ = 0 ∧ ν = 1 then ⇑φ else if μ = 1 ∧ ν = 0 then -⇑φ else 0
  have h₀ : ∀ μ ν, ContDiff ℝ ∞ (β₀ μ ν) ∧ HasCompactSupport (β₀ μ ν) := by
    intro μ ν
    simp only [β₀]
    split_ifs
    · exact ⟨φ.contDiff, φ.hasCompactSupport⟩
    · exact ⟨φ.contDiff.neg, φ.hasCompactSupport.neg⟩
    · exact ⟨contDiff_const, HasCompactSupport.zero⟩
  refine ⟨fun t μ ν y ↦ t * β₀ μ ν y, fun t μ ν ↦ ⟨contDiff_const.mul (h₀ μ ν).1,
    (h₀ μ ν).2.mul_left (f := fun _ : ProbeSpace ↦ t)⟩, fun t μ ν ↦ ?_, fun h ↦ ?_⟩
  · funext y
    fin_cases μ <;> fin_cases ν <;> simp [β₀]
  · have h1 := congrFun (congrFun (congrFun h 0) 1) 0
    simp [β₀, hφ0] at h1

-- The witness class in the probe-class statement: the compiled term gives `hfree`'s binder at the
-- class `t ↦ t β₀`, all admitted, with `b m̄ t` the response of [PR1] at `diag(σ, -σ)`.
example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) : True := by
  obtain ⟨β, hβ, hanti, -⟩ := exists_probeClass_smooth_antisymm_witness
  have := eventually_exists_abs_referenceFreeCoeff_le_of_probeClass hρ hρ1 (fun _ : ℝ ↦ True) β
    (fun mbar hm t ↦
      (probeFourthResponse ContinuousLinearMap.isCliffordFamily_doubledPauli hm (hβ t)).re)
    (fun t _ ↦ hβ t) (fun t _ ↦ hanti t) (fun _ _ _ _ _ ↦ rfl)
  trivial

end AbelianGauge

/-- info: 'AbelianGauge.exists_probeClass_smooth_antisymm_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_probeClass_smooth_antisymm_witness
