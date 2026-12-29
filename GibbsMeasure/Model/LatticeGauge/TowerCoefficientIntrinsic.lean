/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerNeutralSector
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticCurvatureScale

/-!
# The constant-curvature coefficient of the tower: its weights, its presentation, its normalisation

The coefficient of `s²` of the tower of `SU(2)` (S19 on `su(2)`,
`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff`) is written with auxiliary
data: the jet scales `s₀ > 0` of the sector columns, through the weights `-w / (2 s₀²)` and the
phases `Θ = -L^{2k} q s₀ θ(e_b, e_a)`, and the side `N₁` of the centred frames of the columns. This
file removes them:

* `normalisedCurvatureCoeff_smul`, `normalisedCurvatureCoeff_smul_of_jet`: **the jet scales
  cancel**: `normalisedCurvatureCoeff` with weights `w · (-1 / (2 s₀²))`, phases `s₀ Θ` and families
  `h(s₀ ·)` equals the one with weights `-w / 2`, phases `Θ` and families `h`
  (`MagneticKernel.curvatureCoeff_smul_of_tendsto`), when the quantized fluxes of `Θ` accumulate
  and the rescaled second differences converge (as for the jets that S19 exports);
* `eq_of_tendsto_atTop_inf_isLinkQuantizedAlong`: **the coefficient does not depend on the
  presentation**: two limits `P`, `P'` of one family along the filters of the link-quantized sides
  (any radii) with coefficients `B`, `B'` along the fluxes link quantized on the tower have
  `B = B'` (`eq_of_tendsto_secondDiff`); with the per-site normaliser of the tower as the family
  (the first statement of S19, in which neither `N₁` nor `s₀` occurs), two valid choices of
  `(N₁, s₀)` give the same coefficient;
* `exists_mul_sectorPhase_planeCurvature_eq_int`,
  `exists_forall_abs_normalisedCurvatureCoeff_planeCurvature_sub_le`: the phases of
  S19 at the plane curvature have a rational direction, so the coefficient with the jets S19 exports
  satisfies the one-loop law under the comparison with the reference `R - w R⁰` (`w = ½` on
  `SU(2)`; the comparison, CMP-WB, is the premise);
* `sectorPhase_physical`, `pathSum_square_linearCurvatureField_physical`,
  `normalisedCurvatureCoeff_physical_of_jet`: **the physical normalisation**
  `θ_k = intPhase (f / (2 ℓ²))`, `ℓ = L^k`, `f` antisymmetric: the fine plaquette flux is
  `f / ℓ²`, the phase of the sector of charge `q` is `s₀ · (q / 2) f`, and the coefficient is the
  normalised coefficient at the phases `(q / 2) f` (those of `sectorRegulated q c f η`) with the
  weights `-w / 2`.

The identification of this coefficient with the print's `B_k` (ID-REAL) and its comparison with
the regulated reference (CMP-WB) are owed. No mass gap is claimed.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The jet scales cancel in the normalised coefficient** (at the weights of
S19): for `s₀ i ≠ 0`, if the quantized fluxes of every `Θ i` accumulate at `0` and the second
differences of the rescaled families converge,
`normalisedCurvatureCoeff f (w · (-1 / (2 s₀²))) (s₀ Θ) (h₀(s₀ ·)) (h₁(s₀ ·)) =`
`normalisedCurvatureCoeff f (-w / 2) Θ h₀ h₁` (`MagneticKernel.curvatureCoeff_smul_of_tendsto`). -/
theorem normalisedCurvatureCoeff_smul {S : Type*} [Fintype S] {n : S → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (f : ι → ι → ℝ) (w s₀ : S → ℝ)
    (hs₀ : ∀ i, s₀ i ≠ 0) (Θ : S → ι → ι → ℝ) (h₀ h₁ : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ)
    (hacc : ∀ i, (𝓝[MagneticKernel.quantizedFluxes ι (Θ i)] (0 : ℝ)).NeBot)
    (hlim : ∀ i, ∃ b, Tendsto (fun σ ↦
      (MagneticKernel.perSiteLogDet (σ • MagneticKernel.intPhase (s₀ i • Θ i)) (h₀ i (s₀ i * σ))
          (h₁ i (s₀ i * σ)) +
        MagneticKernel.perSiteLogDet ((-σ) • MagneticKernel.intPhase (s₀ i • Θ i))
          (h₀ i (s₀ i * -σ)) (h₁ i (s₀ i * -σ)) -
        2 * MagneticKernel.perSiteLogDet ((0 : ℝ) • MagneticKernel.intPhase (s₀ i • Θ i))
          (h₀ i (s₀ i * 0)) (h₁ i (s₀ i * 0))) / (2 * σ ^ 2))
      (𝓝[MagneticKernel.quantizedFluxes ι (s₀ i • Θ i)] 0) (𝓝 b)) :
    normalisedCurvatureCoeff f (fun i ↦ w i * (-(s₀ i ^ 2)⁻¹ / 2)) (fun i ↦ s₀ i • Θ i)
        (fun i σ ↦ h₀ i (s₀ i * σ)) (fun i σ ↦ h₁ i (s₀ i * σ)) =
      normalisedCurvatureCoeff f (fun i ↦ -w i / 2) Θ h₀ h₁ := by
  unfold normalisedCurvatureCoeff
  refine congrArg (4 / (∑ a, ∑ b, f a b ^ 2) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have := hacc i
  obtain ⟨b, hb⟩ := hlim i
  have e := MagneticKernel.curvatureCoeff_smul_of_tendsto (Θ := Θ i) (h₀ := h₀ i) (h₁ := h₁ i)
    (hs₀ i) hb
  beta_reduce
  rw [e]
  have h2 : s₀ i ^ 2 ≠ 0 := pow_ne_zero 2 (hs₀ i)
  calc w i * (-(s₀ i ^ 2)⁻¹ / 2) * (s₀ i ^ 2 * MagneticKernel.curvatureCoeff (Θ i) (h₀ i) (h₁ i))
      = -w i / 2 * ((s₀ i ^ 2)⁻¹ * s₀ i ^ 2) *
          MagneticKernel.curvatureCoeff (Θ i) (h₀ i) (h₁ i) := by ring
    _ = -w i / 2 * MagneticKernel.curvatureCoeff (Θ i) (h₀ i) (h₁ i) := by
        rw [inv_mul_cancel₀ h2, mul_one]

/-- **The jet scales cancel in the normalised coefficient, from the exported jets** (at the
data of S19): `normalisedCurvatureCoeff_smul` for the families `δ₀` (the identity kernel) and `h`,
when every rescaled family `σ ↦ h i (s₀ i σ)` has a jet (`HasTwistedJet 1`) whose symbol of order
zero is invertible and accretive at every momentum: the data that
`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff` exports
(`MagneticKernel.HasTwistedJet.tendsto_perSiteLogDet_secondDifference_single_zero_one`). -/
theorem normalisedCurvatureCoeff_smul_of_jet {S : Type*} [Fintype S] {n : S → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (f : ι → ι → ℝ) (w s₀ : S → ℝ)
    (hs₀ : ∀ i, s₀ i ≠ 0) (Θ : S → ι → ι → ℝ) (h : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ)
    (hacc : ∀ i, (𝓝[MagneticKernel.quantizedFluxes ι (Θ i)] (0 : ℝ)).NeBot)
    (hjet : ∀ i, ∃ (J : MagneticKernel.TJet ι (n i)) (B : ℝ),
      MagneticKernel.HasTwistedJet 1 (fun σ ↦ h i (s₀ i * σ)) J B ∧
      (∀ ξ, IsUnit (MagneticKernel.symbT J.k₀ ξ)) ∧
      ∀ ξ (v : n i → ℂ), 0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT J.k₀ ξ *ᵥ v)).re) :
    normalisedCurvatureCoeff f (fun i ↦ w i * (-(s₀ i ^ 2)⁻¹ / 2)) (fun i ↦ s₀ i • Θ i)
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ)))
        (fun i σ ↦ h i (s₀ i * σ)) =
      normalisedCurvatureCoeff f (fun i ↦ -w i / 2) Θ
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ))) h := by
  refine normalisedCurvatureCoeff_smul f w s₀ hs₀ Θ
    (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ))) h hacc fun i ↦ ?_
  refine (hjet i).elim fun J hJ ↦ hJ.elim fun B hB ↦ ?_
  exact ⟨_, hB.1.tendsto_perSiteLogDet_secondDifference_single_zero_one one_pos hB.2.1 hB.2.2⟩

/-- **The coefficient does not depend on the presentation**: for every family
`a s N` (the per-site normaliser of the tower at the background of flux `s` on the side `N + 1`,
in which neither the frame side `N₁` nor the jet scales `s₀` occur), two limits `P`, `P'` of it
along the filters of the sides on which `s θ` is link quantized (`|s| ≤ r`, `|s| ≤ r'`) whose
normalised second differences `c D_s` converge, along the fluxes link quantized on some side of
the tower, to `B` and `B'` have `B = B'`, as soon as those fluxes accumulate at `0`
(`eq_of_tendsto_secondDiff`; the side filters are nontrivial by
`neBot_atTop_inf_isLinkQuantizedAlong`, the fluxes are symmetric by
`IsLinkQuantizedAlong.neg_smul`, and `0` is quantized on every side). Two outputs of
`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff` (or of its `U(n)` twin) at
two valid frame sides and jet scales give their first and second statements here, so the
normalised coefficient of the tower is the same for both. -/
theorem eq_of_tendsto_atTop_inf_isLinkQuantizedAlong {A : Type*} [CStarAlgebra A] {ι : Type*}
    {L K : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A}
    (hacc : (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}]
      (0 : ℝ)).NeBot)
    (a : ℝ → ℕ → ℝ) {P P' : ℝ → ℝ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hP : ∀ s, |s| ≤ r → Tendsto (a s)
      (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀}) (𝓝 (P s)))
    (hP' : ∀ s, |s| ≤ r' → Tendsto (a s)
      (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀}) (𝓝 (P' s)))
    {c B B' : ℝ}
    (hB : Tendsto (fun s ↦ c * ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2)))
      (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}] 0)
      (𝓝 B))
    (hB' : Tendsto (fun s ↦ c * ((P' s + P' (-s) - 2 * P' 0) / (2 * s ^ 2)))
      (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}] 0)
      (𝓝 B')) :
    B = B' := by
  refine eq_of_tendsto_secondDiff
    (G := fun s ↦ atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀})
    (E := {s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀})
    (fun s hs ↦ hs.2.elim fun N hN ↦ neBot_atTop_inf_isLinkQuantizedAlong hN.1 hN.2)
    (neBot_atTop_inf_isLinkQuantizedAlong one_pos (isLinkQuantizedAlong_zero_smul _ θ t₀))
    (fun s hs ↦ ⟨neg_ne_zero.2 hs.1, hs.2.elim fun N hN ↦ ⟨N, hN.1, hN.2.neg_smul⟩⟩) hacc
    hr hr' hP hP' hB hB'

/-- **The phase of a charge sector at the physical normalisation**: at
`θ_k = intPhase (f / (2 ℓ²))`, `f` antisymmetric, `ℓ ≠ 0`, the phase of S19 of the sector of
charge `q` at the jet scale `s₀`, `Θ_{ab} = -ℓ² q s₀ θ_k(e_b, e_a)`, is `s₀ · (q / 2) f`: the phase
`(q / 2) f` of `sectorRegulated q c f η`, rescaled by `s₀`. -/
theorem sectorPhase_physical {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (q s₀ : ℝ) :
    (fun a b ↦ -(ℓ ^ 2 * (q * s₀)) *
        MagneticKernel.intPhase ((2 * ℓ ^ 2)⁻¹ • f) (Pi.single b 1) (Pi.single a 1)) =
      s₀ • fun a b ↦ q / 2 * f a b := by
  funext a b
  simp only [intPhase_single_single, Pi.smul_apply, smul_eq_mul, hf a b]
  have h2 : ℓ ^ 2 * (2 * ℓ ^ 2)⁻¹ = 1 / 2 := by
    rw [mul_inv, ← mul_assoc, mul_comm (ℓ ^ 2) 2⁻¹, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hℓ), mul_one, one_div]
  calc -(ℓ ^ 2 * (q * s₀)) * ((2 * ℓ ^ 2)⁻¹ * -f a b)
      = ℓ ^ 2 * (2 * ℓ ^ 2)⁻¹ * (q * s₀ * f a b) := by ring
    _ = s₀ * (q / 2 * f a b) := by rw [h2]; ring

/-- **The fine plaquette flux at the physical normalisation**: at
`θ_k = intPhase (f / (2 ℓ²))`, `f` antisymmetric, the sum of the constant curvature field
`B_{θ_k, c}` around every fine plaquette `x → x + e_μ → x + e_μ + e_ν → x + e_ν → x` is
`f_{μν} / ℓ²` (`pathSum_square_linearCurvatureField`): a coarse plaquette of side `ℓ` carries
`ℓ²` of them, the flux `f_{μν}`. -/
theorem pathSum_square_linearCurvatureField_physical {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (ℓ : ℝ) (c : ι → ℝ) (x : ι → ℤ) (μ ν : ι) :
    Abelian.pathSum (Pi.single · 1)
        (linearCurvatureField (MagneticKernel.intPhase ((2 * ℓ ^ 2)⁻¹ • f)) c) x
        [(μ, true), (ν, true), (μ, false), (ν, false)] = (ℓ ^ 2)⁻¹ * f μ ν := by
  rw [pathSum_square_linearCurvatureField, intPhase_single_single, intPhase_single_single,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hf μ ν,
    mul_inv]
  ring

/-- **The coefficient of the charge sectors at the physical normalisation**: at
`θ_k = intPhase (f / (2 ℓ²))`, `f` antisymmetric, `ℓ ≠ 0`, with the phases
`Θᵢ = -ℓ² qᵢ s₀ᵢ θ_k(e_b, e_a)` and the weights `wᵢ · (-1 / (2 s₀ᵢ²))` of S19 on `su(2)`, the
normalised coefficient of the rescaled columns `σ ↦ hᵢ(s₀ᵢ σ)` against `δ₀` is the normalised
coefficient of the columns `hᵢ` at the phases `(qᵢ / 2) f` (those of `sectorRegulated qᵢ c f η`)
with the weights `-wᵢ / 2`, independent of the jet scales: when the quantized fluxes of the phases
`(qᵢ / 2) f` accumulate at `0` and the rescaled columns have the jets S19 exports. For S19 on
`su(2)` take `ℓ = L^k`, `qᵢ = d (r i).1 - d (r i).2` (`= i`), `wᵢ = ½` at the neutral charge and
`1` otherwise. -/
theorem normalisedCurvatureCoeff_physical_of_jet {S : Type*} [Fintype S] {n : S → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) (q w s₀ : S → ℝ) (hs₀ : ∀ i, s₀ i ≠ 0)
    (h : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ)
    (hacc : ∀ i, (𝓝[MagneticKernel.quantizedFluxes ι (fun a b ↦ q i / 2 * f a b)]
      (0 : ℝ)).NeBot)
    (hjet : ∀ i, ∃ (J : MagneticKernel.TJet ι (n i)) (B : ℝ),
      MagneticKernel.HasTwistedJet 1 (fun σ ↦ h i (s₀ i * σ)) J B ∧
      (∀ ξ, IsUnit (MagneticKernel.symbT J.k₀ ξ)) ∧
      ∀ ξ (v : n i → ℂ), 0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT J.k₀ ξ *ᵥ v)).re) :
    normalisedCurvatureCoeff f (fun i ↦ w i * (-(s₀ i ^ 2)⁻¹ / 2))
        (fun i a b ↦ -(ℓ ^ 2 * (q i * s₀ i)) *
          MagneticKernel.intPhase ((2 * ℓ ^ 2)⁻¹ • f) (Pi.single b 1) (Pi.single a 1))
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ)))
        (fun i σ ↦ h i (s₀ i * σ)) =
      normalisedCurvatureCoeff f (fun i ↦ -w i / 2) (fun i a b ↦ q i / 2 * f a b)
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ))) h := by
  have hΘ : (fun i a b ↦ -(ℓ ^ 2 * (q i * s₀ i)) *
      MagneticKernel.intPhase ((2 * ℓ ^ 2)⁻¹ • f) (Pi.single b 1) (Pi.single a 1)) =
      fun i ↦ s₀ i • fun a b ↦ q i / 2 * f a b :=
    funext fun i ↦ sectorPhase_physical hf hℓ (q i) (s₀ i)
  rw [hΘ]
  exact normalisedCurvatureCoeff_smul_of_jet f w s₀ hs₀ (fun i a b ↦ q i / 2 * f a b) h hacc hjet

/-- **The sector phases of S19 at the plane curvature have a rational direction**: for
`θ = intPhase E_{μν}` (`planeCurvature`), every charge `q` and every scale, some `r ≠ 0` makes
`r Θ_{ab}`, `Θ_{ab} = -ℓ² q s₀ θ(e_b, e_a)`, an integer for all `a, b`: `r = -(ℓ² q s₀)⁻¹` when
`ℓ² q s₀ ≠ 0` (then `r Θ_{ab} = [b = μ ∧ a = ν]`), and `r = 1` otherwise (then `Θ = 0`). This is
the premise on the phases of `exists_forall_abs_normalisedCurvatureCoeff_of_exists_jet_sub_le`. -/
theorem exists_mul_sectorPhase_planeCurvature_eq_int {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ ν : ι) (ℓ q s₀ : ℝ) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ a b, ∃ z : ℤ, r * (-(ℓ ^ 2 * (q * s₀)) *
      MagneticKernel.intPhase (planeCurvature μ ν) (Pi.single b 1) (Pi.single a 1)) = z := by
  by_cases h0 : ℓ ^ 2 * (q * s₀) = 0
  · refine ⟨1, one_ne_zero, fun a b ↦ ⟨0, ?_⟩⟩
    rw [h0, neg_zero, zero_mul, mul_zero, Int.cast_zero]
  · refine ⟨-(ℓ ^ 2 * (q * s₀))⁻¹, neg_ne_zero.2 (inv_ne_zero h0), fun a b ↦
      ⟨if b = μ ∧ a = ν then 1 else 0, ?_⟩⟩
    rw [intPhase_single_single, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ h0, one_mul]
    simp only [planeCurvature]
    split_ifs <;> simp

/-- **The one-loop law for the coefficient of S19 on `su(2)` at the plane curvature, under the
comparison** (the composition): for every weight `w` of the neutral part there is `C`,
depending on the dimension `4`, on `τ` and on `w` alone, such that for every antisymmetric
`f ≠ 0`, every `L ≥ 2`, every scale `k`, charges `q`, nonzero jet scales `s₀`, weights `c` and
columns `h` whose rescalings `σ ↦ hᵢ(s₀ᵢ σ)` have the jets S19 on `su(2)` exports, with the phases
of S19 at `θ = intPhase E_{μν}`: there are jets `J` with the normalised coefficient
`4 / ∑ f² · ∑ cᵢ Re 𝒯₂(1 → Jᵢ)`, and the comparison of that number with the reference
`R - w R⁰` within `C'` gives `|B - k c₀| ≤ C' + C`
(`exists_forall_abs_normalisedCurvatureCoeff_of_exists_jet_sub_le` with
`exists_mul_sectorPhase_planeCurvature_eq_int`). For `SU(2)`, `w = ½`. The comparison (CMP-WB) is
the premise; it is not proved here. -/
theorem exists_forall_abs_normalisedCurvatureCoeff_planeCurvature_sub_le {ι N : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype N] (hd : Fintype.card ι = 4) (τ : N → ℝ) (w : ℝ) :
    ∃ C : ℝ, ∀ {f : ι → ι → ℝ}, (∀ a b, f b a = -f a b) → f ≠ 0 → ∀ {L : ℕ}, 2 ≤ L →
      ∀ (k : ℕ) {S : Type*} [Fintype S] {n : S → Type*} [∀ i, Fintype (n i)]
        [∀ i, DecidableEq (n i)] (c q s₀ : S → ℝ) (μ ν : ι)
        {h : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ},
      (∀ i, ∃ (J : MagneticKernel.TJet ι (n i)) (B : ℝ),
        MagneticKernel.HasTwistedJet 1 (fun σ ↦ h i (s₀ i * σ)) J B ∧
        (∀ ξ, IsUnit (MagneticKernel.symbT J.k₀ ξ)) ∧
        ∀ ξ (v : n i → ℂ), 0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT J.k₀ ξ *ᵥ v)).re) →
      ∃ J : ∀ i, MagneticKernel.TJet ι (n i),
        (∀ i, ∃ B, MagneticKernel.HasTwistedJet 1 (fun σ ↦ h i (s₀ i * σ)) (J i) B) ∧
        normalisedCurvatureCoeff f c (fun i a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * (q i * s₀ i)) *
              MagneticKernel.intPhase (planeCurvature μ ν) (Pi.single b 1) (Pi.single a 1))
            (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ)))
            (fun i σ ↦ h i (s₀ i * σ)) =
          4 / (∑ a, ∑ b, f a b ^ 2) * ∑ i, c i * (MagneticSymbol.regulatorTransgression
            (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * (q i * s₀ i)) *
              MagneticKernel.intPhase (planeCurvature μ ν) (Pi.single b 1) (Pi.single a 1)) 0
            (MagneticKernel.TJet.one : MagneticKernel.TJet ι (n i)).symb (J i).symb).re ∧
        ∀ {C' : ℝ}, |4 / (∑ a, ∑ b, f a b ^ 2) * ∑ i, c i * (MagneticSymbol.regulatorTransgression
            (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * (q i * s₀ i)) *
              MagneticKernel.intPhase (planeCurvature μ ν) (Pi.single b 1) (Pi.single a 1)) 0
            (MagneticKernel.TJet.one : MagneticKernel.TJet ι (n i)).symb (J i).symb).re -
          (regulatedReferenceCoeff τ f ((L : ℝ) ^ k)⁻¹ - w * (4 / (∑ a, ∑ b, f a b ^ 2) *
            ∑ j, ∑ j', if τ j = τ j' then
              sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f ((L : ℝ) ^ k)⁻¹ else 0))| ≤ C' →
        |normalisedCurvatureCoeff f c (fun i a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * (q i * s₀ i)) *
              MagneticKernel.intPhase (planeCurvature μ ν) (Pi.single b 1) (Pi.single a 1))
            (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ)))
            (fun i σ ↦ h i (s₀ i * σ)) -
          k * oneLoopConstant (casimirConstant τ) (L : ℝ)| ≤ C' + C := by
  obtain ⟨C, hC⟩ := exists_forall_abs_normalisedCurvatureCoeff_of_exists_jet_sub_le hd τ w
  refine ⟨C, fun {f} hf hf0 {L} hL k S _ n _ _ c q s₀ μ ν h hjet ↦ ?_⟩
  have hL' : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  exact hC hf hf0 hL' k c (h := fun i σ ↦ h i (s₀ i * σ)) hjet fun i ↦
    exists_mul_sectorPhase_planeCurvature_eq_int μ ν ((L ^ k : ℕ) : ℝ) (q i) (s₀ i)

end LatticeGauge

/-! ### Axiom guards -/

/-- info: 'LatticeGauge.normalisedCurvatureCoeff_smul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalisedCurvatureCoeff_smul

/-- info: 'LatticeGauge.normalisedCurvatureCoeff_smul_of_jet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalisedCurvatureCoeff_smul_of_jet

/-- info: 'LatticeGauge.eq_of_tendsto_atTop_inf_isLinkQuantizedAlong' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_of_tendsto_atTop_inf_isLinkQuantizedAlong

/-- info: 'LatticeGauge.sectorPhase_physical' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sectorPhase_physical

/-- info: 'LatticeGauge.pathSum_square_linearCurvatureField_physical' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathSum_square_linearCurvatureField_physical

/-- info: 'LatticeGauge.normalisedCurvatureCoeff_physical_of_jet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalisedCurvatureCoeff_physical_of_jet

/-- info: 'LatticeGauge.exists_mul_sectorPhase_planeCurvature_eq_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mul_sectorPhase_planeCurvature_eq_int

/-- info: 'LatticeGauge.exists_forall_abs_normalisedCurvatureCoeff_planeCurvature_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_forall_abs_normalisedCurvatureCoeff_planeCurvature_sub_le
