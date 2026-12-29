/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberExternalPartition
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxHarmonic

/-!
# The external source shift for the zero-flux chamber law

The normalized configuration integral is the existing `zeroFluxLaw`. Its complex source shift
uses the actual twist-averaged external partition function, with bilinear source energy.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm Matrix Set Filter

namespace AbelianGauge

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {s : Type*} [Fintype s] [DecidableEq s]
  {r : ℝ} (σ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)

/-- The native zero-flux law is the normalized determinant integral on the same quotient,
after identifying the propositionally equal unit and projected steps. -/
theorem integral_zeroFluxLaw_eq_div_integral_indicator_fluxSector
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (g : Configuration (fun i : Fin 3 ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 → ℂ) :
    (∫ c, g (configurationCongr r 1 (cubicProjHom_steps n).symm c)
      ∂zeroFluxLaw σ w ρ M r) =
      (∫ c : Configuration (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
        {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
          (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
            (chamberDirac (cubicProjHom n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ M (cubicBackground n 1 * linkField c)).det * g c) c) /
        (∫ c : Configuration (fun i : Fin 3 ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
          {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
            (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
              (chamberDirac (cubicProjHom n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
                w ρ M (cubicBackground n 1 * linkField c)).det) c) := by
  let T := configurationCongr r 1 (cubicProjHom_steps n).symm
  let Q := fun g : Configuration (fun i : Fin 3 ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 → ℂ ↦
    ∫ c, {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
      (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
        (chamberDirac (cubicProjHom n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ M (cubicBackground n 1 * linkField c)).det * g c) c
  have hQ (g) : Q g = ∫ c, (zeroFluxIndicator n r c : ℂ) *
      (g (T c) * (Real.exp (-(∑ p, fieldStrength _ r 1 c p ^ 2) / 2) : ℂ) *
        (chamberWeight (cubicProjHom n) σ w ρ M (cubicBackground n 1) c : ℂ)) := by
    dsimp only [Q]
    rw [← integral_configurationCongr (cubicProjHom_steps n).symm]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    have hlink : linkField (T c) = linkField c := by
      funext b
      simp only [T, linkField, phase_configurationCongr]
    have hfield : fieldStrength (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 (T c) =
        fieldStrength (fun i : Fin 3 ↦ cubicProjHom n (Pi.single i 1)) r 1 c :=
      fieldStrength_configurationCongr (cubicProjHom_steps n).symm c
    change {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
      (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
        (chamberDirac (cubicProjHom n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ M (cubicBackground n 1 * linkField c)).det * g c) (T c) = _
    by_cases hc : T c ∈ {c | fluxSector n r 1 c = 0}
    · have hz : zeroFluxIndicator n r c = 1 := by
        change {c | fluxSector n r 1 c = 0}.indicator (fun _ ↦ (1 : ℝ)) (T c) = 1
        simp only [indicator_of_mem hc]
      simp only [hz, indicator_of_mem hc, Complex.ofReal_one, one_mul, hlink, hfield,
        det_chamberDirac_fromBlocks_neg_eq_normSq _ _ _ _ _ hσ, chamberWeight, neg_div]
      ring
    · have hz : zeroFluxIndicator n r c = 0 := by
        change {c | fluxSector n r 1 c = 0}.indicator (fun _ ↦ (1 : ℝ)) (T c) = 0
        exact indicator_of_notMem hc _
      simp only [hz, indicator_of_notMem hc, Complex.ofReal_zero, zero_mul]
  let Z := RandomField.shiftedPartition volume
    (fieldStrength (fun ν ↦ cubicProjHom n (Pi.single ν 1)) r 1)
    (fun c ↦ chamberWeight (cubicProjHom n) σ w ρ M (cubicBackground n 1) c *
      zeroFluxIndicator n r c) 0
  have hZ : (Z.toReal : ℂ) = Q (fun _ ↦ 1) := by
    have h := ofReal_toReal_shiftedPartition
      (volume : Measure (Configuration (fun ν : Fin 3 ↦
        cubicProjHom n (Pi.single ν 1)) r 1))
      (F := fieldStrength (fun ν : Fin 3 ↦ cubicProjHom n (Pi.single ν 1)) r 1)
      (w := fun c ↦ chamberWeight (cubicProjHom n) σ w ρ M (cubicBackground n 1) c *
        zeroFluxIndicator n r c) measurable_fieldStrength
      ((measurable_normSq_det_chamberDirac_linkField (cubicProjHom n) σ w ρ M
        (cubicBackground n 1)).mul measurable_zeroFluxIndicator)
      (fun c ↦ mul_nonneg (Complex.normSq_nonneg _) (zeroFluxIndicator_nonneg c)) 0
    change (Z.toReal : ℂ) = _ at h
    rw [h, hQ]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    simp only [Pi.zero_apply, add_zero, one_mul]
    push_cast
    ring
  have hQ1 : Q (fun _ ↦ 1) = ∫ c, {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
      (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
        (chamberDirac (cubicProjHom n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ M (cubicBackground n 1 * linkField c)).det) c := by
    simp only [Q, mul_one]
  rw [integral_zeroFluxLaw, ← hQ, ← hQ1, ← hZ]
  change (Z.toReal : ℂ)⁻¹ * Q g = Q g / (Z.toReal : ℂ)
  rw [div_eq_mul_inv, mul_comm]

/-- **QED3 `prop:external-shift` on the native zero-flux law**, in any Euclidean
parametrization of the source's transverse space. All complex one-cochains are allowed;
the quadratic form has no complex conjugation. -/
theorem integral_zeroFluxLaw_cexp_pairing_eq (hr : 0 < r)
    (hσ : ∀ μ, (σ μ).IsHermitian)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ) :
    (∫ c, Complex.exp (complexSourcePairing a
      (configurationCongr r 1 (cubicProjHom_steps n).symm c)) ∂zeroFluxLaw σ w ρ M r) =
      Complex.exp (complexSourceEnergy a / 2) *
        chamberExternalPartition (r := r) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ M (cubicBackground n 1) f a /
        chamberExternalPartition (r := r) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ M (cubicBackground n 1) f 0 := by
  rw [integral_zeroFluxLaw_eq_div_integral_indicator_fluxSector (n := n) (r := r)
    σ w ρ M hσ (fun c ↦ Complex.exp (complexSourcePairing a c))]
  exact integral_indicator_fluxSector_det_cexp_pairing_div_eq
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M (cubicBackground n 1) f hr hf a

/-- **QED3 `prop:external-shift`**, with the printed chamber weights, Pauli doubling,
antiperiodic spinors, `r_q = 2π/q`, arbitrary real lattice mass, and every complex source.
The transverse measure is the Euclidean measure on the native orthogonal complement of the
closed cochains. No analytic or domination premise is added to the manuscript's hypotheses. -/
theorem external_shift (m : Fin 3 → ℕ) (hm : ∀ i, 4 ≤ m i) {q ρ₀ : ℝ} (hq : 0 < q)
    (_hρ : 0 < ρ₀ ∧ ρ₀ < 1) (μ : ℝ)
    (a : CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1 → ℂ) :
    letI : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
    let rq := 2 * Real.pi / q
    let weight : Fin 4 → ℝ := ![6, 6 * √2, 6 * √2, 6]
    let mass := μ + ρ₀ / 2 * ∑ i, weight i
    let P := (cocycles ℝ (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1).map
      (WithLp.linearEquiv 2 ℝ
        (CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1 → ℝ)).symm.toLinearMap
    (∫ c, Complex.exp (complexSourcePairing a
      (configurationCongr rq 1 (cubicProjHom_steps m).symm c))
        ∂zeroFluxLaw pauli weight ρ₀ mass rq) =
      Complex.exp (complexSourceEnergy a / 2) *
        chamberExternalPartition (r := rq) (fun i ↦ fromBlocks (pauli i) 0 0 (-pauli i))
          weight ρ₀ mass (cubicBackground m 1) Pᗮ.subtypeₗᵢ a /
        chamberExternalPartition (r := rq) (fun i ↦ fromBlocks (pauli i) 0 0 (-pauli i))
          weight ρ₀ mass (cubicBackground m 1) Pᗮ.subtypeₗᵢ 0 := by
  let : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  dsimp only
  apply integral_zeroFluxLaw_cexp_pairing_eq pauli _ _ _
    (div_pos (mul_pos two_pos Real.pi_pos) hq) isHermitian_pauli
  intro x
  constructor
  · rintro ⟨v, rfl⟩ u hu
    have h := (Submodule.mem_orthogonal _ _).mp v.2 (WithLp.toLp 2 u)
      (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  · intro hx
    refine ⟨⟨x, (Submodule.mem_orthogonal _ _).mpr ?_⟩, rfl⟩
    rintro v ⟨u, hu, rfl⟩
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hx u hu

end AbelianGauge
