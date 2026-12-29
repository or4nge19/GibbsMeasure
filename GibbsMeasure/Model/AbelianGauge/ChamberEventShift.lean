/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberExternalShift

/-!
# The real source shift for events of the zero-flux chamber law

QED3.tex 31a47c5 prop:external-shift (l.16943–16952) in the event form used by the proof of
prop:interacting-complement (l.19161–19166, "the real source shift gives"): for a real source
`a`, every set `S` of curvatures and the native zero-flux law `μ̄`,
`μ̄(1_{F - d a ∈ S} e^{⟨d a, F⟩}) = e^{|d a|²/2} Z_S(a) / Z(0)`, where `Z_S(a)` is the zero-sector
determinant integral restricted to `{F ∈ S}` at the configuration shifted by the source `(a, 0)`
(the external connection `a` in the determinant) and `Z(0)` the normalisation of `μ̄`.

* `integral_zeroFluxLaw_indicator_mul_cexp_pairing_eq`: the identity, from the sectorwise real
  shift `integral_indicator_fluxSector_exp_pairing_eq_shift` and the sector form of the zero-flux
  law `integral_zeroFluxLaw_eq_div_integral_indicator_fluxSector`.

## References

* QED3.tex 31a47c5 prop:external-shift l.16943–16952, l.19161–19166.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm Matrix Set Filter

namespace AbelianGauge

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {s : Type*} [Fintype s] [DecidableEq s]
  {r : ℝ} (σ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)

/-- **The real source shift for events** (QED3.tex 31a47c5 prop:external-shift l.16943–16952, in
the event form of l.19161–19166): for the native zero-flux law of the doubled spins of Hermitian
`σ`, every real source `a` and every set `S` of curvatures,
`μ̄(1_{F - d a ∈ S} e^{⟨d a, F⟩}) = e^{⟨d a, d a⟩/2} Z_S(a) / Z(0)`, with
`Z_S(a) = ∫_{flux 0} e^{-|F(c)|²/2} det 𝒟[τ · e^{i(c + (a, 0))}] 1_S(F(c)) dc` and `Z(0)` the
same integral at `a = 0` without the event. -/
theorem integral_zeroFluxLaw_indicator_mul_cexp_pairing_eq (hr : 0 < r)
    (hσ : ∀ μ, (σ μ).IsHermitian) (a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℝ)
    (S : Set (CubicalCell (∀ i, ZMod (n i)) (Fin 3) 2 → ℝ)) :
    (∫ c, ((S.indicator 1 (fieldStrength _ r 1
          (configurationCongr r 1 (cubicProjHom_steps n).symm c) -
          coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 a) : ℝ) : ℂ) *
        Complex.exp (complexSourcePairing (fun b ↦ (a b : ℂ))
          (configurationCongr r 1 (cubicProjHom_steps n).symm c)) ∂zeroFluxLaw σ w ρ M r) =
      (Real.exp ((∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 a
          p ^ 2) / 2) : ℂ) *
        (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
          {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
            (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
              (chamberDirac (cubicProjHom n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
                (cubicBackground n 1 * linkField (c + ((a, (0 : cocycles ℤ
                  (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (1 + 1))) :
                    Configuration _ r 1)))).det *
              ((S.indicator 1 (fieldStrength _ r 1 c) : ℝ) : ℂ)) c) /
        (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
          {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
            (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
              (chamberDirac (cubicProjHom n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
                (cubicBackground n 1 * linkField c)).det) c) := by
  refine (integral_zeroFluxLaw_eq_div_integral_indicator_fluxSector σ w ρ M hσ (fun c ↦
    ((S.indicator 1 (fieldStrength _ r 1 c - coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod
        (n i))) 1 a) : ℝ) : ℂ) *
      Complex.exp (complexSourcePairing (fun b ↦ (a b : ℂ)) c))).trans ?_
  congr 1
  refine (integral_congr_ae (ae_of_all _ fun c ↦ ?_)).trans
    ((integral_indicator_fluxSector_exp_pairing_eq_shift hr 0 a (fun c ↦
      (chamberDirac (cubicProjHom n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
        (cubicBackground n 1 * linkField c)).det *
      ((S.indicator 1 (fieldStrength _ r 1 c - coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i,
          ZMod (n i))) 1 a) : ℝ) :
        ℂ))).trans ?_)
  · by_cases hc : c ∈ {c | fluxSector n r 1 c = 0}
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc]
      simp only [complexSourcePairing_ofReal, ← Complex.ofReal_exp, Real.exp_sub, Real.exp_neg,
        Complex.ofReal_div, Complex.ofReal_inv]
      ring
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    have hF : fieldStrength _ r 1 (c + ((a, (0 : cocycles ℤ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (1 + 1))) :
          Configuration _ r 1)) - coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1
              a =
        fieldStrength _ r 1 c := by
      rw [map_add, fieldStrength_mk]
      ext p
      simp
    by_cases hc : c ∈ {c | fluxSector n r 1 c = 0}
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc, hF]
      ring
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]

end AbelianGauge
