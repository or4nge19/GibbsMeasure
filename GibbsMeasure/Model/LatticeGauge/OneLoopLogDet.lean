/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.OneLoopOperator
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticLogDet
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticSymbolSymmetry

/-!
# The one-loop determinants per cell of a sector to second order in the curvature

The proper-time logarithmic determinants per cell (`MagneticKernel.properTimeLogDet`) of the
Hermitian Feynman operator and of the Faddeev–Popov operator of the sector `(q, c)`, at the
constant curvature `s f` and mass `m > 0`, relative to `s = 0`, are, for small `s`,
`s L₁ + s² logDetCoeff + O(|s|³)`, the coefficient of `s²` being the coefficient of the symbol
calculus (`exists_feynman_properTimeLogDet`, `exists_ghost_properTimeLogDet`). Hence
**the proper-time one-loop functional per cell of a sector,
`-½ log det_□ (D²_W + η²) + log det_□ (Δ₀ + η²)` relative to the trivial background, is
`s² sectorReference q c f η + O(|s|³)`** (`exists_abs_sectorProperTime_sub_sq_le`): the term of
first order vanishes, the coefficients `properTimeCoeff … 1` being Brillouin-zone integrals of
`φ'(ε) tr H₁`, odd under `κ ↦ -κ` (`trace_gluonH1_neg`,
`MagneticKernel.heatCoeff_one_eq_zero_of_odd`).

The interchange of the `s`-expansion with the proper-time integral rests on the diagonal
dominance of the kernel of order zero, the lattice Laplacian (`‖K_Δ - 2d δ₀‖₁ ≤ 2d`), through
the scalar shift `τ(e^{-σ(2d + H')}) = e^{-2dσ} τ(e^{-σH'})` and the sharp growth `(2d + O(|s|))^N`
of the twisted powers (`MagneticKernel.exists_abs_properTimeLogDet_sub_le`).
-/

@[expose] public section

open Complex MeasureTheory Set MagneticKernel
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- The trace of the gluon symbol of order one is odd in the momentum. -/
theorem trace_gluonH1_neg (q : ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) :
    (gluonH1 q f (-κ)).trace = -(gluonH1 q f κ).trace := by
  simp [Matrix.trace, gluonH1, Real.sin_neg, Finset.sum_neg_distrib]

/-- **The proper-time logarithmic determinant per cell of the Hermitian Feynman operator of a
sector to second order in the curvature**: there are a kernel jet `J` with
`symb J.k₁ = gluonH1 q f`, `symb J.k₂ = gluonH2 q c f`, and for every `m > 0` constants
`s₀ > 0`, `C` with `|L(s) - s L₁ - s² logDetCoeff (q f/2) (gluonH1 q f) (gluonH2 q c f) m| ≤
C |s|³` for `|s| ≤ s₀`. -/
theorem exists_feynman_properTimeLogDet [Nonempty ι] (q c : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) :
    ∃ J : KJet ι ι, (∀ κ, symb J.k₁ κ = gluonH1 q f κ) ∧ (∀ κ, symb J.k₂ κ = gluonH2 q c f κ) ∧
      (∀ m, properTimeCoeff (fun a b ↦ q / 2 * f a b) J m 1 = 0) ∧
      ∀ m : ℝ, 0 < m → ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
        |properTimeLogDet (s • chargePhase q f) (hermK (feynmanRKernel q c (s • f)))
            (hermK (feynmanRKernel q c 0)) m -
          s * properTimeCoeff (fun a b ↦ q / 2 * f a b) J m 1 -
          s ^ 2 * MagneticSymbol.logDetCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f)
            (gluonH2 q c f) m| ≤ C * |s| ^ 3 := by
  have hΘ : ∀ a b, (fun a b ↦ q / 2 * f a b) b a = -(fun a b ↦ q / 2 * f a b) a b :=
    fun a b ↦ by simp only [hf a b, mul_neg]
  have hsymb (s : ℝ) (κ : ι → ℝ) : symb (hermK (feynmanRKernel q c (s • f))) κ =
      gluonSymbol q c (s • f) κ := symb_hermK_feynmanRKernel q c (smul_antisymm hf s) κ
  have h00 (κ : ι → ℝ) : symb (hermK (feynmanRKernel q c ((0 : ℝ) • f))) κ =
      (latticeLaplaceSymbol κ : ℂ) • 1 := by
    rw [hsymb, zero_smul, gluonSymbol_zero]
  obtain ⟨J, D, hJ0, ⟨r, hJr⟩, hD, hD0, hD2, hpt⟩ :=
    (isExpFamily_feynman q c f).exists_properTimeLogDet (fun a b ↦ q / 2 * f a b) hΘ h00
  have hDeq (s : ℝ) (κ : ι → ℝ) (ρ σ : ι) : D s κ ρ σ = gluonSymbolDeriv q c f s κ ρ σ := by
    have h1 := hD s κ ρ σ
    have e : (fun t ↦ symb (hermK (feynmanRKernel q c (t • f))) κ ρ σ) =
        fun t ↦ gluonSymbol q c (t • f) κ ρ σ := funext fun t ↦ by rw [hsymb]
    rw [e] at h1
    exact h1.unique (hasDerivAt_gluonSymbol_apply q c f κ ρ σ s)
  have hJ1 (κ : ι → ℝ) : symb J.k₁ κ = gluonH1 q f κ := by
    ext ρ σ
    rw [← hD0 κ, hDeq 0 κ ρ σ, gluonSymbolDeriv_zero]
  have hJ2 (κ : ι → ℝ) : symb J.k₂ κ = gluonH2 q c f κ := by
    ext ρ σ
    have h1 := hD2 κ ρ σ
    have e : (fun t ↦ D t κ ρ σ) = fun t ↦ gluonSymbolDeriv q c f t κ ρ σ :=
      funext fun t ↦ hDeq t κ ρ σ
    rw [e] at h1
    have := h1.unique (hasDerivAt_gluonSymbolDeriv_apply q c f κ ρ σ)
    linear_combination this / 2
  have hodd (κ : ι → ℝ) : (symb J.k₁ (-κ)).trace = -(symb J.k₁ κ).trace := by
    rw [hJ1, hJ1, trace_gluonH1_neg]
  refine ⟨J, hJ1, hJ2, fun m ↦ ?_, fun m hm ↦ ?_⟩
  · simp [properTimeCoeff, heatCoeff_one_eq_zero_of_odd _ hΘ J hJ0 hJr hodd]
  obtain ⟨s₀, hs₀, C, hC⟩ := hpt m hm
  refine ⟨s₀, hs₀, C, fun s hs ↦ ?_⟩
  have := hC s hs
  rwa [show symb J.k₁ = gluonH1 q f from funext hJ1,
    show symb J.k₂ = gluonH2 q c f from funext hJ2, zero_smul] at this

omit [LinearOrder ι] in
/-- **The proper-time logarithmic determinant per cell of the Faddeev–Popov operator of a sector
to second order in the curvature**: the coefficient of `s²` is
`logDetCoeff (q f/2) 0 0 m`. -/
theorem exists_ghost_properTimeLogDet [Nonempty ι] (q : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) :
    ∃ J : KJet ι Unit, (∀ m, properTimeCoeff (fun a b ↦ q / 2 * f a b) J m 1 = 0) ∧
      ∀ m : ℝ, 0 < m → ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      |properTimeLogDet (s • chargePhase q f) (ghostRKernel (chargePhase q (s • f)))
          (ghostRKernel (chargePhase q 0)) m -
        s * properTimeCoeff (fun a b ↦ q / 2 * f a b) J m 1 -
        s ^ 2 * MagneticSymbol.logDetCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0)
          (fun _ ↦ 0) m| ≤ C * |s| ^ 3 := by
  have hΘ : ∀ a b, (fun a b ↦ q / 2 * f a b) b a = -(fun a b ↦ q / 2 * f a b) a b :=
    fun a b ↦ by simp only [hf a b, mul_neg]
  have hsymb (s : ℝ) (κ : ι → ℝ) : symb (ghostRKernel (chargePhase q (s • f))) κ =
      (latticeLaplaceSymbol κ : ℂ) • 1 := by
    rw [symb_ghostRKernel, ghostKernelSymbol_chargePhase q (smul_antisymm hf s)]
  obtain ⟨J, D, hJ0, ⟨r, hJr⟩, hD, hD0, hD2, hpt⟩ :=
    (isExpFamily_ghost q f).exists_properTimeLogDet (fun a b ↦ q / 2 * f a b) hΘ (hsymb 0)
  have hDeq (s : ℝ) (κ : ι → ℝ) (ρ σ : Unit) : D s κ ρ σ = 0 := by
    have h1 := hD s κ ρ σ
    have e : (fun t ↦ symb (ghostRKernel (chargePhase q (t • f))) κ ρ σ) =
        fun _ ↦ ((latticeLaplaceSymbol κ : ℂ) • (1 : Matrix Unit Unit ℂ)) ρ σ :=
      funext fun t ↦ by rw [hsymb]
    rw [e] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have hJ1 (κ : ι → ℝ) : symb J.k₁ κ = 0 := by
    ext ρ σ
    rw [← hD0 κ, hDeq 0 κ ρ σ, Matrix.zero_apply]
  have hJ2 (κ : ι → ℝ) : symb J.k₂ κ = 0 := by
    ext ρ σ
    have h1 := hD2 κ ρ σ
    have e : (fun t ↦ D t κ ρ σ) = fun _ ↦ (0 : ℂ) := funext fun t ↦ hDeq t κ ρ σ
    rw [e] at h1
    have := h1.unique (hasDerivAt_const _ _)
    rw [Matrix.zero_apply]
    linear_combination this / 2
  refine ⟨J, fun m ↦ ?_, fun m hm ↦ ?_⟩
  · simp [properTimeCoeff, heatCoeff_one_eq_zero_of_odd _ hΘ J hJ0 hJr (fun κ ↦ by
      rw [hJ1, hJ1]; simp)]
  obtain ⟨s₀, hs₀, C, hC⟩ := hpt m hm
  refine ⟨s₀, hs₀, C, fun s hs ↦ ?_⟩
  have := hC s hs
  rwa [show symb J.k₁ = fun _ ↦ 0 from funext hJ1, show symb J.k₂ = fun _ ↦ 0 from funext hJ2,
    zero_smul] at this

/-- **The proper-time one-loop functional per cell of a sector to second order in the
curvature**: `-½ L_gl(s) + L_gh(s) = s L₁ + s² sectorReference q c f η + O(|s|³)`, `L_gl`, `L_gh`
the proper-time logarithmic determinants per cell, relative to `s = 0`, of the Hermitian Feynman
operator and of the Faddeev–Popov operator at the curvature `s f` and mass `η²`. -/
theorem exists_abs_sectorProperTime_sub_le [Nonempty ι] (q c : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) {η : ℝ} (hη : 0 < η) :
    ∃ L₁ : ℝ, ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      |(-(1 / 2) * properTimeLogDet (s • chargePhase q f) (hermK (feynmanRKernel q c (s • f)))
            (hermK (feynmanRKernel q c 0)) (η ^ 2) +
          properTimeLogDet (s • chargePhase q f) (ghostRKernel (chargePhase q (s • f)))
            (ghostRKernel (chargePhase q 0)) (η ^ 2)) -
        s * L₁ - s ^ 2 * sectorReference q c f η| ≤ C * |s| ^ 3 := by
  have hm : 0 < η ^ 2 := by positivity
  obtain ⟨Jg, -, -, -, hg⟩ := exists_feynman_properTimeLogDet q c hf
  obtain ⟨Jh, -, hh⟩ := exists_ghost_properTimeLogDet q hf
  obtain ⟨s₁, hs₁, C₁, h₁⟩ := hg (η ^ 2) hm
  obtain ⟨s₂, hs₂, C₂, h₂⟩ := hh (η ^ 2) hm
  refine ⟨-(1 / 2) * properTimeCoeff (fun a b ↦ q / 2 * f a b) Jg (η ^ 2) 1 +
    properTimeCoeff (fun a b ↦ q / 2 * f a b) Jh (η ^ 2) 1, min s₁ s₂, lt_min hs₁ hs₂,
    C₁ / 2 + C₂, fun s hs ↦ ?_⟩
  have a := h₁ s (hs.trans (min_le_left _ _))
  have b := h₂ s (hs.trans (min_le_right _ _))
  rw [sectorReference]
  set X := properTimeLogDet (s • chargePhase q f) (hermK (feynmanRKernel q c (s • f)))
    (hermK (feynmanRKernel q c 0)) (η ^ 2)
  set Y := properTimeLogDet (s • chargePhase q f) (ghostRKernel (chargePhase q (s • f)))
    (ghostRKernel (chargePhase q 0)) (η ^ 2)
  set P := properTimeCoeff (fun a b ↦ q / 2 * f a b) Jg (η ^ 2) 1
  set Q := properTimeCoeff (fun a b ↦ q / 2 * f a b) Jh (η ^ 2) 1
  set U := MagneticSymbol.logDetCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f)
    (gluonH2 q c f) (η ^ 2)
  set V := MagneticSymbol.logDetCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0)
    (fun _ ↦ 0) (η ^ 2)
  have e : -(1 / 2) * X + Y - s * (-(1 / 2) * P + Q) - s ^ 2 * (-(1 / 2) * U + V) =
      -(1 / 2) * (X - s * P - s ^ 2 * U) + (Y - s * Q - s ^ 2 * V) := by ring
  rw [e]
  calc |-(1 / 2) * (X - s * P - s ^ 2 * U) + (Y - s * Q - s ^ 2 * V)|
      ≤ |-(1 / 2) * (X - s * P - s ^ 2 * U)| + |Y - s * Q - s ^ 2 * V| := abs_add_le _ _
    _ = 1 / 2 * |X - s * P - s ^ 2 * U| + |Y - s * Q - s ^ 2 * V| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ 1 / 2 * (C₁ * |s| ^ 3) + C₂ * |s| ^ 3 := by gcongr
    _ = (C₁ / 2 + C₂) * |s| ^ 3 := by ring

/-- **The proper-time one-loop functional per cell of a sector has no term of first order in the
curvature**: `-½ L_gl(s) + L_gh(s) = s² sectorReference q c f η + O(|s|³)`. The coefficient of
order one of each heat trace is the Brillouin-zone integral of `φ'(ε) tr H₁`, odd under
`κ ↦ -κ` (`MagneticKernel.heatCoeff_one_eq_zero_of_odd`). -/
theorem exists_abs_sectorProperTime_sub_sq_le [Nonempty ι] (q c : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      |(-(1 / 2) * properTimeLogDet (s • chargePhase q f) (hermK (feynmanRKernel q c (s • f)))
            (hermK (feynmanRKernel q c 0)) (η ^ 2) +
          properTimeLogDet (s • chargePhase q f) (ghostRKernel (chargePhase q (s • f)))
            (ghostRKernel (chargePhase q 0)) (η ^ 2)) -
        s ^ 2 * sectorReference q c f η| ≤ C * |s| ^ 3 := by
  have hm : 0 < η ^ 2 := by positivity
  obtain ⟨Jg, -, -, hPg, hg⟩ := exists_feynman_properTimeLogDet q c hf
  obtain ⟨Jh, hPh, hh⟩ := exists_ghost_properTimeLogDet q hf
  obtain ⟨s₁, hs₁, C₁, h₁⟩ := hg (η ^ 2) hm
  obtain ⟨s₂, hs₂, C₂, h₂⟩ := hh (η ^ 2) hm
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, C₁ / 2 + C₂, fun s hs ↦ ?_⟩
  have a := h₁ s (hs.trans (min_le_left _ _))
  have b := h₂ s (hs.trans (min_le_right _ _))
  rw [hPg, mul_zero, sub_zero] at a
  rw [hPh, mul_zero, sub_zero] at b
  rw [sectorReference]
  set X := properTimeLogDet (s • chargePhase q f) (hermK (feynmanRKernel q c (s • f)))
    (hermK (feynmanRKernel q c 0)) (η ^ 2)
  set Y := properTimeLogDet (s • chargePhase q f) (ghostRKernel (chargePhase q (s • f)))
    (ghostRKernel (chargePhase q 0)) (η ^ 2)
  set U := MagneticSymbol.logDetCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f)
    (gluonH2 q c f) (η ^ 2)
  set V := MagneticSymbol.logDetCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0)
    (fun _ ↦ 0) (η ^ 2)
  have e : -(1 / 2) * X + Y - s ^ 2 * (-(1 / 2) * U + V) =
      -(1 / 2) * (X - s ^ 2 * U) + (Y - s ^ 2 * V) := by ring
  rw [e]
  calc |-(1 / 2) * (X - s ^ 2 * U) + (Y - s ^ 2 * V)|
      ≤ |-(1 / 2) * (X - s ^ 2 * U)| + |Y - s ^ 2 * V| := abs_add_le _ _
    _ = 1 / 2 * |X - s ^ 2 * U| + |Y - s ^ 2 * V| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ 1 / 2 * (C₁ * |s| ^ 3) + C₂ * |s| ^ 3 := by gcongr
    _ = (C₁ / 2 + C₂) * |s| ^ 3 := by ring

end LatticeGauge
