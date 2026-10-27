/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Quadrature
public import GibbsMeasure.Model.ChamberDirac.FreeKernelInverse
public import GibbsMeasure.Model.ChamberDirac.LogSymbol

/-!
# The two-photon response of the free chamber symbol

This file owns the momentum-space two-photon integrand and its finite- and infinite-volume
polarizations. They are the native chamber-symbol objects in [PR1] §5.2: the finite response is
sampled at the antiperiodic fermion momenta, while the infinite response is its Haar integral on
the momentum torus.

## Main definitions

* `complexChamberSymbolSecondDeriv`: the contact vertex `W_μ = ∂_μ² 𝒟`.
* `complexPolarizationIntegrand`: the contact term minus the fermion bubble.
* `finiteChamberPolarization`: `Π^{η,R}` with `n = R / η`.
* `infiniteChamberPolarization`: `Π^η`, retaining the lattice symbol but no volume parameter.

## References

* [PR1] *Positive probes and free response*, §5.2, lines 1382--1630, especially
  (response-polarization-integrand) and (response-polarization-kernels).
-/

@[expose] public section

noncomputable section

open Complex Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

local instance measureSpaceUnitAddCircleFreePolarization : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-! ### Momentum vertices -/

/-- The second derivative `W_μ = ∂_μ² 𝒟` of the complex chamber symbol. -/
def complexChamberSymbolSecondDeriv (μ : Fin (n + 1))
    (p : ℂ × (Fin (n + 1) → ℂ)) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s)
      ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  fderiv ℂ (complexChamberSymbolDeriv (s := s) γ w ρ μ) p (0, Pi.single μ 1)

theorem contDiff_complexChamberSymbolSecondDeriv (μ : Fin (n + 1))
    {N : WithTop ℕ∞} :
    ContDiff ℂ N (complexChamberSymbolSecondDeriv (s := s) γ w ρ μ) :=
  ((contDiff_complexChamberSymbolDeriv (s := s) γ w ρ μ (N := ⊤)).fderiv_right
    le_top).clm_apply contDiff_const |>.of_le le_top

theorem complexChamberSymbolSecondDeriv_add_two_pi_mul (μ : Fin (n + 1)) (m : ℂ)
    (z : Fin (n + 1) → ℂ) (k : Fin (n + 1) → ℤ) :
    complexChamberSymbolSecondDeriv (s := s) γ w ρ μ
        (m, z + fun ν ↦ 2 * Real.pi * (k ν : ℂ)) =
      complexChamberSymbolSecondDeriv γ w ρ μ (m, z) := by
  set v : ℂ × (Fin (n + 1) → ℂ) :=
    (0, fun ν ↦ 2 * Real.pi * (k ν : ℂ))
  have hper :
      (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
          complexChamberSymbolDeriv (s := s) γ w ρ μ (p + v)) =
        complexChamberSymbolDeriv γ w ρ μ := by
    funext p
    rcases p with ⟨m', z'⟩
    simpa [v] using
      complexChamberSymbolDeriv_add_two_pi_mul γ w ρ μ m' z' k
  have h := fderiv_comp_add_right (𝕜 := ℂ)
    (f := complexChamberSymbolDeriv (s := s) γ w ρ μ) (x := (m, z)) v
  rw [hper] at h
  have hv : ((m, z) : ℂ × (Fin (n + 1) → ℂ)) + v =
      (m, z + fun ν ↦ 2 * Real.pi * (k ν : ℂ)) := by
    simp [v]
  rw [complexChamberSymbolSecondDeriv, complexChamberSymbolSecondDeriv]
  exact congrArg (fun L ↦ L (0, Pi.single μ 1)) (hv ▸ h.symm)

/-! ### The response integrand -/

/-- The complexified two-photon integrand
`δ_{μν} tr(R(p) W_ν(p)) - tr(R(p) V_μ(p+k/2) R(p+k) V_ν(p+k/2))`.
The inverse is `Ring.inverse`; the positive-mass hypotheses below ensure that it is the genuine
matrix inverse at every real momentum. -/
def complexPolarizationIntegrand (μ ν : Fin (n + 1)) (m : ℂ)
    (p k : Fin (n + 1) → ℂ) : ℂ :=
  (if μ = ν then
      trace (Ring.inverse (complexChamberSymbol γ w ρ m p) *
        complexChamberSymbolSecondDeriv (s := s) γ w ρ ν (m, p))
    else 0) -
    trace (Ring.inverse (complexChamberSymbol γ w ρ m p) *
      complexChamberSymbolDeriv (s := s) γ w ρ μ
        (m, p + (2 : ℂ)⁻¹ • k) *
      Ring.inverse (complexChamberSymbol γ w ρ m (p + k)) *
      complexChamberSymbolDeriv (s := s) γ w ρ ν
        (m, p + (2 : ℂ)⁻¹ • k))

theorem complexPolarizationIntegrand_add_two_pi_mul (μ ν : Fin (n + 1)) (m : ℂ)
    (p k : Fin (n + 1) → ℂ) (j : Fin (n + 1) → ℤ) :
    complexPolarizationIntegrand (s := s) γ w ρ μ ν m
        (p + fun a ↦ 2 * Real.pi * (j a : ℂ)) k =
      complexPolarizationIntegrand γ w ρ μ ν m p k := by
  have hhalf :
      (p + fun a ↦ 2 * Real.pi * (j a : ℂ)) + (2 : ℂ)⁻¹ • k =
        (p + (2 : ℂ)⁻¹ • k) + fun a ↦ 2 * Real.pi * (j a : ℂ) := by
    abel
  have hk : (p + fun a ↦ 2 * Real.pi * (j a : ℂ)) + k =
      (p + k) + fun a ↦ 2 * Real.pi * (j a : ℂ) := by
    abel
  rw [complexPolarizationIntegrand, complexPolarizationIntegrand,
    complexChamberSymbol_add_two_pi_mul,
    complexChamberSymbolSecondDeriv_add_two_pi_mul, hhalf,
    complexChamberSymbolDeriv_add_two_pi_mul, hk,
    complexChamberSymbol_add_two_pi_mul,
    complexChamberSymbolDeriv_add_two_pi_mul]

/-- The complex polarization integrand is continuous at momenta where both resolvents are
invertible. -/
theorem continuousAt_complexPolarizationIntegrand (μ ν : Fin (n + 1)) (m : ℂ)
    {p k : Fin (n + 1) → ℂ}
    (hp : (m, p) ∈ complexInvertibleDomain γ w ρ)
    (hpk : (m, p + k) ∈ complexInvertibleDomain γ w ρ) :
    ContinuousAt (fun q ↦
      complexPolarizationIntegrand (s := s) γ w ρ μ ν m q k) p := by
  have hS := isOpen_complexInvertibleDomain γ w ρ
  have hpair : ContDiff ℂ ⊤ (fun q : Fin (n + 1) → ℂ ↦ (m, q)) := by fun_prop
  have hpairhalf : ContDiff ℂ ⊤
      (fun q : Fin (n + 1) → ℂ ↦ (m, q + (2 : ℂ)⁻¹ • k)) := by fun_prop
  have hR0 : ContinuousAt (fun q : Fin (n + 1) → ℂ ↦
      Ring.inverse (complexChamberSymbol (s := s) γ w ρ m q)) p := by
    exact ((contDiffOn_ringInverse_complexChamberSymbol γ w ρ (N := ⊤)).contDiffAt
      (hS.mem_nhds hp)).continuousAt.comp hpair.continuous.continuousAt
  have hRk : ContinuousAt (fun q : Fin (n + 1) → ℂ ↦
      Ring.inverse (complexChamberSymbol (s := s) γ w ρ m (q + k))) p := by
    have h := ((contDiffOn_ringInverse_complexChamberSymbol γ w ρ (N := ⊤)).contDiffAt
      (hS.mem_nhds hpk)).continuousAt
    have hbase : ContinuousAt (fun q : Fin (n + 1) → ℂ ↦
        Ring.inverse (complexChamberSymbol (s := s) γ w ρ m q)) (p + k) :=
      h.comp hpair.continuous.continuousAt
    have hadd : ContinuousAt (fun q : Fin (n + 1) → ℂ ↦ q + k) p := by fun_prop
    have hc : ContinuousAt
        ((fun q : Fin (n + 1) → ℂ ↦
          Ring.inverse (complexChamberSymbol (s := s) γ w ρ m q)) ∘
          fun q ↦ q + k) p :=
      ContinuousAt.comp hbase hadd
    change ContinuousAt
      ((fun q : Fin (n + 1) → ℂ ↦
        Ring.inverse (complexChamberSymbol (s := s) γ w ρ m q)) ∘
        fun q ↦ q + k) p
    exact hc
  have hW : ContinuousAt (fun q : Fin (n + 1) → ℂ ↦
      complexChamberSymbolSecondDeriv (s := s) γ w ρ ν (m, q)) p :=
    (contDiff_complexChamberSymbolSecondDeriv γ w ρ ν
      (N := ⊤)).continuous.continuousAt.comp hpair.continuous.continuousAt
  have hVμ : ContinuousAt (fun q : Fin (n + 1) → ℂ ↦
      complexChamberSymbolDeriv (s := s) γ w ρ μ (m, q + (2 : ℂ)⁻¹ • k)) p :=
    (contDiff_complexChamberSymbolDeriv γ w ρ μ
      (N := ⊤)).continuous.continuousAt.comp hpairhalf.continuous.continuousAt
  have hVν : ContinuousAt (fun q : Fin (n + 1) → ℂ ↦
      complexChamberSymbolDeriv (s := s) γ w ρ ν (m, q + (2 : ℂ)⁻¹ • k)) p :=
    (contDiff_complexChamberSymbolDeriv γ w ρ ν
      (N := ⊤)).continuous.continuousAt.comp hpairhalf.continuous.continuousAt
  have htr : Continuous (fun A : Matrix ((Unit × SignedPerm (Fin (n + 1))) × s)
      ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ ↦ trace A) :=
    continuous_id.matrix_trace
  unfold complexPolarizationIntegrand
  split_ifs
  · exact (htr.continuousAt.comp (hR0.mul hW)).sub
      (htr.continuousAt.comp (((hR0.mul hVμ).mul hRk).mul hVν))
  · exact continuousAt_const.sub
      (htr.continuousAt.comp (((hR0.mul hVμ).mul hRk).mul hVν))

/-- The two-photon integrand at real mass and momenta. -/
def polarizationIntegrand (μ ν : Fin (n + 1)) (m : ℝ)
    (p k : Fin (n + 1) → ℝ) : ℂ :=
  complexPolarizationIntegrand (s := s) γ w ρ μ ν m
    (fun a ↦ (p a : ℂ)) fun a ↦ (k a : ℂ)

theorem polarizationIntegrand_add_two_pi_mul (μ ν : Fin (n + 1)) (m : ℝ)
    (p k : Fin (n + 1) → ℝ) (j : Fin (n + 1) → ℤ) :
    polarizationIntegrand (s := s) γ w ρ μ ν m
        (p + fun a ↦ 2 * Real.pi * j a) k =
      polarizationIntegrand γ w ρ μ ν m p k := by
  rw [polarizationIntegrand, polarizationIntegrand]
  have hp : (fun a ↦ (((p + fun a ↦ 2 * Real.pi * j a) a : ℝ) : ℂ)) =
      (fun a ↦ (p a : ℂ)) + fun a ↦ 2 * Real.pi * (j a : ℂ) := by
    funext a
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [hp]
  exact complexPolarizationIntegrand_add_two_pi_mul
    (s := s) γ w ρ μ ν m (fun a ↦ (p a : ℂ)) (fun a ↦ (k a : ℂ)) j

/-- The periodic two-photon integrand on the momentum torus, with the convention that a torus
coordinate `x` represents the physical momentum `2πx`. -/
def torusPolarizationIntegrand (μ ν : Fin (n + 1)) (m : ℝ)
    (k : Fin (n + 1) → ℝ) : UnitAddTorus (Fin (n + 1)) → ℂ :=
  UnitAddTorus.descend fun x ↦
    polarizationIntegrand (s := s) γ w ρ μ ν m (fun a ↦ 2 * Real.pi * x a) k

theorem torusPolarizationIntegrand_coe (μ ν : Fin (n + 1)) (m : ℝ)
    (p k : Fin (n + 1) → ℝ) :
    torusPolarizationIntegrand (s := s) γ w ρ μ ν m k
        (fun a ↦ (p a : UnitAddCircle)) =
      polarizationIntegrand γ w ρ μ ν m (fun a ↦ 2 * Real.pi * p a) k := by
  apply UnitAddTorus.descend_coe
  intro x j
  have h := polarizationIntegrand_add_two_pi_mul
    (s := s) γ w ρ μ ν m (fun a ↦ 2 * Real.pi * x a) k j
  have hp : (fun a ↦ 2 * Real.pi * (x + fun i ↦ (j i : ℝ)) a) =
      (fun a ↦ 2 * Real.pi * x a) + fun a ↦ 2 * Real.pi * j a := by
    funext a
    simp only [Pi.add_apply]
    ring
  rw [hp]
  exact h

/-! ### Finite- and infinite-volume polarizations -/

/-- The common half-grid shift selecting antiperiodic fermion momenta. -/
def antiperiodicMomentumShift (N : ℕ) : UnitAddTorus (Fin (n + 1)) :=
  fun _ ↦ (((2 * N : ℝ)⁻¹ : ℝ) : UnitAddCircle)

/-- **The finite-volume chamber polarization** `Π^{η,R}`, where `N = R / η`. The average is
over the antiperiodic momentum grid `p = 2π(P/N + 1/(2N))`. -/
def finiteChamberPolarization (μ ν : Fin (n + 1)) (m η : ℝ) (N : ℕ) [NeZero N]
    (K : Fin (n + 1) → ℝ) : ℂ :=
  (η : ℂ)⁻¹ * (Fintype.card (Fin (n + 1) → ZMod N) : ℂ)⁻¹ *
    ∑ P : Fin (n + 1) → ZMod N,
      torusPolarizationIntegrand (s := s) γ w ρ μ ν m (η • K)
        (ZMod.toUnitAddTorus P + antiperiodicMomentumShift N)

/-- **The infinite-volume chamber polarization** `Π^η`: the Haar integral of the same lattice
integrand, with no volume parameter. -/
def infiniteChamberPolarization (μ ν : Fin (n + 1)) (m η : ℝ)
    (K : Fin (n + 1) → ℝ) : ℂ :=
  (η : ℂ)⁻¹ *
    ∫ x : UnitAddTorus (Fin (n + 1)),
      torusPolarizationIntegrand (s := s) γ w ρ μ ν m (η • K) x

/-- Polynomial Fourier decay of the two-photon integrand gives the finite-volume quadrature
bound, with the exact prefactor `η⁻¹`. This isolates the analytic estimate on the chamber symbol
from the torus aliasing argument. -/
theorem norm_finiteChamberPolarization_sub_infinite_le_of_mFourierCoeff
    {N : ℕ} [NeZero N] (hdim : (n + 1 : ℝ) < 4)
    (μ ν : Fin (n + 1)) (m η : ℝ) (hη : 0 < η)
    (K : Fin (n + 1) → ℝ) {M : ℝ}
    (hcont : Continuous (torusPolarizationIntegrand (s := s) γ w ρ μ ν m (η • K)))
    (hcoeff : ∀ c, c ≠ 0 →
      ‖UnitAddTorus.mFourierCoeff
          (torusPolarizationIntegrand (s := s) γ w ρ μ ν m (η • K)) c‖ ≤
        M * ‖c‖ ^ (-(4 : ℝ))) :
    ‖finiteChamberPolarization (s := s) γ w ρ μ ν m η N K -
        infiniteChamberPolarization γ w ρ μ ν m η K‖ ≤
      η⁻¹ * (M * (N : ℝ) ^ (-(4 : ℝ)) *
        ∑' l : Fin (n + 1) → ℤ, if l = 0 then 0 else ‖l‖ ^ (-(4 : ℝ))) := by
  let G : C(UnitAddTorus (Fin (n + 1)), ℂ) :=
    ⟨torusPolarizationIntegrand (s := s) γ w ρ μ ν m (η • K), hcont⟩
  have hq := UnitAddTorus.norm_inv_card_mul_sum_add_sub_zero_le
    (N := N) G (M := M) (p := 4) (by simpa using hdim) (by
      intro c hc
      change ‖UnitAddTorus.mFourierCoeff
        (torusPolarizationIntegrand (s := s) γ w ρ μ ν m (η • K)) c‖ ≤ _
      exact hcoeff c hc)
      (antiperiodicMomentumShift N)
  rw [finiteChamberPolarization, infiniteChamberPolarization,
    show (η : ℂ)⁻¹ * (Fintype.card (Fin (n + 1) → ZMod N) : ℂ)⁻¹ *
          ∑ P : Fin (n + 1) → ZMod N,
            torusPolarizationIntegrand (s := s) γ w ρ μ ν m (η • K)
              (ZMod.toUnitAddTorus P + antiperiodicMomentumShift N) -
        (η : ℂ)⁻¹ * ∫ x : UnitAddTorus (Fin (n + 1)),
          torusPolarizationIntegrand γ w ρ μ ν m (η • K) x =
        (η : ℂ)⁻¹ * ((Fintype.card (Fin (n + 1) → ZMod N) : ℂ)⁻¹ *
          ∑ P : Fin (n + 1) → ZMod N,
            torusPolarizationIntegrand γ w ρ μ ν m (η • K)
              (ZMod.toUnitAddTorus P + antiperiodicMomentumShift N) -
          ∫ x : UnitAddTorus (Fin (n + 1)),
            torusPolarizationIntegrand γ w ρ μ ν m (η • K) x) by ring,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [G, ContinuousMap.coe_mk, UnitAddTorus.mFourierCoeff, neg_zero,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul] using hq

end AffineSignedPerm
