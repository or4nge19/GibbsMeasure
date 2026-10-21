/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CrossingExpansion
public import GibbsMeasure.Model.ChamberDirac.Reflection
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity

/-!
# Kernel insertions on the chamber crossing modes

The inserted kernel `G[k]` of [LP1, eq:diag-kernel-insertion] is built on the mode space
`I ⊕ₗ I → ℂ` of the crossing modes (`ExteriorAlgebra.insKernel`, with the standard basis and the
block exchange `modeSwap`) and carried to the field generators by `modeEmb`, which sends the
basis to the reflected modes `Θ ζᵢ` and the modes `ζᵢ` of [LP1, eq:reg-crossing-modes]. This
file owns that transport and its three properties.

## Main definitions

* `ExteriorAlgebra.crossingInsKernel`: `G[k] = modeEmb (insKernel …)`, with the weights
  `ωᵢ = (w/2)(1 ∓ ε ρ)` and the gauge phases `φ a i = e^{iq𝔮(i) a_j}`.
* `ExteriorAlgebra.modePhase`: the gauge phases `e^{iq𝔮(i) t_j(a)}` of the modes.

## Main results

* `ExteriorAlgebra.map_modeEmb_reflection`: `modeEmb` intertwines the mode reflection with the
  Grassmann reflection `Θ_Π` (`reverse ∘ Θ`).
* `ExteriorAlgebra.map_modeEmb_crossingSum_phase` ([LP1, eq:reg-crossing-positive]): the crossing
  factor of `G[k]` is the crossing action at the temporal potentials `a`.
* `ExteriorAlgebra.crossingInsKernel_heat` ([LP1, §7.2], `G₁ = 1`).
* `ExteriorAlgebra.reflection_crossingInsKernel` ([LP1, eq:diag-insertion-reflection]):
  `Θ_Π G[k](A, A', -a) = G[k*](A', A, a)` for a gauge covariant kernel.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.2 and §7.2.
-/

@[expose] public section

open Finset Matrix

namespace ExteriorAlgebra

variable {N s : Type*} [AddCommGroup N] [Module ℂ N] [Fintype s] [DecidableEq s]
  {I : Type*} [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
/-- **`modeEmb` intertwines the reflections**: if `Θ` exchanges the modes and their reflections,
`map modeEmb ∘ reflection modeSwap = reflection Θ ∘ map modeEmb`. -/
theorem map_modeEmb_reflection (Θ : N →ₛₗ[starRingEnd ℂ] N) {lo up : I → N}
    (hlo : ∀ i, Θ (lo i) = up i) (hup : ∀ i, Θ (up i) = lo i)
    (x : ExteriorAlgebra ℂ (I ⊕ₗ I → ℂ)) :
    map (modeEmb lo up) (reflection modeSwap x) = reflection Θ (map (modeEmb lo up) x) := by
  have h : ((map (modeEmb lo up)).toRingHom.comp (mapSemilinear modeSwap)) =
      (mapSemilinear Θ).comp (map (modeEmb lo up)).toRingHom := by
    apply ringHom_ext
    · intro r
      simp [mapSemilinear_algebraMap]
    · intro m
      simp only [RingHom.coe_comp, Function.comp_apply, mapSemilinear_ι, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_apply_ι, modeEmb_modeSwap Θ hlo hup]
  have h' := congrArg (fun F ↦ F x) h
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at h'
  rw [reflection, reflection, map_reverse, h']

/-- **The inserted kernel on the crossing modes**: `G[k]` of `ExteriorAlgebra.insKernel` on the
mode space, carried to the field generators by `modeEmb`. -/
noncomputable def crossingInsKernel {S P : Type*} [Fintype S] [AddCommGroup P] (lo up : I → N)
    (ω : I → ℝ) (φ : P → I → ℂ) (d : P →+ (S → ℝ))
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) ℂ) (A' A : S → ℝ) (a : P) :
    ExteriorAlgebra ℂ N :=
  map (modeEmb lo up) (insKernel (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap ω φ d k A' A a)

variable {S P : Type*} [Fintype S] [AddCommGroup P]

/-- **`G₁ = 1` on the crossing modes** ([LP1, §7.2]). -/
theorem crossingInsKernel_heat (lo up : I → N) {ω : I → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (φ : P → I → ℂ) (d : P →+ (S → ℝ)) (A' A : S → ℝ) (a : P) :
    crossingInsKernel lo up ω φ d
      (fun A' A ↦ ((∏ s, ProbabilityTheory.gaussianPDFReal 0 1 (A' s - A s) : ℝ) : ℂ) • 1)
      A' A a = 1 := by
  have h := insKernel_heat (b := Pi.basisFun ℂ (I ⊕ₗ I)) (f := modeSwap) modeSwap_basisFun_inr hω
    φ d A' A a
  rw [crossingInsKernel]
  convert congrArg (map (modeEmb lo up)) h using 1
  rw [map_one]

/-- **The reflection of the inserted kernel** ([LP1, eq:diag-insertion-reflection]): for a gauge
covariant kernel and unimodular phases, `Θ_Π G[k](A, A', -a) = G[k*](A', A, a)`,
`k*(A', A) = k(A, A')ᴴ`, with `Θ_Π = reverse ∘ Θ` the Grassmann reflection of the fields. -/
theorem reflection_crossingInsKernel (Θ : N →ₛₗ[starRingEnd ℂ] N) {lo up : I → N}
    (hlo : ∀ i, Θ (lo i) = up i) (hup : ∀ i, Θ (up i) = lo i) (ω : I → ℝ) {φ : P → I → ℂ}
    (hφ : ∀ a i, φ (-a) i = star (φ a i)) (hφ1 : ∀ a i, star (φ a i) * φ a i = 1)
    (d : P →+ (S → ℝ)) {k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) ℂ}
    (hk : ∀ A' A a, k (A' + d a) (A + d a) * subsetDiag (φ a) = subsetDiag (φ a) * k A' A)
    (A' A : S → ℝ) (a : P) :
    reflection Θ (crossingInsKernel lo up ω φ d k A A' (-a)) =
      crossingInsKernel lo up ω φ d (fun A' A ↦ (k A A')ᴴ) A' A a := by
  rw [crossingInsKernel, ← map_modeEmb_reflection Θ hlo hup,
    reflection_insKernel modeSwap_basisFun_inr modeSwap_modeSwap ω hφ hφ1 d hk, crossingInsKernel]

/-! ### The gauge phases of the crossing modes -/

section Phase

variable {J : Type*} [Fintype J]

/-- **The gauge phases of the crossing modes**: `φ a (j, g, k) = e^{iq𝔮(g) t_j(a)}`, `t_j(a)` the
temporal potential at the link of the bond `j`. -/
noncomputable def modePhase (q : ℝ) (t : P →+ (J → ℝ)) (a : P) (i : J × Fin 2 × s) : ℂ :=
  Complex.exp (Complex.I * ((q * modeCharge i * t a i.1 : ℝ) : ℂ))

omit [Fintype s] [DecidableEq s] [Fintype J] in
theorem modePhase_neg (q : ℝ) (t : P →+ (J → ℝ)) (a : P) (i : J × Fin 2 × s) :
    modePhase q t (-a) i = star (modePhase q t a i) := by
  simp only [modePhase, map_neg, Pi.neg_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

omit [Fintype s] [DecidableEq s] [Fintype J] in
theorem star_modePhase_mul_modePhase (q : ℝ) (t : P →+ (J → ℝ)) (a : P) (i : J × Fin 2 × s) :
    star (modePhase q t a i) * modePhase q t a i = 1 := by
  rw [modePhase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_add_cancel, Complex.exp_zero]

variable [LinearOrder (J × Fin 2 × s)] {V γ : Matrix s s ℂ} {ε : s → ℤˣ}

/-- **The crossing factor of `G[k]` is the crossing action** ([LP1, eq:reg-crossing-positive],
eq:diag-kernel-insertion): at the temporal potentials `t(a)` the crossing sum of the mode space,
with the weights `ω` and the gauge phases, embeds as `-S^×_Π(J)` with link phases
`U_j = e^{iq t_j(a)}`. -/
theorem map_modeEmb_crossingSum_phase (hV : V * Vᴴ = 1)
    (hγ : γ = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) * Vᴴ) (w : J → ℝ) (ρ q : ℝ)
    (t : P →+ (J → ℝ)) (a : P) (ψl ψbl ψu ψbu : J → s → N) :
    map (modeEmb (loMode V ε ψl ψbl) (upMode V ψu ψbu))
        (crossingSum (Pi.basisFun ℂ ((J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s)))
          fun i ↦ (modeWeight w ρ ε i : ℂ) * modePhase q t a i) =
      crossingAction γ w ρ (fun j ↦ Complex.exp (Complex.I * ((q * t a j : ℝ) : ℂ))) ψl ψbl ψu
        ψbu := by
  rw [map_modeEmb_crossingSum, crossingAction_eq_sum hV hγ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  obtain ⟨j, g, k⟩ := i
  simp only [modePhase, modeCharge]
  split_ifs
  · simp
  · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring

end Phase

end ExteriorAlgebra
