/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CrossingExpansion
public import GibbsMeasure.Model.ChamberDirac.ReflectionPositivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity

/-!
# Kernel insertions on the chamber crossing modes

The inserted kernel `G[k]` of [LP1, eq:diag-kernel-insertion] is built on the mode space
`I ⊕ₗ I → ℂ` of the crossing modes (`ExteriorAlgebra.insKernel`, with the standard basis and the
block exchange `modeSwap`) and carried to the field generators by `modeEmb`, which sends the
basis to the reflected modes `Θ ζᵢ` and the modes `ζᵢ` of [LP1, eq:reg-crossing-modes]. This
file owns that transport, its three properties, and the chamber instance of the crossing data.

## Main definitions

* `ExteriorAlgebra.crossingInsKernel`: `G[k] = modeEmb (insKernel …)`, with the weights
  `ωᵢ = (w/2)(1 ∓ ε ρ)` and the gauge phases `φ a i = e^{iq𝔮(i) a_j}`.
* `ExteriorAlgebra.modePhase`: the gauge phases `e^{iq𝔮(i) t_j(a)}` of the modes.
* `AffineSignedPerm.chamberCrossingAction`: the part `-S^×_Π(J)` of the chamber fermion action
  over a family of bonds crossing a mirror, with the hopping blocks `bondHopping` and phases
  `bondPhase` of `chamberDirac`.
* `AffineSignedPerm.grassmannReflection`: the Grassmann reflection of the chamber fields
  ([LP1, eq:reg-grassmann-reflection]) for a reflection `θ` of the sites and `J = γ_n`.
* `AffineSignedPerm.chamberInsKernel`: `G[k]` on the chamber crossing modes.

## Main results

* `ExteriorAlgebra.map_modeEmb_reflection`: `modeEmb` intertwines the mode reflection with the
  Grassmann reflection `Θ_Π` (`reverse ∘ Θ`).
* `ExteriorAlgebra.map_modeEmb_crossingSum_phase` ([LP1, eq:reg-crossing-positive]): the crossing
  factor of `G[k]` is the crossing action at the temporal potentials `a`.
* `ExteriorAlgebra.crossingInsKernel_smul_one`: scalar kernels insert to scalars;
  `ExteriorAlgebra.crossingInsKernel_heat` ([LP1, §7.2], `G₁ = 1`).
* `ExteriorAlgebra.reflection_crossingInsKernel` ([LP1, eq:diag-insertion-reflection]):
  `Θ_Π G[k](A, A', -a) = G[k*](A', A, a)` for a gauge covariant kernel.
* `AffineSignedPerm.chamberCrossingAction_eq_crossingAction`,
  `AffineSignedPerm.chamberCrossingAction_eq_sum` ([LP1, prop:reg-crossing-expansion]): for bonds
  crossing with the normal `d`, `w(x, x') = (w/2)(ρ - γ_d)`, `w(x', x) = (w/2)(ρ + γ_d)` and
  `U(x', x) = conj U(x, x')`, so the chamber crossing action is `∑ᵢ ωᵢ uᵢ Θ(ζᵢ) ζᵢ`.
* `AffineSignedPerm.chamberInsKernel_heat`, `reflection_chamberInsKernel`,
  `map_modeEmb_crossingSum_chamber`: `G₁ = 1`, the reflection identity, and the crossing factor
  `-S^×_Π(J)` of `G[k]` on the chamber crossing modes.
* **At a split mirror** (`ChamberSplit`): `ChamberSplit.chamberReflect_crossing` (the site
  reflection `chamberReflect` exchanges the ends of the bonds leaving the upper sites, the
  hypothesis `hθ` of `reflection_chamberInsKernel`), `ChamberSplit.bondDirection_crossing_eq`
  (one crossing sign `σ` gives one direction `d = -σ m̂`), `ChamberSplit.spinMatrix_crossing`
  (`γ_d = -σ γ_{m̂}`), `grassmannReflection_neg` (the sign of `J` is a sign on the generators),
  and `ChamberSplit.reflection_chamberInsKernel`.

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

/-- **Scalar kernels insert to scalars on the crossing modes** (`insKernel_smul_one`). -/
theorem crossingInsKernel_smul_one (lo up : I → N) {ω : I → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (φ : P → I → ℂ) (d : P →+ (S → ℝ)) (g : (S → ℝ) → (S → ℝ) → ℂ) (A' A : S → ℝ) (a : P) :
    crossingInsKernel lo up ω φ d (fun A' A ↦ g A' A • 1) A' A a =
      ((((∏ s, ProbabilityTheory.gaussianPDFReal 0 1 (A' s - A s - d a s))⁻¹ : ℝ) : ℂ) *
        g A' (A + d a)) • 1 := by
  rw [crossingInsKernel, insKernel_smul_one (b := Pi.basisFun ℂ (I ⊕ₗ I)) (f := modeSwap)
    modeSwap_basisFun_inr hω, map_smul, map_one]
  rfl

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
    (hk : ∀ A' A a, k (A' + d a) (A + d a) * fockWeight (φ a) = fockWeight (φ a) * k A' A)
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

/-! ### The chamber instance -/

namespace AffineSignedPerm

open ExteriorAlgebra

section Chamber

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [Fintype s]
  [DecidableEq s]

/-- The generator `ψ_α(y)` of the chamber Grassmann algebra (`ψ_a = e (a, 0)`, as in
`ExteriorAlgebra.gaussianForm`). -/
noncomputable def fieldPsi (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ :=
  Pi.single (toLex (a, 0)) 1

/-- The generator `ψ̄_α(y) = e (a, 1)`. -/
noncomputable def fieldPsiBar (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ :=
  Pi.single (toLex (a, 1)) 1

variable (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {J : Type*} [Fintype J]
  (x : J → X × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))

/-- **The crossing part of the chamber action** `-S^×_Π(J)` over the bonds `x_j → x'_j` of
types `b_j`: `∑_j U(x, x') ψ̄(x) w(x, x') ψ(x') + U(x', x) ψ̄(x') w(x', x) ψ(x)`, with the hopping
blocks and phases of `chamberDirac`. -/
noncomputable def chamberCrossingAction :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  ∑ j, (((bondPhase p u (x j) (b j) : Circle) : ℂ) •
      bilin (bondHopping γ w ρ (x j).2 (b j)) (fun α ↦ fieldPsiBar (x j, α))
        (fun α ↦ fieldPsi (chamberNeighbor p (x j) (b j), α)) +
    ((bondPhase p u (chamberNeighbor p (x j) (b j)) (b j) : Circle) : ℂ) •
      bilin (bondHopping γ w ρ (chamberNeighbor p (x j) (b j)).2 (b j))
        (fun α ↦ fieldPsiBar (chamberNeighbor p (x j) (b j), α)) (fun α ↦ fieldPsi (x j, α)))

/-- **The crossing blocks of the chamber** ([LP1, eq:reg-crossing-projectors]): for bonds
crossing with the direction `d` (the upward normal), `w(x, x') = (w/2)(ρ - γ_d)`,
`w(x', x) = (w/2)(ρ + γ_d)` and `U(x', x) = conj U(x, x')`. -/
theorem chamberCrossingAction_eq_crossingAction {d : Fin (n + 1) → ℝ}
    (hd : ∀ j, bondDirection (x j).2 (b j) = d) :
    chamberCrossingAction p γ w ρ u x b =
      crossingAction (spinMatrix γ d) (fun j ↦ w (b j)) ρ
        (fun j ↦ ((bondPhase p u (x j) (b j) : Circle) : ℂ))
        (fun j α ↦ fieldPsi (x j, α)) (fun j α ↦ fieldPsiBar (x j, α))
        (fun j α ↦ fieldPsi (chamberNeighbor p (x j) (b j), α))
        (fun j α ↦ fieldPsiBar (chamberNeighbor p (x j) (b j), α)) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : bondHopping γ w ρ (x j).2 (b j) =
      ((w (b j) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - spinMatrix γ d) := by
    rw [bondHopping_eq_spinMatrix, hd]
  have h2 : bondHopping γ w ρ (chamberNeighbor p (x j) (b j)).2 (b j) =
      ((w (b j) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 + spinMatrix γ d) := by
    rw [bondHopping_eq_spinMatrix, chamberNeighbor_snd, bondDirection_mul_wallReflection_right,
      hd, spinMatrix_neg, sub_neg_eq_add]
  have h3 : ((bondPhase p u (chamberNeighbor p (x j) (b j)) (b j) : Circle) : ℂ) =
      star ((bondPhase p u (x j) (b j) : Circle) : ℂ) := by
    rw [bondPhase_chamberNeighbor, Circle.coe_inv_eq_conj, Complex.star_def]
  rw [h1, h2, h3]

/-- **[LP1, prop:reg-crossing-expansion] for the chamber fermion**: for bonds crossing with the
direction `d`, and `γ_d = V diag(ε) Vᴴ` with `V` unitary,
`-S^×_Π(J) = ∑ᵢ ωᵢ uᵢ Θ(ζᵢ) ζᵢ` with the modes of [LP1, eq:reg-crossing-modes]. -/
theorem chamberCrossingAction_eq_sum {d : Fin (n + 1) → ℝ}
    (hd : ∀ j, bondDirection (x j).2 (b j) = d) {V : Matrix s s ℂ} {ε : s → ℤˣ}
    (hV : V * Vᴴ = 1)
    (hγ : spinMatrix γ d = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) * Vᴴ) :
    chamberCrossingAction p γ w ρ u x b =
      ∑ i : J × Fin 2 × s, (((modeWeight (fun j ↦ w (b j)) ρ ε i : ℝ) : ℂ) *
        (if i.2.1 = 0 then ((bondPhase p u (x i.1) (b i.1) : Circle) : ℂ)
          else star ((bondPhase p u (x i.1) (b i.1) : Circle) : ℂ))) •
        (ι ℂ (loMode V ε (fun j α ↦ fieldPsi (x j, α)) (fun j α ↦ fieldPsiBar (x j, α)) i) *
          ι ℂ (upMode V (fun j α ↦ fieldPsi (chamberNeighbor p (x j) (b j), α))
            (fun j α ↦ fieldPsiBar (chamberNeighbor p (x j) (b j), α)) i)) := by
  rw [chamberCrossingAction_eq_crossingAction p γ w ρ u x b hd, crossingAction_eq_sum hV hγ]

end Chamber

/-! ### The Grassmann reflection of the chamber fields -/

section Reflection

variable {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*}
  [Fintype s] [DecidableEq s]

/-- The image of a generator under the Grassmann reflection ([LP1,
eq:reg-grassmann-reflection]): `ψ_α(y) ↦ -∑_β ψ̄_β(θ y) J_{βα}` and
`ψ̄_α(y) ↦ -∑_β J_{αβ} ψ_β(θ y)`. -/
noncomputable def reflImage (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) (q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) :
    ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ :=
  if (ofLex q).2 = 0 then -∑ β, J β (ofLex q).1.2 • fieldPsiBar (θ (ofLex q).1.1, β)
  else -∑ β, J (ofLex q).1.2 β • fieldPsi (θ (ofLex q).1.1, β)

/-- **The Grassmann reflection** of the chamber fields at a mirror ([LP1,
eq:reg-grassmann-reflection]), on the generators: antilinear, with `θ` the reflection of the
chamber sites and `J = γ_n` the spin matrix of the upward normal. -/
noncomputable def grassmannReflection
    (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ]
      (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) where
  toFun v := ∑ q, star (v q) • reflImage θ J q
  map_add' v v' := by
    simp only [Pi.add_apply, star_add, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply, Finset.smul_sum,
      smul_smul]

theorem grassmannReflection_single
    (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) :
    grassmannReflection θ J (Pi.single q 1) = reflImage θ J q := by
  change ∑ q', star ((Pi.single q 1 : _ → ℂ) q') • reflImage θ J q' = _
  rw [Finset.sum_eq_single q (fun q' _ hq' ↦ by simp [hq'])
    (fun h ↦ absurd (Finset.mem_univ q) h)]
  simp

theorem grassmannReflection_fieldPsi
    (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    grassmannReflection θ J (fieldPsi a) = -∑ β, J β a.2 • fieldPsiBar (θ a.1, β) := by
  rw [fieldPsi, grassmannReflection_single, reflImage]
  simp

theorem grassmannReflection_fieldPsiBar
    (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    grassmannReflection θ J (fieldPsiBar a) = -∑ β, J a.2 β • fieldPsi (θ a.1, β) := by
  rw [fieldPsiBar, grassmannReflection_single, reflImage]
  simp

omit [Fintype X] in
theorem reflImage_neg (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) (q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) :
    reflImage θ (-J) q = -reflImage θ J q := by
  unfold reflImage
  split_ifs <;> simp [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- **The sign of the spin matrix is a sign on the generators**: `Θ_{θ, -J} = -Θ_{θ, J}`, so the
two reflections agree on even elements. -/
theorem grassmannReflection_neg
    (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :
    grassmannReflection θ (-J) v = -grassmannReflection θ J v := by
  change ∑ q, star (v q) • reflImage θ (-J) q = -∑ q, star (v q) • reflImage θ J q
  simp only [reflImage_neg, smul_neg, Finset.sum_neg_distrib]

end Reflection

/-! ### `G[k]` on the chamber crossing modes -/

section Insertion

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [Fintype s] [DecidableEq s] (p : (Fin (n + 1) → ℤ) →+ X) {J : Type*} [Fintype J]
  [LinearOrder (J × Fin 2 × s)] (x : J → X × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))

omit [Fintype s] [DecidableEq s] [Fintype J] [LinearOrder (J × Fin 2 × s)] in
/-- The crossing weights are nonnegative for `w ≥ 0` and `|ρ| ≤ 1`. -/
theorem modeWeight_nonneg {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (ε : s → ℤˣ) (i : J × Fin 2 × s) : 0 ≤ modeWeight w ρ ε i := by
  rw [abs_le] at hρ
  unfold modeWeight modeCharge
  have hw' := hw i.1
  rcases Int.units_eq_one_or (ε i.2.2) with h | h <;> split_ifs <;>
    simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, Int.cast_neg] <;>
    nlinarith

variable {S P : Type*} [Fintype S] [AddCommGroup P]

/-- **`G[k]` on the chamber crossing modes** ([LP1, eq:diag-kernel-insertion]): the inserted
kernel on the modes of the bonds `x_j → x'_j` with spectral data `V, ε` of `γ_n`, weights
`(w/2)(1 ∓ ε ρ)` and gauge phases `e^{iq𝔮 t_j(a)}`. -/
noncomputable def chamberInsKernel (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ)
    (t : P →+ (J → ℝ)) (d : P →+ (S → ℝ))
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (A' A : S → ℝ) (a : P) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  crossingInsKernel (loMode V ε (fun j α ↦ fieldPsi (x j, α)) (fun j α ↦ fieldPsiBar (x j, α)))
    (upMode V (fun j α ↦ fieldPsi (chamberNeighbor p (x j) (b j), α))
      (fun j α ↦ fieldPsiBar (chamberNeighbor p (x j) (b j), α)))
    (modeWeight (fun j ↦ w (b j)) ρ ε) (modePhase q t) d k A' A a

omit [Fintype X] in
/-- **`G₁ = 1` on the chamber crossing modes** ([LP1, §7.2]), for `w ≥ 0` and `|ρ| ≤ 1`. -/
theorem chamberInsKernel_heat (V : Matrix s s ℂ) (ε : s → ℤˣ) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (q : ℝ) (t : P →+ (J → ℝ)) (d : P →+ (S → ℝ))
    (A' A : S → ℝ) (a : P) :
    chamberInsKernel p x b V ε w ρ q t d
      (fun A' A ↦ ((∏ s, ProbabilityTheory.gaussianPDFReal 0 1 (A' s - A s) : ℝ) : ℂ) • 1)
      A' A a = 1 :=
  crossingInsKernel_heat _ _ (modeWeight_nonneg (fun j ↦ hw (b j)) hρ ε) _ d A' A a

/-- **The reflection of `G[k]` on the chamber crossing modes** ([LP1,
eq:diag-insertion-reflection]): if the site reflection `θ` exchanges the ends of the crossing
bonds and `γ_n = V diag(ε) Vᴴ` is Hermitian with `V` unitary, then for a gauge covariant kernel
`Θ_Π G[k](A, A', -a) = G[k*](A', A, a)`, `Θ_Π` the Grassmann reflection of the chamber fields. -/
theorem reflection_chamberInsKernel
    (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1)))
    (hθ : ∀ j, θ (x j) = chamberNeighbor p (x j) (b j) ∧ θ (chamberNeighbor p (x j) (b j)) = x j)
    {Jn V : Matrix s s ℂ} {ε : s → ℤˣ} (hJ : Jnᴴ = Jn)
    (hJV : Jn * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ))) (w : Fin (n + 2) → ℝ) (ρ q : ℝ)
    (t : P →+ (J → ℝ)) (d : P →+ (S → ℝ))
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + d a) (A + d a) * fockWeight (modePhase q t a) =
      fockWeight (modePhase q t a) * k A' A) (A' A : S → ℝ) (a : P) :
    reflection (grassmannReflection θ Jn) (chamberInsKernel p x b V ε w ρ q t d k A A' (-a)) =
      chamberInsKernel p x b V ε w ρ q t d (fun A' A ↦ (k A A')ᴴ) A' A a := by
  refine reflection_crossingInsKernel (grassmannReflection θ Jn) ?_ ?_ _
    (modePhase_neg q t) (star_modePhase_mul_modePhase q t) d hk A' A a
  · refine reflection_loMode (grassmannReflection θ Jn) hJ hJV (fun j α ↦ ?_) (fun j α ↦ ?_)
    · rw [grassmannReflection_fieldPsi, (hθ j).1]
    · rw [grassmannReflection_fieldPsiBar, (hθ j).1]
  · refine reflection_upMode (grassmannReflection θ Jn) hJ hJV (fun j α ↦ ?_) (fun j α ↦ ?_)
    · rw [grassmannReflection_fieldPsi, (hθ j).2]
    · rw [grassmannReflection_fieldPsiBar, (hθ j).2]

omit [Fintype X] in
/-- **The crossing factor of `G[k]` on the chamber modes is the chamber crossing action**
([LP1, eq:diag-kernel-insertion]): at a link field whose crossing phases are the gauge phases
`e^{iq t_j(a)}` of the temporal potentials, the crossing sum of the mode space embeds as
`-S^×_Π(J)`. -/
theorem map_modeEmb_crossingSum_chamber (γ : Fin (n + 1) → Matrix s s ℂ) {d : Fin (n + 1) → ℝ}
    (hd : ∀ j, bondDirection (x j).2 (b j) = d) {V : Matrix s s ℂ} {ε : s → ℤˣ}
    (hV : V * Vᴴ = 1) (hγ : spinMatrix γ d = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) * Vᴴ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ)) (a : P)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hu : ∀ j, ((bondPhase p u (x j) (b j) : Circle) : ℂ) =
      Complex.exp (Complex.I * ((q * t a j : ℝ) : ℂ))) :
    map (modeEmb (loMode V ε (fun j α ↦ fieldPsi (x j, α)) (fun j α ↦ fieldPsiBar (x j, α)))
        (upMode V (fun j α ↦ fieldPsi (chamberNeighbor p (x j) (b j), α))
          (fun j α ↦ fieldPsiBar (chamberNeighbor p (x j) (b j), α))))
      (crossingSum (Pi.basisFun ℂ ((J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s)))
        fun i ↦ (modeWeight (fun j ↦ w (b j)) ρ ε i : ℂ) * modePhase q t a i) =
      chamberCrossingAction p γ w ρ u x b := by
  rw [map_modeEmb_crossingSum_phase hV hγ, chamberCrossingAction_eq_crossingAction p γ w ρ u x b hd]
  congr 1
  funext j
  rw [hu j]

end Insertion

/-! ### The crossing bonds of a chamber split -/

section Split

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X}
  (T : ChamberSplit p) {J : Type*} {x : J → X × SignedPerm (Fin (n + 1))} {b : J → Fin (n + 2)}

/-- **The site reflection of a split exchanges the ends of its crossing bonds**: the hypothesis
`hθ` of `reflection_chamberInsKernel` holds for `θ = chamberReflect T.refl` on every family of
bonds leaving the upper sites. -/
theorem ChamberSplit.chamberReflect_crossing (hx : ∀ j, x j ∈ T.upper)
    (hb : ∀ j, chamberNeighbor p (x j) (b j) ∉ T.upper) (j : J) :
    chamberReflect T.refl (x j) = chamberNeighbor p (x j) (b j) ∧
      chamberReflect T.refl (chamberNeighbor p (x j) (b j)) = x j := by
  rw [T.chamberNeighbor_eq_chamberReflect (hx j) (hb j), chamberReflect_chamberReflect]
  exact ⟨rfl, rfl⟩

/-- **The crossing bonds at one mirror have one direction**: if the crossing signs of a family of
bonds leaving the upper sites are all `σ`, the bonds point along `d = -σ m̂`. -/
theorem ChamberSplit.bondDirection_crossing_eq (hx : ∀ j, x j ∈ T.upper)
    (hb : ∀ j, chamberNeighbor p (x j) (b j) ∉ T.upper) {σ : ℤˣ}
    (hσ : ∀ j, T.crossSign (x j) (b j) = σ) (j : J) :
    bondDirection (x j).2 (b j) = -(((σ : ℤˣ) : ℤ) : ℝ) • unitNormal T.normal := by
  rw [T.bondDirection_eq_neg_crossSign_smul (hx j) (hb j), hσ j]

/-- The spin matrix of the crossing direction `d = -σ m̂` is `-σ` times the spin reflection
`γ_{m̂}` of the split. -/
theorem ChamberSplit.spinMatrix_crossing {s : Type*} (γ : Fin (n + 1) → Matrix s s ℂ) (σ : ℤˣ) :
    spinMatrix γ (-(((σ : ℤˣ) : ℤ) : ℝ) • unitNormal T.normal) =
      ((-(((σ : ℤˣ) : ℤ) : ℝ) : ℝ) : ℂ) • T.spinRefl γ := by
  rw [spinMatrix_smul, ChamberSplit.spinRefl]

variable [DecidableEq X] [Fintype X] {s : Type*} [Fintype s] [DecidableEq s] [Fintype J]
  [LinearOrder (J × Fin 2 × s)] {S P : Type*} [Fintype S] [AddCommGroup P]

/-- **The reflection of `G[k]` at a split mirror** ([LP1, eq:diag-insertion-reflection]): for a
family of bonds leaving the upper sites of `T` across one mirror (crossing signs `σ`), the
Grassmann reflection with `θ = chamberReflect T.refl` and the spin matrix `γ_d` of the crossing
direction `d = -σ m̂` (`= -σ T.spinRefl γ`), and `γ_d V = V diag(ε)`, Hermitian `γ`,
`Θ_Π G[k](A, A', -a) = G[k*](A', A, a)`. -/
theorem ChamberSplit.reflection_chamberInsKernel (hx : ∀ j, x j ∈ T.upper)
    (hb : ∀ j, chamberNeighbor p (x j) (b j) ∉ T.upper) (σ : ℤˣ)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian) {V : Matrix s s ℂ}
    {ε : s → ℤˣ} (hJV : spinMatrix γ (-(((σ : ℤˣ) : ℤ) : ℝ) • unitNormal T.normal) * V =
      V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ))) (w : Fin (n + 2) → ℝ) (ρ q : ℝ)
    (t : P →+ (J → ℝ)) (d : P →+ (S → ℝ))
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + d a) (A + d a) * fockWeight (modePhase q t a) =
      fockWeight (modePhase q t a) * k A' A) (A' A : S → ℝ) (a : P) :
    reflection (grassmannReflection (chamberReflect T.refl)
        (spinMatrix γ (-(((σ : ℤˣ) : ℤ) : ℝ) • unitNormal T.normal)))
      (chamberInsKernel p x b V ε w ρ q t d k A A' (-a)) =
      chamberInsKernel p x b V ε w ρ q t d (fun A' A ↦ (k A A')ᴴ) A' A a :=
  AffineSignedPerm.reflection_chamberInsKernel p x b _ (T.chamberReflect_crossing hx hb)
    (spinMatrix_isHermitian hγ _) hJV w ρ q t d hk A' A a

end Split

end AffineSignedPerm
