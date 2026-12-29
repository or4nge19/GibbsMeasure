/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedKernelLevelCoordinates
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Act
public import GibbsMeasure.Model.LatticeGauge.RetainedKernelTransferWitness

/-!
# The multi-level kernel transfer for fields with values in a C⋆-algebra

The gauge function `χ = retainedKernelGauge` of the multi-level kernel transfer is linear in the
field (`retainedKernelGaugeₗ`). On a field `h` with values in a real vector space `A` it acts
coordinatewise: `χ_A(h) = matrixAct M h`, `M` the real matrix of `χ`.

* `map_matrixAct_retainedKernelGaugeₗ`: `φ ∘ χ_A(h) = χ(φ ∘ h)` for every real-linear `φ`;
* `matrixAct_retainedKernelGaugeₗ_eq_sum`: in a basis `(v_k)` of `A`,
  `χ_A(h) = ∑_k χ(v*_k ∘ h) v_k`;
* `matrixAct_retainedKernelGaugeₗ_mem`: values in a real subspace (for instance
  `Matrix.tracelessSelfAdjoint n`) are kept;
* `levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero` (**the `A`-valued transfer**): for
  every C⋆-algebra `A`, if in every real coordinate the straight-line averages of `h` vanish on
  every retained bond of every level, the linearised averages `levelLinearAverageC` of
  `h + ∇χ_A` - the derivative at the flat field of the constraint family of the structure
  (`fderiv_structureLogC_zero_apply`) - vanish on every retained bond of every level.
* `levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel`: its premises
  together at `A = ℂ` on the two-level data of
  `iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel`, the linearised
  average `1 ≠ 0` at a retained bond before the transfer.

NOT SHOWN: the constraint linearised at a curved background, and bounds for `χ_A` in the norm of `A`
(the bounds of `RetainedKernelGaugeLayerBound` hold in every real coordinate).
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-! ### Linearity -/

variable (L N K) in
/-- **The gauge function of the multi-level kernel transfer as a linear map** of the field
(`retainedKernelGaugeₗ_apply`). -/
noncomputable def retainedKernelGaugeₗ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    (LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) →ₗ[ℝ] (ι → ZMod (towerSize L N K)) → ℝ where
  toFun := retainedKernelGauge L N K Ω
  map_add' X Y := by
    funext x
    simp only [retainedKernelGauge, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [centreBumpInterp_apply, ← add_mul]
    congr 1
    split_ifs
    · rw [map_add, ← iterContourPotentialₗ_apply, map_add, Pi.add_apply,
        iterContourPotentialₗ_apply, iterContourPotentialₗ_apply]
    · rw [add_zero]
  map_smul' c X := by
    funext x
    simp only [retainedKernelGauge, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [centreBumpInterp_apply, ← mul_assoc]
    congr 1
    split_ifs
    · rw [map_smul, ← iterContourPotentialₗ_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        iterContourPotentialₗ_apply]
    · rw [mul_zero]

/-- info:
'LatticeGauge.retainedKernelGaugeₗ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGaugeₗ

omit [NeZero L] [NeZero N] in
theorem retainedKernelGaugeₗ_apply (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) :
    retainedKernelGaugeₗ L N K Ω X = retainedKernelGauge L N K Ω X :=
  rfl

/-- info:
'LatticeGauge.retainedKernelGaugeₗ_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGaugeₗ_apply

/-! ### Fields with values in a real vector space -/

/-- **The gauge function acts on `A`-valued fields coordinatewise**: for a real vector space `A`
and a real-linear functional `φ`, `φ ∘ χ_A(h) = χ(φ ∘ h)`, where `χ_A(h) = matrixAct` of the real
matrix of `χ` (`retainedKernelGaugeₗ`) on `h`. -/
theorem map_matrixAct_retainedKernelGaugeₗ {A : Type*} [AddCommGroup A] [Module ℝ A]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (φ : A →ₗ[ℝ] ℝ)
    (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (x : ι → ZMod (towerSize L N K)) :
    φ (matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h x) =
      retainedKernelGauge L N K Ω (fun l ↦ φ (h l)) x := by
  refine (congrFun (map_matrixAct φ (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h)
    x).trans ?_
  rw [matrixAct_eq_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

/-- info:
'LatticeGauge.map_matrixAct_retainedKernelGaugeₗ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_matrixAct_retainedKernelGaugeₗ

/-- `map_matrixAct_retainedKernelGaugeₗ` for a continuous real-linear functional. -/
theorem map_matrixAct_retainedKernelGaugeₗ_continuous {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (φ : A →L[ℝ] ℝ)
    (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (x : ι → ZMod (towerSize L N K)) :
    φ (matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h x) =
      retainedKernelGauge L N K Ω (fun l ↦ φ (h l)) x :=
  map_matrixAct_retainedKernelGaugeₗ Ω (φ : A →ₗ[ℝ] ℝ) h x

/-- info:
'LatticeGauge.map_matrixAct_retainedKernelGaugeₗ_continuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_matrixAct_retainedKernelGaugeₗ_continuous

/-- **In a basis `(v_k)` of `A` over `ℝ`**, `χ_A(h) = ∑_k χ(v*_k ∘ h) v_k`, `v*_k` the coordinate
functionals (`Module.Basis.coord`). -/
theorem matrixAct_retainedKernelGaugeₗ_eq_sum {A : Type*} [AddCommGroup A] [Module ℝ A]
    {κ : Type*} [Fintype κ] (v : Module.Basis κ ℝ A)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (x : ι → ZMod (towerSize L N K)) :
    matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h x =
      ∑ k, retainedKernelGauge L N K Ω (fun l ↦ v.coord k (h l)) x • v k := by
  conv_lhs => rw [← v.sum_repr (matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h x)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Module.Basis.coord_apply, map_matrixAct_retainedKernelGaugeₗ]

/-- info:
'LatticeGauge.matrixAct_retainedKernelGaugeₗ_eq_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrixAct_retainedKernelGaugeₗ_eq_sum

/-- **The gauge function keeps a real subspace**: if `h` takes values in an `ℝ`-submodule `S` of
`A` (for instance `Matrix.tracelessSelfAdjoint n` in `A = Matrix n n ℂ`, the Lie algebra of
`SU(n)` in the convention `U = exp (i X)`; the case
`matrixAct_retainedKernelGaugeₗ_mem_tracelessSelfAdjoint`), so does `χ_A(h)`. -/
theorem matrixAct_retainedKernelGaugeₗ_mem {A : Type*} [AddCommGroup A] [Module ℝ A]
    (S : Submodule ℝ A) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    {h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hS : ∀ l, h l ∈ S)
    (x : ι → ZMod (towerSize L N K)) :
    matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h x ∈ S := by
  rw [matrixAct_apply]
  exact S.sum_mem fun l _ ↦ S.smul_mem _ (hS l)

/-- info:
'LatticeGauge.matrixAct_retainedKernelGaugeₗ_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrixAct_retainedKernelGaugeₗ_mem

/-- **The gauge function keeps the traceless self-adjoint matrices**: the case
`S = Matrix.tracelessSelfAdjoint n` of `matrixAct_retainedKernelGaugeₗ_mem`. -/
theorem matrixAct_retainedKernelGaugeₗ_mem_tracelessSelfAdjoint {n : Type*} [Fintype n]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    {h : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    (hS : ∀ l, h l ∈ Matrix.tracelessSelfAdjoint n) (x : ι → ZMod (towerSize L N K)) :
    matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h x ∈
      Matrix.tracelessSelfAdjoint n :=
  matrixAct_retainedKernelGaugeₗ_mem _ Ω hS x

/-- info:
'LatticeGauge.matrixAct_retainedKernelGaugeₗ_mem_tracelessSelfAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrixAct_retainedKernelGaugeₗ_mem_tracelessSelfAdjoint

/-- **The `A`-valued multi-level kernel transfer** (every C⋆-algebra `A`; odd `L`; a domain
sequence with `ϱ ≥ 2 d L`, the regime-dependent premise, as in
`iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero`): if in every real coordinate `φ` the
straight-line averages of `K - i` steps of `φ ∘ h` vanish on every retained bond of every level
`i`, then the linearised averages `levelLinearAverageC` of `h + ∇χ_A` vanish on every retained bond
of every level. In every coordinate this is the abelian transfer of `φ ∘ h`
(`map_levelLinearAverageC`, `map_matrixAct_retainedKernelGaugeₗ_continuous`); the coordinates
separate the points of `A`. -/
theorem levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero {A : Type*}
    [CStarAlgebra A] (hLo : Odd L) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * Fintype.card ι * L ≤ ϱ) (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (hh : ∀ φ : A →L[ℝ] ℝ, ∀ (i : Fin (K + 1)), ∀ b ∈ retainedBonds L N K Ω i,
      iterLineAverage L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N (Nat.le_of_lt_succ i.2))
          (fun l ↦ φ (h l))) b = 0)
    (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hb : b ∈ retainedBonds L N K Ω i) :
    levelLinearAverageC A L N K (fun l ↦ h l +
      (matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h
          (l.target (Pi.single · 1)) -
        matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h l.site)) i b = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  rw [map_levelLinearAverageC]
  have hY : (fun l ↦ φ (h l +
      (matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h
          (l.target (Pi.single · 1)) -
        matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ L N K Ω)) h l.site))) =
      (fun l ↦ φ (h l)) +
        gradient (Pi.single · 1) (retainedKernelGauge L N K Ω (fun l ↦ φ (h l))) := by
    funext l
    simp only [map_add, map_sub, Pi.add_apply, gradient_apply,
      map_matrixAct_retainedKernelGaugeₗ_continuous]
  rw [hY]
  exact iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero hLo hΩ hϱ _ (hh φ) i b hb

/-- info:
'LatticeGauge.levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero

/-- **Joint witness of the `A`-valued transfer** at `A = ℂ` on the two-level data of
`iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel` (`d = 1`, `L = 3`,
`N = 3`, `K = 2`, `ϱ = 6`, the entering block `e₀`): the field `h = X = ∇(δ₁₃ - δ₁₄)` with real
values in `ℂ` satisfies the coordinatewise line kernel on every retained bond of every level, its
linearised average at the retained bond `(0, e₀)` of the level `0` is `1 ≠ 0`, and that of
`h + ∇χ_A` vanishes on every retained bond of every level.

Exercises: (i)+(iii): the premises hold jointly, and the linearised average `1 ≠ 0` before the
transfer is a conjunct of this example; the values lie in `ℝ · 1 ⊆ ℂ`, so the direction of `A`
beyond the real line is not exercised. -/
theorem levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel
    (Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))) (h0 : Ω 0 = univ) (h1 : Ω 1 = univ)
    (h2 : Ω 2 = univ.filter fun x ↦ (x 0).val / 9 = 0)
    (f : (Fin 1 → ZMod (towerSize 3 3 2)) → ℝ)
    (hf : f = Pi.single (fun _ ↦ 13) 1 - Pi.single (fun _ ↦ 14) 1) :
    (∀ φ : ℂ →L[ℝ] ℝ, ∀ (i : Fin (2 + 1)), ∀ b ∈ retainedBonds 3 3 2 Ω i,
      iterLineAverage 3 (towerSize 3 3 i) (2 - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub 3 3 (Nat.le_of_lt_succ i.2))
          (fun l ↦ φ ((gradient (Pi.single · 1) f l : ℝ) : ℂ))) b = 0) ∧
      levelLinearAverageC ℂ 3 3 2 (fun l ↦ ((gradient (Pi.single · 1) f l : ℝ) : ℂ)) 0
        ⟨0, 0⟩ = 1 ∧
      ∀ (i : Fin (2 + 1)), ∀ b ∈ retainedBonds 3 3 2 Ω i,
        levelLinearAverageC ℂ 3 3 2 (fun l ↦ ((gradient (Pi.single · 1) f l : ℝ) : ℂ) +
          (matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ 3 3 2 Ω))
              (fun l ↦ ((gradient (Pi.single · 1) f l : ℝ) : ℂ)) (l.target (Pi.single · 1)) -
            matrixAct (LinearMap.toMatrix' (retainedKernelGaugeₗ 3 3 2 Ω))
              (fun l ↦ ((gradient (Pi.single · 1) f l : ℝ) : ℂ)) l.site)) i b = 0 := by
  have W := iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel Ω h0 h1 h2
    f hf
  have hφ : ∀ φ : ℂ →L[ℝ] ℝ, (fun l ↦ φ ((gradient (Pi.single · 1) f l : ℝ) : ℂ)) =
      φ 1 • gradient (Pi.single · 1) f := fun φ ↦ by
    funext l
    rw [Pi.smul_apply, smul_eq_mul, show ((gradient (Pi.single · 1) f l : ℝ) : ℂ) =
      (gradient (Pi.single · 1) f l : ℝ) • (1 : ℂ) by simp, map_smul, smul_eq_mul, mul_comm]
  have hh : ∀ φ : ℂ →L[ℝ] ℝ, ∀ (i : Fin (2 + 1)), ∀ b ∈ retainedBonds 3 3 2 Ω i,
      iterLineAverage 3 (towerSize 3 3 i) (2 - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub 3 3 (Nat.le_of_lt_succ i.2))
          (fun l ↦ φ ((gradient (Pi.single · 1) f l : ℝ) : ℂ))) b = 0 := fun φ i b hb ↦ by
    rw [hφ φ, map_smul, map_smul, Pi.smul_apply, W.2.1 i b hb, smul_zero]
  refine ⟨hh, ?_, fun i b hb ↦ levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero
    ⟨1, rfl⟩ W.1 (by norm_num) _ hh i b hb⟩
  apply Complex.ext
  · have e := map_levelLinearAverageC (L := 3) (N := 3) Complex.reCLM 2
      (fun l ↦ ((gradient (Pi.single · 1) f l : ℝ) : ℂ)) 0 ⟨0, 0⟩
    have hre : ∀ l, Complex.reCLM ((gradient (Pi.single · 1) f l : ℝ) : ℂ) =
        gradient (Pi.single · 1) f l := fun l ↦ by simp
    simp only [hre] at e
    refine (Complex.reCLM_apply _).symm.trans (e.trans ?_)
    rw [Complex.one_re]
    exact W.2.2.2.1
  · have e := map_levelLinearAverageC (L := 3) (N := 3) Complex.imCLM 2
      (fun l ↦ ((gradient (Pi.single · 1) f l : ℝ) : ℂ)) 0 ⟨0, 0⟩
    have him : ∀ l, Complex.imCLM ((gradient (Pi.single · 1) f l : ℝ) : ℂ) = 0 := fun l ↦ by simp
    simp only [him] at e
    refine (Complex.imCLM_apply _).symm.trans (e.trans ?_)
    rw [Complex.one_im, show (fun _ : LatticeLink (Fin 1 → ZMod (towerSize 3 3 2)) (Fin 1) ↦
      (0 : ℝ)) = 0 from rfl, map_zero, map_zero]
    rfl

/-- info:
'LatticeGauge.levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms levelLinearAverageC_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel

end LatticeGauge
