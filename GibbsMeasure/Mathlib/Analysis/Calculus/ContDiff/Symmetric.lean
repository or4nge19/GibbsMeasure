/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina

# Symmetry of the Iterated Derivatives of a Smooth Function

Over `ℝ` or `ℂ`, the `k`-th iterated derivative of a `C^∞` function is a symmetric multilinear
map (`ContDiff.iteratedFDeriv_comp_perm`): the adjacent transpositions generate the symmetric
group; the transposition of the first two slots is Schwarz's theorem for the `k`-th derivative
(`ContDiffAt.isSymmSndFDerivAt`, through `iteratedFDeriv_succ_succ_apply_left`), and the others
fix the first slot, where the `k + 1`-st derivative is the derivative of the symmetric `k`-th. In
particular a vector may be inserted at any slot (`ContDiff.iteratedFDeriv_insertNth`).

The derivatives of `y ↦ Γ y y`, for `Γ` a smooth family of continuous linear maps, obey the
Leibniz rule with a linear factor (`ContDiff.iteratedFDeriv_succ_clm_apply_self`):
`D^{k+1}(Γ · ·)(x)(m) = D^{k+1}Γ(x)(m)(x) + ∑ᵢ D^kΓ(x)(m without mᵢ)(mᵢ)`.

Staged for Mathlib (`Mathlib.Analysis.Calculus.ContDiff.Symmetric`). Searched at the pin
`d13f23b7`: the `k`-th derivative is known symmetric only for analytic functions
(`ContDiffAt.iteratedFDeriv_comp_perm`, order `ω`), the second for `C²` ones
(`ContDiffAt.isSymmSndFDerivAt`); products have the bounds `norm_iteratedFDeriv_mul_le`,
`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear`, and no Leibniz equality.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Fin

open Equiv Function
open scoped ContDiff

@[expose] public noncomputable section

/-- Removing a later entry of a tuple keeps its head. -/
theorem Fin.removeNth_succ_eq_cons {α : Type*} {n : ℕ} (m : Fin (n + 2) → α) (i : Fin (n + 1)) :
    Fin.removeNth i.succ m = Fin.cons (m 0) (Fin.removeNth i (Fin.tail m)) := by
  ext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth]
  | succ j => simp [Fin.removeNth, Fin.tail, Fin.succ_succAbove_succ]

section Symmetric

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}

/-- The `k + 2`-nd derivative is the second derivative of the `k`-th. -/
theorem iteratedFDeriv_succ_succ_apply_left (k : ℕ) (x : E) (v : Fin (k + 2) → E) :
    iteratedFDeriv 𝕜 (k + 2) f x v =
      fderiv 𝕜 (fderiv 𝕜 (iteratedFDeriv 𝕜 k f)) x (v 0) (v 1) (Fin.tail (Fin.tail v)) := by
  rw [iteratedFDeriv_succ_apply_left]
  have h : iteratedFDeriv 𝕜 (k + 1) f =
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) => E) F).symm ∘
        fderiv 𝕜 (iteratedFDeriv 𝕜 k f) := iteratedFDeriv_succ_eq_comp_left
  have h' := LinearIsometryEquiv.comp_fderiv (𝕜 := 𝕜)
    (iso := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) => E) F).symm)
    (f := fderiv 𝕜 (iteratedFDeriv 𝕜 k f)) (x := x)
  rw [h, h']
  rfl

/-- **The iterated derivatives of a smooth function are symmetric.** -/
theorem ContDiff.iteratedFDeriv_comp_perm (hf : ContDiff 𝕜 ∞ f) {k : ℕ} (x : E)
    (v : Fin k → E) (σ : Perm (Fin k)) :
    iteratedFDeriv 𝕜 k f x (v ∘ σ) = iteratedFDeriv 𝕜 k f x v := by
  induction k generalizing x with
  | zero => exact congrArg _ (Subsingleton.elim _ _)
  | succ k ih =>
    cases k with
    | zero => rw [show σ = 1 from Equiv.ext fun i ↦ Subsingleton.elim (α := Fin 1) _ _]; rfl
    | succ k =>
    suffices H : ∀ σ ∈ Submonoid.closure (Set.range fun i : Fin (k + 1) ↦
        swap i.castSucc i.succ), ∀ x v, iteratedFDeriv 𝕜 (k + 2) f x (v ∘ σ) =
          iteratedFDeriv 𝕜 (k + 2) f x v by
      exact H σ (by rw [Perm.mclosure_swap_castSucc_succ]; trivial) x v
    intro σ hσ
    induction hσ using Submonoid.closure_induction with
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      intro x v
      cases i using Fin.cases with
      | zero =>
        have hs : IsSymmSndFDerivAt 𝕜 (iteratedFDeriv 𝕜 k f) x :=
          ((hf.iteratedFDeriv_right (m := 2) (by
            exact WithTop.coe_le_coe.2 le_top)).contDiffAt).isSymmSndFDerivAt (by simp)
        rw [iteratedFDeriv_succ_succ_apply_left, iteratedFDeriv_succ_succ_apply_left, hs]
        congr 1
      | succ j =>
        have hd : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 (k + 1) f) x :=
          (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
        rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
        have ht : Fin.tail (v ∘ swap (Fin.castSucc j.succ) j.succ.succ) =
            Fin.tail v ∘ swap j.castSucc j.succ := by
          ext l
          simp only [Fin.tail, comp_apply, ← Fin.succ_castSucc]
          rw [(Fin.succ_injective _).swap_apply]
        have h0 : (v ∘ swap (Fin.castSucc j.succ) j.succ.succ) 0 = v 0 := by
          rw [comp_apply, ← Fin.succ_castSucc, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
            (Fin.succ_ne_zero _).symm]
        rw [ht, h0]
        simp only [ih]
    | one => intro x v; rfl
    | mul σ τ _ _ hσ hτ =>
      intro x v
      rw [Perm.coe_mul, ← comp_assoc, hτ, hσ]

/-- A vector inserted at any slot of a derivative of a smooth function may be moved to the first.
-/
theorem ContDiff.iteratedFDeriv_insertNth (hf : ContDiff 𝕜 ∞ f) {k : ℕ} (x : E)
    (i : Fin (k + 1)) (a : E) (r : Fin k → E) :
    iteratedFDeriv 𝕜 (k + 1) f x (i.insertNth a r) = iteratedFDeriv 𝕜 (k + 1) f x (Fin.cons a r) :=
  by rw [← Fin.cons_comp_cycleRange, hf.iteratedFDeriv_comp_perm]

end Symmetric

section Leibniz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The Leibniz rule with a linear factor**: for a smooth family `Γ` of continuous linear maps,
`D^{k+1}(y ↦ Γ y y)(x)(m) = D^{k+1}Γ(x)(m)(x) + ∑ᵢ D^kΓ(x)(m without mᵢ)(mᵢ)`; the factor `y` is
differentiated at most once. -/
theorem ContDiff.iteratedFDeriv_succ_clm_apply_self {Γ : E → E →L[𝕜] F} (hΓ : ContDiff 𝕜 ∞ Γ)
    (k : ℕ) (x : E) (m : Fin (k + 1) → E) :
    iteratedFDeriv 𝕜 (k + 1) (fun y ↦ Γ y y) x m =
      iteratedFDeriv 𝕜 (k + 1) Γ x m x + ∑ i, iteratedFDeriv 𝕜 k Γ x (i.removeNth m) (m i) := by
  have hd (j : ℕ) : Differentiable 𝕜 (iteratedFDeriv 𝕜 j Γ) :=
    hΓ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  have hH : ContDiff 𝕜 ∞ (fun y ↦ Γ y y) := hΓ.clm_apply contDiff_id
  induction k generalizing x with
  | zero =>
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
      fderiv_clm_apply ((hΓ.differentiable (by simp)) x) differentiableAt_fun_id]
    simp [add_comm]
  | succ k ih =>
    have hHd : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 (k + 1) (fun y ↦ Γ y y)) x :=
      (hH.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
    rw [hHd.iteratedFDeriv_succ_apply_left']
    simp only [ih]
    have hA : DifferentiableAt 𝕜 (fun y ↦ iteratedFDeriv 𝕜 (k + 1) Γ y (Fin.tail m)) x :=
      (hd (k + 1) x).continuousMultilinear_apply_const _
    have hB (i : Fin (k + 1)) : DifferentiableAt 𝕜
        (fun y ↦ iteratedFDeriv 𝕜 k Γ y (i.removeNth (Fin.tail m))) x :=
      (hd k x).continuousMultilinear_apply_const _
    rw [fderiv_fun_add (hA.clm_apply differentiableAt_fun_id)
        (DifferentiableAt.fun_sum fun i _ ↦ (hB i).clm_apply (differentiableAt_const _)),
      fderiv_clm_apply hA differentiableAt_fun_id,
      fderiv_fun_sum fun i _ ↦ (hB i).clm_apply (differentiableAt_const _)]
    simp only [fderiv_clm_apply (hB _) (differentiableAt_const _), fderiv_fun_id,
      fderiv_const_apply, _root_.add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.id_apply, _root_.zero_apply, map_zero, zero_add,
      fderiv_continuousMultilinear_apply_const_apply (hd _ x)]
    rw [Fin.sum_univ_succ (f := fun i ↦ iteratedFDeriv 𝕜 (k + 1) Γ x (i.removeNth m) (m i))]
    simp only [Fin.removeNth_zero, Fin.removeNth_succ_eq_cons, iteratedFDeriv_succ_apply_left,
      Fin.cons_zero, Fin.tail_cons]
    abel

end Leibniz

section Directions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}

/-- **Mixed partial derivatives are derivatives in directions**: the `k`-th derivative of `f` at
`x` in the directions `v₁, …, v_k` is `∂_{z₁}⋯∂_{z_k} f(x + ∑ᵢ zᵢ vᵢ)|_{z=0}`. -/
theorem ContDiff.iteratedFDeriv_eq_iteratedFDeriv_sum_smul {N : WithTop ℕ∞} (hf : ContDiff 𝕜 N f)
    {k : ℕ} (hk : k ≤ N) (x : E) (v : Fin k → E) :
    iteratedFDeriv 𝕜 k f x v =
      iteratedFDeriv 𝕜 k (fun z : Fin k → 𝕜 ↦ f (x + ∑ i, z i • v i)) 0
        (fun i ↦ Pi.single i 1) := by
  set L : (Fin k → 𝕜) →L[𝕜] E := ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)
  have hL (z : Fin k → 𝕜) : L z = ∑ i, z i • v i := by simp [L]
  have h : (fun z : Fin k → 𝕜 ↦ f (x + ∑ i, z i • v i)) = (fun y ↦ f (x + y)) ∘ L := by
    funext z
    simp [hL]
  have hfx : ContDiff 𝕜 N (fun y ↦ f (x + y)) := hf.comp (contDiff_const.add contDiff_id)
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right L hfx 0 hk, iteratedFDeriv_comp_add_left]
  simp [hL, Pi.single_apply]

end Directions
