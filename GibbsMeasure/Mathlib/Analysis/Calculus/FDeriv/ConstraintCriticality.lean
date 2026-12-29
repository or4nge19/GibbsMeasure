/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Criticality on the fibre of a linear constraint: by a chart, by orbits, by a retraction

`f : X → ℝ` has derivative `φ` at `x₀`; `T : X →L[ℝ] Y` is a constraint, fibre `{T x = T x₀}`.
Three mechanisms give `φ = 0` on `ker T`: curves in the fibre (how criticality passes to a chart:
`HasFDerivAt.apply_eq_zero_of_hasDerivAt_comp`, `HasFDerivAt.apply_eq_zero_of_hasDerivAt_add_smul`);
a slice `{T x = T x₀, S x = S x₀}`, orbits keeping `f` and transversality
(`HasFDerivAt.apply_eq_zero_of_slice_of_orbit`, stable under small perturbations of the tangents:
`ContinuousLinearMap.exists_map_sub_eq_zero_of_norm_comp_lt_one`,
`HasFDerivAt.apply_eq_zero_of_slice_of_orbit_of_norm_lt_one`); a slice and a retraction keeping `f`
(`HasFDerivAt.apply_eq_zero_of_slice_of_retraction`).

This is the logic of T. Bałaban, CMP 102 (1985) 277, (123)–(127): near a critical configuration of
the Landau slice (42)–(43) the fibre is a union of gauge orbits, each meeting the slice once, and
the action is gauge invariant; the flat decomposition is
`Matrix.exists_mulVec_eq_zero_and_landau_mulVec_sub_eq_zero`. Witnesses:
`exists_hasFDerivAt_slice_orbit_witness`, `exists_hasFDerivAt_slice_retraction_witness`.
-/

@[expose] public section

open Filter Topology

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace HasFDerivAt

variable {f : X → ℝ} {φ : X →L[ℝ] ℝ} {x₀ : X}

/-- **A direction along which `f` is stationary is annihilated by the derivative**: if
`γ 0 = x₀`, `γ′(0) = v` and `(f ∘ γ)′(0) = 0`, then `φ v = 0`. -/
theorem apply_eq_zero_of_hasDerivAt_comp (hf : HasFDerivAt f φ x₀) {γ : ℝ → X} {v : X}
    (hγ₀ : γ 0 = x₀) (hγ : HasDerivAt γ v 0) (h : HasDerivAt (fun t ↦ f (γ t)) 0 0) :
    φ v = 0 := by
  rw [← hγ₀] at hf
  exact (hf.comp_hasDerivAt (0 : ℝ) hγ).unique h

/-- **The tangent of an orbit is annihilated by the derivative**: if `f` is constant near `0` along
a curve `γ` with `γ 0 = x₀` and `γ′(0) = v`, then `φ v = 0`. -/
theorem apply_eq_zero_of_eventually_eq (hf : HasFDerivAt f φ x₀) {γ : ℝ → X} {v : X}
    (hγ₀ : γ 0 = x₀) (hγ : HasDerivAt γ v 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f x₀) :
    φ v = 0 :=
  hf.apply_eq_zero_of_hasDerivAt_comp hγ₀ hγ
    ((hasDerivAt_const (0 : ℝ) (f x₀)).congr_of_eventuallyEq h)

/-- **Stationarity along a line gives the derivative in its direction**: if
`t ↦ f (x₀ + t • δ)` has derivative `0` at `0`, then `φ δ = 0`. -/
theorem apply_eq_zero_of_hasDerivAt_add_smul (hf : HasFDerivAt f φ x₀) {δ : X}
    (h : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • δ)) 0 0) : φ δ = 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x₀ + t • δ) δ 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const δ).const_add x₀
  exact hf.apply_eq_zero_of_hasDerivAt_comp (by simp) hγ h

/-- **Criticality on the fibre from the slice and the orbits** ((123)–(127)): if `φ = 0` on
`ker T ∩ ker S`, `f` is constant near `0` along curves through `x₀` with tangents `Xg λ` (orbits),
and each `δ ∈ ker T` has `δ - Xg λ ∈ ker T ∩ ker S` for some `λ`, then `φ = 0` on `ker T`. -/
theorem apply_eq_zero_of_slice_of_orbit (hf : HasFDerivAt f φ x₀) {Λ : Type*} (T : X →L[ℝ] Y)
    (S : X →L[ℝ] Z) (Xg : Λ → X) (hslice : ∀ δ, T δ = 0 → S δ = 0 → φ δ = 0)
    (horbit : ∀ l : Λ, ∃ γ : ℝ → X, γ 0 = x₀ ∧ HasDerivAt γ (Xg l) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f x₀)
    (htrans : ∀ δ, T δ = 0 → ∃ l, T (δ - Xg l) = 0 ∧ S (δ - Xg l) = 0) :
    ∀ δ, T δ = 0 → φ δ = 0 := by
  intro δ hδ
  obtain ⟨l, hT, hS⟩ := htrans δ hδ
  obtain ⟨γ, hγ₀, hγ, hc⟩ := horbit l
  have h1 := hslice _ hT hS
  have h2 := hf.apply_eq_zero_of_eventually_eq hγ₀ hγ hc
  rw [map_sub, h2, sub_zero] at h1
  exact h1

/-- **Criticality on the fibre from the slice and a retraction onto it** (the abstract Landau
retraction): if `φ = 0` on `ker T ∩ ker S` and `r`, differentiable at `x₀ = r x₀`, maps the fibre
near `x₀` into the slice keeping `f`, then `φ = 0` on `ker T` (`v = (t ↦ r (x₀ + t δ))′(0)` has
`T v = 0`, `S v = 0`, `φ v = φ δ`). -/
theorem apply_eq_zero_of_slice_of_retraction (hf : HasFDerivAt f φ x₀) (T : X →L[ℝ] Y)
    (S : X →L[ℝ] Z) (r : X → X) (hr₀ : r x₀ = x₀) (hr : DifferentiableAt ℝ r x₀)
    (hret : ∀ᶠ x in 𝓝 x₀, T x = T x₀ → T (r x) = T x₀ ∧ S (r x) = S x₀ ∧ f (r x) = f x)
    (hslice : ∀ δ, T δ = 0 → S δ = 0 → φ δ = 0) : ∀ δ, T δ = 0 → φ δ = 0 := by
  intro δ hδ
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → X, γ = fun t ↦ x₀ + t • δ := ⟨_, rfl⟩
  have hγ : HasDerivAt γ δ 0 := by
    rw [hγdef]
    simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const δ).const_add x₀
  have hγ₀ : γ 0 = x₀ := by
    rw [hγdef]
    simp
  obtain ⟨L, hL⟩ : ∃ L : X →L[ℝ] X, HasFDerivAt r L x₀ := ⟨_, hr.hasFDerivAt⟩
  have hL₁ := hL
  rw [← hγ₀] at hL₁
  have hrγ₀ : r (γ 0) = x₀ := by rw [hγ₀, hr₀]
  have hf₁ := hf
  rw [← hγ₀] at hf₁
  have hf₂ := hf
  rw [← hrγ₀] at hf₂
  have hrγ : HasDerivAt (r ∘ γ) (L δ) 0 := hL₁.comp_hasDerivAt (0 : ℝ) hγ
  have hfγ : HasDerivAt (f ∘ γ) (φ δ) 0 := hf₁.comp_hasDerivAt (0 : ℝ) hγ
  have hfrγ : HasDerivAt (f ∘ (r ∘ γ)) (φ (L δ)) 0 := hf₂.comp_hasDerivAt (0 : ℝ) hrγ
  have hTrγ : HasDerivAt (T ∘ (r ∘ γ)) (T (L δ)) 0 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrγ
  have hSrγ : HasDerivAt (S ∘ (r ∘ γ)) (S (L δ)) 0 := S.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrγ
  have hc : Tendsto γ (𝓝 0) (𝓝 x₀) := by
    have h := hγ.continuousAt.tendsto
    rwa [hγ₀] at h
  have hTγ : ∀ t, T (γ t) = T x₀ := fun t ↦ by
    simp only [hγdef, map_add, map_smul, hδ, smul_zero, add_zero]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      T (r (γ t)) = T x₀ ∧ S (r (γ t)) = S x₀ ∧ f (r (γ t)) = f (γ t) :=
    (hc.eventually hret).mono fun t ht ↦ ht (hTγ t)
  have hevT : (fun t ↦ T (r (γ t))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ T x₀ := hev.mono fun _ ht ↦ ht.1
  have hevS : (fun t ↦ S (r (γ t))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ S x₀ := hev.mono fun _ ht ↦ ht.2.1
  have hevf : (fun t ↦ f (r (γ t))) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ f (γ t) :=
    hev.mono fun _ ht ↦ ht.2.2
  have hT0 : T (L δ) = 0 :=
    hTrγ.unique ((hasDerivAt_const (0 : ℝ) (T x₀)).congr_of_eventuallyEq hevT)
  have hS0 : S (L δ) = 0 :=
    hSrγ.unique ((hasDerivAt_const (0 : ℝ) (S x₀)).congr_of_eventuallyEq hevS)
  have hφ : φ (L δ) = φ δ := hfrγ.unique (hfγ.congr_of_eventuallyEq hevf)
  rw [← hφ]
  exact hslice _ hT0 hS0

end HasFDerivAt

namespace ContinuousLinearMap

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Transversality persists under a small perturbation of the orbit tangents** (Neumann
series): for `X` complete, a model decomposition `δ - X₀ (P δ) ∈ ker T ∩ ker S` on `ker T` and
`(X₀ - Xg) ∘ P` into `ker T` with norm `< 1`: `δ - Xg (P x) ∈ ker T ∩ ker S`,
`x = (1 - (X₀ - Xg) ∘ P)⁻¹ δ`. -/
theorem exists_map_sub_eq_zero_of_norm_comp_lt_one [CompleteSpace X] (T : X →L[ℝ] Y)
    (S : X →L[ℝ] Z) (X₀ Xg : Λ →L[ℝ] X) (P : X →L[ℝ] Λ)
    (hP : ∀ δ, T δ = 0 → T (δ - X₀ (P δ)) = 0 ∧ S (δ - X₀ (P δ)) = 0)
    (hX : ∀ x, T (X₀ (P x) - Xg (P x)) = 0) (hlt : ‖(X₀ - Xg).comp P‖ < 1) :
    ∀ δ, T δ = 0 → ∃ x, T (δ - Xg (P x)) = 0 ∧ S (δ - Xg (P x)) = 0 := by
  intro δ hδ
  set M : X →L[ℝ] X := (X₀ - Xg).comp P with hM
  set u := Units.oneSub M hlt
  set δ' : X := ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) δ with hδ'
  have hinv : ((u : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) δ' = δ :=
    congrArg (fun F : X →L[ℝ] X ↦ F δ) (Units.mul_inv u)
  have hsplit : δ' - M δ' = δ := by
    rw [← hinv, Units.val_oneSub]
    rfl
  have hMδ : M δ' = X₀ (P δ') - Xg (P δ') := rfl
  have hT' : T δ' = 0 := by
    have h := congrArg T hsplit
    rw [map_sub, hδ, hMδ, hX, sub_zero] at h
    exact h
  refine ⟨δ', ?_⟩
  have heq : δ - Xg (P δ') = δ' - X₀ (P δ') := by
    rw [← hsplit, hMδ]
    abel
  rw [heq]
  exact hP δ' hT'

end ContinuousLinearMap

/-- **Criticality on the fibre from the slice and orbits close to the model orbits** ((123)–(127)):
`HasFDerivAt.apply_eq_zero_of_slice_of_orbit` with transversality from the model decomposition
(`ContinuousLinearMap.exists_map_sub_eq_zero_of_norm_comp_lt_one`). -/
theorem HasFDerivAt.apply_eq_zero_of_slice_of_orbit_of_norm_lt_one [CompleteSpace X]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {f : X → ℝ} {φ : X →L[ℝ] ℝ} {x₀ : X}
    (hf : HasFDerivAt f φ x₀) (T : X →L[ℝ] Y) (S : X →L[ℝ] Z) (X₀ Xg : Λ →L[ℝ] X)
    (P : X →L[ℝ] Λ) (hslice : ∀ δ, T δ = 0 → S δ = 0 → φ δ = 0)
    (horbit : ∀ x : X, ∃ γ : ℝ → X, γ 0 = x₀ ∧ HasDerivAt γ (Xg (P x)) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f x₀)
    (hP : ∀ δ, T δ = 0 → T (δ - X₀ (P δ)) = 0 ∧ S (δ - X₀ (P δ)) = 0)
    (hX : ∀ x, T (X₀ (P x) - Xg (P x)) = 0) (hlt : ‖(X₀ - Xg).comp P‖ < 1) :
    ∀ δ, T δ = 0 → φ δ = 0 :=
  hf.apply_eq_zero_of_slice_of_orbit T S (fun x ↦ Xg (P x)) hslice horbit
    (ContinuousLinearMap.exists_map_sub_eq_zero_of_norm_comp_lt_one T S X₀ Xg P hP hX hlt)

/-- **Witness of `HasFDerivAt.apply_eq_zero_of_slice_of_orbit_of_norm_lt_one`** on
`ℝ³ ∋ (a, b, c)`: `f = c + a²`, `x₀ = (0, 1, 0)`, `φ = dc ≠ 0`, `T = c`, `S = b`
(`ker T ∩ ker S ⊊ ker T`), orbits `t ↦ x₀ + t (0, λ, 0)`, `X₀ λ = (λ/2, λ, 0) ≠ Xg λ = (0, λ, 0)`,
`P = b`, `‖(X₀ - Xg) ∘ P‖ ≤ 1/2`. -/
theorem exists_hasFDerivAt_slice_orbit_witness :
    ∃ (f : ℝ × ℝ × ℝ → ℝ) (φ : ℝ × ℝ × ℝ →L[ℝ] ℝ) (x₀ : ℝ × ℝ × ℝ)
      (T S : ℝ × ℝ × ℝ →L[ℝ] ℝ) (X₀ Xg : ℝ →L[ℝ] ℝ × ℝ × ℝ) (P : ℝ × ℝ × ℝ →L[ℝ] ℝ),
      HasFDerivAt f φ x₀ ∧ (∀ δ, T δ = 0 → S δ = 0 → φ δ = 0) ∧
      (∀ x, ∃ γ : ℝ → ℝ × ℝ × ℝ, γ 0 = x₀ ∧ HasDerivAt γ (Xg (P x)) 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f x₀) ∧
      (∀ δ, T δ = 0 → T (δ - X₀ (P δ)) = 0 ∧ S (δ - X₀ (P δ)) = 0) ∧
      (∀ x, T (X₀ (P x) - Xg (P x)) = 0) ∧ ‖(X₀ - Xg).comp P‖ < 1 ∧
      (∀ x, f x = x.2.2 + x.1 * x.1) ∧ φ ≠ 0 ∧ x₀ ≠ 0 ∧ X₀ ≠ Xg ∧
      ∃ δ, T δ = 0 ∧ S δ ≠ 0 := by
  set T : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hT
  set S : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hS
  set Xg : ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) with hXg
  set X₀ : ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    Xg + (1 / 2 : ℝ) • ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ) with hX₀
  set x₀ : ℝ × ℝ × ℝ := (0, 1, 0) with hx₀
  have hTx : ∀ x : ℝ × ℝ × ℝ, T x = x.2.2 := fun _ ↦ rfl
  have hSx : ∀ x : ℝ × ℝ × ℝ, S x = x.2.1 := fun _ ↦ rfl
  have hXgx : ∀ l : ℝ, Xg l = (0, l, 0) := fun _ ↦ rfl
  have hX₀x : ∀ l : ℝ, X₀ l = (1 / 2 * l, l, 0) := fun l ↦ by
    simp only [hX₀, add_apply, smul_apply, hXgx, ContinuousLinearMap.inl_apply, Prod.smul_mk,
      smul_eq_mul, smul_zero, Prod.mk_add_mk, zero_add, add_zero]
  have hf : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2 + x.1 * x.1) T x₀ := by
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x₀)).mul (hasFDerivAt_fst (𝕜 := ℝ) (p := x₀))
    have h := T.hasFDerivAt.add h2
    have hfun : (fun x : ℝ × ℝ × ℝ ↦ x.2.2 + x.1 * x.1) = ⇑T + Prod.fst * Prod.fst := rfl
    rw [hfun]
    refine h.congr_fderiv ?_
    simp only [hx₀, zero_smul, add_zero]
  refine ⟨fun x ↦ x.2.2 + x.1 * x.1, T, x₀, T, S, X₀, Xg, S, hf, fun δ hδ _ ↦ hδ,
    fun x ↦ ⟨fun t ↦ x₀ + t • Xg (S x), by simp, ?_, Eventually.of_forall fun t ↦ ?_⟩,
    fun δ hδ ↦ ⟨?_, ?_⟩, fun x ↦ ?_, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [one_smul] using
      ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (Xg (S x))).const_add x₀
  · simp [hXgx, hx₀]
  · rw [hTx, Prod.snd_sub, Prod.snd_sub, hX₀x, ← hTx δ, hδ, sub_zero]
  · rw [hSx, Prod.snd_sub, Prod.fst_sub, hX₀x, hSx, sub_self]
  · rw [hTx, Prod.snd_sub, Prod.snd_sub, hX₀x, hXgx, sub_self]
  · refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      fun x ↦ ?_) (by norm_num)
    rw [ContinuousLinearMap.comp_apply, sub_apply, hX₀x, hXgx, hSx,
      Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_self, sub_zero, Prod.norm_def,
      Prod.norm_def, norm_zero, max_self, max_eq_left (norm_nonneg _), norm_mul]
    have h1 : ‖x.2.1‖ ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
    have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [h2]
    linarith
  · intro h
    have h1 := congrArg (fun F : ℝ × ℝ × ℝ →L[ℝ] ℝ ↦ F (0, 0, 1)) h
    simp [hTx] at h1
  · intro h
    have h1 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) h
    simp [hx₀] at h1
  · intro h
    have h1 := congrArg (fun F : ℝ →L[ℝ] ℝ × ℝ × ℝ ↦ (F 1).1) h
    simp [hX₀x, hXgx] at h1
  · exact ⟨(0, 1, 0), rfl, by simp [hSx]⟩

/-- **Witness of `HasFDerivAt.apply_eq_zero_of_slice_of_retraction`** on `ℝ³ ∋ (a, b, c)`:
`f = c + a²`, `x₀ = (0, 1, 0)`, `φ = dc ≠ 0`, `T = c`, `S = b`, `r (a, b, c) = (a, 1, c) ≠ id`.
Exercises: (i) the hypotheses hold jointly; (iii) `φ ≠ 0`, `r ≠ id`, the slice is proper. -/
theorem exists_hasFDerivAt_slice_retraction_witness :
    ∃ (f : ℝ × ℝ × ℝ → ℝ) (φ : ℝ × ℝ × ℝ →L[ℝ] ℝ) (x₀ : ℝ × ℝ × ℝ)
      (T S : ℝ × ℝ × ℝ →L[ℝ] ℝ) (r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      HasFDerivAt f φ x₀ ∧ r x₀ = x₀ ∧ DifferentiableAt ℝ r x₀ ∧
      (∀ᶠ x in 𝓝 x₀, T x = T x₀ → T (r x) = T x₀ ∧ S (r x) = S x₀ ∧ f (r x) = f x) ∧
      (∀ δ, T δ = 0 → S δ = 0 → φ δ = 0) ∧
      (∀ x, f x = x.2.2 + x.1 * x.1) ∧ φ ≠ 0 ∧ r 0 ≠ 0 ∧ ∃ δ, T δ = 0 ∧ S δ ≠ 0 := by
  set T : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hT
  set S : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hS
  set x₀ : ℝ × ℝ × ℝ := (0, 1, 0) with hx₀
  have hTx : ∀ x : ℝ × ℝ × ℝ, T x = x.2.2 := fun _ ↦ rfl
  have hSx : ∀ x : ℝ × ℝ × ℝ, S x = x.2.1 := fun _ ↦ rfl
  have hf : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2 + x.1 * x.1) T x₀ := by
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x₀)).mul (hasFDerivAt_fst (𝕜 := ℝ) (p := x₀))
    have h := T.hasFDerivAt.add h2
    have hfun : (fun x : ℝ × ℝ × ℝ ↦ x.2.2 + x.1 * x.1) = ⇑T + Prod.fst * Prod.fst := rfl
    rw [hfun]
    refine h.congr_fderiv ?_
    simp only [hx₀, zero_smul, add_zero]
  have hr : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ ↦ (x.1, (1 : ℝ), x.2.2)) x₀ := by fun_prop
  refine ⟨fun x ↦ x.2.2 + x.1 * x.1, T, x₀, T, S, fun x ↦ (x.1, 1, x.2.2), hf, rfl, hr,
    Eventually.of_forall fun x hx ↦ ⟨hx, rfl, rfl⟩, fun δ hδ _ ↦ hδ, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun F : ℝ × ℝ × ℝ →L[ℝ] ℝ ↦ F (0, 0, 1)) h
    simp [hTx] at h1
  · intro h
    have h1 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) h
    simp at h1
  · exact ⟨(0, 1, 0), rfl, by simp [hSx]⟩

/-- info:
'HasFDerivAt.apply_eq_zero_of_slice_of_retraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasFDerivAt.apply_eq_zero_of_slice_of_retraction

/-- info:
'exists_hasFDerivAt_slice_retraction_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_hasFDerivAt_slice_retraction_witness
