/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Logarithms along rays, continuous in a parameter

For `f` continuous and nowhere zero on `U × P`, with `U` star convex about `0` in a real
topological vector space and `P` any topological space, `f (t, p) / f (0, p)` has a logarithm
continuous in `(t, p)` jointly and vanishing at `t = 0`: lift the homotopy
`(s, (t, p)) ↦ f (s • t, p) / f (0, p)` through the covering map `exp : ℂ → ℂ \ {0}`, starting at
`0` ([Hatcher, Proposition 1.30]: a covering map has the homotopy lifting property). No simple
connectivity of `P` or of `U × P` is asked.

## Main results

* `Complex.exists_continuousOn_exp_eq_div_of_starConvex`.
* `Complex.exists_continuousOn_exp_eq_div_of_starConvex_prod`: the same on `U ×ˢ S` for a set `S`
  of parameters.
* `Complex.continuousOn_of_exp_eq_div_of_starConvex`: a logarithm of `f (t, p) / f (0, p)` that is
  continuous in `t` for each parameter and vanishes at `t = 0` is continuous in `(t, p)` jointly.

Searched (pin d13f23b7): Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp`
(`Mathlib/Analysis/Complex/BranchLogRoot.lean`) asks the whole domain to be simply connected; the
homotopy lifting is `IsCoveringMap.liftHomotopy` (`Mathlib/Topology/Homotopy/Lifting.lean`) with
`Complex.isCoveringMap_exp` (`Mathlib/Analysis/Complex/CoveringMap.lean`). The carrier's
`GibbsMeasure/Mathlib/Analysis/Complex/BranchLogRoot.lean` adds uniqueness, normalization and
holomorphy on simply connected sets; neither states the logarithm along rays with a parameter.

## References

* [A. Hatcher, *Algebraic Topology*][hatcher02], Proposition 1.30.
-/

@[expose] public section

noncomputable section

open unitInterval

namespace Complex

/-- **A logarithm along rays, continuous in a parameter.** Let `U` be star convex about `0` in a
real topological vector space, `P` a topological space, and `f` continuous and nowhere zero on
`U × P`. Then there is `G`, continuous on `U × P`, with `G (0, p) = 0` and
`exp (G (t, p)) = f (t, p) / f (0, p)` on `U × P`. Proof: the homotopy
`(s, (t, p)) ↦ f (s • t, p) / f (0, p)` in `ℂ \ {0}` starts at the constant `1 = exp 0`, so it lifts
through `exp` (`IsCoveringMap.liftHomotopy`, `isCoveringMap_exp`) to a continuous `Λ` with
`Λ (0, ·) = 0`; `G (t, p) = Λ (1, (t, p)) - Λ (1, (0, p))`. -/
theorem exists_continuousOn_exp_eq_div_of_starConvex {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] [TopologicalSpace P] {U : Set V}
    (hU : StarConvex ℝ 0 U) (hU0 : (0 : V) ∈ U) {f : V × P → ℂ}
    (hf : ContinuousOn f (U ×ˢ Set.univ)) (hf0 : ∀ x ∈ U ×ˢ (Set.univ : Set P), f x ≠ 0) :
    ∃ G : V × P → ℂ, ContinuousOn G (U ×ˢ Set.univ) ∧ (∀ p, G (0, p) = 0) ∧
      ∀ x ∈ U ×ˢ (Set.univ : Set P), exp (G x) = f x / f (0, x.2) := by
  classical
  have hsm : ∀ (s : I) (t : U), (s : ℝ) • (t : V) ∈ U := fun s t ↦
    hU.smul_mem t.2 s.2.1 s.2.2
  have h00 : ∀ p : P, f (0, p) ≠ 0 := fun p ↦ hf0 _ (Set.mk_mem_prod hU0 (Set.mem_univ p))
  have hne : ∀ x : I × (U × P), f ((x.1 : ℝ) • (x.2.1 : V), x.2.2) / f (0, x.2.2) ≠ 0 :=
    fun x ↦ div_ne_zero (hf0 _ (Set.mk_mem_prod (hsm x.1 x.2.1) (Set.mem_univ _))) (h00 _)
  have hc1 : Continuous fun x : I × (U × P) ↦ f ((x.1 : ℝ) • (x.2.1 : V), x.2.2) :=
    hf.comp_continuous (((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
      fun x ↦ Set.mk_mem_prod (hsm x.1 x.2.1) (Set.mem_univ _)
  have hc2 : Continuous fun x : I × (U × P) ↦ f (0, x.2.2) :=
    hf.comp_continuous (continuous_const.prodMk (continuous_snd.comp continuous_snd))
      fun x ↦ Set.mk_mem_prod hU0 (Set.mem_univ _)
  let H : C(I × (U × P), {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨f ((x.1 : ℝ) • (x.2.1 : V), x.2.2) / f (0, x.2.2), hne x⟩,
      (hc1.div hc2 fun x ↦ h00 _).subtype_mk _⟩
  let f₀ : C(U × P, ℂ) := ContinuousMap.const _ 0
  have H_0 : ∀ a, H (0, a) =
      (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) (f₀ a) := fun a ↦ by
    apply Subtype.ext
    simp [H, f₀, div_self (h00 a.2)]
  let Λ := isCoveringMap_exp.liftHomotopy H f₀ H_0
  have hΛ : ∀ x, exp (Λ x) = f ((x.1 : ℝ) • (x.2.1 : V), x.2.2) / f (0, x.2.2) := fun x ↦
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts H f₀ H_0) x)
  refine ⟨fun x ↦ if h : x.1 ∈ U then Λ (1, (⟨x.1, h⟩, x.2)) - Λ (1, (⟨0, hU0⟩, x.2)) else 0,
    ?_, fun p ↦ by simp [hU0], ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hrw : (U ×ˢ (Set.univ : Set P)).domRestrict (fun x : V × P ↦
        if h : x.1 ∈ U then Λ (1, (⟨x.1, h⟩, x.2)) - Λ (1, (⟨0, hU0⟩, x.2)) else 0) =
        fun x ↦ Λ (1, (⟨x.1.1, x.2.1⟩, x.1.2)) - Λ (1, (⟨0, hU0⟩, x.1.2)) := by
      funext x
      simp [Set.domRestrict_apply, x.2.1]
    rw [hrw]
    have hd1 : Continuous fun x : ↥(U ×ˢ (Set.univ : Set P)) ↦
        ((1 : I), ((⟨x.1.1, x.2.1⟩ : U), x.1.2)) :=
      continuous_const.prodMk ((continuous_subtype_val.fst.subtype_mk _).prodMk
        continuous_subtype_val.snd)
    have hd2 : Continuous fun x : ↥(U ×ˢ (Set.univ : Set P)) ↦
        ((1 : I), ((⟨0, hU0⟩ : U), x.1.2)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val.snd)
    exact (Λ.continuous.comp hd1).sub (Λ.continuous.comp hd2)
  · rintro ⟨t, p⟩ ⟨ht, -⟩
    simp only [ht, ↓reduceDIte]
    rw [exp_sub, hΛ, hΛ]
    simp [div_self (h00 p)]

/-- **A logarithm along rays, continuous in a parameter, on a set of parameters.** Let `U` be star
convex about `0` in a real topological vector space, `S` a set in a topological space `P`, and
`f` continuous and nowhere zero on `U ×ˢ S`. Then there is `G`, continuous on `U ×ˢ S`, with
`G (0, p) = 0` for every `p` and `exp (G (t, p)) = f (t, p) / f (0, p)` on `U ×ˢ S`. Proof:
`exists_continuousOn_exp_eq_div_of_starConvex` with the subtype of `S` as parameter space, extended
by zero off `S`. -/
theorem exists_continuousOn_exp_eq_div_of_starConvex_prod {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V] [TopologicalSpace P] {U : Set V}
    (hU : StarConvex ℝ 0 U) (hU0 : (0 : V) ∈ U) {S : Set P} {f : V × P → ℂ}
    (hf : ContinuousOn f (U ×ˢ S)) (hf0 : ∀ x ∈ U ×ˢ S, f x ≠ 0) :
    ∃ G : V × P → ℂ, ContinuousOn G (U ×ˢ S) ∧ (∀ p, G (0, p) = 0) ∧
      ∀ x ∈ U ×ˢ S, exp (G x) = f x / f (0, x.2) := by
  classical
  have hc : Continuous fun x : V × S ↦ ((x.1, (x.2 : P)) : V × P) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hf' : ContinuousOn (fun x : V × S ↦ f (x.1, (x.2 : P))) (U ×ˢ (Set.univ : Set S)) :=
    hf.comp' hc.continuousOn fun x hx ↦ Set.mk_mem_prod hx.1 x.2.2
  obtain ⟨G', hG'c, hG'0, hG'⟩ := exists_continuousOn_exp_eq_div_of_starConvex hU hU0 hf'
    fun x hx ↦ hf0 _ (Set.mk_mem_prod hx.1 x.2.2)
  refine ⟨fun x ↦ if h : x.2 ∈ S then G' (x.1, ⟨x.2, h⟩) else 0, ?_, fun p ↦ ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hrw : (U ×ˢ S).domRestrict (fun x : V × P ↦
        if h : x.2 ∈ S then G' (x.1, ⟨x.2, h⟩) else 0) =
        fun x ↦ G' (x.1.1, ⟨x.1.2, x.2.2⟩) := by
      funext x
      simp [Set.domRestrict_apply, x.2.2]
    rw [hrw]
    have hd : Continuous fun x : ↥(U ×ˢ S) ↦ ((x.1.1, (⟨x.1.2, x.2.2⟩ : S)) : V × S) :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    exact hG'c.comp_continuous hd fun x ↦ Set.mk_mem_prod x.2.1 (Set.mem_univ _)
  · by_cases hp : p ∈ S
    · simpa only [hp, ↓reduceDIte] using hG'0 ⟨p, hp⟩
    · simp only [hp, ↓reduceDIte]
  · rintro ⟨t, p⟩ ⟨ht, hp⟩
    simpa only [hp, ↓reduceDIte] using hG' (t, ⟨p, hp⟩) (Set.mk_mem_prod ht (Set.mem_univ _))

/-- **A logarithm along rays that is continuous in the ray variable is continuous jointly.** Let
`U` be star convex about `0` in a real topological vector space, `S` a set of parameters, and `f`
continuous and nowhere zero on `U ×ˢ S`. If `G` satisfies `exp (G (t, p)) = f (t, p) / f (0, p)` on
`U ×ˢ S`, `G (0, p) = 0` for `p ∈ S`, and `t ↦ G (t, p)` is continuous on `U` for each `p ∈ S`,
then `G` is continuous on `U ×ˢ S`. Proof: for each `p` it is the jointly continuous logarithm of
`exists_continuousOn_exp_eq_div_of_starConvex_prod` on the connected set `U`
(`eqOn_of_exp_comp_eqOn`: two continuous logarithms that agree at one point agree). -/
theorem continuousOn_of_exp_eq_div_of_starConvex {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] [TopologicalSpace P] {U : Set V}
    (hU : StarConvex ℝ 0 U) (hU0 : (0 : V) ∈ U) {S : Set P} {f : V × P → ℂ}
    (hf : ContinuousOn f (U ×ˢ S)) (hf0 : ∀ x ∈ U ×ˢ S, f x ≠ 0) {G : V × P → ℂ}
    (hGc : ∀ p ∈ S, ContinuousOn (fun t ↦ G (t, p)) U) (hG0 : ∀ p ∈ S, G (0, p) = 0)
    (hG : ∀ x ∈ U ×ˢ S, exp (G x) = f x / f (0, x.2)) : ContinuousOn G (U ×ˢ S) := by
  obtain ⟨G', hG'c, hG'0, hG'⟩ :=
    exists_continuousOn_exp_eq_div_of_starConvex_prod hU hU0 hf hf0
  refine hG'c.congr ?_
  rintro ⟨t, p⟩ ⟨ht, hp⟩
  have hpre : IsPreconnected U := (hU.isPathConnected hU0).isConnected.isPreconnected
  have hc' : ContinuousOn (fun t ↦ G' (t, p)) U :=
    hG'c.comp' (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ Set.mk_mem_prod ht hp
  exact eqOn_of_exp_comp_eqOn hpre (hGc p hp) hc'
    (fun t ht ↦ (hG (t, p) (Set.mk_mem_prod ht hp)).trans
      (hG' (t, p) (Set.mk_mem_prod ht hp)).symm) hU0 ((hG0 p hp).trans (hG'0 p).symm) ht

end Complex
