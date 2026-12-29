/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Level-set curves of a submersion, and averaging over a finite group of symmetries

Two finite-dimensional facts about a constraint `G` with derivative `G'`, used to compare
criticality on the fibre of a constraint downstairs and on a finite cover:

* `HasStrictFDerivAt.exists_hasDerivAt_eventually_eq_of_apply_eq_zero`: if `G'` is a surjective
  strict derivative at `a` (finite-dimensional target), every `v ∈ ker G'` is the derivative at
  `0` of a curve through `a` along which `G` is constant near `0` (the implicit function of the
  level `G a`, `HasStrictFDerivAt.implicitFunction`);
* `ContinuousLinearMap.apply_sum_apply_of_add`: the sum of the translates of a vector under a
  finite group acting by linear maps is invariant;
* `ContinuousLinearMap.apply_eq_zero_of_sum_of_apply_eq_zero`: let a finite group act on `X'` and
  `Y'` with `G' : X' →L Y'` equivariant and `φ' : X' →L ℝ` invariant, the invariant vectors being
  the image of `J : X →L X'`, with `G' ∘ J = J_D ∘ G` (`J_D` injective) and `φ' ∘ J = c φ`; if
  `φ` vanishes on `ker G` then `φ'` vanishes on `ker G'` (average a vector of `ker G'`);
* `ContinuousLinearMap.surjective_of_sum`: in the same setting, if `G'` is onto and the action on
  `Y'` fixes the image of `J_D`, then `G` is onto (average a preimage).
-/

@[expose] public section

open Filter Topology

/-- **A vector of the kernel of a surjective strict derivative is tangent to the level set**: if
`f : E → F`, `F` finite-dimensional, has the strict derivative `f'` at `a` and `f'` is onto, then
every `v ∈ ker f'` is the derivative at `0` of a curve `γ` through `a` along which `f` keeps its
value `f a` near `0` (`γ t = g (t v)` for the implicit function `g` of the level `f a`,
`HasStrictFDerivAt.implicitFunction`). -/
theorem HasStrictFDerivAt.exists_hasDerivAt_eventually_eq_of_apply_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {f' : E →L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤) {v : E} (hv : f' v = 0) :
    ∃ γ : ℝ → E, γ 0 = a ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, f (γ t) = f a := by
  let w : f'.ker := ⟨v, hv⟩
  have hw : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hg := (hf.to_implicitFunction hf').hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hw
    (by simp)
  refine ⟨fun t ↦ hf.implicitFunction f f' hf' (f a) (t • w), by simp, hg, ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ (f a, t • w)) (𝓝 0) (𝓝 (f a, (0 : f'.ker))) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h := hw.continuousAt.tendsto
    rwa [zero_smul] at h
  exact ht.eventually (hf.map_implicitFunction_eq hf')

/-- **The sum of the translates of a vector under a finite group is invariant**: if `T` is an
action of the finite additive group `H` by linear maps (`T (g + h) = T g ∘ T h`), then
`T g (∑ h, T h x) = ∑ h, T h x` (reindexing by `h ↦ g + h`). -/
theorem ContinuousLinearMap.apply_sum_apply_of_add {H X : Type*} [AddGroup H] [Fintype H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : H → X →L[ℝ] X)
    (hT : ∀ g h, T (g + h) = (T g).comp (T h)) (g : H) (x : X) :
    T g (∑ h, T h x) = ∑ h, T h x := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h ↦ by
    change T g (T h x) = T (g + h) x
    rw [hT, ContinuousLinearMap.comp_apply]

/-- **The criticality of a descended functional lifts along a finite cover** (the linear core of
the lift of the criticality to a cover): let a finite additive group `H` act on `X'` by `T` and on
`Y'` by `T'`, let `G' : X' →L Y'` be equivariant and `φ' : X' →L ℝ` invariant, let every
`T`-invariant vector be `J x`, with `G' ∘ J = J_D ∘ G` for an injective `J_D` and `φ' ∘ J = c φ`.
If `φ` vanishes on `ker G`, then `φ'` vanishes on `ker G'`: for `x' ∈ ker G'` the average
`∑ h, T h x'` is invariant, hence `J x` with `x ∈ ker G`, and `φ'` takes on it the value
`#H φ' x' = c φ x = 0`. -/
theorem ContinuousLinearMap.apply_eq_zero_of_sum_of_apply_eq_zero {H X Y X' Y' : Type*}
    [AddGroup H] [Finite H] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] (T : H → X' →L[ℝ] X') (hT : ∀ g h, T (g + h) = (T g).comp (T h))
    (T' : H → Y' →L[ℝ] Y') {G : X →L[ℝ] Y} {G' : X' →L[ℝ] Y'}
    (hG : ∀ h, G'.comp (T h) = (T' h).comp G') (J : X →L[ℝ] X') (JD : Y →L[ℝ] Y')
    (hJD : Function.Injective JD) (hGJ : G'.comp J = JD.comp G)
    (hfix : ∀ x', (∀ h, T h x' = x') → ∃ x, J x = x') {φ : X →L[ℝ] ℝ} {φ' : X' →L[ℝ] ℝ}
    (hφ : ∀ h, φ'.comp (T h) = φ') (c : ℝ) (hφJ : φ'.comp J = c • φ)
    (hcrit : ∀ x, G x = 0 → φ x = 0) (x' : X') (hx' : G' x' = 0) : φ' x' = 0 := by
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨x, hx⟩ := hfix (∑ h, T h x') fun g ↦
    ContinuousLinearMap.apply_sum_apply_of_add T hT g x'
  have hGa : G' (∑ h, T h x') = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [← ContinuousLinearMap.comp_apply, hG, ContinuousLinearMap.comp_apply, hx', map_zero]
  have hGx : G x = 0 := hJD (by
    rw [map_zero, ← ContinuousLinearMap.comp_apply, ← hGJ, ContinuousLinearMap.comp_apply, hx,
      hGa])
  have h1 : φ' (∑ h, T h x') = (Fintype.card H : ℝ) * φ' x' := by
    rw [map_sum]
    simp only [← ContinuousLinearMap.comp_apply, hφ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have h2 : φ' (∑ h, T h x') = 0 := by
    rw [← hx, ← ContinuousLinearMap.comp_apply, hφJ]
    change c * φ x = 0
    rw [hcrit x hGx, mul_zero]
  have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_eq_zero.1 (h1.symm.trans h2)).resolve_left hcard

/-- **The surjectivity of an equivariant derivative descends along a finite cover**: in the
setting of `ContinuousLinearMap.apply_eq_zero_of_sum_of_apply_eq_zero`, if `G'` is onto and `T'`
fixes the image of `J_D`, then `G` is onto: for `y`, a preimage `x'` of `J_D y` has the invariant
average `∑ h, T h x' = J x`, and `J_D (G x) = G' (J x) = #H • J_D y`. -/
theorem ContinuousLinearMap.surjective_of_sum {H X Y X' Y' : Type*} [AddGroup H] [Finite H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (T : H → X' →L[ℝ] X') (hT : ∀ g h, T (g + h) = (T g).comp (T h)) (T' : H → Y' →L[ℝ] Y')
    {G : X →L[ℝ] Y} {G' : X' →L[ℝ] Y'} (hG : ∀ h, G'.comp (T h) = (T' h).comp G')
    (J : X →L[ℝ] X') (JD : Y →L[ℝ] Y') (hJD : Function.Injective JD)
    (hGJ : G'.comp J = JD.comp G) (hfix : ∀ x', (∀ h, T h x' = x') → ∃ x, J x = x')
    (hT'JD : ∀ h, (T' h).comp JD = JD) (hG' : Function.Surjective G') :
    Function.Surjective G := by
  let _ : Fintype H := Fintype.ofFinite H
  intro y
  obtain ⟨x', hx'⟩ := hG' (JD y)
  obtain ⟨x, hx⟩ := hfix (∑ h, T h x') fun g ↦
    ContinuousLinearMap.apply_sum_apply_of_add T hT g x'
  have hGa : G' (∑ h, T h x') = (Fintype.card H : ℝ) • JD y := by
    rw [map_sum]
    have e : ∀ h, G' (T h x') = JD y := fun h ↦ by
      rw [← ContinuousLinearMap.comp_apply, hG, ContinuousLinearMap.comp_apply, hx',
        ← ContinuousLinearMap.comp_apply, hT'JD]
    simp only [e, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hGx : G x = (Fintype.card H : ℝ) • y := hJD (by
    rw [map_smul, ← ContinuousLinearMap.comp_apply, ← hGJ, ContinuousLinearMap.comp_apply, hx,
      hGa])
  have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card H : ℝ)⁻¹ • x, ?_⟩
  rw [map_smul, hGx, smul_smul, inv_mul_cancel₀ hcard, one_smul]

end

/-! ### Axiom guards -/

/-- info:
'HasStrictFDerivAt.exists_hasDerivAt_eventually_eq_of_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasStrictFDerivAt.exists_hasDerivAt_eventually_eq_of_apply_eq_zero

/-- info:
'ContinuousLinearMap.apply_sum_apply_of_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.apply_sum_apply_of_add

/-- info:
'ContinuousLinearMap.apply_eq_zero_of_sum_of_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.apply_eq_zero_of_sum_of_apply_eq_zero

/-- info:
'ContinuousLinearMap.surjective_of_sum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.surjective_of_sum
