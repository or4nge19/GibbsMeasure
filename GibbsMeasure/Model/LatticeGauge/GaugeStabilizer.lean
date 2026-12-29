/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen

/-!
# A gauge function fixing a field is determined by one value

On the torus `(ℤ/n)^ι`, a gauge function `u` with `u · U = U` for a field `U` with values in a group
and `u x₀ = 1` at one site is `1` everywhere (`eq_one_of_gaugeTransform_eq_self`): the action of the
gauge functions equal to `1` at one site is free. The edge equation
`u(x) U(x, μ) u(x + e_μ)⁻¹ = U(x, μ)` gives `u(x) = 1 ↔ u(x + e_μ) = 1`, and the unit steps connect
the torus (`Multiscale.torus_connected`), including the torus of one site.

On a group `D` of translations of the torus (the deck group of a cover of the torus), the gauge
functions that relate the translates of a field to the field form a cocycle, and one gauge
function trivialises it:

* `gaugeTransform_comp_add`: a translated gauge transform is the gauge transform of the
  translates;
* `gaugeTransform_cocycle`: if the translate of `W` by every `d ∈ D` is `g d · W`, with `g d = 1`
  on a `D`-stable set containing a site, then `g (d + e) x = g e (x + d) g d x`;
* `exists_gaugeTransform_comp_add_eq`: for a choice `s` of one site in every orbit of `D`, the
  gauge function `v x = (g (x - s x) (s x))⁻¹` is `1` on that set and `v · W` is invariant under
  every translation of `D`.
-/

@[expose] public section

namespace LatticeGauge

section Free

variable {ι : Type*} [LinearOrder ι] [Finite ι]

/-- **A gauge function fixing a field is determined by one value** (the freeness of the action of
the gauge functions equal to `1` at one site): on the torus `(ℤ/n)^ι`, if `u · U = U` for a field
`U` with values in a group and `u x₀ = 1` at one site, then `u = 1` everywhere. The edge equation
`u(x) U(x, μ) u(x + e_μ)⁻¹ = U(x, μ)` gives `u(x) = 1 ↔ u(x + e_μ) = 1`, and the unit steps connect
the torus (`Multiscale.torus_connected`), the one-site torus included. -/
theorem eq_one_of_gaugeTransform_eq_self {G : Type*} [Group G] {n : ℕ}
    {u : (ι → ZMod n) → G} {U : LatticeLink (ι → ZMod n) ι → G}
    (hu : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U = U)
    {x₀ : ι → ZMod n} (h₀ : u x₀ = 1) (x : ι → ZMod n) : u x = 1 := by
  have step (y : ι → ZMod n) (μ : ι) : u y = 1 ↔ u (y + Pi.single μ 1) = 1 := by
    have h := congrFun hu ⟨y, μ⟩
    simp only [gaugeTransform, LatticeLink.target_mk] at h
    constructor
    · intro hy
      rw [hy, one_mul] at h
      exact inv_eq_one.1 (mul_left_cancel (h.trans (mul_one _).symm))
    · intro hy
      rw [hy, inv_one, mul_one] at h
      exact mul_right_cancel (h.trans (one_mul _).symm)
  obtain ⟨w⟩ := (Multiscale.torus_connected (ι := ι) (n := n)).preconnected x₀ x
  revert h₀
  induction w with
  | nil => exact id
  | @cons a b c hadj p ih =>
    intro ha
    rw [SimpleGraph.addCayley_adj_iff_neg_add_mem] at hadj
    obtain ⟨-, hs⟩ := hadj
    simp only [Set.mem_union, Set.mem_range, Set.mem_neg] at hs
    refine ih ?_
    rcases hs with ⟨μ, hμ⟩ | ⟨μ, hμ⟩
    · have hb : b = a + Pi.single μ 1 := by
        rw [hμ]
        abel
      rw [hb]
      exact (step a μ).1 ha
    · have hab : a = b + Pi.single μ 1 := by
        rw [hμ]
        abel
      rw [hab] at ha
      exact (step b μ).2 ha

end Free

section Deck

variable {ι : Type*} [LinearOrder ι] [Finite ι]

omit [Finite ι] in
/-- **A translated gauge transform is the gauge transform of the translates**: translating the
gauge transform `u · U` of a field on `(ℤ/n)^ι` by `d` is transforming the translated field by
the translated gauge function. -/
theorem gaugeTransform_comp_add {G : Type*} [Group G] {n : ℕ} (u : (ι → ZMod n) → G)
    (U : LatticeLink (ι → ZMod n) ι → G) (d : ι → ZMod n) :
    (fun l : LatticeLink (ι → ZMod n) ι ↦ gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u U ⟨l.site + d, l.dir⟩) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (fun x ↦ u (x + d))
        (fun l ↦ U ⟨l.site + d, l.dir⟩) := by
  funext l
  simp only [gaugeTransform_apply, LatticeLink.target]
  rw [add_right_comm]

/-- **The gauges of the deck translates form a cocycle** (the ordered cocycle of a free action):
let `D` be a group of translations of `(ℤ/n)^ι`, `R` a set of sites stable under `D` containing a
site `x₀`, and let every translate of the field `W` by `d ∈ D` be the gauge transform of `W` by a
gauge function `g d` equal to `1` on `R`. Then `g (d + e) x = g e (x + d) * g d x`: both
`g (d + e)` and `x ↦ g e (x + d) * g d x` transform `W` into its translate by `d + e`, and the
gauge functions equal to `1` at `x₀` act freely (`eq_one_of_gaugeTransform_eq_self`). -/
theorem gaugeTransform_cocycle {G : Type*} [Group G] {n : ℕ}
    {W : LatticeLink (ι → ZMod n) ι → G} {D : AddSubgroup (ι → ZMod n)} {R : Set (ι → ZMod n)}
    {x₀ : ι → ZMod n} (hx₀ : x₀ ∈ R) (hR : ∀ d ∈ D, ∀ x ∈ R, x + d ∈ R)
    {g : (ι → ZMod n) → (ι → ZMod n) → G} (hg1 : ∀ d ∈ D, ∀ x ∈ R, g d x = 1)
    (hg : ∀ d ∈ D, (fun l : LatticeLink (ι → ZMod n) ι ↦ W ⟨l.site + d, l.dir⟩) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g d) W)
    {d e : ι → ZMod n} (hd : d ∈ D) (he : e ∈ D) (x : ι → ZMod n) :
    g (d + e) x = g e (x + d) * g d x := by
  set v : (ι → ZMod n) → G := fun y ↦ g e (y + d) * g d y with hv
  have key : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g (d + e)) W =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W := by
    funext l
    have h1 := congrFun (hg (d + e) (D.add_mem hd he)) l
    have h2 := congrFun (hg e he) ⟨l.site + d, l.dir⟩
    have h3 := congrFun (hg d hd) l
    simp only [gaugeTransform_apply, LatticeLink.target] at h1 h2 h3
    simp only [gaugeTransform_apply, LatticeLink.target, hv]
    rw [← h1, show l.site + (d + e) = l.site + d + e from (add_assoc _ _ _).symm, h2, h3,
      show l.site + d + Pi.single l.dir 1 = l.site + Pi.single l.dir 1 + d by abel]
    group
  have hfix : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (v⁻¹ * g (d + e)) W = W := by
    rw [gaugeTransform_mul, key, gaugeTransform_inv_gaugeTransform]
  have h0 : (v⁻¹ * g (d + e)) x₀ = 1 := by
    simp only [Pi.mul_apply, Pi.inv_apply, hv, hg1 e he _ (hR d hd x₀ hx₀), hg1 d hd x₀ hx₀,
      hg1 (d + e) (D.add_mem hd he) x₀ hx₀, mul_one, inv_one]
  have h := eq_one_of_gaugeTransform_eq_self hfix h0 x
  simp only [Pi.mul_apply, Pi.inv_apply] at h
  exact (inv_mul_eq_one.1 h).symm

/-- **A gauge making the field periodic** (the trivialisation of the cocycle): under the
hypotheses of `gaugeTransform_cocycle`, for a choice `s` of one site in every orbit of `D`
(`x - s x ∈ D`, `s (x + d) = s x`), the gauge function `v x = (g (x - s x) (s x))⁻¹` is `1` on `R`
and its transform `v · W` is invariant under every translation of `D`:
`v (x + d) = v x (g d x)⁻¹` by the cocycle. -/
theorem exists_gaugeTransform_comp_add_eq {G : Type*} [Group G] {n : ℕ}
    {W : LatticeLink (ι → ZMod n) ι → G} {D : AddSubgroup (ι → ZMod n)} {R : Set (ι → ZMod n)}
    {x₀ : ι → ZMod n} (hx₀ : x₀ ∈ R) (hR : ∀ d ∈ D, ∀ x ∈ R, x + d ∈ R)
    {g : (ι → ZMod n) → (ι → ZMod n) → G} (hg1 : ∀ d ∈ D, ∀ x ∈ R, g d x = 1)
    (hg : ∀ d ∈ D, (fun l : LatticeLink (ι → ZMod n) ι ↦ W ⟨l.site + d, l.dir⟩) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g d) W)
    (s : (ι → ZMod n) → ι → ZMod n) (hs : ∀ x, x - s x ∈ D)
    (hss : ∀ x, ∀ d ∈ D, s (x + d) = s x) :
    ∃ v : (ι → ZMod n) → G, (∀ x ∈ R, v x = 1) ∧ ∀ d ∈ D,
      (fun l : LatticeLink (ι → ZMod n) ι ↦ gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v W ⟨l.site + d, l.dir⟩) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W := by
  refine ⟨fun x ↦ (g (x - s x) (s x))⁻¹, fun x hx ↦ ?_, fun d hd ↦ ?_⟩
  · have hsx : s x ∈ R := by
      have h := hR (-(x - s x)) (D.neg_mem (hs x)) x hx
      have e : x + -(x - s x) = s x := by abel
      rwa [e] at h
    simp only [hg1 _ (hs x) _ hsx, inv_one]
  · have hshift : ∀ x, (g (x + d - s (x + d)) (s (x + d)))⁻¹ =
        (g (x - s x) (s x))⁻¹ * (g d x)⁻¹ := fun x ↦ by
      have hc := gaugeTransform_cocycle hx₀ hR hg1 hg (hs x) hd (s x)
      rw [hss x d hd, show x + d - s x = x - s x + d by abel, hc,
        show s x + (x - s x) = x by abel, mul_inv_rev]
    funext l
    have h3 := congrFun (hg d hd) l
    simp only [gaugeTransform_apply, LatticeLink.target] at h3 ⊢
    rw [h3, hshift l.site,
      show l.site + d + Pi.single l.dir 1 = l.site + Pi.single l.dir 1 + d by abel,
      hshift (l.site + Pi.single l.dir 1)]
    group

end Deck

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.eq_one_of_gaugeTransform_eq_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_one_of_gaugeTransform_eq_self

/-- info:
'LatticeGauge.gaugeTransform_comp_add' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaugeTransform_comp_add

/-- info:
'LatticeGauge.gaugeTransform_cocycle' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaugeTransform_cocycle

/-- info:
'LatticeGauge.exists_gaugeTransform_comp_add_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_gaugeTransform_comp_add_eq

end LatticeGauge
