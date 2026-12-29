/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerCoverNaturality
public import GibbsMeasure.Model.LatticeGauge.GaugeStabilizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalCover

/-!
# Descent of the variational conclusion along a finite cover of the torus

For `m ∣ n` let `π : (ℤ/n)^ι → (ℤ/m)^ι` be the reduction; its kernel (the deck group) acts on the
fields of the cover by translation. `exists_minimal_critical_unique_of_cover` proves, for fields
with values in any group, that the conclusion "a minimal configuration exists in the class `R e₁`
with the data `V`; it is critical in every window `R e`; every critical configuration of a window is
its transform by a gauge transformation equal to `1` on the set `B`" descends from the cover (with a
deck-invariant set `B'` containing a lift of every point of `B`) to the base, given the naturality
of the action, the data and the classes under the pull-back, their invariance under the deck
translations and under the gauge transformations equal to `1` on `B'`, and the criticality lift
(`isCriticalConfiguration_of_cover` reduces it to chart data). The proof: the deck translates `T_d
W` of the cover minimum are critical, hence `T_d W = g_d • W` with `g_d = 1` on `B'`; the gauges
`g_d` form a cocycle (`gaugeTransform_cocycle`), trivialised by a gauge `v = 1` on `B'`
(`exists_gaugeTransform_comp_add_eq`); `v • W` is deck invariant, hence the pull-back of a field `U`
(`exists_comp_torusReduce_eq_of_add`), which is minimal (the action of a pull-back is `c` times the
action) and critical (`IsCriticalConfiguration.of_comp`); a critical configuration lifts to `J U' =
w • W`, and `w v⁻¹` is deck invariant by the freeness of the gauge transformations equal to `1` at a
point (`eq_one_of_gaugeTransform_eq_self`), so it descends (`exists_eq_comp_torusReduce_of_add`).

This is the descent step of CMP 102 (1985) 277, Theorem 1, from tori of large side to tori of every
side. `LargeField.exists_minimal_critical_unique_of_torusReduce` is its instance at the objects of
that theorem (the mixed data, the regularity class of Bałaban's `D⋆ ∂U`, the action on the torus
and the finest lifts of the retained sites), for a domain sequence whose first domain is the
torus; it is a reduction whose two premises are the conclusion on the cover and the criticality
lift. The other hypotheses are proved: the action, the data and the class under the pull-back
(`LargeField.domainWilsonAction_univ_comp_torusReduce`,
`LargeField.mixedData_comp_torusReduce_eq_pullbackMixedField`,
`LargeField.mem_preimage_domainRegularSet_comp_torusReduce_iff`), under the deck translations
(`LargeField.domainWilsonAction_univ_comp_add`,
`LargeField.mixedData_comp_add_eq_of_torusReduce_eq_zero`,
`LargeField.comp_add_mem_preimage_domainRegularSet_of_torusReduce_eq_zero`), the finest lifts
(`exists_mem_levelSites_towerLift_eq_add`, `exists_mem_levelSites_filter_torusReduce_towerLift_eq`)
and the matrix coordinates of curves (`differentiableAt_coe_specialUnitary_comp`,
`differentiableAt_coe_gaugeTransform`).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

open Abelian

section CoverDescent

variable {ι : Type*} [Finite ι] [LinearOrder ι]

omit [Finite ι] [LinearOrder ι] in
/-- **A function of the sites of a cover invariant under the kernel of the reduction is a
pull-back** (the site form of `exists_comp_torusReduce_eq_of_add`): for `m ∣ n`, a function `v` on
`(ℤ/n)^ι` with `v (x + d) = v x` for every `d` in the kernel of the reduction is `u ∘ π` (its
values at one lift of every site). -/
theorem exists_eq_comp_torusReduce_of_add {X : Type*} {m n : ℕ} [NeZero m] (h : m ∣ n)
    (v : (ι → ZMod n) → X) (hv : ∀ d, torusReduce ι h d = 0 → ∀ x, v (x + d) = v x) :
    ∃ u : (ι → ZMod m) → X, v = fun x ↦ u (torusReduce ι h x) := by
  choose lift hlift using fun y ↦ Multiscale.exists_torusReduce_eq (ι := ι) h y
  refine ⟨fun y ↦ v (lift y), funext fun x ↦ ?_⟩
  have hd : torusReduce ι h (lift (torusReduce ι h x) - x) = 0 := by
    rw [map_sub, hlift, sub_self]
  have e := hv _ hd x
  rw [show x + (lift (torusReduce ι h x) - x) = lift (torusReduce ι h x) by abel] at e
  exact e.symm

omit [Finite ι] in
/-- **Gauge transformations commute with the pull-back along the reduction**: for `m ∣ n`, the
pull-back of `u • U` is the transform of the pull-back of `U` by the pull-back of `u`. -/
theorem gaugeTransform_comp_torusReduce {G : Type*} [Group G] {m n : ℕ} (h : m ∣ n)
    (u : (ι → ZMod m) → G) (U : LatticeLink (ι → ZMod m) ι → G) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ u (torusReduce ι h x)) (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) =
      fun l ↦ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
        ⟨torusReduce ι h l.site, l.dir⟩ := by
  funext l
  simp only [gaugeTransform_apply, LatticeLink.target, map_add, torusReduce_single]

/-- If every deck translation preserves the rooted orbit, a single rooted gauge
makes the field a pullback. The choice of representatives uses no variational
assumption on the field. -/
theorem exists_gaugeTransform_comp_torusReduce_of_add
    {G : Type*} [Group G] {m p : ℕ} [NeZero m] (h : m ∣ p)
    {R : Set (ι → ZMod p)} (hr : R.Nonempty)
    (hs : ∀ d, torusReduce ι h d = 0 → ∀ x ∈ R, x + d ∈ R)
    {W : LatticeLink (ι → ZMod p) ι → G}
    (hw : ∀ d, torusReduce ι h d = 0 → ∃ g : (ι → ZMod p) → G, (∀ x ∈ R, g x = 1) ∧
      (fun l : LatticeLink (ι → ZMod p) ι ↦ W ⟨l.site + d, l.dir⟩) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g W) :
    ∃ U : LatticeLink (ι → ZMod m) ι → G, ∃ u : (ι → ZMod p) → G, (∀ x ∈ R, u x = 1) ∧
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W =
        fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩ := by
  obtain ⟨x₀, hx⟩ := hr
  have H (d) : ∃ g : (ι → ZMod p) → G, torusReduce ι h d = 0 →
      (∀ x ∈ R, g x = 1) ∧
      (fun l : LatticeLink (ι → ZMod p) ι ↦ W ⟨l.site + d, l.dir⟩) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g W := by
    by_cases hd : torusReduce ι h d = 0
    · obtain ⟨g, hg⟩ := hw d hd
      exact ⟨g, fun _ ↦ hg⟩
    exact ⟨1, fun h ↦ (hd h).elim⟩
  choose g hg using H
  choose lift hlift using fun y ↦ Multiscale.exists_torusReduce_eq (ι := ι) h y
  obtain ⟨v, hv, he⟩ := exists_gaugeTransform_comp_add_eq (D := (torusReduce ι h).ker)
    (W := W) (g := g)
    hx (fun d hd ↦ hs d hd) (fun d hd ↦ (hg d hd).1) (fun d hd ↦ (hg d hd).2)
    (fun x ↦ lift (torusReduce ι h x))
    (fun x ↦ by
      change torusReduce ι h (x - lift (torusReduce ι h x)) = 0
      rw [map_sub, hlift, sub_self])
    (fun x d hd ↦ by
      change torusReduce ι h d = 0 at hd
      simp only [map_add, hd, add_zero])
  obtain ⟨U, hU⟩ := exists_comp_torusReduce_eq_of_add h
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W)
    fun d hd l ↦ congrFun (he d hd) l
  exact ⟨U, v, hv, hU⟩

/-- **Descent of the variational conclusion along a finite cover of the torus** (abstract form,
for fields with values in a group `G`): let `h : m ∣ n`, `π` the reduction and `J U = U ∘ π` the
pull-back of fields. Downstairs: an action `S`, data `M` with the value `V`, classes `R e`, and
the set `B` of sites (the retained lifts); on the cover: `S'`, `M'`, `V'`, `R' e`, `B'`. Assume
* every point of `B` has a lift in `B'`, and `B'` is invariant under the kernel of `π` (the deck
  translations) and not empty;
* `S' ∘ J = c S` with `c > 0`, `J U` has the data `V'` iff `U` has the data `V`, `J U ∈ R' e` iff
  `U ∈ R e`, and `J` keeps differentiable coordinates;
* the deck translations keep `S'`, the fibre of `V'`, the classes and differentiable coordinates;
  the gauge transformations equal to `1` on `B'` keep `S'` and `M'`, every gauge transformation
  keeps the classes, and all keep differentiable coordinates;
* the conclusion on the cover: a minimal configuration `W` in `R' e₁` with the data `V'`, critical
  in every window `R' e` (`Win e`), and every critical configuration of a window is a transform
  of `W` by a gauge transformation equal to `1` on `B'`;
* the criticality lift: the pull-back of a critical configuration of a window is critical.
Then the same conclusion holds downstairs, with `B`. Proof: the deck translates of `W` are
critical, hence `T_d W = g_d • W` with `g_d = 1` on `B'`; the `g_d` form a cocycle
(`gaugeTransform_cocycle`) trivialised by a gauge `v = 1` on `B'`
(`exists_gaugeTransform_comp_add_eq`); `v • W` is deck invariant, so `v • W = J U*`
(`exists_comp_torusReduce_eq_of_add`); `U*` is minimal (division by `c`) and critical
(`IsCriticalConfiguration.of_comp`); a critical `U'` lifts, `J U' = w • W`, and `w v⁻¹` is deck
invariant by freeness (`eq_one_of_gaugeTransform_eq_self`), so it descends to a gauge equal to `1`
on `B`. -/
theorem exists_minimal_critical_unique_of_cover {G E E' D D' : Type*} [Group G]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] {m n : ℕ} [NeZero m] (h : m ∣ n)
    {j : (LatticeLink (ι → ZMod m) ι → G) → E} {S : (LatticeLink (ι → ZMod m) ι → G) → ℝ}
    {M : (LatticeLink (ι → ZMod m) ι → G) → D} {R : ℝ → Set (LatticeLink (ι → ZMod m) ι → G)}
    {V : D} {B : Set (ι → ZMod m)} {j' : (LatticeLink (ι → ZMod n) ι → G) → E'}
    {S' : (LatticeLink (ι → ZMod n) ι → G) → ℝ} {M' : (LatticeLink (ι → ZMod n) ι → G) → D'}
    {R' : ℝ → Set (LatticeLink (ι → ZMod n) ι → G)} {V' : D'} {B' : Set (ι → ZMod n)}
    {Win : ℝ → Prop} {e₁ : ℝ}
    (hBB' : ∀ y ∈ B, ∃ x ∈ B', torusReduce ι h x = y)
    (hB'd : ∀ d, torusReduce ι h d = 0 → ∀ x ∈ B', x + d ∈ B') {x₀ : ι → ZMod n} (hx₀ : x₀ ∈ B')
    {c : ℝ} (hc : 0 < c)
    (hSJ : ∀ U, S' (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) = c * S U)
    (hMJ : ∀ U, M' (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) = V' ↔ M U = V)
    (hRJ : ∀ e U, (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) ∈ R' e ↔ U ∈ R e)
    (hjJ : ∀ γ : ℝ → LatticeLink (ι → ZMod m) ι → G, DifferentiableAt ℝ (fun t ↦ j (γ t)) 0 →
      DifferentiableAt ℝ (fun t ↦ j' (fun l ↦ γ t ⟨torusReduce ι h l.site, l.dir⟩)) 0)
    (hSd : ∀ d W, torusReduce ι h d = 0 → S' (fun l ↦ W ⟨l.site + d, l.dir⟩) = S' W)
    (hMd : ∀ d W, torusReduce ι h d = 0 → M' W = V' → M' (fun l ↦ W ⟨l.site + d, l.dir⟩) = V')
    (hRd : ∀ d e W, torusReduce ι h d = 0 → W ∈ R' e → (fun l ↦ W ⟨l.site + d, l.dir⟩) ∈ R' e)
    (hjd : ∀ d, ∀ γ : ℝ → LatticeLink (ι → ZMod n) ι → G,
      DifferentiableAt ℝ (fun t ↦ j' (γ t)) 0 →
      DifferentiableAt ℝ (fun t ↦ j' (fun l ↦ γ t ⟨l.site + d, l.dir⟩)) 0)
    (hSg : ∀ (u : (ι → ZMod n) → G) W, (∀ x ∈ B', u x = 1) →
      S' (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) = S' W)
    (hMg : ∀ (u : (ι → ZMod n) → G) W, (∀ x ∈ B', u x = 1) →
      M' (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) = M' W)
    (hRg : ∀ (u : (ι → ZMod n) → G) e W, W ∈ R' e →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W ∈ R' e)
    (hjg : ∀ (u : (ι → ZMod n) → G) (γ : ℝ → LatticeLink (ι → ZMod n) ι → G),
      DifferentiableAt ℝ (fun t ↦ j' (γ t)) 0 → DifferentiableAt ℝ
        (fun t ↦ j' (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (γ t))) 0)
    (hcov : ∃ W, IsMinimalConfiguration S' M' (R' e₁) V' W ∧ ∀ e, Win e →
      IsCriticalConfiguration j' S' M' (R' e) V' W ∧
      ∀ W', IsCriticalConfiguration j' S' M' (R' e) V' W' →
        ∃ u : (ι → ZMod n) → G, (∀ x ∈ B', u x = 1) ∧
          W' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
    {e₀ : ℝ} (he₀ : Win e₀)
    (hlift : ∀ e, Win e → ∀ U', IsCriticalConfiguration j S M (R e) V U' →
      IsCriticalConfiguration j' S' M' (R' e) V' (fun l ↦ U' ⟨torusReduce ι h l.site, l.dir⟩)) :
    ∃ U, IsMinimalConfiguration S M (R e₁) V U ∧ ∀ e, Win e →
      IsCriticalConfiguration j S M (R e) V U ∧ ∀ U', IsCriticalConfiguration j S M (R e) V U' →
        ∃ u : (ι → ZMod m) → G, (∀ y ∈ B, u y = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  obtain ⟨W, hWmin, hWcrit⟩ := hcov
  -- a gauge transform by a gauge equal to `1` on `B'` of a critical configuration is critical
  have hgcrit : ∀ e (u : (ι → ZMod n) → G) W'', (∀ x ∈ B', u x = 1) →
      IsCriticalConfiguration j' S' M' (R' e) V' W'' → IsCriticalConfiguration j' S' M' (R' e) V'
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W'') := by
    intro e u W'' hu hW''
    have hu' : ∀ x ∈ B', u⁻¹ x = 1 := fun x hx ↦ by rw [Pi.inv_apply, hu x hx, inv_one]
    refine IsCriticalConfiguration.of_comp (j := j') (S := S') (M := M') (R := R' e) (V := V')
      (j' := j') (S' := S') (M' := M')
      (R' := R' e) (V' := V')
      (F := gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u⁻¹) (c := 1) ?_ (hRg u e W'' hW''.1)
      (by rw [hMg u W'' hu]; exact hW''.2.1) one_ne_zero (fun W₁ ↦ by rw [hSg _ W₁ hu', one_mul])
      (fun W₁ hW₁ hMW₁ ↦ ⟨hRg _ e W₁ hW₁, by rw [hMg _ W₁ hu', hMW₁]⟩) (fun γ hγ ↦ hjg _ γ hγ)
    rw [gaugeTransform_inv_gaugeTransform]
    exact hW''
  -- the deck translates of `W` are critical in the window `e₀`
  have hTcrit : ∀ d, torusReduce ι h d = 0 →
      IsCriticalConfiguration j' S' M' (R' e₀) V' (fun l ↦ W ⟨l.site + d, l.dir⟩) := by
    intro d hd
    have hW := (hWcrit e₀ he₀).1
    have hnd : torusReduce ι h (-d) = 0 := by rw [map_neg, hd, neg_zero]
    have hback : (fun l : LatticeLink (ι → ZMod n) ι ↦
        (fun l' : LatticeLink (ι → ZMod n) ι ↦ W ⟨l'.site + d, l'.dir⟩) ⟨l.site + -d, l.dir⟩) = W :=
      funext fun l ↦ by simp only [neg_add_cancel_right]
    refine IsCriticalConfiguration.of_comp (j := j') (S := S') (M := M') (R := R' e₀) (V := V')
      (j' := j') (S' := S') (M' := M')
      (R' := R' e₀) (V' := V')
      (F := fun (W₁ : LatticeLink (ι → ZMod n) ι → G) (l : LatticeLink (ι → ZMod n) ι) ↦
        W₁ ⟨l.site + -d, l.dir⟩) (c := 1) ?_
      (hRd d e₀ W hd hW.1) (hMd d W hd hW.2.1) one_ne_zero
      (fun W₁ ↦ by rw [hSd (-d) W₁ hnd, one_mul])
      (fun W₁ hW₁ hMW₁ ↦ ⟨hRd (-d) e₀ W₁ hnd hW₁, hMd (-d) W₁ hnd hMW₁⟩)
      (fun γ hγ ↦ hjd (-d) γ hγ)
    rw [hback]
    exact hW
  obtain ⟨U, v, hv1, hU⟩ := exists_gaugeTransform_comp_torusReduce_of_add h
    (W := W) ⟨x₀, hx₀⟩ hB'd fun d hd ↦ (hWcrit e₀ he₀).2 _ (hTcrit d hd)
  have hSU : c * S U = S' W := by rw [← hSJ, ← hU, hSg v W hv1]
  have hMU : M U = V := (hMJ U).1 (by rw [← hU, hMg v W hv1]; exact hWmin.2.1)
  have hRU : ∀ e, W ∈ R' e → U ∈ R e := fun e hWe ↦ (hRJ e U).1 (by rw [← hU]; exact hRg v e W hWe)
  -- the pulled-back configuration is critical
  have hJcrit : ∀ e, Win e → IsCriticalConfiguration j S M (R e) V U := by
    intro e he
    refine IsCriticalConfiguration.of_comp (j := j) (S := S) (M := M) (R := R e) (V := V)
      (j' := j') (S' := S') (M' := M') (R' := R' e) (V' := V')
      (F := fun (U₁ : LatticeLink (ι → ZMod m) ι → G) (l : LatticeLink (ι → ZMod n) ι) ↦
        U₁ ⟨torusReduce ι h l.site, l.dir⟩) (c := c) ?_ (hRU e (hWcrit e he).1.1) hMU hc.ne' hSJ
      (fun U₁ hU₁ hMU₁ ↦ ⟨(hRJ e U₁).2 hU₁, (hMJ U₁).2 hMU₁⟩) hjJ
    rw [← hU]
    exact hgcrit e v W hv1 (hWcrit e he).1
  refine ⟨U, ⟨hRU e₁ hWmin.1, hMU, fun U₁ hU₁ hMU₁ ↦ ?_⟩, fun e he ↦ ⟨hJcrit e he, fun U' hU' ↦ ?_⟩⟩
  · have h1 := hWmin.2.2 _ ((hRJ e₁ U₁).2 hU₁) ((hMJ U₁).2 hMU₁)
    rw [hSJ, ← hSU] at h1
    exact le_of_mul_le_mul_left h1 hc
  · obtain ⟨w, hw1, hw⟩ := (hWcrit e he).2 _ (hlift e he U' hU')
    -- `J U' = u' • J U` with `u' = w v⁻¹`
    have hJ' : (fun l ↦ U' ⟨torusReduce ι h l.site, l.dir⟩) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * v⁻¹)
          (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) := by
      rw [← hU, ← gaugeTransform_mul, mul_assoc, inv_mul_cancel, mul_one]
      exact hw
    have hu'1 : ∀ x ∈ B', (w * v⁻¹) x = 1 := fun x hx ↦ by
      rw [Pi.mul_apply, Pi.inv_apply, hw1 x hx, hv1 x hx, inv_one, mul_one]
    -- `w v⁻¹` is deck invariant
    have hdeck : ∀ d, torusReduce ι h d = 0 → ∀ x, (w * v⁻¹) (x + d) = (w * v⁻¹) x := by
      intro d hd
      have hJd : ∀ U₁ : LatticeLink (ι → ZMod m) ι → G,
          (fun l : LatticeLink (ι → ZMod n) ι ↦ U₁ ⟨torusReduce ι h (l.site + d), l.dir⟩) =
            fun l ↦ U₁ ⟨torusReduce ι h l.site, l.dir⟩ := fun U₁ ↦ by
        simp only [map_add, hd, add_zero]
      have h1 := gaugeTransform_comp_add (w * v⁻¹) (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) d
      rw [← hJ', hJd, hJd] at h1
      have hfix : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          ((fun x ↦ (w * v⁻¹) (x + d))⁻¹ * (w * v⁻¹)) (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) =
            fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩ := by
        rw [gaugeTransform_mul, ← hJ', h1, gaugeTransform_inv_gaugeTransform]
      have h0 : ((fun x ↦ (w * v⁻¹) (x + d))⁻¹ * (w * v⁻¹)) x₀ = 1 := by
        rw [Pi.mul_apply, Pi.inv_apply, hu'1 _ (hB'd d hd x₀ hx₀), hu'1 x₀ hx₀, inv_one, one_mul]
      intro x
      have h2 := eq_one_of_gaugeTransform_eq_self hfix h0 x
      rw [Pi.mul_apply, Pi.inv_apply, inv_mul_eq_one] at h2
      exact h2
    obtain ⟨ū, hū⟩ := exists_eq_comp_torusReduce_of_add h (w * v⁻¹) hdeck
    refine ⟨ū, fun y hy ↦ ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hBB' y hy
      have := congrFun hū x
      rw [← this]
      exact hu'1 x hx
    · funext l
      obtain ⟨x, hx⟩ := Multiscale.exists_torusReduce_eq (ι := ι) h l.site
      have h3 := congrFun hJ' ⟨x, l.dir⟩
      rw [hū, gaugeTransform_comp_torusReduce] at h3
      simp only [hx] at h3
      exact h3

/-- **Witness of the hypotheses of `exists_minimal_critical_unique_of_cover`**, all together, at a
non-trivial deck action: the cover `ℤ/4` of `ℤ/2` (one direction), fields with values in
`Multiplicative ℤ`, `B'` the kernel of the reduction and `B = {0}`, constant actions and
coordinates; the data of a configuration of the cover are the proposition "it is a transform of
`W` by a gauge equal to `1` on `B'`", with `W = u₀ • 1` for the gauge `u₀` equal to `ofAdd 1` at
the site `1` and to `1` elsewhere; downstairs the data are those of the pull-back.
Exercises: (iii) non-degeneracy: the cover configuration `W` of the premise is not invariant under
the deck translation by `2` (stated in the same example), so the gauges `g_d` of the deck
translates are not all `1` and the cocycle that `exists_gaugeTransform_comp_add_eq` trivialises
is not trivial. The actions are constant: nothing is claimed about a minimisation. -/
example :
    let π : (Unit → ZMod 4) →+ (Unit → ZMod 2) := torusReduce Unit (by norm_num : (2 : ℕ) ∣ 4)
    let u₀ : (Unit → ZMod 4) → Multiplicative ℤ := fun x ↦
      if x = (fun _ ↦ 1) then Multiplicative.ofAdd 1 else 1
    let W : LatticeLink (Unit → ZMod 4) Unit → Multiplicative ℤ :=
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₀ 1
    let O : (LatticeLink (Unit → ZMod 4) Unit → Multiplicative ℤ) → Prop := fun W'' ↦
      ∃ u : (Unit → ZMod 4) → Multiplicative ℤ, (∀ x, π x = 0 → u x = 1) ∧
        W'' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W
    π (fun _ ↦ 2) = 0 ∧
    (fun l : LatticeLink (Unit → ZMod 4) Unit ↦ W ⟨l.site + fun _ ↦ 2, l.dir⟩) ≠ W ∧
    ∃ U : LatticeLink (Unit → ZMod 2) Unit → Multiplicative ℤ,
      IsMinimalConfiguration (fun _ ↦ (0 : ℝ)) (fun U₁ ↦ O fun l ↦ U₁ ⟨π l.site, l.dir⟩)
        Set.univ True U ∧ ∀ e : ℝ, True →
      IsCriticalConfiguration (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))
        (fun U₁ ↦ O fun l ↦ U₁ ⟨π l.site, l.dir⟩) Set.univ True U ∧
      ∀ U', IsCriticalConfiguration (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))
          (fun U₁ ↦ O fun l ↦ U₁ ⟨π l.site, l.dir⟩) Set.univ True U' →
        ∃ u : (Unit → ZMod 2) → Multiplicative ℤ, (∀ y ∈ ({0} : Set (Unit → ZMod 2)), u y = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  intro π u₀ W O
  have hd2 : π (fun _ ↦ 2) = 0 := by
    funext x
    rw [Abelian.torusReduce_apply, Pi.zero_apply, map_ofNat]
    decide
  -- the orbit data are invariant under the gauges equal to `1` on the kernel
  have hOg : ∀ (u : (Unit → ZMod 4) → Multiplicative ℤ) W'', (∀ x, π x = 0 → u x = 1) →
      (O (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W'') ↔ O W'') := by
    intro u W'' hu
    constructor
    · rintro ⟨u', hu', hW⟩
      refine ⟨u⁻¹ * u', fun x hx ↦ by rw [Pi.mul_apply, Pi.inv_apply, hu x hx, hu' x hx]; rfl, ?_⟩
      rw [gaugeTransform_mul, ← hW, gaugeTransform_inv_gaugeTransform]
    · rintro ⟨u', hu', hW⟩
      refine ⟨u * u', fun x hx ↦ by rw [Pi.mul_apply, hu x hx, hu' x hx, one_mul], ?_⟩
      rw [gaugeTransform_mul, hW]
  -- the deck translates of `W` are transforms of `W` by gauges equal to `1` on the kernel
  have hTW : ∀ d, π d = 0 →
      (fun l : LatticeLink (Unit → ZMod 4) Unit ↦ W ⟨l.site + d, l.dir⟩) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          ((fun x ↦ u₀ (x + d)) * u₀⁻¹) W := by
    intro d _
    rw [gaugeTransform_mul, gaugeTransform_inv_gaugeTransform]
    exact gaugeTransform_comp_add u₀ 1 d
  have hOd : ∀ d W'', π d = 0 → O W'' →
      O (fun l : LatticeLink (Unit → ZMod 4) Unit ↦ W'' ⟨l.site + d, l.dir⟩) := by
    intro d W'' hd ⟨u, hu, hW⟩
    have hdk : ∀ x, π x = 0 → π (x + d) = 0 := fun x hx ↦ by rw [map_add, hx, hd, add_zero]
    refine ⟨(fun x ↦ u (x + d)) * ((fun x ↦ u₀ (x + d)) * u₀⁻¹), fun x hx ↦ ?_, ?_⟩
    · have h0 : u₀ x = 1 := by
        have hx1 : x ≠ fun _ ↦ 1 := fun h ↦ by
          rw [h] at hx
          exact absurd (congrFun hx ()) (by decide)
        simp only [u₀, hx1, ite_false]
      have h1 : u₀ (x + d) = 1 := by
        have hx1 : x + d ≠ fun _ ↦ 1 := fun h ↦ by
          have := hdk x hx
          rw [h] at this
          exact absurd (congrFun this ()) (by decide)
        simp only [u₀, hx1, ite_false]
      simp only [Pi.mul_apply, Pi.inv_apply, hu _ (hdk x hx), h0, h1, inv_one, mul_one]
    · rw [hW]
      exact (gaugeTransform_comp_add u W d).trans (by
        rw [hTW d hd]
        simp only [W, gaugeTransform_mul]
        rfl)
  have hcrit : ∀ W'', O W'' → IsCriticalConfiguration (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) O
      Set.univ True W'' := fun W'' hW'' ↦
    ⟨Set.mem_univ _, eq_true hW'', fun _ _ _ _ ↦ hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  have hOW : O W := ⟨1, fun _ _ ↦ rfl, (gaugeTransform_one LatticeLink.site _ W).symm⟩
  refine ⟨hd2, fun hT ↦ ?_, ?_⟩
  · have h := congrFun hT ⟨fun _ ↦ 0, ()⟩
    have e0 : (fun _ : Unit ↦ (0 : ZMod 4)) + Pi.single () 1 = fun _ ↦ 1 := by
      funext x
      simp
    have e2 : (fun _ : Unit ↦ (0 : ZMod 4)) + (fun _ ↦ 2) = fun _ ↦ 2 := by
      funext x
      simp
    have e3 : (fun _ : Unit ↦ (2 : ZMod 4)) + Pi.single () 1 = fun _ ↦ 3 := by
      funext x
      simp only [Pi.add_apply, Pi.single_apply]
      decide
    have n0 : (fun _ : Unit ↦ (0 : ZMod 4)) ≠ fun _ ↦ 1 := fun h' ↦
      absurd (congrFun h' ()) (by decide)
    have n2 : (fun _ : Unit ↦ (2 : ZMod 4)) ≠ fun _ ↦ 1 := fun h' ↦
      absurd (congrFun h' ()) (by decide)
    have n3 : (fun _ : Unit ↦ (3 : ZMod 4)) ≠ fun _ ↦ 1 := fun h' ↦
      absurd (congrFun h' ()) (by decide)
    simp only [W, u₀, gaugeTransform_apply, LatticeLink.target, e0, e2, e3, n0, n2, n3,
      ite_false, ite_true, Pi.one_apply, mul_one, one_mul, inv_one] at h
    exact absurd h (by decide)
  · exact exists_minimal_critical_unique_of_cover (ι := Unit) (by norm_num : (2 : ℕ) ∣ 4)
      (j := fun _ ↦ (0 : ℝ)) (S := fun _ ↦ 0) (M := fun U₁ ↦ O fun l ↦ U₁ ⟨π l.site, l.dir⟩)
      (R := fun _ ↦ Set.univ) (V := True) (B := {0}) (j' := fun _ ↦ (0 : ℝ))
      (S' := fun _ ↦ 0) (M' := O) (R' := fun _ ↦ Set.univ) (V' := True) (B' := {x | π x = 0})
      (Win := fun _ ↦ True) (e₁ := 0) (e₀ := 0)
      (fun y hy ↦ ⟨0, map_zero π, by rw [hy, map_zero]⟩)
      (fun d hd x hx ↦ by
        change π (x + d) = 0
        rw [map_add, show π x = 0 from hx, hd, add_zero])
      (x₀ := 0) (map_zero π) one_pos (fun _ ↦ by simp) (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ _ ↦ rfl)
      (fun d W'' hd hW'' ↦ eq_true (hOd d W'' hd (of_eq_true hW'')))
      (fun _ _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ differentiableAt_const _)
      (fun _ _ _ ↦ rfl) (fun u W'' hu ↦ propext (hOg u W'' hu)) (fun _ _ _ _ ↦ Set.mem_univ _)
      (fun _ _ _ ↦ differentiableAt_const _)
      ⟨W, ⟨Set.mem_univ _, eq_true hOW, fun _ _ _ ↦ le_rfl⟩, fun _ _ ↦
        ⟨hcrit W hOW, fun W' hW' ↦ of_eq_true hW'.2.1⟩⟩ trivial
      (fun _ _ U' hU' ↦ hcrit _ (of_eq_true hU'.2.1))

end CoverDescent

/-! ### The descent at the objects of the variational theorem -/

section CoordinateCurves

open scoped Matrix.Norms.L2Operator in
/-- **Reindexing the links keeps differentiable matrix coordinates**: if the matrices of a curve
`γ` of `SU(n)`-fields on the links `C` are differentiable at `t`, so are those of the curve
`t ↦ γ t ∘ σ`, for every map `σ : C' → C` of finite sets of links (the pull-back of fields to a
cover of the torus and the translations of fields are such reindexings). -/
theorem differentiableAt_coe_specialUnitary_comp {C C' n : Type*} [Finite C] [Finite C']
    [Fintype n] [DecidableEq n] (σ : C' → C) {γ : ℝ → C → Matrix.specialUnitaryGroup n ℂ}
    {t : ℝ} (hγ : DifferentiableAt ℝ (fun s c ↦ (γ s c : Matrix n n ℂ)) t) :
    DifferentiableAt ℝ (fun s c' ↦ (γ s (σ c') : Matrix n n ℂ)) t := by
  have := Fintype.ofFinite C
  have := Fintype.ofFinite C'
  exact differentiableAt_pi.2 fun c' ↦ differentiableAt_pi.1 hγ (σ c')


open scoped Matrix.Norms.L2Operator in
/-- **Gauge transformations keep differentiable matrix coordinates**: if the matrices of a curve
`γ` of `SU(n)`-fields on the links `C` are differentiable at `t`, so are those of the curve of its
transforms by a fixed gauge transformation `u` (each matrix is multiplied by constant matrices on
the left and on the right). -/
theorem differentiableAt_coe_gaugeTransform {C X n : Type*} [Finite C] [Fintype n]
    [DecidableEq n] (src tgt : C → X) (u : X → Matrix.specialUnitaryGroup n ℂ)
    {γ : ℝ → C → Matrix.specialUnitaryGroup n ℂ} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s c ↦ (γ s c : Matrix n n ℂ)) t) :
    DifferentiableAt ℝ (fun s c ↦
      ((gaugeTransform src tgt u (γ s) c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) t := by
  have := Fintype.ofFinite C
  refine differentiableAt_pi.2 fun c ↦ ?_
  simp only [gaugeTransform_apply, Submonoid.coe_mul]
  exact ((differentiableAt_pi.1 hγ c).const_mul _).mul_const _

end CoordinateCurves

section FinestLiftCover

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P : ℕ} [NeZero P]

/-- **Every finest lift of a site of `Λ_{K-i}` is the reduction of a finest lift of a site of
`Λ_{K-i}` of the pulled-back domains** (the set `𝔅_k` of CMP 102b (4) of the domains is the
image of that of the pulled-back domains): a lift `z'` of the site is a site of `Λ_{K-i}` of the
pulled-back domains (`mem_levelSites_filter_torusReduce_iff`), and the reduction of its finest
lift is the finest lift of `z` (`LargeField.torusReduce_towerLift`). -/
theorem exists_mem_levelSites_filter_torusReduce_towerLift_eq (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hiK : i ≤ K) {z : ι → ZMod (towerSize L N i)}
    (hz : z ∈ levelSites L N K Ω i) :
    ∃ z' ∈ levelSites L P K
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i,
      torusReduce ι (towerSize_dvd_towerSize hNP K) (LargeField.towerLift L P K i z') =
        LargeField.towerLift L N K i z := by
  obtain ⟨z', rfl⟩ := Multiscale.exists_torusReduce_eq (ι := ι) (towerSize_dvd_towerSize hNP i) z
  exact ⟨z', (mem_levelSites_filter_torusReduce_iff hNP hΩ hiK z').2 hz,
    LargeField.torusReduce_towerLift hNP hiK z'⟩

end FinestLiftCover

namespace LargeField

section LeafCover

open Finset

/-- **The action on the torus of a field pulled back along a cover of the tower** is `#ker π`
times its action: `domainWilsonAction_comp_torusReduce` at the whole torus, whose preimage is the
whole torus of the cover. -/
theorem domainWilsonAction_univ_comp_torusReduce {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N K P : ℕ} [NeZero L] [NeZero N] [NeZero P] (hNP : N ∣ P)
    (U : LevelField ι n L N K) :
    domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K)))
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) =
      (#(univ.filter (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · = 0)) : ℝ) *
        domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K))) U := by
  have h1 := domainWilsonAction_comp_torusReduce (n := n) hNP
    (Set.univ : Set (ι → ZMod (towerSize L N K))) U
  rw [Set.preimage_univ, nsmul_eq_mul] at h1
  exact h1

open scoped Matrix.Norms.L2Operator in
/-- **The class of Bałaban's `D⋆ ∂U` on the torus under a cover of the tower**, for
`SU(n)`-fields: the pull-back of `U` lies in the class of the pulled-back domains iff `U` lies in
the class of the domains (`mem_domainRegularSet_plaquetteDivergence_comp_torusReduce_iff` at the
whole torus, whose preimage is the whole torus of the cover). -/
theorem mem_preimage_domainRegularSet_comp_torusReduce_iff {ι n : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K P : ℕ} [NeZero L] [NeZero N] [NeZero P]
    (hNP : N ∣ P) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (e : ℝ)
    (U : LevelField ι n L N K) :
    (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) ∈
        (domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
          Set.univ).preimage toUnitaryLevelField ↔
      U ∈ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        Ω k Set.univ).preimage toUnitaryLevelField := by
  have h1 := mem_domainRegularSet_plaquetteDivergence_comp_torusReduce_iff
    (towerSize_dvd_towerSize hNP K) 1 (L := L) (ε := fun _ ↦ e) (εl := fun _ ↦ e) (Ω := Ω)
    (k := k) (Y := Set.univ) (toUnitaryLevelField U)
  rw [Set.preimage_univ] at h1
  exact h1

open scoped Matrix.Norms.L2Operator in
/-- **The class of the pulled-back domains is invariant under the deck translations**: for
`N ∣ P` and `d` in the kernel of the reduction, the translate by `d` of a field of the class of
Bałaban's `D⋆ ∂U` of the pulled-back domains on the whole torus lies in that class
(`mem_domainRegularSet_comp_add_iff`: the layers of the pulled-back domains are read at the
reduction, `Multiscale.layer_filter_torusReduce`, which `d` does not move). -/
theorem comp_add_mem_preimage_domainRegularSet_of_torusReduce_eq_zero {ι n : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K P : ℕ} [NeZero L] [NeZero N] [NeZero P]
    (hNP : N ∣ P) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (e : ℝ)
    {d : ι → ZMod (towerSize L P K)} (hd : torusReduce ι (towerSize_dvd_towerSize hNP K) d = 0)
    {W : LevelField ι n L P K}
    (hW : W ∈ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
      Set.univ).preimage toUnitaryLevelField) :
    (fun l ↦ W ⟨l.site + d, l.dir⟩) ∈ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
      Set.univ).preimage toUnitaryLevelField := by
  refine (mem_domainRegularSet_comp_add_iff d
    (S := plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
    (fun U l ↦ plaquetteDivergence_comp_add 1 d U l) (L := L) (ε := fun _ ↦ e)
    (εl := fun _ ↦ e)
    (Ω := fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) (k := k)
    (Y := Set.univ) (fun x ↦ ?_) (fun _ ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩)
    (toUnitaryLevelField W)).2 hW
  rw [Multiscale.layer_filter_torusReduce, Multiscale.layer_filter_torusReduce, map_add, hd,
    add_zero]

/-- **The deck translates keep the pulled-back mixed data**, for every element `d` of the kernel
of the reduction (`exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero` writes `d` as the image
of `L^K N Y`; `LargeField.mixedData_comp_add_eq_pullbackMixedField`). -/
theorem mixedData_comp_add_eq_of_torusReduce_eq_zero {ι n : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M P : ℕ} [NeZero L] [NeZero N]
    [NeZero P] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (Φ : MixedField ι n L N K Ω)
    {d : ι → ZMod (towerSize L P K)} (hd : torusReduce ι (towerSize_dvd_towerSize hNP K) d = 0)
    {W : LevelField ι n L P K}
    (hW : mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
      W = pullbackMixedField hNP hΩ Φ) :
    mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
      (fun l ↦ W ⟨l.site + d, l.dir⟩) = pullbackMixedField hNP hΩ Φ := by
  obtain ⟨Y, rfl⟩ := exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero hNP K hd
  exact mixedData_comp_add_eq_pullbackMixedField hNP hΩ Φ Y hW

open scoped Matrix.Norms.L2Operator in
/-- **Descent of the variational conclusion of CMP 102 (1985) 277, Theorem 1, along a finite cover
of the torus, at the objects of that theorem** (reduction of the theorem on the torus over `N` to
the theorem on the torus over `P`, `N ∣ P`; the instance of
`exists_minimal_critical_unique_of_cover`): for a domain sequence `Ω` whose first domain is the
torus, separated by `ϱ ≥ 2 |ι| L` (the leaf's `truncatedDomains Ω k` is such a sequence,
`isDomainSequence_truncatedDomains`), mixed data `Φ` and its pull-back to the preimages of the
domains (`pullbackMixedField`), assume
* the conclusion on the cover: a minimal configuration of the action on the torus with the
  pulled-back data in the class of Bałaban's `D⋆ ∂U` at the threshold `e₁`, critical in the class at
  every threshold `e` of the window `Win`, and every critical configuration of such a class is its
  transform by a gauge transformation equal to `1` at the finest lifts of the sites `Λ_{K-i}` of the
  pulled-back domains;
* the criticality lift: the pull-back of a critical configuration of a window is critical
  (`isCriticalConfiguration_of_cover` reduces it to charts of the data map).
Then the same conclusion holds on the torus over `N`, with the finest lifts of the sites `Λ_{K-i}`
of `Ω`. All other hypotheses of `exists_minimal_critical_unique_of_cover` are proved here: the
action of a pull-back is `#ker π` times the action (`domainWilsonAction_comp_torusReduce`), the data
and the classes are natural (`mixedData_comp_torusReduce_eq_pullbackMixedField`,
`pullbackMixedField_injective`, `mem_domainRegularSet_plaquetteDivergence_comp_torusReduce_iff`),
the deck translations keep the action, the fibre and the classes
(`domainWilsonAction_univ_comp_add`, `mixedData_comp_add_eq_pullbackMixedField`,
`mem_domainRegularSet_comp_add_iff`), the gauge transformations equal to `1` at the finest lifts
keep the action and the data (`domainWilsonAction_gaugeTransform`,
`mixedData_gaugeTransform_eq_of_towerLift_eq_one`) and every gauge transformation keeps the classes
(`gaugeTransform_mem_preimage_domainRegularSet_iff`); the finest lifts of the cover are deck
invariant and cover those of the base (`exists_mem_levelSites_towerLift_eq_add`,
`exists_mem_levelSites_filter_torusReduce_towerLift_eq`), and the matrix coordinates stay
differentiable (`differentiableAt_coe_specialUnitary_comp`, `differentiableAt_coe_gaugeTransform`).
This is a REDUCTION: the conclusion on the cover and the criticality lift are its premises. -/
theorem exists_minimal_critical_unique_of_torusReduce {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N K M P : ℕ} [NeZero L] [NeZero N] [NeZero P]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (k : ℕ) (Φ : MixedField ι n L N K Ω) {Win : ℝ → Prop} {e₁ e₀ : ℝ} (he₀ : Win e₀)
    (hcov : ∃ W : LevelField ι n L P K,
      IsMinimalConfiguration (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
        (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e₁) (fun _ ↦ e₁)
          (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
          Set.univ).preimage toUnitaryLevelField)
        (pullbackMixedField hNP hΩ Φ) W ∧
      ∀ e, Win e →
        IsCriticalConfiguration (fun (W' : LevelField ι n L P K) l ↦ (W' l : Matrix n n ℂ))
          (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
          (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
            (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
            Set.univ).preimage toUnitaryLevelField)
          (pullbackMixedField hNP hΩ Φ) W ∧
        ∀ W' : LevelField ι n L P K,
          IsCriticalConfiguration (fun (W'' : LevelField ι n L P K) l ↦ (W'' l : Matrix n n ℂ))
            (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
            (mixedData
              (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e)
              (fun _ ↦ e)
              (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
              Set.univ).preimage toUnitaryLevelField)
            (pullbackMixedField hNP hΩ Φ) W' →
          ∃ u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L P K
              (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i,
              u (towerLift L P K i z) = 1) ∧
            W' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
    (hlift : ∀ e, Win e → ∀ U' : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ω)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω k Set.univ).preimage toUnitaryLevelField) Φ U' →
      IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
        (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
          Set.univ).preimage toUnitaryLevelField)
        (pullbackMixedField hNP hΩ Φ)
        (fun l ↦ U' ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩)) :
    ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K))))
        (mixedData Ω)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e₁) (fun _ ↦ e₁)
          Ω k Set.univ).preimage toUnitaryLevelField) Φ U ∧
      ∀ e, Win e →
        IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ω)
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
            Ω k Set.univ).preimage toUnitaryLevelField) Φ U ∧
        ∀ U' : LevelField ι n L N K,
          IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
            (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ω)
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e)
              (fun _ ↦ e) Ω k Set.univ).preimage toUnitaryLevelField) Φ U' →
          ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
            U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  have hroot' : univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω 0) = univ := by
    rw [hroot]
    exact filter_true_of_mem fun _ _ ↦ mem_univ _
  obtain ⟨i₀, hi₀, hx₀⟩ := exists_towerIndex_mem_levelSites (hΩ.filter_torusReduce hNP)
    (x := 0) (by simp only [mem_filter, mem_univ, true_and, hroot])
  refine (exists_minimal_critical_unique_of_cover (ι := ι) (G := Matrix.specialUnitaryGroup n ℂ)
    (towerSize_dvd_towerSize hNP K) (j := fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
    (S := domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (M := mixedData Ω)
    (R := fun e ↦ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
      Ω k Set.univ).preimage toUnitaryLevelField) (V := Φ)
    (B := {y | ∃ i ≤ K, ∃ z ∈ levelSites L N K Ω i, towerLift L N K i z = y})
    (j' := fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
    (S' := domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
    (M' := mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
    (R' := fun e ↦ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
      Set.univ).preimage toUnitaryLevelField) (V' := pullbackMixedField hNP hΩ Φ)
    (B' := {x | ∃ i ≤ K, ∃ z ∈ levelSites L P K
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i,
      towerLift L P K i z = x}) (Win := Win) (e₁ := e₁) ?_ ?_
    (x₀ := towerLift L P K i₀ (towerIndex L P K i₀ 0)) ⟨i₀, hi₀, _, hx₀, rfl⟩
    (c := (#(univ.filter (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · = 0)) : ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he₀ hlift).imp fun U hU ↦
      ⟨hU.1, fun e he ↦ ⟨(hU.2 e he).1, fun U' hU' ↦ ((hU.2 e he).2 U' hU').imp fun u hu ↦
        ⟨fun i hi z hz ↦ hu.1 _ ⟨i, hi, z, hz, rfl⟩, hu.2⟩⟩⟩
  · rintro y ⟨i, hi, z, hz, rfl⟩
    obtain ⟨z', hz', he⟩ := exists_mem_levelSites_filter_torusReduce_towerLift_eq hNP hΩ hi hz
    exact ⟨_, ⟨i, hi, z', hz', rfl⟩, he⟩
  · rintro d hd x ⟨i, hi, z, hz, rfl⟩
    obtain ⟨z', hz', he⟩ := exists_mem_levelSites_towerLift_eq_add hNP hΩ hi hz hd
    exact ⟨i, hi, z', hz', he⟩
  · exact Nat.cast_pos.2 (card_pos.2 ⟨0, by simp⟩)
  · exact fun U ↦ domainWilsonAction_univ_comp_torusReduce hNP U
  · intro U
    exact (Eq.congr_left (mixedData_comp_torusReduce_eq_pullbackMixedField hNP hΩ U)).trans
      (pullbackMixedField_injective hNP hΩ).eq_iff
  · exact fun e U ↦ mem_preimage_domainRegularSet_comp_torusReduce_iff hNP Ω k e U
  · intro γ hγ
    exact differentiableAt_coe_specialUnitary_comp
      (fun l : LatticeLink (ι → ZMod (towerSize L P K)) ι ↦
        (⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩ :
          LatticeLink (ι → ZMod (towerSize L N K)) ι)) hγ
  · intro d W _
    exact domainWilsonAction_univ_comp_add W d
  · exact fun d W hd hW ↦
      mixedData_comp_add_eq_of_torusReduce_eq_zero hNP hΩ Φ hd hW
  · exact fun d e W hd hW ↦
      comp_add_mem_preimage_domainRegularSet_of_torusReduce_eq_zero hNP Ω k e hd hW
  · intro d γ hγ
    exact differentiableAt_coe_specialUnitary_comp
      (fun l : LatticeLink (ι → ZMod (towerSize L P K)) ι ↦
        (⟨l.site + d, l.dir⟩ : LatticeLink (ι → ZMod (towerSize L P K)) ι)) hγ
  · intro u W _
    exact domainWilsonAction_gaugeTransform Set.univ u W
  · intro u W hu
    exact mixedData_gaugeTransform_eq_of_towerLift_eq_one (hΩ.filter_torusReduce hNP) hroot' hϱ u W
      fun i hi z hz ↦ hu _ ⟨i, hi, z, hz, rfl⟩
  · intro u e W hW
    exact (gaugeTransform_mem_preimage_domainRegularSet_iff
      (norm_plaquetteDivergence_gaugeTransform _ 1) u W).2 hW
  · intro u γ hγ
    exact differentiableAt_coe_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u hγ
  · refine hcov.imp fun W hW ↦ ⟨hW.1, fun e he ↦ ⟨(hW.2 e he).1, fun W' hW' ↦
      ((hW.2 e he).2 W' hW').imp fun u hu ↦ ⟨?_, hu.2⟩⟩⟩
    rintro x ⟨i, hi, z, hz, rfl⟩
    exact hu.1 i hi z hz

open scoped Matrix.Norms.L2Operator in
/-- **Joint witness of the hypotheses of `exists_minimal_critical_unique_of_torusReduce`** at the
objects of the leaf: the torus `(ℤ/2)²` over `N = 1` covered by the torus over `P = 2`
(`#ker π = 4`), blocking `L = 2`, depth `K = 1`, the truncated domain sequence
`truncatedDomains (fun _ ↦ univ) 1` (first domain the torus), separation `ϱ = 8 = 2 |ι| L`,
colour `n = Fin 1`, the window `1 ≤ e` and `e₁ = e₀ = 1`. At `n = Fin 1` the group `SU(1)` is
trivial, so the cover conclusion (the minimal configuration `1`, critical, with the identity
gauge) and the criticality lift hold, and the theorem applies.

Exercises: (i) premise satisfiability: every hypothesis of the theorem holds jointly here,
including the cover conclusion and the criticality lift, with the class membership of the unit
field at each threshold of the window (`one_mem_domainRegularSet`, `plaquetteDivergence_one`).
Not (ii). Not (iii): at `n = Fin 1` there is no curvature; a curved background is not reachable
for the cover conclusion, which for `|n| ≥ 2` is the variational theorem on the cover itself. The
separation hypothesis `2 |ι| L ≤ ϱ` is the regime-dependent one; the leaf's separations
`ϱ = L^r L^{m₁}` with `R₁ ≤ L^r` satisfy it once `R₁ ≥ 2 |ι| L`. -/
example : ∃ U : LevelField (Fin 2) (Fin 1) 2 1 1,
    IsMinimalConfiguration
      (domainWilsonAction (Set.univ : Set (Fin 2 → ZMod (towerSize 2 1 1))))
      (mixedData (truncatedDomains
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 1 1)))) 1))
      ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix (Fin 1) (Fin 1) ℂ) (Pi.single · 1) 1) 2 (fun _ ↦ 1)
        (fun _ ↦ 1) (truncatedDomains
          (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 1 1)))) 1) 1
        Set.univ).preimage toUnitaryLevelField)
      (fun _ _ ↦ 1) U := by
  have : Subsingleton (Matrix.specialUnitaryGroup (Fin 1) ℂ) := ⟨fun a b ↦ by
    have ha := (Matrix.mem_specialUnitaryGroup_iff.1 a.2).2
    have hb := (Matrix.mem_specialUnitaryGroup_iff.1 b.2).2
    rw [Matrix.det_fin_one] at ha hb
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact ha.trans hb.symm⟩
  have hd : ∀ {C : Type} [Subsingleton C] (S : C → ℝ) (γ : ℝ → C),
      HasDerivAt (fun t ↦ S (γ t)) 0 0 := fun S γ ↦ by
    have e : (fun t ↦ S (γ t)) = fun _ ↦ S (γ 0) :=
      funext fun t ↦ congrArg S (Subsingleton.elim _ _)
    rw [e]
    exact hasDerivAt_const _ _
  have hmem : ∀ (M' : ℕ) [NeZero M'] (Ω' : ℕ → Finset (Fin 2 → ZMod (towerSize 2 M' 1))) (e : ℝ),
      0 < e → ∀ W : LevelField (Fin 2) (Fin 1) 2 M' 1,
        W ∈ (domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix (Fin 1) (Fin 1) ℂ) (Pi.single · 1) 1) 2 (fun _ ↦ e)
          (fun _ ↦ e) Ω' 1 Set.univ).preimage toUnitaryLevelField := by
    intro M' _ Ω' e he W
    obtain rfl : W = 1 := Subsingleton.elim _ _
    have h1 : toUnitaryLevelField (1 : LevelField (Fin 2) (Fin 1) 2 M' 1) = 1 :=
      funext fun _ ↦ map_one _
    rw [Set.mem_preimage, h1]
    exact one_mem_domainRegularSet _ (fun l ↦ plaquetteDivergence_one _ 1 l) two_pos Ω' 1
      Set.univ (fun _ _ ↦ he) (fun _ _ ↦ he)
  have hroot : truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 1 1)))) 1 0 =
      univ := by
    simp [truncatedDomains]
  refine (exists_minimal_critical_unique_of_torusReduce (n := Fin 1) (P := 2) (one_dvd 2)
    (isDomainSequence_truncatedDomains (isDomainSequence_univ (ι := Fin 2) (L := 2) (N := 1) 1 1 8)
      1) hroot (by norm_num) 1 (fun _ _ ↦ 1) (Win := fun e ↦ 1 ≤ e) (e₁ := 1) (e₀ := 1) le_rfl
    ?_ ?_).imp fun U hU ↦ hU.1
  · exact ⟨1, ⟨hmem 2 _ 1 one_pos _, Subsingleton.elim _ _,
      fun _ _ _ ↦ le_of_eq (congrArg _ (Subsingleton.elim _ _))⟩, fun e he ↦
      ⟨⟨hmem 2 _ e (lt_of_lt_of_le one_pos he) _, Subsingleton.elim _ _, fun γ _ _ _ ↦ hd _ γ⟩,
        fun _ _ ↦ ⟨1, fun _ _ _ _ ↦ rfl, Subsingleton.elim _ _⟩⟩⟩
  · exact fun e he _ _ ↦
      ⟨hmem 2 _ e (lt_of_lt_of_le one_pos he) _, Subsingleton.elim _ _, fun γ _ _ _ ↦ hd _ γ⟩

end LeafCover

end LargeField

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_eq_comp_torusReduce_of_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_eq_comp_torusReduce_of_add

/-- info:
'LatticeGauge.gaugeTransform_comp_torusReduce' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaugeTransform_comp_torusReduce

/-- info:
'LatticeGauge.exists_minimal_critical_unique_of_cover' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_minimal_critical_unique_of_cover

/-- info:
'LatticeGauge.differentiableAt_coe_specialUnitary_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.differentiableAt_coe_specialUnitary_comp

/-- info:
'LatticeGauge.differentiableAt_coe_gaugeTransform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.differentiableAt_coe_gaugeTransform

/-- info:
'LatticeGauge.exists_mem_levelSites_filter_torusReduce_towerLift_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mem_levelSites_filter_torusReduce_towerLift_eq

/-- info:
'LatticeGauge.LargeField.domainWilsonAction_univ_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.domainWilsonAction_univ_comp_torusReduce

/-- info:
'LatticeGauge.LargeField.mem_preimage_domainRegularSet_comp_torusReduce_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_preimage_domainRegularSet_comp_torusReduce_iff

/-- info:
'LatticeGauge.LargeField.comp_add_mem_preimage_domainRegularSet_of_torusReduce_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.comp_add_mem_preimage_domainRegularSet_of_torusReduce_eq_zero

/-- info:
'LatticeGauge.LargeField.mixedData_comp_add_eq_of_torusReduce_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedData_comp_add_eq_of_torusReduce_eq_zero

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_of_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_unique_of_torusReduce
