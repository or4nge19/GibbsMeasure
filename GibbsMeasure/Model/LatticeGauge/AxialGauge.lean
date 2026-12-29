/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Block
public import GibbsMeasure.Model.LatticeGauge.TreeGauge
public import GibbsMeasure.Model.LatticeGauge.GaugeFixing

/-!
# The axial gauge on the blocks of a torus

Fix an ordering `o` of the directions. In each block of side `L` of the torus `(ℤ/LN)^ι`, the
axial contours in the order `o` from the centre to the sites of the block form a tree: the last
step of the contour to `x` (`torusAxialLastStep`) joins `x` to the site before it on the contour
(`torusAxialParent`) along the link `torusAxialLink o x`, and the contour to the parent is the
contour to `x` without its last step (`dropLast_axialWord`, with the block chart
`torusBlockIndex_torusBlockOffset_torusBlockCenter_add`). The centres are the roots.

**Block axial gauge with `δ`-functions** (`integral_eq_integral_torusAxialGauge`). For a
bi-invariant probability `ν` on `G` and every observable `F` invariant under the gauge
transformations equal to `1` at the block centres,

  `∫ F dν^L = ∫ F(U with every link of the axial trees set to 1) dν^L`,

a case of the tree gauge (`integral_eq_integral_treeGauge`). Every configuration with the axial
tree links set to `1` satisfies the block axial gauge condition `U(Γ_{y,x}) = 1` for the axial
contour `Γ_{y,x}` from the centre `y` of each block to each of its sites `x`
(`pathHolonomy_torusAxial_eq_one`).

**Block axial gauge with a gauge-fixing function** (`integral_prod_torusAxial_smul_eq_integral`;
`lintegral_prod_torusAxial_mul_eq_lintegral` for `F ≥ 0` with values in `ℝ≥0∞`).
For `f ≥ 0` with `z = ∫ f dν ≠ 0`, inserting `∏_x f(U(Γ_{y,x})) / z` over the sites `x` that are
not centres, `Γ_{y,x}` the axial contour from the centre `y` of the block of `x`, does not change
the integral of `F`; a case of `integral_prod_smul_eq_integral`.

## References

* T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, Comm. Math.
  Phys. 109 (1987), (0.13)–(0.16).
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace LatticeGauge

variable {ι G E : Type*} [Group G]

/-! ### The last step of an axial contour -/

section Word

theorem mem_axialWord {o : List ι} {n : ι → ℤ} {s : ι × Bool} :
    s ∈ axialWord o n ↔ s.1 ∈ o ∧ n s.1 ≠ 0 ∧ s.2 = decide (0 ≤ n s.1) := by
  obtain ⟨μ, b⟩ := s
  simp only [axialWord, List.mem_flatMap, List.mem_replicate, ne_eq, Int.natAbs_eq_zero,
    Prod.mk.injEq]
  constructor
  · rintro ⟨ν, hν, hn, rfl, rfl⟩
    exact ⟨hν, hn, rfl⟩
  · rintro ⟨hμ, hn, hb⟩
    exact ⟨μ, hμ, hn, rfl, hb⟩

theorem axialWord_congr {o : List ι} {n n' : ι → ℤ} (h : ∀ μ ∈ o, n μ = n' μ) :
    axialWord o n = axialWord o n' := by
  induction o with
  | nil => rfl
  | cons μ o ih =>
    simp only [axialWord, List.flatMap_cons] at ih ⊢
    rw [h μ List.mem_cons_self, ih fun ν hν ↦ h ν (List.mem_cons_of_mem _ hν)]

theorem axialWord_append (o o' : List ι) (n : ι → ℤ) :
    axialWord (o ++ o') n = axialWord o n ++ axialWord o' n :=
  List.flatMap_append ..

theorem invRev_replicate (k : ℕ) (a : ι × Bool) :
    FreeGroup.invRev (List.replicate k a) = List.replicate k (a.1, !a.2) := by
  simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]

/-- **Reversing an axial contour**: the reversed axial word with offset `n` in the order `o` is
the axial word with offset `-n` in the reversed order. -/
theorem invRev_axialWord (o : List ι) (n : ι → ℤ) :
    FreeGroup.invRev (axialWord o n) = axialWord o.reverse (-n) := by
  induction o with
  | nil => simp [axialWord, FreeGroup.invRev]
  | cons μ o ih =>
    rw [axialWord, List.flatMap_cons, ← axialWord, FreeGroup.invRev_append, ih,
      List.reverse_cons, axialWord_append, invRev_replicate]
    congr 1
    simp only [axialWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Pi.neg_apply,
      Int.natAbs_neg]
    rcases lt_trichotomy (n μ) 0 with h | h | h
    · simp [h.not_ge, h.le]
    · simp [h]
    · simp [h.le, h.not_ge]

variable [DecidableEq ι]

/-- The displacement `±1` along `μ` of the step `s = (μ, b)`, as a vector of `ℤ^ι`. -/
def stepVec (s : ι × Bool) : ι → ℤ :=
  Pi.single s.1 (if s.2 then 1 else -1)

/-- **The contour without its last step is the contour to the previous site.** If the axial word
with offset `n` ends with the step `s`, dropping it gives the axial word with offset
`n - stepVec s`. -/
theorem dropLast_axialWord {o : List ι} (ho : o.Nodup) {n : ι → ℤ} {s : ι × Bool}
    (hs : (axialWord o n).getLast? = some s) :
    (axialWord o n).dropLast = axialWord o (n - stepVec s) := by
  induction o using List.reverseRecOn generalizing s with
  | nil => simp [axialWord] at hs
  | append_singleton o ν ih =>
    have hν : ν ∉ o := fun h ↦ List.disjoint_of_nodup_append ho h List.mem_cons_self
    have ho₁ : o.Nodup := (List.nodup_append.1 ho).1
    have hw : axialWord (o ++ [ν]) n =
        axialWord o n ++ List.replicate (n ν).natAbs (ν, decide (0 ≤ n ν)) := by
      simp [axialWord]
    rw [hw] at hs ⊢
    rw [axialWord_append]
    rcases hk : (n ν).natAbs with _ | j
    · rw [hk, List.replicate_zero, List.append_nil] at hs
      rw [List.replicate_zero, List.append_nil, ih ho₁ hs]
      have hs₁ : s.1 ≠ ν := fun h ↦ hν (h ▸ (mem_axialWord.1 (List.mem_of_getLast? hs)).1)
      have hn : n ν - stepVec s ν = 0 := by
        simp [stepVec, Ne.symm hs₁, Int.natAbs_eq_zero.1 hk]
      simp [axialWord, hn]
    · rw [hk, List.replicate_succ', ← List.append_assoc, List.getLast?_concat] at hs
      cases hs
      rw [List.replicate_succ', ← List.append_assoc, List.dropLast_concat]
      congr 1
      · refine axialWord_congr fun μ hμ ↦ ?_
        have : μ ≠ ν := fun h ↦ hν (h ▸ hμ)
        simp [stepVec, this]
      · have hn : n ν ≠ 0 := fun h ↦ by simp [h] at hk
        simp only [axialWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, stepVec,
          Pi.sub_apply, Pi.single_eq_same]
        rcases lt_or_gt_of_ne hn with h | h
        · have h' : ¬ 0 ≤ n ν := not_le.2 h
          simp only [h', decide_false, Bool.false_eq_true, ite_false, sub_neg_eq_add]
          rcases j with _ | j
          · have : n ν + 1 = 0 := by omega
            simp [this]
          · have : (n ν + 1).natAbs = j + 1 := by omega
            rw [this, decide_eq_false (by omega)]
        · simp only [h.le, decide_true, ite_true]
          have : (n ν - 1).natAbs = j := by omega
          rw [this]
          rcases j with _ | j
          · simp
          · rw [decide_eq_true (by omega)]

end Word

/-! ### The axial trees of the blocks of a torus -/

section Torus

variable {L N : ℕ} [Fintype ι] [DecidableEq ι] (o : List ι)

/-- The last step of the axial contour, in the order `o`, from the centre of the block of `x` to
`x`; `none` at the centres. -/
def torusAxialLastStep (x : ι → ZMod (L * N)) : Option (ι × Bool) :=
  (axialWord o (torusBlockOffset L N x)).getLast?

/-- The parent of `x` in the axial tree of its block: the site before `x` on its axial contour
(`x` itself at a centre). -/
def torusAxialParent (x : ι → ZMod (L * N)) : ι → ZMod (L * N) :=
  (torusAxialLastStep o x).elim x fun s ↦ stepTarget (Pi.single · 1) x (s.1, !s.2)

/-- The link of the axial tree joining `x` to its parent: the last link of the axial contour to
`x`, traversed forward or backward; `none` at the centres. -/
def torusAxialLink (x : ι → ZMod (L * N)) : Option (LatticeLink (ι → ZMod (L * N)) ι) :=
  (torusAxialLastStep o x).map fun s ↦ if s.2 then ⟨x - Pi.single s.1 1, s.1⟩ else ⟨x, s.1⟩

variable [NeZero L] [NeZero N]

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
theorem torusBlockOffset_mem_box (x : ι → ZMod (L * N)) (ν : ι) :
    -((L / 2 : ℕ) : ℤ) ≤ torusBlockOffset L N x ν ∧ torusBlockOffset L N x ν < L - (L / 2 : ℕ) := by
  have h := Nat.mod_lt (x ν).val (NeZero.pos L)
  simp only [torusBlockOffset]
  constructor <;> omega

omit [Fintype ι] in
/-- The parent of a site that is not a centre is the centre of its block plus its offset moved
back by the last step of its contour. -/
theorem torusAxialParent_eq {o : List ι} {x : ι → ZMod (L * N)} {s : ι × Bool}
    (hs : torusAxialLastStep o x = some s) :
    torusAxialParent o x = torusBlockCenter L N (torusBlockIndex L N x) +
      fun ν ↦ ((torusBlockOffset L N x - stepVec s) ν : ZMod (L * N)) := by
  have hx := torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  simp only [torusAxialParent, hs, Option.elim_some]
  conv_lhs => rw [← hx]
  ext ν
  obtain ⟨μ, _ | _⟩ := s <;>
    by_cases hν : ν = μ <;> simp [stepTarget, stepVec, hν, Pi.single_apply, sub_eq_add_neg] <;>
    ring

omit [Fintype ι] in
/-- The parent of a site that is not a centre lies in the same block, at offset moved back by the
last step of the contour. -/
theorem torusBlockIndex_torusBlockOffset_torusAxialParent {o : List ι} {x : ι → ZMod (L * N)}
    {s : ι × Bool} (hs : torusAxialLastStep o x = some s) :
    torusBlockIndex L N (torusAxialParent o x) = torusBlockIndex L N x ∧
      torusBlockOffset L N (torusAxialParent o x) = torusBlockOffset L N x - stepVec s := by
  rw [torusAxialParent_eq hs]
  refine torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ fun ν ↦ ?_
  have hmem := mem_axialWord.1 (List.mem_of_getLast? hs)
  obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x ν
  have hL : (L / 2 : ℕ) < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
  obtain ⟨μ, b⟩ := s
  simp only at hmem
  obtain ⟨-, hn, hb⟩ := hmem
  by_cases hν : ν = μ
  · subst hν
    rcases lt_or_gt_of_ne hn with h | h
    · simp only [Pi.sub_apply, stepVec, Pi.single_eq_same, hb, not_le.2 h,
        decide_false, Bool.false_eq_true, ite_false]
      omega
    · simp only [Pi.sub_apply, stepVec, Pi.single_eq_same, hb, h.le, decide_true, ite_true]
      omega
  · simp only [Pi.sub_apply, stepVec, Pi.single_eq_of_ne hν, sub_zero]
    exact ⟨h₀, h₁⟩

omit [Fintype ι] in
/-- The axial contour to the parent is the contour to `x` without its last step. -/
theorem axialWord_torusAxialParent {o : List ι} (ho : o.Nodup) {x : ι → ZMod (L * N)}
    {s : ι × Bool} (hs : torusAxialLastStep o x = some s) :
    axialWord o (torusBlockOffset L N (torusAxialParent o x)) =
      (axialWord o (torusBlockOffset L N x)).dropLast := by
  rw [(torusBlockIndex_torusBlockOffset_torusAxialParent hs).2, dropLast_axialWord ho hs]

omit [Fintype ι] in
/-- The axial links join every site that is not a centre to its parent, which is closer to the
centre along the contour. -/
theorem torusAxialLink_spec {o : List ι} (ho : o.Nodup) (x : ι → ZMod (L * N))
    (l : LatticeLink (ι → ZMod (L * N)) ι) (hl : torusAxialLink o x = some l) :
    (l.site = torusAxialParent o x ∧ l.target (Pi.single · 1) = x ∨
      l.site = x ∧ l.target (Pi.single · 1) = torusAxialParent o x) ∧
      (axialWord o (torusBlockOffset L N (torusAxialParent o x))).length <
        (axialWord o (torusBlockOffset L N x)).length := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hl
  refine ⟨?_, ?_⟩
  · simp only [torusAxialParent, hs, Option.elim_some]
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepTarget]
  · rw [axialWord_torusAxialParent ho hs, List.length_dropLast]
    have : (axialWord o (torusBlockOffset L N x)) ≠ [] := fun h ↦ by
      simp [torusAxialLastStep, h] at hs
    have := List.length_pos_iff.2 this
    omega

omit [Fintype ι] in
/-- The centres are roots of the axial trees. -/
theorem torusAxialLink_torusBlockCenter (z : ι → ZMod N) :
    torusAxialLink o (torusBlockCenter L N z) = none := by
  simp [torusAxialLink, torusAxialLastStep, torusBlockOffset_torusBlockCenter]

omit [Fintype ι] in
/-- **The sites that are not centres have an axial link**, for an ordering `o` of all the
directions: a site with empty axial contour has offset `0`, so it is the centre of its block. -/
theorem exists_torusAxialLink_eq_some {o : List ι} (ho' : ∀ μ, μ ∈ o) {x : ι → ZMod (L * N)}
    (hx : ∀ z, torusBlockCenter L N z ≠ x) : ∃ l, torusAxialLink o x = some l := by
  rcases h : torusAxialLink o x with _ | l
  · refine absurd ?_ (hx (torusBlockIndex L N x))
    have hw : axialWord o (torusBlockOffset L N x) = [] := by
      simpa [torusAxialLink, torusAxialLastStep] using h
    have h0 : (fun ν ↦ (torusBlockOffset L N x ν : ZMod (L * N))) = 0 := by
      funext ν
      by_cases hn : torusBlockOffset L N x ν = 0
      · simp [hn]
      · have hmem : (ν, decide (0 ≤ torusBlockOffset L N x ν)) ∈
            axialWord o (torusBlockOffset L N x) := mem_axialWord.2 ⟨ho' ν, hn, rfl⟩
        simp [hw] at hmem
    have := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := N) x
    rwa [h0, add_zero] at this
  · exact ⟨l, rfl⟩

omit [Fintype ι] in
/-- **In the axial gauge the axial transports are trivial.** If every link of the axial trees
carries `1`, the transport along the axial contour from the centre of each block to each of its
sites is `1`. -/
theorem pathHolonomy_torusAxial_eq_one [Finite ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod (L * N)) ι → G}
    (hU : ∀ x l, torusAxialLink o x = some l → U l = 1) (x : ι → ZMod (L * N)) :
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ : ∃ k, (axialWord o (torusBlockOffset L N x)).length = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
  rcases hs : (axialWord o (torusBlockOffset L N x)).getLast? with _ | s
  · rw [List.getLast?_eq_none_iff.1 hs, pathHolonomy_nil]
  have hs' : torusAxialLastStep o x = some s := hs
  have hne : axialWord o (torusBlockOffset L N x) ≠ [] := fun h ↦ by simp [h] at hs
  have hsplit := (List.dropLast_append_getLast? s hs).symm
  have hend : pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have hpar := torusBlockIndex_torusBlockOffset_torusAxialParent hs'
  have h₁ : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)).dropLast = 1 := by
    rw [← axialWord_torusAxialParent ho hs', ← hpar.1]
    refine ih _ ?_ _ rfl
    rw [axialWord_torusAxialParent ho hs', List.length_dropLast, ← hk]
    have := List.length_pos_iff.2 hne
    omega
  have h₂ : pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)).dropLast = torusAxialParent o x := by
    have h := hend
    rw [hsplit, pathEnd_append, pathEnd_cons, pathEnd_nil] at h
    simp only [torusAxialParent, hs', Option.elim_some]
    conv_rhs => rw [← h]
    rw [stepTarget_stepTarget_not]
  have hl : U (if s.2 then ⟨x - Pi.single s.1 1, s.1⟩ else ⟨x, s.1⟩) = 1 :=
    hU x _ (by simp [torusAxialLink, hs'])
  rw [hsplit, pathHolonomy_append, h₁, one_mul, h₂, pathHolonomy_singleton]
  simp only [torusAxialParent, hs', Option.elim_some]
  obtain ⟨μ, _ | _⟩ := s
  · simpa [stepTransport, stepTarget] using hl
  · simpa [stepTransport, stepTarget] using hl

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The block axial gauge with `δ`-functions.** On the torus `(ℤ/LN)^ι`, for every strongly
measurable `F` invariant under the gauge transformations equal to `1` at the block centres,
integrating `F` against the product prior equals integrating it with every link of the axial
trees of the blocks set to `1`. -/
theorem integral_eq_integral_torusAxialGauge {o : List ι} (ho : o.Nodup)
    {F : (LatticeLink (ι → ZMod (L * N)) ι → G) → E} (hF : StronglyMeasurable F)
    (hFu : ∀ u : (ι → ZMod (L * N)) → G, (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
      F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = F U) :
    ∫ U, F U ∂(Measure.pi fun _ ↦ ν) =
      ∫ U, F (fun l ↦ if ∃ x, torusAxialLink o x = some l then 1 else U l)
        ∂(Measure.pi fun _ ↦ ν) :=
  integral_eq_integral_treeGauge LatticeLink.site (LatticeLink.target (Pi.single · 1)) ν
    (torusAxialParent o) (torusAxialLink o)
    (fun x ↦ (axialWord o (torusBlockOffset L N x)).length)
    (fun x l hl ↦ torusAxialLink_spec ho x l hl) hF
    (fun u hu ↦ hFu u fun z ↦ hu _ (torusAxialLink_torusBlockCenter o z))

/-- **The block axial gauge with a gauge-fixing function.** On the torus `(ℤ/LN)^ι`, for `f ≥ 0`
with `z = ∫ f dν ≠ 0` and every `F` invariant under the gauge transformations equal to `1` at the
block centres, inserting `∏ f (U(Γ_{y,x})) / z` over the sites `x` that are not centres, with
`Γ_{y,x}` the axial contour from the centre `y` of the block of `x`, does not change the
integral. -/
theorem integral_prod_torusAxial_smul_eq_integral [CompleteSpace E] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {f : G → ℝ} (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g)
    (hz : ∫ g, f g ∂ν ≠ 0) {F : (LatticeLink (ι → ZMod (L * N)) ι → G) → E}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ν))
    (hFu : ∀ u : (ι → ZMod (L * N)) → G, (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
      F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = F U) :
    ∫ U, (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
        f (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
          (axialWord o (torusBlockOffset L N x))) / ∫ g, f g ∂ν) • F U ∂(Measure.pi fun _ ↦ ν) =
      ∫ U, F U ∂(Measure.pi fun _ ↦ ν) :=
  integral_prod_smul_eq_integral LatticeLink.site (LatticeLink.target (Pi.single · 1)) ν
    (Finset.univ.image (torusBlockCenter L N))
    (fun x U ↦ pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)))
    (fun x ↦ measurable_pathHolonomy _ _)
    (fun u hu x _ U ↦ by
      rw [pathHolonomy_gaugeTransform, hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        one_mul, pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one,
        torusBlockCenter_torusBlockIndex_add_torusBlockOffset])
    hf hf₀ hz hF (fun u hu ↦ hFu u fun z ↦ hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

/-- **The block axial gauge with a gauge-fixing function** (`ℝ≥0∞` form) on the torus
`(ℤ/LN)^ι`: for `F ≥ 0` invariant under the gauge transformations equal to `1` at the block
centres, inserting `∏ f (U(Γ_{y,x})) / z` over the sites that are not centres does not change
`∫⁻ F dν^L`. -/
theorem lintegral_prod_torusAxial_mul_eq_lintegral {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {f : G → ℝ} (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g)
    (hz : ∫ g, f g ∂ν ≠ 0) {F : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞}
    (hF : AEMeasurable F (Measure.pi fun _ ↦ ν))
    (hFu : ∀ u : (ι → ZMod (L * N)) → G, (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
      F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = F U) :
    ∫⁻ U, ENNReal.ofReal (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
        f (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
          (axialWord o (torusBlockOffset L N x))) / ∫ g, f g ∂ν) * F U
        ∂(Measure.pi fun _ ↦ ν) = ∫⁻ U, F U ∂(Measure.pi fun _ ↦ ν) :=
  lintegral_prod_mul_eq_lintegral LatticeLink.site (LatticeLink.target (Pi.single · 1)) ν
    (Finset.univ.image (torusBlockCenter L N))
    (fun x U ↦ pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)))
    (fun x ↦ measurable_pathHolonomy _ _)
    (fun u hu x _ U ↦ by
      rw [pathHolonomy_gaugeTransform, hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        one_mul, pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one,
        torusBlockCenter_torusBlockIndex_add_torusBlockOffset])
    hf hf₀ hz hF (fun u hu ↦ hFu u fun z ↦ hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

end Torus

end LatticeGauge
