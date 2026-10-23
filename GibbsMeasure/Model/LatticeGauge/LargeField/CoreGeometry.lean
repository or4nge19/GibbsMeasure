/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCounting

/-!
# Cores of the large-field components: every cell lies near the core

The pre-payment induction of the step counter ([CA] III Prop `9.2:prop-prepayment-induction`,
`prepayment_induction`) takes as hypothesis (b-i) of the "lemma on cores and connectors" that a
component `Z` of the large-field region of level `n` lies within `109` cells of its core,
`𝒞 ⊂ Z ⊂ 𝒞^{~109}`, and (b-ii) the volume bound `√d |Z| ≤ Γ (d′(𝒞) + 1)`. The account states
these lemmas but does not prove them. This file proves (b-i) and (b-ii) for the construction
family of [CA] III Def `9.2:def-construction-outcomes`, on cells of `ℤ^ι` (the lift of the torus
of cells; the transfer to the torus is owed).

**Anchoring.** A set `Y` of cells is `R`-anchored at core cells `C` (`IsAnchored`) when every
cell of `Y` is joined inside `Y` by a chain of touching cells (sup-distance `≤ 1`, `CellChain`)
to a core cell at sup-distance at most `R`. Anchoring is preserved by
* unions of anchored sets (`IsAnchored.union`), hence by the seeds of later phases;
* box steps, which add the hull of a component fitting in `s ≤ R + 1` cells per axis
  (`IsAnchored.union_cellHull`; [CA] III Def `9.2:def-cells-coarsening`, CMP 119 p. 269);
* hence by every finite run of the construction (`IsAnchored.of_growth`, (G2)).
Seeds are anchored: `s` layers around an `r`-anchored set are `(s + r)`-anchored
(`IsAnchored.cellNbhdSet`), and coarsening by `ℓ` turns an `e`-anchored set into an
`⌈e/ℓ⌉`-anchored one (`IsAnchored.coarsenSet`).

**(b-i).** A component of an `R`-anchored set lies within `R` of the core cells it contains
(`cellComponent_subset_cellNbhdSet`). The radius of a step is `max 99 (10 + ⌈e/ℓ⌉)` for seeds
`(π Z₀)^{~10}` of `e`-anchored old components and creation seeds `W^{~6}`
(`stepRadius`); with coarsening ratios `ℓ_n ∈ {1, L}`, `L ≥ 5`, never two consecutive `1`s, and
fresh components `99`-anchored, every level is `109`-anchored (`stepRadius_le_109`): `109` is
reached only after a step with `ℓ = 1`, and `99` is restored by the next step.

**(b-ii).** A finite set within `R` of a finite core has at most `(2R + 1)^d` cells per core
cell (`card_le_of_subset_cellNbhdSet`), and a core of linear size `d′` has at most
`3^d (d′ + 1)` cells (carrier `card_le_three_pow_mul_treeLength_add_one`), so
`|Z| ≤ (2R + 1)^d 3^d (d′(𝒞) + 1)` (`card_le_mul_cellLinearSize_add_one`). For `R = 109` the
constant is `219^d 3^d`; [CA]'s `Γ = √d 2^{d+1} 219^d` uses `2^{d+1}` for the cube count, which is
not proved here (the carrier's count has `3^d`).

Not formalized here: (b-iii) (connectors) and the clock lemma (c-i)–(c-iii).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

variable {ι : Type*}

/-! ### Chains of cells -/

/-- **Two cells of `ℤ^ι` touch**: their sup-distance is at most one. -/
def CellTouch (x y : ι → ℤ) : Prop :=
  ∀ ν, |x ν - y ν| ≤ 1

/-- **A chain of touching cells inside `Y`** from `x` to `y`. -/
def CellChain (Y : Set (ι → ℤ)) : (ι → ℤ) → (ι → ℤ) → Prop :=
  Relation.ReflTransGen fun a b ↦ a ∈ Y ∧ b ∈ Y ∧ CellTouch a b

theorem CellChain.mono {Y Y' : Set (ι → ℤ)} (h : Y ⊆ Y') {x y : ι → ℤ} (hc : CellChain Y x y) :
    CellChain Y' x y :=
  Relation.ReflTransGen.mono (fun _ _ hab ↦ ⟨h hab.1, h hab.2.1, hab.2.2⟩) _ _ hc

theorem CellChain.trans {Y : Set (ι → ℤ)} {x y z : ι → ℤ} (hxy : CellChain Y x y)
    (hyz : CellChain Y y z) : CellChain Y x z :=
  Relation.ReflTransGen.trans hxy hyz

theorem CellChain.mem {Y : Set (ι → ℤ)} {x y : ι → ℤ} (hx : x ∈ Y) (h : CellChain Y x y) :
    y ∈ Y := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.2.1

/-- **One step towards a target** in one coordinate: `a + sign (b - a)` moves by at most one,
stays between `a` and `b`, and lowers the distance to `b` by one unless `a = b`. -/
theorem step_toward (a b : ℤ) :
    |a - (a + Int.sign (b - a))| ≤ 1 ∧
      (min a b ≤ a + Int.sign (b - a) ∧ a + Int.sign (b - a) ≤ max a b) ∧
      (a + Int.sign (b - a) - b).natAbs + (if a = b then 0 else 1) = (a - b).natAbs := by
  rcases lt_trichotomy a b with h | rfl | h
  · have hs : Int.sign (b - a) = 1 := Int.sign_eq_one_of_pos (by omega)
    rw [hs, ite_eq_right h.ne]
    refine ⟨by simp, ⟨by omega, by omega⟩, by omega⟩
  · simp
  · have hs : Int.sign (b - a) = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    rw [hs, ite_eq_right h.ne']
    refine ⟨by simp, ⟨by omega, by omega⟩, by omega⟩

/-- **A set containing every cell between `x` and `k` contains a chain from `x` to `k`**: move
every coordinate one step towards `k` at a time. -/
theorem cellChain_of_between [Finite ι] {S : Set (ι → ℤ)} {x k : ι → ℤ}
    (h : ∀ y : ι → ℤ, (∀ ν, min (x ν) (k ν) ≤ y ν ∧ y ν ≤ max (x ν) (k ν)) → y ∈ S) :
    CellChain S x k := by
  have := Fintype.ofFinite ι
  induction hn : ∑ ν, (x ν - k ν).natAbs using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hxk : x = k
  · subst hxk; exact Relation.ReflTransGen.refl
  have hstep := fun ν ↦ step_toward (x ν) (k ν)
  have hx'k : ∀ y : ι → ℤ, (∀ ν, min (x ν + Int.sign (k ν - x ν)) (k ν) ≤ y ν ∧
      y ν ≤ max (x ν + Int.sign (k ν - x ν)) (k ν)) → y ∈ S := by
    intro y hy
    refine h y fun ν ↦ ?_
    obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := hstep ν
    obtain ⟨h₃, h₄⟩ := hy ν
    constructor <;> omega
  have hlt : ∑ ν, (x ν + Int.sign (k ν - x ν) - k ν).natAbs < n := by
    rw [← hn]
    obtain ⟨ν₀, hν₀⟩ := Function.ne_iff.1 hxk
    refine Finset.sum_lt_sum (fun ν _ ↦ ?_) ⟨ν₀, Finset.mem_univ _, ?_⟩
    · have := (hstep ν).2.2
      split_ifs at this <;> omega
    · have := (hstep ν₀).2.2
      rw [ite_eq_right hν₀] at this
      omega
  exact Relation.ReflTransGen.head ⟨h x fun ν ↦ ⟨min_le_left _ _, le_max_left _ _⟩,
    hx'k _ fun ν ↦ ⟨min_le_left _ _, le_max_left _ _⟩, fun ν ↦ (hstep ν).1⟩
    (ih _ hlt hx'k rfl)

/-! ### Anchored sets -/

/-- **An `R`-anchored set** at the core cells `C`: every cell of `Y` is joined inside `Y` to a
core cell at sup-distance at most `R`. -/
def IsAnchored (R : ℕ) (C Y : Set (ι → ℤ)) : Prop :=
  ∀ x ∈ Y, ∃ c ∈ C, (∀ ν, |x ν - c ν| ≤ R) ∧ CellChain Y x c

theorem IsAnchored.mono_radius {R R' : ℕ} {C Y : Set (ι → ℤ)} (h : IsAnchored R C Y)
    (hR : R ≤ R') : IsAnchored R' C Y := fun x hx ↦ by
  obtain ⟨c, hc, hd, hch⟩ := h x hx
  exact ⟨c, hc, fun ν ↦ (hd ν).trans (by exact_mod_cast hR), hch⟩

/-- **The core is `0`-anchored at itself.** -/
theorem isAnchored_self (C : Set (ι → ℤ)) : IsAnchored 0 C C := fun x hx ↦
  ⟨x, hx, fun ν ↦ by simp, Relation.ReflTransGen.refl⟩

/-- **Unions of anchored sets are anchored.** -/
theorem IsAnchored.union {R : ℕ} {C Y T : Set (ι → ℤ)} (hY : IsAnchored R C Y)
    (hT : IsAnchored R C T) : IsAnchored R C (Y ∪ T) := by
  rintro x (hx | hx)
  · obtain ⟨c, hc, hd, hch⟩ := hY x hx
    exact ⟨c, hc, hd, hch.mono subset_union_left⟩
  · obtain ⟨c, hc, hd, hch⟩ := hT x hx
    exact ⟨c, hc, hd, hch.mono subset_union_right⟩

/-- **The component of `k` in `Y`**: the cells joined to `k` inside `Y`. -/
def cellComponent (Y : Set (ι → ℤ)) (k : ι → ℤ) : Set (ι → ℤ) :=
  {y | CellChain Y k y}

/-- **The cube of `s` cells per axis** with corner `v`. -/
def cellCube (v : ι → ℤ) (s : ℕ) : Set (ι → ℤ) :=
  {x | ∀ ν, v ν ≤ x ν ∧ x ν < v ν + s}

/-- **The box of a set of cells**: the product of its coordinate ranges ([CA] III, the box step;
CMP 119 p. 269). -/
def cellHull (K : Set (ι → ℤ)) : Set (ι → ℤ) :=
  {x | ∀ ν, ∃ a ∈ K, ∃ b ∈ K, a ν ≤ x ν ∧ x ν ≤ b ν}

theorem subset_cellHull (K : Set (ι → ℤ)) : K ⊆ cellHull K :=
  fun x hx _ ↦ ⟨x, hx, x, hx, le_rfl, le_rfl⟩

theorem cellHull_subset_cellCube {K : Set (ι → ℤ)} {v : ι → ℤ} {s : ℕ}
    (h : K ⊆ cellCube v s) : cellHull K ⊆ cellCube v s := fun x hx ν ↦ by
  obtain ⟨a, ha, b, hb, h₁, h₂⟩ := hx ν
  exact ⟨((h ha) ν).1.trans h₁, h₂.trans_lt ((h hb) ν).2⟩

/-- **The box is connected**: every cell of the box of `K` is joined inside the box to every
cell of `K`. -/
theorem cellChain_cellHull [Finite ι] {K : Set (ι → ℤ)} {x k : ι → ℤ} (hx : x ∈ cellHull K)
    (hk : k ∈ K) : CellChain (cellHull K) x k := by
  refine cellChain_of_between fun y hy ν ↦ ?_
  obtain ⟨a, ha, b, hb, h₁, h₂⟩ := hx ν
  obtain ⟨h₃, h₄⟩ := hy ν
  rcases le_total (x ν) (k ν) with hxk | hxk
  · rw [min_eq_left hxk] at h₃; rw [max_eq_right hxk] at h₄
    exact ⟨a, ha, k, hk, h₁.trans h₃, h₄⟩
  · rw [min_eq_right hxk] at h₃; rw [max_eq_left hxk] at h₄
    exact ⟨k, hk, b, hb, h₃, h₄.trans h₂⟩

/-- **A box step keeps anchoring** (the box step of [CA] III Def `9.2:def-cells-coarsening`): if
the component of `k` in an `R`-anchored set fits in `s ≤ R + 1` cells per axis, adding its box
keeps the set `R`-anchored. The core cell of `k` lies in the component, hence in the cube. -/
theorem IsAnchored.union_cellHull [Finite ι] {R s : ℕ} {C Y : Set (ι → ℤ)}
    (hY : IsAnchored R C Y) {k : ι → ℤ} (hk : k ∈ Y) {v : ι → ℤ}
    (hfit : cellComponent Y k ⊆ cellCube v s) (hs : s ≤ R + 1) :
    IsAnchored R C (Y ∪ cellHull (cellComponent Y k)) := by
  rintro x (hx | hx)
  · obtain ⟨c, hc, hd, hch⟩ := hY x hx
    exact ⟨c, hc, hd, hch.mono subset_union_left⟩
  obtain ⟨c, hc, -, hch⟩ := hY k hk
  have hcK : c ∈ cellComponent Y k := hch
  have hcube := cellHull_subset_cellCube hfit
  refine ⟨c, hc, fun ν ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hcube hx ν
    obtain ⟨h₃, h₄⟩ := hfit hcK ν
    have hs' : (s : ℤ) ≤ R + 1 := by exact_mod_cast hs
    rw [abs_le]; constructor <;> omega
  · have hkK : k ∈ cellComponent Y k := Relation.ReflTransGen.refl
    exact ((cellChain_cellHull hx hkK).mono subset_union_right).trans
      (hch.mono subset_union_left)

/-- **The growth steps of the construction** ((G2) of [CA] III Def
`9.2:def-construction-outcomes`): the union with an `R`-anchored set (the seeds of a later
phase), or a box step on a component fitting in `s` cells per axis. -/
def GrowthStep (R s : ℕ) (C : Set (ι → ℤ)) (Y Y' : Set (ι → ℤ)) : Prop :=
  (∃ T, IsAnchored R C T ∧ Y' = Y ∪ T) ∨
    ∃ k ∈ Y, ∃ v, cellComponent Y k ⊆ cellCube v s ∧ Y' = Y ∪ cellHull (cellComponent Y k)

/-- **Every run of the construction keeps anchoring** (for `s ≤ R + 1`). -/
theorem IsAnchored.of_growth [Finite ι] {R s : ℕ} {C Y₀ Y : Set (ι → ℤ)} (hs : s ≤ R + 1)
    (h₀ : IsAnchored R C Y₀) (h : Relation.ReflTransGen (GrowthStep R s C) Y₀ Y) :
    IsAnchored R C Y := by
  induction h with
  | refl => exact h₀
  | tail _ hstep ih =>
    rcases hstep with ⟨T, hT, rfl⟩ | ⟨k, hk, v, hfit, rfl⟩
    · exact ih.union hT
    · exact ih.union_cellHull hk hfit hs

/-! ### Seeds -/

/-- **The `s`-layer neighbourhood** of a set of cells. -/
def cellNbhdSet (s : ℕ) (A : Set (ι → ℤ)) : Set (ι → ℤ) :=
  {x | ∃ a ∈ A, ∀ ν, |x ν - a ν| ≤ s}

theorem subset_cellNbhdSet (s : ℕ) (A : Set (ι → ℤ)) : A ⊆ cellNbhdSet s A :=
  fun x hx ↦ ⟨x, hx, fun ν ↦ by simp⟩

/-- **Layers around an anchored set**: `s` layers around an `r`-anchored set are
`(s + r)`-anchored. -/
theorem IsAnchored.cellNbhdSet [Finite ι] {r : ℕ} {C A : Set (ι → ℤ)} (hA : IsAnchored r C A)
    (s : ℕ) : IsAnchored (s + r) C (LargeField.cellNbhdSet s A) := by
  rintro x ⟨a, ha, hxa⟩
  obtain ⟨c, hc, hac, hch⟩ := hA a ha
  refine ⟨c, hc, fun ν ↦ ?_, ?_⟩
  · have h1 := hxa ν
    have h2 := hac ν
    have h3 := abs_sub_le (x ν) (a ν) (c ν)
    push_cast
    linarith
  · refine CellChain.trans (cellChain_of_between fun y hy ↦ ⟨a, ha, fun ν ↦ ?_⟩)
      (hch.mono (subset_cellNbhdSet s A))
    obtain ⟨h₁, h₂⟩ := hy ν
    have h3 := hxa ν
    rw [abs_le] at h3 ⊢
    rcases le_total (x ν) (a ν) with hxa' | hxa'
    · rw [min_eq_left hxa'] at h₁; rw [max_eq_right hxa'] at h₂; constructor <;> omega
    · rw [min_eq_right hxa'] at h₁; rw [max_eq_left hxa'] at h₂; constructor <;> omega

/-- **The coarsening map on sets of cells** `π A = ⌊A / ℓ⌋`. -/
def coarsenSet (ℓ : ℕ) (A : Set (ι → ℤ)) : Set (ι → ℤ) :=
  (fun k i ↦ k i / (ℓ : ℤ)) '' A

/-- **Coarsening contracts distances**: `|⌊a/ℓ⌋ - ⌊b/ℓ⌋| ≤ ⌈e/ℓ⌉` when `|a - b| ≤ e`. -/
theorem abs_ediv_sub_ediv_le {ℓ : ℕ} (hℓ : 0 < ℓ) {a b : ℤ} {e : ℕ} (h : |a - b| ≤ e) :
    |a / ℓ - b / ℓ| ≤ ((e + ℓ - 1) / ℓ : ℕ) := by
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have ha := Int.emod_add_ediv_mul a ℓ
  have hb := Int.emod_add_ediv_mul b ℓ
  have ha0 := Int.emod_nonneg a hℓ'.ne'
  have hb0 := Int.emod_nonneg b hℓ'.ne'
  have ha1 := (Int.lt_iff_add_one_le).1 (Int.emod_lt_of_pos a hℓ')
  have hb1 := (Int.lt_iff_add_one_le).1 (Int.emod_lt_of_pos b hℓ')
  have hprod : (a / ℓ - b / ℓ) * ℓ = (a - a % ℓ) - (b - b % ℓ) := by
    linear_combination ha - hb
  have hprod' : (b / ℓ - a / ℓ) * ℓ = (b - b % ℓ) - (a - a % ℓ) := by
    linear_combination hb - ha
  rw [abs_le] at h
  have hcast : (((e + ℓ - 1) / ℓ : ℕ) : ℤ) = ((e : ℤ) + ℓ - 1) / ℓ := by
    rw [Int.natCast_div, Nat.cast_sub (by omega : 1 ≤ e + ℓ)]
    push_cast
    rfl
  rw [hcast, abs_le]
  constructor
  · rw [neg_le, neg_sub]
    exact Int.le_ediv_of_mul_le hℓ' (by linarith)
  · exact Int.le_ediv_of_mul_le hℓ' (by linarith)

/-- **Coarsening keeps anchoring**: coarsening an `e`-anchored set by `ℓ ≥ 1` gives a
`⌈e/ℓ⌉`-anchored set at the coarsened core (touching cells coarsen to touching cells). -/
theorem IsAnchored.coarsenSet {ℓ e : ℕ} (hℓ : 0 < ℓ) {C A : Set (ι → ℤ)}
    (hA : IsAnchored e C A) : IsAnchored ((e + ℓ - 1) / ℓ) (coarsenSet ℓ C) (coarsenSet ℓ A) := by
  have h1 : (1 + ℓ - 1) / ℓ = 1 := by rw [Nat.add_sub_cancel_left, Nat.div_self hℓ]
  rintro _ ⟨a, ha, rfl⟩
  have key : ∀ y, CellChain A a y →
      CellChain (LargeField.coarsenSet ℓ A) (fun i ↦ a i / (ℓ : ℤ)) (fun i ↦ y i / (ℓ : ℤ)) := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ⟨⟨_, hbc.1, rfl⟩, ⟨_, hbc.2.1, rfl⟩, fun ν ↦ ?_⟩
      have := abs_ediv_sub_ediv_le hℓ (e := 1) (by exact_mod_cast hbc.2.2 ν)
      rwa [h1, Nat.cast_one] at this
  obtain ⟨c, hc, hac, hch⟩ := hA a ha
  exact ⟨_, ⟨c, hc, rfl⟩, fun ν ↦ abs_ediv_sub_ediv_le hℓ (hac ν), key c hch⟩

/-! ### (b-i): components lie near their cores -/

/-- **A component of an anchored set lies near the core cells it contains** ((b-i)): every cell
of the component of `k` in an `R`-anchored set is within `R` of a core cell of that component. -/
theorem cellComponent_subset_cellNbhdSet {R : ℕ} {C Y : Set (ι → ℤ)} (hY : IsAnchored R C Y)
    {k : ι → ℤ} (hk : k ∈ Y) :
    cellComponent Y k ⊆ cellNbhdSet R (C ∩ cellComponent Y k) := by
  intro x hx
  obtain ⟨c, hc, hd, hch⟩ := hY x (CellChain.mem hk hx)
  exact ⟨c, ⟨hc, CellChain.trans hx hch⟩, hd⟩

/-- **The radius of a step** (from (G1)): seeds `(π Z₀)^{~10}` of `e`-anchored old components,
coarsened by `ℓ`, are `(10 + ⌈e/ℓ⌉)`-anchored; creation seeds `W^{~6}` are `6`-anchored; box
steps need `99`. -/
def stepRadius (ℓ e : ℕ) : ℕ :=
  max 99 (10 + (e + ℓ - 1) / ℓ)

/-- **The radius stays at most `109`** ((b-i) with [CA]'s constant): along coarsening ratios
`ℓ_n ∈ {1, L}`, `L ≥ 5`, never two consecutive `1`s, radii with `e_{n+1} ≤ stepRadius ℓ_n e_n`
and `e_0 ≤ 99` satisfy `e_n ≤ 109`, and `e_n ≤ 99` whenever the next ratio is `1`. -/
theorem stepRadius_le_109 {ℓ e : ℕ → ℕ} {L : ℕ} (hL : 5 ≤ L) (hℓ : ∀ n, ℓ n = 1 ∨ ℓ n = L)
    (hℓ1 : ∀ n, ℓ n = 1 → ℓ (n + 1) = L) (he0 : e 0 ≤ 99)
    (he : ∀ n, e (n + 1) ≤ stepRadius (ℓ n) (e n)) (n : ℕ) :
    e n ≤ 109 ∧ (ℓ n = 1 → e n ≤ 99) := by
  induction n with
  | zero => exact ⟨he0.trans (by norm_num), fun _ ↦ he0⟩
  | succ n ih =>
    rcases hℓ n with h1 | hLn
    · -- `ℓ_n = 1`: the radius grows by at most `10`, and the next ratio is `L`
      have hn := ih.2 h1
      have hstep := he n
      rw [stepRadius, h1, Nat.add_sub_cancel, Nat.div_one] at hstep
      refine ⟨hstep.trans (max_le (by norm_num) (by omega)), fun h ↦ ?_⟩
      have := hℓ1 n h1
      omega
    · -- `ℓ_n = L ≥ 5`: the radius returns to `99`
      have hstep := he n
      rw [stepRadius, hLn] at hstep
      have hdiv : (e n + L - 1) / L ≤ 89 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have := ih.1
        omega
      have h99 : e (n + 1) ≤ 99 := hstep.trans (max_le le_rfl (by omega))
      exact ⟨h99.trans (by norm_num), fun _ ↦ h99⟩

/-! ### (b-ii): the volume bound -/

/-- **A finite set within `R` of a finite core** has at most `(2R + 1)^d` cells per core cell. -/
theorem card_le_of_subset_cellNbhdSet [Fintype ι] {R : ℕ}
    {Z C : Finset (ι → ℤ)} (h : (Z : Set (ι → ℤ)) ⊆ cellNbhdSet R (C : Set (ι → ℤ))) :
    Z.card ≤ (2 * R + 1) ^ Fintype.card ι * C.card := by
  classical
  have hsub : Z ⊆ C.biUnion fun c ↦ Fintype.piFinset fun ν ↦ Finset.Icc (c ν - R) (c ν + R) := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := h hx
    refine Finset.mem_biUnion.2 ⟨c, hc, Fintype.mem_piFinset.2 fun ν ↦ ?_⟩
    have := hxc ν
    rw [abs_le] at this
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcard (c : ι → ℤ) : (Fintype.piFinset fun ν ↦ Finset.Icc (c ν - R) (c ν + R)).card =
      (2 * R + 1) ^ Fintype.card ι := by
    have hν : ∀ ν, (Finset.Icc (c ν - R) (c ν + R)).card = 2 * R + 1 := fun ν ↦ by
      rw [Int.card_Icc]; omega
    rw [Fintype.card_piFinset]
    simp only [hν, Finset.prod_const, Finset.card_univ]
  calc Z.card ≤ (C.biUnion fun c ↦ Fintype.piFinset fun ν ↦
        Finset.Icc (c ν - R) (c ν + R)).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C, (Fintype.piFinset fun ν ↦ Finset.Icc (c ν - R) (c ν + R)).card :=
        Finset.card_biUnion_le
    _ = ∑ _c ∈ C, (2 * R + 1) ^ Fintype.card ι := Finset.sum_congr rfl fun c _ ↦ hcard c
    _ = (2 * R + 1) ^ Fintype.card ι * C.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The volume bound** ((b-ii)): a finite set within `R` of a finite core `𝒞` has
`|Z| ≤ (2R + 1)^d 3^d (d′(𝒞) + 1)`. -/
theorem card_le_mul_cellLinearSize_add_one [Fintype ι] {R : ℕ}
    {Z C : Finset (ι → ℤ)} (h : (Z : Set (ι → ℤ)) ⊆ cellNbhdSet R (C : Set (ι → ℤ))) :
    (Z.card : ENNReal) ≤ (2 * R + 1) ^ Fintype.card ι * 3 ^ Fintype.card ι *
      (cellLinearSize C + 1) := by
  have h1 : (Z.card : ENNReal) ≤ (2 * R + 1) ^ Fintype.card ι * C.card := by
    exact_mod_cast card_le_of_subset_cellNbhdSet h
  have h2 : (C.card : ENNReal) ≤ 3 ^ Fintype.card ι * (cellLinearSize C + 1) :=
    EuclideanSpace.card_le_three_pow_mul_treeLength_add_one Set.univ C
  rw [mul_assoc]
  exact h1.trans (by gcongr)

end LatticeGauge.LargeField
