/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Configuration
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.BoxPoincare
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import GibbsMeasure.Specification.RandomField.CompatibleCells

/-!
# Lifts of configurations to `ℤᵈ`

Let `φ : ℤᵈ → Y` send the unit steps to the steps `e'` of `Y` (the covering of a torus `ℤᵈ ⧸ Γ`,
or of a product of a torus with a time group). A **lift** of a configuration `c` of `Y` on a set
`B₁` of `k`-cells and a set `B₂` of `(k + 1)`-cells of `ℤᵈ` ([LP1, eq:slab-local-lift]) is a real
`k`-cochain `Â` of `ℤᵈ` with the phases of `c` on `B₁` and the field strength of `c` on `B₂`, both
read through `φ` (`IsLiftOn`):

`Â(b) ≡ A(φ b) mod r` (`b ∈ B₁`), `(d Â)(σ) = F(c)(φ σ)` (`σ ∈ B₂`).

Every configuration has a lift on all of `ℤᵈ`: for a representative `(A, z)` the integer cochain
`z ∘ φ` is closed, hence `d m` (the Poincaré lemma), and `A ∘ φ + r m` is a lift
(`exists_isLiftOn_univ`). Two lifts on `ℤᵈ` differ by `r d λ`, `λ` an integer cochain
(`IsLiftOn.exists_eq_add_mul_coboundary`), and on a box of `ℤᵈ` a lift of degree `1` is the
restriction of a lift on `ℤᵈ` (`exists_isLiftOn_univ_eq_on_boxCells`, the box Poincaré lemma).

A function `G` of the real potentials of `ℤᵈ` invariant under the integer gauge transformations
`Â ↦ Â + r d λ` therefore has a value on the configurations of `Y`, its value at any lift
(`liftRead`, `liftRead_eq`). If `G` reads only the links of a box, its value is `G` at any lift
on the box (`liftRead_eq_of_isLiftOn_boxCells`): this is the evaluation of a local observable at a
local lift of [LP1, §4.1], independent of the lift.

## Main definitions

* `AbelianGauge.IsLiftOn φ c B₁ B₂ Â`.
* `AbelianGauge.liftRead φ G c`: the value of `G` at a lift of `c` on `ℤᵈ`.

## Main results

* `AbelianGauge.exists_isLiftOn_univ`, `AbelianGauge.IsLiftOn.add_mul_coboundary`,
  `AbelianGauge.IsLiftOn.exists_eq_add_mul_coboundary`.
* `AbelianGauge.exists_isLiftOn_univ_eq_on_boxCells`.
* `AbelianGauge.liftRead_eq`, `AbelianGauge.liftRead_eq_of_isLiftOn_boxCells`,
  `AbelianGauge.liftRead_add_eq_of_phase_eq_zero` (a flat background with no phases on the box).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.1 (subsec:slab-local, eq:slab-local-lift), §7.1 (the box Poincaré argument).
-/

@[expose] public section

noncomputable section

open CubicalCochain CubicalCell Set

namespace AbelianGauge

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {Y : Type*} [AddCommGroup Y] {e' : ι → Y}
  {r : ℝ} {k : ℕ}

/-! ### Lifts -/

/-- **A lift of a configuration on a set of cells** ([LP1, eq:slab-local-lift]): a real `k`-cochain
`Â` of `ℤᵈ` with the phases of `c` on the `k`-cells `B₁` and the field strength of `c` on the
`(k + 1)`-cells `B₂`, read through `φ`. -/
def IsLiftOn (φ : (ι → ℤ) → Y) (c : Configuration e' r k) (B₁ : Set (CubicalCell (ι → ℤ) ι k))
    (B₂ : Set (CubicalCell (ι → ℤ) ι (k + 1))) (Â : CubicalCell (ι → ℤ) ι k → ℝ) : Prop :=
  (∀ b ∈ B₁, (Â b : AddCircle r) = phase e' r k c ⟨φ b.site, b.dirs⟩) ∧
    ∀ σ ∈ B₂, coboundary (fun i ↦ Pi.single i 1) k Â σ = fieldStrength e' r k c ⟨φ σ.site, σ.dirs⟩

theorem IsLiftOn.mono {φ : (ι → ℤ) → Y} {c : Configuration e' r k}
    {B₁ B₁' : Set (CubicalCell (ι → ℤ) ι k)} {B₂ B₂' : Set (CubicalCell (ι → ℤ) ι (k + 1))}
    {Â : CubicalCell (ι → ℤ) ι k → ℝ} (h : IsLiftOn φ c B₁ B₂ Â) (h₁ : B₁' ⊆ B₁)
    (h₂ : B₂' ⊆ B₂) : IsLiftOn φ c B₁' B₂' Â :=
  ⟨fun b hb ↦ h.1 b (h₁ hb), fun σ hσ ↦ h.2 σ (h₂ hσ)⟩

omit [LinearOrder ι] [Fintype ι] in
theorem coe_mul_intCast_eq_zero (m : ℤ) : ((r * m : ℝ) : AddCircle r) = 0 :=
  (AddCircle.coe_eq_zero_iff r).2 ⟨m, by rw [zsmul_eq_mul, mul_comm]⟩

/-- **Every configuration has a lift on `ℤᵈ`**: for a representative `(A, z)`, `z ∘ φ = d m` by the
Poincaré lemma and `A ∘ φ + r m` is a lift. -/
theorem exists_isLiftOn_univ {φ : (ι → ℤ) → Y} (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e' i)
    (c : Configuration e' r k) : ∃ Â, IsLiftOn φ c univ univ Â := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    have hz : coboundary (fun i ↦ Pi.single i 1) (k + 1)
        (fun σ : CubicalCell (ι → ℤ) ι (k + 1) ↦
          (z : CubicalCell Y ι (k + 1) → ℤ) ⟨φ σ.site, σ.dirs⟩) = 0 := by
      rw [coboundary_comp hφ, mem_cocycles_iff.1 z.2]
      rfl
    obtain ⟨m, hm⟩ := exists_coboundary_eq hz
    refine ⟨fun b ↦ A ⟨φ b.site, b.dirs⟩ + r * m b, fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
    · rw [phase_mk, AddCircle.coe_add, coe_mul_intCast_eq_zero, add_zero]
    · have h1 := coboundary_comp (R := ℝ) (k := k) hφ A
      have h2 := coboundary_mul_intCast (e := fun i ↦ (Pi.single i 1 : ι → ℤ)) (r := r) m
      have hsplit : (fun b : CubicalCell (ι → ℤ) ι k ↦ A ⟨φ b.site, b.dirs⟩ + r * m b) =
          (fun b ↦ A ⟨φ b.site, b.dirs⟩) + fun b ↦ r * m b := rfl
      rw [hsplit, map_add, Pi.add_apply, h1, h2, hm, fieldStrength_mk, Pi.add_apply]

/-- **An integer gauge transformation of a lift is a lift**: `Â + r d λ`. -/
theorem IsLiftOn.add_mul_coboundary {φ : (ι → ℤ) → Y} {c : Configuration e' r (k + 1)}
    {B₁ : Set (CubicalCell (ι → ℤ) ι (k + 1))} {B₂ : Set (CubicalCell (ι → ℤ) ι (k + 1 + 1))}
    {Â : CubicalCell (ι → ℤ) ι (k + 1) → ℝ} (h : IsLiftOn φ c B₁ B₂ Â)
    (l : CubicalCell (ι → ℤ) ι k → ℤ) :
    IsLiftOn φ c B₁ B₂ (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) k l b) := by
  refine ⟨fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [Pi.add_apply, AddCircle.coe_add, coe_mul_intCast_eq_zero, add_zero, h.1 b hb]
  · rw [map_add, Pi.add_apply, coboundary_mul_intCast, coboundary_coboundary, h.2 σ hσ]
    simp

/-- **Two lifts on `ℤᵈ` differ by an integer gauge transformation** `r d λ`: their difference is
`r` times a closed integer cochain, which is exact on `ℤᵈ`. -/
theorem IsLiftOn.exists_eq_add_mul_coboundary (hr : r ≠ 0) {φ : (ι → ℤ) → Y}
    {c : Configuration e' r (k + 1)} {Â Â' : CubicalCell (ι → ℤ) ι (k + 1) → ℝ}
    (h : IsLiftOn φ c univ univ Â) (h' : IsLiftOn φ c univ univ Â') :
    ∃ l : CubicalCell (ι → ℤ) ι k → ℤ,
      Â' = Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) k l b := by
  have hph : ∀ b, ((Â' b - Â b : ℝ) : AddCircle r) = 0 := fun b ↦ by
    rw [AddCircle.coe_sub, h.1 b (mem_univ b), h'.1 b (mem_univ b), sub_self]
  choose n hn using fun b ↦ (AddCircle.coe_eq_zero_iff r).1 (hph b)
  have hdiff : Â' = Â + fun b ↦ r * (n b : ℝ) := funext fun b ↦ by
    have := hn b
    rw [zsmul_eq_mul] at this
    simp only [Pi.add_apply]
    linarith
  have hcl : coboundary (fun i ↦ Pi.single i 1) (k + 1) n = 0 := by
    funext σ
    have hσ := congrFun (congrArg (coboundary (fun i ↦ (Pi.single i 1 : ι → ℤ)) (k + 1)) hdiff) σ
    rw [map_add, Pi.add_apply, h'.2 σ (mem_univ σ), h.2 σ (mem_univ σ),
      coboundary_mul_intCast] at hσ
    have h0 : r * ((coboundary (fun i ↦ Pi.single i 1) (k + 1) n σ : ℤ) : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h0).resolve_left hr
  obtain ⟨l, hl⟩ := exists_coboundary_eq hcl
  exact ⟨l, by rw [hdiff, hl]⟩

/-! ### Lifts on a box -/

omit [Fintype ι] in
theorem mem_boxCells_coordFrame_iff {lo hi : ι → ℤ} {c : CubicalCell (ι → ℤ) ι k} [Fintype ι] :
    c ∈ boxCells coordFrame lo hi k ↔ ∀ μ, lo μ < 2 * c.site μ ∧
      2 * (c.site μ + if μ ∈ (c.dirs : Finset ι) then 1 else 0) < hi μ := by
  refine forall_congr' fun μ ↦ ?_
  change lo μ < 2 * cellMin (coordFrame μ) c ∧ 2 * cellMax (coordFrame μ) c < hi μ ↔ _
  rw [cellMin_coordFrame, cellMax_coordFrame]

/-- **A lift of degree `1` on a box is the restriction of a lift on `ℤᵈ`** ([LP1, §4.1]): the
difference with a lift on `ℤᵈ` is `r` times an integer cochain closed on the box, an integer
coboundary on the box by the box Poincaré lemma. -/
theorem exists_isLiftOn_univ_eq_on_boxCells (hr : r ≠ 0) {φ : (ι → ℤ) → Y}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e' i) {c : Configuration e' r 1} {lo hi : ι → ℤ}
    {Ã : CubicalCell (ι → ℤ) ι 1 → ℝ}
    (h : IsLiftOn φ c (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2) Ã) :
    ∃ Â, IsLiftOn φ c univ univ Â ∧ ∀ b ∈ boxCells coordFrame lo hi 1, Â b = Ã b := by
  classical
  obtain ⟨Â₀, h₀⟩ := exists_isLiftOn_univ hφ c
  have hph : ∀ b ∈ boxCells coordFrame lo hi 1, ((Ã b - Â₀ b : ℝ) : AddCircle r) = 0 :=
    fun b hb ↦ by rw [AddCircle.coe_sub, h.1 b hb, h₀.1 b (mem_univ b), sub_self]
  set n : CubicalCell (ι → ℤ) ι 1 → ℤ := fun b ↦
    if hb : b ∈ boxCells coordFrame lo hi 1 then
      ((AddCircle.coe_eq_zero_iff r).1 (hph b hb)).choose else 0 with hn
  have hnb : ∀ b ∈ boxCells coordFrame lo hi 1, r * (n b : ℝ) = Ã b - Â₀ b := fun b hb ↦ by
    have h' := ((AddCircle.coe_eq_zero_iff r).1 (hph b hb)).choose_spec
    rw [zsmul_eq_mul] at h'
    rw [hn]
    dsimp only
    rw [dite_eq_left hb, mul_comm]
    exact h'
  -- the four links of a box plaquette are box links
  have hlinks : ∀ (x : ι → ℤ) (μ ν : ι) (hμν : μ < ν),
      plaquetteEquiv (x, ⟨(μ, ν), hμν⟩) ∈ boxCells coordFrame lo hi 2 →
      linkEquiv (x, μ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (x + Pi.single μ 1, ν) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (x + Pi.single ν 1, μ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (x, ν) ∈ boxCells coordFrame lo hi 1 := by
    intro x μ ν hμν hσ
    rw [mem_boxCells_coordFrame_iff] at hσ
    have hs : (plaquetteEquiv (x, ⟨(μ, ν), hμν⟩) : CubicalCell (ι → ℤ) ι 2).site = x := rfl
    simp only [hs, mem_dirs_plaquetteEquiv] at hσ
    have key : ∀ i, lo i < 2 * x i ∧
        2 * (x i + (if i = μ then 1 else 0) + (if i = ν then 1 else 0)) < hi i := by
      intro i
      have := hσ i
      by_cases hiμ : i = μ
      · subst hiμ
        simp only [true_or, ite_true, hμν.ne, ite_false, add_zero] at this ⊢
        omega
      · by_cases hiν : i = ν
        · subst hiν
          simp only [hiμ, or_true, ite_true, ite_false, add_zero] at this ⊢
          omega
        · simp only [hiμ, hiν, or_self, ite_false, add_zero] at this ⊢
          omega
    have hsl : ∀ y : ι → ℤ, ∀ ρ, (linkEquiv (y, ρ) : CubicalCell (ι → ℤ) ι 1).site = y :=
      fun _ _ ↦ rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_boxCells_coordFrame_iff] <;> intro i <;>
      simp only [hsl, mem_dirs_linkEquiv, Pi.add_apply, Pi.single_apply] <;> have := key i <;>
      split_ifs at this ⊢ <;> omega
  have hclosed : ∀ σ ∈ boxCells coordFrame lo hi 2,
      coboundary (fun i ↦ Pi.single i 1) 1 n σ = 0 := by
    intro σ hσ
    obtain ⟨⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩, rfl⟩ := plaquetteEquiv.surjective σ
    obtain ⟨h1, h2, h3, h4⟩ := hlinks x μ ν hμν hσ
    have hÃ := h.2 _ hσ
    have hÂ := h₀.2 (plaquetteEquiv (x, ⟨(μ, ν), hμν⟩)) (mem_univ _)
    rw [coboundary_one_apply _ x hμν] at hÃ hÂ ⊢
    have key : r * ((n (linkEquiv (x, μ)) + n (linkEquiv (x + Pi.single μ 1, ν)) -
        n (linkEquiv (x + Pi.single ν 1, μ)) - n (linkEquiv (x, ν)) : ℤ) : ℝ) = 0 := by
      push_cast
      rw [mul_sub, mul_sub, mul_add, hnb _ h1, hnb _ h2, hnb _ h3, hnb _ h4]
      linarith
    exact_mod_cast (mul_eq_zero.1 key).resolve_left hr
  set a : ι → ℤ := fun μ ↦ lo μ / 2 + 1
  set b : ι → ℤ := fun μ ↦ (hi μ - 1) / 2
  have hbox : ∀ {j : ℕ} (c : CubicalCell (ι → ℤ) ι j), c ∈ boxCells coordFrame lo hi j ↔
      ∀ i, a i ≤ c.site i ∧ c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i := by
    intro j c
    rw [mem_boxCells_coordFrame_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [a, b]
    omega
  obtain ⟨l, hl⟩ := exists_coboundary_eq_on_box (R := ℤ) a b
    (u := n) fun σ hσ ↦ hclosed σ ((hbox σ).2 hσ)
  refine ⟨Â₀ + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b,
    h₀.add_mul_coboundary l, fun b' hb' ↦ ?_⟩
  rw [Pi.add_apply, hl b' ((hbox b').1 hb'), hnb b' hb']
  ring

/-! ### Reading gauge invariant functions on configurations -/

/-- **The value of a function of the potentials of `ℤᵈ` on a configuration**: its value at a lift
on `ℤᵈ` (a choice; independent of it for gauge invariant `G`, `liftRead_eq`). -/
def liftRead {E : Type*} (φ : (ι → ℤ) → Y) (G : (CubicalCell (ι → ℤ) ι k → ℝ) → E)
    (c : Configuration e' r k) : E :=
  G (Classical.epsilon (IsLiftOn φ c univ univ))

/-- **The reading of a gauge invariant function is its value at any lift** on `ℤᵈ`. -/
theorem liftRead_eq {E : Type*} (hr : r ≠ 0) {φ : (ι → ℤ) → Y}
    {G : (CubicalCell (ι → ℤ) ι (k + 1) → ℝ) → E}
    (hG : ∀ Â (l : CubicalCell (ι → ℤ) ι k → ℤ),
      G (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) k l b) = G Â)
    {c : Configuration e' r (k + 1)} {Â : CubicalCell (ι → ℤ) ι (k + 1) → ℝ}
    (hÂ : IsLiftOn φ c univ univ Â) : liftRead φ G c = G Â := by
  have hε : IsLiftOn φ c univ univ (Classical.epsilon (IsLiftOn φ c univ univ)) :=
    Classical.epsilon_spec ⟨Â, hÂ⟩
  obtain ⟨l, hl⟩ := hε.exists_eq_add_mul_coboundary hr hÂ
  rw [liftRead, hl, hG]

/-- **The reading of a local observable is its value at a local lift** ([LP1, §4.1]): for `G`
gauge invariant and reading only the links of a box, `liftRead φ G c = G Ã` for every lift `Ã` of
`c` on the box. -/
theorem liftRead_eq_of_isLiftOn_boxCells {E : Type*} (hr : r ≠ 0) {φ : (ι → ℤ) → Y}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e' i) {G : (CubicalCell (ι → ℤ) ι 1 → ℝ) → E}
    (hG : ∀ Â (l : CubicalCell (ι → ℤ) ι 0 → ℤ),
      G (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) = G Â)
    {lo hi : ι → ℤ}
    (hloc : ∀ Â Â', (∀ b ∈ boxCells coordFrame lo hi 1, Â b = Â' b) → G Â = G Â')
    {c : Configuration e' r 1} {Ã : CubicalCell (ι → ℤ) ι 1 → ℝ}
    (hÃ : IsLiftOn φ c (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2) Ã) :
    liftRead φ G c = G Ã := by
  obtain ⟨Â, hÂ, hÂÃ⟩ := exists_isLiftOn_univ_eq_on_boxCells hr hφ hÃ
  rw [liftRead_eq hr hG hÂ]
  exact hloc Â Ã hÂÃ

/-- **A flat background invisible on a box does not change a local reading**: if `β` has zero
field strength and zero phases on the links of the box read by `G`, then `G` reads the same value
on `c + β` as on `c` (a lift of `c` is a lift of `c + β` on the box). -/
theorem liftRead_add_eq_of_phase_eq_zero {E : Type*} (hr : r ≠ 0) {φ : (ι → ℤ) → Y}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e' i) {G : (CubicalCell (ι → ℤ) ι 1 → ℝ) → E}
    (hG : ∀ Â (l : CubicalCell (ι → ℤ) ι 0 → ℤ),
      G (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) = G Â)
    {lo hi : ι → ℤ}
    (hloc : ∀ Â Â', (∀ b ∈ boxCells coordFrame lo hi 1, Â b = Â' b) → G Â = G Â')
    {β : Configuration e' r 1} (hβF : fieldStrength e' r 1 β = 0)
    (hβ : ∀ b ∈ boxCells coordFrame lo hi 1, phase e' r 1 β ⟨φ b.site, b.dirs⟩ = 0)
    (c : Configuration e' r 1) : liftRead φ G (c + β) = liftRead φ G c := by
  obtain ⟨Â, hÂ⟩ := exists_isLiftOn_univ hφ c
  have hβÂ : IsLiftOn φ (c + β) (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2) Â :=
    ⟨fun b hb ↦ by rw [map_add, Pi.add_apply, hβ b hb, add_zero]; exact hÂ.1 b (mem_univ b),
      fun σ _ ↦ by rw [map_add, hβF, add_zero]; exact hÂ.2 σ (mem_univ σ)⟩
  rw [liftRead_eq_of_isLiftOn_boxCells hr hφ hG hloc hβÂ, liftRead_eq hr hG hÂ]

end AbelianGauge
