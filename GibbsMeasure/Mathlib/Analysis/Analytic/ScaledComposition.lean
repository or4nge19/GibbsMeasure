/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Compositions of many maps with summable defects

Let `T j : E (j + 1) → E j`, `j < K`, be maps between normed spaces (the coarsening steps of a
tower, in scaled norms). Assume each is analytic on the ball of radius `r` and satisfies
`‖T j x‖ ≤ (1 + a j ‖x‖) ‖x‖` there. Then the composite `T 0 ∘ ⋯ ∘ T (K - 1)` (`composeSteps`)
behaves as follows (`analyticOnNhd_composeSteps`):
* it is analytic on the ball of radius `r e^{-r S} / 2`, where `S ≥ ∑_{j < K} a j`;
* it is bounded there by `‖composeSteps K x‖ ≤ e^{r S} ‖x‖`.

The radius and the constant depend on `K` only through `S`. So they are uniform in the number of
steps when the defects are summable.

The same holds for the iterates from the finest level, `T j : E j → E (j + 1)`,
`G (j + 1) = T j ∘ G j` (`iterSteps`, `analyticOnNhd_iterSteps`): every `G j`, `j ≤ K`, is analytic
on the same ball and bounded by `e^{r S} ‖x‖`; so is the hierarchy `x ↦ (P j (G j x))_{0 < j ≤ K}`
read through maps of norm at most `1` (`analyticOnNhd_pi_iterSteps`), the constraint of the
averages of all levels on nested domains.

This is the generic multiscale step behind constants uniform in `k` for `M^k`. In T. Bałaban's
scaled norms the defects decay geometrically in the level gap: for a field with
`|A| < B₁ (α₀ + α₁) (L^j η)⁻¹` on `Ω_j`, the contour logarithms of the `n`-th level are bounded by
`4 d B₁ (α₀ + α₁) L^{n + 1 - j}` (CMP 99 (1985), 75, (1.71)) and their sum by `16 d B₁ (α₀ + α₁)`
uniformly in `j` ((1.72)–(1.73)). Those bounds rest on the averaging operations of CMP 98
(1985), §C–§D ((105)–(108), (130)) and on the bounds (1.69) of Theorem 4; they are not proved
here.
-/

@[expose] public section

open Metric Finset Filter Topology

universe u

/-- Analytic composition through varying spaces, with the exact product of the level
bounds. The predicates allow a local chart's reconstruction condition to propagate. -/
theorem analyticOnNhd_of_sequence {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {K : ℕ} (f : (j : ℕ) → E (j + 1) → E j) (g : (j : ℕ) → X → E j)
    (Q : ℕ → X → Prop) {r : ℝ} (hr : 0 < r) (C : ℕ → ℝ)
    (hC : ∀ j < K, 1 ≤ C j)
    (hf : ∀ j < K, AnalyticOnNhd 𝕜 (f j) (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball 0 r, ‖f j z‖ ≤ C j * ‖z‖)
    (htop : AnalyticOnNhd 𝕜 (g K) (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball 0 r, ‖g K x‖ ≤ ‖x‖ ∧ Q K x)
    (hcomp : ∀ j < K, ∀ x, Q (j + 1) x → ‖g (j + 1) x‖ < r →
      g j x = f j (g (j + 1) x) ∧ Q j x) :
    ∀ i ≤ K, AnalyticOnNhd 𝕜 (g i) (Metric.ball 0 (r / ∏ j ∈ Ico i K, C j)) ∧
      ∀ x ∈ Metric.ball 0 (r / ∏ j ∈ Ico i K, C j),
        ‖g i x‖ ≤ (∏ j ∈ Ico i K, C j) * ‖x‖ ∧ Q i x := by
  have hpos (i : ℕ) : 0 < ∏ j ∈ Ico i K, C j :=
    prod_pos fun j hj ↦ lt_of_lt_of_le zero_lt_one (hC j (mem_Ico.1 hj).2)
  have H : ∀ k i, i + k = K →
      AnalyticOnNhd 𝕜 (g i) (Metric.ball 0 (r / ∏ j ∈ Ico i K, C j)) ∧
        ∀ x ∈ Metric.ball 0 (r / ∏ j ∈ Ico i K, C j),
          ‖g i x‖ ≤ (∏ j ∈ Ico i K, C j) * ‖x‖ ∧ Q i x := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi' : i = K := by omega
      subst i
      simp only [Ico_self, prod_empty, div_one, one_mul]
      exact htop
    | succ k ih =>
      intro i hi
      have hiK : i < K := by omega
      obtain ⟨han, hb⟩ := ih (i + 1) (by omega)
      have hprod : ∏ j ∈ Ico i K, C j = C i * ∏ j ∈ Ico (i + 1) K, C j :=
        prod_eq_prod_Ico_succ_bot hiK C
      have hrad : r / (∏ j ∈ Ico i K, C j) ≤ r / (∏ j ∈ Ico (i + 1) K, C j) := by
        apply div_le_div_of_nonneg_left hr.le (hpos _)
        rw [hprod]
        exact le_mul_of_one_le_left (hpos _).le (hC i hiK)
      have hxk {x : X} (hx : x ∈ Metric.ball 0 (r / ∏ j ∈ Ico i K, C j)) :
          x ∈ Metric.ball 0 (r / ∏ j ∈ Ico (i + 1) K, C j) :=
        Metric.ball_subset_ball hrad hx
      have hgx {x : X} (hx : x ∈ Metric.ball 0 (r / ∏ j ∈ Ico i K, C j)) :
          ‖g (i + 1) x‖ < r := by
        refine (hb x (hxk hx)).1.trans_lt ?_
        have hn := (lt_div_iff₀ (hpos i)).1 (mem_ball_zero_iff.1 hx)
        have hp : ∏ j ∈ Ico (i + 1) K, C j ≤ ∏ j ∈ Ico i K, C j := by
          rw [hprod]
          exact le_mul_of_one_le_left (hpos _).le (hC i hiK)
        exact (mul_le_mul_of_nonneg_right hp (norm_nonneg x)).trans_lt (by nlinarith)
      have heq {x : X} (hx : x ∈ Metric.ball 0 (r / ∏ j ∈ Ico i K, C j)) :=
        hcomp i hiK x (hb x (hxk hx)).2 (hgx hx)
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ⟨?_, (heq hx).2⟩⟩
      · have hc := ((hf i hiK).1 _ (mem_ball_zero_iff.2 (hgx hx))).comp
          (f := g (i + 1)) (han x (hxk hx))
        apply hc.congr
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact (heq hy).1.symm
      · rw [(heq hx).1]
        exact ((hf i hiK).2 _ (mem_ball_zero_iff.2 (hgx hx))).trans
          ((mul_le_mul_of_nonneg_left (hb x (hxk hx)).1
            (lt_of_lt_of_le zero_lt_one (hC i hiK)).le).trans_eq (by rw [hprod]; ring))
  intro i hi
  exact H (K - i) i (Nat.add_sub_of_le hi)

/-- Summable defects bound the normalized products independently of depth. -/
theorem Real.prod_mul_one_add_le_pow_mul_exp {ε : ℕ → ℝ}
    (hε : ∀ j, 0 ≤ ε j) (hs : Summable ε) {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (i K : ℕ) :
    ∏ j ∈ Ico i K, (L * (1 + c * ε j)) ≤
      L ^ (K - i) * Real.exp (c * ∑' j, ε j) := by
  rw [prod_mul_distrib, prod_const, Nat.card_Ico]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hL _)
  refine (Real.prod_one_add_le_exp_sum _ (fun j ↦ mul_nonneg hc (hε j))).trans ?_
  apply Real.exp_le_exp.2
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ ↦ hε j)) hc

/-- With summable nonnegative defects, analytic composition has one radius and bound
after scaling by `L` at each level. The constants depend only on the sum of the defects. -/
theorem analyticOnNhd_of_sequence_of_summable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {K : ℕ} (f : (j : ℕ) → E (j + 1) → E j) (g : (j : ℕ) → X → E j)
    (Q : ℕ → X → Prop) {r L c : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hc : 0 ≤ c)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 ≤ ε j) (hs : Summable ε)
    (hf : ∀ j < K, AnalyticOnNhd 𝕜 (f j) (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball 0 r, ‖f j z‖ ≤ L * (1 + c * ε j) * ‖z‖)
    (htop : AnalyticOnNhd 𝕜 (g K) (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball 0 r, ‖g K x‖ ≤ ‖x‖ ∧ Q K x)
    (hcomp : ∀ j < K, ∀ x, Q (j + 1) x → ‖g (j + 1) x‖ < r →
      g j x = f j (g (j + 1) x) ∧ Q j x) :
    ∀ i ≤ K, AnalyticOnNhd 𝕜 (g i)
        (Metric.ball 0 (r / (L ^ (K - i) * Real.exp (c * ∑' j, ε j)))) ∧
      ∀ x ∈ Metric.ball 0 (r / (L ^ (K - i) * Real.exp (c * ∑' j, ε j))),
        ‖g i x‖ ≤ L ^ (K - i) * Real.exp (c * ∑' j, ε j) * ‖x‖ ∧ Q i x := by
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hC (j : ℕ) : 1 ≤ L * (1 + c * ε j) := by
    have hd : 0 ≤ c * ε j := mul_nonneg hc (hε j)
    nlinarith
  have H := analyticOnNhd_of_sequence f g Q hr (fun j ↦ L * (1 + c * ε j))
    (fun j _ ↦ hC j) hf htop hcomp
  intro i hi
  have hp := Real.prod_mul_one_add_le_pow_mul_exp hε hs hL₀.le hc i K
  have hrad : r / (L ^ (K - i) * Real.exp (c * ∑' j, ε j)) ≤
      r / ∏ j ∈ Ico i K, (L * (1 + c * ε j)) :=
    div_le_div_of_nonneg_left hr.le
      (prod_pos fun j _ ↦ lt_of_lt_of_le zero_lt_one (hC j)) hp
  refine ⟨fun x hx ↦ (H i hi).1 x (Metric.ball_subset_ball hrad hx), fun x hx ↦ ?_⟩
  have h := (H i hi).2 x (Metric.ball_subset_ball hrad hx)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg x)), h.2⟩

/-- The composite `T 0 ∘ T 1 ∘ ⋯ ∘ T (K - 1) : E K → E 0` of `K` steps. -/
def composeSteps {E : ℕ → Type*} (T : ∀ j, E (j + 1) → E j) : (K : ℕ) → E K → E 0
  | 0 => id
  | K + 1 => composeSteps T K ∘ T K

theorem composeSteps_succ {E : ℕ → Type*} (T : ∀ j, E (j + 1) → E j) (K : ℕ) (x : E (K + 1)) :
    composeSteps T (K + 1) x = composeSteps T K (T K x) :=
  rfl

/-- A chain of coarsening maps also splits at its coarsest step. -/
theorem composeSteps_succ_left {E : ℕ → Type*} (T : ∀ j, E (j + 1) → E j)
    (K : ℕ) (x : E (K + 1)) :
    composeSteps T (K + 1) x =
      T 0 (composeSteps (E := fun j ↦ E (j + 1)) (fun j ↦ T (j + 1)) K x) := by
  induction K with
  | zero => rfl
  | succ K ih => exact ih (T (K + 1) x)

/-- Compositions are unchanged by equal presentations of the spaces, steps and height. -/
theorem composeSteps_congr {E E' : ℕ → Type u} (hE : E = E')
    {T : ∀ j, E (j + 1) → E j} {T' : ∀ j, E' (j + 1) → E' j} (hT : HEq T T')
    {K K' : ℕ} (hK : K = K') {x : E K} {x' : E' K'} (hx : HEq x x') :
    HEq (composeSteps T K x) (composeSteps T' K' x') := by
  subst hE
  subst hK
  cases hT
  cases hx
  rfl

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)]

/-- The native chain has the exact product bound. This is the sequence theorem applied
to its suffixes, with no reconstruction condition. -/
theorem analyticOnNhd_composeSteps_of_norm_le (T : ∀ j, E (j + 1) → E j) (K : ℕ)
    {r : ℝ} (hr : 0 < r) (C : ℕ → ℝ) (hC : ∀ j < K, 1 ≤ C j)
    (hT : ∀ j < K, AnalyticOnNhd 𝕜 (T j) (ball 0 r) ∧
      ∀ x ∈ ball (0 : E (j + 1)) r, ‖T j x‖ ≤ C j * ‖x‖) :
    AnalyticOnNhd 𝕜 (composeSteps T K) (ball 0 (r / ∏ j ∈ range K, C j)) ∧
      ∀ x ∈ ball (0 : E K) (r / ∏ j ∈ range K, C j),
        ‖composeSteps T K x‖ ≤ (∏ j ∈ range K, C j) * ‖x‖ := by
  have hex : ∃ g : (j : ℕ) → E K → E j,
      (∀ x, g K x = x) ∧
      (∀ j < K, ∀ x, g j x = T j (g (j + 1) x)) ∧
      g 0 = composeSteps T K := by
    let g := fun j (x : E K) ↦ if h : j ≤ K then
      composeSteps (E := fun l ↦ E (j + l)) (fun l ↦ T (j + l)) (K - j)
        (cast (congrArg E (Nat.add_sub_cancel' h).symm) x) else 0
    have happ (r s : ℕ) (h : r = s) : HEq (T r) (T s) := by subst h; rfl
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x
      dsimp only [g]
      rw [dite_eq_left le_rfl]
      have key : ∀ (k : ℕ) (hk : k = 0) (e : E K = E (K + k)),
          composeSteps (E := fun l ↦ E (K + l)) (fun l ↦ T (K + l)) k (cast e x) = x := by
        intro k hk e
        subst hk
        rfl
      exact key _ (Nat.sub_self K) _
    · intro j hj x
      dsimp only [g]
      simp only [hj.le, Nat.succ_le_of_lt hj, ↓reduceDIte]
      let q := K - (j + 1)
      have he : K - j = q + 1 := by dsimp only [q]; omega
      let u : E (j + (q + 1)) := cast (congrArg E (by dsimp only [q]; omega)) x
      let u' : E ((j + 1) + q) := cast (congrArg E (by dsimp only [q]; omega)) x
      have hlead : composeSteps (E := fun l ↦ E (j + l)) (fun l ↦ T (j + l))
          (K - j) (cast (congrArg E (Nat.add_sub_cancel' hj.le).symm) x) =
          composeSteps (E := fun l ↦ E (j + l)) (fun l ↦ T (j + l)) (q + 1) u :=
        eq_of_heq (composeSteps_congr rfl HEq.rfl he
          ((cast_heq _ x).trans (cast_heq _ x).symm))
      have ht := composeSteps_succ_left (E := fun l ↦ E (j + l))
        (fun l ↦ T (j + l)) q u
      have htail : HEq
          (composeSteps (E := fun l ↦ E (j + (l + 1))) (fun l ↦ T (j + (l + 1))) q u)
          (composeSteps (E := fun l ↦ E ((j + 1) + l)) (fun l ↦ T ((j + 1) + l)) q u') := by
        apply composeSteps_congr (E := fun l ↦ E (j + (l + 1)))
          (E' := fun l ↦ E ((j + 1) + l)) (funext fun l ↦ congrArg E (by omega))
        · apply Function.hfunext rfl
          intro l l' hl
          cases hl
          exact happ _ _ (by omega)
        · rfl
        · exact (cast_heq _ x).trans (cast_heq _ x).symm
      exact hlead.trans (ht.trans (congrArg (T j) (eq_of_heq htail)))
    · funext x
      dsimp only [g]
      simp only [Nat.zero_le, ↓reduceDIte]
      apply eq_of_heq
      apply composeSteps_congr (funext fun l ↦ congrArg E (Nat.zero_add l))
      · apply Function.hfunext rfl
        intro l l' hl
        cases hl
        exact happ _ _ (Nat.zero_add l)
      · exact Nat.sub_zero K
      · exact cast_heq _ x
  obtain ⟨g, hgK, hg, hg₀⟩ := hex
  have H := analyticOnNhd_of_sequence T g (fun _ _ ↦ True) hr C hC hT
    (⟨by rw [show g K = id from funext hgK]; exact analyticOnNhd_id,
      fun x _ ↦ ⟨(congrArg norm (hgK x)).le, trivial⟩⟩)
    (fun j hj x _ _ ↦ ⟨hg j hj x, trivial⟩)
  simpa only [hg₀, Nat.Ico_zero_eq_range, and_true] using H 0 (Nat.zero_le K)

/-- **Compositions of many maps with summable defects**: analytic on a ball and linearly
bounded, with radius and constant depending on the number of steps only through `S`. -/
theorem analyticOnNhd_composeSteps (T : ∀ j, E (j + 1) → E j) {r : ℝ} (a : ℕ → ℝ) (hr : 0 < r)
    (ha : ∀ j, 0 ≤ a j) (hT : ∀ j, AnalyticOnNhd 𝕜 (T j) (ball 0 r))
    (hTb : ∀ j, ∀ x ∈ ball (0 : E (j + 1)) r, ‖T j x‖ ≤ (1 + a j * ‖x‖) * ‖x‖) :
    ∀ (K : ℕ) (S : ℝ), ∑ j ∈ range K, a j ≤ S →
      AnalyticOnNhd 𝕜 (composeSteps T K) (ball 0 (r * Real.exp (-(r * S)) / 2)) ∧
      ∀ x ∈ ball (0 : E K) (r * Real.exp (-(r * S)) / 2),
        ‖composeSteps T K x‖ ≤ Real.exp (r * S) * ‖x‖ := by
  intro K S hS
  have hC (j : ℕ) : 1 ≤ Real.exp (r * a j) :=
    Real.one_le_exp (mul_nonneg hr.le (ha j))
  have H := analyticOnNhd_composeSteps_of_norm_le T K hr (fun j ↦ Real.exp (r * a j))
    (fun j _ ↦ hC j) (fun j _ ↦ ⟨hT j, fun x hx ↦ ?_⟩)
  · have hprod : ∏ j ∈ range K, Real.exp (r * a j) ≤ Real.exp (r * S) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hS hr.le)
    have hp : 0 < ∏ j ∈ range K, Real.exp (r * a j) :=
      prod_pos fun j _ ↦ Real.exp_pos _
    have hrad : r * Real.exp (-(r * S)) / 2 ≤
        r / ∏ j ∈ range K, Real.exp (r * a j) := by
      calc r * Real.exp (-(r * S)) / 2 ≤ r * Real.exp (-(r * S)) := by
            nlinarith [Real.exp_pos (-(r * S))]
        _ = r / Real.exp (r * S) := by rw [Real.exp_neg, div_eq_mul_inv]
        _ ≤ r / ∏ j ∈ range K, Real.exp (r * a j) :=
          div_le_div_of_nonneg_left hr.le hp hprod
    exact ⟨fun x hx ↦ H.1 x (ball_subset_ball hrad hx), fun x hx ↦
      (H.2 x (ball_subset_ball hrad hx)).trans
        (mul_le_mul_of_nonneg_right hprod (norm_nonneg x))⟩
  · refine (hTb j x hx).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    have h := Real.add_one_le_exp (r * a j)
    nlinarith [ha j, mem_ball_zero_iff.1 hx]

/-! ### Iterates from the finest level -/

/-- The iterates `G 0 = id`, `G (j + 1) = T j ∘ G j : E 0 → E j` of steps `T j : E j → E (j + 1)`:
the averages of all levels of a field of the finest level `0`. -/
def iterSteps {E : ℕ → Type*} (T : ∀ j, E j → E (j + 1)) : (j : ℕ) → E 0 → E j
  | 0 => id
  | j + 1 => T j ∘ iterSteps T j

theorem iterSteps_succ {E : ℕ → Type*} (T : ∀ j, E j → E (j + 1)) (j : ℕ) (x : E 0) :
    iterSteps T (j + 1) x = T j (iterSteps T j x) :=
  rfl

/-- **All iterates of steps with summable defects**: if `S ≥ ∑_{j < K} a j`, every iterate
`G j`, `j ≤ K`, is analytic on the ball of radius `r e^{-r S} / 2` and bounded there by
`‖G j x‖ ≤ e^{r ∑_{i < j} a i} ‖x‖ ≤ e^{r S} ‖x‖`. The radius and the constant depend on the
number of steps only through `S`. -/
theorem analyticOnNhd_iterSteps (T : ∀ j, E j → E (j + 1)) {r : ℝ} (a : ℕ → ℝ) (hr : 0 < r)
    (ha : ∀ j, 0 ≤ a j) (hT : ∀ j, AnalyticOnNhd 𝕜 (T j) (ball 0 r))
    (hTb : ∀ j, ∀ x ∈ ball (0 : E j) r, ‖T j x‖ ≤ (1 + a j * ‖x‖) * ‖x‖) {K : ℕ} {S : ℝ}
    (hS : ∑ j ∈ range K, a j ≤ S) :
    ∀ j ≤ K, AnalyticOnNhd 𝕜 (iterSteps T j) (ball 0 (r * Real.exp (-(r * S)) / 2)) ∧
      ∀ x ∈ ball (0 : E 0) (r * Real.exp (-(r * S)) / 2),
        ‖iterSteps T j x‖ ≤ Real.exp (r * ∑ i ∈ range j, a i) * ‖x‖ := by
  have hS' {j : ℕ} (hj : j ≤ K) : ∑ i ∈ range j, a i ≤ S :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj)
      fun i _ _ ↦ ha i).trans hS
  intro j hj
  let F := fun l ↦ E (j - l)
  let f : (l : ℕ) → F (l + 1) → F l := fun l x ↦ if h : l < j then
    cast (congrArg E (show j - (l + 1) + 1 = j - l by omega))
      (T (j - (l + 1)) x) else 0
  let g : (l : ℕ) → E 0 → F l := fun l ↦ iterSteps T (j - l)
  have hcast {p q t : ℕ} (h : p = q) (u : E t → E p) {C : ℝ}
      (hu : AnalyticOnNhd 𝕜 u (ball 0 r) ∧
        ∀ x ∈ ball 0 r, ‖u x‖ ≤ C * ‖x‖) :
      AnalyticOnNhd 𝕜 (fun x ↦ cast (congrArg E h) (u x)) (ball 0 r) ∧
        ∀ x ∈ ball 0 r, ‖cast (congrArg E h) (u x)‖ ≤ C * ‖x‖ := by
    subst h
    exact hu
  have hheight {p q : ℕ} (h : p = q) (x : E 0) :
      HEq (iterSteps T p x) (iterSteps T q x) := by subst h; rfl
  have H := analyticOnNhd_of_sequence (𝕜 := 𝕜) (E := F) (K := j)
    f g (fun _ _ ↦ True) hr (fun l ↦ Real.exp (r * a (j - (l + 1))))
    (fun l _ ↦ Real.one_le_exp (mul_nonneg hr.le (ha _))) (by
      intro l hl
      dsimp only [f]
      simp only [dite_eq_left hl]
      apply hcast (show j - (l + 1) + 1 = j - l by omega) (T (j - (l + 1)))
      refine ⟨hT _, fun x hx ↦ (hTb _ x hx).trans ?_⟩
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      have hn := mem_ball_zero_iff.1 hx
      have he := Real.add_one_le_exp (r * a (j - (l + 1)))
      nlinarith [ha (j - (l + 1))]) (by
      change AnalyticOnNhd 𝕜 (iterSteps T (j - j)) (ball (0 : E 0) r) ∧
        ∀ x ∈ ball (0 : E 0) r, ‖iterSteps T (j - j) x‖ ≤ ‖x‖ ∧ True
      rw [Nat.sub_self]
      exact ⟨analyticOnNhd_id, fun _ _ ↦ ⟨le_rfl, trivial⟩⟩) (by
      intro l hl x _ _
      refine ⟨?_, trivial⟩
      dsimp only [g, f]
      rw [dite_eq_left hl]
      apply eq_of_heq
      exact (hheight (show j - l = j - (l + 1) + 1 by omega) x).trans
        (cast_heq _ _).symm)
  have hp : ∏ l ∈ Ico 0 j, Real.exp (r * a (j - (l + 1))) =
      Real.exp (r * ∑ l ∈ range j, a l) := by
    rw [Nat.Ico_zero_eq_range]
    have hsum : ∑ l ∈ range j, a (j - (l + 1)) = ∑ l ∈ range j, a l := by
      calc ∑ l ∈ range j, a (j - (l + 1)) = ∑ l ∈ range j, a (j - 1 - l) :=
            sum_congr rfl fun l _ ↦ congrArg a (by omega)
        _ = ∑ l ∈ range j, a l := Finset.sum_range_reflect a j
    rw [← Real.exp_sum, ← mul_sum, hsum]
  have hprod := H 0 (Nat.zero_le j)
  simp only [g, Nat.sub_zero, hp, and_true] at hprod
  have hrad : r * Real.exp (-(r * S)) / 2 ≤
      r / Real.exp (r * ∑ l ∈ range j, a l) := by
    calc r * Real.exp (-(r * S)) / 2 ≤ r * Real.exp (-(r * S)) := by
          nlinarith [Real.exp_pos (-(r * S))]
      _ = r / Real.exp (r * S) := by rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ r / Real.exp (r * ∑ l ∈ range j, a l) :=
          div_le_div_of_nonneg_left hr.le (Real.exp_pos _)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS' hj) hr.le))
  exact ⟨fun x hx ↦ hprod.1 x (ball_subset_ball hrad hx),
    fun x hx ↦ hprod.2 x (ball_subset_ball hrad hx)⟩

/-- **The hierarchy of averages** (the constraint on nested domains): the levels `0 < j ≤ K`
read through maps `P j` of norm at most `1` (the restriction to the layer of the level),
`x ↦ (P j (G j x))_j`, is analytic on the ball of radius `r e^{-r S} / 2` and bounded there by
`e^{r S} ‖x‖`. -/
theorem analyticOnNhd_pi_iterSteps {C : ℕ → Type*} [∀ j, NormedAddCommGroup (C j)]
    [∀ j, NormedSpace 𝕜 (C j)] (T : ∀ j, E j → E (j + 1)) (P : ∀ j, E j →L[𝕜] C j)
    (hP : ∀ j, ‖P j‖ ≤ 1) {r : ℝ} (a : ℕ → ℝ) (hr : 0 < r) (ha : ∀ j, 0 ≤ a j)
    (hT : ∀ j, AnalyticOnNhd 𝕜 (T j) (ball 0 r))
    (hTb : ∀ j, ∀ x ∈ ball (0 : E j) r, ‖T j x‖ ≤ (1 + a j * ‖x‖) * ‖x‖) (K : ℕ) {S : ℝ}
    (hS : ∑ j ∈ range K, a j ≤ S) :
    AnalyticOnNhd 𝕜 (fun x (j : Fin K) ↦ P (j + 1) (iterSteps T (j + 1) x))
        (ball 0 (r * Real.exp (-(r * S)) / 2)) ∧
      ∀ x ∈ ball (0 : E 0) (r * Real.exp (-(r * S)) / 2),
        ‖fun j : Fin K ↦ P (j + 1) (iterSteps T (j + 1) x)‖ ≤ Real.exp (r * S) * ‖x‖ := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun j _ ↦ ha j).trans hS
  have hit := analyticOnNhd_iterSteps T a hr ha hT hTb hS
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine analyticAt_pi_iff.2 fun j ↦ ?_
    exact (P (j + 1)).analyticAt _ |>.comp ((hit (j + 1) (by omega)).1 x hx)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    have hj := (hit (j + 1) (by omega)).2 x hx
    have hsum : ∑ i ∈ range (j + 1), a i ≤ S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun i _ _ ↦ ha i).trans hS
    calc ‖P (j + 1) (iterSteps T (j + 1) x)‖ ≤ ‖P (j + 1)‖ * ‖iterSteps T (j + 1) x‖ :=
          (P (j + 1)).le_opNorm _
      _ ≤ 1 * (Real.exp (r * ∑ i ∈ range (j + 1), a i) * ‖x‖) :=
          mul_le_mul (hP _) hj (norm_nonneg _) zero_le_one
      _ ≤ Real.exp (r * S) * ‖x‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum hr.le)) (norm_nonneg _)
