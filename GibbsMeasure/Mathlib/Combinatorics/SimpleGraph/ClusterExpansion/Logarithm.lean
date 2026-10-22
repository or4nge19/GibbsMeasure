/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Mayer
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The logarithm of a factorizing integral of an exponential

Let `𝔹` and `𝔸` be commutative complex Banach algebras with `‖1‖ = 1`, and let
`ℐ : 𝔹 →+ 𝔸` be additive, norm nonincreasing (`‖ℐ x‖ ≤ ‖x‖`), and multiplicative on products of
elements local in pairwise non-touching block sets, the locality being membership in a monotone
family `S` of closed complex subalgebras of `𝔹`. This is the abstract form of an integration over
fluctuation variables (a product measure, a Gaussian Berezin integral, or both) with values in
the even Grassmann algebra of the remaining generators, carrying a submultiplicative coefficient
norm.

Let local terms `V t ∈ S (sup t)` have nonempty supports in a block graph `H` of degree at most
`Δ` and obey `‖V t‖ ≤ H₀ e^{-(κ₁ + κ₀) d (sup t)}`, `H₀ ≤ 1`. The Mayer activities of
`f t = exp (V t) - 1`, integrated by `ℐ`, are the activities `K Y` of the gas of connected block
sets; its local terms `𝐄(X) = H.overlapGraph.localClusterSum id K Λ X` collect the clusters with
union `X`.

* consumed from `GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne`:
  `NormedSpace.norm_exp_sub_one_le` (`‖exp x - 1‖ ≤ e^{‖x‖} - 1`) and
  `NormedSpace.norm_exp_sub_one_le_two_mul` (`‖exp x - 1‖ ≤ 2 ‖x‖` for `‖x‖ ≤ 1`).
* `SimpleGraph.norm_map_mayerActivity_le'`: the integrated Mayer activity bound at the rate
  `κ₁ - 1`, `‖ℐ (mayerActivity Y)‖ ≤ 2 e^{1/2} q c₁ e^{-(κ₁ - 1) d Y}`, and
  `SimpleGraph.norm_map_mayerActivity_exp_sub_one_le` for the weights `exp (V t) - 1`.
* `SimpleGraph.mayerActivity_eq_sum_biUnion_eq`: on a connected block set `Y` the Mayer activity
  is the sum over all families of terms covering exactly `Y`
  (`SimpleGraph.connected_induce_clusterGraph_of_connected_biUnion`).
* `SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum`: under counting bounds
  `∑_{t, b ∈ sup t} e^{-κ₀ d (sup t)} ≤ K₀`, `∑_{Y ∈ Λ, v ∈ Y} e^{-κ₀ d Y} ≤ K₀`, the volume bound
  `#Y ≤ c₁ (d Y + 1)`, union estimates with constant `c₃`, `q c₁ ≤ 1/2`
  (`q = 2 H₀ K₀ e^{κ₁ c₃}`), `κ' + κ₀ + θ ≤ κ₁ - 1` and the small-budget condition
  `ε (2 K₀) e^{θ + κ' c₃} (Δ + 1) c₁ ≤ θ` (`ε = 2 e^{1/2} q c₁`):
  `ℐ (exp ∑_t V t) = exp ∑_X 𝐄(X)`, every series `∑ₙ ‖localClusterTerm X n‖` defining `𝐄(X)`
  converges, and `‖𝐄(X)‖ ≤ 2 ε K₀ e^θ e^{-κ' d X}` for nonempty `X`.
* `SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six`: the constants of the
  nonlinear renormalization step (degree `≤ 6`, union constant `3`, loss `θ = 1`),
  `‖𝐄(X)‖ ≤ 14 c_X² K₀² e^{3κ} H_cl e^{-(κ - 5κ₀ - 4) d X}`.
* `SimpleGraph.tsum_norm_localClusterTerm_mayer_add_le` and
  `SimpleGraph.tsum_norm_localClusterTerm_mayer_add_le_of_degree_le_six`: the terms of order
  `> N` of `𝐄(X)` have norms summing to at most `2^{-N}` times the bound, under the small-budget
  condition for doubled activities (implied by the smallness of the degree-six statement).
* `SimpleGraph.norm_sub_sum_localClusterTerm_expSubOneTaylor_le` and its degree-six form: the
  **polynomial approximants** `𝐄_N(X) = ∑_{n ≤ N} 𝐄ₙ(K_N)(X)`, `K_N` the integrated Mayer
  activities of the Taylor polynomials `p_N(V) = ∑_{1 ≤ j ≤ N} V^j / j!`, obey the same bound and
  `‖𝐄(X) - 𝐄_N(X)‖ ≤ (#T e / (N + 1)! + 2^{-N})` times it, uniformly in the local terms
  (`SimpleGraph.norm_map_mayerActivity_sub_le'` and the Lipschitz bound
  `SimpleGraph.tsum_norm_localClusterTerm_overlapGraph_sub_le_of_entropy`).

## Norm interface

The statements consume exactly: `[NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹]
[CompleteSpace 𝔹]` (and the same for `𝔸`), `‖ℐ x‖ ≤ ‖x‖`, closed subalgebras `S Y`, and the
factorization of `ℐ`. Submultiplicativity enters through `NormedCommRing` (`norm_mul_le`,
`Finset.norm_prod_le`); `exp` is `NormedSpace.exp`. The even Grassmann algebra with the weighted
coefficient norm of a basis with positive weights, `ExteriorAlgebra.WeightedEven b w`, carries
these instances.

## References

* NLM1 (*The nonlinear renormalization step*), Proposition 6.1 `prop:rgnl-cluster-logarithm`
  and its proof: (rgnl-Mayer-bound) is `norm_map_mayerActivity_le'` with
  `norm_exp_sub_one_le_two_mul`; (rgnl-log-identity) and the absolute convergence of
  (rgnl-log-activity) are the first two conclusions of
  `map_exp_sum_eq_exp_sum_localClusterSum`; (rgnl-log-bound) is the last conclusion of
  `map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six`, whose smallness hypotheses are
  (rgnl-cluster-smallness). The proof here replaces the tree count of the paper
  (Cayley's degree formula) by the Kotecký–Preiss criterion on the stars of the polymers, with
  the loss `θ = 1`; the tail `2^{-N}` comes from the homogeneity of the local terms and the
  criterion for doubled activities. (rgnl-Mayer-activity) on connected `Y` is
  `mayerActivity_eq_sum_biUnion_eq`. §6.1 (polynomial approximation at fixed volume) is
  `norm_sub_sum_localClusterTerm_expSubOneTaylor_le_of_degree_le_six`, with the error
  `(#T e / (N + 1)! + 2^{-N}) c_S' H e^{-a₃ d}` in place of NLM1's
  `28 δ_N H₁ e^{κ₀} K₀ (ℓ/M)³ + 2^{-N} c_S' H`; both depend on the side through the number of
  polymers.
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {B T : Type*} [DecidableEq B] {H : SimpleGraph B} {sup : T → Finset B}

namespace Mayer

/-- The real inequality closing the activity bound at the rate `κ₁ - 1`: for
`0 ≤ q n ≤ q c₁ (1 + D)`, `q c₁ ≤ 1/2` and `D ≥ 0`,
`e^{-κ₁ D} e^{-κ₁ c} (e^{q n} - 1) ≤ 2 e^{1/2} q c₁ e^{-(κ₁ - 1) D}`. -/
theorem exp_mul_exp_mul_exp_sub_one_le' {q c₁ κ₁ c D n : ℝ} (hq0 : 0 ≤ q) (hc1 : 0 ≤ c₁)
    (hκ1 : 0 ≤ κ₁) (hc : 0 ≤ c) (hD : 0 ≤ D) (hn : 0 ≤ n) (hqc : q * c₁ ≤ 1 / 2)
    (hG1 : n ≤ c₁ * (1 + D)) :
    Real.exp (-κ₁ * D) * Real.exp (-κ₁ * c) * (Real.exp (q * n) - 1) ≤
      2 * Real.exp (1 / 2) * q * c₁ * Real.exp (-(κ₁ - 1) * D) := by
  set x : ℝ := q * n with hx
  have hx0 : 0 ≤ x := mul_nonneg hq0 hn
  have hx1 : x ≤ q * c₁ * (1 + D) := by
    rw [hx, mul_assoc]; exact mul_le_mul_of_nonneg_left hG1 hq0
  have hx2 : q * c₁ * (1 + D) ≤ (1 + D) / 2 := by nlinarith
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  have h3 : x * Real.exp x ≤ q * c₁ * (1 + D) * Real.exp ((1 + D) / 2) :=
    mul_le_mul hx1 (Real.exp_le_exp.mpr (hx1.trans hx2)) (Real.exp_pos _).le (by positivity)
  have h4 : 1 + D ≤ 2 * Real.exp (D / 2) := by linarith [Real.add_one_le_exp (D / 2)]
  have hqc0 : 0 ≤ q * c₁ := mul_nonneg hq0 hc1
  have h5 : q * c₁ * (1 + D) * Real.exp ((1 + D) / 2) ≤
      q * c₁ * (2 * Real.exp (D / 2)) * (Real.exp (1 / 2) * Real.exp (D / 2)) := by
    have e1 : Real.exp ((1 + D) / 2) = Real.exp (1 / 2) * Real.exp (D / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hqc0) (by positivity)
  have e2 : q * c₁ * (2 * Real.exp (D / 2)) * (Real.exp (1 / 2) * Real.exp (D / 2)) =
      2 * Real.exp (1 / 2) * q * c₁ * Real.exp D := by
    rw [show Real.exp D = Real.exp (D / 2) * Real.exp (D / 2) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  have h7 : Real.exp (-κ₁ * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h8 : Real.exp (q * n) - 1 ≤ 2 * Real.exp (1 / 2) * q * c₁ * Real.exp D :=
    e2 ▸ h1.trans (h3.trans h5)
  have h9 : 0 ≤ Real.exp (q * n) - 1 := by linarith [Real.add_one_le_exp (q * n)]
  calc Real.exp (-κ₁ * D) * Real.exp (-κ₁ * c) * (Real.exp (q * n) - 1)
      ≤ Real.exp (-κ₁ * D) * 1 * (2 * Real.exp (1 / 2) * q * c₁ * Real.exp D) := by
        gcongr
    _ = 2 * Real.exp (1 / 2) * q * c₁ * (Real.exp (-κ₁ * D) * Real.exp D) := by ring
    _ = 2 * Real.exp (1 / 2) * q * c₁ * Real.exp (-(κ₁ - 1) * D) := by
        rw [← Real.exp_add]; congr 2; ring

end Mayer

/-- **The bound on the integrated Mayer activities at the rate `κ₁ - 1`**: as
`norm_map_mayerActivity_le`, with `‖ℐ (mayerActivity Y)‖ ≤ 2 e^{1/2} q c₁ e^{-(κ₁ - 1) d Y}`,
`q = q₀ e^{κ₁ c}`. -/
theorem norm_map_mayerActivity_le' [Fintype T] (hne : ∀ t, (sup t).Nonempty) {𝔹 𝔸 : Type*}
    [CommSemiring 𝔹] [SeminormedAddCommGroup 𝔸] (ℐ : 𝔹 →+ 𝔸) (f : T → 𝔹)
    (d : Finset B → ℝ) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ c₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hc : 0 ≤ c) (hq₀ : 0 ≤ q₀) (hc₁ : 0 ≤ c₁)
    (hprod : ∀ C : Finset T, ‖ℐ (∏ t ∈ C, f t)‖ ≤ ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))))
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1))
    (hq : q₀ * Real.exp (κ₁ * c) * c₁ ≤ 1 / 2) {Y : Finset B} (hd : 0 ≤ d Y)
    (hG1 : (#Y : ℝ) ≤ c₁ * (1 + d Y)) :
    ‖ℐ (H.mayerActivity sup f Y)‖ ≤
      2 * Real.exp (1 / 2) * (q₀ * Real.exp (κ₁ * c)) * c₁ * Real.exp (-(κ₁ - 1) * d Y) := by
  classical
  have hcomb := Mayer.mayerActivity_mul_exp_neg_le (H := H) hne d hρ hκ₁ hG2 hG3 Y
  have hreal := Mayer.exp_mul_exp_mul_exp_sub_one_le' (q := q₀ * Real.exp (κ₁ * c)) (c₁ := c₁)
    (κ₁ := κ₁) (c := c) (D := d Y) (n := #Y) (by positivity) hc₁ hκ₁ hc hd (Nat.cast_nonneg _) hq
    hG1
  unfold mayerActivity at hcomb ⊢
  rw [map_sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun C _ => hprod C).trans (hcomb.trans hreal))

/-- **A family of terms with a connected union is connected for contact**: if the supports are
nonempty and `⋃_{t ∈ C} sup t` is `H`-connected, the contact graph induced on `C` is connected.
The converse, for `H`-connected supports, is `connected_induce_biUnion_of_connected_induce`. -/
theorem connected_induce_clusterGraph_of_connected_biUnion (hne : ∀ t, (sup t).Nonempty)
    {C : Finset T} (hC : (H.induce (C.biUnion sup : Set B)).Connected) :
    ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected := by
  classical
  obtain ⟨⟨y₀, hy₀⟩⟩ := hC.nonempty
  obtain ⟨t₀, ht₀, hy₀t⟩ := mem_biUnion.1 (mem_coe.1 hy₀)
  have hreach : ∀ c, Relation.ReflTransGen (fun a b => a ∈ (C.biUnion sup : Set B) ∧
      b ∈ (C.biUnion sup : Set B) ∧ H.Adj a b) y₀ c →
      ∃ t ∈ C, Mayer.Reach H sup C t₀ t ∧ c ∈ sup t := by
    intro c hc
    induction hc with
    | refl => exact ⟨t₀, ht₀, Relation.ReflTransGen.refl, hy₀t⟩
    | tail _ hbc ih =>
      obtain ⟨t, ht, hrt, hbt⟩ := ih
      obtain ⟨t', ht', hct'⟩ := mem_biUnion.1 (mem_coe.1 hbc.2.1)
      exact ⟨t', ht', hrt.trans (Mayer.reach_of_touch hne ht ht' ⟨_, hbt, _, hct', Or.inr hbc.2.2⟩),
        hct'⟩
  have hall : ∀ s ∈ C, Mayer.Reach H sup C t₀ s := by
    intro s hs
    obtain ⟨z, hz⟩ := hne s
    have hzY : z ∈ (C.biUnion sup : Set B) := mem_coe.2 (mem_biUnion.2 ⟨s, hs, hz⟩)
    obtain ⟨t, ht, hrt, hzt⟩ := hreach z ((connected_induce_iff_reflTransGen.1 hC).2 y₀ hy₀ z hzY)
    exact hrt.trans (Mayer.reach_of_touch hne ht hs ⟨z, hzt, z, hz, Or.inl rfl⟩)
  exact Mayer.connected_iff_reach.2
    ⟨⟨t₀, ht₀⟩, fun s hs s' hs' => (hall s hs).symm.trans (hall s' hs')⟩

/-- **The Mayer activity of a connected block set** (NLM1 (rgnl-Mayer-activity)): for an
`H`-connected `Y`, `mayerActivity Y = ∑_{C ⊆ T, ⋃_{t ∈ C} sup t = Y} ∏_{t ∈ C} f t`, the sum over
all families of terms covering exactly `Y`. -/
theorem mayerActivity_eq_sum_biUnion_eq [Fintype T] (hne : ∀ t, (sup t).Nonempty) {R : Type*}
    [CommSemiring R] (f : T → R) {Y : Finset B} (hY : (H.induce (Y : Set B)).Connected) :
    H.mayerActivity sup f Y =
      ∑ C ∈ (univ : Finset (Finset T)).filter (fun C => C.biUnion sup = Y), ∏ t ∈ C, f t := by
  classical
  unfold mayerActivity
  exact sum_congr (filter_congr fun C _ => ⟨fun h => h.2, fun h =>
    ⟨connected_induce_clusterGraph_of_connected_biUnion hne (h ▸ hY), h⟩⟩) fun _ _ => rfl

/-- The local terms are small: `‖V t‖ ≤ H₀ e^{-(κ₁ + κ₀) d (sup t)}` with `H₀ ≤ 1`,
`κ₁ + κ₀ ≥ 0` and `d ≥ 0` give `‖V t‖ ≤ 1`, and
`2 ‖V t‖ ≤ 2 H₀ e^{-κ₀ d (sup t)} e^{-κ₁ d (sup t)}`. -/
theorem norm_le_one_and_two_mul_le {𝔹 : Type*} [Norm 𝔹] {v : 𝔹} {H₀ κ₀ κ₁ D : ℝ}
    (hH₀ : 0 ≤ H₀) (hH₀1 : H₀ ≤ 1) (hκ : 0 ≤ κ₁ + κ₀) (hD : 0 ≤ D)
    (hv : ‖v‖ ≤ H₀ * Real.exp (-(κ₁ + κ₀) * D)) :
    ‖v‖ ≤ 1 ∧ 2 * ‖v‖ ≤ 2 * H₀ * Real.exp (-κ₀ * D) * Real.exp (-κ₁ * D) := by
  have hx : -(κ₁ + κ₀) * D ≤ 0 := by nlinarith
  refine ⟨hv.trans ((mul_le_of_le_one_right hH₀ (Real.exp_le_one_iff.2 hx)).trans hH₀1), ?_⟩
  have e : -(κ₁ + κ₀) * D = -κ₀ * D + -κ₁ * D := by ring
  calc 2 * ‖v‖ ≤ 2 * (H₀ * Real.exp (-(κ₁ + κ₀) * D)) := by linarith
    _ = _ := by rw [e, Real.exp_add]; ring

/-- **The integrated Mayer activities of small weights**: under the count and union hypotheses of
`map_exp_sum_eq_exp_sum_localClusterSum`, weights with `‖f t‖ ≤ 2 H₀ e^{-κ₀ d} e^{-κ₁ d}` on
`sup t` have, for every block set `Y` with `#Y ≤ c₁ (d Y + 1)`,
`‖ℐ (mayerActivity Y)‖ ≤ 2 e^{1/2} q c₁ e^{-(κ₁ - 1) d Y}`, `q = 2 H₀ K₀ e^{κ₁ c₃}`. -/
theorem norm_map_mayerActivity_le_of_norm_le [Fintype T] {𝔹 𝔸 : Type*} [NormedCommRing 𝔹]
    [NormOneClass 𝔹] [SeminormedAddCommGroup 𝔸] (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖)
    (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ) (hd : ∀ Y, 0 ≤ d Y) {κ₀ K₀ c₁ c₃ : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c₃ * (#C - 1))
    {f : T → 𝔹} {H₀ κ₁ : ℝ} (hH₀ : 0 ≤ H₀)
    (hf : ∀ t, ‖f t‖ ≤ 2 * H₀ * Real.exp (-κ₀ * d (sup t)) * Real.exp (-κ₁ * d (sup t)))
    (hK₀ : 0 ≤ K₀) (hκ₁ : 0 ≤ κ₁) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃)
    (hq : 2 * H₀ * K₀ * Real.exp (κ₁ * c₃) * c₁ ≤ 1 / 2) {Y : Finset B}
    (hvol : (#Y : ℝ) ≤ c₁ * (d Y + 1)) :
    ‖ℐ (H.mayerActivity sup f Y)‖ ≤
      2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ *
        Real.exp (-(κ₁ - 1) * d Y) := by
  have hρ : ∀ t, 0 ≤ 2 * H₀ * Real.exp (-κ₀ * d (sup t)) := fun t => by positivity
  have hprod : ∀ C : Finset T, ‖ℐ (∏ t ∈ C, f t)‖ ≤
      ∏ t ∈ C, (2 * H₀ * Real.exp (-κ₀ * d (sup t)) * Real.exp (-κ₁ * d (sup t))) := fun C =>
    (hℐ₁ _).trans ((Finset.norm_prod_le _ _).trans
      (prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => hf t))
  have hG2 : ∀ b, ∑ t with b ∈ sup t, 2 * H₀ * Real.exp (-κ₀ * d (sup t)) ≤ 2 * H₀ * K₀ :=
    fun b => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcount b) (by positivity)
  exact norm_map_mayerActivity_le' (H := H) hne ℐ _ d hρ hκ₁ hc₃ (by positivity) hc₁ hprod hG2
    hG3 hq (hd Y) (by linarith)

/-- **The integrated Mayer activities of `exp V - 1`**: under the hypotheses on the local terms
of `map_exp_sum_eq_exp_sum_localClusterSum`, every block set `Y` with `#Y ≤ c₁ (d Y + 1)` has
`‖ℐ (mayerActivity Y)‖ ≤ 2 e^{1/2} q c₁ e^{-(κ₁ - 1) d Y}`, `q = 2 H₀ K₀ e^{κ₁ c₃}`
(NLM1 (rgnl-Mayer-bound)). -/
theorem norm_map_mayerActivity_exp_sub_one_le [Fintype T] {𝔹 𝔸 : Type*} [NormedCommRing 𝔹]
    [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹] [CompleteSpace 𝔹] [SeminormedAddCommGroup 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖) (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ)
    (hd : ∀ Y, 0 ≤ d Y) {κ₀ K₀ c₁ c₃ : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c₃ * (#C - 1))
    {V : T → 𝔹} {H₀ κ₁ : ℝ} (hH₀ : 0 ≤ H₀) (hH₀1 : H₀ ≤ 1)
    (hVb : ∀ t, ‖V t‖ ≤ H₀ * Real.exp (-(κ₁ + κ₀) * d (sup t))) (hκ₀ : 0 ≤ κ₀) (hK₀ : 0 ≤ K₀)
    (hκ₁ : 0 ≤ κ₁) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃)
    (hq : 2 * H₀ * K₀ * Real.exp (κ₁ * c₃) * c₁ ≤ 1 / 2) {Y : Finset B}
    (hvol : (#Y : ℝ) ≤ c₁ * (d Y + 1)) :
    ‖ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)‖ ≤
      2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ *
        Real.exp (-(κ₁ - 1) * d Y) :=
  norm_map_mayerActivity_le_of_norm_le ℐ hℐ₁ hne d hd hcount hG3 hH₀ (fun t => by
    obtain ⟨h1, h2⟩ := norm_le_one_and_two_mul_le hH₀ hH₀1 (by linarith) (hd (sup t)) (hVb t)
    exact (NormedSpace.norm_exp_sub_one_le_two_mul h1).trans h2) hK₀ hκ₁ hc₁ hc₃ hq hvol

/-- **The difference of integrated Mayer activities**: as `norm_map_mayerActivity_le'`, if
`‖ℐ (∏_{t ∈ C} f t - ∏_{t ∈ C} f' t)‖ ≤ λ ∏_{t ∈ C} ρ t e^{-κ₁ d (sup t)}` for every family `C`,
then
`‖ℐ (mayerActivity f Y) - ℐ (mayerActivity f' Y)‖ ≤ λ 2 e^{1/2} q c₁ e^{-(κ₁ - 1) d Y}`. -/
theorem norm_map_mayerActivity_sub_le' [Fintype T] (hne : ∀ t, (sup t).Nonempty) {𝔹 𝔸 : Type*}
    [CommRing 𝔹] [SeminormedAddCommGroup 𝔸] (ℐ : 𝔹 →+ 𝔸) (f f' : T → 𝔹)
    (d : Finset B → ℝ) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ c₁ l : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hc : 0 ≤ c) (hq₀ : 0 ≤ q₀) (hc₁ : 0 ≤ c₁) (hl : 0 ≤ l)
    (hprod : ∀ C : Finset T, ‖ℐ (∏ t ∈ C, f t - ∏ t ∈ C, f' t)‖ ≤
      l * ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))))
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1))
    (hq : q₀ * Real.exp (κ₁ * c) * c₁ ≤ 1 / 2) {Y : Finset B} (hd : 0 ≤ d Y)
    (hG1 : (#Y : ℝ) ≤ c₁ * (1 + d Y)) :
    ‖ℐ (H.mayerActivity sup f Y) - ℐ (H.mayerActivity sup f' Y)‖ ≤
      l * (2 * Real.exp (1 / 2) * (q₀ * Real.exp (κ₁ * c)) * c₁ * Real.exp (-(κ₁ - 1) * d Y)) := by
  classical
  have hcomb := Mayer.mayerActivity_mul_exp_neg_le (H := H) hne d hρ hκ₁ hG2 hG3 Y
  have hreal := Mayer.exp_mul_exp_mul_exp_sub_one_le' (q := q₀ * Real.exp (κ₁ * c)) (c₁ := c₁)
    (κ₁ := κ₁) (c := c) (D := d Y) (n := #Y) (by positivity) hc₁ hκ₁ hc hd (Nat.cast_nonneg _) hq
    hG1
  unfold mayerActivity at hcomb ⊢
  rw [← map_sub, ← sum_sub_distrib, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun C _ => hprod C).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hcomb.trans hreal) hl

/-- **The logarithm of a factorizing integral of an exponential.** Let `ℐ : 𝔹 →+ 𝔸` between
commutative complex Banach algebras be norm nonincreasing and multiplicative on products over
non-touching block sets of elements local in a monotone family `S` of closed subalgebras. Let the
local terms `V t ∈ S (sup t)` have nonempty supports and `‖V t‖ ≤ H₀ e^{-(κ₁ + κ₀) d (sup t)}`,
`H₀ ≤ 1`, with the count `∑_{t, b ∈ sup t} e^{-κ₀ d (sup t)} ≤ K₀` and the union estimate with
constant `c₃` along connected families. Let `Λ` consist of connected block sets, contain the unions
of the connected families of terms, and satisfy `#Y ≤ c₁ (d Y + 1)`, the count
`∑_{Y ∈ Λ, v ∈ Y} e^{-κ₀ d Y} ≤ K₀` and the composition inequality with `c₃`. With
`q = 2 H₀ K₀ e^{κ₁ c₃}`, `q c₁ ≤ 1/2`, `ε = 2 e^{1/2} q c₁`, `κ' + κ₀ + θ ≤ κ₁ - 1` and
`ε (2 K₀) e^{θ + κ' c₃} (Δ + 1) c₁ ≤ θ`, the local terms `𝐄(X)` of the gas of the integrated Mayer
activities `K Y = ℐ (mayerActivity Y)` of `exp (V t) - 1` satisfy
`ℐ (exp ∑_t V t) = exp ∑_X 𝐄(X)`, the series of norms defining each `𝐄(X)` converges, and
`‖𝐄(X)‖ ≤ ε (2 K₀) e^θ e^{-κ' d X}` for nonempty `X`. -/
theorem map_exp_sum_eq_exp_sum_localClusterSum [Fintype B] [Fintype T] [DecidableRel H.Adj]
    {𝔹 𝔸 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹] [CompleteSpace 𝔹]
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖) {S : Finset B → Subalgebra ℂ 𝔹} (hS : Monotone S)
    (hSc : ∀ Y, IsClosed (S Y : Set 𝔹))
    (hℐ : ∀ Γ : Finset (Finset B), H.overlapGraph.IsIndepSet (Γ : Set (Finset B)) →
      ∀ g : Finset B → 𝔹, (∀ Y ∈ Γ, g Y ∈ S Y) → ℐ (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, ℐ (g Y))
    {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ)
    (hd : ∀ Y, 0 ≤ d Y) {κ₀ K₀ c₁ c₃ : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c₃ * (#C - 1))
    {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ)
    (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected) (hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c₁ * (d Y + 1))
    (hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (d Y + c₃))
    {V : T → 𝔹} (hV : ∀ t, V t ∈ S (sup t)) {H₀ κ₁ : ℝ} (hH₀ : 0 ≤ H₀) (hH₀1 : H₀ ≤ 1)
    (hVb : ∀ t, ‖V t‖ ≤ H₀ * Real.exp (-(κ₁ + κ₀) * d (sup t))) (hκ₀ : 0 ≤ κ₀) (hK₀ : 0 ≤ K₀)
    (hκ₁ : 0 ≤ κ₁) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃)
    (hq : 2 * H₀ * K₀ * Real.exp (κ₁ * c₃) * c₁ ≤ 1 / 2) {θ κ' : ℝ} (hκ' : 0 ≤ κ')
    (hκ : κ' + κ₀ + θ ≤ κ₁ - 1)
    (hθ : 2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
      Real.exp (θ + κ' * c₃) * ((Δ + 1) * c₁) ≤ θ) :
    ℐ (NormedSpace.exp (∑ t, V t)) = NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
      H.overlapGraph.localClusterSum id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X) ∧
    (∀ X : Finset B, Summable fun n => ‖H.overlapGraph.localClusterTerm id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X n‖) ∧
    ∀ X : Finset B, X.Nonempty →
      ‖H.overlapGraph.localClusterSum id
          (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X‖ ≤
        2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
          Real.exp θ * Real.exp (-κ' * d X) := by
  classical
  let _ : NormedAlgebra ℚ 𝔹 := NormedAlgebra.restrictScalars ℚ ℂ 𝔹
  have hf : ∀ t, NormedSpace.exp (V t) - 1 ∈ (S (sup t)).toSubsemiring := fun t =>
    Subalgebra.sub_mem _ (NormedSpace.exp_mem_of_isClosed (hSc _) (hV t)) (Subalgebra.one_mem _)
  have hw : ∀ Y ∈ Λ, ‖ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)‖ ≤
      2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ *
        Real.exp (-(κ₁ - 1) * d Y) := fun Y hY =>
    norm_map_mayerActivity_exp_sub_one_le ℐ hℐ₁ hne d hd hcount hG3 hH₀ hH₀1 hVb hκ₀ hK₀ hκ₁ hc₁
      hc₃ hq (hvol Y hY)
  have hε : 0 ≤ 2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ := by positivity
  have hent := sum_sizeMajorant_starFinset_mul_exp_le_of_count d hΔ hd hvol hcountΛ hε hK₀ hκ hθ
  have hZ := map_prod_one_add_eq_indepPartitionFunction (H := H) (sup := sup) hne ℐ
    (S := fun Y => (S Y).toSubsemiring) (fun Y Y' h x hx => hS h hx) hf hℐ hΛ
  have hexp := indepPartitionFunction_overlapGraph_eq_normedSpaceExp_of_entropy (size := d) hd
    hΛc hε hκ' hc₃ hent hw
  have hdec := tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum_of_entropy (size := d) hd
    hΛc hε hκ' hc₃ hent hw
  refine ⟨?_, hdec.2, fun X hX => ?_⟩
  · rw [NormedSpace.exp_sum, ← hdec.1, ← hexp, ← hZ]
    congr 1
    exact Finset.prod_congr rfl fun t _ => by rw [add_sub_cancel]
  · have h := norm_localClusterSum_overlapGraph_le_of_entropy (size := d) hd hΛc hcomp hε hκ'
      hc₃ hent hw hX
    rwa [mul_assoc _ (Real.exp _) (Real.exp (-(κ' * c₃))), ← Real.exp_add,
      add_neg_cancel_right] at h

/-- **The tail of the local series of the logarithm** (NLM1 Proposition 6.1, last assertion):
under the hypotheses on the local terms and the gas of `map_exp_sum_eq_exp_sum_localClusterSum`,
with the small-budget condition for the doubled activities,
`2 ε (2 K₀) e^{θ + κ' c₃} (Δ + 1) c₁ ≤ θ`, the terms of order `> N` of every nonempty `X` satisfy
`∑_{n > N} ‖𝐄ₙ(X)‖ ≤ 2^{-N} ε (2 K₀) e^θ e^{-κ' d X}`. -/
theorem tsum_norm_localClusterTerm_mayer_add_le [Fintype B] [Fintype T] [DecidableRel H.Adj]
    {𝔹 𝔸 : Type*}
    [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹] [CompleteSpace 𝔹]
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖) {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ)
    (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ) (hd : ∀ Y, 0 ≤ d Y) {κ₀ K₀ c₁ c₃ : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c₃ * (#C - 1))
    {Λ : Finset (Finset B)} (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected)
    (hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c₁ * (d Y + 1))
    (hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (d Y + c₃))
    {V : T → 𝔹} {H₀ κ₁ : ℝ} (hH₀ : 0 ≤ H₀) (hH₀1 : H₀ ≤ 1)
    (hVb : ∀ t, ‖V t‖ ≤ H₀ * Real.exp (-(κ₁ + κ₀) * d (sup t))) (hκ₀ : 0 ≤ κ₀) (hK₀ : 0 ≤ K₀)
    (hκ₁ : 0 ≤ κ₁) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃)
    (hq : 2 * H₀ * K₀ * Real.exp (κ₁ * c₃) * c₁ ≤ 1 / 2) {θ κ' : ℝ} (hκ' : 0 ≤ κ')
    (hκ : κ' + κ₀ + θ ≤ κ₁ - 1)
    (hθ₂ : 2 * (2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁) * (2 * K₀) *
      Real.exp (θ + κ' * c₃) * ((Δ + 1) * c₁) ≤ θ) {X : Finset B} (hX : X.Nonempty) (N : ℕ) :
    ∑' k, ‖H.overlapGraph.localClusterTerm id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X
          (k + (N + 1))‖ ≤
      (2 : ℝ)⁻¹ ^ N * (2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ *
        (2 * K₀) * Real.exp θ * Real.exp (-κ' * d X)) := by
  classical
  have hw : ∀ Y ∈ Λ, ‖ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)‖ ≤
      2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ *
        Real.exp (-(κ₁ - 1) * d Y) := fun Y hY =>
    norm_map_mayerActivity_exp_sub_one_le ℐ hℐ₁ hne d hd hcount hG3 hH₀ hH₀1 hVb hκ₀ hK₀ hκ₁ hc₁
      hc₃ hq (hvol Y hY)
  have hε : 0 ≤ 2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ := by positivity
  have hent := sum_sizeMajorant_starFinset_mul_exp_le_of_count d hΔ hd hvol hcountΛ
    (by positivity) hK₀ hκ hθ₂
  refine (tsum_norm_localClusterTerm_overlapGraph_add_le_of_entropy (size := d) hd hΛc hcomp hε
    hκ' hc₃ hent hw hX N).trans (le_of_eq ?_)
  rw [pow_succ, Real.exp_add θ, Real.exp_neg (κ' * c₃)]
  field_simp

/-- **The polynomial approximants of the logarithm** (NLM1 §6.1): replace `exp V - 1` by its
Taylor polynomial `p_N(V) = ∑_{1 ≤ j ≤ N} V^j / j!` in the integrated Mayer activities, `K_N`, and
stop the local series at order `N`: `𝐄_N(X) = ∑_{n ≤ N} 𝐄ₙ(K_N)(X)`. Under the hypotheses of
`tsum_norm_localClusterTerm_mayer_add_le`, every nonempty `X` has the same bound
`‖𝐄_N(X)‖ ≤ ε (2 K₀) e^θ e^{-κ' d X}`, and
`‖𝐄(X) - 𝐄_N(X)‖ ≤ (#T e / (N + 1)! + 2^{-N}) ε (2 K₀) e^θ e^{-κ' d X}`, uniformly in the local
terms `V` obeying the hypotheses. -/
theorem norm_sub_sum_localClusterTerm_expSubOneTaylor_le [Fintype B] [Fintype T]
    [DecidableRel H.Adj] {𝔹 𝔸 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹]
    [CompleteSpace 𝔹] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖) {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ)
    (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ) (hd : ∀ Y, 0 ≤ d Y) {κ₀ K₀ c₁ c₃ : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c₃ * (#C - 1))
    {Λ : Finset (Finset B)} (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected)
    (hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c₁ * (d Y + 1))
    (hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (d Y + c₃))
    {V : T → 𝔹} {H₀ κ₁ : ℝ} (hH₀ : 0 ≤ H₀) (hH₀1 : H₀ ≤ 1)
    (hVb : ∀ t, ‖V t‖ ≤ H₀ * Real.exp (-(κ₁ + κ₀) * d (sup t))) (hκ₀ : 0 ≤ κ₀) (hK₀ : 0 ≤ K₀)
    (hκ₁ : 0 ≤ κ₁) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃)
    (hq : 2 * H₀ * K₀ * Real.exp (κ₁ * c₃) * c₁ ≤ 1 / 2) {θ κ' : ℝ} (hκ' : 0 ≤ κ')
    (hκ : κ' + κ₀ + θ ≤ κ₁ - 1)
    (hθ₂ : 2 * (2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁) * (2 * K₀) *
      Real.exp (θ + κ' * c₃) * ((Δ + 1) * c₁) ≤ θ) {X : Finset B} (hX : X.Nonempty) (N : ℕ) :
    ‖∑ n ∈ range (N + 1), H.overlapGraph.localClusterTerm id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.expSubOneTaylor N (V t)) Y)) Λ X
          n‖ ≤
      2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) * Real.exp θ *
        Real.exp (-κ' * d X) ∧
    ‖H.overlapGraph.localClusterSum id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X -
      ∑ n ∈ range (N + 1), H.overlapGraph.localClusterTerm id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.expSubOneTaylor N (V t)) Y)) Λ X
          n‖ ≤
      (Fintype.card T * Real.exp 1 / (N + 1).factorial + (2 : ℝ)⁻¹ ^ N) *
        (2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
          Real.exp θ * Real.exp (-κ' * d X)) := by
  classical
  have hη0 : 0 ≤ Real.exp 1 / (2 * (N + 1).factorial) := by positivity
  have hε : 0 ≤ 2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ := by positivity
  have hV := fun t => norm_le_one_and_two_mul_le hH₀ hH₀1 (by linarith) (hd (sup t)) (hVb t)
  have hm0 : ∀ t, 0 ≤ 2 * H₀ * Real.exp (-κ₀ * d (sup t)) * Real.exp (-κ₁ * d (sup t)) :=
    fun t => by positivity
  have hf : ∀ t, ‖NormedSpace.exp (V t) - 1‖ ≤
      2 * H₀ * Real.exp (-κ₀ * d (sup t)) * Real.exp (-κ₁ * d (sup t)) := fun t =>
    (NormedSpace.norm_exp_sub_one_le_two_mul (hV t).1).trans (hV t).2
  have hfN : ∀ t, ‖NormedSpace.expSubOneTaylor N (V t)‖ ≤
      2 * H₀ * Real.exp (-κ₀ * d (sup t)) * Real.exp (-κ₁ * d (sup t)) := fun t =>
    (NormedSpace.norm_expSubOneTaylor_le_two_mul N (hV t).1).trans (hV t).2
  have hfd : ∀ t, ‖(NormedSpace.exp (V t) - 1) - NormedSpace.expSubOneTaylor N (V t)‖ ≤
      Real.exp 1 / (2 * (N + 1).factorial) *
        (2 * H₀ * Real.exp (-κ₀ * d (sup t)) * Real.exp (-κ₁ * d (sup t))) := fun t => by
    refine (NormedSpace.norm_exp_sub_one_sub_expSubOneTaylor_le_mul N (hV t).1).trans ?_
    calc Real.exp 1 / (N + 1).factorial * ‖V t‖
        = Real.exp 1 / (2 * (N + 1).factorial) * (2 * ‖V t‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hV t).2 hη0
  have hw : ∀ Y ∈ Λ, ‖ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)‖ ≤
      2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ *
        Real.exp (-(κ₁ - 1) * d Y) := fun Y hY =>
    norm_map_mayerActivity_le_of_norm_le ℐ hℐ₁ hne d hd hcount hG3 hH₀ hf hK₀ hκ₁ hc₁ hc₃ hq
      (hvol Y hY)
  have hwN : ∀ Y ∈ Λ,
      ‖ℐ (H.mayerActivity sup (fun t => NormedSpace.expSubOneTaylor N (V t)) Y)‖ ≤
        2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ *
          Real.exp (-(κ₁ - 1) * d Y) := fun Y hY =>
    norm_map_mayerActivity_le_of_norm_le ℐ hℐ₁ hne d hd hcount hG3 hH₀ hfN hK₀ hκ₁ hc₁ hc₃ hq
      (hvol Y hY)
  have hwd : ∀ Y ∈ Λ, ‖ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y) -
      ℐ (H.mayerActivity sup (fun t => NormedSpace.expSubOneTaylor N (V t)) Y)‖ ≤
      (Fintype.card T * (Real.exp 1 / (2 * (N + 1).factorial))) *
        (2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ *
          Real.exp (-(κ₁ - 1) * d Y)) := by
    intro Y hY
    have hρ : ∀ t, 0 ≤ 2 * H₀ * Real.exp (-κ₀ * d (sup t)) := fun t => by positivity
    have hG2 : ∀ b, ∑ t with b ∈ sup t, 2 * H₀ * Real.exp (-κ₀ * d (sup t)) ≤ 2 * H₀ * K₀ :=
      fun b => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hcount b) (by positivity)
    refine norm_map_mayerActivity_sub_le' (H := H) hne ℐ _ _ d hρ hκ₁ hc₃ (by positivity) hc₁
      (by positivity) (fun C => ?_) hG2 hG3 hq (hd Y) (by linarith [hvol Y hY])
    refine (hℐ₁ _).trans ((Finset.norm_prod_sub_prod_le C hη0 (fun t _ => hf t)
      (fun t _ => hfN t) (fun t _ => hfd t)).trans ?_)
    have hP : 0 ≤ ∏ t ∈ C, (2 * H₀ * Real.exp (-κ₀ * d (sup t)) * Real.exp (-κ₁ * d (sup t))) :=
      prod_nonneg fun t _ => hm0 t
    have hC : (C.card : ℝ) ≤ Fintype.card T := by exact_mod_cast C.card_le_univ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hη0) hP
  have hθ₁ : 2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
      Real.exp (θ + κ' * c₃) * ((Δ + 1) * c₁) ≤ θ := by
    have : 0 ≤ 2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
        Real.exp (θ + κ' * c₃) * ((Δ + 1) * c₁) := by positivity
    linarith
  have hent₁ := sum_sizeMajorant_starFinset_mul_exp_le_of_count d hΔ hd hvol hcountΛ hε hK₀ hκ hθ₁
  have hent₂ := sum_sizeMajorant_starFinset_mul_exp_le_of_count d hΔ hd hvol hcountΛ
    (by positivity) hK₀ hκ hθ₂
  have hsN := summable_localClusterTerm_overlapGraph_of_entropy (size := d) hd hΛc hε hκ' hc₃
    hent₁ hwN X
  have hbN := tsum_norm_localClusterTerm_overlapGraph_le_of_entropy (size := d) hd hΛc hcomp hε hκ'
    hc₃ hent₁ hwN hX
  rw [mul_assoc _ (Real.exp _) (Real.exp (-(κ' * c₃))), ← Real.exp_add, add_neg_cancel_right]
    at hbN
  refine ⟨(norm_sum_le _ _).trans ((hsN.sum_le_tsum (range (N + 1))
    fun _ _ => norm_nonneg _).trans hbN), ?_⟩
  have h := norm_localClusterSum_sub_sum_localClusterTerm_le_of_entropy (size := d) hd hΛc hcomp
    hε hκ' hc₃ hent₂ hw hwN (by positivity) hwd hX N
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc _ (Real.exp _) (Real.exp (-(κ' * c₃))), ← Real.exp_add, add_neg_cancel_right,
    pow_succ]
  field_simp

namespace Logarithm

/-- The small-budget condition of the degree-six specialization: under
`28 H₁ e^{κ₀} K₀ e^{3(κ - 5κ₀ - 3)} ≤ 1/2` (`H₁ = 7 c_X K₀ e^{3(κ - 3κ₀ - 2)} H`) and
`1 ≤ c_X ≤ κ₀`, the budget `ε (2 K₀) e^{1 + 3(κ - 5κ₀ - 4)} 7 c_X` is at most `1/7`. -/
theorem budget_le {κ κ₀ K₀ c_X H : ℝ} (hH : 0 ≤ H) (hcX : 1 ≤ c_X) (hcXκ₀ : c_X ≤ κ₀)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H) * Real.exp κ₀ * K₀ *
      Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2) :
    2 * Real.exp (1 / 2) * (2 * H * K₀ * Real.exp ((κ - 3 * κ₀ - 2) * 3)) * c_X * (2 * K₀) *
      Real.exp (1 + (κ - 5 * κ₀ - 4) * 3) * ((((6 : ℕ) : ℝ) + 1) * c_X) ≤ 1 / 7 := by
  have hcX0 : 0 ≤ c_X := by linarith
  set E₅ := Real.exp (3 * (κ - 3 * κ₀ - 2)) with hE₅
  set E' := Real.exp (3 * (κ - 5 * κ₀ - 4)) with hE'
  have e₅ : Real.exp ((κ - 3 * κ₀ - 2) * 3) = E₅ := by rw [mul_comm]
  have e₁ : Real.exp (1 + (κ - 5 * κ₀ - 4) * 3) = Real.exp 1 * E' := by
    rw [hE', ← Real.exp_add]; congr 1; ring
  have e₃ : Real.exp (3 * (κ - 5 * κ₀ - 3)) = Real.exp 3 * E' := by
    rw [hE', ← Real.exp_add]; congr 1; ring
  rw [e₃] at hsmall₃
  rw [e₅, e₁]
  have hE : Real.exp (1 / 2) * Real.exp 1 ≤ Real.exp 3 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)
  have hcXe : c_X ≤ Real.exp κ₀ := hcXκ₀.trans (by linarith [Real.add_one_le_exp κ₀])
  have h1 : Real.exp (1 / 2) * Real.exp 1 * c_X ≤ Real.exp 3 * Real.exp κ₀ :=
    mul_le_mul hE hcXe hcX0 (Real.exp_pos _).le
  calc 2 * Real.exp (1 / 2) * (2 * H * K₀ * E₅) * c_X * (2 * K₀) * (Real.exp 1 * E') *
        ((((6 : ℕ) : ℝ) + 1) * c_X)
      = 56 * (H * K₀ ^ 2 * E₅ * E' * c_X) * (Real.exp (1 / 2) * Real.exp 1 * c_X) := by
        push_cast; ring
    _ ≤ 56 * (H * K₀ ^ 2 * E₅ * E' * c_X) * (Real.exp 3 * Real.exp κ₀) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 / 7 * (28 * (7 * c_X * K₀ * E₅ * H) * Real.exp κ₀ * K₀ * (Real.exp 3 * E')) := by
        ring
    _ ≤ 2 / 7 * (1 / 2) := mul_le_mul_of_nonneg_left hsmall₃ (by norm_num)
    _ = 1 / 7 := by norm_num

/-- The constant of the local bound of the degree-six specialization:
`ε (2 K₀) e e^{-(κ - 5κ₀ - 4) D} ≤ 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) D}`. -/
theorem localBound_le {κ κ₀ K₀ c_X H D : ℝ} (hH : 0 ≤ H) (hcX : 1 ≤ c_X) (hκ₀ : 0 ≤ κ₀) :
    2 * Real.exp (1 / 2) * (2 * H * K₀ * Real.exp ((κ - 3 * κ₀ - 2) * 3)) * c_X * (2 * K₀) *
        Real.exp 1 * Real.exp (-(κ - 5 * κ₀ - 4) * D) ≤
      14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H * Real.exp (-(κ - 5 * κ₀ - 4) * D) := by
  have hcX0 : 0 ≤ c_X := by linarith
  have hb : Real.exp (1 / 2) * Real.exp 1 * Real.exp ((κ - 3 * κ₀ - 2) * 3) ≤
      Real.exp (3 * κ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hb' : 8 * (Real.exp (1 / 2) * Real.exp 1 * Real.exp ((κ - 3 * κ₀ - 2) * 3)) ≤
      14 * c_X * Real.exp (3 * κ) := by
    nlinarith [Real.exp_pos (3 * κ)]
  have hR : 0 ≤ H * K₀ ^ 2 * c_X * Real.exp (-(κ - 5 * κ₀ - 4) * D) := by positivity
  calc 2 * Real.exp (1 / 2) * (2 * H * K₀ * Real.exp ((κ - 3 * κ₀ - 2) * 3)) * c_X *
        (2 * K₀) * Real.exp 1 * Real.exp (-(κ - 5 * κ₀ - 4) * D)
      = 8 * (Real.exp (1 / 2) * Real.exp 1 * Real.exp ((κ - 3 * κ₀ - 2) * 3)) *
          (H * K₀ ^ 2 * c_X * Real.exp (-(κ - 5 * κ₀ - 4) * D)) := by ring
    _ ≤ 14 * c_X * Real.exp (3 * κ) * (H * K₀ ^ 2 * c_X * Real.exp (-(κ - 5 * κ₀ - 4) * D)) :=
        mul_le_mul_of_nonneg_right hb' hR
    _ = _ := by ring

end Logarithm

/-- **The logarithm of a factorizing integral of an exponential, on a graph of degree at most
six, with union constant `3`** (the constants of the nonlinear renormalization step): under the
hypotheses of `map_exp_sum_eq_exp_sum_localClusterSum` with `Δ = 6`, `c₃ = 3`, a volume constant
`1 ≤ c_X ≤ κ₀`, `‖V t‖ ≤ H e^{-(κ - 2κ₀ - 2) d (sup t)}`, `κ - 5κ₀ - 4 ≥ 0` and the smallness
conditions `H ≤ 1`, `4 H K₀ c_X e^{3(κ - 3κ₀ - 2)} ≤ 1` and
`28 H₁ e^{κ₀} K₀ e^{3(κ - 5κ₀ - 3)} ≤ 1/2`, `H₁ = 7 c_X K₀ e^{3(κ - 3κ₀ - 2)} H`: we have
`ℐ (exp ∑_t V t) = exp ∑_X 𝐄(X)`, the series of norms defining each `𝐄(X)` converges, and
`‖𝐄(X)‖ ≤ 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) d X}` for nonempty `X`. -/
theorem map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six [Fintype B] [Fintype T]
    [DecidableRel H.Adj] {𝔹 𝔸 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹]
    [CompleteSpace 𝔹] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖) {S : Finset B → Subalgebra ℂ 𝔹} (hS : Monotone S)
    (hSc : ∀ Y, IsClosed (S Y : Set 𝔹))
    (hℐ : ∀ Γ : Finset (Finset B), H.overlapGraph.IsIndepSet (Γ : Set (Finset B)) →
      ∀ g : Finset B → 𝔹, (∀ Y ∈ Γ, g Y ∈ S Y) → ℐ (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, ℐ (g Y))
    (hΔ : ∀ v, H.degree v ≤ 6) (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ)
    (hd : ∀ Y, 0 ≤ d Y) {κ κ₀ K₀ c_X : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + 3 * (#C - 1))
    {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ)
    (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected)
    (hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c_X * (d Y + 1))
    (hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + 3 ≤ ∑ Y ∈ D, (d Y + 3))
    {V : T → 𝔹} (hV : ∀ t, V t ∈ S (sup t)) {H_cl : ℝ} (hH : 0 ≤ H_cl)
    (hVb : ∀ t, ‖V t‖ ≤ H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * d (sup t)))
    (hK₀ : 0 ≤ K₀) (hcX : 1 ≤ c_X) (hcXκ₀ : c_X ≤ κ₀) (ha₃ : 0 ≤ κ - 5 * κ₀ - 4)
    (hsmall₁ : H_cl ≤ 1) (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
      Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2) :
    ℐ (NormedSpace.exp (∑ t, V t)) = NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
      H.overlapGraph.localClusterSum id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X) ∧
    (∀ X : Finset B, Summable fun n => ‖H.overlapGraph.localClusterTerm id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X n‖) ∧
    ∀ X : Finset B, X.Nonempty →
      ‖H.overlapGraph.localClusterSum id
          (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X‖ ≤
        14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
          Real.exp (-(κ - 5 * κ₀ - 4) * d X) := by
  have hκ₀ : 0 ≤ κ₀ := by linarith
  have hcX0 : 0 ≤ c_X := by linarith
  have hq : 2 * H_cl * K₀ * Real.exp ((κ - 3 * κ₀ - 2) * 3) * c_X ≤ 1 / 2 := by
    rw [mul_comm (κ - 3 * κ₀ - 2) 3]; linarith
  have hθ := Logarithm.budget_le hH hcX hcXκ₀ hsmall₃
  obtain ⟨h1, h2, h3⟩ := map_exp_sum_eq_exp_sum_localClusterSum (Δ := 6) (c₁ := c_X)
    (c₃ := 3) (κ₁ := κ - 3 * κ₀ - 2) (θ := 1) (κ' := κ - 5 * κ₀ - 4) ℐ hℐ₁ hS hSc hℐ hΔ hne d
    hd hcount hG3 hΛ hΛc hvol hcountΛ hcomp hV hH hsmall₁
    (fun t => by
      have h := hVb t
      rwa [show -(κ - 2 * κ₀ - 2) = -((κ - 3 * κ₀ - 2) + κ₀) by ring] at h)
    hκ₀ hK₀ (by linarith) hcX0 (by norm_num) hq ha₃ (by linarith) (by linarith)
  exact ⟨h1, h2, fun X hX => (h3 X hX).trans (Logarithm.localBound_le hH hcX hκ₀)⟩

/-- **The tail of the local series, on a graph of degree at most six** (NLM1 Proposition 6.1,
last assertion): under the hypotheses of
`map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six`, the terms of order `> N` of every
nonempty `X` satisfy `∑_{n > N} ‖𝐄ₙ(X)‖ ≤ 2^{-N} 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) d X}`. -/
theorem tsum_norm_localClusterTerm_mayer_add_le_of_degree_le_six [Fintype B] [Fintype T]
    [DecidableRel H.Adj] {𝔹 𝔸 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹]
    [CompleteSpace 𝔹]
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖) (hΔ : ∀ v, H.degree v ≤ 6)
    (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ) (hd : ∀ Y, 0 ≤ d Y) {κ κ₀ K₀ c_X : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + 3 * (#C - 1))
    {Λ : Finset (Finset B)} (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected)
    (hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c_X * (d Y + 1))
    (hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + 3 ≤ ∑ Y ∈ D, (d Y + 3))
    {V : T → 𝔹} {H_cl : ℝ} (hH : 0 ≤ H_cl)
    (hVb : ∀ t, ‖V t‖ ≤ H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * d (sup t)))
    (hK₀ : 0 ≤ K₀) (hcX : 1 ≤ c_X) (hcXκ₀ : c_X ≤ κ₀) (ha₃ : 0 ≤ κ - 5 * κ₀ - 4)
    (hsmall₁ : H_cl ≤ 1) (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
      Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2) {X : Finset B} (hX : X.Nonempty) (N : ℕ) :
    ∑' k, ‖H.overlapGraph.localClusterTerm id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X
          (k + (N + 1))‖ ≤
      (2 : ℝ)⁻¹ ^ N * (14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
        Real.exp (-(κ - 5 * κ₀ - 4) * d X)) := by
  have hκ₀ : 0 ≤ κ₀ := by linarith
  have hcX0 : 0 ≤ c_X := by linarith
  have hq : 2 * H_cl * K₀ * Real.exp ((κ - 3 * κ₀ - 2) * 3) * c_X ≤ 1 / 2 := by
    rw [mul_comm (κ - 3 * κ₀ - 2) 3]; linarith
  have hθ := Logarithm.budget_le hH hcX hcXκ₀ hsmall₃
  refine (tsum_norm_localClusterTerm_mayer_add_le (Δ := 6) (c₁ := c_X) (c₃ := 3)
    (κ₁ := κ - 3 * κ₀ - 2) (θ := 1) (κ' := κ - 5 * κ₀ - 4) ℐ hℐ₁ hΔ hne d hd hcount hG3 hΛc
    hvol hcountΛ hcomp hH hsmall₁
    (fun t => by
      have h := hVb t
      rwa [show -(κ - 2 * κ₀ - 2) = -((κ - 3 * κ₀ - 2) + κ₀) by ring] at h)
    hκ₀ hK₀ (by linarith) hcX0 (by norm_num) hq ha₃ (by linarith) (by linarith) hX N).trans ?_
  exact mul_le_mul_of_nonneg_left (Logarithm.localBound_le hH hcX hκ₀) (by positivity)

/-- **The polynomial approximants on a graph of degree at most six** (NLM1 §6.1): under the
hypotheses of `map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six` (the factorization of `ℐ`
is not needed), every nonempty `X` has `‖𝐄_N(X)‖ ≤ 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) d X}`
and `‖𝐄(X) - 𝐄_N(X)‖ ≤ (#T e / (N + 1)! + 2^{-N}) 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) d X}`,
where `𝐄_N(X) = ∑_{n ≤ N} 𝐄ₙ(K_N)(X)` and `K_N` are the integrated Mayer activities of the Taylor
polynomials `p_N(V) = ∑_{1 ≤ j ≤ N} V^j / j!`. -/
theorem norm_sub_sum_localClusterTerm_expSubOneTaylor_le_of_degree_le_six [Fintype B]
    [Fintype T] [DecidableRel H.Adj] {𝔹 𝔸 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹]
    [NormOneClass 𝔹] [CompleteSpace 𝔹] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]
    [CompleteSpace 𝔸] (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖) (hΔ : ∀ v, H.degree v ≤ 6)
    (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ) (hd : ∀ Y, 0 ≤ d Y) {κ κ₀ K₀ c_X : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + 3 * (#C - 1))
    {Λ : Finset (Finset B)} (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected)
    (hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c_X * (d Y + 1))
    (hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + 3 ≤ ∑ Y ∈ D, (d Y + 3))
    {V : T → 𝔹} {H_cl : ℝ} (hH : 0 ≤ H_cl)
    (hVb : ∀ t, ‖V t‖ ≤ H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * d (sup t)))
    (hK₀ : 0 ≤ K₀) (hcX : 1 ≤ c_X) (hcXκ₀ : c_X ≤ κ₀) (ha₃ : 0 ≤ κ - 5 * κ₀ - 4)
    (hsmall₁ : H_cl ≤ 1) (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
      Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2) {X : Finset B} (hX : X.Nonempty) (N : ℕ) :
    ‖∑ n ∈ range (N + 1), H.overlapGraph.localClusterTerm id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.expSubOneTaylor N (V t)) Y)) Λ X
          n‖ ≤
      14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl * Real.exp (-(κ - 5 * κ₀ - 4) * d X) ∧
    ‖H.overlapGraph.localClusterSum id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X -
      ∑ n ∈ range (N + 1), H.overlapGraph.localClusterTerm id
        (fun Y => ℐ (H.mayerActivity sup (fun t => NormedSpace.expSubOneTaylor N (V t)) Y)) Λ X
          n‖ ≤
      (Fintype.card T * Real.exp 1 / (N + 1).factorial + (2 : ℝ)⁻¹ ^ N) *
        (14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl * Real.exp (-(κ - 5 * κ₀ - 4) * d X)) := by
  have hκ₀ : 0 ≤ κ₀ := by linarith
  have hcX0 : 0 ≤ c_X := by linarith
  have hq : 2 * H_cl * K₀ * Real.exp ((κ - 3 * κ₀ - 2) * 3) * c_X ≤ 1 / 2 := by
    rw [mul_comm (κ - 3 * κ₀ - 2) 3]; linarith
  have hθ := Logarithm.budget_le hH hcX hcXκ₀ hsmall₃
  obtain ⟨h1, h2⟩ := norm_sub_sum_localClusterTerm_expSubOneTaylor_le (Δ := 6) (c₁ := c_X)
    (c₃ := 3) (κ₁ := κ - 3 * κ₀ - 2) (θ := 1) (κ' := κ - 5 * κ₀ - 4) ℐ hℐ₁ hΔ hne d hd hcount
    hG3 hΛc hvol hcountΛ hcomp hH hsmall₁
    (fun t => by
      have h := hVb t
      rwa [show -(κ - 2 * κ₀ - 2) = -((κ - 3 * κ₀ - 2) + κ₀) by ring] at h)
    hκ₀ hK₀ (by linarith) hcX0 (by norm_num) hq ha₃ (by linarith) (by linarith) hX N
  have hb := Logarithm.localBound_le (D := d X) hH hcX hκ₀ (κ := κ) (K₀ := K₀)
  exact ⟨h1.trans hb, h2.trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩

end SimpleGraph
