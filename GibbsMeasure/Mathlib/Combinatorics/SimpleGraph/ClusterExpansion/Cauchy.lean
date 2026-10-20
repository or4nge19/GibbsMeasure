/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Polydisc
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Analytic
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Family

/-!
# Cauchy bounds for the cluster series in interpolation parameters

Let the activities `w x s` of a finite family `Λ` of polymers depend analytically on parameters
`s` in a polydisc `P = ∏ᵢ {|sᵢ| < rᵢ}` of `ι → ℂ`, `ι` finite (Bałaban's interpolation parameters
`s(Δ)`, `t(Y)`, `t_□`). The cluster series `L(s)` and its local terms `P_Y(s)` are analytic on `P`
(`SimpleGraph.KoteckyPreissCriterion.analyticOnNhd_tsum_clusterTerm`,
`SimpleGraph.KoteckyPreissCriterion.analyticOnNhd_localClusterSum`), and their bounds, uniform on
`P`, pass to mixed differences and mixed derivatives at `0` (`norm_mixedFwdDiff_le`,
`norm_iteratedFDeriv_apply_pi_single_le`):

* `SimpleGraph.KoteckyPreissCriterion.norm_mixedFwdDiff_tsum_clusterTerm_le`,
  `SimpleGraph.KoteckyPreissCriterion.norm_iteratedFDeriv_tsum_clusterTerm_le`: under the
  Kotecký–Preiss criterion for a majorant `κ ≥ ‖w‖` on `P`, `‖Δ_σ L (0)‖ ≤ B ∏_{i ∈ σ} 2 / rᵢ`
  (if `rᵢ > 1` on `σ`) and `‖∂_{v 1} ⋯ ∂_{v n} L (0)‖ ≤ B / ∏ₗ r (v l)` (distinct `v l`),
  `B = ∑_{x ∈ Λ} κ x e^{a x}`;
* `SimpleGraph.norm_mixedFwdDiff_localClusterSum_le_of_size`,
  `SimpleGraph.norm_iteratedFDeriv_localClusterSum_le_of_size`: for polymers with a size, under
  (G1)–(G3) on `Λ` and `‖w x s‖ ≤ ε e^{-κ d (supp x)}` on `P`, the same for the local term `P_Y`
  with `B = ε K₀ e^{c₁} e^{-κ' d Y}`.

With `rᵢ = e^{κ₁}` the factor `2 / rᵢ ≤ e^{-(κ₁ - 1)}` per parameter is Bałaban's estimate of the
decoupled terms, CMP 116 (1.23)–(1.24); the mixed derivatives give his Cauchy bounds in the
parameters `t_□`, `τ(Y)` ((1.22), (2.14)).
-/

@[expose] public section

noncomputable section

open Finset Metric Set

namespace SimpleGraph

variable {α ι : Type*} {r : ι → ℝ}

theorem zero_mem_univ_pi_ball (hr : ∀ i, 0 < r i) :
    (0 : ι → ℂ) ∈ univ.pi fun i => ball (0 : ℂ) (r i) :=
  fun i _ => mem_ball_self (hr i)

theorem isOpen_univ_pi_ball [Finite ι] : IsOpen (univ.pi fun i => ball (0 : ℂ) (r i)) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_ball

variable [Fintype ι] [DecidableEq ι]

namespace KoteckyPreissCriterion

variable [DecidableEq α] {G : SimpleGraph α} [G.LocallyFinite] {κ a : α → ℝ}
  {w : α → (ι → ℂ) → ℂ} {Λ : Finset α}

/-- **Cauchy bound for the mixed differences of the cluster series**: under the Kotecký–Preiss
criterion for a majorant of activities analytic on the polydisc `∏ᵢ {|sᵢ| < rᵢ}`, the mixed
difference over `σ` (`rᵢ > 1` on `σ`) at `0` of the cluster series is at most
`(∑_{x ∈ Λ} κ x e^{a x}) ∏_{i ∈ σ} 2 / rᵢ`. -/
theorem norm_mixedFwdDiff_tsum_clusterTerm_le (h : G.KoteckyPreissCriterion κ a)
    (hr : ∀ i, 0 < r i) (han : ∀ x ∈ Λ, AnalyticOnNhd ℂ (w x) (univ.pi fun i => ball 0 (r i)))
    (hw : ∀ x, ∀ s ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ‖w x s‖ ≤ κ x) (σ : Finset ι)
    (hσ : ∀ i ∈ σ, 1 < r i) :
    ‖mixedFwdDiff (fun i => Pi.single i 1) σ
        (fun s => ∑' n, G.clusterTerm (fun x => w x s) Λ n) 0‖ ≤
      (∑ v ∈ Λ, κ v * Real.exp (a v)) * ∏ i ∈ σ, (2 / r i) :=
  norm_mixedFwdDiff_le
    (h.analyticOnNhd_tsum_clusterTerm isOpen_univ_pi_ball han hw).differentiableOn
    (fun s hs => h.norm_tsum_clusterTerm_le (fun x => hw x s hs) Λ) σ hσ
    (zero_mem_univ_pi_ball hr) fun _ _ => rfl

/-- **Cauchy bound for the mixed derivatives of the cluster series**: under the Kotecký–Preiss
criterion for a majorant of activities analytic on the polydisc `∏ᵢ {|sᵢ| < rᵢ}`, for distinct
directions `v l`, `‖∂_{v 1} ⋯ ∂_{v n} L (0)‖ ≤ (∑_{x ∈ Λ} κ x e^{a x}) / ∏ₗ r (v l)`. -/
theorem norm_iteratedFDeriv_tsum_clusterTerm_le (h : G.KoteckyPreissCriterion κ a)
    (hr : ∀ i, 0 < r i) (han : ∀ x ∈ Λ, AnalyticOnNhd ℂ (w x) (univ.pi fun i => ball 0 (r i)))
    (hw : ∀ x, ∀ s ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ‖w x s‖ ≤ κ x) {n : ℕ}
    {v : Fin n → ι} (hv : Function.Injective v) :
    ‖iteratedFDeriv ℂ n (fun s => ∑' n, G.clusterTerm (fun x => w x s) Λ n) 0
        (fun l => Pi.single (v l) 1)‖ ≤
      (∑ v ∈ Λ, κ v * Real.exp (a v)) / ∏ l, r (v l) :=
  norm_iteratedFDeriv_apply_pi_single_le hr
    (h.analyticOnNhd_tsum_clusterTerm isOpen_univ_pi_ball han hw)
    (fun s hs => h.norm_tsum_clusterTerm_le (fun x => hw x s hs) Λ) hv

end KoteckyPreissCriterion

/-! ### Local terms of polymers with a size -/

section Size

variable {B : Type*} [DecidableEq B] {G : SimpleGraph α} {supp : α → Finset B}
  {d : Finset B → ℝ} {ε κ κ' κ₀ K₀ c c₁ : ℝ} {Λ : Finset α} {w : α → (ι → ℂ) → ℂ}

omit [DecidableEq ι] in
/-- Analyticity of the local terms of a finite family of polymers with a size, in parameters:
under (G1), (G2) on `Λ` and `‖w x s‖ ≤ ε e^{-κ d (supp x)}` on the polydisc, `s ↦ P_Y(s)` is
analytic on it. -/
theorem analyticOnNhd_localClusterSum_of_size (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1)
    (han : ∀ x ∈ Λ, AnalyticOnNhd ℂ (w x) (univ.pi fun i => ball 0 (r i)))
    (hw : ∀ x ∈ Λ, ∀ s ∈ univ.pi (fun i => ball (0 : ℂ) (r i)),
      ‖w x s‖ ≤ ε * Real.exp (-κ * d (supp x))) (Y : Finset B) :
    AnalyticOnNhd ℂ (fun s => G.localClusterSum supp (fun x => w x s) Λ Y)
      (univ.pi fun i => ball 0 (r i)) := by
  classical
  have hKP := KoteckyPreissCriterion.comap_val_of_size G supp d hne hG hε hd hG1 hG2 hκ hA
    (κ' := κ') (c := c)
  have h := hKP.analyticOnNhd_localClusterSum (fun x : Λ => supp x) isOpen_univ_pi_ball
    (w := fun (x : Λ) s => w x s) (Λ := univ) (fun x _ => han x x.2)
    (fun x s hs => norm_le_sizeMajorant (w := fun y => w y s) (supp := supp) hd hε hκ' hc
      (hw x x.2 s hs)) Y
  have e : (fun s => (G.comap ((↑) : Λ → α)).localClusterSum (fun x => supp x)
      (fun x => w x s) univ Y) = fun s => G.localClusterSum supp (fun x => w x s) Λ Y :=
    funext fun s => localClusterSum_comap_val G supp (fun y => w y s) Λ Y
  exact e ▸ h

/-- **Cauchy bound for the decoupled local terms** (CMP 116 (1.23)–(1.24)): for polymers with a
size, under (G1)–(G3) on `Λ`, with activities analytic on the polydisc `∏ᵢ {|sᵢ| < rᵢ}` and
`‖w x s‖ ≤ ε e^{-κ d (supp x)}` there, the mixed difference over `σ` (`rᵢ > 1` on `σ`) at `0` of
a nonempty local term is at most `ε K₀ e^{c₁} e^{-κ' d Y} ∏_{i ∈ σ} 2 / rᵢ`. -/
theorem norm_mixedFwdDiff_localClusterSum_le_of_size (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) (hr : ∀ i, 0 < r i)
    (han : ∀ x ∈ Λ, AnalyticOnNhd ℂ (w x) (univ.pi fun i => ball 0 (r i)))
    (hw : ∀ x ∈ Λ, ∀ s ∈ univ.pi (fun i => ball (0 : ℂ) (r i)),
      ‖w x s‖ ≤ ε * Real.exp (-κ * d (supp x))) (σ : Finset ι) (hσ : ∀ i ∈ σ, 1 < r i)
    {Y : Finset B} (hY : Y.Nonempty) :
    ‖mixedFwdDiff (fun i => Pi.single i 1) σ
        (fun s => G.localClusterSum supp (fun x => w x s) Λ Y) 0‖ ≤
      ε * K₀ * Real.exp c₁ * Real.exp (-(κ' * d Y)) * ∏ i ∈ σ, (2 / r i) :=
  norm_mixedFwdDiff_le (analyticOnNhd_localClusterSum_of_size hne hG hε hκ' hc hd hG1 hG2 hκ hA
      han hw Y).differentiableOn
    (fun s hs => norm_localClusterSum_le_of_size hne hG hε hκ' hc hd hG1 hG2 hG3 hκ hA
      (fun x hx => hw x hx s hs) hY) σ hσ (zero_mem_univ_pi_ball hr) fun _ _ => rfl

/-- **Cauchy bound for the mixed derivatives of the local terms**: under the hypotheses of
`norm_mixedFwdDiff_localClusterSum_le_of_size`, for distinct directions `v l`,
`‖∂_{v 1} ⋯ ∂_{v n} P_Y (0)‖ ≤ ε K₀ e^{c₁} e^{-κ' d Y} / ∏ₗ r (v l)`. -/
theorem norm_iteratedFDeriv_localClusterSum_le_of_size (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) (hr : ∀ i, 0 < r i)
    (han : ∀ x ∈ Λ, AnalyticOnNhd ℂ (w x) (univ.pi fun i => ball 0 (r i)))
    (hw : ∀ x ∈ Λ, ∀ s ∈ univ.pi (fun i => ball (0 : ℂ) (r i)),
      ‖w x s‖ ≤ ε * Real.exp (-κ * d (supp x))) {Y : Finset B} (hY : Y.Nonempty) {n : ℕ}
    {v : Fin n → ι} (hv : Function.Injective v) :
    ‖iteratedFDeriv ℂ n (fun s => G.localClusterSum supp (fun x => w x s) Λ Y) 0
        (fun l => Pi.single (v l) 1)‖ ≤
      ε * K₀ * Real.exp c₁ * Real.exp (-(κ' * d Y)) / ∏ l, r (v l) :=
  norm_iteratedFDeriv_apply_pi_single_le hr
    (analyticOnNhd_localClusterSum_of_size hne hG hε hκ' hc hd hG1 hG2 hκ hA han hw Y)
    (fun s hs => norm_localClusterSum_le_of_size hne hG hε hκ' hc hd hG1 hG2 hG3 hκ hA
      (fun x hx => hw x hx s hs) hY) hv

end Size

end SimpleGraph
