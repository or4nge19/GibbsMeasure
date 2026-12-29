/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CubeClassPolicy
public import GibbsMeasure.Model.LatticeGauge.CubeGaugeAxial

/-!
# The class of cubes of CMP 99b (3.35) from plaquette bounds, with the coverage displayed

T. Bałaban, CMP 99 (1985), 389, p. 396 (PDF p. 396), (3.35): on every cube `□` of the class of
index `j` there is a gauge transformation `u` with `U^u = e^{iηA}`, `|A| < O(1)Mα₀(L^jη)⁻¹`,
`|∇^η A| < O(1)Mα₀(L^jη)⁻²`; read as `IsCubeClassBackground` (`ξ = L^{-j}`, `b = s M α₀`).

WEAKER THAN THE PRINT (said first): the plaquette bound asked at index `j` is
`α₀ L^{-3j} / (4 π d)`, not the scale `M α₀ L^{-2j}` of (3.35) in bare units: the axial gauge of
`hasCubeGauge_of_plaquette_le` bounds `|∇^ξ Y|` by `2 |Y| / ξ` on boxes of `s M L^j` bare links
and loses `L^j`. The print derives no plaquette criterion for (3.35); the axial gauge from
plaquette bounds is CMP 109 (1.12) in the reading of `hasCubeGauge_of_plaquette_le`.

* `HasCubeGaugeOn.of_forall_box_subset`: a box policy whose boxes lie in `Ξ'` needs the gauge on
  the boxes in `Ξ'` only;
* `hasCubeGauge_layers_of_plaquette_le`: the cube gauge condition (links meeting the box) on EVERY
  box of span at most `s M L^j` whose sites lie in `Ω 0` with layer `j` or `j + 1`, aligned or
  not, from the plaquette bound on a domain `dom j` that covers the enlargement by one link of
  each such box (the coverage hypothesis);
* `IsCubeClassBackground.of_plaquette_le`: the class (3.35) at every index `j ≤ K`, a corollary.

The first conclusion is not empty where the policy of fixed side is: a layer too thin for an
aligned cube of side `s M L^j` holds smaller boxes, on which the gauge is given.
-/

@[expose] public section

open scoped Real

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [CStarAlgebra A]

/-- **A box policy needs the gauge only where its boxes lie**: if every box carrying a link of
the policy `B` lies in `Ξ'`, the cube gauge condition of `B` on `Ξ'` is the one on any `Ξ` (a box
of `Ξ` carrying no link of `B` takes `u = 1`, `Y = 0`). -/
theorem HasCubeGaugeOn.of_forall_box_subset {e : ι → X} {B : X → ℕ → LatticeLink X ι → Prop}
    {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {Ξ Ξ' : Set X} {ξ : ℝ}
    {side : ℕ} {b : ℝ} {U : LatticeLink X ι → unitary A}
    (h : HasCubeGaugeOn e B G hG Ξ' ξ side b U)
    (hB : ∀ x₀ s l, B x₀ s l → latticeBox e x₀ s ⊆ Ξ') :
    HasCubeGaugeOn e B G hG Ξ ξ side b U := by
  intro x₀ s hs _
  by_cases hX : ∃ l, B x₀ s l
  · obtain ⟨l, hl⟩ := hX
    exact h x₀ s hs (hB x₀ s l hl)
  · exact ⟨1, 0, fun _ ↦ G.one_mem, fun l hl ↦ (hX ⟨l, hl⟩).elim,
      fun l _ hl ↦ (hX ⟨l, hl.1⟩).elim⟩

variable [LinearOrder ι]

/-- Said first: the plaquette bound is `α₀ L^{-3j} / (4 π d)`, not the print's scale
`M α₀ L^{-2j}` (the axial gauge loses `L^j` in the gradient); the domain `dom j` of the bound
must contain the enlargement by one link of every box of span at most `s M L^j` in the layers
`j`, `j + 1` of `Ω 0` (`hcov`, the coverage hypothesis); nothing of (3.36).

**The cube gauge condition on the layers from plaquette bounds** (CMP 99b (3.35), PDF p. 396,
through CMP 109 (1.12), `hasCubeGauge_of_plaquette_le`): for `2 ≤ s M`, `0 < α₀`,
`(s M + 3) α₀ < 8 π` and `< 8 ε` (`ε` a radius of Cartan's theorem for `G`), on the torus of
the tower with `s M + 3 ≤ N`, a `G`-valued background whose plaquettes in `dom j` are within
`α₀ L^{-3j} / (4 π d)` of `1` satisfies at the index `j ≤ K` the cube gauge condition
(links meeting the box) at `ξ = L^{-j}`, `side = s M L^j`, `b = s M α₀` on every box of the
layers `j`, `j + 1` of `Ω 0`. -/
theorem hasCubeGauge_layers_of_plaquette_le [Nonempty ι] {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {ε : ℝ}
    (hε : ∀ x : A, ‖x‖ < ε → NormedSpace.exp x ∈ (↑) '' (G : Set (unitary A)) →
      x ∈ Unitary.lieAlgebra G hG)
    {s M : ℕ} {α₀ : ℝ} (hsM : 2 ≤ s * M) (hα₀ : 0 < α₀) (hαπ : (s * M + 3) * α₀ < 8 * π)
    (hαε : (s * M + 3) * α₀ < 8 * ε) {L N K : ℕ} (hL : 1 ≤ L) (hN : s * M + 3 ≤ N)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {dom : ℕ → Set (LatticePlaquette (ι → ZMod (towerSize L N K)) ι)}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} (hUG : ∀ l, U l ∈ G)
    (hcov : ∀ j, j ≤ K → ∀ (x₀ : ι → ZMod (towerSize L N K)) (n : ℕ), n ≤ s * (M * L ^ j) →
      latticeBox (Pi.single · 1) x₀ n ⊆
        {x | x ∈ Ω 0 ∧ (Multiscale.layer K Ω x = j ∨ Multiscale.layer K Ω x = j + 1)} →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p.InCornerBox (x₀ - ∑ μ, Pi.single μ 1) (n + 3) → p ∈ dom j)
    (hplaq : ∀ j, j ≤ K → ∀ p ∈ dom j,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * ((L : ℝ) ^ j)⁻¹ ^ 3 / (4 * π * Fintype.card ι))
    {j : ℕ} (hj : j ≤ K) :
    HasCubeGauge (Pi.single · 1) G hG
      {x | x ∈ Ω 0 ∧ (Multiscale.layer K Ω x = j ∨ Multiscale.layer K Ω x = j + 1)}
      ((L : ℝ) ^ j)⁻¹ (s * (M * L ^ j)) (s * M * α₀) U := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hL)
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hsM' : (2 : ℝ) ≤ s * M := by exact_mod_cast hsM
  -- the torus holds the enlarged boxes
  have h1 : 1 ≤ L ^ j := Nat.one_le_pow _ _ hL
  have h2 : L ^ j ≤ L ^ K := Nat.pow_le_pow_right hL hj
  have hside : s * (M * L ^ j) + 3 ≤ towerSize L N K := by
    rw [towerSize_eq K]
    calc s * (M * L ^ j) + 3 ≤ (s * M + 3) * L ^ j := by nlinarith
      _ ≤ N * L ^ j := Nat.mul_le_mul_right _ hN
      _ ≤ N * L ^ K := Nat.mul_le_mul_left _ h2
      _ = L ^ K * N := Nat.mul_comm _ _
  have : NeZero (towerSize L N K) := ⟨by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((L : ℝ) ^ j)⁻¹ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = s * (M * L ^ j) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = α₀ * q ^ 3 / (4 * π * Fintype.card ι) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ inv_pos.2 (by linarith)
  have hq1 : q ≤ 1 := hq ▸ inv_le_one_of_one_le₀ hLj
  have hLq : (L : ℝ) ^ j * q = 1 := by rw [hq]; exact mul_inv_cancel₀ (by linarith)
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq3 : q ^ 3 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq2q : q ^ 2 ≤ q := by nlinarith
  -- the constant `D = d (S + 3) δ` of the axial gauge
  have hSq : (S : ℝ) * q ^ 3 = s * M * q ^ 2 := by
    rw [hS]
    push_cast
    calc (s : ℝ) * (M * L ^ j) * q ^ 3 = s * M * q ^ 2 * ((L : ℝ) ^ j * q) := by ring
      _ = s * M * q ^ 2 := by rw [hLq, mul_one]
  have hDeq : (Fintype.card ι : ℝ) * ((S : ℝ) + 3) * δ =
      (s * M * q ^ 2 + 3 * q ^ 3) * α₀ / (4 * π) := by
    have e : (Fintype.card ι : ℝ) * ((S : ℝ) + 3) * δ =
        ((S : ℝ) * q ^ 3 + 3 * q ^ 3) * α₀ / (4 * π) := by
      rw [hδ]
      field_simp
    rw [e, hSq]
  have hX0 : 0 < (s * M * q ^ 2 + 3 * q ^ 3) * α₀ := by positivity
  have hXle : (s * M * q ^ 2 + 3 * q ^ 3) * α₀ ≤ (s * M + 3) * α₀ := by
    refine mul_le_mul_of_nonneg_right ?_ hα₀.le
    have : (s : ℝ) * M * q ^ 2 ≤ s * M := mul_le_of_le_one_right (by positivity) hq2
    linarith
  have hkey : (s * M * q ^ 2 + 3 * q ^ 3) * α₀ < 4 * q ^ 2 * (s * M * α₀) := by
    have hqs : 0 < (s : ℝ) * M - q := by linarith
    have hp := mul_pos (mul_pos (pow_pos hq0 2) hα₀) hqs
    nlinarith [hp]
  have hb : q ^ 2 * (s * M * α₀) ≤ q * (s * M * α₀) :=
    mul_le_mul_of_nonneg_right hq2q (by positivity)
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  rw [← hq, ← hS]
  refine hasCubeGauge_of_plaquette_le hε hq0.ne' (hS ▸ hside) hUG hδ0 ?_ ?_ ?_ ?_ ?_
  · intro x₀ n hn hsub p hp
    have hp' := hplaq j hj p (hcov j hj x₀ n (hS ▸ hn) hsub p hp)
    rw [hδ, hq]
    exact hp'
  · rw [hDeq, div_lt_iff₀ (by positivity)]
    linarith
  · rw [hDeq]
    have e : π / 2 * ((s * M * q ^ 2 + 3 * q ^ 3) * α₀ / (4 * π)) =
        (s * M * q ^ 2 + 3 * q ^ 3) * α₀ / 8 := by
      field_simp
      ring
    rw [e]
    linarith
  · rw [hDeq, abs_of_pos hq0]
    have e : π / 2 * ((s * M * q ^ 2 + 3 * q ^ 3) * α₀ / (4 * π)) =
        (s * M * q ^ 2 + 3 * q ^ 3) * α₀ / 8 := by
      field_simp
      ring
    rw [e]
    linarith
  · rw [hDeq]
    have e : π * ((s * M * q ^ 2 + 3 * q ^ 3) * α₀ / (4 * π)) =
        (s * M * q ^ 2 + 3 * q ^ 3) * α₀ / 4 := by
      field_simp
    rw [e]
    linarith

/-- Said first: the plaquette bound is `α₀ L^{-3j} / (4 π d)`, not the print's scale
`M α₀ L^{-2j}`; the coverage hypothesis `hcov` is displayed; nothing of (3.36).

**CMP 99b (3.35) from plaquette bounds** (PDF p. 396): under the hypotheses of
`hasCubeGauge_layers_of_plaquette_le` at every index `j ≤ K`, the background is of the class
`IsCubeClassBackground`: the cubes of `cubeClassPolicy` lie in the layers `j`, `j + 1` of `Ω 0`,
and their inner links meet them. -/
theorem IsCubeClassBackground.of_plaquette_le [Nonempty ι] {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {ε : ℝ}
    (hε : ∀ x : A, ‖x‖ < ε → NormedSpace.exp x ∈ (↑) '' (G : Set (unitary A)) →
      x ∈ Unitary.lieAlgebra G hG)
    {s M : ℕ} {α₀ : ℝ} (hsM : 2 ≤ s * M) (hα₀ : 0 < α₀) (hαπ : (s * M + 3) * α₀ < 8 * π)
    (hαε : (s * M + 3) * α₀ < 8 * ε) {L N K : ℕ} (hL : 1 ≤ L) (hN : s * M + 3 ≤ N)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {dom : ℕ → Set (LatticePlaquette (ι → ZMod (towerSize L N K)) ι)}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} (hUG : ∀ l, U l ∈ G)
    (hcov : ∀ j, j ≤ K → ∀ (x₀ : ι → ZMod (towerSize L N K)) (n : ℕ), n ≤ s * (M * L ^ j) →
      latticeBox (Pi.single · 1) x₀ n ⊆
        {x | x ∈ Ω 0 ∧ (Multiscale.layer K Ω x = j ∨ Multiscale.layer K Ω x = j + 1)} →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p.InCornerBox (x₀ - ∑ μ, Pi.single μ 1) (n + 3) → p ∈ dom j)
    (hplaq : ∀ j, j ≤ K → ∀ p ∈ dom j,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * ((L : ℝ) ^ j)⁻¹ ^ 3 / (4 * π * Fintype.card ι)) :
    IsCubeClassBackground G hG L N K M s Ω α₀ U := by
  intro j hj
  exact HasCubeGaugeOn.of_forall_box_subset
    (HasCubeGaugeOn.of_le (fun _ _ _ hl ↦ hl.2.2.2.2.meets)
      (hasCubeGauge_layers_of_plaquette_le hε hsM hα₀ hαπ hαε hL hN hUG hcov hplaq hj))
    fun _ _ _ hl x hx ↦ hl.2.2.1 x hx

end LatticeGauge
