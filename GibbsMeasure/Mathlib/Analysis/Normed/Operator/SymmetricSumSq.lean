/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Max

/-!
# A symmetric bilinear map bounded by a supremum and a sum is bounded by a sum of squares

For a symmetric continuous bilinear map `B` on fields `ι → E` over a finite index type with
`‖B u δ‖ ≤ M ‖u_s‖ ∑_{b ∈ s} ‖δ b‖` (`u_s` the restriction of `u` to a finite set `s` of
indices), the diagonal obeys `‖B u u‖ ≤ 3 M ∑_{b ∈ s} ‖u b‖²`.

* `ContinuousLinearMap.norm_apply_apply_le_three_mul_sum_sq_of_symm`.
-/

@[expose] public section

/-- A symmetric bilinear map on fields over a finite index type which is bounded by
`M ‖u_s‖ ∑_{b ∈ s} ‖δ b‖` (supremum norm in one slot, sum in the other) is bounded on the
diagonal by `3 M ∑_{b ∈ s} ‖u b‖²`. Proof: remove a largest value and induct. -/
theorem ContinuousLinearMap.norm_apply_apply_le_three_mul_sum_sq_of_symm
    {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (B : (ι → E) →L[𝕜] (ι → E) →L[𝕜] F) (hsymm : ∀ u v, B u v = B v u) {M : ℝ} (hM : 0 ≤ M)
    (s : Finset ι)
    (h : ∀ u δ : ι → E, ‖B u δ‖ ≤ M * ‖fun b ↦ if b ∈ s then u b else 0‖ * ∑ b ∈ s, ‖δ b‖)
    (u : ι → E) : ‖B u u‖ ≤ 3 * M * ∑ b ∈ s, ‖u b‖ ^ 2 := by
  have key : ∀ (n : ℕ) (t : Finset ι), t.card = n → t ⊆ s → ∀ u : ι → E,
      (∀ b ∈ s, b ∉ t → u b = 0) → ‖B u u‖ ≤ 3 * M * ∑ b ∈ t, ‖u b‖ ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro t ht _ u hu
      have ht0 : t = ∅ := Finset.card_eq_zero.1 ht
      have hres : (fun b ↦ if b ∈ s then u b else 0) = (0 : ι → E) := by
        funext b
        by_cases hb : b ∈ s
        · simp [hb, hu b hb (by simp [ht0])]
        · simp [hb]
      have h0 := h u u
      rw [hres, norm_zero, mul_zero, zero_mul] at h0
      rw [ht0, Finset.sum_empty, mul_zero]
      exact h0
    | succ n ih =>
      intro t ht hts u hu
      have hne : t.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨b₀, hb₀, hmax⟩ := t.exists_max_image (fun b ↦ ‖u b‖) hne
      have hb₀s : b₀ ∈ s := hts hb₀
      obtain ⟨v, hv⟩ : ∃ v : ι → E, v = Pi.single b₀ (u b₀) := ⟨_, rfl⟩
      obtain ⟨u', hu'⟩ : ∃ u' : ι → E, u' = Function.update u b₀ 0 := ⟨_, rfl⟩
      have hu'b : ∀ b, b ≠ b₀ → u' b = u b := fun b hb ↦ by simp [hu', hb]
      have hu'0 : u' b₀ = 0 := by simp [hu']
      have hvb : ∀ b, b ≠ b₀ → v b = 0 := fun b hb ↦ by simp [hv, hb]
      have hv0 : v b₀ = u b₀ := by simp [hv]
      have hsum : u = u' + v := by
        funext b
        by_cases hb : b = b₀
        · rw [Pi.add_apply, hb, hu'0, hv0, zero_add]
        · rw [Pi.add_apply, hu'b b hb, hvb b hb, add_zero]
      have hIH := ih (t.erase b₀) (by rw [Finset.card_erase_of_mem hb₀, ht]; omega)
        ((Finset.erase_subset _ _).trans hts) u' (fun b hbs hbt ↦ by
          by_cases hb : b = b₀
          · rw [hb, hu'0]
          · rw [hu'b b hb]
            exact hu b hbs fun hbt' ↦ hbt (Finset.mem_erase.2 ⟨hb, hbt'⟩))
      have hsumE : ∑ b ∈ t.erase b₀, ‖u' b‖ ^ 2 = ∑ b ∈ t.erase b₀, ‖u b‖ ^ 2 :=
        Finset.sum_congr rfl fun b hb ↦ by rw [hu'b b (Finset.ne_of_mem_erase hb)]
      rw [hsumE] at hIH
      have ha0 : 0 ≤ ‖u b₀‖ := norm_nonneg _
      have hresu : ‖fun b ↦ if b ∈ s then u' b else 0‖ ≤ ‖u b₀‖ := by
        refine (pi_norm_le_iff_of_nonneg ha0).2 fun b ↦ ?_
        change ‖if b ∈ s then u' b else 0‖ ≤ ‖u b₀‖
        by_cases hbs : b ∈ s
        · simp only [hbs, ↓reduceIte]
          by_cases hb : b = b₀
          · rw [hb, hu'0, norm_zero]
            exact ha0
          · rw [hu'b b hb]
            by_cases hbt : b ∈ t
            · exact hmax b hbt
            · rw [hu b hbs hbt, norm_zero]
              exact ha0
        · simp only [hbs, ↓reduceIte, norm_zero]
          exact ha0
      have hresv : ‖fun b ↦ if b ∈ s then v b else 0‖ ≤ ‖u b₀‖ := by
        refine (pi_norm_le_iff_of_nonneg ha0).2 fun b ↦ ?_
        change ‖if b ∈ s then v b else 0‖ ≤ ‖u b₀‖
        by_cases hbs : b ∈ s
        · simp only [hbs, ↓reduceIte]
          by_cases hb : b = b₀
          · rw [hb, hv0]
          · rw [hvb b hb, norm_zero]
            exact ha0
        · simp only [hbs, ↓reduceIte, norm_zero]
          exact ha0
      have hsv : ∑ b ∈ s, ‖v b‖ = ‖u b₀‖ := by
        rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by rw [hvb b hb, norm_zero])
          (fun hb ↦ absurd hb₀s hb), hv0]
      have h1 : ‖B u' v‖ ≤ M * ‖u b₀‖ * ‖u b₀‖ := by
        have h1' := h u' v
        rw [hsv] at h1'
        exact h1'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hresu hM) ha0)
      have h2 : ‖B v u'‖ ≤ M * ‖u b₀‖ * ‖u b₀‖ := by
        rw [hsymm v u']
        exact h1
      have h3 : ‖B v v‖ ≤ M * ‖u b₀‖ * ‖u b₀‖ := by
        have h3' := h v v
        rw [hsv] at h3'
        exact h3'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hresv hM) ha0)
      have hB : B u u = B u' u' + B u' v + B v u' + B v v := by
        rw [hsum]
        simp only [map_add, _root_.add_apply]
        abel
      have hsplit : ∑ b ∈ t, ‖u b‖ ^ 2 = ‖u b₀‖ ^ 2 + ∑ b ∈ t.erase b₀, ‖u b‖ ^ 2 :=
        (Finset.add_sum_erase t (fun b ↦ ‖u b‖ ^ 2) hb₀).symm
      rw [hB, hsplit]
      calc ‖B u' u' + B u' v + B v u' + B v v‖
          ≤ ‖B u' u'‖ + ‖B u' v‖ + ‖B v u'‖ + ‖B v v‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        _ ≤ 3 * M * ∑ b ∈ t.erase b₀, ‖u b‖ ^ 2 + M * ‖u b₀‖ * ‖u b₀‖ +
            M * ‖u b₀‖ * ‖u b₀‖ + M * ‖u b₀‖ * ‖u b₀‖ :=
            add_le_add (add_le_add (add_le_add hIH h1) h2) h3
        _ = 3 * M * (‖u b₀‖ ^ 2 + ∑ b ∈ t.erase b₀, ‖u b‖ ^ 2) := by ring
  exact key s.card s rfl (Finset.Subset.refl s) u fun b hb hb' ↦ absurd hb hb'

/-- The scalar form `B u v = ∑ b, u b * v b` on `Fin 2 → ℝ` satisfies the hypotheses of
`ContinuousLinearMap.norm_apply_apply_le_three_mul_sum_sq_of_symm` with `s = univ`, `M = 1`.
Exercises: (iii) non-degeneracy, `B ≠ 0` (the last conjunct); nothing about the conclusion. -/
example : ∃ B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ,
    (∀ u v, B u v = ∑ b, u b * v b) ∧ (∀ u v, B u v = B v u) ∧
    (∀ u δ : Fin 2 → ℝ, ‖B u δ‖ ≤
      1 * ‖fun b ↦ if b ∈ Finset.univ then u b else 0‖ * ∑ b ∈ Finset.univ, ‖δ b‖) ∧
    B (Pi.single 0 1) (Pi.single 0 1) = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ,
      ∀ u v, B u v = ∑ b, u b * v b :=
    ⟨∑ b : Fin 2, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) b).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) b),
      fun u v ↦ by simp [Fin.sum_univ_two]⟩
  refine ⟨B, hB, fun u v ↦ ?_, fun u δ ↦ ?_, ?_⟩
  · rw [hB, hB]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  · have hu : (fun b ↦ if b ∈ Finset.univ then u b else 0) = u := funext fun b ↦ by simp
    rw [hB, hu, one_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u b) (norm_nonneg _)
  · rw [hB]
    simp [Fin.sum_univ_two]

/-! ### Axiom guards -/

/-- info:
'ContinuousLinearMap.norm_apply_apply_le_three_mul_sum_sq_of_symm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.norm_apply_apply_le_three_mul_sum_sq_of_symm
