/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxPlaneStep

/-!
# Clearing planes of a link exponent by single-plane shifts

The lowest-plane eliminations of [LP1, thm:diag-polynomial-reduction] on the exponent
(QED3.tex 31a47c5:3986–4019), with the coexact correction kept as its LIST of single-plane shifts
and with depth in the box, over any commutative ring (the real exponents `d*β` of curvature
characters): a link cochain `δ` of `ℤ^{n+1}` with no temporal link from the plane `a - 1` and no
divergence on the planes `a, …, a + N - 1` is cleared on these planes by `N` plane shifts `uᵢ`,
`uᵢ` on the spatial links of the plane `a + i + 1`, pairwise disjoint, one unit of depth less than
the exponent they clear (`exists_planeShiftList_lowest`); symmetrically the highest planes
`t, …, t - N + 1` (no temporal link leaving the plane `t`) by `N` downward plane shifts on the
planes `t - N, …, t - 1` (`exists_planeShiftList_highest`). This is the input of the iterated real
shift `chamberFunctional_boxIntegrand_realShiftList` (each shift on one plane).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain

namespace AbelianGauge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {R : Type*} [CommRing R]

/-- **Clearing the lowest planes by single-plane shifts** ([LP1, eq:diag-lowest-plane-charge,
eq:diag-outer-cancellation], iterated): if `δ` vanishes on the links `x → x + e μ` from the plane
`a - 1`, has no divergence on the planes `a, …, a + N - 1` and lives at depth `E + 2N`, there are
`N` shifts, each on the spatial links of one plane `a + 1, …, a + N` at depth `E + 1`, pairwise
disjoint, whose sum `κ` makes `δ + d*dκ` vanish on every link based in the planes
`a, …, a + N - 1`, changes nothing off the planes `a, …, a + N + 1`, and leaves `δ + d*dκ` at
depth `E`. -/
theorem exists_planeShiftList_lowest (μ : Fin (n + 1)) (a : ℤ) (N : ℕ) :
    ∀ (E : ℕ) (δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R),
      (∀ x : Fin (n + 1) → ℤ, x μ = a - 1 → δ (linkEquiv (x, μ)) = 0) →
      (∀ x : Fin (n + 1) → ℤ, ∀ i < N, x μ = a + i →
        codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 0 δ
          (vertexEquiv x) = 0) →
      (∀ b, δ b ≠ 0 → IsInnerIn B (E + 2 * N) b.site) →
      ∃ us : List (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R),
        (∀ u ∈ us, ∃ m : ℤ, a + 1 ≤ m ∧ m ≤ a + N ∧ ∀ b, u b ≠ 0 →
          b.site μ = m ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B (E + 1) b.site) ∧
        us.Pairwise (fun u u' ↦ ∀ b, u b = 0 ∨ u' b = 0) ∧
        (∀ (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1)), ∀ i < N, x μ = a + i →
          δ (linkEquiv (x, ν)) + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) 1 (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
              (Pi.single ν 1)) 1 us.sum) (linkEquiv (x, ν)) = 0) ∧
        (∀ (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1)), (∀ i : ℕ, i ≤ N + 1 → x μ ≠ a + i) →
          codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
              us.sum) (linkEquiv (x, ν)) = 0) ∧
        ∀ b, δ b + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us.sum) b ≠ 0 → IsInnerIn B E b.site := by
  have hH0 : (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)
      ((fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) μ) = 1 := by simp
  have hHs : ∀ ν, ν ≠ μ → (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)
      ((fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) ν) = 0 := fun ν hν ↦ by
    simp [Ne.symm hν]
  induction N with
  | zero =>
    intro E δ _ _ hin
    refine ⟨[], fun u hu ↦ absurd hu List.not_mem_nil, List.Pairwise.nil,
      fun x ν i hi ↦ absurd hi (Nat.not_lt_zero i), fun x ν _ ↦ by simp, fun b hb ↦ ?_⟩
    simp only [List.sum_nil, map_zero, Pi.zero_apply, add_zero] at hb
    simpa using hin b hb
  | succ N ih =>
    intro E δ hδ hdiv hin
    obtain ⟨us, hus, hpw, h1, h2, h3⟩ := ih (E + 2) δ hδ (fun x i hi ↦ hdiv x i (by omega))
      fun b hb ↦ (hin b hb).mono (by omega)
    -- the exponent after the first `N` planes, and the plane `a + N`
    have hδ' : ∀ x : Fin (n + 1) → ℤ, (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) x = a + N - 1 →
        (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us.sum)) (linkEquiv (x, μ)) = 0 := by
      intro x hx
      have hx' : x μ = a + N - 1 := by simpa using hx
      by_cases hN : N = 0
      · subst hN
        rw [Pi.add_apply, hδ x (by simpa using hx'), zero_add]
        exact h2 x μ fun i hi h ↦ by omega
      · exact h1 x μ (N - 1) (by omega) (by omega)
    have hdiv' : ∀ x : Fin (n + 1) → ℤ, (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) x = a + N →
        codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 0
          (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
              us.sum)) (vertexEquiv x) = 0 := by
      intro x hx
      rw [map_add, Pi.add_apply, codiff_codiff, Pi.zero_apply, add_zero]
      exact hdiv x N (by omega) (by simpa using hx)
    have hk : ∀ b, (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          us.sum)) b ≠ 0 → IsInnerIn B (E + 1 + 1) b.site := h3
    have hu := planeShift_ne_zero μ hk (a + N)
    refine ⟨us ++ [planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
      (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (a + N)
        (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us.sum))], ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu'
      rcases List.mem_append.1 hu' with hu' | hu'
      · obtain ⟨m, hm1, hm2, hm⟩ := hus u hu'
        exact ⟨m, hm1, by push_cast; omega, fun b hb ↦
          ⟨(hm b hb).1, (hm b hb).2.1, (hm b hb).2.2.mono (by omega)⟩⟩
      · rw [List.mem_singleton.1 hu']
        exact ⟨a + N + 1, by omega, by push_cast; omega, fun b hb ↦
          ⟨(hu b hb).2.1, (hu b hb).2.2, (hu b hb).1⟩⟩
    · refine List.pairwise_append.2 ⟨hpw, List.pairwise_singleton _ _, fun u hu' u' hu'' b ↦ ?_⟩
      rw [List.mem_singleton.1 hu'']
      obtain ⟨m, hm1, hm2, hm⟩ := hus u hu'
      by_cases h : u b = 0
      · exact Or.inl h
      · refine Or.inr (by_contra fun h' ↦ ?_)
        have e1 := (hu b h').2.1
        have e2 := (hm b h).1
        omega
    · intro x ν i hi hx
      rw [List.sum_append, List.sum_singleton, map_add, map_add, Pi.add_apply, ← add_assoc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [h1 x ν i hi hx, zero_add]
        exact codiff_coboundary_planeShift_eq_zero
          (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
          (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs
          (by simpa using (show x μ ≠ a + N by omega))
          (by simpa [add_assoc] using (show x μ ≠ a + (N + 1) by omega))
          (by simpa [add_assoc] using (show x μ ≠ a + (N + 2) by omega)) ν
      · exact add_codiff_coboundary_planeShift_eq_zero
          (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
          (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs two_ne_zero hδ' hdiv'
          (by simpa using hx) ν
    · intro x ν hx
      rw [List.sum_append, List.sum_singleton, map_add, map_add, Pi.add_apply,
        h2 x ν (fun i hi ↦ hx i (by omega)), zero_add]
      have e0 := hx N (by omega)
      have e1 := hx (N + 1) (by omega)
      have e2 := hx (N + 2) (by omega)
      push_cast at e1 e2
      exact codiff_coboundary_planeShift_eq_zero
        (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
        (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs (by simpa using e0)
        (by simpa [add_assoc] using e1) (by simpa [add_assoc] using e2) ν
    · intro b hb
      rw [List.sum_append, List.sum_singleton, map_add, map_add, Pi.add_apply,
        ← add_assoc] at hb
      by_cases h : (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us.sum)) b = 0
      · rw [Pi.add_apply] at h
        rw [h, zero_add] at hb
        exact isInnerIn_of_codiff_coboundary_ne_zero (fun b' hb' ↦ (hu b' hb').1) b hb
      · exact (h3 b h).mono (by omega)

/-- **Clearing the highest planes by single-plane shifts** ([LP1, §8.3], the highest-plane
eliminations on the exponent): if `δ` vanishes on the links `x → x + e μ` leaving the plane `t`,
has no divergence on the planes `t, …, t - N + 1` and lives at depth `E + 2N`, there are `N`
shifts, each on the spatial links of one plane `t - N, …, t - 1` at depth `E + 1`, pairwise
disjoint, whose sum `κ` makes `δ + d*dκ` vanish on every link based in the planes
`t - N + 1, …, t` and on the links `x → x + e μ` leaving the plane `t - N`, changes nothing off
the planes `t - N - 1, …, t`, and leaves `δ + d*dκ` at depth `E`. -/
theorem exists_planeShiftList_highest (μ : Fin (n + 1)) (t : ℤ) (N : ℕ) :
    ∀ (E : ℕ) (δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R),
      (∀ x : Fin (n + 1) → ℤ, x μ = t → δ (linkEquiv (x, μ)) = 0) →
      (∀ x : Fin (n + 1) → ℤ, ∀ i < N, x μ = t - i →
        codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 0 δ
          (vertexEquiv x) = 0) →
      (∀ b, δ b ≠ 0 → IsInnerIn B (E + 2 * N) b.site) →
      ∃ us : List (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R),
        (∀ u ∈ us, ∃ m : ℤ, t - N ≤ m ∧ m ≤ t - 1 ∧ ∀ b, u b ≠ 0 →
          b.site μ = m ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B (E + 1) b.site) ∧
        us.Pairwise (fun u u' ↦ ∀ b, u b = 0 ∨ u' b = 0) ∧
        (∀ (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1)), ∀ i < N, x μ = t - i →
          δ (linkEquiv (x, ν)) + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) 1 (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
              (Pi.single ν 1)) 1 us.sum) (linkEquiv (x, ν)) = 0) ∧
        (∀ x : Fin (n + 1) → ℤ, x μ = t - N →
          δ (linkEquiv (x, μ)) + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) 1 (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
              (Pi.single ν 1)) 1 us.sum) (linkEquiv (x, μ)) = 0) ∧
        (∀ (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1)), (∀ i : ℕ, i ≤ N + 1 → x μ ≠ t - i) →
          codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
              us.sum) (linkEquiv (x, ν)) = 0) ∧
        ∀ b, δ b + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us.sum) b ≠ 0 → IsInnerIn B E b.site := by
  have hH0 : (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)
      ((fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) μ) = 1 := by simp
  have hHs : ∀ ν, ν ≠ μ → (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)
      ((fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) ν) = 0 := fun ν hν ↦ by
    simp [Ne.symm hν]
  induction N with
  | zero =>
    intro E δ hδ _ hin
    refine ⟨[], fun u hu ↦ absurd hu List.not_mem_nil, List.Pairwise.nil,
      fun x ν i hi ↦ absurd hi (Nat.not_lt_zero i), fun x hx ↦ ?_, fun x ν _ ↦ by simp,
      fun b hb ↦ ?_⟩
    · simp only [List.sum_nil, map_zero, Pi.zero_apply, add_zero]
      exact hδ x (by simpa using hx)
    · simp only [List.sum_nil, map_zero, Pi.zero_apply, add_zero] at hb
      simpa using hin b hb
  | succ N ih =>
    intro E δ hδ hdiv hin
    obtain ⟨us, hus, hpw, h1, ht, h2, h3⟩ := ih (E + 2) δ hδ
      (fun x i hi ↦ hdiv x i (by omega)) fun b hb ↦ (hin b hb).mono (by omega)
    -- the exponent after the first `N` planes, and the plane `t - N`
    have hδ' : ∀ x : Fin (n + 1) → ℤ, (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) x = t - N →
        (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us.sum)) (linkEquiv (x, μ)) = 0 :=
      fun x hx ↦ ht x (by simpa using hx)
    have hdiv' : ∀ x : Fin (n + 1) → ℤ, (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) x = t - N →
        codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 0
          (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
              us.sum)) (vertexEquiv x) = 0 := by
      intro x hx
      rw [map_add, Pi.add_apply, codiff_codiff, Pi.zero_apply, add_zero]
      exact hdiv x N (by omega) (by simpa using hx)
    have hk : ∀ b, (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          us.sum)) b ≠ 0 → IsInnerIn B (E + 1 + 1) b.site := h3
    have hu := planeShiftDown_ne_zero μ hk (t - N)
    refine ⟨us ++ [planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
      (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (t - N)
        (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us.sum))], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu'
      rcases List.mem_append.1 hu' with hu' | hu'
      · obtain ⟨m, hm1, hm2, hm⟩ := hus u hu'
        exact ⟨m, by push_cast; omega, hm2, fun b hb ↦
          ⟨(hm b hb).1, (hm b hb).2.1, (hm b hb).2.2.mono (by omega)⟩⟩
      · rw [List.mem_singleton.1 hu']
        exact ⟨t - N - 1, by push_cast; omega, by omega, fun b hb ↦
          ⟨(hu b hb).2.1, (hu b hb).2.2, (hu b hb).1⟩⟩
    · refine List.pairwise_append.2 ⟨hpw, List.pairwise_singleton _ _, fun u hu' u' hu'' b ↦ ?_⟩
      rw [List.mem_singleton.1 hu'']
      obtain ⟨m, hm1, hm2, hm⟩ := hus u hu'
      by_cases h : u b = 0
      · exact Or.inl h
      · refine Or.inr (by_contra fun h' ↦ ?_)
        have e1 := (hu b h').2.1
        have e2 := (hm b h).1
        omega
    · intro x ν i hi hx
      rw [List.sum_append, List.sum_singleton, map_add, map_add, Pi.add_apply, ← add_assoc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [h1 x ν i hi hx, zero_add]
        exact codiff_coboundary_planeShiftDown_eq_zero
          (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
          (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs
          (by simpa using (show x μ ≠ t - N by omega))
          (by simpa using (show x μ ≠ t - N - 1 by omega))
          (by simpa using (show x μ ≠ t - N - 2 by omega)) ν
      · exact add_codiff_coboundary_planeShiftDown_eq_zero
          (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
          (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs two_ne_zero hδ' hdiv' ν
          (Or.inl (by simpa using hx))
    · intro x hx
      rw [List.sum_append, List.sum_singleton, map_add, map_add, Pi.add_apply, ← add_assoc]
      have hx' : x μ = t - N - 1 := by push_cast at hx; omega
      exact add_codiff_coboundary_planeShiftDown_eq_zero
        (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
        (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs two_ne_zero hδ' hdiv' μ
        (Or.inr ⟨by simpa using hx', rfl⟩)
    · intro x ν hx
      rw [List.sum_append, List.sum_singleton, map_add, map_add, Pi.add_apply,
        h2 x ν (fun i hi ↦ hx i (by omega)), zero_add]
      have e0 := hx N (by omega)
      have e1 := hx (N + 1) (by omega)
      have e2 := hx (N + 2) (by omega)
      push_cast at e1 e2
      exact codiff_coboundary_planeShiftDown_eq_zero
        (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
        (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs (by simpa using e0)
        (by simpa using (show x μ ≠ t - N - 1 by omega))
        (by simpa using (show x μ ≠ t - N - 2 by omega)) ν
    · intro b hb
      rw [List.sum_append, List.sum_singleton, map_add, map_add, Pi.add_apply,
        ← add_assoc] at hb
      by_cases h : (δ + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us.sum)) b = 0
      · rw [Pi.add_apply] at h
        rw [h, zero_add] at hb
        exact isInnerIn_of_codiff_coboundary_ne_zero (fun b' hb' ↦ (hu b' hb').1) b hb
      · exact (h3 b h).mono (by omega)

end AbelianGauge
