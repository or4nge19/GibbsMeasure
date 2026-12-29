/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.HasseDetour

/-!
# Envelope trees: one spanning tree of a box with holes for all enlargements of the holes

The root paths of the trees below are those of a ranked parent map
(`SimpleGraph.exists_isPath_getVert_eq_iterate`, in `HasseDetour`).

**The shell tree** (`SimpleGraph.shellParent_spec`, parent `SimpleGraph.shellParent`; as forest
data `SimpleGraph.exists_shellTree_hasse_pi_int`). In a box `[a, b]` of `ℤ^ι`
with sides at most `D`, for two directions `μ₁ ≠ μ₂` and a threshold `c ≥ a_{μ₁}`: the parent
rule of the contours of T. Bałaban, CMP 122 (1989) 175, p. 196 (beyond the threshold and off the
face `x_{μ₂} = a_{μ₂}`, forward along `μ₁` to the far face and back along `μ₂`; otherwise back
along `μ₁`, along `μ₂`, then axially) is one tree that restricts to `[a, b] ∖ [l, h]` for every
box `[l, h]` with `a_{μ₁} < l_{μ₁}`, `a_{μ₂} < l_{μ₂}`, `h_{μ₁} < b_{μ₁}`,
`l_{μ₁} - 1 ≤ c ≤ h_{μ₁}`. Its root paths have length at most `(d + 1) D` and at most `d + 1`
straight pieces.

**The envelope tree** (Codex rs44 §6.5, (6.6)–(6.7)). Let the holes `H_i` be nonempty boxes
inside `E₁(D_i)` of separated envelopes `D_i` (the hypotheses of rs44 (6.1) for the `D_i`). The
corridor tree outside the envelopes (`SimpleGraph.exists_corridorTree_hasse_pi_int`), a shell
tree in each envelope with threshold the upper face of its hole along `μ₁`, and the bond
entering each lower corner make one tree on `P ∖ ⋃ H_i`
(`SimpleGraph.envelopeParent_spec`, parent `SimpleGraph.envelopeParent`; as forest data
`SimpleGraph.exists_envelopeTree_hasse_pi_int`). It restricts to `P ∖ ⋃ H_i'` for every family
of boxes `H_i ⊆ H_i' ⊆ E₁(D_i)` (6.6), and its root paths have length at most `(d + 1) D` and
at most `(d + 1) (2 d n + 1) + d + 2` straight pieces (Codex rs66 (4.2), (3.2)); the printed
bounds `[(2 d + 1) Q + d + 2] D` and `(2 d + 1) Q + d + 2` of (6.7) follow
(`SimpleGraph.exists_envelopeTree_hasse_pi_int_le_two_mul_add_one`).
-/

@[expose] public section

namespace SimpleGraph

open Function

/-! ### The shell tree of a box with one detour -/

section Shell

variable {ι : Type*}

/-- **The parent of the shell tree** (the contours of T. Bałaban, CMP 122 (1989) 175, p. 196;
Codex rs44 §6.5, rs67 §1). In `[a, b]`, with directions `μ₁ ≠ μ₂` and the threshold `c`: at the
root `a` itself; beyond the threshold (`c < x_{μ₁}`) and off the face `x_{μ₂} = a_{μ₂}`, one step
forward along `μ₁`, or back along `μ₂` on the far face `x_{μ₁} = b_{μ₁}`; otherwise one step back
along `μ₁`, else along `μ₂`, else the axial step towards `a` (`axialStep`). Its tree:
`shellParent_spec`. -/
def shellParent [Fintype ι] [LinearOrder ι] (μ₁ μ₂ : ι) (a b : ι → ℤ) (c : ℤ) (x : ι → ℤ) :
    ι → ℤ :=
  if x = a then a
  else if a μ₂ < x μ₂ ∧ c < x μ₁ then
    (if x μ₁ < b μ₁ then update x μ₁ (x μ₁ + 1) else update x μ₂ (x μ₂ - 1))
  else if a μ₁ < x μ₁ then update x μ₁ (x μ₁ - 1)
  else if a μ₂ < x μ₂ then update x μ₂ (x μ₂ - 1) else axialStep x a

/-- **The shell tree: the tree of a box with one detour, valid for every admissible hole.** In
`P = [a, b]` with sides at most `D`, fix two directions `μ₁ ≠ μ₂` and a threshold `c ≥ a_{μ₁}`.
The shell parent (`shellParent`, root `a`) and a rank on `P` are such that for every box `[l, h]`
with `a_{μ₁} < l_{μ₁}`, `a_{μ₂} < l_{μ₂}`, `h_{μ₁} < b_{μ₁}` and `l_{μ₁} - 1 ≤ c ≤ h_{μ₁}` (the
conditions of `LatticeGauge.pathEnd_take_annulusWord_mem`) the parent of a site of `P ∖ [l, h]`
lies in `P ∖ [l, h]`: one tree restricts to every such difference. The rank of `x` is
`∑ ν, |x ν - a ν|`, plus `2 (b_{μ₁} - x_{μ₁})` beyond the threshold and off the face
`x_{μ₂} = a_{μ₂}`; root paths have length at most `rank x ≤ (d + 1) D` and at most `d + 1`
straight pieces.

The parent rule is the one of the contours of CMP 122 (1989) 175, p. 196, with threshold `c`:
beyond the threshold (`c < x_{μ₁}`) and off the face `x_{μ₂} = a_{μ₂}`, step forward along `μ₁`
to the far face `b_{μ₁}`, then back along `μ₂` to the face `a_{μ₂}`; otherwise step back along
`μ₁`, then along `μ₂`, then axially towards `a` (`axialStep`). -/
theorem shellParent_spec [Fintype ι] [LinearOrder ι] {μ₁ μ₂ : ι} (h₁₂ : μ₁ ≠ μ₂)
    {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D) {c : ℤ} (hc : a μ₁ ≤ c) :
    ∃ rank : (ι → ℤ) → ℕ, shellParent μ₁ μ₂ a b c a = a ∧ rank a = 0 ∧
      (∀ x ∈ Set.Icc a b, x ≠ a → shellParent μ₁ μ₂ a b c x ∈ Set.Icc a b ∧
        (hasse (ι → ℤ)).Adj x (shellParent μ₁ μ₂ a b c x) ∧
        rank (shellParent μ₁ μ₂ a b c x) < rank x ∧
        ∀ l h : ι → ℤ, a μ₁ < l μ₁ → a μ₂ < l μ₂ → h μ₁ < b μ₁ → l μ₁ - 1 ≤ c → c ≤ h μ₁ →
          x ∉ Set.Icc l h → shellParent μ₁ μ₂ a b c x ∉ Set.Icc l h) ∧
      ∀ x ∈ Set.Icc a b, rank x = ∑ ν, (x ν - a ν).natAbs +
          (if a μ₂ < x μ₂ ∧ c < x μ₁ then 2 * (b μ₁ - x μ₁).toNat else 0) ∧
        rank x ≤ (Fintype.card ι + 1) * D ∧
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ p.length ≤ rank x ∧
          (∀ j, p.getVert j = (shellParent μ₁ μ₂ a b c)^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b) ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            Fintype.card ι + 1 := by
  classical
  obtain ⟨parent, hpar, hparent⟩ : ∃ parent : (ι → ℤ) → ι → ℤ, (∀ x, parent x =
      if x = a then a
      else if a μ₂ < x μ₂ ∧ c < x μ₁ then
        (if x μ₁ < b μ₁ then update x μ₁ (x μ₁ + 1) else update x μ₂ (x μ₂ - 1))
      else if a μ₁ < x μ₁ then update x μ₁ (x μ₁ - 1)
      else if a μ₂ < x μ₂ then update x μ₂ (x μ₂ - 1) else axialStep x a) ∧
        parent = shellParent μ₁ μ₂ a b c := ⟨_, fun _ ↦ rfl, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (ι → ℤ) → ℕ, ∀ x, N x = ∑ ν, (x ν - a ν).natAbs := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : (ι → ℤ) → ℕ, ∀ x, Z x = (Finset.univ.filter fun ν ↦ x ν ≠ a ν).card :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨rank, hrank⟩ : ∃ rank : (ι → ℤ) → ℕ, ∀ x, rank x =
      N x + if a μ₂ < x μ₂ ∧ c < x μ₁ then 2 * (b μ₁ - x μ₁).toNat else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (ι → ℤ) → ℕ, ∀ x, g x =
      Z x + if a μ₂ < x μ₂ ∧ c < x μ₁ ∧ x μ₁ < b μ₁ then 1 else 0 := ⟨_, fun _ ↦ rfl⟩
  -- one coordinate changed
  have hsum : ∀ (F : ι → ℤ → ℕ) (x : ι → ℤ) (μ : ι) (v : ℤ),
      ∑ ν, F ν (update x μ v ν) + F μ (x μ) = ∑ ν, F ν (x ν) + F μ v := by
    intro F x μ v
    have h : ∑ ν ∈ Finset.univ.erase μ, F ν (update x μ v ν) =
        ∑ ν ∈ Finset.univ.erase μ, F ν (x ν) :=
      Finset.sum_congr rfl fun ν hν ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hν)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ),
      ← Finset.add_sum_erase _ (fun ν ↦ F ν (x ν)) (Finset.mem_univ μ), update_self, h]
    omega
  have hNu : ∀ x μ v, N (update x μ v) + (x μ - a μ).natAbs = N x + (v - a μ).natAbs :=
    fun x μ v ↦ by rw [hN, hN]; exact hsum (fun ν z ↦ (z - a ν).natAbs) x μ v
  have hZu : ∀ x μ v, Z (update x μ v) + (if x μ ≠ a μ then 1 else 0) =
      Z x + (if v ≠ a μ then 1 else 0) := fun x μ v ↦ by
    rw [hZ, hZ, Finset.card_filter, Finset.card_filter]
    exact hsum (fun ν z ↦ if z ≠ a ν then 1 else 0) x μ v
  have hIccU : ∀ x ∈ Set.Icc a b, ∀ μ v, a μ ≤ v → v ≤ b μ → update x μ v ∈ Set.Icc a b := by
    intro x hx μ v h1 h2
    refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩ <;> by_cases hν : ν = μ
    · rw [hν, update_self]; exact h1
    · rw [update_of_ne hν]; exact hx.1 ν
    · rw [hν, update_self]; exact h2
    · rw [update_of_ne hν]; exact hx.2 ν
  have hback : ∀ (x : ι → ℤ) μ v (l h : ι → ℤ), update x μ v ∈ Set.Icc l h → l μ ≤ x μ →
      x μ ≤ h μ → x ∈ Set.Icc l h := by
    intro x μ v l h hu h1 h2
    refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩ <;> by_cases hν : ν = μ
    · rw [hν]; exact h1
    · have := hu.1 ν; rwa [update_of_ne hν] at this
    · rw [hν]; exact h2
    · have := hu.2 ν; rwa [update_of_ne hν] at this
  have hadjU : ∀ (x : ι → ℤ) μ, (hasse (ι → ℤ)).Adj x (update x μ (x μ + 1)) ∧
      (hasse (ι → ℤ)).Adj x (update x μ (x μ - 1)) := by
    intro x μ
    refine ⟨(hasse_pi_int_adj _ _).2 ⟨μ, Or.inl (funext fun ν ↦ ?_)⟩,
      (hasse_pi_int_adj _ _).2 ⟨μ, Or.inr (funext fun ν ↦ ?_)⟩⟩ <;>
      by_cases hν : ν = μ <;> simp [hν]
  have hdiffU : ∀ (x : ι → ℤ) μ v, update x μ v - x = Pi.single μ (v - x μ) := by
    intro x μ v
    funext ν
    by_cases hν : ν = μ <;> simp [hν]
  have h₂₁ : μ₂ ≠ μ₁ := h₁₂.symm
  -- one step of the tree
  have hstep : ∀ x ∈ Set.Icc a b, x ≠ a → parent x ∈ Set.Icc a b ∧
      (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x ∧
      (g (parent x) + 1 ≤ g x ∨
        parent x ≠ a ∧ parent (parent x) - parent x = parent x - x ∧ g (parent x) ≤ g x) ∧
      ∀ l h : ι → ℤ, a μ₁ < l μ₁ → a μ₂ < l μ₂ → h μ₁ < b μ₁ → l μ₁ - 1 ≤ c → c ≤ h μ₁ →
        x ∉ Set.Icc l h → parent x ∉ Set.Icc l h := by
    intro x hx hxa
    have hx1 : a μ₁ ≤ x μ₁ := hx.1 μ₁
    have hx2 : a μ₂ ≤ x μ₂ := hx.1 μ₂
    have hb1 : x μ₁ ≤ b μ₁ := hx.2 μ₁
    have hb2 : x μ₂ ≤ b μ₂ := hx.2 μ₂
    by_cases hT : a μ₂ < x μ₂ ∧ c < x μ₁
    · by_cases hb : x μ₁ < b μ₁
      · -- forward along `μ₁`, towards the far face
        obtain ⟨y, hy⟩ : ∃ y, y = update x μ₁ (x μ₁ + 1) := ⟨_, rfl⟩
        have hp : parent x = y := by
          rw [hpar, ite_eq_right hxa, ite_eq_left hT, ite_eq_left hb, hy]
        have y1 : y μ₁ = x μ₁ + 1 := by rw [hy, update_self]
        have y2 : y μ₂ = x μ₂ := by rw [hy, update_of_ne h₂₁]
        have hNy : N y + (x μ₁ - a μ₁).natAbs = N x + (x μ₁ + 1 - a μ₁).natAbs :=
          hy ▸ hNu x μ₁ _
        have hZy : Z y + (if x μ₁ ≠ a μ₁ then 1 else 0) =
            Z x + (if x μ₁ + 1 ≠ a μ₁ then 1 else 0) := hy ▸ hZu x μ₁ _
        rw [hp]
        refine ⟨hy ▸ hIccU x hx μ₁ _ (by omega) (by omega), hy ▸ (hadjU x μ₁).1, ?_, ?_, ?_⟩
        · rw [hrank, hrank]; split_ifs <;> omega
        · by_cases hb' : x μ₁ + 1 < b μ₁
          · right
            have hya : y ≠ a := fun h ↦ by have := congrFun h μ₁; omega
            have hTy : a μ₂ < y μ₂ ∧ c < y μ₁ := by omega
            refine ⟨hya, ?_, ?_⟩
            · rw [hpar, ite_eq_right hya, ite_eq_left hTy, ite_eq_left (show y μ₁ < b μ₁ by omega),
                hdiffU, hy, hdiffU, ← hy, y1]
              exact congrArg (Pi.single μ₁) (by omega)
            · rw [hg, hg]; split_ifs at hZy ⊢ <;> omega
          · left
            rw [hg, hg]; split_ifs at hZy ⊢ <;> omega
        · intro l h hl1 hl2 hh1 hc1 hc2 hxH hyH
          have : y μ₁ ≤ h μ₁ := hyH.2 μ₁
          exact hxH (hback x μ₁ _ l h (hy ▸ hyH) (by omega) (by omega))
      · -- back along `μ₂` on the far face
        obtain ⟨y, hy⟩ : ∃ y, y = update x μ₂ (x μ₂ - 1) := ⟨_, rfl⟩
        have hp : parent x = y := by
          rw [hpar, ite_eq_right hxa, ite_eq_left hT, ite_eq_right hb, hy]
        have y1 : y μ₁ = x μ₁ := by rw [hy, update_of_ne h₁₂]
        have y2 : y μ₂ = x μ₂ - 1 := by rw [hy, update_self]
        have hNy : N y + (x μ₂ - a μ₂).natAbs = N x + (x μ₂ - 1 - a μ₂).natAbs :=
          hy ▸ hNu x μ₂ _
        have hZy : Z y + (if x μ₂ ≠ a μ₂ then 1 else 0) =
            Z x + (if x μ₂ - 1 ≠ a μ₂ then 1 else 0) := hy ▸ hZu x μ₂ _
        rw [hp]
        refine ⟨hy ▸ hIccU x hx μ₂ _ (by omega) (by omega), hy ▸ (hadjU x μ₂).2, ?_, ?_, ?_⟩
        · rw [hrank, hrank]; split_ifs <;> omega
        · by_cases h2' : a μ₂ < x μ₂ - 1
          · right
            have hya : y ≠ a := fun h ↦ by have := congrFun h μ₂; omega
            have hTy : a μ₂ < y μ₂ ∧ c < y μ₁ := by omega
            refine ⟨hya, ?_, ?_⟩
            · rw [hpar, ite_eq_right hya, ite_eq_left hTy,
                ite_eq_right (show ¬y μ₁ < b μ₁ by omega), hdiffU, hy, hdiffU, ← hy, y2]
              exact congrArg (Pi.single μ₂) (by omega)
            · rw [hg, hg]; split_ifs at hZy ⊢ <;> omega
          · left
            rw [hg, hg]; split_ifs at hZy ⊢ <;> omega
        · intro l h hl1 hl2 hh1 hc1 hc2 hxH hyH
          have : y μ₁ ≤ h μ₁ := hyH.2 μ₁
          omega
    · by_cases ha1 : a μ₁ < x μ₁
      · -- back along `μ₁`
        obtain ⟨y, hy⟩ : ∃ y, y = update x μ₁ (x μ₁ - 1) := ⟨_, rfl⟩
        have hp : parent x = y := by
          rw [hpar, ite_eq_right hxa, ite_eq_right hT, ite_eq_left ha1, hy]
        have y1 : y μ₁ = x μ₁ - 1 := by rw [hy, update_self]
        have y2 : y μ₂ = x μ₂ := by rw [hy, update_of_ne h₂₁]
        have hNy : N y + (x μ₁ - a μ₁).natAbs = N x + (x μ₁ - 1 - a μ₁).natAbs :=
          hy ▸ hNu x μ₁ _
        have hZy : Z y + (if x μ₁ ≠ a μ₁ then 1 else 0) =
            Z x + (if x μ₁ - 1 ≠ a μ₁ then 1 else 0) := hy ▸ hZu x μ₁ _
        rw [hp]
        refine ⟨hy ▸ hIccU x hx μ₁ _ (by omega) (by omega), hy ▸ (hadjU x μ₁).2, ?_, ?_, ?_⟩
        · rw [hrank, hrank]; split_ifs <;> omega
        · by_cases h1' : a μ₁ < x μ₁ - 1
          · right
            have hya : y ≠ a := fun h ↦ by have := congrFun h μ₁; omega
            have hTy : ¬(a μ₂ < y μ₂ ∧ c < y μ₁) := by omega
            refine ⟨hya, ?_, ?_⟩
            · rw [hpar, ite_eq_right hya, ite_eq_right hTy, ite_eq_left (show a μ₁ < y μ₁ by omega),
                hdiffU, hy, hdiffU, ← hy, y1]
              exact congrArg (Pi.single μ₁) (by omega)
            · rw [hg, hg]; split_ifs at hZy ⊢ <;> omega
          · left
            rw [hg, hg]; split_ifs at hZy ⊢ <;> omega
        · intro l h hl1 hl2 hh1 hc1 hc2 hxH hyH
          have : l μ₁ ≤ y μ₁ := hyH.1 μ₁
          have : l μ₂ ≤ y μ₂ := hyH.1 μ₂
          exact hxH (hback x μ₁ _ l h (hy ▸ hyH) (by omega) (by omega))
      · by_cases ha2 : a μ₂ < x μ₂
        · -- back along `μ₂` on the near face
          obtain ⟨y, hy⟩ : ∃ y, y = update x μ₂ (x μ₂ - 1) := ⟨_, rfl⟩
          have hp : parent x = y := by
            rw [hpar, ite_eq_right hxa, ite_eq_right hT, ite_eq_right ha1, ite_eq_left ha2, hy]
          have y1 : y μ₁ = x μ₁ := by rw [hy, update_of_ne h₁₂]
          have y2 : y μ₂ = x μ₂ - 1 := by rw [hy, update_self]
          have hNy : N y + (x μ₂ - a μ₂).natAbs = N x + (x μ₂ - 1 - a μ₂).natAbs :=
            hy ▸ hNu x μ₂ _
          have hZy : Z y + (if x μ₂ ≠ a μ₂ then 1 else 0) =
              Z x + (if x μ₂ - 1 ≠ a μ₂ then 1 else 0) := hy ▸ hZu x μ₂ _
          rw [hp]
          refine ⟨hy ▸ hIccU x hx μ₂ _ (by omega) (by omega), hy ▸ (hadjU x μ₂).2, ?_, ?_, ?_⟩
          · rw [hrank, hrank]; split_ifs <;> omega
          · by_cases h2' : a μ₂ < x μ₂ - 1
            · right
              have hya : y ≠ a := fun h ↦ by have := congrFun h μ₂; omega
              have hTy : ¬(a μ₂ < y μ₂ ∧ c < y μ₁) := by omega
              refine ⟨hya, ?_, ?_⟩
              · rw [hpar, ite_eq_right hya, ite_eq_right hTy,
                  ite_eq_right (show ¬a μ₁ < y μ₁ by omega),
                  ite_eq_left (show a μ₂ < y μ₂ by omega), hdiffU, hy, hdiffU, ← hy, y2]
                exact congrArg (Pi.single μ₂) (by omega)
              · rw [hg, hg]; split_ifs at hZy ⊢ <;> omega
            · left
              rw [hg, hg]; split_ifs at hZy ⊢ <;> omega
          · intro l h hl1 hl2 hh1 hc1 hc2 hxH hyH
            have : l μ₁ ≤ y μ₁ := hyH.1 μ₁
            omega
        · -- axially towards `a`, the coordinates `μ₁`, `μ₂` already at `a`
          obtain ⟨hadj, huIcc, hsum', halt⟩ := axialStep_spec hxa
          have hp : parent x = axialStep x a := by
            rw [hpar, ite_eq_right hxa, ite_eq_right hT, ite_eq_right ha1, ite_eq_right ha2]
          have y1 : axialStep x a μ₁ = a μ₁ := by
            have := huIcc μ₁
            rw [show x μ₁ = a μ₁ by omega, Set.uIcc_self] at this
            exact this
          have y2 : axialStep x a μ₂ = a μ₂ := by
            have := huIcc μ₂
            rw [show x μ₂ = a μ₂ by omega, Set.uIcc_self] at this
            exact this
          have hab : ∀ ν, a ν ≤ b ν := fun ν ↦ (hx.1 ν).trans (hx.2 ν)
          rw [hp]
          refine ⟨⟨fun ν ↦ ?_, fun ν ↦ ?_⟩, hadj, ?_, ?_, ?_⟩
          · exact (Set.uIcc_subset_Icc ⟨hx.1 ν, hx.2 ν⟩ ⟨le_rfl, hab ν⟩ (huIcc ν)).1
          · exact (Set.uIcc_subset_Icc ⟨hx.1 ν, hx.2 ν⟩ ⟨le_rfl, hab ν⟩ (huIcc ν)).2
          · rw [hrank, hrank, hN, hN]; split_ifs <;> omega
          · rcases halt with h | ⟨hya, h2, h3⟩
            · left
              rw [hg, hg, hZ, hZ]; split_ifs <;> omega
            · right
              refine ⟨hya, ?_, ?_⟩
              · rw [hpar, ite_eq_right hya,
                  ite_eq_right (show ¬(a μ₂ < axialStep x a μ₂ ∧ c < axialStep x a μ₁) by omega),
                  ite_eq_right (show ¬a μ₁ < axialStep x a μ₁ by omega),
                  ite_eq_right (show ¬a μ₂ < axialStep x a μ₂ by omega), h2]
              · rw [hg, hg, hZ, hZ]; split_ifs <;> omega
          · intro l h hl1 hl2 hh1 hc1 hc2 hxH hyH
            have : l μ₁ ≤ axialStep x a μ₁ := hyH.1 μ₁
            omega
  have hpa : parent a = a := by rw [hpar, ite_eq_left rfl]
  subst hparent
  refine ⟨rank, hpa, by simp [hrank, hN], fun x hx hxa ↦ ?_,
    fun x hx ↦ ⟨by rw [hrank, hN], ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, -, h5⟩ := hstep x hx hxa
    exact ⟨h1, h2, h3, h5⟩
  · -- the rank bound
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
      ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ₁⟩; omega⟩
    have hcard : (Finset.univ.erase μ₁).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hk]; rfl
    have hrest : ∑ ν ∈ Finset.univ.erase μ₁, (x ν - a ν).natAbs ≤ k * D := by
      refine (Finset.sum_le_card_nsmul _ _ D fun ν _ ↦ ?_).trans_eq (by rw [hcard, smul_eq_mul])
      have h1 : a ν ≤ x ν := hx.1 ν
      have h2 : x ν ≤ b ν := hx.2 ν
      have := hD ν
      omega
    have hsplit : (x μ₁ - a μ₁).natAbs + ∑ ν ∈ Finset.univ.erase μ₁, (x ν - a ν).natAbs =
        ∑ ν, (x ν - a ν).natAbs :=
      Finset.add_sum_erase Finset.univ (fun ν ↦ (x ν - a ν).natAbs) (Finset.mem_univ μ₁)
    have hx1 : a μ₁ ≤ x μ₁ := hx.1 μ₁
    have hb1 : x μ₁ ≤ b μ₁ := hx.2 μ₁
    have hD1 := hD μ₁
    have e : (k + 1 + 1) * D = k * D + 2 * D := by ring
    rw [hk, e, hrank, hN, ← hsplit]
    split_ifs <;> omega
  · obtain ⟨p, hp, hpl, hpv, hps, hpp⟩ := exists_isPath_getVert_eq_iterate
      (G := hasse (ι → ℤ)) (A := Set.Icc a b) ⟨le_rfl, hx.1.trans hx.2⟩ hpa
      (rank := rank) (g := g) (fun y hy hya ↦ by
        obtain ⟨h1, h2, h3, h4, -⟩ := hstep y hy hya
        exact ⟨h1, h2, h3, h4⟩) x hx
    refine ⟨p, hp, hpl, hpv, hps, hpp.trans ?_⟩
    have := (Finset.card_filter_le (Finset.univ : Finset ι) fun ν ↦ x ν ≠ a ν).trans_eq
      Finset.card_univ
    rw [hg, hZ]
    split_ifs <;> omega

/-- **The tree of a box with one detour** of `shellParent_spec` as forest data, for any finite
set of coordinates (with the order `Fintype.equivFin`). -/
theorem exists_shellTree_hasse_pi_int [Fintype ι] {μ₁ μ₂ : ι} (h₁₂ : μ₁ ≠ μ₂)
    {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D) {c : ℤ} (hc : a μ₁ ≤ c) :
    ∃ (parent : (ι → ℤ) → ι → ℤ) (rank : (ι → ℤ) → ℕ), parent a = a ∧ rank a = 0 ∧
      (∀ x ∈ Set.Icc a b, x ≠ a → parent x ∈ Set.Icc a b ∧
        (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x ∧
        ∀ l h : ι → ℤ, a μ₁ < l μ₁ → a μ₂ < l μ₂ → h μ₁ < b μ₁ → l μ₁ - 1 ≤ c → c ≤ h μ₁ →
          x ∉ Set.Icc l h → parent x ∉ Set.Icc l h) ∧
      ∀ x ∈ Set.Icc a b, rank x = ∑ ν, (x ν - a ν).natAbs +
          (if a μ₂ < x μ₂ ∧ c < x μ₁ then 2 * (b μ₁ - x μ₁).toNat else 0) ∧
        rank x ≤ (Fintype.card ι + 1) * D ∧
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ p.length ≤ rank x ∧
          (∀ j, p.getVert j = parent^[j] x) ∧ (∀ w ∈ p.support, w ∈ Set.Icc a b) ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            Fintype.card ι + 1 := by
  let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain ⟨rank, h⟩ := shellParent_spec h₁₂ hD hc
  exact ⟨_, rank, h⟩

end Shell

/-! ### The envelope tree -/

section Envelope

variable {ι : Type*}

open scoped Classical in
/-- **The parent of the envelope tree** (Codex rs44 §6.5 with the canonical corridor of rs66 §3;
rs67 §1). For a site `x` of an envelope `D_i = [lo i, hi i]` (the one containing it): at the
lower corner `lo i` the bond to `lo i - e_{μ₁}`, and elsewhere the shell parent of `D_i` with
threshold `hi' i μ₁` (`shellParent`); off the envelopes the corridor parent
(`corridorParent`). Its tree: `envelopeParent_spec`. -/
noncomputable def envelopeParent [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ]
    (μ₁ μ₂ : ι) (a b : ι → ℤ) (lo hi hi' : κ → ι → ℤ) (x : ι → ℤ) : ι → ℤ :=
  if h : ∃ i, x ∈ Set.Icc (lo i) (hi i) then
    if x = lo h.choose then lo h.choose - Pi.single μ₁ 1
    else shellParent μ₁ μ₂ (lo h.choose) (hi h.choose) (hi' h.choose μ₁) x
  else corridorParent a b lo hi x

/-- **The envelope tree** (Codex rs44 §6.5 with the canonical corridor of Codex rs66 §3–§4, with
the stronger constants `(d + 1) D` and `(d + 1) (2 d n + 1) + d + 2`). In `P = [a, b]` with
sides at most `D`, `d ≥ 2`, let the envelopes `D_i = [lo i, hi i]` satisfy the hypotheses of (6.1)
(`exists_walk_hasse_pi_int_length_le_of_holes`), and let each hole `H_i = [lo' i, hi' i]` be a
nonempty box inside `E₁(D_i) = [lo i + 1, hi i - 1]`. The envelope parent (`envelopeParent`,
root `a`) and a rank on `A = P ∖ ⋃ H_i` are such that

* every site `x ≠ a` of `A` is adjacent to its parent, which lies in `A` and has smaller rank;
* **(6.6)** for every family of boxes `H_i ⊆ H_i' ⊆ E₁(D_i)` the parent of a site of
  `P ∖ ⋃ H_i'` other than `a` lies in `P ∖ ⋃ H_i'`: the same tree restricts to every
  simultaneous enlargement;
* the root path of `x` (through `parent^[j] x`) lies in `A`, is a path of length at most
  `rank x ≤ (d + 1) D`, and has at most `(d + 1) (2 d n + 1) + d + 2` straight pieces.

The rank inside an envelope is the height `∑ ν, (x ν - a ν)`, plus `2 (hi_{μ₁} - x_{μ₁})` on the
detour branch of the shell tree; the coordinate `μ₁` contributes at most `2 D` (rs66 (4.2)).

Construction: the corridor tree on `P ∖ ⋃ D_i` (`corridorParent_spec`); in each envelope the
tree with one detour (`shellParent_spec`, directions `μ₁ ≠ μ₂`, threshold `hi' i μ₁`), whose
root, the lower corner `lo i`, is joined to the outer tree by the bond from `lo i - e_{μ₁}`. A
root path enters at most one envelope. -/
theorem envelopeParent_spec [Fintype ι] [LinearOrder ι] [Nontrivial ι] {κ : Type*}
    [Fintype κ] {μ₁ μ₂ : ι} (h₁₂ : μ₁ ≠ μ₂) {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D)
    {lo hi lo' hi' : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (hne' : ∀ i, lo' i ≤ hi' i)
    (hH : ∀ i, Set.Icc (lo' i) (hi' i) ⊆ Set.Icc (lo i + 1) (hi i - 1)) :
    ∃ rank : (ι → ℤ) → ℕ, envelopeParent μ₁ μ₂ a b lo hi hi' a = a ∧ rank a = 0 ∧
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i), x ≠ a →
        envelopeParent μ₁ μ₂ a b lo hi hi' x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i) ∧
          (hasse (ι → ℤ)).Adj x (envelopeParent μ₁ μ₂ a b lo hi hi' x) ∧
          rank (envelopeParent μ₁ μ₂ a b lo hi hi' x) < rank x) ∧
      (∀ H : κ → Set (ι → ℤ), (∀ i, ∃ l h, H i = Set.Icc l h) →
        (∀ i, Set.Icc (lo' i) (hi' i) ⊆ H i) → (∀ i, H i ⊆ Set.Icc (lo i + 1) (hi i - 1)) →
        ∀ x ∈ Set.Icc a b \ ⋃ i, H i, x ≠ a →
          envelopeParent μ₁ μ₂ a b lo hi hi' x ∈ Set.Icc a b \ ⋃ i, H i) ∧
      ∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i),
        rank x ≤ (Fintype.card ι + 1) * D ∧
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ p.length ≤ rank x ∧
          (∀ j, p.getVert j = (envelopeParent μ₁ μ₂ a b lo hi hi')^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i)) ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1) +
              Fintype.card ι + 2 := by
  classical
  set A := Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i) with hA
  set B := Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) with hB
  obtain ⟨hotree₀, hobd⟩ := corridorParent_spec hne hP hsep
  have hopa := corridorParent_left a b lo hi
  generalize hop : corridorParent a b lo hi = op at hotree₀ hobd hopa
  -- the rank of the corridor tree: the height above `a`
  obtain ⟨orank, horank⟩ : ∃ orank : (ι → ℤ) → ℕ, ∀ x, orank x = ∑ ν, (x ν - a ν).toNat :=
    ⟨_, fun _ ↦ rfl⟩
  have hora : orank a = 0 := by simp [horank]
  have hotree : ∀ x ∈ B, x ≠ a → op x ∈ B ∧ (hasse (ι → ℤ)).Adj x (op x) ∧
      orank (op x) < orank x := fun x hx hxa ↦ by
    obtain ⟨h1, h2, h3⟩ := hotree₀ x hx hxa
    have := sum_toNat_sub_add_one_of_adj_of_le h2 h3 h1.1.1
    exact ⟨h1, h2, by rw [horank, horank]; omega⟩
  -- the coordinates of the envelopes and of the holes
  have hsub : ∀ i, lo i + 1 ≤ lo' i ∧ hi' i ≤ hi i - 1 := fun i ↦
    (Set.Icc_subset_Icc_iff (hne' i)).1 (hH i)
  have hlo : ∀ i ν, a ν ≤ lo i ν - 1 ∧ hi i ν + 1 ≤ b ν := fun i ν ↦ by
    have h := (Set.Icc_subset_Icc_iff (sub_one_le_add_one (hne i))).1 (hP i)
    have h1 : a ν ≤ (lo i - 1) ν := h.1 ν
    have h2 : (hi i + 1) ν ≤ b ν := h.2 ν
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h1 h2
    exact ⟨h1, h2⟩
  have hDP : ∀ i, Set.Icc (lo i) (hi i) ⊆ Set.Icc a b := fun i x hx ↦
    ⟨fun ν ↦ by have := hlo i ν; have : lo i ν ≤ x ν := hx.1 ν; change a ν ≤ x ν; omega,
      fun ν ↦ by have := hlo i ν; have : x ν ≤ hi i ν := hx.2 ν; change x ν ≤ b ν; omega⟩
  have hDE : ∀ i, Set.Icc (lo i) (hi i) ⊆ Set.Icc (lo i - 1) (hi i + 1) := fun i x hx ↦
    ⟨fun ν ↦ by have : lo i ν ≤ x ν := hx.1 ν; change lo i ν - 1 ≤ x ν; omega,
      fun ν ↦ by have : x ν ≤ hi i ν := hx.2 ν; change x ν ≤ hi i ν + 1; omega⟩
  have hED : ∀ i, Set.Icc (lo i + 1) (hi i - 1) ⊆ Set.Icc (lo i) (hi i) := fun i x hx ↦
    ⟨fun ν ↦ by
        have : (lo i + 1) ν ≤ x ν := hx.1 ν
        simp only [Pi.add_apply, Pi.one_apply] at this
        change lo i ν ≤ x ν
        omega,
      fun ν ↦ by
        have : x ν ≤ (hi i - 1) ν := hx.2 ν
        simp only [Pi.sub_apply, Pi.one_apply] at this
        change x ν ≤ hi i ν
        omega⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (Set.Icc (lo i - 1) (hi i + 1)) (Set.Icc (lo j) (hi j)) :=
    fun i j h ↦ disjoint_Icc_sub_one_add_one_of_two_le_dist (hne i) (hsep i j h)
  have hdisjD : ∀ i j, i ≠ j → ∀ x ∈ Set.Icc (lo i) (hi i), x ∉ Set.Icc (lo j) (hi j) :=
    fun i j h x hx hx' ↦ Set.disjoint_left.1 (hdisj i j h) (hDE i hx) hx'
  -- the trees of the envelopes
  have hDi : ∀ i ν, hi i ν - lo i ν ≤ D := fun i ν ↦ by
    have := hlo i ν; have := hD ν; omega
  have hci : ∀ i, lo i μ₁ ≤ hi' i μ₁ := fun i ↦ by
    have h1 : (lo i + 1) μ₁ ≤ lo' i μ₁ := (hsub i).1 μ₁
    have h2 : lo' i μ₁ ≤ hi' i μ₁ := hne' i μ₁
    simp only [Pi.add_apply, Pi.one_apply] at h1
    omega
  choose sr hsp using fun i ↦ shellParent_spec h₁₂ (hDi i) (hci i)
  -- the bond entering the lower corner of an envelope
  obtain ⟨y, hy⟩ : ∃ y : κ → ι → ℤ, ∀ i, y i = lo i - Pi.single μ₁ 1 := ⟨_, fun _ ↦ rfl⟩
  have hy1 : ∀ i, y i μ₁ = lo i μ₁ - 1 := fun i ↦ by simp [hy]
  have hyo : ∀ i ν, ν ≠ μ₁ → y i ν = lo i ν := fun i ν h ↦ by simp [hy, h]
  have hyE : ∀ i, y i ∈ Set.Icc (lo i - 1) (hi i + 1) := fun i ↦ by
    refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩ <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] <;>
      have h0 : lo i ν ≤ hi i ν := hne i ν
    · by_cases hν : ν = μ₁
      · rw [hν, hy1]
      · rw [hyo i ν hν]; omega
    · by_cases hν : ν = μ₁
      · have h0' : lo i μ₁ ≤ hi i μ₁ := hne i μ₁
        rw [hν, hy1]; omega
      · rw [hyo i ν hν]; omega
  have hyB : ∀ i, y i ∈ B := fun i ↦ by
    refine ⟨hP i (hyE i), fun hU ↦ ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
    by_cases hij : i = j
    · subst hij
      have : lo i μ₁ ≤ y i μ₁ := hj.1 μ₁
      rw [hy1] at this
      omega
    · exact Set.disjoint_left.1 (hdisj i j hij) (hyE i) hj
  have hHD : ∀ i, Set.Icc (lo' i) (hi' i) ⊆ Set.Icc (lo i) (hi i) := fun i ↦ (hH i).trans (hED i)
  have hBn : ∀ x ∈ B, ∀ i, x ∉ Set.Icc (lo i) (hi i) := fun x hx i h ↦
    hx.2 (Set.mem_iUnion.2 ⟨i, h⟩)
  have hBA : B ⊆ A := fun x hx ↦ ⟨hx.1, fun hU ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
    exact hBn x hx j (hHD j hj)⟩
  have hyadj : ∀ i, (hasse (ι → ℤ)).Adj (lo i) (y i) := fun i ↦
    (hasse_pi_int_adj _ _).2 ⟨μ₁, Or.inr (by rw [hy]; exact sub_add_cancel _ _)⟩
  -- the envelope containing a site
  have hsel : ∀ x, ∃ o : Option κ, ∀ i, o = some i ↔ x ∈ Set.Icc (lo i) (hi i) := by
    intro x
    by_cases h : ∃ i, x ∈ Set.Icc (lo i) (hi i)
    · obtain ⟨i, hxi⟩ := h
      refine ⟨some i, fun j ↦ ⟨fun h ↦ ?_, fun hj ↦ ?_⟩⟩
      · cases Option.some_injective _ h
        exact hxi
      · by_contra hij
        exact hdisjD i j (fun h ↦ hij (congrArg some h)) x hxi hj
    · exact ⟨none, fun i ↦ ⟨fun h' ↦ absurd h' (Option.some_ne_none i).symm,
        fun hx ↦ (h ⟨i, hx⟩).elim⟩⟩
  choose sel hsel using hsel
  obtain ⟨parent, hparent⟩ : ∃ parent : (ι → ℤ) → ι → ℤ,
      parent = envelopeParent μ₁ μ₂ a b lo hi hi' := ⟨_, rfl⟩
  rw [← hparent]
  have hpar : ∀ x, parent x = (sel x).elim (op x) fun i ↦
      if x = lo i then y i else shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁) x := by
    intro x
    rw [hparent, envelopeParent]
    cases hs : sel x with
    | none =>
      have hn : ¬∃ i, x ∈ Set.Icc (lo i) (hi i) := fun ⟨i, hxi⟩ ↦ by
        rw [(hsel x i).2 hxi] at hs
        exact Option.some_ne_none _ hs
      rw [dite_eq_right hn, ← hop]
      rfl
    | some i =>
      have hxi := (hsel x i).1 hs
      have h : ∃ j, x ∈ Set.Icc (lo j) (hi j) := ⟨i, hxi⟩
      have hch : h.choose = i := by
        by_contra hne
        exact hdisjD _ _ hne x h.choose_spec hxi
      rw [dite_eq_left h, hch]
      change _ = if x = lo i then y i else _
      rw [hy i]
  obtain ⟨rank, hrank⟩ : ∃ rank : (ι → ℤ) → ℕ, ∀ x, rank x =
      (sel x).elim (orank x) fun i ↦ orank (y i) + 1 + sr i x := ⟨_, fun _ ↦ rfl⟩
  have hparD : ∀ i, ∀ x ∈ Set.Icc (lo i) (hi i),
      parent x = if x = lo i then y i else shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁) x :=
    fun i x hx ↦ by rw [hpar, (hsel x i).2 hx]; rfl
  have hrankD : ∀ i, ∀ x ∈ Set.Icc (lo i) (hi i), rank x = orank (y i) + 1 + sr i x :=
    fun i x hx ↦ by rw [hrank, (hsel x i).2 hx]; rfl
  have hnone : ∀ x, (∀ i, x ∉ Set.Icc (lo i) (hi i)) → sel x = none := fun x hx ↦ by
    cases h : sel x with
    | none => rfl
    | some i => exact absurd ((hsel x i).1 h) (hx i)
  have hparB : ∀ x, (∀ i, x ∉ Set.Icc (lo i) (hi i)) → parent x = op x :=
    fun x hx ↦ by rw [hpar, hnone x hx]; rfl
  have hrankB : ∀ x, (∀ i, x ∉ Set.Icc (lo i) (hi i)) → rank x = orank x :=
    fun x hx ↦ by rw [hrank, hnone x hx]; rfl
  have han : ∀ i, a ∉ Set.Icc (lo i) (hi i) := fun i h ↦ by
    have := hlo i μ₁
    have : lo i μ₁ ≤ a μ₁ := h.1 μ₁
    omega
  have hpa : parent a = a := (hparB a han).trans hopa
  have hra : rank a = 0 := (hrankB a han).trans hora
  -- the envelope trees restrict to every admissible hole
  have hshell : ∀ i (l h : ι → ℤ), lo i + 1 ≤ l → h ≤ hi i - 1 → l ≤ lo' i → hi' i ≤ h →
      ∀ x ∈ Set.Icc (lo i) (hi i), x ≠ lo i → x ∉ Set.Icc l h →
        shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁) x ∉ Set.Icc l h := by
    intro i l h h1 h2 h3 h4 x hx hxl
    have e1 : (lo i + 1) μ₁ ≤ l μ₁ := h1 μ₁
    have e2 : (lo i + 1) μ₂ ≤ l μ₂ := h1 μ₂
    have e3 : h μ₁ ≤ (hi i - 1) μ₁ := h2 μ₁
    have e4 : l μ₁ ≤ lo' i μ₁ := h3 μ₁
    have e5 : hi' i μ₁ ≤ h μ₁ := h4 μ₁
    have e6 : lo' i μ₁ ≤ hi' i μ₁ := hne' i μ₁
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at e1 e2 e3
    exact ((hsp i).2.2.1 x hx hxl).2.2.2 l h (by omega) (by omega) (by omega) (by omega) e5
  have hxB : ∀ x ∈ Set.Icc a b, (¬∃ i, x ∈ Set.Icc (lo i) (hi i)) → x ∈ B := fun x hx hxD ↦
    ⟨hx, fun hU ↦ by obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU; exact hxD ⟨j, hj⟩⟩
  -- one step of the tree
  have hstepA : ∀ x ∈ A, x ≠ a → parent x ∈ A ∧ (hasse (ι → ℤ)).Adj x (parent x) ∧
      rank (parent x) < rank x := by
    intro x hx hxa
    by_cases hxD : ∃ i, x ∈ Set.Icc (lo i) (hi i)
    · obtain ⟨i, hxi⟩ := hxD
      rw [hparD i x hxi, hrankD i x hxi]
      by_cases hxl : x = lo i
      · rw [ite_eq_left hxl, hrankB _ (hBn _ (hyB i))]
        refine ⟨hBA (hyB i), ?_, by omega⟩
        rw [hxl]; exact hyadj i
      · rw [ite_eq_right hxl]
        obtain ⟨h1, h2, h3, -⟩ := (hsp i).2.2.1 x hxi hxl
        refine ⟨⟨hDP i h1, fun hU ↦ ?_⟩, h2, by rw [hrankD i _ h1]; omega⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
        by_cases hij : i = j
        · subst hij
          exact hshell i _ _ (hsub i).1 (hsub i).2 le_rfl le_rfl x hxi hxl
            (fun h ↦ hx.2 (Set.mem_iUnion.2 ⟨i, h⟩)) hj
        · exact hdisjD i j hij _ h1 (hHD j hj)
    · have hxB' := hxB x hx.1 hxD
      obtain ⟨h1, h2, h3⟩ := hotree x hxB' hxa
      rw [hparB x (hBn x hxB'), hrankB x (hBn x hxB'), hrankB _ (hBn _ h1)]
      exact ⟨hBA h1, h2, h3⟩
  -- (6.6): the same tree for every simultaneous enlargement of the holes
  have hcons : ∀ H : κ → Set (ι → ℤ), (∀ i, ∃ l h, H i = Set.Icc l h) →
      (∀ i, Set.Icc (lo' i) (hi' i) ⊆ H i) → (∀ i, H i ⊆ Set.Icc (lo i + 1) (hi i - 1)) →
      ∀ x ∈ Set.Icc a b \ ⋃ i, H i, x ≠ a → parent x ∈ Set.Icc a b \ ⋃ i, H i := by
    intro H hbox hHH hHE x hx hxa
    choose l h hlh using hbox
    have hl : ∀ i, l i ≤ lo' i ∧ hi' i ≤ h i := fun i ↦
      (Set.Icc_subset_Icc_iff (hne' i)).1 ((hlh i) ▸ hHH i)
    have hlE : ∀ i, lo i + 1 ≤ l i ∧ h i ≤ hi i - 1 := fun i ↦
      (Set.Icc_subset_Icc_iff (((hl i).1.trans (hne' i)).trans (hl i).2)).1 ((hlh i) ▸ hHE i)
    have hHD' : ∀ j, H j ⊆ Set.Icc (lo j) (hi j) := fun j ↦ (hHE j).trans (hED j)
    by_cases hxD : ∃ i, x ∈ Set.Icc (lo i) (hi i)
    · obtain ⟨i, hxi⟩ := hxD
      rw [hparD i x hxi]
      by_cases hxl : x = lo i
      · rw [ite_eq_left hxl]
        refine ⟨hP i (hyE i), fun hU ↦ ?_⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
        exact hBn _ (hyB i) j (hHD' j hj)
      · rw [ite_eq_right hxl]
        obtain ⟨h1, -, -, -⟩ := (hsp i).2.2.1 x hxi hxl
        refine ⟨hDP i h1, fun hU ↦ ?_⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
        by_cases hij : i = j
        · subst hij
          rw [hlh i] at hj
          exact hshell i (l i) (h i) (hlE i).1 (hlE i).2 (hl i).1 (hl i).2 x hxi hxl
            (fun h' ↦ hx.2 (Set.mem_iUnion.2 ⟨i, (hlh i) ▸ h'⟩)) hj
        · exact hdisjD i j hij _ h1 (hHD' j hj)
    · have hxB' := hxB x hx.1 hxD
      obtain ⟨h1, -, -⟩ := hotree x hxB' hxa
      rw [hparB x (hBn x hxB')]
      refine ⟨h1.1, fun hU ↦ ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
      exact hBn _ h1 j (hHD' j hj)
  -- the iterates of the parent map
  have hiterA : ∀ j, ∀ z ∈ A, parent^[j] z ∈ A := by
    intro j
    induction j with
    | zero => exact fun z hz ↦ hz
    | succ j ih =>
      intro z hz
      rw [Function.iterate_succ_apply]
      by_cases hza : z = a
      · rw [hza, hpa]; exact hza ▸ ih z hz
      · exact ih _ (hstepA z hz hza).1
  have hiterB : ∀ j, ∀ z ∈ B, parent^[j] z = op^[j] z := by
    intro j
    induction j with
    | zero => exact fun z _ ↦ rfl
    | succ j ih =>
      intro z hz
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hparB z (hBn z hz)]
      refine ih _ ?_
      by_cases hza : z = a
      · rw [hza, hopa]; exact hza ▸ hz
      · exact (hotree z hz hza).1
  have hsuppA : ∀ x ∈ A, ∀ (p : (hasse (ι → ℤ)).Walk x a), (∀ j, p.getVert j = parent^[j] x) →
      ∀ w ∈ p.support, w ∈ A := fun x hx p hp w hw ↦ by
    obtain ⟨n, hn, -⟩ := Walk.mem_support_iff_exists_getVert.1 hw
    rw [← hn, hp]
    exact hiterA n x hx
  refine ⟨rank, hpa, hra, hstepA, hcons, fun x hx ↦ ?_⟩
  by_cases hxD : ∃ i, x ∈ Set.Icc (lo i) (hi i)
  · -- inside an envelope: its tree, the bond, the outer tree
    obtain ⟨i, hxi⟩ := hxD
    obtain ⟨po, hpo, hpol, hpov, hpos, hpop⟩ := hobd (y i) (hyB i)
    obtain ⟨hsr, -, ps, hps, hpsl, hpsv, hpss, hpsp⟩ := (hsp i).2.2.2 x hxi
    -- the rank: the height of `x` above `a`, plus the detour of the shell tree
    have hrk : orank (y i) + 1 + sr i x ≤ (Fintype.card ι + 1) * D := by
      have hay : a ≤ y i := (hyB i).1.1
      have hyl : y i ≤ lo i := fun ν ↦ by
        change y i ν ≤ lo i ν
        by_cases hν : ν = μ₁
        · rw [hν, hy1]; omega
        · rw [hyo i ν hν]
      have h1 := sum_toNat_sub_add_one_of_adj_of_le (hyadj i) hyl hay
      have hsum : ∑ ν, (lo i ν - a ν).toNat + ∑ ν, (x ν - lo i ν).natAbs =
          ∑ ν, (x ν - a ν).toNat := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have h2 : a ν ≤ lo i ν - 1 := (hlo i ν).1
        have h3 : lo i ν ≤ x ν := hxi.1 ν
        omega
      obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
        ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ₁⟩; omega⟩
      have hcard : (Finset.univ.erase μ₁).card = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hk]; rfl
      have hrest : ∑ ν ∈ Finset.univ.erase μ₁, (x ν - a ν).toNat ≤ k * D := by
        refine (Finset.sum_le_card_nsmul _ _ D fun ν _ ↦ ?_).trans_eq
          (by rw [hcard, smul_eq_mul])
        have h2 : a ν ≤ x ν := (hDP i hxi).1 ν
        have h3 : x ν ≤ b ν := (hDP i hxi).2 ν
        have := hD ν
        omega
      have hsplit : (x μ₁ - a μ₁).toNat + ∑ ν ∈ Finset.univ.erase μ₁, (x ν - a ν).toNat =
          ∑ ν, (x ν - a ν).toNat :=
        Finset.add_sum_erase Finset.univ (fun ν ↦ (x ν - a ν).toNat) (Finset.mem_univ μ₁)
      have hx1 : a μ₁ ≤ x μ₁ := (hDP i hxi).1 μ₁
      have hx2 : x μ₁ ≤ hi i μ₁ := hxi.2 μ₁
      have hb1 := (hlo i μ₁).2
      have hD1 := hD μ₁
      have e : (k + 1 + 1) * D = k * D + 2 * D := by ring
      rw [horank, hsr, hk, e]
      split_ifs <;> omega
    have hit1 : ∀ j ≤ ps.length,
        parent^[j] x = (shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁))^[j] x := by
      intro j
      induction j with
      | zero => exact fun _ ↦ rfl
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        have hm : (shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁))^[j] x ∈ Set.Icc (lo i) (hi i) := by
          rw [← hpsv j]; exact hpss _ (Walk.getVert_mem_support _ _)
        have hne : (shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁))^[j] x ≠ lo i := by
          rw [← hpsv j]
          intro h
          have := hps.getVert_injOn (show j ≤ ps.length by omega)
            (show ps.length ≤ ps.length from le_rfl) (h.trans (Walk.getVert_length ps).symm)
          omega
        rw [hparD i _ hm, ite_eq_right hne]
    have hv : ∀ j, (ps.append (Walk.cons (hyadj i) po)).getVert j = parent^[j] x := by
      intro j
      rw [Walk.getVert_append]
      split_ifs with hj
      · rw [hpsv, hit1 j hj.le]
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + ps.length := ⟨j - ps.length, by omega⟩
        rw [Nat.add_sub_cancel, Function.iterate_add_apply, hit1 _ le_rfl, ← hpsv,
          Walk.getVert_length]
        cases m with
        | zero => rfl
        | succ k =>
          rw [Walk.getVert_cons_succ, Function.iterate_succ_apply,
            hparD i (lo i) ⟨le_rfl, hne i⟩, ite_eq_left rfl, hiterB k _ (hyB i), hpov]
    have e1 : ((ps.append (Walk.cons (hyadj i) po)).darts.map fun e ↦ e.snd - e.fst) =
        (ps.darts.map fun e ↦ e.snd - e.fst) ++
          ((y i - lo i) :: po.darts.map fun e ↦ e.snd - e.fst) := by
      rw [Walk.darts_append, List.map_append]; rfl
    have h1 := List.length_destutter_ne_append_le (ps.darts.map fun e ↦ e.snd - e.fst)
      ((y i - lo i) :: po.darts.map fun e ↦ e.snd - e.fst)
    have h2 := List.length_destutter_ne_cons_le (y i - lo i)
      (po.darts.map fun e ↦ e.snd - e.fst)
    rw [hrankD i x hxi]
    have hpol' : po.length ≤ orank (y i) := hpol.trans_eq (horank _).symm
    refine ⟨hrk, ps.append (Walk.cons (hyadj i) po), ?_, ?_, hv,
      hsuppA x hx _ hv, by rw [e1]; omega⟩
    · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
      refine List.nodup_append.2 ⟨hps.support_nodup, hpo.support_nodup, fun u hu v hv huv ↦ ?_⟩
      exact hBn v (hpos v hv) i (huv ▸ hpss u hu)
    · rw [Walk.length_append, Walk.length_cons]; omega
  · -- outside the envelopes: the outer tree
    have hxB' := hxB x hx.1 hxD
    obtain ⟨p, hp, hpl, hpv, hps, hpp⟩ := hobd x hxB'
    rw [hrankB x (hBn x hxB'), horank]
    refine ⟨(sum_toNat_sub_le_card_mul hD hx.1).trans (Nat.mul_le_mul_right _ (by omega)), p, hp,
      hpl, fun j ↦ (hpv j).trans (hiterB j x hxB').symm, fun w hw ↦ hBA (hps w hw), by omega⟩

/-- **The envelope tree** of `envelopeParent_spec` as forest data, for any finite set of
coordinates (with the order `Fintype.equivFin` and two distinct directions). -/
theorem exists_envelopeTree_hasse_pi_int [Fintype ι] [Nontrivial ι] {κ : Type*} [Fintype κ]
    {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D) {lo hi lo' hi' : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (hne' : ∀ i, lo' i ≤ hi' i)
    (hH : ∀ i, Set.Icc (lo' i) (hi' i) ⊆ Set.Icc (lo i + 1) (hi i - 1)) :
    ∃ (parent : (ι → ℤ) → ι → ℤ) (rank : (ι → ℤ) → ℕ), parent a = a ∧ rank a = 0 ∧
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i), x ≠ a →
        parent x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i) ∧
          (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x) ∧
      (∀ H : κ → Set (ι → ℤ), (∀ i, ∃ l h, H i = Set.Icc l h) →
        (∀ i, Set.Icc (lo' i) (hi' i) ⊆ H i) → (∀ i, H i ⊆ Set.Icc (lo i + 1) (hi i - 1)) →
        ∀ x ∈ Set.Icc a b \ ⋃ i, H i, x ≠ a → parent x ∈ Set.Icc a b \ ⋃ i, H i) ∧
      ∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i),
        rank x ≤ (Fintype.card ι + 1) * D ∧
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ p.length ≤ rank x ∧
          (∀ j, p.getVert j = parent^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i)) ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1) +
              Fintype.card ι + 2 := by
  let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain ⟨μ₁, μ₂, h₁₂⟩ := exists_pair_ne ι
  obtain ⟨rank, h⟩ := envelopeParent_spec h₁₂ hD hne hP hsep hne' hH
  exact ⟨_, rank, h⟩

/-- **rs44 (6.7)** (Codex rs44 §6.5): under the hypotheses of `exists_envelopeTree_hasse_pi_int`
there is one tree on `P ∖ ⋃ H_i`, restricting to `P ∖ ⋃ H_i'` for every family of boxes
`H_i ⊆ H_i' ⊆ E₁(D_i)` (6.6), whose root paths have length at most `[(2 d + 1) Q + d + 2] D` and
at most `(2 d + 1) Q + d + 2` straight pieces, `Q = (2 n + 1) ^ d`. -/
theorem exists_envelopeTree_hasse_pi_int_le_two_mul_add_one [Fintype ι] [Nontrivial ι]
    {κ : Type*} [Fintype κ] {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D)
    {lo hi lo' hi' : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (hne' : ∀ i, lo' i ≤ hi' i)
    (hH : ∀ i, Set.Icc (lo' i) (hi' i) ⊆ Set.Icc (lo i + 1) (hi i - 1)) :
    ∃ (parent : (ι → ℤ) → ι → ℤ) (rank : (ι → ℤ) → ℕ), parent a = a ∧
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i), x ≠ a →
        parent x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i) ∧
          (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x) ∧
      (∀ H : κ → Set (ι → ℤ), (∀ i, ∃ l h, H i = Set.Icc l h) →
        (∀ i, Set.Icc (lo' i) (hi' i) ⊆ H i) → (∀ i, H i ⊆ Set.Icc (lo i + 1) (hi i - 1)) →
        ∀ x ∈ Set.Icc a b \ ⋃ i, H i, x ≠ a → parent x ∈ Set.Icc a b \ ⋃ i, H i) ∧
      ∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i),
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ (∀ j, p.getVert j = parent^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i)) ∧
          p.length ≤ ((2 * Fintype.card ι + 1) * (2 * Fintype.card κ + 1) ^ Fintype.card ι +
            Fintype.card ι + 2) * D ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (2 * Fintype.card ι + 1) * (2 * Fintype.card κ + 1) ^ Fintype.card ι +
              Fintype.card ι + 2 := by
  obtain ⟨parent, rank, hpa, -, htree, hcons, hx⟩ :=
    exists_envelopeTree_hasse_pi_int hD hne hP hsep hne' hH
  refine ⟨parent, rank, hpa, htree, hcons, fun x hxA ↦ ?_⟩
  obtain ⟨hr, p, hp, hpl, hpv, hps, hpp⟩ := hx x hxA
  have hQ : 2 * Fintype.card ι * Fintype.card κ + 1 ≤
      (2 * Fintype.card κ + 1) ^ Fintype.card ι := by
    have h := one_add_le_pow_of_two_add_nonneg (a := 2 * Fintype.card κ) (by positivity)
      (Fintype.card ι)
    calc 2 * Fintype.card ι * Fintype.card κ + 1
          = 1 + Fintype.card ι * (2 * Fintype.card κ) := by ring
      _ ≤ (1 + 2 * Fintype.card κ) ^ Fintype.card ι := by simpa only [Nat.cast_id] using h
      _ = _ := by ring
  have h1 := Nat.mul_le_mul_left (2 * Fintype.card ι + 1) hQ
  have h2 := Nat.mul_le_mul_right (2 * Fintype.card ι * Fintype.card κ + 1)
    (show Fintype.card ι + 1 ≤ 2 * Fintype.card ι + 1 by omega)
  refine ⟨p, hp, hpv, hps, hpl.trans (hr.trans (Nat.mul_le_mul_right _ (by omega))), by omega⟩

end Envelope

end SimpleGraph
