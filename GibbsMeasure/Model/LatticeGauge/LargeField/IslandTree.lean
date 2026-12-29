/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.InterfaceExtension
public import Mathlib.Data.Pi.Interval

/-!
# The contours of the gauge-fixing trees of the islands

T. Bałaban, CMP 122 (1989) 175, pp. 195–196. On an island the gauge of the fluctuation field is
fixed by a tree graph on each difference `P₁ ∖ P₂` of two successive rectangular parallelepipeds
of the nested sequence. From the corner `a` of `P₁ = [a, b]` the contour to a site `x` of
`P₁ ∖ P₂` (`annulusWord`) is

* if `x_{μ₁} ≤ c`: the axial contour along the other directions, then `μ₂`, then `μ₁`;
* otherwise: the other directions, then `μ₁` forward to the far face `b_{μ₁}`, then `μ₂`, then
  `μ₁` back to `x`.

The contours end at `x` (`pathEnd_annulusWord`), and their vertices avoid the hole `P₂` and stay in
`P₁` (`pathEnd_take_annulusWord_mem`) when the hole lies strictly inside `P₁` along `μ₁` and `μ₂`
(`a_{μ₁} < a′_{μ₁}`, `a_{μ₂} < a′_{μ₂}`, `b′_{μ₁} < b_{μ₁}`) and the threshold satisfies
`a′_{μ₁} - 1 ≤ c ≤ b′_{μ₁}` (the source's `a ∈ (a′₁, b′₁)` in half-integer coordinates). The
vertices of the segments after the axial part are the sites `annulusCorner s₁ s₂`: `x` with its
coordinates along `μ₁`, `μ₂` replaced by `a_{μ₁} + s₁`, `a_{μ₂} + s₂`.

**The tree property.** The contours are not prefix-closed along the forward segment of a detour
beyond `c`: there the contour of a vertex runs to the far face and back. The backtracking cancels
in the transports, so the transport along the contour of every vertex of a contour is the
transport along the prefix (`pathHolonomy_annulusWord_pathEnd_take`), and in the frame of the
contours every step of every contour carries `1` (`stepTransport_gaugeTransform_annulusFrame`):
the union of the contours is the gauge-fixing tree of the source. The contours of the sites of
`P₁ ∖ P₂` stay in `P₁ ∖ P₂` (`isFixedCompatible_annulusWord`), so the frame gauge there reads only
the field on the links of `P₁ ∖ P₂` (`gaugeTransform_pathFrame_congr_of_mem`). With the external
bonds entering the corners of the next parallelepipeds (`annulusExternalBond`), the trees of the
differences of a nested sequence make a single-mesh model of the gauge-fixing tree `T₀`
(`islandTreeLinks`; on the torus, `islandTree`): a model, NOT the source `T₀`, which lives on the
mixed-scale bonds `B₀` of CMP 122 (1989) 175, pp. 195–196, (1.81) (fields `V_r` at their own
scales, entering bonds of the larger scale, the exterior root bond at `Λ`); no identification is
proved here (Codex RV4 §5.1). For actual nested boxes the source's local contours are these
(Codex rs78 §5).

**Several holes.** The domains `Z_t″` are a forest of chain-connected boxes (parallelepipeds in a
window, `exists_componentHull_eq_image_Icc`), not a chain (Divergences m16-par, ruling 2:
`hullForest`), so one parallelepiped may contain several separated holes. The
printed family does not extend to them: in `[0, 40]⁴` the eight holes around the pocket
`(20, 20, 20, 20)` block both rays from the pocket along every direction, and for every order of
the directions and every threshold the contour of the pocket passes through a hole
(`PocketCounterexample.not_exists_forall_pathEnd_take_annulusWord_not_mem`). No contour family
at all keeps the printed consistency (p. 196: the tree of a larger hole is made of the surviving
contours) for independent enlargements of the holes: for every family of words to the sites
outside the eight holes, enlarging the hole facing the last vertex before the pocket by five
cells keeps the pocket while its contour meets the enlarged hole
(`PocketCounterexample.not_exists_forall_enlargement_pathEnd_take_not_mem`; Codex rs44 finding 3,
coordinator ruling 3). The contours of the several-hole differences are not constructed here
(Divergences m16-par).
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [LinearOrder ι]

/-! ### The contours -/

section Contour

/-- **The contour of the island tree** (CMP 122 (1989) 175, p. 196) from the corner `a` of
`P₁ = [a, b]` to `x`: the axial contour with `μ₂`, then `μ₁` last if `x_{μ₁} ≤ c`, and otherwise
the detour through the far face `b_{μ₁}`. -/
def annulusWord (rest : List ι) (μ₁ μ₂ : ι) (a b : ι → ℤ) (c : ℤ) (x : ι → ℤ) :
    List (ι × Bool) :=
  if x μ₁ ≤ c then axialWord (rest ++ [μ₂, μ₁]) (x - a)
  else axialWord rest (x - a) ++ List.replicate (b μ₁ - a μ₁).toNat (μ₁, true) ++
    List.replicate (x μ₂ - a μ₂).toNat (μ₂, true) ++
      List.replicate (b μ₁ - x μ₁).toNat (μ₁, false)

/-- The site `x` with its coordinates along `μ₁`, `μ₂` replaced by `a_{μ₁} + s₁`, `a_{μ₂} + s₂`:
the vertices of the contours after their axial part. -/
def annulusCorner (μ₁ μ₂ : ι) (a x : ι → ℤ) (s₁ s₂ : ℤ) : ι → ℤ :=
  Function.update (Function.update x μ₁ (a μ₁ + s₁)) μ₂ (a μ₂ + s₂)

variable {μ₁ μ₂ : ι} {a x : ι → ℤ}

theorem annulusCorner_apply_left (h : μ₁ ≠ μ₂) (s₁ s₂ : ℤ) :
    annulusCorner μ₁ μ₂ a x s₁ s₂ μ₁ = a μ₁ + s₁ := by
  simp [annulusCorner, Function.update_of_ne h]

theorem annulusCorner_apply_right (s₁ s₂ : ℤ) :
    annulusCorner μ₁ μ₂ a x s₁ s₂ μ₂ = a μ₂ + s₂ := by
  simp [annulusCorner]

theorem annulusCorner_apply_of_ne {ν : ι} (h₁ : ν ≠ μ₁) (h₂ : ν ≠ μ₂) (s₁ s₂ : ℤ) :
    annulusCorner μ₁ μ₂ a x s₁ s₂ ν = x ν := by
  simp [annulusCorner, Function.update_of_ne h₁, Function.update_of_ne h₂]

theorem annulusCorner_add_single_left (h : μ₁ ≠ μ₂) (s₁ s₂ : ℤ) (t : ℕ) :
    annulusCorner μ₁ μ₂ a x s₁ s₂ + t • Pi.single μ₁ 1 =
      annulusCorner μ₁ μ₂ a x (s₁ + t) s₂ := by
  funext ν
  by_cases h₁ : ν = μ₁
  · subst h₁
    simp [annulusCorner_apply_left h, add_assoc]
  · by_cases h₂ : ν = μ₂
    · subst h₂
      simp [annulusCorner_apply_right, Pi.single_eq_of_ne h₁]
    · simp [annulusCorner_apply_of_ne h₁ h₂, Pi.single_eq_of_ne h₁]

theorem annulusCorner_sub_single_left (h : μ₁ ≠ μ₂) (s₁ s₂ : ℤ) (t : ℕ) :
    annulusCorner μ₁ μ₂ a x s₁ s₂ - t • Pi.single μ₁ 1 =
      annulusCorner μ₁ μ₂ a x (s₁ - t) s₂ := by
  funext ν
  by_cases h₁ : ν = μ₁
  · subst h₁
    simp [annulusCorner_apply_left h, add_sub_assoc]
  · by_cases h₂ : ν = μ₂
    · subst h₂
      simp [annulusCorner_apply_right, Pi.single_eq_of_ne h₁]
    · simp [annulusCorner_apply_of_ne h₁ h₂, Pi.single_eq_of_ne h₁]

theorem annulusCorner_add_single_right (h : μ₁ ≠ μ₂) (s₁ s₂ : ℤ) (t : ℕ) :
    annulusCorner μ₁ μ₂ a x s₁ s₂ + t • Pi.single μ₂ 1 =
      annulusCorner μ₁ μ₂ a x s₁ (s₂ + t) := by
  funext ν
  by_cases h₂ : ν = μ₂
  · subst h₂
    simp [annulusCorner_apply_right, add_assoc]
  · by_cases h₁ : ν = μ₁
    · subst h₁
      simp [annulusCorner_apply_left h, Pi.single_eq_of_ne h₂]
    · simp [annulusCorner_apply_of_ne h₁ h₂, Pi.single_eq_of_ne h₂]

theorem annulusCorner_self (h : μ₁ ≠ μ₂) :
    annulusCorner μ₁ μ₂ a x (x μ₁ - a μ₁) (x μ₂ - a μ₂) = x := by
  funext ν
  by_cases h₁ : ν = μ₁
  · subst h₁
    simp [annulusCorner_apply_left h]
  · by_cases h₂ : ν = μ₂
    · subst h₂
      simp [annulusCorner_apply_right]
    · exact annulusCorner_apply_of_ne h₁ h₂ _ _

/-- A path backwards along `μ` moves its start by `-k e_μ`. -/
theorem pathEnd_replicate_false (y : ι → ℤ) (k : ℕ) (μ : ι) :
    pathEnd (Pi.single · 1) y (List.replicate k (μ, false)) = y - k • Pi.single μ 1 := by
  rw [pathEnd_eq_add_sum]
  simp [List.map_replicate, List.sum_replicate, smul_neg, sub_eq_add_neg]

/-- **The axial part of a contour** along the directions `rest`: its prefixes end at `a + d` with
`0 ≤ d ≤ n`, `d = 0` off `rest`. -/
theorem exists_pathEnd_take_axialWord_of_nonneg {rest : List ι} (hr : rest.Nodup)
    (a n : ι → ℤ) (hn : ∀ ν, 0 ≤ n ν) (k : ℕ) :
    ∃ d : ι → ℤ, (∀ ν, 0 ≤ d ν ∧ d ν ≤ n ν) ∧ (∀ ν, ν ∉ rest → d ν = 0) ∧
      pathEnd (Pi.single · 1) a ((axialWord rest n).take k) = a + d := by
  classical
  set n' : ι → ℤ := fun ν ↦ if ν ∈ rest then n ν else 0 with hn'
  rw [axialWord_congr (n' := n') fun ν hν ↦ by simp [hn', hν]]
  obtain ⟨d, hd, hend⟩ := exists_pathEnd_take_axialWord a hr n' k
  refine ⟨d, fun ν ↦ ?_, fun ν hν ↦ ?_, ?_⟩
  · have h₁ := hd ν
    have h₂ := hn ν
    by_cases hν : ν ∈ rest
    · simp only [hn', hν, ↓reduceIte] at h₁
      omega
    · simp only [hn', hν, ↓reduceIte] at h₁
      omega
  · have h₁ := hd ν
    simp only [hn', hν, ↓reduceIte] at h₁
    omega
  · rw [hend]
    funext ν
    simp

variable [Finite ι] {rest : List ι}

/-- **The end of the axial part** along `rest`: `x` with the coordinates along `μ₁`, `μ₂` reset to
those of `a`. -/
theorem pathEnd_axialWord_rest (ho : (rest ++ [μ₂, μ₁]).Nodup) (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁])
    (a x : ι → ℤ) :
    pathEnd (Pi.single · 1) a (axialWord rest (x - a)) = annulusCorner μ₁ μ₂ a x 0 0 := by
  classical
  obtain ⟨-, hd, hdisj⟩ := List.nodup_append.1 ho
  have hμ₁ : μ₁ ∉ rest := fun h ↦ hdisj μ₁ h μ₁ (by simp) rfl
  have hμ₂ : μ₂ ∉ rest := fun h ↦ hdisj μ₂ h μ₂ (by simp) rfl
  have hne : μ₁ ≠ μ₂ := fun h ↦ by simp [h] at hd
  set m : ι → ℤ := fun ν ↦ if ν ∈ rest then (x - a) ν else 0 with hm
  have hw : axialWord rest (x - a) = axialWord (rest ++ [μ₂, μ₁]) m := by
    rw [axialWord_append]
    have h0 : axialWord [μ₂, μ₁] m = [] := by
      simp [axialWord, hm, hμ₁, hμ₂]
    rw [h0, List.append_nil]
    exact axialWord_congr fun ν hν ↦ by simp [hm, hν]
  rw [hw, pathEnd_axialWord_int ho ho']
  funext ν
  by_cases h₁ : ν = μ₁
  · subst h₁
    simp [annulusCorner_apply_left hne, hm, hμ₁]
  · by_cases h₂ : ν = μ₂
    · subst h₂
      simp [annulusCorner_apply_right, hm, hμ₂]
    · have hν : ν ∈ rest := by
        have := ho' ν
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h | h
        · exact h
        · exact absurd h h₂
        · exact absurd h h₁
      simp [annulusCorner_apply_of_ne h₁ h₂, hm, hν]

/-- **The contour ends at `x`.** -/
theorem pathEnd_annulusWord (ho : (rest ++ [μ₂, μ₁]).Nodup) (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁])
    {b : ι → ℤ} {c : ℤ} (hx : x ∈ integerBox a b) :
    pathEnd (Pi.single · 1) a (annulusWord rest μ₁ μ₂ a b c x) = x := by
  obtain ⟨-, hd, -⟩ := List.nodup_append.1 ho
  have hne : μ₁ ≠ μ₂ := fun h ↦ by simp [h] at hd
  unfold annulusWord
  split_ifs with hc
  · rw [pathEnd_axialWord_int ho ho']
    abel
  · have h₁ := hx μ₁
    have h₂ := hx μ₂
    rw [pathEnd_append, pathEnd_append, pathEnd_append, pathEnd_axialWord_rest ho ho',
      pathEnd_replicate, pathEnd_replicate, annulusCorner_add_single_left hne,
      annulusCorner_add_single_right hne, pathEnd_replicate_false,
      annulusCorner_sub_single_left hne]
    convert annulusCorner_self (a := a) (x := x) hne using 2 <;> omega

/-- **The vertices of a contour avoid the hole and stay in `P₁`** (CMP 122 (1989) 175, p. 196): for
`x ∈ P₁ ∖ P₂`, if the hole `P₂ = [a′, b′]` lies strictly inside `P₁ = [a, b]` along `μ₁` and `μ₂`
and `a′_{μ₁} - 1 ≤ c ≤ b′_{μ₁}`. -/
theorem pathEnd_take_annulusWord_mem (ho : (rest ++ [μ₂, μ₁]).Nodup)
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) {b a' b' : ι → ℤ} {c : ℤ} (h₁ : a μ₁ < a' μ₁)
    (h₂ : a μ₂ < a' μ₂) (h₃ : b' μ₁ < b μ₁) (hc₁ : a' μ₁ - 1 ≤ c) (hc₂ : c ≤ b' μ₁)
    (hx : x ∈ integerBox a b) (hx' : x ∉ integerBox a' b') :
    ∀ k ≤ (annulusWord rest μ₁ μ₂ a b c x).length,
      pathEnd (Pi.single · 1) a ((annulusWord rest μ₁ μ₂ a b c x).take k) ∈
        integerBox a b \ integerBox a' b' := by
  obtain ⟨hr, hd, hdisj⟩ := List.nodup_append.1 ho
  have hμ₁ : μ₁ ∉ rest := fun h ↦ hdisj μ₁ h μ₁ (by simp) rfl
  have hne : μ₁ ≠ μ₂ := fun h ↦ by simp [h] at hd
  have hn : ∀ ν, 0 ≤ (x - a) ν := fun ν ↦ by
    have := hx ν
    simp only [Pi.sub_apply]
    omega
  -- a coordinate outside the hole
  obtain ⟨ν₀, hν₀⟩ : ∃ ν, x ν < a' ν ∨ b' ν < x ν := by
    by_contra hcon
    push Not at hcon
    exact hx' fun ν ↦ hcon ν
  -- the vertices of the axial part
  have hA : ∀ k ≤ (axialWord rest (x - a)).length,
      pathEnd (Pi.single · 1) a ((axialWord rest (x - a)).take k) ∈
        integerBox a b \ integerBox a' b' := fun k _ ↦ by
    obtain ⟨d, hd, hd0, hv⟩ := exists_pathEnd_take_axialWord_of_nonneg hr a (x - a) hn k
    rw [hv]
    refine Set.mem_sdiff_of_mem (fun ν ↦ ?_) (fun hin ↦ ?_)
    · have := hd ν
      have := hx ν
      simp only [Pi.add_apply, Pi.sub_apply] at *
      omega
    · have := hin μ₁
      simp only [Pi.add_apply, hd0 μ₁ hμ₁, add_zero] at this
      omega
  -- the vertices of the corners
  have hC : ∀ s₁ s₂ : ℤ, 0 ≤ s₁ → a μ₁ + s₁ ≤ b μ₁ → 0 ≤ s₂ → a μ₂ + s₂ ≤ b μ₂ →
      (a μ₁ + s₁ < a' μ₁ ∨ b' μ₁ < a μ₁ + s₁ ∨ a μ₂ + s₂ < a' μ₂ ∨ b' μ₂ < a μ₂ + s₂ ∨
        (ν₀ ≠ μ₁ ∧ ν₀ ≠ μ₂)) →
      annulusCorner μ₁ μ₂ a x s₁ s₂ ∈ integerBox a b \ integerBox a' b' := by
    intro s₁ s₂ hs₁ hs₁' hs₂ hs₂' hout
    refine Set.mem_sdiff_of_mem (fun ν ↦ ?_) (fun hin ↦ ?_)
    · by_cases e₁ : ν = μ₁
      · subst e₁
        rw [annulusCorner_apply_left hne]
        omega
      · by_cases e₂ : ν = μ₂
        · subst e₂
          rw [annulusCorner_apply_right]
          omega
        · rw [annulusCorner_apply_of_ne e₁ e₂]
          exact hx ν
    · have i₁ := hin μ₁
      have i₂ := hin μ₂
      rw [annulusCorner_apply_left hne] at i₁
      rw [annulusCorner_apply_right] at i₂
      rcases hout with h | h | h | h | ⟨e₁, e₂⟩
      · omega
      · omega
      · omega
      · omega
      · have i₀ := hin ν₀
        rw [annulusCorner_apply_of_ne e₁ e₂] at i₀
        omega
  have hb₁ := hx μ₁
  have hb₂ := hx μ₂
  unfold annulusWord
  split_ifs with hc
  · -- the axial contour, `μ₁` last
    have hw : axialWord (rest ++ [μ₂, μ₁]) (x - a) = axialWord rest (x - a) ++
        (List.replicate (x μ₂ - a μ₂).toNat (μ₂, true) ++
          List.replicate (x μ₁ - a μ₁).toNat (μ₁, true)) := by
      rw [axialWord_append]
      congr 1
      simp only [axialWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Pi.sub_apply,
        sub_nonneg, hb₁.1, hb₂.1, decide_true]
      congr 2 <;> omega
    rw [hw]
    refine pathEnd_take_append_mem _ hA (pathEnd_take_append_mem _ (fun k _ ↦ ?_) (fun k _ ↦ ?_))
    · rw [pathEnd_axialWord_rest ho ho', List.take_replicate, pathEnd_replicate,
        annulusCorner_add_single_right hne]
      refine hC _ _ le_rfl (by omega) (by omega) (by omega) (Or.inl (by omega))
    · rw [pathEnd_axialWord_rest ho ho', pathEnd_replicate, annulusCorner_add_single_right hne,
        List.take_replicate, pathEnd_replicate, annulusCorner_add_single_left hne]
      refine hC _ _ (by omega) (by omega) (by omega) (by omega) ?_
      by_cases e₁ : ν₀ = μ₁
      · subst e₁
        left
        omega
      · by_cases e₂ : ν₀ = μ₂
        · subst e₂
          right; right
          rcases hν₀ with h | h
          · left
            omega
          · right; left
            omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e₁, e₂⟩)))
  · -- the detour through the far face
    refine pathEnd_take_append_mem _ (pathEnd_take_append_mem _ (pathEnd_take_append_mem _ hA
      (fun k _ ↦ ?_)) (fun k _ ↦ ?_)) (fun k _ ↦ ?_)
    · rw [pathEnd_axialWord_rest ho ho', List.take_replicate, pathEnd_replicate,
        annulusCorner_add_single_left hne]
      refine hC _ _ (by omega) (by omega) le_rfl (by omega) (Or.inr (Or.inr (Or.inl ?_)))
      omega
    · rw [pathEnd_append, pathEnd_axialWord_rest ho ho', pathEnd_replicate,
        annulusCorner_add_single_left hne, List.take_replicate, pathEnd_replicate,
        annulusCorner_add_single_right hne]
      refine hC _ _ (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl ?_))
      omega
    · rw [pathEnd_append, pathEnd_append, pathEnd_axialWord_rest ho ho', pathEnd_replicate,
        pathEnd_replicate, annulusCorner_add_single_left hne, annulusCorner_add_single_right hne,
        List.take_replicate, pathEnd_replicate_false, annulusCorner_sub_single_left hne]
      refine hC _ _ (by omega) (by omega) (by omega) (by omega) ?_
      by_cases e₁ : ν₀ = μ₁
      · subst e₁
        right; left
        omega
      · by_cases e₂ : ν₀ = μ₂
        · subst e₂
          right; right
          rcases hν₀ with h | h
          · left
            omega
          · right; left
            omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e₁, e₂⟩)))

end Contour

/-! ### The tree property -/

section Tree

omit [LinearOrder ι] in
/-- A property of all the prefixes of a concatenation, from those of each part. -/
theorem forall_take_append {α : Type*} {P : List α → Prop} {A B : List α}
    (hA : ∀ k ≤ A.length, P (A.take k)) (hB : ∀ j ≤ B.length, P (A ++ B.take j)) :
    ∀ k ≤ (A ++ B).length, P ((A ++ B).take k) := by
  intro k hk
  rw [List.take_append]
  rcases le_or_gt k A.length with h | h
  · rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]
    exact hA k h
  · rw [List.take_of_length_le h.le]
    exact hB _ (by simp at hk; omega)

/-- **The prefixes of an axial word are axial words** (offsets `≥ 0`), with offsets between `0` and
the offset of the word and `0` off the directions of the word. -/
theorem exists_take_axialWord_eq {o : List ι} (ho : o.Nodup) {n : ι → ℤ} (hn : ∀ ν, 0 ≤ n ν)
    (k : ℕ) : ∃ m : ι → ℤ, (∀ ν, 0 ≤ m ν ∧ m ν ≤ n ν) ∧ (∀ ν, ν ∉ o → m ν = 0) ∧
      (axialWord o n).take k = axialWord o m := by
  induction o generalizing k with
  | nil => exact ⟨0, fun ν ↦ ⟨le_rfl, hn ν⟩, fun _ _ ↦ rfl, by simp [axialWord]⟩
  | cons μ o ih =>
    obtain ⟨hμo, hod⟩ := List.nodup_cons.1 ho
    have hsplit (m : ι → ℤ) (hm : 0 ≤ m μ) :
        axialWord (μ :: o) m = List.replicate (m μ).toNat (μ, true) ++ axialWord o m := by
      have hd : decide (0 ≤ m μ) = true := by simpa using hm
      simp only [axialWord, List.flatMap_cons, hd]
      congr 2
      omega
    have hoff (m m' : ι → ℤ) (h : ∀ ν, ν ≠ μ → m ν = m' ν) : axialWord o m = axialWord o m' :=
      axialWord_congr fun ν hν ↦ h ν fun e ↦ hμo (e ▸ hν)
    rcases le_or_gt k (n μ).toNat with hk | hk
    · refine ⟨Pi.single μ (k : ℤ), fun ν ↦ ?_, fun ν hν ↦ ?_, ?_⟩
      · by_cases h : ν = μ
        · subst h
          have := hn ν
          simp only [Pi.single_eq_same]
          omega
        · simp [Pi.single_eq_of_ne h, hn ν]
      · have : ν ≠ μ := fun h ↦ hν (h ▸ List.mem_cons_self)
        simp [Pi.single_eq_of_ne this]
      · have h0 : axialWord o (Pi.single μ (k : ℤ)) = [] := by
          rw [hoff _ 0 fun ν h ↦ by simp [Pi.single_eq_of_ne h], axialWord_zero]
        rw [hsplit n (hn μ), hsplit _ (by simp), h0, List.append_nil, List.take_append,
          List.length_replicate, List.take_replicate, Nat.sub_eq_zero_of_le hk, List.take_zero,
          List.append_nil, min_eq_left hk]
        simp
    · obtain ⟨m', hm', hm'0, he⟩ := ih hod (k - (n μ).toNat)
      refine ⟨Function.update m' μ (n μ), fun ν ↦ ?_, fun ν hν ↦ ?_, ?_⟩
      · by_cases h : ν = μ
        · subst h
          simp only [Function.update_self]
          exact ⟨hn ν, le_rfl⟩
        · simp only [Function.update_of_ne h]
          exact hm' ν
      · have h : ν ≠ μ := fun h ↦ hν (h ▸ List.mem_cons_self)
        simp only [Function.update_of_ne h]
        exact hm'0 ν fun h' ↦ hν (List.mem_cons_of_mem _ h')
      · have hT : (List.replicate (n μ).toNat (μ, true)).take k =
            List.replicate (n μ).toNat (μ, true) := List.take_of_length_le (by simp; omega)
        rw [hsplit n (hn μ), hsplit _ (by simpa using hn μ), Function.update_self,
          hoff (Function.update m' μ (n μ)) m' fun ν h ↦ Function.update_of_ne h _ _,
          List.take_append, hT, List.length_replicate, he]

variable [Finite ι] {rest : List ι} {μ₁ μ₂ : ι}

omit [LinearOrder ι] [Finite ι] in
/-- The axial word of all directions, `μ₂` then `μ₁` last, splits off its last two segments. -/
theorem axialWord_rest_append_eq (m : ι → ℤ) (h₂ : 0 ≤ m μ₂) (h₁ : 0 ≤ m μ₁) :
    axialWord (rest ++ [μ₂, μ₁]) m = axialWord rest m ++
      (List.replicate (m μ₂).toNat (μ₂, true) ++ List.replicate (m μ₁).toNat (μ₁, true)) := by
  rw [axialWord_append]
  congr 1
  have e₁ : decide (0 ≤ m μ₁) = true := by simpa using h₁
  have e₂ : decide (0 ≤ m μ₂) = true := by simpa using h₂
  simp only [axialWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, e₁, e₂]
  congr 2 <;> omega

/-- **The transport along the contour of a vertex of a contour is the transport along the prefix**
(the tree property of CMP 122 (1989) 175, p. 196): every vertex `z` of the contour of `x` has its
own contour, and the transports from the corner `a` to `z` along the two agree. They are the same
word except on the forward segment of a detour beyond `c`, where the contour of `z` runs to the far
face and back, and the backtracking cancels. -/
theorem pathHolonomy_annulusWord_pathEnd_take {G : Type*} [Group G]
    (U : LatticeLink (ι → ℤ) ι → G) (ho : (rest ++ [μ₂, μ₁]).Nodup)
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) {a b x : ι → ℤ} {c : ℤ} (hac : a μ₁ ≤ c) (hcb : c < b μ₁)
    (hx : x ∈ integerBox a b) :
    ∀ k ≤ (annulusWord rest μ₁ μ₂ a b c x).length,
      pathHolonomy (Pi.single · 1) U a (annulusWord rest μ₁ μ₂ a b c
        (pathEnd (Pi.single · 1) a ((annulusWord rest μ₁ μ₂ a b c x).take k))) =
      pathHolonomy (Pi.single · 1) U a ((annulusWord rest μ₁ μ₂ a b c x).take k) := by
  obtain ⟨hr, hd, hdisj⟩ := List.nodup_append.1 ho
  have hμ₁ : μ₁ ∉ rest := fun h ↦ hdisj μ₁ h μ₁ (by simp) rfl
  have hμ₂ : μ₂ ∉ rest := fun h ↦ hdisj μ₂ h μ₂ (by simp) rfl
  have hne : μ₁ ≠ μ₂ := fun h ↦ by simp [h] at hd
  have hn : ∀ ν, 0 ≤ (x - a) ν := fun ν ↦ by
    have := hx ν
    simp only [Pi.sub_apply]
    omega
  have hb₁ := hx μ₁
  have hb₂ := hx μ₂
  have hus (z : ι → ℤ) (hz : z μ₁ ≤ c) :
      annulusWord rest μ₁ μ₂ a b c z = axialWord (rest ++ [μ₂, μ₁]) (z - a) := ite_eq_left hz
  have hdt (z : ι → ℤ) (hz : ¬z μ₁ ≤ c) :
      annulusWord rest μ₁ μ₂ a b c z = axialWord rest (z - a) ++
        List.replicate (b μ₁ - a μ₁).toNat (μ₁, true) ++
        List.replicate (z μ₂ - a μ₂).toNat (μ₂, true) ++
        List.replicate (b μ₁ - z μ₁).toNat (μ₁, false) := ite_eq_right hz
  -- the axial part only reads the coordinates along `rest`
  have hA (z : ι → ℤ) (s₁ s₂ : ℤ) (hz : z = annulusCorner μ₁ μ₂ a x s₁ s₂) :
      axialWord rest (z - a) = axialWord rest (x - a) :=
    axialWord_congr fun ν hν ↦ by
      have e₁ : ν ≠ μ₁ := fun e ↦ hμ₁ (e ▸ hν)
      have e₂ : ν ≠ μ₂ := fun e ↦ hμ₂ (e ▸ hν)
      simp [hz, annulusCorner_apply_of_ne e₁ e₂]
  -- the axial part along `rest` of an offset vanishing off `rest` ends at `a + m`
  have hrest (m : ι → ℤ) (hm0 : ∀ ν, ν ∉ rest → m ν = 0) :
      axialWord rest m = axialWord (rest ++ [μ₂, μ₁]) m := by
    rw [axialWord_rest_append_eq m (by simp [hm0 μ₂ hμ₂]) (by simp [hm0 μ₁ hμ₁]), hm0 μ₂ hμ₂,
      hm0 μ₁ hμ₁]
    simp
  by_cases hxc : x μ₁ ≤ c
  · -- the axial contour: its prefixes are axial contours
    rw [hus x hxc]
    intro k _
    obtain ⟨m, hm, -, he⟩ := exists_take_axialWord_eq ho hn k
    have hz : (a + m) μ₁ ≤ c := by
      have := hm μ₁
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      omega
    rw [he, pathEnd_axialWord_int ho ho', hus _ hz, add_sub_cancel_left]
  · -- the detour
    rw [hdt x hxc]
    set T₁ := (b μ₁ - a μ₁).toNat with hT₁
    set T₂ := (x μ₂ - a μ₂).toNat with hT₂
    set T₃ := (b μ₁ - x μ₁).toNat with hT₃
    let P : List (ι × Bool) → Prop := fun w ↦ pathHolonomy (Pi.single · 1) U a
      (annulusWord rest μ₁ μ₂ a b c (pathEnd (Pi.single · 1) a w)) =
        pathHolonomy (Pi.single · 1) U a w
    refine forall_take_append (P := P) (forall_take_append (P := P)
      (forall_take_append (P := P) (fun k _ ↦ ?_) (fun j _ ↦ ?_)) (fun j _ ↦ ?_))
      (fun j _ ↦ ?_)
    · -- the axial part
      obtain ⟨m, hm, hm0, he⟩ := exists_take_axialWord_eq hr hn k
      have hz : (a + m) μ₁ ≤ c := by
        simp only [Pi.add_apply, hm0 μ₁ hμ₁, add_zero]
        exact hac
      dsimp only [P]
      rw [he, hrest m hm0, pathEnd_axialWord_int ho ho', hus _ hz, add_sub_cancel_left]
    · -- the forward segment along `μ₁`
      dsimp only [P]
      rw [List.take_replicate, pathEnd_append, pathEnd_axialWord_rest ho ho', pathEnd_replicate,
        annulusCorner_add_single_left hne]
      set t := min j T₁ with ht
      have htT : t ≤ T₁ := min_le_right _ _
      by_cases hc : annulusCorner μ₁ μ₂ a x (0 + t) 0 μ₁ ≤ c
      · have e₂ : ((annulusCorner μ₁ μ₂ a x (0 + t) 0 - a) μ₂).toNat = 0 := by
          simp [annulusCorner_apply_right]
        have e₁ : ((annulusCorner μ₁ μ₂ a x (0 + t) 0 - a) μ₁).toNat = t := by
          simp [annulusCorner_apply_left hne]
        rw [hus _ hc, axialWord_rest_append_eq _ (by simp [annulusCorner_apply_right])
          (by simp [annulusCorner_apply_left hne]), hA _ _ _ rfl, e₂, e₁, List.replicate_zero,
          List.nil_append]
      · have e₂ : (annulusCorner μ₁ μ₂ a x (0 + t) 0 μ₂ - a μ₂).toNat = 0 := by
          rw [annulusCorner_apply_right]
          omega
        have e₃ : (b μ₁ - annulusCorner μ₁ μ₂ a x (0 + t) 0 μ₁).toNat = T₁ - t := by
          rw [annulusCorner_apply_left hne]
          omega
        have hR : List.replicate T₁ (μ₁, true) =
            List.replicate t (μ₁, true) ++ List.replicate (T₁ - t) (μ₁, true) := by
          rw [List.replicate_append_replicate]
          congr 1
          omega
        rw [hdt _ hc, hA _ _ _ rfl, e₂, e₃, List.replicate_zero, List.append_nil, hR,
          List.append_assoc, List.append_assoc, ← List.append_assoc (axialWord rest (x - a)),
          pathHolonomy_append]
        have h0 := pathHolonomy_replicate_append_replicate_not (e := (Pi.single · 1)) U
          (pathEnd (Pi.single · 1) a (axialWord rest (x - a) ++ List.replicate t (μ₁, true))) μ₁
          true (T₁ - t) []
        simp only [Bool.not_true, List.append_nil, pathHolonomy_nil] at h0
        rw [h0, mul_one]
    · -- the segment along `μ₂`, on the far face
      dsimp only [P]
      rw [List.take_replicate, pathEnd_append, pathEnd_append, pathEnd_axialWord_rest ho ho',
        pathEnd_replicate, pathEnd_replicate, annulusCorner_add_single_left hne,
        annulusCorner_add_single_right hne]
      set s := min j T₂ with hs
      have hsT : s ≤ T₂ := min_le_right _ _
      have hc : ¬annulusCorner μ₁ μ₂ a x (0 + T₁) (0 + s) μ₁ ≤ c := by
        rw [annulusCorner_apply_left hne]
        omega
      have e₂ : (annulusCorner μ₁ μ₂ a x (0 + T₁) (0 + s) μ₂ - a μ₂).toNat = s := by
        rw [annulusCorner_apply_right]
        omega
      have e₃ : (b μ₁ - annulusCorner μ₁ μ₂ a x (0 + T₁) (0 + s) μ₁).toNat = 0 := by
        rw [annulusCorner_apply_left hne]
        omega
      rw [hdt _ hc, hA _ _ _ rfl, e₂, e₃, List.replicate_zero, List.append_nil]
    · -- the segment back along `μ₁`
      dsimp only [P]
      rw [List.take_replicate, pathEnd_append, pathEnd_append, pathEnd_append,
        pathEnd_axialWord_rest ho ho', pathEnd_replicate, pathEnd_replicate,
        annulusCorner_add_single_left hne, annulusCorner_add_single_right hne,
        pathEnd_replicate_false, annulusCorner_sub_single_left hne]
      set t := min j T₃ with ht
      have htT : t ≤ T₃ := min_le_right _ _
      have hc : ¬annulusCorner μ₁ μ₂ a x (0 + T₁ - t) (0 + T₂) μ₁ ≤ c := by
        rw [annulusCorner_apply_left hne]
        omega
      have e₂ : (annulusCorner μ₁ μ₂ a x (0 + T₁ - t) (0 + T₂) μ₂ - a μ₂).toNat = T₂ := by
        rw [annulusCorner_apply_right]
        omega
      have e₃ : (b μ₁ - annulusCorner μ₁ μ₂ a x (0 + T₁ - t) (0 + T₂) μ₁).toNat = t := by
        rw [annulusCorner_apply_left hne]
        omega
      rw [hdt _ hc, hA _ _ _ rfl, e₂, e₃]

/-- **The frame of the contours is `1` on the tree** (CMP 122 (1989) 175, p. 196, the gauge fixing
`δ_{T₀}`): in the frame `x ↦ (transport along the contour of x)`, every step of every contour
carries `1`. -/
theorem stepTransport_gaugeTransform_annulusFrame {G : Type*} [Group G]
    (U : LatticeLink (ι → ℤ) ι → G) (ho : (rest ++ [μ₂, μ₁]).Nodup)
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) {a b x : ι → ℤ} {c : ℤ} (hac : a μ₁ ≤ c) (hcb : c < b μ₁)
    (hx : x ∈ integerBox a b) {k : ℕ} (hk : k < (annulusWord rest μ₁ μ₂ a b c x).length) :
    stepTransport (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (pathFrame (Pi.single · 1) a (annulusWord rest μ₁ μ₂ a b c) U) U)
        (pathEnd (Pi.single · 1) a ((annulusWord rest μ₁ μ₂ a b c x).take k))
        ((annulusWord rest μ₁ μ₂ a b c x)[k]) = 1 :=
  stepTransport_gaugeTransform_pathHolonomy_eq_one U a _
    (pathHolonomy_annulusWord_pathEnd_take U ho ho' hac hcb hx) hk

/-- **The contours stay in the difference**: the vertices of the contours of the sites of
`P₁ ∖ P₂` lie in `P₁ ∖ P₂`. Hence the frame gauge of the contours reads only the field on the links
of `P₁ ∖ P₂` (`gaugeTransform_pathFrame_congr_of_mem`): the gauge fixing is local in the shell. -/
theorem isFixedCompatible_annulusWord (ho : (rest ++ [μ₂, μ₁]).Nodup)
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) {a b a' b' : ι → ℤ} {c : ℤ} (h₁ : a μ₁ < a' μ₁)
    (h₂ : a μ₂ < a' μ₂) (h₃ : b' μ₁ < b μ₁) (hc₁ : a' μ₁ - 1 ≤ c) (hc₂ : c ≤ b' μ₁) :
    IsFixedCompatible (integerBox a b \ integerBox a' b') a (annulusWord rest μ₁ μ₂ a b c) :=
  fun _ hx ↦ pathEnd_take_annulusWord_mem ho ho' h₁ h₂ h₃ hc₁ hc₂ hx.1 hx.2

end Tree

/-! ### The external bonds -/

section External

/-- **The external bond of a hole** (CMP 122 (1989) 175, p. 196): the bond entering the corner `a′`
of the next parallelepiped `P₂ = [a′, b′]` along `μ₁`, which joins the tree of `P₁ ∖ P₂` to the
root of the tree of the next difference. For `P₁ = Λ`, the bond entering the corner of `Λ`. -/
def annulusExternalBond (μ₁ : ι) (a' : ι → ℤ) : LatticeLink (ι → ℤ) ι :=
  ⟨a' - Pi.single μ₁ 1, μ₁⟩

theorem annulusExternalBond_target (μ₁ : ι) (a' : ι → ℤ) :
    (annulusExternalBond μ₁ a').site + Pi.single (annulusExternalBond μ₁ a').dir 1 = a' := by
  simp [annulusExternalBond]

/-- **The external bond starts in `P₁ ∖ P₂`** when the hole lies inside `P₁` and strictly inside
along `μ₁` from below. -/
theorem annulusExternalBond_site_mem {μ₁ : ι} {a b a' b' : ι → ℤ} (hab' : a' ≤ b')
    (ha : a ≤ a') (hb : b' ≤ b) (h₁ : a μ₁ < a' μ₁) :
    (annulusExternalBond μ₁ a').site ∈ integerBox a b \ integerBox a' b' := by
  refine Set.mem_sdiff_of_mem (fun ν ↦ ?_) (fun hin ↦ ?_)
  · have h₁' : a ν ≤ a' ν := ha ν
    have h₂' : a' ν ≤ b' ν := hab' ν
    have h₃' : b' ν ≤ b ν := hb ν
    by_cases h : ν = μ₁
    · subst h
      simp only [annulusExternalBond, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp only [annulusExternalBond, Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]
      omega
  · have := (hin μ₁).1
    simp only [annulusExternalBond, Pi.sub_apply, Pi.single_eq_same] at this
    omega

end External

/-! ### The gauge-fixing tree of an island -/

section Island

variable [Fintype ι]

open Classical in
/-- The sites of `P₁ ∖ P₂`, `P₁ = [a, b]`, `P₂ = [a′, b′]`. -/
noncomputable def annulusSites (a b a' b' : ι → ℤ) : Finset (ι → ℤ) :=
  (Finset.Icc a b).filter fun x ↦ x ∉ integerBox a' b'

theorem mem_annulusSites {a b a' b' x : ι → ℤ} :
    x ∈ annulusSites a b a' b' ↔ x ∈ integerBox a b \ integerBox a' b' := by
  classical
  simp only [annulusSites, Finset.mem_filter, Finset.mem_Icc, Set.mem_sdiff]
  exact and_congr_left' ⟨fun h ν ↦ ⟨h.1 ν, h.2 ν⟩, fun h ↦ ⟨fun ν ↦ (h ν).1, fun ν ↦ (h ν).2⟩⟩

open Classical in
/-- **The links of the tree on `P₁ ∖ P₂`** (CMP 122 (1989) 175, p. 196): the links of the contours
of its sites from the corner `a`. -/
noncomputable def annulusTreeLinks (rest : List ι) (μ₁ μ₂ : ι) (a b a' b' : ι → ℤ) (c : ℤ) :
    Finset (LatticeLink (ι → ℤ) ι) :=
  (annulusSites a b a' b').biUnion fun x ↦
    (pathLinks (Pi.single · 1) a (annulusWord rest μ₁ μ₂ a b c x)).toFinset

/-- **The tree lies in `P₁ ∖ P₂`**: both end points of each of its links. -/
theorem mem_annulusTreeLinks {rest : List ι} {μ₁ μ₂ : ι} (ho : (rest ++ [μ₂, μ₁]).Nodup)
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) {a b a' b' : ι → ℤ} {c : ℤ} (h₁ : a μ₁ < a' μ₁)
    (h₂ : a μ₂ < a' μ₂) (h₃ : b' μ₁ < b μ₁) (hc₁ : a' μ₁ - 1 ≤ c) (hc₂ : c ≤ b' μ₁)
    {l : LatticeLink (ι → ℤ) ι} (hl : l ∈ annulusTreeLinks rest μ₁ μ₂ a b a' b' c) :
    l.site ∈ integerBox a b \ integerBox a' b' ∧
      l.site + Pi.single l.dir 1 ∈ integerBox a b \ integerBox a' b' := by
  classical
  obtain ⟨x, hx, hlx⟩ := Finset.mem_biUnion.1 hl
  rw [mem_annulusSites] at hx
  exact site_mem_of_mem_pathLinks _
    (pathEnd_take_annulusWord_mem ho ho' h₁ h₂ h₃ hc₁ hc₂ hx.1 hx.2) l (List.mem_toFinset.1 hlx)

open Classical in
/-- **A single-mesh model of the gauge-fixing tree `T₀`** (after CMP 122 (1989) 175, p. 196; a
model on one uniform mesh, NOT the source `T₀` on the mixed-scale bonds `B₀`, Codex RV4 §5.1) for
nested parallelepipeds `Λ = P 0 ⊇ P 1 ⊇ ⋯ ⊇ P m`, `P j = [lo j, hi j]`: the trees of the differences
`P j ∖ P (j + 1)`, `j < m`; the external bonds entering the corners of `P (j + 1)` for `j + 1 < m`
(no gauge is fixed in the last domain); and the bond entering the corner of `Λ`. -/
noncomputable def islandTreeLinks (rest : List ι) (μ₁ μ₂ : ι) (lo hi : ℕ → ι → ℤ) (c : ℕ → ℤ)
    (m : ℕ) : Finset (LatticeLink (ι → ℤ) ι) :=
  insert (annulusExternalBond μ₁ (lo 0)) ((Finset.range m).biUnion fun j ↦
    annulusTreeLinks rest μ₁ μ₂ (lo j) (hi j) (lo (j + 1)) (hi (j + 1)) (c j) ∪
      if j + 1 < m then {annulusExternalBond μ₁ (lo (j + 1))} else ∅)

open Classical in
/-- **The single-mesh model tree on the torus** `(ℤ/K)^ι`: the image of `islandTreeLinks` (a
model, NOT the source `T₀`; Codex RV4 §5.1). -/
noncomputable def islandTree (K : ℕ) (rest : List ι) (μ₁ μ₂ : ι) (lo hi : ℕ → ι → ℤ)
    (c : ℕ → ℤ) (m : ℕ) : Finset (LatticeLink (ι → ZMod K) ι) :=
  (islandTreeLinks rest μ₁ μ₂ lo hi c m).image fun l ↦ ⟨ZMod.torusCast K l.site, l.dir⟩

end Island

/-! ### Several holes: the printed family does not extend -/

namespace PocketCounterexample

/-- **The pocket site** `(20, 20, 20, 20)` of `P₁ = [0, 40]⁴`. -/
abbrev pocket : Fin 4 → ℤ := fun _ ↦ 20

/-- **The lower corners of the eight holes around the pocket**: along `+e_μ` (`s = true`) the
`μ`-range is `[26, 36]`, along `-e_μ` it is `[4, 14]`; the other ranges are `[18, 22]`. -/
def holeLo (i : Fin 4 × Bool) : Fin 4 → ℤ :=
  fun ν ↦ if ν = i.1 then (if i.2 then 26 else 4) else 18

/-- **The upper corners of the eight holes around the pocket.** -/
def holeHi (i : Fin 4 × Bool) : Fin 4 → ℤ :=
  fun ν ↦ if ν = i.1 then (if i.2 then 36 else 14) else 22

/-- **The holes are nonempty boxes inside `P₁ = [0, 40]⁴`, four layers from its boundary.** -/
theorem holes_strictly_inside :
    ∀ i ν, 4 ≤ holeLo i ν ∧ holeLo i ν ≤ holeHi i ν ∧ holeHi i ν + 4 ≤ 40 := by
  decide

/-- **The holes are separated**: two distinct holes are at sup distance at least `4`, so no
site of one touches a site of the other (the separation of the children of one parent in the
hull forest, `not_cellsTouch_of_mem_componentHull`). -/
theorem holes_separated : ∀ i i', i ≠ i' →
    ∃ ν, holeHi i ν + 4 ≤ holeLo i' ν ∨ holeHi i' ν + 4 ≤ holeLo i ν := by
  decide

/-- **The pocket lies in `P₁` and in no hole.** -/
theorem pocket_mem :
    pocket ∈ integerBox 0 (fun _ ↦ 40) \ ⋃ i, integerBox (holeLo i) (holeHi i) := by
  refine ⟨fun ν ↦ by simp [pocket], fun h ↦ ?_⟩
  obtain ⟨⟨μ, s⟩, hi⟩ := Set.mem_iUnion.1 h
  have := hi μ
  cases s <;> simp [holeLo, holeHi, pocket] at this

/-- **The printed contour family does not extend to several holes** (CMP 122 (1989) 175,
pp. 195–196, printed for one hole `P₂ ⊂ P₁`; Divergences m16-par, ruling 2): in `P₁ = [0, 40]⁴`
with the eight separated holes strictly inside around the pocket `(20, 20, 20, 20)`, for every
order of the directions, every choice of `μ₁ ≠ μ₂` and every threshold `c`, the contour of the
pocket passes through a hole. Its last segment runs along `μ₁` from a face of `P₁` to the pocket
(from `a_{μ₁}` if `x_{μ₁} ≤ c`, from `b_{μ₁}` otherwise), and both rays from the pocket along
`μ₁` meet a hole. -/
theorem not_exists_forall_pathEnd_take_annulusWord_not_mem :
    ¬ ∃ (rest : List (Fin 4)) (μ₁ μ₂ : Fin 4) (c : ℤ), (rest ++ [μ₂, μ₁]).Nodup ∧
      (∀ ν, ν ∈ rest ++ [μ₂, μ₁]) ∧
      ∀ x ∈ integerBox 0 (fun _ ↦ 40) \ ⋃ i, integerBox (holeLo i) (holeHi i),
        ∀ k ≤ (annulusWord rest μ₁ μ₂ 0 (fun _ ↦ 40) c x).length,
          pathEnd (Pi.single · 1) 0 ((annulusWord rest μ₁ μ₂ 0 (fun _ ↦ 40) c x).take k) ∉
            ⋃ i, integerBox (holeLo i) (holeHi i) := by
  rintro ⟨rest, μ₁, μ₂, c, ho, ho', hall⟩
  obtain ⟨-, hd, -⟩ := List.nodup_append.1 ho
  have hne : μ₁ ≠ μ₂ := fun h ↦ by simp [h] at hd
  -- a vertex `v` of a prefix `W` of the contour of the pocket lies in a hole
  suffices ∃ W W' : List (Fin 4 × Bool), annulusWord rest μ₁ μ₂ 0 (fun _ ↦ 40) c pocket = W ++ W' ∧
      pathEnd (Pi.single · 1) 0 W ∈ ⋃ i, integerBox (holeLo i) (holeHi i) by
    obtain ⟨W, W', hw, hv⟩ := this
    refine hall pocket pocket_mem W.length (by rw [hw, List.length_append]; omega) ?_
    rwa [hw, List.take_left]
  have hmem : ∀ (s : Bool) (s₁ : ℤ), (if s then 26 else 4) ≤ s₁ → s₁ ≤ (if s then 36 else 14) →
      annulusCorner μ₁ μ₂ 0 pocket s₁ 20 ∈ ⋃ i, integerBox (holeLo i) (holeHi i) :=
    fun s s₁ h₁ h₂ ↦ Set.mem_iUnion.2 ⟨(μ₁, s), fun ν ↦ by
      by_cases hν₁ : ν = μ₁
      · subst hν₁
        simp only [annulusCorner_apply_left hne, holeLo, holeHi, ↓reduceIte, Pi.zero_apply,
          zero_add]
        exact ⟨h₁, h₂⟩
      · by_cases hν₂ : ν = μ₂
        · subst hν₂
          simp [annulusCorner_apply_right, holeLo, holeHi, hν₁]
        · simp [annulusCorner_apply_of_ne hν₁ hν₂, holeLo, holeHi, hν₁, pocket]⟩
  by_cases hc : pocket μ₁ ≤ c
  · refine ⟨axialWord rest (pocket - 0) ++ List.replicate 20 (μ₂, true) ++
      List.replicate 10 (μ₁, true), List.replicate 10 (μ₁, true), ?_, ?_⟩
    · rw [annulusWord]
      simp only [hc, ↓reduceIte]
      rw [axialWord_rest_append_eq _ (by simp [pocket]) (by simp [pocket])]
      simp [pocket]
    · rw [pathEnd_append, pathEnd_append, pathEnd_axialWord_rest ho ho', pathEnd_replicate,
        pathEnd_replicate, annulusCorner_add_single_right hne, annulusCorner_add_single_left hne]
      exact hmem false _ (by norm_num) (by norm_num)
  · refine ⟨axialWord rest (pocket - 0) ++ List.replicate 40 (μ₁, true) ++
      List.replicate 20 (μ₂, true) ++ List.replicate 10 (μ₁, false),
      List.replicate 10 (μ₁, false), ?_, ?_⟩
    · rw [annulusWord]
      simp only [hc, ↓reduceIte]
      simp [pocket]
    · rw [pathEnd_append, pathEnd_append, pathEnd_append, pathEnd_axialWord_rest ho ho',
        pathEnd_replicate, pathEnd_replicate, pathEnd_replicate_false,
        annulusCorner_add_single_left hne, annulusCorner_add_single_right hne,
        annulusCorner_sub_single_left hne]
      exact hmem true _ (by norm_num) (by norm_num)

/-- **No contour family is consistent under independent enlargements of several holes** (Codex
rs44 finding 3, coordinator ruling 3). For one hole CMP 122 (1989) 175, p. 196, the tree of
`P₁ ∖ P₂′`, `P₂ ⊆ P₂′ ⊆ P₁`, is made of the contours of the tree of `P₁ ∖ P₂` whose endpoints lie
outside `P₂′`. For the eight holes around the pocket of `P₁ = [0, 40]⁴` no family `Γ` of words
from the corner `0` ending at the sites outside the holes has this property for the enlargements
of the holes to boxes four layers inside `P₁` and pairwise four apart: some such enlargement
keeps the pocket outside the holes while its contour has a vertex in an enlarged hole. The
enlargement moves one face of the hole facing the last vertex before the pocket five cells
towards the pocket. -/
theorem not_exists_forall_enlargement_pathEnd_take_not_mem :
    ¬ ∃ Γ : (Fin 4 → ℤ) → List (Fin 4 × Bool),
      (∀ x ∈ integerBox 0 (fun _ ↦ 40) \ ⋃ i, integerBox (holeLo i) (holeHi i),
        pathEnd (Pi.single · 1) 0 (Γ x) = x) ∧
      ∀ lo hi : Fin 4 × Bool → Fin 4 → ℤ,
        (∀ i ν, lo i ν ≤ holeLo i ν ∧ holeHi i ν ≤ hi i ν) →
        (∀ i ν, 4 ≤ lo i ν ∧ lo i ν ≤ hi i ν ∧ hi i ν + 4 ≤ 40) →
        (∀ i i', i ≠ i' → ∃ ν, hi i ν + 4 ≤ lo i' ν ∨ hi i' ν + 4 ≤ lo i ν) →
        ∀ x ∈ integerBox 0 (fun _ ↦ 40) \ ⋃ i, integerBox (lo i) (hi i),
          ∀ k ≤ (Γ x).length,
            pathEnd (Pi.single · 1) 0 ((Γ x).take k) ∉ ⋃ i, integerBox (lo i) (hi i) := by
  rintro ⟨Γ, hend, hcons⟩
  have hp := hend pocket pocket_mem
  have hne : Γ pocket ≠ [] := fun h ↦ by
    rw [h, pathEnd_nil] at hp
    exact absurd (congrFun hp 0) (by simp)
  obtain ⟨W, ⟨μ, s⟩, hW⟩ : ∃ W b, Γ pocket = W ++ [b] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have hk : W.length ≤ (Γ pocket).length := by
    rw [hW, List.length_append]
    omega
  rw [hW, pathEnd_append, pathEnd_cons, pathEnd_nil] at hp
  set v := pathEnd (Pi.single · 1) (0 : Fin 4 → ℤ) W with hv
  cases s
  · -- the last step is backward: `v = pocket + e_μ`; lower the hole along `+e_μ` to `21`
    have hv' : v = pocket + Pi.single μ 1 := by
      simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at hp
      exact sub_eq_iff_eq_add.1 hp
    refine hcons (fun i ν ↦ if i = (μ, true) ∧ ν = μ then 21 else holeLo i ν) holeHi
      (by fin_cases μ <;> decide) (by fin_cases μ <;> decide) (by fin_cases μ <;> decide)
      pocket ⟨fun ν ↦ by simp [pocket], ?_⟩ W.length hk ?_
    · simp only [Set.mem_iUnion, integerBox, Set.mem_ofPred_eq, not_exists]
      fin_cases μ <;> decide
    · rw [hW, List.take_left, ← hv, hv']
      simp only [Set.mem_iUnion, integerBox, Set.mem_ofPred_eq]
      fin_cases μ <;> decide
  · -- the last step is forward: `v = pocket - e_μ`; raise the hole along `-e_μ` to `19`
    have hv' : v = pocket - Pi.single μ 1 := by
      simp only [stepTarget, ↓reduceIte] at hp
      exact eq_sub_of_add_eq hp
    refine hcons holeLo (fun i ν ↦ if i = (μ, false) ∧ ν = μ then 19 else holeHi i ν)
      (by fin_cases μ <;> decide) (by fin_cases μ <;> decide) (by fin_cases μ <;> decide)
      pocket ⟨fun ν ↦ by simp [pocket], ?_⟩ W.length hk ?_
    · simp only [Set.mem_iUnion, integerBox, Set.mem_ofPred_eq, not_exists]
      fin_cases μ <;> decide
    · rw [hW, List.take_left, ← hv, hv']
      simp only [Set.mem_iUnion, integerBox, Set.mem_ofPred_eq]
      fin_cases μ <;> decide

end PocketCounterexample

end LatticeGauge
