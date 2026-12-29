/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ShellFilling
public import GibbsMeasure.Model.LatticeGauge.CorridorFilling

/-!
# The supported fillings of the envelope tree inside an envelope

Codex rs67 §1, (6.1); rs73 §§2–3.

**The root words of the shell tree are its contours** (`annulusWord_eq_rootWord_shellParent`).
For the shell parent of `[a, b]` (`SimpleGraph.shellParent`, threshold `c ≥ a_{μ₁}`) with the
directions in decreasing order `rest ++ [μ₂, μ₁]`, the root word of `x` is the contour
`annulusWord rest μ₁ μ₂ a b c x`, except on the face `x_{μ₂} = a_{μ₂}` beyond the threshold, where
the contour is the root word followed by the free backtrack `μ₁^n μ₁^{-n}`, `n = b_{μ₁} - x_{μ₁}`.

**The links of an envelope** (`exists_wordHomotopy_stem_shellParent_loop`,
`exists_wordHomotopy_envelopeParent_loop_of_mem`). In dimension four with `μ₁ = 0`, `μ₂ = 1` (the
alignment of rs67 §1), the fundamental loop of every link of `D_i ∖ H_i` in the envelope tree
contracts through at most `3 D²` exchanges, `D` a bound of the sides of `D_i`, every face with its
four corners in `D_i ∖ H_i`: the corridor stem and the entering bond cost no face
(`exists_wordHomotopy_stem_annulusWord_loop`), and the backtracks cost none
(`exists_wordHomotopy_of_append_invRev_append`).

**Scope.** rs67 reconstruction, with the changed preparation of Codex rs78: a reduction, NOT the
source statement of CMP 122 (1989) 355, p. 382 (B:779–787). Only the links of one envelope's own
shell; the links between the corridor and an envelope and the unselected corridor interfaces are
not covered here (rs67 §§4–6, §7; Divergences m16-par, RS44-FILLING).
-/

@[expose] public section

open SimpleGraph

namespace LatticeGauge

variable {ι : Type*} [LinearOrder ι]

/-! ### The root words of the shell tree -/

section ShellRootWord

variable {rest : List ι} {μ₁ μ₂ : ι}

/-- **The shell directions**: if `rest ++ [μ₂, μ₁]` lists every direction in decreasing order,
then `μ₁ < μ₂`, `μ₁` is the least direction, `μ₂` the least other one, and neither is in `rest`. -/
theorem forall_le_and_notMem_of_pairwise_append_pair (ho : (rest ++ [μ₂, μ₁]).Pairwise (· > ·))
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) :
    μ₁ < μ₂ ∧ (∀ ν, μ₁ ≤ ν) ∧ (∀ ν, ν ≠ μ₁ → μ₂ ≤ ν) ∧ μ₁ ∉ rest ∧ μ₂ ∉ rest := by
  rw [List.pairwise_append] at ho
  obtain ⟨-, h₂₁, hr⟩ := ho
  have h12 : μ₁ < μ₂ := by
    have := List.pairwise_pair.1 h₂₁
    exact this
  have hr' : ∀ ν ∈ rest, μ₂ < ν ∧ μ₁ < ν := fun ν hν ↦
    ⟨hr ν hν μ₂ (by simp), hr ν hν μ₁ (by simp)⟩
  have hmem : ∀ ν, ν ∈ rest ∨ ν = μ₂ ∨ ν = μ₁ := fun ν ↦ by simpa using ho' ν
  refine ⟨h12, fun ν ↦ ?_, fun ν hν ↦ ?_, fun h ↦ lt_irrefl _ (hr' μ₁ h).2,
    fun h ↦ lt_irrefl _ (hr' μ₂ h).1⟩
  · rcases hmem ν with h | rfl | rfl
    · exact (hr' ν h).2.le
    · exact h12.le
    · exact le_rfl
  · rcases hmem ν with h | rfl | rfl
    · exact (hr' ν h).1.le
    · exact le_rfl
    · exact absurd rfl hν

omit [LinearOrder ι] in
/-- A side of a box is at most the sum of its sides. -/
theorem sub_le_sum_toNat_sub [Fintype ι] (a b : ι → ℤ) (ν : ι) :
    b ν - a ν ≤ ((∑ ν, (b ν - a ν).toNat : ℕ) : ℤ) :=
  (Int.self_le_toNat _).trans (Nat.cast_le.2 (Finset.single_le_sum
    (f := fun ν ↦ (b ν - a ν).toNat) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ν)))

variable [Fintype ι] {a b : ι → ℤ} {c : ℤ}

/-- **The root word of the shell tree off the detour** (rs67 §1): up to the threshold
(`x_{μ₁} ≤ c`) or on the face `x_{μ₂} = a_{μ₂}`, the shell parent is the axial step towards `a`, and
the root word is the axial word of `x - a` in the order `rest ++ [μ₂, μ₁]`. -/
theorem rootWord_shellParent_of_le_or_eq (ho : (rest ++ [μ₂, μ₁]).Pairwise (· > ·))
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) (hc : a μ₁ ≤ c) {x : ι → ℤ} (hx : x ∈ Set.Icc a b)
    (hax : x μ₁ ≤ c ∨ x μ₂ = a μ₂) :
    rootWord a (shellParent μ₁ μ₂ a b c) x = axialWord (rest ++ [μ₂, μ₁]) (x - a) := by
  obtain ⟨h₁₂, hmin₁, hmin₂, -, -⟩ := forall_le_and_notMem_of_pairwise_append_pair ho ho'
  obtain ⟨rk, -, -, hstep, hroot⟩ :=
    shellParent_spec (μ₂ := μ₂) h₁₂.ne (sub_le_sum_toNat_sub a b) hc
  have hsub : ∀ (y : ι → ℤ) (μ ν : ι),
      (y - Pi.single μ 1 : ι → ℤ) ν = if ν = μ then y ν - 1 else y ν :=
    fun y μ ν ↦ by by_cases h : ν = μ <;> simp [h]
  suffices key : ∀ m : ℕ, ∀ x ∈ Set.Icc a b, (x μ₁ ≤ c ∨ x μ₂ = a μ₂) →
      ∑ ν, (x ν - a ν).toNat = m →
      rootWord a (shellParent μ₁ μ₂ a b c) x = axialWord (rest ++ [μ₂, μ₁]) (x - a) from
    key _ x hx hax rfl
  intro m
  induction m with
  | zero =>
    intro x hx _ hm
    have hxa : x = a := funext fun ν ↦ by
      have h1 := Finset.sum_eq_zero_iff.1 hm ν (Finset.mem_univ _)
      have h2 : a ν ≤ x ν := hx.1 ν
      omega
    subst hxa
    rw [rootWord_self, sub_self, axialWord_zero]
  | succ m ih =>
    intro x hx hax hm
    have hxa : x ≠ a := by
      rintro rfl
      simp at hm
    obtain ⟨μ, hμ, hmin, heq⟩ := axialStep_eq_update hxa
    have hupd : Function.update x μ (x μ - 1) = x - Pi.single μ 1 := by
      funext ν
      rw [hsub]
      by_cases h : ν = μ
      · subst h; simp
      · simp [h]
    have hPx : shellParent μ₁ μ₂ a b c x = x - Pi.single μ 1 := by
      unfold shellParent
      split_ifs with h0 h1 h2 h3 h4
      · exact absurd h0 hxa
      · exact absurd h1 fun ⟨h, h'⟩ ↦ by rcases hax with h'' | h'' <;> omega
      · exact absurd h1 fun ⟨h, h'⟩ ↦ by rcases hax with h'' | h'' <;> omega
      · obtain rfl : μ = μ₁ := le_antisymm (hmin μ₁ h3.ne') (hmin₁ μ)
        exact hupd
      · have hx₁ : x μ₁ = a μ₁ := le_antisymm (not_lt.1 h3) (hx.1 μ₁)
        have hμ₁ : μ ≠ μ₁ := fun h ↦ hμ (by rw [h]; exact hx₁)
        obtain rfl : μ = μ₂ := le_antisymm (hmin μ₂ h4.ne') (hmin₂ μ hμ₁)
        exact hupd
      · rw [heq, ite_eq_right (not_lt.2 (hx.1 μ))]
        exact hupd
    obtain ⟨hPI, hadj, -, -⟩ := hstep x hx hxa
    rw [hPx] at hPI hadj
    obtain ⟨-, -, p, hp, -, hget, -⟩ := hroot x hx
    have hax' : (x - Pi.single μ 1 : ι → ℤ) μ₁ ≤ c ∨ (x - Pi.single μ 1 : ι → ℤ) μ₂ = a μ₂ := by
      rw [hsub, hsub]
      rcases hax with h | h
      · left
        split_ifs <;> omega
      · right
        have hμ₂ : ¬μ₂ = μ := fun h' ↦ hμ (by rw [← h']; exact h)
        rw [ite_eq_right hμ₂]
        exact h
    have hm' : ∑ ν, ((x - Pi.single μ 1 : ι → ℤ) ν - a ν).toNat = m := by
      have := sum_toNat_sub_add_one_of_adj_of_le hadj
        (sub_le_self x (Pi.single_nonneg.2 zero_le_one)) hPI.1
      omega
    have hs : stepTarget (Pi.single · 1) x (μ, false) = shellParent μ₁ μ₂ a b c x := by
      rw [hPx]
      rfl
    rw [rootWord_eq_append hxa hp hget hs, hPx, ih _ hPI hax' hm',
      show x - Pi.single μ 1 - a = (x - a) - Pi.single μ 1 by abel]
    exact axialWord_sub_single_append ho ho' (sub_nonneg.2 hx.1) (sub_ne_zero.2 hμ)
      fun ν hν ↦ hmin ν (sub_ne_zero.1 hν)

/-- **The root word on the far face** beyond the threshold (`c < x_{μ₁} = b_{μ₁}`): the axial word
of `x - a` along `rest`, then `μ₁^{b_{μ₁} - a_{μ₁}}` and `μ₂^{x_{μ₂} - a_{μ₂}}`. -/
theorem rootWord_shellParent_of_farFace (ho : (rest ++ [μ₂, μ₁]).Pairwise (· > ·))
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) (hc : a μ₁ ≤ c) (hcb : c < b μ₁) {x : ι → ℤ}
    (hx : x ∈ Set.Icc a b) (hxb : x μ₁ = b μ₁) :
    rootWord a (shellParent μ₁ μ₂ a b c) x = axialWord rest (x - a) ++
      List.replicate (b μ₁ - a μ₁).toNat (μ₁, true) ++
        List.replicate (x μ₂ - a μ₂).toNat (μ₂, true) := by
  obtain ⟨h₁₂, -, -, -, h₂r⟩ := forall_le_and_notMem_of_pairwise_append_pair ho ho'
  obtain ⟨rk, -, -, hstep, hroot⟩ :=
    shellParent_spec (μ₂ := μ₂) h₁₂.ne (sub_le_sum_toNat_sub a b) hc
  suffices key : ∀ n : ℕ, ∀ x ∈ Set.Icc a b, x μ₁ = b μ₁ → (x μ₂ - a μ₂).toNat = n →
      rootWord a (shellParent μ₁ μ₂ a b c) x = axialWord rest (x - a) ++
        List.replicate (b μ₁ - a μ₁).toNat (μ₁, true) ++ List.replicate n (μ₂, true) from
    key _ x hx hxb rfl
  intro n
  induction n with
  | zero =>
    intro x hx hxb hn
    have h1 : a μ₁ ≤ x μ₁ := hx.1 μ₁
    have h2 : a μ₂ ≤ x μ₂ := hx.1 μ₂
    have h₂ : x μ₂ = a μ₂ := by omega
    rw [rootWord_shellParent_of_le_or_eq ho ho' hc hx (Or.inr h₂), axialWord_append]
    have e₁ : (x μ₁ - a μ₁).natAbs = (b μ₁ - a μ₁).toNat := by omega
    simp [axialWord, h₂, e₁, h1]
  | succ n ih =>
    intro x hx hxb hn
    have h₂ : a μ₂ < x μ₂ := by omega
    have hxa : x ≠ a := fun h ↦ by rw [h] at h₂; exact lt_irrefl _ h₂
    have hPx : shellParent μ₁ μ₂ a b c x = x - Pi.single μ₂ 1 := by
      rw [shellParent, ite_eq_right hxa, ite_eq_left ⟨h₂, by omega⟩,
        ite_eq_right (by omega : ¬x μ₁ < b μ₁)]
      funext ν
      by_cases h : ν = μ₂
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    obtain ⟨hPI, hadj, -, -⟩ := hstep x hx hxa
    rw [hPx] at hPI hadj
    obtain ⟨-, -, p, hp, -, hget, -⟩ := hroot x hx
    have hs : stepTarget (Pi.single · 1) x (μ₂, false) = shellParent μ₁ μ₂ a b c x := by
      rw [hPx]
      rfl
    have h1 : (x - Pi.single μ₂ 1 : ι → ℤ) μ₁ = b μ₁ := by simp [Pi.single_eq_of_ne h₁₂.ne, hxb]
    have h2 : ((x - Pi.single μ₂ 1 : ι → ℤ) μ₂ - a μ₂).toNat = n := by
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega
    have hw : axialWord rest (x - Pi.single μ₂ 1 - a) = axialWord rest (x - a) :=
      axialWord_congr fun ν hν ↦ by
        have : ν ≠ μ₂ := fun h ↦ h₂r (h ▸ hν)
        simp [Pi.single_eq_of_ne this]
    rw [rootWord_eq_append hxa hp hget hs, hPx, ih _ hPI h1 h2, hw, List.replicate_succ']
    simp

/-- **The root word beyond the threshold** off the face `x_{μ₂} = a_{μ₂}`
(`a_{μ₂} < x_{μ₂}`, `c < x_{μ₁}`): the contour through the far face,
`rest`-axial word, `μ₁^{b_{μ₁} - a_{μ₁}} μ₂^{x_{μ₂} - a_{μ₂}} μ₁^{-(b_{μ₁} - x_{μ₁})}`. -/
theorem rootWord_shellParent_of_lt_of_lt (ho : (rest ++ [μ₂, μ₁]).Pairwise (· > ·))
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) (hc : a μ₁ ≤ c) {x : ι → ℤ} (hx : x ∈ Set.Icc a b)
    (h₂ : a μ₂ < x μ₂) (h₁ : c < x μ₁) :
    rootWord a (shellParent μ₁ μ₂ a b c) x = axialWord rest (x - a) ++
      List.replicate (b μ₁ - a μ₁).toNat (μ₁, true) ++
        List.replicate (x μ₂ - a μ₂).toNat (μ₂, true) ++
          List.replicate (b μ₁ - x μ₁).toNat (μ₁, false) := by
  obtain ⟨h₁₂, -, -, h₁r, -⟩ := forall_le_and_notMem_of_pairwise_append_pair ho ho'
  obtain ⟨rk, -, -, hstep, hroot⟩ :=
    shellParent_spec (μ₂ := μ₂) h₁₂.ne (sub_le_sum_toNat_sub a b) hc
  suffices key : ∀ n : ℕ, ∀ x ∈ Set.Icc a b, a μ₂ < x μ₂ → c < x μ₁ →
      (b μ₁ - x μ₁).toNat = n →
      rootWord a (shellParent μ₁ μ₂ a b c) x = axialWord rest (x - a) ++
        List.replicate (b μ₁ - a μ₁).toNat (μ₁, true) ++
          List.replicate (x μ₂ - a μ₂).toNat (μ₂, true) ++ List.replicate n (μ₁, false) from
    key _ x hx h₂ h₁ rfl
  intro n
  induction n with
  | zero =>
    intro x hx h₂ h₁ hn
    have hxb' : x μ₁ ≤ b μ₁ := hx.2 μ₁
    have hxb : x μ₁ = b μ₁ := by omega
    rw [rootWord_shellParent_of_farFace ho ho' hc (by omega) hx hxb, List.replicate_zero,
      List.append_nil]
  | succ n ih =>
    intro x hx h₂ h₁ hn
    have hxb : x μ₁ < b μ₁ := by omega
    have hxa : x ≠ a := fun h ↦ by rw [h] at h₂; exact lt_irrefl _ h₂
    have hPx : shellParent μ₁ μ₂ a b c x = x + Pi.single μ₁ 1 := by
      rw [shellParent, ite_eq_right hxa, ite_eq_left ⟨h₂, h₁⟩, ite_eq_left hxb]
      funext ν
      by_cases h : ν = μ₁
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    obtain ⟨hPI, hadj, -, -⟩ := hstep x hx hxa
    rw [hPx] at hPI hadj
    obtain ⟨-, -, p, hp, -, hget, -⟩ := hroot x hx
    have hs : stepTarget (Pi.single · 1) x (μ₁, true) = shellParent μ₁ μ₂ a b c x := by
      rw [hPx]
      rfl
    have e₂ : (x + Pi.single μ₁ 1 : ι → ℤ) μ₂ = x μ₂ := by simp [Pi.single_eq_of_ne h₁₂.ne']
    have e₁ : (x + Pi.single μ₁ 1 : ι → ℤ) μ₁ = x μ₁ + 1 := by simp
    have hw : axialWord rest (x + Pi.single μ₁ 1 - a) = axialWord rest (x - a) :=
      axialWord_congr fun ν hν ↦ by
        have : ν ≠ μ₁ := fun h ↦ h₁r (h ▸ hν)
        simp [Pi.single_eq_of_ne this]
    rw [rootWord_eq_append hxa hp hget hs, hPx,
      ih _ hPI (by rw [e₂]; exact h₂) (by rw [e₁]; omega) (by rw [e₁]; omega), hw, e₂,
      List.replicate_succ']
    simp

/-- **The root words of the shell tree are its contours** (Codex rs67 §1, rs73 (2.1)): for the
shell parent of `[a, b]` with threshold `c ≥ a_{μ₁}`, when `rest ++ [μ₂, μ₁]` lists every
direction in decreasing order, the contour `annulusWord rest μ₁ μ₂ a b c x` of a site `x` of
`[a, b]` is its root word followed by the free backtrack `μ₁^n μ₁^{-n}`, where
`n = b_{μ₁} - x_{μ₁}` on the face `x_{μ₂} = a_{μ₂}` beyond the threshold and `n = 0` elsewhere. -/
theorem annulusWord_eq_rootWord_shellParent (ho : (rest ++ [μ₂, μ₁]).Pairwise (· > ·))
    (ho' : ∀ ν, ν ∈ rest ++ [μ₂, μ₁]) (hc : a μ₁ ≤ c) {x : ι → ℤ} (hx : x ∈ Set.Icc a b) :
    annulusWord rest μ₁ μ₂ a b c x = rootWord a (shellParent μ₁ μ₂ a b c) x ++
      List.replicate (if x μ₂ = a μ₂ ∧ c < x μ₁ then (b μ₁ - x μ₁).toNat else 0) (μ₁, true) ++
        FreeGroup.invRev (List.replicate
          (if x μ₂ = a μ₂ ∧ c < x μ₁ then (b μ₁ - x μ₁).toNat else 0) (μ₁, true)) := by
  rw [invRev_replicate]
  by_cases h₁ : x μ₁ ≤ c
  · have hk : ¬(x μ₂ = a μ₂ ∧ c < x μ₁) := fun h ↦ absurd h.2 (not_lt.2 h₁)
    rw [annulusWord, ite_eq_left h₁, ite_eq_right hk,
      rootWord_shellParent_of_le_or_eq ho ho' hc hx (Or.inl h₁)]
    simp
  · rw [annulusWord, ite_eq_right h₁]
    by_cases h₂ : x μ₂ = a μ₂
    · rw [ite_eq_left ⟨h₂, not_le.1 h₁⟩,
        rootWord_shellParent_of_le_or_eq ho ho' hc hx (Or.inr h₂), axialWord_append]
      have h1 : a μ₁ ≤ x μ₁ := hx.1 μ₁
      have h2 : x μ₁ ≤ b μ₁ := hx.2 μ₁
      have e : (b μ₁ - a μ₁).toNat = (x μ₁ - a μ₁).toNat + (b μ₁ - x μ₁).toNat := by omega
      have e₁ : (x μ₁ - a μ₁).natAbs = (x μ₁ - a μ₁).toNat := by omega
      rw [e]
      simp [axialWord, h₂, e₁, h1]
    · rw [ite_eq_right fun h ↦ h₂ h.1, rootWord_shellParent_of_lt_of_lt ho ho' hc hx
        (lt_of_le_of_ne (hx.1 μ₂) (Ne.symm h₂)) (not_le.1 h₁)]
      simp

end ShellRootWord

/-! ### The links of an envelope -/

/-- **The links of the shell tree** (Codex rs67 §1, (6.1); rs73 §§2–3): in the four-dimensional
box `E = [a, b]` with a nonempty hole `H = [a′, b′]` strictly inside it (`a < a′ ≤ b′ < b`), for
the shell parent `SimpleGraph.shellParent 0 1 a b c` with threshold `a′₀ - 1 ≤ c ≤ b′₀`, after a
stem `A` from a root `r` to `a`, the fundamental loop of every link `⟨x, μ⟩` of `E ∖ H` contracts
through at most `3 D²` exchanges, `D` a bound of the sides, every face having its four corners in
`E ∖ H`. The root words are the contours of `exists_wordHomotopy_stem_annulusWord_loop` up to free
backtracks (`annulusWord_eq_rootWord_shellParent`), which cost no face. ACTUAL NESTED BOXES only:
a reduction, NOT the source statement (as `exists_wordHomotopy_annulusWord_loop`). -/
theorem exists_wordHomotopy_stem_shellParent_loop {a b a' b' : Fin 4 → ℤ} {c : ℤ}
    (ha : ∀ i, a i < a' i) (hab : ∀ i, a' i ≤ b' i) (hb : ∀ i, b' i < b i)
    (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0) {D : ℕ} (hD : ∀ i, b i - a i ≤ D)
    {x : Fin 4 → ℤ} {μ : Fin 4} (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single μ 1 ∈ integerBox a b \ integerBox a' b') {r : Fin 4 → ℤ}
    {A : List (Fin 4 × Bool)} (hA : pathEnd (Pi.single · 1) r A = a) :
    ∃ H : WordHomotopy ((A ++ rootWord a (shellParent 0 1 a b c) x) ++ (μ, true) ::
        FreeGroup.invRev (A ++ rootWord a (shellParent 0 1 a b c) (x + Pi.single μ 1))) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) r,
        f.1.site ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox a b \ integerBox a' b' ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox a b \ integerBox a' b' := by
  have hc : a 0 ≤ c := by have := ha 0; omega
  have ho : ([3, 2] ++ [1, 0] : List (Fin 4)).Pairwise (· > ·) := by decide
  have ho' : ∀ ν : Fin 4, ν ∈ ([3, 2] ++ [1, 0] : List (Fin 4)) := by decide
  have hxI : x ∈ Set.Icc a b := by rw [← integerBox_eq_Icc]; exact hx.1
  have hzI : x + Pi.single μ 1 ∈ Set.Icc a b := by rw [← integerBox_eq_Icc]; exact hz.1
  obtain ⟨Qx, ex⟩ : ∃ Q, annulusWord [3, 2] 0 1 a b c x =
      rootWord a (shellParent 0 1 a b c) x ++ Q ++ FreeGroup.invRev Q :=
    ⟨_, annulusWord_eq_rootWord_shellParent ho ho' hc hxI⟩
  obtain ⟨Qz, ez⟩ : ∃ Q, annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1) =
      rootWord a (shellParent 0 1 a b c) (x + Pi.single μ 1) ++ Q ++ FreeGroup.invRev Q :=
    ⟨_, annulusWord_eq_rootWord_shellParent ho ho' hc hzI⟩
  have key := exists_wordHomotopy_stem_annulusWord_loop ha hab hb hc₁ hc₂ hD hx hz hA
  rw [ex, ez] at key
  generalize rootWord a (shellParent 0 1 a b c) x = Γx at key ⊢
  generalize rootWord a (shellParent 0 1 a b c) (x + Pi.single μ 1) = Γz at key ⊢
  rw [FreeGroup.invRev_append]
  refine exists_wordHomotopy_of_append_invRev_append _ r (A ++ Γx) Qx _ _ ?_
  rw [show A ++ Γx ++ Qx ++ FreeGroup.invRev Qx ++
      (μ, true) :: (FreeGroup.invRev Γz ++ FreeGroup.invRev A) =
      (A ++ Γx ++ Qx ++ FreeGroup.invRev Qx ++ [(μ, true)]) ++
        (FreeGroup.invRev Γz ++ FreeGroup.invRev A) by simp]
  refine exists_wordHomotopy_of_append_invRev_append _ r _ Qz _ _ ?_
  rw [show (A ++ (Γx ++ Qx ++ FreeGroup.invRev Qx)) ++
      (μ, true) :: FreeGroup.invRev (A ++ (Γz ++ Qz ++ FreeGroup.invRev Qz)) =
      (A ++ Γx ++ Qx ++ FreeGroup.invRev Qx ++ [(μ, true)]) ++ Qz ++ FreeGroup.invRev Qz ++
        (FreeGroup.invRev Γz ++ FreeGroup.invRev A) by
    simp [FreeGroup.invRev_append, FreeGroup.invRev_invRev]] at key
  exact key

/-- **The links of an envelope in the envelope tree** (Codex rs67 (6.1), rs66 §4; rs73 §§2–3):
for the envelope parent `SimpleGraph.envelopeParent 0 1 a b lo hi hi'` of a four-dimensional box
`[a, b]` with separated envelopes `D_j = [lo j, hi j]` and nonempty holes
`H_j = [lo' j, hi' j] ⊆ [lo j + 1, hi j - 1]`, the fundamental loop of every link `⟨x, μ⟩` of
`D_i ∖ H_i` contracts through at most `3 D²` exchanges, `D` a bound of the sides of `D_i`, every
face having its four corners in `D_i ∖ H_i`. The root words are the corridor word of
`lo i - e₀`, the entering bond and the shell words (`rootWord_envelopeParent_of_mem`); the
corridor stem costs no face (`exists_wordHomotopy_stem_shellParent_loop`).

rs67 reconstruction, with the changed preparation of Codex rs78: a reduction, NOT the source
statement of CMP 122 (1989) 355, p. 382 (B:779–787); the links between the corridor and an envelope
are not covered here (rs67 §§6.2–6.3; Divergences m16-par, RS44-FILLING). -/
theorem exists_wordHomotopy_envelopeParent_loop_of_mem {κ : Type*} [Fintype κ]
    {a b : Fin 4 → ℤ} {lo hi lo' hi' : κ → Fin 4 → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (hne' : ∀ i, lo' i ≤ hi' i)
    (hH : ∀ i, Set.Icc (lo' i) (hi' i) ⊆ Set.Icc (lo i + 1) (hi i - 1)) {i : κ} {D : ℕ}
    (hD : ∀ ν, hi i ν - lo i ν ≤ D) {x : Fin 4 → ℤ} {μ : Fin 4}
    (hx : x ∈ Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i))
    (hz : x + Pi.single μ 1 ∈ Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i)) :
    ∃ H : WordHomotopy (rootWord a (envelopeParent 0 1 a b lo hi hi') x ++ (μ, true) ::
        FreeGroup.invRev (rootWord a (envelopeParent 0 1 a b lo hi hi') (x + Pi.single μ 1))) [],
      H.area ≤ 3 * D ^ 2 ∧ ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i) ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i) ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i) ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i) := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  rw [rootWord_envelopeParent_of_mem h01 (sub_le_sum_toNat_sub a b) hne hP hsep hne' hH hx.1 hx.2,
    rootWord_envelopeParent_of_mem h01 (sub_le_sum_toNat_sub a b) hne hP hsep hne' hH hz.1 hz.2]
  have hsub := (Set.Icc_subset_Icc_iff (hne' i)).1 (hH i)
  have hs : ∀ ν, lo i ν + 1 ≤ lo' i ν ∧ hi' i ν ≤ hi i ν - 1 := fun ν ↦ by
    have h1 := hsub.1 ν
    have h2 := hsub.2 ν
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨-, hpath⟩ := corridorParent_spec hne hP hsep
  obtain ⟨p, hp, -, hget, -, -⟩ := hpath _ (sub_single_mem_Icc_diff_iUnion hne hP hsep i 0)
  have hA : pathEnd (Pi.single · 1) a (rootWord a (corridorParent a b lo hi)
      (lo i - Pi.single 0 1) ++ [((0 : Fin 4), true)]) = lo i := by
    rw [pathEnd_append, pathEnd_rootWord hp hget]
    simp [stepTarget]
  have key := exists_wordHomotopy_stem_shellParent_loop (a := lo i) (b := hi i) (a' := lo' i)
    (b' := hi' i) (c := hi' i 0) (fun ν ↦ by have := hs ν; omega) (fun ν ↦ hne' i ν)
    (fun ν ↦ by have := hs ν; omega) (by have : lo' i 0 ≤ hi' i 0 := hne' i 0; omega) le_rfl hD
    (by rw [integerBox_eq_Icc, integerBox_eq_Icc]; exact hx)
    (by rw [integerBox_eq_Icc, integerBox_eq_Icc]; exact hz) hA
  rw [integerBox_eq_Icc, integerBox_eq_Icc] at key
  exact key

end LatticeGauge
