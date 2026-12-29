/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanNondegenerate
public import GibbsMeasure.Model.LatticeGauge.LargeField.InterfaceExtension
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.WordHomotopy
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningConstants

/-!
# The Lie-mean predicate at the source's threshold `ω_M = 1/(200 L²)`

`YM3/YM3_main.tex` @5d883a6, Lemma I-3-37 (L990–1062) at `ω_M = 1/(200L²)` (I-3-34, L975–977):
"Two contour paths from `y` to `x` have rearranged step sequences of common length
`r ≤ 3(L-1)/2`. … Thus I-3-7 gives `|U(Γ')U(Γ)^{-1} - 1| ≤ (1 + ω)^{9L²/8} - 1 < 1/160`"
(I-3-38), and the loop `P_x` of (I-3-42). The carrier's window for the Lie-mean predicate
(`isLieMeanThreshold_of_lt`, `(2(d+1)L)² √n ω < 1/(200 n)`) is `181×` too small at `d = 3`,
`n = 2`: its contour bound is the box bound `(2dL)² δ` of one block, not the area of the
rearrangement, and it reads the plaquettes through `δ = √n ω`. Here:

* `exists_wordHomotopy_axialWord`: two axial words with the same offset `m` (`|m ν| ≤ M`) are
  homotopic through at most `C(k, 2) M²` exchanges (`k` the number of directions), each face in
  the box spanned by `0` and `m` (the rearrangement of the step blocks, `commuteReplicate`);
* `exists_wordHomotopy_axialWord_append_replicate`: an axial word whose last block is along `μ`
  commutes with `L` steps along `μ` through at most `L k M` exchanges, the faces in the box
  extended by `L` along `μ` (the loop (I-3-42) of the symmetrised average);
* `Matrix.star_sub_one_mul_sub_one_fin_two`, `Matrix.norm_sub_one_eq_sqrt_fin_two`: for
  `g ∈ SU(2)`, `(g - 1)⋆(g - 1) = (2 - tr g) • 1`, so the normalised Hilbert–Schmidt norm of
  `g - 1` is its operator norm — [CA]'s `S_c(ω)` (`doubleBlockSmallSet`) is YM3's (operator
  norm, L824) for `SU(2)`; `isPlaquetteBoundOver_of_mem_doubleBlockSmallSet_fin_two` (`δ = ω`);
* `norm_pathHolonomy_sub_le_of_contourFamily_area`: on `S_c(ω)` two contour variables of one
  block differ by at most `C(d, 2) (L/2)² δ` (I-3-38 by the area);
  `exists_contour_norm_blockLoop_sub_one_le`: the loop (I-3-42) along the contour ending along
  `μ` is within `L (d - 1) (L/2) δ` of `1`;
* `isLieMeanThreshold_fin_two_of_le_meanThreshold`, `isLieMeanThreshold_meanThreshold_fin_two`:
  **Lemma I-3-37 at `ω_M`** for `SU(2)`, `d ≤ 3` — every `0 < ω ≤ ω_M` satisfies
  `IsLieMeanThreshold ι (Fin 2) L ω` (diameter `≤ 3/800 < 1/200`, loop on the means within
  `7/200 < 1/24` of `1`), the witness that `lieMeanExtendedBlockAverageMap_gaugeTransform`
  (I-3-56) needs at the source's threshold.

For `SU(n)`, `n ≥ 3`, at `ω_M` the area gives the diameter `3√n/800`, outside the window
`1/(100n)` of `Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt`; the source's
Proposition I-3-28 needs only `d(V) ≤ 1/40` (its contraction, `SeriesMean`), so that extension is
owed there, not here (YM3 is `SU(2)` in `d = 3`).
-/

@[expose] public section

open Finset NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

section Homotopy

variable {ι : Type*} [LinearOrder ι]

/-- The end of `j` steps `(μ, b)` on `ℤ^ι`. -/
theorem pathEnd_replicate_int (x : ι → ℤ) (j : ℕ) (μ : ι) (b : Bool) :
    pathEnd (Pi.single · 1) x (List.replicate j (μ, b)) =
      x + Pi.single μ (if b then (j : ℤ) else -(j : ℤ)) := by
  rw [pathEnd_eq_add_sum, List.map_replicate, List.sum_replicate]
  congr 1
  funext ν
  by_cases hν : ν = μ
  · subst hν
    cases b <;> simp
  · cases b <;> simp [Pi.single_eq_of_ne hν]

/-- **Two axial words with the same offset are homotopic through the area of the rearrangement**
(YM3 L1021–1027, the contour paths of I-3-37 have rearranged step sequences): for duplicate-free
orderings `o₁`, `o₂` of the same directions and an offset `m` with `|m ν| ≤ M`, a word homotopy from
`axialWord o₁ m` to `axialWord o₂ m` with at most `C(#o₂, 2) M²` exchanges, every face from `x`
with its four corners in the box between `x` and `x + m`. The blocks of `o₂` are moved to the
front one at a time (`WordHomotopy.commuteReplicate`). -/
theorem exists_wordHomotopy_axialWord {M : ℕ} : ∀ (o₂ o₁ : List ι) (m x : ι → ℤ),
    o₁.Nodup → o₂.Nodup → (∀ μ, μ ∈ o₁ ↔ μ ∈ o₂) → (∀ ν, (m ν).natAbs ≤ M) →
    ∃ H : WordHomotopy (axialWord o₁ m) (axialWord o₂ m),
      H.area ≤ o₂.length.choose 2 * M ^ 2 ∧
      ∀ f ∈ H.faces (Pi.single · 1) x,
        f.1.site ∈ integerBox (x + fun ν ↦ min 0 (m ν)) (x + fun ν ↦ max 0 (m ν)) ∧
        f.1.site + Pi.single f.1.dir1 1 ∈
          integerBox (x + fun ν ↦ min 0 (m ν)) (x + fun ν ↦ max 0 (m ν)) ∧
        f.1.site + Pi.single f.1.dir2 1 ∈
          integerBox (x + fun ν ↦ min 0 (m ν)) (x + fun ν ↦ max 0 (m ν)) ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox (x + fun ν ↦ min 0 (m ν)) (x + fun ν ↦ max 0 (m ν))
  | [], o₁, m, x, _, _, hmem, _ => by
    have h0 : o₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun μ hμ ↦ by
      simpa using (hmem μ).1 hμ
    subst h0
    exact ⟨WordHomotopy.refl _, by simp [WordHomotopy.area],
      by simp [WordHomotopy.faces]⟩
  | μ :: o₂, o₁, m, x, h₁, h₂, hmem, hM => by
    classical
    have hμ₁ : μ ∈ o₁ := (hmem μ).2 List.mem_cons_self
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hμ₁
    have hnd := List.nodup_append.1 h₁
    have hμa : μ ∉ a := fun h ↦ hnd.2.2 _ h _ List.mem_cons_self rfl
    have hμb : μ ∉ b := (List.nodup_cons.1 hnd.2.1).1
    have hab : (a ++ b).Nodup :=
      List.nodup_append.2 ⟨hnd.1, (List.nodup_cons.1 hnd.2.1).2,
        fun x hx y hy ↦ hnd.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    have hμo : μ ∉ o₂ := (List.nodup_cons.1 h₂).1
    have hmem' : ∀ ν, ν ∈ a ++ b ↔ ν ∈ o₂ := fun ν ↦ by
      constructor
      · intro hν
        have hν₁ : ν ∈ a ++ μ :: b := by
          rcases List.mem_append.1 hν with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have hne : ν ≠ μ := by
          rintro rfl
          rcases List.mem_append.1 hν with h | h
          · exact hμa h
          · exact hμb h
        exact (List.mem_cons.1 ((hmem ν).1 hν₁)).resolve_left hne
      · intro hν
        have hne : ν ≠ μ := fun h ↦ hμo (h ▸ hν)
        rcases List.mem_append.1 ((hmem ν).2 (List.mem_cons_of_mem _ hν)) with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ ((List.mem_cons.1 h).resolve_left hne)
    set m' : ι → ℤ := Function.update m μ 0 with hm'
    have hM' : ∀ ν, (m' ν).natAbs ≤ M := fun ν ↦ by
      by_cases hν : ν = μ
      · subst hν
        simp [hm']
      · rw [hm', Function.update_of_ne hν]
        exact hM ν
    have hcongr : ∀ o : List ι, μ ∉ o → axialWord o m' = axialWord o m := fun o ho ↦
      axialWord_congr fun ν hν ↦ Function.update_of_ne (fun h : ν = μ ↦ ho (h ▸ hν)) _ _
    have hμab : μ ∉ a ++ b := fun h ↦ (List.mem_append.1 h).elim hμa hμb
    set t : ι × Bool := (μ, decide (0 ≤ m μ)) with ht
    set x' : ι → ℤ := x + Pi.single μ (m μ) with hx'
    obtain ⟨H₂, hA₂, hF₂⟩ := exists_wordHomotopy_axialWord o₂ (a ++ b) m' x' hab
      (List.nodup_cons.1 h₂).2 hmem' hM'
    have hA : ∀ s ∈ axialWord a m, s.1 ≠ μ := fun s hs ↦ by
      obtain ⟨ν, hν, hs'⟩ := List.mem_flatMap.1 hs
      rw [(List.eq_of_mem_replicate hs')]
      exact fun h ↦ hμa (h ▸ hν)
    have e₁ : axialWord (a ++ μ :: b) m =
        [] ++ axialWord a m ++ List.replicate (m μ).natAbs t ++ axialWord b m := by
      simp [axialWord, List.flatMap_append, ht]
    have e₂ : [] ++ List.replicate (m μ).natAbs t ++ axialWord a m ++ axialWord b m =
        List.replicate (m μ).natAbs t ++ axialWord (a ++ b) m := by
      simp [axialWord, List.flatMap_append]
    have e₃ : List.replicate (m μ).natAbs t ++ axialWord (a ++ b) m ++ [] =
        List.replicate (m μ).natAbs t ++ axialWord (a ++ b) m := List.append_nil _
    have e₄ : List.replicate (m μ).natAbs t ++ axialWord o₂ m ++ [] = axialWord (μ :: o₂) m := by
      simp [axialWord, ht]
    let H₁ := (WordHomotopy.commuteReplicate t (axialWord a m) (axialWord b m) hA
      (m μ).natAbs []).copy e₁.symm e₂
    let H₂' := ((H₂.copy (hcongr _ hμab) (hcongr _ hμo)).whisker
      (List.replicate (m μ).natAbs t) []).copy e₃ e₄
    refine ⟨H₁.trans H₂', ?_, fun f hf ↦ ?_⟩
    · -- the area
      have hlen : (a ++ b).length = o₂.length :=
        ((List.perm_ext_iff_of_nodup hab (List.nodup_cons.1 h₂).2).2 hmem').length_eq
      have hAlen : (axialWord a m).length ≤ o₂.length * M := by
        rw [length_axialWord]
        calc (a.map fun ν ↦ (m ν).natAbs).sum ≤ (a.map fun ν ↦ (m ν).natAbs).length • M :=
              List.sum_le_length_nsmul _ _ fun k hk ↦ by
                obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hk
                exact hM ν
          _ ≤ o₂.length * M := by
              rw [List.length_map, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (by rw [← hlen, List.length_append]; omega)
      have hc : (o₂.length + 1).choose 2 = o₂.length + o₂.length.choose 2 := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
      simp only [WordHomotopy.area_trans, H₁, H₂', WordHomotopy.area_copy,
        WordHomotopy.area_whisker, WordHomotopy.area_commuteReplicate, List.length_cons, hc]
      calc (m μ).natAbs * (axialWord a m).length + H₂.area
          ≤ M * (o₂.length * M) + o₂.length.choose 2 * M ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul (hM μ) hAlen) hA₂
        _ = (o₂.length + o₂.length.choose 2) * M ^ 2 := by ring
    · -- the faces
      simp only [WordHomotopy.faces_trans, H₁, H₂', WordHomotopy.faces_copy,
        WordHomotopy.faces_whisker, List.mem_append] at hf
      rcases hf with hf | hf
      · refine corners_mem_of_mem_faces_commuteReplicate _ x t _ _ hA _ [] (fun j hj i _ ↦ ?_) hf
        obtain ⟨d, hd, hend⟩ := exists_pathEnd_take_axialWord
          (pathEnd (Pi.single · 1) x ([] ++ List.replicate j t)) hnd.1 m' i
        rw [hcongr _ hμa] at hend
        rw [hend, List.nil_append, pathEnd_replicate_int]
        intro ν
        have h1 := hd ν
        by_cases hν : ν = μ
        · subst hν
          simp only [hm', Function.update_self, min_self, max_self] at h1
          have hd0 : d ν = 0 := le_antisymm h1.2 h1.1
          simp only [Pi.add_apply, Pi.single_eq_same, hd0, Int.cast_zero, add_zero]
          by_cases h0 : 0 ≤ m ν
          · simp only [h0, decide_true, ↓reduceIte, min_eq_left h0, max_eq_right h0]
            have : (j : ℤ) ≤ m ν := by omega
            constructor <;> omega
          · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h0' : m ν < 0 := lt_of_not_ge h0
            rw [min_eq_right h0'.le, max_eq_left h0'.le]
            constructor <;> omega
        · rw [hm', Function.update_of_ne hν] at h1
          simp only [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, Int.cast_id]
          constructor <;> omega
      · have hx'e : pathEnd (Pi.single · 1) x (List.replicate (m μ).natAbs t) = x' := by
          rw [pathEnd_replicate_int, hx']
          congr 2
          by_cases h0 : 0 ≤ m μ
          · simp [h0, abs_of_nonneg h0]
          · simp [h0, abs_of_neg (lt_of_not_ge h0)]
        rw [hx'e] at hf
        have hsub : integerBox (x' + fun ν ↦ min 0 (m' ν)) (x' + fun ν ↦ max 0 (m' ν)) ⊆
            integerBox (x + fun ν ↦ min 0 (m ν)) (x + fun ν ↦ max 0 (m ν)) := fun q hq ν ↦ by
          have h1 := hq ν
          by_cases hν : ν = μ
          · subst hν
            simp only [hm', hx', Function.update_self, min_self, max_self, Pi.add_apply,
              Pi.single_eq_same, add_zero] at h1 ⊢
            constructor <;> omega
          · simp only [hm', hx', Function.update_of_ne hν, Pi.add_apply,
              Pi.single_eq_of_ne hν, add_zero] at h1 ⊢
            exact h1
        obtain ⟨c1, c2, c3, c4⟩ := hF₂ f hf
        exact ⟨hsub c1, hsub c2, hsub c3, hsub c4⟩

/-- **A block along `μ` and its reverse commute up to free cancellation**: for `w ≤ L`, the words
`(μ, b)^w (μ, true)^L` and `(μ, true)^L (μ, b)^w` are homotopic with no exchange. -/
theorem exists_wordHomotopy_replicate_comm (μ : ι) (b : Bool) {w L : ℕ} (hw : w ≤ L) :
    ∃ H : WordHomotopy (List.replicate w (μ, b) ++ List.replicate L (μ, true))
        (List.replicate L (μ, true) ++ List.replicate w (μ, b)),
      H.area = 0 ∧ ∀ (y : ι → ℤ), H.faces (Pi.single · 1) y = [] := by
  cases b with
  | true =>
    have h : List.replicate w (μ, true) ++ List.replicate L (μ, true) =
        List.replicate L (μ, true) ++ List.replicate w (μ, true) := by
      rw [List.replicate_append_replicate, List.replicate_append_replicate, Nat.add_comm]
    exact ⟨(WordHomotopy.refl _).copy rfl h, by rw [WordHomotopy.area_copy]; rfl,
      fun y ↦ by rw [WordHomotopy.faces_copy]; rfl⟩
  | false =>
    have hinv : FreeGroup.invRev (List.replicate w (μ, false)) = List.replicate w (μ, true) := by
      simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
    have hinv' : FreeGroup.invRev (List.replicate w (μ, true)) = List.replicate w (μ, false) := by
      simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
    have h1 : [] ++ List.replicate w (μ, false) ++ FreeGroup.invRev (List.replicate w (μ, false)) ++
        List.replicate (L - w) (μ, true) =
          List.replicate w (μ, false) ++ List.replicate L (μ, true) := by
      rw [hinv, List.nil_append, List.append_assoc, List.replicate_append_replicate,
        Nat.add_sub_cancel' hw]
    have h2 : [] ++ List.replicate (L - w) (μ, true) = List.replicate (L - w) (μ, true) ++ [] := by
      simp
    have h3 : List.replicate (L - w) (μ, true) ++ List.replicate w (μ, true) ++
        FreeGroup.invRev (List.replicate w (μ, true)) ++ [] =
          List.replicate L (μ, true) ++ List.replicate w (μ, false) := by
      rw [hinv', List.append_nil, List.replicate_append_replicate, Nat.sub_add_cancel hw]
    refine ⟨((WordHomotopy.cancelInvRev [] (List.replicate (L - w) (μ, true))
        (List.replicate w (μ, false))).copy h1 h2).trans
      ((WordHomotopy.expandInvRev (List.replicate (L - w) (μ, true)) []
        (List.replicate w (μ, true))).copy rfl h3), ?_, fun y ↦ ?_⟩
    · simp [WordHomotopy.area_trans, WordHomotopy.area_cancelInvRev,
        WordHomotopy.area_expandInvRev]
    · simp [WordHomotopy.faces_trans, WordHomotopy.faces_cancelInvRev,
        WordHomotopy.faces_expandInvRev]

/-- **An axial word ending along `μ` commutes with `L` steps along `μ`** (the loop (I-3-42) of
I-3-37, YM3 L1033–1043): for a duplicate-free ordering `o` without `μ`, an offset `m` with
`|m ν| ≤ M` and `|m μ| ≤ L`, a word homotopy from `axialWord (o ++ [μ]) m (μ, true)^L` to
`(μ, true)^L axialWord (o ++ [μ]) m` with at most `L #o M` exchanges (the steps along `μ` cancel
freely; the block `(μ, true)^L` moves through the other blocks), every face from `x` in the box
between `x` and `x + m` off `μ`, extended from `0` to `L` along `μ`. -/
theorem exists_wordHomotopy_axialWord_append_replicate {M : ℕ} (o : List ι) (μ : ι)
    (m x : ι → ℤ) (ho : o.Nodup) (hμ : μ ∉ o) (hM : ∀ ν, (m ν).natAbs ≤ M) (L : ℕ)
    (hL : (m μ).natAbs ≤ L) :
    ∃ H : WordHomotopy (axialWord (o ++ [μ]) m ++ List.replicate L (μ, true))
        (List.replicate L (μ, true) ++ axialWord (o ++ [μ]) m),
      H.area ≤ L * (o.length * M) ∧
      ∀ f ∈ H.faces (Pi.single · 1) x,
        f.1.site ∈ integerBox (x + fun ν ↦ min 0 (Function.update m μ 0 ν))
          (x + fun ν ↦ max 0 (Function.update m μ 0 ν) + (Pi.single μ (L : ℤ) : ι → ℤ) ν) ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ integerBox (x + fun ν ↦ min 0 (Function.update m μ 0 ν))
          (x + fun ν ↦ max 0 (Function.update m μ 0 ν) + (Pi.single μ (L : ℤ) : ι → ℤ) ν) ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ integerBox (x + fun ν ↦ min 0 (Function.update m μ 0 ν))
          (x + fun ν ↦ max 0 (Function.update m μ 0 ν) + (Pi.single μ (L : ℤ) : ι → ℤ) ν) ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          integerBox (x + fun ν ↦ min 0 (Function.update m μ 0 ν))
            (x + fun ν ↦ max 0 (Function.update m μ 0 ν) + (Pi.single μ (L : ℤ) : ι → ℤ) ν) := by
  classical
  obtain ⟨HA, hAa, hAf⟩ := exists_wordHomotopy_replicate_comm μ (decide (0 ≤ m μ)) hL
  have hP : ∀ s ∈ axialWord o m, s.1 ≠ (μ, true).1 := fun s hs ↦ by
    obtain ⟨ν, hν, hs'⟩ := List.mem_flatMap.1 hs
    rw [(List.eq_of_mem_replicate hs')]
    exact fun h ↦ hμ ((show ν = μ from h) ▸ hν)
  have e₀ : axialWord (o ++ [μ]) m =
      axialWord o m ++ List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ)) := by
    simp [axialWord, List.flatMap_append]
  have e₁ : axialWord o m ++ (List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ)) ++
      List.replicate L (μ, true)) ++ [] = axialWord (o ++ [μ]) m ++ List.replicate L (μ, true) := by
    rw [e₀, List.append_nil, List.append_assoc]
  have e₂ : axialWord o m ++ (List.replicate L (μ, true) ++
      List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ))) ++ [] =
        [] ++ axialWord o m ++ List.replicate L (μ, true) ++
          List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ)) := by
    simp
  have e₃ : [] ++ List.replicate L (μ, true) ++ axialWord o m ++
      List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ)) =
        List.replicate L (μ, true) ++ axialWord (o ++ [μ]) m := by
    rw [e₀]
    simp
  refine ⟨((HA.whisker (axialWord o m) []).copy e₁ e₂).trans
    ((WordHomotopy.commuteReplicate (μ, true) (axialWord o m)
      (List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ))) hP L []).copy rfl e₃), ?_,
    fun f hf ↦ ?_⟩
  · simp only [WordHomotopy.area_trans, WordHomotopy.area_copy, WordHomotopy.area_whisker, hAa,
      WordHomotopy.area_commuteReplicate, zero_add]
    refine Nat.mul_le_mul_left _ ?_
    rw [length_axialWord]
    calc (o.map fun ν ↦ (m ν).natAbs).sum ≤ (o.map fun ν ↦ (m ν).natAbs).length • M :=
          List.sum_le_length_nsmul _ _ fun k hk ↦ by
            obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hk
            exact hM ν
      _ = o.length * M := by rw [List.length_map, smul_eq_mul]
  · simp only [WordHomotopy.faces_trans, WordHomotopy.faces_copy, WordHomotopy.faces_whisker,
      hAf, List.nil_append] at hf
    refine corners_mem_of_mem_faces_commuteReplicate _ x (μ, true) _ _ hP L []
      (fun j hj i _ ↦ ?_) hf
    have hcongr : axialWord o (Function.update m μ 0) = axialWord o m :=
      axialWord_congr fun ν hν ↦ Function.update_of_ne (fun h : ν = μ ↦ hμ (h ▸ hν)) _ _
    obtain ⟨d, hd, hend⟩ := exists_pathEnd_take_axialWord
      (pathEnd (Pi.single · 1) x ([] ++ List.replicate j (μ, true))) ho
      (Function.update m μ 0) i
    rw [hcongr] at hend
    rw [hend, List.nil_append, pathEnd_replicate_int]
    intro ν
    have h1 := hd ν
    by_cases hν : ν = μ
    · subst hν
      simp only [Function.update_self, min_self, max_self] at h1
      have hd0 : d ν = 0 := le_antisymm h1.2 h1.1
      simp only [Pi.add_apply, Pi.single_eq_same, hd0, Int.cast_zero, add_zero,
        Function.update_self, min_self, max_self, ↓reduceIte, zero_add]
      constructor <;> omega
    · simp only [Function.update_of_ne hν] at h1
      simp only [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, Int.cast_id,
        Function.update_of_ne hν]
      constructor <;> omega

end Homotopy

section FinTwo

/-- **For `g ∈ SU(2)`, `(g - 1)⋆ (g - 1) = (2 - tr g) • 1`**: `g⋆ = adj g` (Cayley–Hamilton at
`det g = 1`), so `g + g⋆ = (tr g) • 1`. -/
theorem _root_.Matrix.star_sub_one_mul_sub_one_fin_two {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    star (g - 1) * (g - 1) = (2 - g.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hg
  have h1 : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hu
  have h2 : g * Matrix.adjugate g = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have hadj : star g = Matrix.adjugate g := by
    calc star g = star g * (g * Matrix.adjugate g) := by rw [h2, mul_one]
      _ = Matrix.adjugate g := by rw [← mul_assoc, h1, one_mul]
  have hsum : g + star g = g.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hadj, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  calc star (g - 1) * (g - 1) = star g * g - (g + star g) + 1 := by
        rw [star_sub, star_one]
        noncomm_ring
    _ = (2 - g.trace) • 1 := by
        rw [h1, hsum, sub_smul, two_smul]
        abel

/-- **For `g ∈ SU(2)` the operator norm of `g - 1` is its normalised Hilbert–Schmidt norm**
(`|Y| = (tr Y⋆Y / 2)^{1/2}`): `(g - 1)⋆(g - 1) = (2 - tr g) • 1` with `2 - tr g = ∑_k |(g-1)_{k0}|²`
real and nonnegative, so both norms are `√(2 - tr g)`. YM3's `S_c(ω)` at the operator norm
(L824) and [CA]'s at the normalised Hilbert–Schmidt norm (`doubleBlockSmallSet`) coincide for
`SU(2)`. -/
theorem _root_.Matrix.norm_sub_one_eq_sqrt_fin_two {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ‖g - 1‖ = √(((Fintype.card (Fin 2) : ℂ)⁻¹ * (star (g - 1) * (g - 1)).trace).re) := by
  have hid := Matrix.star_sub_one_mul_sub_one_fin_two hg
  set r : ℝ := ∑ k, Complex.normSq ((g - 1) k 0) with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
  have hc : 2 - g.trace = (r : ℂ) := by
    have h00 := congrFun (congrFun hid 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply] at h00
    rw [← h00, hr, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hnorm : ‖g - 1‖ ^ 2 = r := by
    rw [sq, ← CStarRing.norm_star_mul_self, hid, hc, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr0, norm_one, mul_one]
  have htr : ((Fintype.card (Fin 2) : ℂ)⁻¹ * (star (g - 1) * (g - 1)).trace).re = r := by
    rw [hid, hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    rw [show (2 : ℂ)⁻¹ * ((r : ℂ) * 2) = (r : ℂ) by field_simp, Complex.ofReal_re]
  rw [htr, ← hnorm, Real.sqrt_sq (norm_nonneg _)]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- **For `SU(2)`, `S_c(ω)` bounds the plaquettes over the pair of blocks of `c` by `ω` in the
operator norm** (YM3's `S_c(ω)` is read in the operator norm, L824; for `SU(2)` it is [CA]'s set,
`Matrix.norm_sub_one_eq_sqrt_fin_two`): the sharp form of
`isPlaquetteBoundOver_of_mem_doubleBlockSmallSet` (`√n ω` there). -/
theorem isPlaquetteBoundOver_of_mem_doubleBlockSmallSet_fin_two {ω : ℝ}
    {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hU : U ∈ doubleBlockSmallSet (Fin 2) L N ω c) :
    IsPlaquetteBoundOver L N {c.site, c.target (Pi.single · 1)} ω (toUnitaryField U) := by
  intro p hp
  have hc : p.corners (Pi.single · 1) ⊆
      {x | torusBlockIndex L N x = c.site ∨ torusBlockIndex L N x = c.target (Pi.single · 1)} := by
    rw [corners_eq]
    exact fun q hq ↦ hp q hq
  have h := hU p hc
  have hg : ((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy, pathHolonomy_toUnitaryField,
      Matrix.specialUnitaryGroup.coe_toUnitary]
  rw [hg, Matrix.norm_sub_one_eq_sqrt_fin_two (plaquetteHolonomy (Pi.single · 1) U p).2]
  exact h.le

end FinTwo

section Area

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L M : ℕ} [NeZero L]
  [NeZero M]

omit [NeZero L] in
/-- An offset of a block has coordinates of absolute value at most `L / 2`. -/
theorem natAbs_le_of_mem_blockOffsets {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ)))
    (ν : ι) : (m ν).natAbs ≤ L / 2 := by
  have h := (mem_blockOffsets.1 hm) ν
  rcases Int.natAbs_eq (m ν) with h' | h' <;> omega

/-- **The contour variables of one family differ by the area of the rearrangement** (YM3 I-3-37,
L1021–1027: "two contour paths from `y` to `x` have rearranged step sequences"; the box bound
`(2dL)² δ` of `norm_pathHolonomy_sub_le_of_contourFamily_of_box` replaced by the area): if the
plaquettes over the block `z` are within `δ` of `1`, any two transports along the contours
`G(y, x)` from the centre `y` of `z` are within `C(d, 2) (L/2)² δ` of each other. -/
theorem norm_pathHolonomy_sub_le_of_contourFamily_area {S : Set (ι → ZMod M)} {δ : ℝ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → unitary A} (h : IsPlaquetteBoundOver L M S δ U)
    (hδ : 0 ≤ δ) {z : ι → ZMod M} (hz : z ∈ S) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {Γ₁ Γ₂ : List (ι × Bool)}
    (h₁ : Γ₁ ∈ contourFamily m) (h₂ : Γ₂ ∈ contourFamily m) :
    ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) Γ₁ : unitary A) : A) -
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) Γ₂‖ ≤
        (((Fintype.card ι).choose 2 * (L / 2) ^ 2 : ℕ) : ℝ) * δ := by
  classical
  obtain ⟨o₁, ho₁, ho₁', rfl⟩ := mem_contourFamily.1 h₁
  obtain ⟨o₂, ho₂, ho₂', rfl⟩ := mem_contourFamily.1 h₂
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨μ₀⟩⟩
  · have e₁ : o₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun μ _ ↦ hι.elim μ
    have e₂ : o₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun μ _ ↦ hι.elim μ
    subst e₁ e₂
    rw [sub_self, _root_.norm_zero]
    positivity
  have hmem : ∀ μ, μ ∈ o₁ ↔ μ ∈ o₂ := fun μ ↦ by simp [ho₁' μ, ho₂' μ]
  obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_axialWord (M := L / 2) o₂ o₁ m (blockCentreLift L z)
    ho₁ ho₂ hmem (natAbs_le_of_mem_blockOffsets hm)
  have hlen : o₂.length = Fintype.card ι := by
    have hp : o₂.Perm (Finset.univ : Finset ι).toList :=
      (List.perm_ext_iff_of_nodup ho₂ (Finset.nodup_toList _)).2 fun μ ↦ by simp [ho₂' μ]
    rw [hp.length_eq, Finset.length_toList, Finset.card_univ]
  have hbox : integerBox (blockCentreLift L z + fun ν ↦ min 0 (m ν))
      (blockCentreLift L z + fun ν ↦ max 0 (m ν)) ⊆
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ₀ 0) := fun q hq ν ↦ by
    have h1 := hq ν
    have h2 := (mem_blockOffsets.1 hm) ν
    have hmin : -((L / 2 : ℕ) : ℤ) ≤ min 0 (m ν) := le_min (by omega) h2.1
    have hmax : max 0 (m ν) ≤ (L : ℤ) - (L / 2 : ℕ) - 1 := max_le (by omega) (by omega)
    simp only [Pi.add_apply, blockBoxLow, blockBoxHigh, Nat.cast_zero, Pi.single_zero,
      Pi.zero_apply, add_zero] at h1 ⊢
    constructor <;> omega
  have hU : ∀ f ∈ H.faces (Pi.single · 1) (blockCentreLift L z),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ U ⟨ZMod.torusCast (L * M) l.site, l.dir⟩) f.1 : unitary A) : A) - 1‖ ≤ δ :=
    fun f hf ↦ by
      obtain ⟨c1, -, -, c4⟩ := hF f hf
      rw [plaquetteHolonomy_comp_map (ZMod.torusCast (L * M)) (ZMod.torusCast_single (L * M))]
      exact isPlaquetteBoundOver_blockBox h hz μ₀ f.1 (hbox c1) (hbox c4)
  have key := norm_pathHolonomy_sub_le_of_wordHomotopy (blockCentreLift L z) H hU
  rw [pathHolonomy_comp_map (ZMod.torusCast (L * M)) (ZMod.torusCast_single (L * M)),
    pathHolonomy_comp_map (ZMod.torusCast (L * M)) (ZMod.torusCast_single (L * M)),
    torusCast_blockCentreLift] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  rw [hlen] at hA
  exact_mod_cast hA

/-- **The loop of (I-3-42) through the area of the rearrangement** (YM3 I-3-37, L1033–1043: "the
paths `Γ ∪ [x, x']` and `[c₋, c₊] ∪ Γ'` have rearranged step sequences"): if the plaquettes over
the blocks `z`, `z + e_μ` are within `δ` of `1`, there is a contour `Γ₀ ∈ G(y, x)` (the one ending
along `μ`) for which the loop `U(y, Γ₀) U(x, μ^L) U(y + L e_μ, Γ₀)⁻¹ U(y, μ^L)⁻¹` is within
`L (d - 1) (L/2) δ` of `1`. -/
theorem exists_contour_norm_blockLoop_sub_one_le {S : Set (ι → ZMod M)} {δ : ℝ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → unitary A} (h : IsPlaquetteBoundOver L M S δ U)
    (hδ : 0 ≤ δ) {z : ι → ZMod M} (μ : ι) (hz : z ∈ S) (hz' : z + Pi.single μ 1 ∈ S) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    ∃ Γ₀ ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) Γ₀ *
          pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L M z + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * M)))
            (List.replicate L (μ, true)) *
          (pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L M z + L • (Pi.single μ 1 : ι → ZMod (L * M))) Γ₀)⁻¹ *
          (pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z)
            (List.replicate L (μ, true)))⁻¹ : unitary A) : A) - 1‖ ≤
        ((L * ((Fintype.card ι - 1) * (L / 2)) : ℕ) : ℝ) * δ := by
  classical
  set o : List ι := (Finset.univ.erase μ).toList with ho_def
  have ho : o.Nodup := Finset.nodup_toList _
  have hμ : μ ∉ o := by simp [ho_def]
  have ho' : ∀ ν, ν ∈ o ++ [μ] := fun ν ↦ by
    by_cases hν : ν = μ
    · simp [hν]
    · simp [ho_def, hν]
  have hnd : (o ++ [μ]).Nodup :=
    List.nodup_append.2 ⟨ho, List.nodup_singleton μ, fun a ha b hb ↦ by
      rw [List.mem_singleton] at hb
      subst hb
      exact fun h ↦ hμ (h ▸ ha)⟩
  have hΓ : axialWord (o ++ [μ]) m ∈ contourFamily m :=
    mem_contourFamily.2 ⟨o ++ [μ], hnd, ho', rfl⟩
  have holen : o.length = Fintype.card ι - 1 := by
    rw [ho_def, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ μ),
      Finset.card_univ]
  obtain ⟨H, hA, hF⟩ := exists_wordHomotopy_axialWord_append_replicate (M := L / 2) o μ m
    (blockCentreLift L z) ho hμ (natAbs_le_of_mem_blockOffsets hm) L
    ((natAbs_le_of_mem_blockOffsets hm μ).trans (Nat.div_le_self L 2))
  have hbox : integerBox (blockCentreLift L z + fun ν ↦ min 0 (Function.update m μ 0 ν))
      (blockCentreLift L z + fun ν ↦ max 0 (Function.update m μ 0 ν) +
        (Pi.single μ (L : ℤ) : ι → ℤ) ν) ⊆
      integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) := fun q hq ν ↦ by
    have h1 := hq ν
    have h2 := (mem_blockOffsets.1 hm) ν
    simp only [Pi.add_apply, blockBoxLow, blockBoxHigh] at h1 ⊢
    by_cases hν : ν = μ
    · subst hν
      simp only [Function.update_self, min_self, max_self, Pi.single_eq_same, zero_add] at h1 ⊢
      constructor <;> omega
    · simp only [Function.update_of_ne hν, Pi.single_eq_of_ne hν, add_zero] at h1 ⊢
      have hmin : -((L / 2 : ℕ) : ℤ) ≤ min 0 (m ν) := le_min (by omega) h2.1
      have hmax : max 0 (m ν) ≤ (L : ℤ) - (L / 2 : ℕ) - 1 := max_le (by omega) (by omega)
      constructor <;> omega
  have hU : ∀ f ∈ H.faces (Pi.single · 1) (blockCentreLift L z),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ U ⟨ZMod.torusCast (L * M) l.site, l.dir⟩) f.1 : unitary A) : A) - 1‖ ≤ δ :=
    fun f hf ↦ by
      obtain ⟨c1, -, -, c4⟩ := hF f hf
      rw [plaquetteHolonomy_comp_map (ZMod.torusCast (L * M)) (ZMod.torusCast_single (L * M))]
      exact isPlaquetteBoundOver_box h hz hz' le_rfl f.1 (hbox c1) (hbox c4)
  have key := norm_pathHolonomy_sub_le_of_wordHomotopy (blockCentreLift L z) H hU
  rw [pathHolonomy_comp_map (ZMod.torusCast (L * M)) (ZMod.torusCast_single (L * M)),
    pathHolonomy_comp_map (ZMod.torusCast (L * M)) (ZMod.torusCast_single (L * M)),
    torusCast_blockCentreLift] at key
  have hnorm : ∀ X Y : unitary A, ‖((X * Y⁻¹ : unitary A) : A) - 1‖ = ‖(X : A) - Y‖ := by
    intro X Y
    have hYY : (Y : A) * ((Y⁻¹ : unitary A) : A) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    have e : ((X * Y⁻¹ : unitary A) : A) - 1 = ((X : A) - Y) * ((Y⁻¹ : unitary A) : A) := by
      rw [Submonoid.coe_mul, sub_mul, hYY]
    rw [e, CStarRing.norm_mul_coe_unitary]
  have hgrp : ∀ a hh b c' : unitary A, a * hh * b⁻¹ * c'⁻¹ = (a * hh) * (c' * b)⁻¹ :=
    fun a hh b c' ↦ by group
  have hah : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (axialWord (o ++ [μ]) m) *
      pathHolonomy (Pi.single · 1) U
        (torusBlockCenter L M z + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * M)))
        (List.replicate L (μ, true)) =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z)
        (axialWord (o ++ [μ]) m ++ List.replicate L (μ, true)) := by
    rw [pathHolonomy_append, pathEnd_of_mem_contourFamily hΓ]
  have hcb : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (List.replicate L (μ, true)) *
      pathHolonomy (Pi.single · 1) U
        (torusBlockCenter L M z + L • (Pi.single μ 1 : ι → ZMod (L * M))) (axialWord (o ++ [μ]) m) =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z)
        (List.replicate L (μ, true) ++ axialWord (o ++ [μ]) m) := by
    rw [pathHolonomy_append, pathEnd_replicate]
  refine ⟨axialWord (o ++ [μ]) m, hΓ, ?_⟩
  rw [hgrp, hnorm, hah, hcb]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  rw [holen] at hA
  exact_mod_cast hA

end Area

section Threshold

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The two families of (0.12) and the loop on their means at `ω ≤ ω_M`, for `SU(2)` in
`d ≤ 3`** (YM3 I-3-37, L990–1062): at every field of `S_c(ω)` and offset `m` of a block, both
families of transports read by (0.12) have nondegenerate barycenters in `sl(2, ℂ)` within `1/8`,
and the loop on their means is special unitary and within `7/200` of `1`
(`8 · 3/800 + 1/200`; the contour diameters by the area of the rearrangement,
`norm_pathHolonomy_sub_le_of_contourFamily_area`, the loop (I-3-42) by
`exists_contour_norm_blockLoop_sub_one_le`). -/
theorem lieMeanBlockLoop_fin_two_of_le_meanThreshold (hd : Fintype.card ι ≤ 3) {ω : ℝ}
    (hω : 0 < ω) (hωM : ω ≤ LargeField.meanThreshold L) {N : ℕ} [NeZero N]
    {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hU : U ∈ doubleBlockSmallSet (Fin 2) L N ω c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    (∃ (r : ℝ) (X : contourFamily m → Matrix (Fin 2) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ),
      IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
        (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site) Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ)) X V) ∧
    (∃ (r : ℝ) (X : contourFamily (-m) → Matrix (Fin 2) (Fin 2) ℂ)
        (V : Matrix (Fin 2) (Fin 2) ℂ),
      IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
        (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ)) X V) ∧
    lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1) L
        (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    ‖lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1) L
        (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m - 1‖ ≤ 7 / 200 ∧
    (∀ j k : contourFamily m, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L N c.site) j : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) -
      pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site) k‖ ≤
        3 / 800) ∧
    ∀ j k : contourFamily m, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) j :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) -
      pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) k‖ ≤
        3 / 800 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hhalf : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := Nat.cast_div_le
  have hhalf0 : (0 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hωL : ω * (L : ℝ) ^ 2 ≤ 1 / 200 := by
    have hM : LargeField.meanThreshold L = 1 / (200 * (L : ℝ) ^ 2) := rfl
    rw [hM, le_div_iff₀ (by positivity)] at hωM
    linarith
  set D : ℝ := (((Fintype.card ι).choose 2 * (L / 2) ^ 2 : ℕ) : ℝ) * ω with hD
  have hD0 : 0 ≤ D := by positivity
  have hDle : D ≤ 3 / 800 := by
    have hch : ((Fintype.card ι).choose 2 : ℝ) ≤ 3 := by
      have h3 : (Fintype.card ι).choose 2 ≤ 3 := (Nat.choose_le_choose 2 hd).trans (by decide)
      exact_mod_cast h3
    have hsq : ((L / 2 : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 / 4 := by nlinarith
    rw [hD]
    push_cast
    calc ((Fintype.card ι).choose 2 : ℝ) * ((L / 2 : ℕ) : ℝ) ^ 2 * ω
        ≤ 3 * ((L : ℝ) ^ 2 / 4) * ω := by gcongr
      _ = 3 / 4 * (ω * (L : ℝ) ^ 2) := by ring
      _ ≤ 3 / 4 * (1 / 200) := by gcongr
      _ = 3 / 800 := by norm_num
  set E : ℝ := ((L * ((Fintype.card ι - 1) * (L / 2)) : ℕ) : ℝ) * ω with hE
  have hEle : E ≤ 1 / 200 := by
    have hc1 : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast (by omega : Fintype.card ι - 1 ≤ 2)
    rw [hE]
    push_cast
    calc (L : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ)) * ω
        ≤ (L : ℝ) * (2 * ((L : ℝ) / 2)) * ω := by gcongr
      _ = ω * (L : ℝ) ^ 2 := by ring
      _ ≤ 1 / 200 := hωL
  have hD200 : D < 1 / (100 * Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin]
    push_cast
    linarith
  have hP := isPlaquetteBoundOver_of_mem_doubleBlockSmallSet_fin_two hU
  have hd₁ : ∀ j k : contourFamily m, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L N c.site) j : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) -
      pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site) k‖ ≤ D :=
    fun j k ↦ norm_pathHolonomy_sub_le_of_contourFamily_area hP hω.le (Or.inl rfl) hm j.2 k.2
  have htgt : torusBlockCenter L N (c.target (Pi.single · 1)) =
      torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N)) :=
    torusBlockCenter_add_single c.site c.dir
  have hx : torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
      L • (Pi.single c.dir 1 : ι → ZMod (L * N)) =
        torusBlockCenter L N (c.target (Pi.single · 1)) +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) := by
    rw [htgt]
    abel
  have hneg := pathHolonomy_comp_contourFamilyNegEquiv (Pi.single · 1) (toUnitaryField U)
    (torusBlockCenter L N (c.target (Pi.single · 1))) m
  have hF (Γ : contourFamily (-m)) :
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) =
        star ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N (c.target (Pi.single · 1)))
            ((contourFamilyNegEquiv m).symm Γ) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hx]
    have h := congrFun hneg ((contourFamilyNegEquiv m).symm Γ)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h
  have hd₂ : ∀ j k : contourFamily (-m), ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single c.dir 1 : ι → ZMod (L * N))) j : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) -
      pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N))) k‖ ≤ D := fun j k ↦ by
    rw [hF j, hF k, ← star_sub, norm_star]
    exact norm_pathHolonomy_sub_le_of_contourFamily_area hP hω.le (Or.inr rfl) hm
      ((contourFamilyNegEquiv m).symm j).2 ((contourFamilyNegEquiv m).symm k).2
  obtain ⟨X₁, V₁, h₁⟩ := Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt
    (F := fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L N c.site) Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
    fun j k ↦ (hd₁ j k).trans_lt hD200
  obtain ⟨X₂, V₂, h₂⟩ := Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt
    (F := fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
    fun j k ↦ (hd₂ j k).trans_lt hD200
  obtain ⟨Γ₀, hΓ₀, h₃⟩ := exists_contour_norm_blockLoop_sub_one_le hP hω.le c.dir (Or.inl rfl)
    (Or.inr rfl) hm
  have hM₁ := h₁.mem_lieExpMeanDomain_and_lieExpMean_eq
  have hM₂ := h₂.mem_lieExpMeanDomain_and_lieExpMean_eq
  have hloop : lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule
      (Pi.single · 1) L (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m =
      ((V₁ * pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)))
          (List.replicate L (c.dir, true)) * V₂ *
        (pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true)))⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [Submonoid.coe_mul]
    rw [← hM₁.2, ← hM₂.2]
    rfl
  have hV₁ : (V₁ : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [← hM₁.2]
    exact Matrix.lieExpMean_sl_mem_specialUnitaryGroup hM₁.1
      fun Γ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _
  have hV₂ : (V₂ : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [← hM₂.2]
    exact Matrix.lieExpMean_sl_mem_specialUnitaryGroup hM₂.1
      fun Γ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _
  rw [hloop]
  set V := toUnitaryField U with hV
  set μ := c.dir with hμ
  set y := torusBlockCenter L N c.site with hy
  set h := pathHolonomy (Pi.single · 1) V
    (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (μ, true)) with hh
  set c' := pathHolonomy (Pi.single · 1) V y (List.replicate L (μ, true)) with hc'
  set a := pathHolonomy (Pi.single · 1) V y Γ₀ with ha
  set b := pathHolonomy (Pi.single · 1) V (y + L • (Pi.single μ 1 : ι → ZMod (L * N))) Γ₀
    with hb
  have hA : ‖(V₁ : Matrix (Fin 2) (Fin 2) ℂ) - a‖ ≤ 4 * D := by
    rw [norm_sub_rev]
    exact NormedSpace.IsExpBarycenter.norm_coe_sub_le
      (U := fun Γ : contourFamily m ↦ pathHolonomy (Pi.single · 1) V y Γ) (by norm_num)
      h₁.isLieExpBarycenter.isExpBarycenter hd₁ ⟨Γ₀, hΓ₀⟩
  have hb' : ((pathHolonomy (Pi.single · 1) V
      (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single μ 1 : ι → ZMod (L * N))) (contourFamilyNegEquiv m ⟨Γ₀, hΓ₀⟩) :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((b⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hx' : y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single μ 1 : ι → ZMod (L * N)) = y + L • (Pi.single μ 1 : ι → ZMod (L * N)) +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) := by abel
    rw [hx']
    have h' := congrFun (pathHolonomy_comp_contourFamilyNegEquiv (Pi.single · 1) V
      (y + L • (Pi.single μ 1 : ι → ZMod (L * N))) m) ⟨Γ₀, hΓ₀⟩
    rw [Function.comp_apply] at h'
    exact h'
  have hB : ‖(V₂ : Matrix (Fin 2) (Fin 2) ℂ) -
      ((b⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 4 * D := by
    rw [norm_sub_rev, ← hb']
    exact NormedSpace.IsExpBarycenter.norm_coe_sub_le
      (U := fun Γ : contourFamily (-m) ↦ pathHolonomy (Pi.single · 1) V
        (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          L • (Pi.single μ 1 : ι → ZMod (L * N))) Γ) (by norm_num)
      h₂.isLieExpBarycenter.isExpBarycenter hd₂ (contourFamilyNegEquiv m ⟨Γ₀, hΓ₀⟩)
  have hu1 : ‖((V₁ * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) -
      ((a * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)‖ =
        ‖(V₁ : Matrix (Fin 2) (Fin 2) ℂ) - a‖ := by
    have := CStarRing.norm_coe_unitary_mul_mul_sub 1 (h * V₂ * c'⁻¹) V₁ a
    simpa [mul_assoc] using this
  have hu2 : ‖((a * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) -
      ((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)‖ =
        ‖(V₂ : Matrix (Fin 2) (Fin 2) ℂ) -
          ((b⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
    have := CStarRing.norm_coe_unitary_mul_mul_sub (a * h) c'⁻¹ V₂ b⁻¹
    simpa [mul_assoc] using this
  have hSU : ((V₁ * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    have dh : (h : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1
      (coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)).2
    have dc : (c' : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1
      (coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)).2
    have dci : ((c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      have e := congrArg (fun u : unitary (Matrix (Fin 2) (Fin 2) ℂ) ↦
        (u : Matrix (Fin 2) (Fin 2) ℂ).det) (inv_mul_cancel c')
      simp only [Submonoid.coe_mul, Matrix.det_mul, dc, mul_one, OneMemClass.coe_one,
        Matrix.det_one] at e
      exact e
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨(V₁ * h * V₂ * c'⁻¹).2, ?_⟩
    simp only [Submonoid.coe_mul, Matrix.det_mul, (Matrix.mem_specialUnitaryGroup_iff.1 hV₁).2,
      (Matrix.mem_specialUnitaryGroup_iff.1 hV₂).2, dh, dci, mul_one]
  have hbound : ‖((V₁ * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 4 * D + (4 * D + E) :=
    calc ‖((V₁ * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖
        ≤ ‖((V₁ * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ) -
            ((a * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ)‖ +
          (‖((a * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
                Matrix (Fin 2) (Fin 2) ℂ) -
              ((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
                Matrix (Fin 2) (Fin 2) ℂ)‖ +
            ‖((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
                Matrix (Fin 2) (Fin 2) ℂ) - 1‖) :=
          (norm_sub_le_norm_sub_add_norm_sub _
            ((a * h * V₂ * c'⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ) _).trans
            (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ ≤ 4 * D + (4 * D + E) := by
          rw [hu1, hu2]
          exact add_le_add hA (add_le_add hB h₃)
  refine ⟨⟨1 / 8, X₁, V₁, h₁⟩, ⟨1 / 8, X₂, V₂, h₂⟩, hSU, hbound.trans ?_,
    fun j k ↦ (hd₁ j k).trans hDle, fun j k ↦ ?_⟩
  · linarith
  · rw [← htgt]
    exact (norm_pathHolonomy_sub_le_of_contourFamily_area hP hω.le (Or.inr rfl) hm j.2
      k.2).trans hDle

/-- **Lemma I-3-37 at the source's threshold `ω_M = 1/(200L²)`, for `SU(2)` in `d ≤ 3`** (YM3
L990–1062 with I-3-34, L975–977: "Let `0 ≤ k < K` and `0 < ω ≤ ω_M`. For `U ∈ S_c(ω)` … the
contour family has diameter at most `1/160`. Its unique mean satisfies (I-3-40) … `W_x` belongs
to `G` and satisfies `|W_x - 1| < 1/14`"): every `0 < ω ≤ ω_M` satisfies the Lie-mean predicate
`IsLieMeanThreshold ι (Fin 2) L ω` — both families of transports read by (0.12) have
nondegenerate barycenters in `sl(2, ℂ)` within `1/8` and the loop on the means has an intrinsic
logarithm. The contour bound is the area of the rearrangement (I-3-38:
`r ≤ 3(L-1)/2` steps, here `C(d, 2)(L/2)² ω ≤ 3/800 < 1/200`,
`norm_pathHolonomy_sub_le_of_contourFamily_area`) and the loop (I-3-42) is within
`L(d-1)(L/2) ω ≤ 1/200` of `1` (`exists_contour_norm_blockLoop_sub_one_le`); on the means
`8 · 3/800 + 1/200 = 7/200 < 1/24` (`Matrix.mem_image_intrinsicLogDomain_of_norm_sub_one_le`).
For `SU(2)` the set `S_c(ω)` of [CA] (normalised Hilbert–Schmidt norm) is YM3's (operator norm),
`isPlaquetteBoundOver_of_mem_doubleBlockSmallSet_fin_two`. Sharpens the window
`(2(d+1)L)² √n ω < 1/(200n)` of `isLieMeanThreshold_of_lt` (`181×` too small at `ω_M`). -/
theorem isLieMeanThreshold_fin_two_of_le_meanThreshold (hd : Fintype.card ι ≤ 3) {ω : ℝ}
    (hω : 0 < ω) (hωM : ω ≤ LargeField.meanThreshold L) :
    IsLieMeanThreshold ι (Fin 2) L ω := by
  refine ⟨hω, fun N _ c U hU m hm ↦ ?_⟩
  obtain ⟨h₁, h₂, hSU, hb, -⟩ := lieMeanBlockLoop_fin_two_of_le_meanThreshold hd hω hωM hU hm
  refine ⟨h₁, h₂, Matrix.mem_image_intrinsicLogDomain_of_norm_sub_one_le hSU (hb.trans ?_)⟩
  rw [Fintype.card_fin]
  norm_num

/-- **The Lie-mean predicate at `ω_M`** (I-3-34), `SU(2)`, `d ≤ 3`: the witness YM3-HIST's
`lieMeanExtendedBlockAverageMap_gaugeTransform` (I-3-56 at `ω_M`) needs. -/
theorem isLieMeanThreshold_meanThreshold_fin_two (hd : Fintype.card ι ≤ 3) :
    IsLieMeanThreshold ι (Fin 2) L (LargeField.meanThreshold L) :=
  isLieMeanThreshold_fin_two_of_le_meanThreshold hd (by
    have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    unfold LargeField.meanThreshold
    positivity) le_rfl

end Threshold

end LatticeGauge
