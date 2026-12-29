/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.InterfaceExtension
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.LocalCoulombGauge
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.SubOne

/-!
# The comb gauge on a box

YM3_main.tex (upstream `5d883a6`), Lemma I-10-51 "Comb gauge on a box" (L5560–5640), with the
coordinate comb `Γ_{y,x}` of I-3-89/(I-3-90) (L2375–2393) and the exchange estimate (I-10-49) of
Lemma I-10-48 (L5530–5546).

The comb from `y` to `x` adjusts the coordinates in a fixed order `o` (the source's order is
`3, 2, 1`), each by the signed displacement `n_μ` of least absolute value: the axial word
`axialWord o n`. The comb gauge is `h(x) = W(Γ_{y,x})` (`combGauge`); then `h(y) = 1` and, for a
bond `b = ⟨x, x + e_ν⟩`, `W^h(b) = W(Γ_{y,x} ∪ b) W(Γ_{y,x+e_ν})⁻¹`.

* `norm_pathHolonomy_true_pair_sub_le`, `norm_pathHolonomy_true_cons_sub_append_le`: exchanging a
  forward step with a step of another direction costs the deviation of the one plaquette they
  span; moving it past a word costs the sum over the exchanges (I-10-49).
* `norm_pathHolonomy_true_cons_sub_append_le_of_box`: the same on `ℤ^ι` when the sites of the
  word and their translates by `e_ν` lie in a box whose plaquettes are within `ϖ` of `1`.
* `norm_pathHolonomy_axialWord_append_sub_le_of_box`: **the first bound of (I-10-52) on `ℤ^ι`**:
  `|W(Γ_{y,x} ∪ b) - W(Γ_{y,x+e_ν})| ≤ ϖ ∑_{μ after ν in o} |x_μ - y_μ|`.
* `isOn_torusCast_of_mem_integerBox`: a plaquette of `ℤ^ι` with its two extreme corners in an
  integer box lies, reduced to a torus, on every set containing the reduction of the box;
* `combGauge`, `combGauge_self`, `combGauge_torusCast`: `h(x) = W(Γ_{y,x})` on the torus, read in
  the chart of a box; `norm_gaugeTransform_combGauge_sub_one_le(_min)`: **(I-10-52)**;
  `exp_argSelfAdjoint_gaugeTransform_combGauge`: **`W^h = e^{ia⁰}`, `|a⁰| ≤ π s ϖ`** if
  `2 s ϖ < 2`; `trace_argSelfAdjoint_gaugeTransform_combGauge_fin_two`: `a⁰` is real (`SU(2)`);
  `norm_pathHolonomy_sub_pathHolonomy_le_of_box`: **the path clause**
  `|W(Γ₁) - W(Γ₂)| ≤ 2 s ϖ (ℓ₁ + ℓ₂)`.
* `norm_pathHolonomy_append_true_sub_one_le`: **the comb product for complex fields**
  (L40348–40353): in a gauge where the transports along the prefixes of a word are `1`,
  `W(x; w ν)` is the product of the `|w|` exchange loops and `W(x; ν w)`, so
  `|W(x; w ν) - 1| ≤ (1 + ε)^{|w|} (1 + |W(x; ν w) - 1|) - 1`.
-/

@[expose] public section

open Real

namespace LatticeGauge

/-! ### Exchanges of a forward step -/

section Exchange

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] {e : ι → X}
  {U : LatticeLink X ι → unitary A} {δ : ℝ}

/-- **Exchanging a forward step with a step of another direction** (I-10-49, one exchange): the
transport changes by the deviation of the plaquette the two steps span, based at `x` if the second
step is forward and at `x - e μ` if it is backward. -/
theorem norm_pathHolonomy_true_pair_sub_le (x : X) {ν : ι} (t : ι × Bool) (hνt : ν ≠ t.1)
    (hU : ‖((squareHolonomy e U (cond t.2 x (stepTarget e x t)) ν t.1 : unitary A) : A) - 1‖ ≤
      δ) :
    ‖((pathHolonomy e U x [(ν, true), t] : unitary A) : A) - pathHolonomy e U x [t, (ν, true)]‖ ≤
      δ := by
  obtain ⟨μ, b⟩ := t
  rw [CStarRing.norm_coe_unitary_sub, ← pathHolonomy_append_invRev U
    (pathEnd_eq_of_perm (List.Perm.swap (μ, b) (ν, true) []) x)]
  have hw : [(ν, true), (μ, b)] ++ FreeGroup.invRev [(μ, b), (ν, true)] =
      [(ν, true), (μ, b), (ν, false), (μ, !b)] := by
    simp [FreeGroup.invRev]
  rw [hw]
  cases b
  · simp only [Bool.cond_false, stepTarget, Bool.false_eq_true, ↓reduceIte] at hU
    simp only [Bool.not_false]
    have hsq : pathEnd e (x - e μ) ([(μ, true)] ++ [(ν, true), (μ, false), (ν, false)]) =
        x - e μ := pathEnd_square _ _ _
    have hz : pathEnd e (x - e μ) [(μ, true)] = x := by simp [stepTarget]
    have h := pathHolonomy_rotate (e := e) U hsq
    rw [hz] at h
    rw [show [(ν, true), (μ, false), (ν, false), (μ, true)] =
      [(ν, true), (μ, false), (ν, false)] ++ [(μ, true)] from rfl, h,
      CStarRing.norm_coe_unitary_inv_mul_mul_sub_one, List.singleton_append,
      ← squareHolonomy_eq_pathHolonomy, squareHolonomy_swap, CStarRing.norm_coe_unitary_inv_sub_one]
    exact hU
  · simp only [Bool.not_true, ← squareHolonomy_eq_pathHolonomy]
    exact hU

/-- **Moving a forward step past a word** (I-10-49): if each exchange of the step `(ν, true)` with
the `k`-th letter of `w` costs at most `δ`, moving it past `w` costs at most `|w| δ`. The exchange
at the `k`-th letter costs the deviation of the plaquette spanned there
(`norm_pathHolonomy_true_pair_sub_le`). -/
theorem norm_pathHolonomy_true_cons_sub_append_le {ν : ι} (w : List (ι × Bool)) (x : X)
    (hw : ∀ t ∈ w, ν ≠ t.1)
    (hU : ∀ (k : ℕ) (hk : k < w.length),
      ‖((squareHolonomy e U (cond w[k].2 (pathEnd e x (w.take k))
          (stepTarget e (pathEnd e x (w.take k)) w[k])) ν w[k].1 : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy e U x ((ν, true) :: w) : unitary A) : A) -
        pathHolonomy e U x (w ++ [(ν, true)])‖ ≤ w.length * δ :=
  norm_pathHolonomy_cons_sub_append_le_of_forall_take _ _ _ fun k hk ↦
    norm_pathHolonomy_true_pair_sub_le _ _ (hw _ (List.getElem_mem hk)) (hU k hk)

/-- **A forward step after a straight segment** prolongs it or cancels its last step: the
transport and the end point of `(ν, sgn k)^{|k|}` followed by `(ν, true)` are those of
`(ν, sgn (k + 1))^{|k + 1|}`. -/
theorem pathHolonomy_replicate_append_true {G : Type*} [Group G] (U : LatticeLink X ι → G)
    (x : X) (ν : ι) (k : ℤ) :
    pathHolonomy e U x (List.replicate k.natAbs (ν, decide (0 ≤ k)) ++ [(ν, true)]) =
        pathHolonomy e U x (List.replicate (k + 1).natAbs (ν, decide (0 ≤ k + 1))) ∧
      pathEnd e x (List.replicate k.natAbs (ν, decide (0 ≤ k)) ++ [(ν, true)]) =
        pathEnd e x (List.replicate (k + 1).natAbs (ν, decide (0 ≤ k + 1))) := by
  rcases le_or_gt 0 k with hk | hk
  · have h1 : (k + 1).natAbs = k.natAbs + 1 := by omega
    have he : List.replicate k.natAbs (ν, decide (0 ≤ k)) ++ [(ν, true)] =
        List.replicate (k + 1).natAbs (ν, decide (0 ≤ k + 1)) := by
      rw [h1, List.replicate_succ', decide_eq_true hk, decide_eq_true (by omega)]
    exact ⟨by rw [he], by rw [he]⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, k.natAbs = j + 1 := ⟨k.natAbs - 1, by omega⟩
    have h1 : (k + 1).natAbs = j := by omega
    have he : List.replicate (k + 1).natAbs (ν, decide (0 ≤ k + 1)) =
        List.replicate j (ν, false) := by
      rcases eq_or_ne j 0 with h0 | h0
      · rw [h1, h0, List.replicate_zero, List.replicate_zero]
      · rw [h1, decide_eq_false (by omega)]
    have hw : List.replicate k.natAbs (ν, decide (0 ≤ k)) ++ [(ν, true)] =
        List.replicate j (ν, false) ++ [(ν, false), (ν, true)] := by
      rw [hj, decide_eq_false (by omega), List.replicate_succ', List.append_assoc]
      rfl
    have hpair : ∀ z : X, pathHolonomy e U z [(ν, false), (ν, true)] = 1 := fun z ↦ by
      have h := stepTransport_stepTarget_not (e := e) U z (ν, false)
      simp only [Bool.not_false] at h
      rw [pathHolonomy_cons, pathHolonomy_singleton, h, mul_inv_cancel]
    have hend : ∀ z : X, pathEnd e z [(ν, false), (ν, true)] = z := fun z ↦ by
      simp [stepTarget]
    rw [hw, he, pathHolonomy_append, hpair, mul_one, pathEnd_append, hend]
    exact ⟨rfl, rfl⟩

end Exchange

/-! ### Exchanges inside a box of `ℤ^ι` -/

section Box

variable {ι A : Type*} [LinearOrder ι] [CStarAlgebra A] {U : LatticeLink (ι → ℤ) ι → unitary A}
  {a b : ι → ℤ} {ϖ : ℝ}

/-- A square of `ℤ^ι` with its corners in a box whose plaquettes are within `ϖ` of `1` is within
`ϖ` of `1`. -/
theorem norm_squareHolonomy_sub_one_le_of_box
    (hU : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ϖ)
    {w : ι → ℤ} {α β : ι} (hαβ : α ≠ β) (hw : w ∈ integerBox a b)
    (hw' : w + Pi.single α 1 + Pi.single β 1 ∈ integerBox a b) :
    ‖((squareHolonomy (Pi.single · 1) U w α β : unitary A) : A) - 1‖ ≤ ϖ := by
  rcases hαβ.lt_or_gt with h | h
  · exact hU ⟨w, α, β, h⟩ hw hw'
  · rw [squareHolonomy_swap, CStarRing.norm_coe_unitary_inv_sub_one]
    refine hU ⟨w, β, α, h⟩ hw ?_
    dsimp only
    rw [add_right_comm]
    exact hw'

/-- **Moving a forward step past a word inside a box** (I-10-49): if the word has no step along
`ν` and its sites `w_j` and their translates `w_j + e_ν` lie in a box whose plaquettes are within
`ϖ` of `1`, moving the step `(ν, true)` past it costs at most `|w| ϖ`; the exchanged plaquettes
have their corners among `w_j, w_j + e_ν, w_{j+1}, w_{j+1} + e_ν`. -/
theorem norm_pathHolonomy_true_cons_sub_append_le_of_box
    (hU : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ϖ)
    {ν : ι} {w : List (ι × Bool)} {x : ι → ℤ} (hw : ∀ t ∈ w, ν ≠ t.1)
    (hbox : ∀ j ≤ w.length, pathEnd (Pi.single · 1) x (w.take j) ∈ integerBox a b ∧
      pathEnd (Pi.single · 1) x (w.take j) + Pi.single ν 1 ∈ integerBox a b) :
    ‖((pathHolonomy (Pi.single · 1) U x ((ν, true) :: w) : unitary A) : A) -
        pathHolonomy (Pi.single · 1) U x (w ++ [(ν, true)])‖ ≤ w.length * ϖ := by
  refine norm_pathHolonomy_true_cons_sub_append_le w x hw fun k hk ↦ ?_
  have h₀ := hbox k hk.le
  have h₁ := hbox (k + 1) hk
  have hν := hw _ (List.getElem_mem hk)
  have hend : pathEnd (Pi.single · 1) x (w.take (k + 1)) =
      stepTarget (Pi.single · 1) (pathEnd (Pi.single · 1) x (w.take k)) w[k] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, pathEnd_append,
      pathEnd_cons, pathEnd_nil]
  rw [hend] at h₁
  generalize pathEnd (Pi.single · 1) x (w.take k) = z at h₀ h₁ ⊢
  generalize w[k] = t at h₁ hν ⊢
  obtain ⟨μ, c⟩ := t
  cases c
  · simp only [Bool.cond_false, stepTarget, Bool.false_eq_true, ↓reduceIte] at h₁ ⊢
    refine norm_squareHolonomy_sub_one_le_of_box hU hν h₁.1 ?_
    rw [add_right_comm, sub_add_cancel]
    exact h₀.2
  · simp only [Bool.cond_true, stepTarget, ↓reduceIte] at h₁ ⊢
    refine norm_squareHolonomy_sub_one_le_of_box hU hν h₀.1 ?_
    rw [add_right_comm]
    exact h₁.2

omit [CStarAlgebra A] in
/-- The coordinates of the end of an axial word on `ℤ^ι`: `y_κ + n_κ` along the directions of the
order, `y_κ` along the others. -/
theorem pathEnd_axialWord_apply {o : List ι} (ho : o.Nodup) (y n : ι → ℤ) (κ : ι) :
    pathEnd (Pi.single · 1) y (axialWord o n) κ = y κ + if κ ∈ o then n κ else 0 := by
  rw [pathEnd_axialWord, Pi.add_apply]
  congr 1
  induction o with
  | nil => simp
  | cons μ o ih =>
    rw [List.nodup_cons] at ho
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih ho.2]
    by_cases h : κ = μ
    · subst h
      simp [ho.1]
    · simp [h]

/-- **The first bound of (I-10-52) on `ℤ^ι`** (Lemma I-10-51, L5573–5612): for the comb
`Γ_{y,x} = axialWord o n` from `y` to `x = y + n` in an order `o = o₁ ++ ν :: o₂` and the bond
`b = ⟨x, x + e_ν⟩`, if `y`, `x` and `x + e_ν` lie in a box whose plaquettes are within `ϖ` of
`1`, then `|W(Γ_{y,x} ∪ b) - W(Γ_{y,x+e_ν})| ≤ ϖ ∑_{μ ∈ o₂} |n_μ|`. "Move the final step `e_ν`
backwards through its predecessors in directions [after `ν`]. It then prolongs the steps in
direction `ν`, or cancels the last step `-e_ν`"; the exchanged plaquettes have coordinates between
those of `y` and those of `x` or `x + e_ν`. -/
theorem norm_pathHolonomy_axialWord_append_sub_le_of_box
    (hU : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ϖ)
    {o₁ o₂ : List ι} {ν : ι} (ho : (o₁ ++ ν :: o₂).Nodup) {y n : ι → ℤ}
    (hy : y ∈ integerBox a b) (hn : y + n ∈ integerBox a b)
    (hn' : y + n + Pi.single ν 1 ∈ integerBox a b) :
    ‖((pathHolonomy (Pi.single · 1) U y (axialWord (o₁ ++ ν :: o₂) n ++ [(ν, true)]) :
        unitary A) : A) -
      pathHolonomy (Pi.single · 1) U y (axialWord (o₁ ++ ν :: o₂) (n + Pi.single ν 1))‖ ≤
      (o₂.map fun μ ↦ (n μ).natAbs).sum * ϖ := by
  obtain ⟨ho₁, ho₂', hdisj⟩ := List.nodup_append.1 ho
  obtain ⟨hν₂, ho₂⟩ := List.nodup_cons.1 ho₂'
  have hν₁ : ν ∉ o₁ := fun h ↦ hdisj _ h _ List.mem_cons_self rfl
  have hne₁ : ∀ μ ∈ o₁, μ ≠ ν := fun μ hμ h ↦ hν₁ (h ▸ hμ)
  have hne₂ : ∀ μ ∈ o₂, μ ≠ ν := fun μ hμ h ↦ hν₂ (h ▸ hμ)
  have hP : axialWord o₁ (n + Pi.single ν 1) = axialWord o₁ n :=
    axialWord_congr fun μ hμ ↦ by simp [Pi.single_eq_of_ne (hne₁ μ hμ)]
  have hB : axialWord o₂ (n + Pi.single ν 1) = axialWord o₂ n :=
    axialWord_congr fun μ hμ ↦ by simp [Pi.single_eq_of_ne (hne₂ μ hμ)]
  have hsplit (m : ι → ℤ) : axialWord (o₁ ++ ν :: o₂) m = axialWord o₁ m ++
      (List.replicate (m ν).natAbs (ν, decide (0 ≤ m ν)) ++ axialWord o₂ m) := by
    rw [axialWord_append]
    rfl
  have hnν : (n + Pi.single ν 1 : ι → ℤ) ν = n ν + 1 := by simp
  rw [hsplit, hsplit, hP, hB, hnν]
  obtain ⟨hR, hRe⟩ := pathHolonomy_replicate_append_true (e := (Pi.single · (1 : ℤ))) U
    (pathEnd (Pi.single · 1) y (axialWord o₁ n)) ν (n ν)
  set P := axialWord o₁ n with hPdef
  set B := axialWord o₂ n with hBdef
  set R := List.replicate (n ν).natAbs (ν, decide (0 ≤ n ν)) with hRdef
  set R' := List.replicate (n ν + 1).natAbs (ν, decide (0 ≤ n ν + 1))
  set y₁ := pathEnd (Pi.single · 1) y P
  set z := pathEnd (Pi.single · 1) y₁ R with hzdef
  have eL : pathHolonomy (Pi.single · 1) U y (P ++ (R ++ B) ++ [(ν, true)]) =
      pathHolonomy (Pi.single · 1) U y P * pathHolonomy (Pi.single · 1) U y₁ R *
        pathHolonomy (Pi.single · 1) U z (B ++ [(ν, true)]) := by
    rw [List.append_assoc, List.append_assoc, pathHolonomy_append, pathHolonomy_append,
      mul_assoc]
  have eR : pathHolonomy (Pi.single · 1) U y (P ++ (R' ++ B)) =
      pathHolonomy (Pi.single · 1) U y P * pathHolonomy (Pi.single · 1) U y₁ R *
        pathHolonomy (Pi.single · 1) U z ((ν, true) :: B) := by
    rw [pathHolonomy_append, pathHolonomy_append, ← hR, ← hRe]
    simp only [pathHolonomy_append, pathEnd_append, pathHolonomy_cons, pathHolonomy_nil,
      pathEnd_cons, pathEnd_nil, mul_one, mul_assoc, ← hzdef]
  rw [eL, eR]
  have h' := CStarRing.norm_coe_unitary_mul_mul_sub
    (pathHolonomy (Pi.single · 1) U y P * pathHolonomy (Pi.single · 1) U y₁ R) 1
    (pathHolonomy (Pi.single · 1) U z (B ++ [(ν, true)]))
    (pathHolonomy (Pi.single · 1) U z ((ν, true) :: B))
  simp only [mul_one] at h'
  rw [h', norm_sub_rev]
  have hlen : B.length = (o₂.map fun μ ↦ (n μ).natAbs).sum := length_axialWord _ _
  rw [← hlen]
  refine norm_pathHolonomy_true_cons_sub_append_le_of_box hU (fun t ht ↦ ?_) fun j _ ↦ ?_
  · exact fun h ↦ hν₂ (h ▸ (mem_axialWord.1 ht).1)
  · -- the sites of the suffix and their translates by `e_ν` lie in the box
    have hR1 : R = axialWord [ν] n := by simp [hRdef, axialWord]
    have hz : ∀ κ, z κ = y κ + (if κ ∈ o₁ then n κ else 0) + if κ = ν then n κ else 0 := by
      intro κ
      change pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) y (axialWord o₁ n)) R κ = _
      rw [hR1, pathEnd_axialWord_apply (List.nodup_singleton ν), pathEnd_axialWord_apply ho₁]
      simp
    set n₂ : ι → ℤ := fun κ ↦ if κ ∈ o₂ then n κ else 0 with hn₂
    have hB₂ : B = axialWord o₂ n₂ := axialWord_congr fun μ hμ ↦ by simp [hn₂, hμ]
    obtain ⟨d, hd, hend⟩ := exists_pathEnd_take_axialWord z ho₂ n₂ j
    rw [hB₂, hend]
    have key : ∀ κ, a κ ≤ z κ + d κ ∧ z κ + d κ + (Pi.single ν 1 : ι → ℤ) κ ≤ b κ ∧
        z κ + d κ ≤ b κ ∧ a κ ≤ z κ + d κ + (Pi.single ν 1 : ι → ℤ) κ := by
      intro κ
      have h₁ := hy κ
      have h₂ := hn κ
      have h₃ := hn' κ
      have h₄ := hd κ
      rw [hz κ]
      simp only [Pi.add_apply] at h₂ h₃
      by_cases hκ₂ : κ ∈ o₂
      · have hκν : κ ≠ ν := hne₂ κ hκ₂
        have hκ₁ : κ ∉ o₁ := fun h ↦ hdisj _ h _ (List.mem_cons_of_mem _ hκ₂) rfl
        simp only [hn₂, hκ₂, ↓reduceIte] at h₄
        simp only [hκ₁, hκν, ↓reduceIte, Pi.single_eq_of_ne hκν] at h₃ ⊢
        rcases le_total 0 (n κ) with h | h
        · simp only [min_eq_left h, max_eq_right h] at h₄
          omega
        · simp only [min_eq_right h, max_eq_left h] at h₄
          omega
      · simp only [hn₂, hκ₂, ↓reduceIte, min_self, max_self] at h₄
        have hd0 : d κ = 0 := le_antisymm h₄.2 h₄.1
        rw [hd0]
        by_cases hκν : κ = ν
        · subst hκν
          simp only [hν₁, ↓reduceIte, Pi.single_eq_same] at h₃ ⊢
          omega
        · simp only [hκν, ↓reduceIte, Pi.single_eq_of_ne hκν] at h₃ ⊢
          by_cases hκ₁ : κ ∈ o₁
          · simp only [hκ₁, ↓reduceIte]
            omega
          · simp only [hκ₁, ↓reduceIte]
            omega
    refine ⟨fun κ ↦ ?_, fun κ ↦ ?_⟩
    · simp only [Pi.add_apply, Int.cast_id]
      exact ⟨(key κ).1, (key κ).2.2.1⟩
    · simp only [Pi.add_apply, Int.cast_id]
      exact ⟨(key κ).2.2.2, (key κ).2.1⟩

end Box

/-! ### The comb gauge on a torus -/

section Torus

variable {ι : Type*} [LinearOrder ι] {K : ℕ}

/-- **The comb gauge** `h(x) = W(Γ_{y,x})` (I-10-51, L5568–5569): the transport of `W` from `y`
along the comb `Γ_{y,x}` of I-3-89 (I-3-90, L2375–2393) in the order `o` (`axialWord`); the
displacement of each coordinate is its representative of least absolute value
(`ZMod.valMinAbs`; I-3-89 takes `|n_μ| < N_q/2`). -/
noncomputable def combGauge {G : Type*} [Group G] (o : List ι) (y : ι → ZMod K)
    (W : LatticeLink (ι → ZMod K) ι → G) (x : ι → ZMod K) : G :=
  pathHolonomy (Pi.single · 1) W y (axialWord o fun μ ↦ (x μ - y μ).valMinAbs)

/-- `h(y) = 1` (L5570: "The comb from `y` to itself is empty"). -/
@[simp]
theorem combGauge_self {G : Type*} [Group G] (o : List ι) (y : ι → ZMod K)
    (W : LatticeLink (ι → ZMod K) ι → G) : combGauge o y W y = 1 := by
  have h : (fun μ ↦ (y μ - y μ).valMinAbs) = (0 : ι → ℤ) := funext fun μ ↦ by simp
  unfold combGauge
  rw [h, axialWord_zero, pathHolonomy_nil]

/-- **A plaquette of an integer box lies on the reduced box**: if the reduction of every point of
the integer box `∏_μ [lo μ, hi μ]` lies in `S`, a plaquette of `ℤ^ι` whose site and opposite corner
lie in the box, reduced to the torus `(ℤ/M)^ι`, lies on `S` (its four boundary links start in the
reduced box). -/
theorem isOn_torusCast_of_mem_integerBox {M : ℕ} {lo hi : ι → ℤ} {S : Set (ι → ZMod M)}
    (hS : ∀ x ∈ integerBox lo hi, ZMod.torusCast M x ∈ S) {p : LatticePlaquette (ι → ℤ) ι}
    (hp : p.site ∈ integerBox lo hi)
    (hp' : p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox lo hi) :
    (⟨ZMod.torusCast M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
      LatticePlaquette (ι → ZMod M) ι).IsOn (Pi.single · 1) S := by
  have hmem {y : ι → ℤ} (h1 : p.site ≤ y)
      (h2 : y ≤ p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) : y ∈ integerBox lo hi :=
    fun μ ↦ ⟨(hp μ).1.trans (h1 μ), (h2 μ).trans (hp' μ).2⟩
  have hs (μ : ι) : (0 : ι → ℤ) ≤ Pi.single μ 1 := Pi.single_nonneg.2 zero_le_one
  have h1 : p.site + Pi.single p.dir1 1 ∈ integerBox lo hi :=
    hmem (le_add_of_nonneg_right (hs _)) (le_add_of_nonneg_right (hs _))
  have h2 : p.site + Pi.single p.dir2 1 ∈ integerBox lo hi := by
    refine hmem (le_add_of_nonneg_right (hs _)) ?_
    rw [add_right_comm]
    exact le_add_of_nonneg_right (hs _)
  have hc (y : ι → ℤ) (μ : ι) :
      ZMod.torusCast M y + Pi.single μ 1 = ZMod.torusCast M (y + Pi.single μ 1) := by
    rw [map_add, ZMod.torusCast_single]
  refine ⟨Or.inl (hS _ hp), Or.inl ?_, Or.inl ?_, Or.inl (hS _ hp)⟩
  · change ZMod.torusCast M p.site + Pi.single p.dir1 1 ∈ S
    rw [hc]
    exact hS _ h1
  · change ZMod.torusCast M p.site + Pi.single p.dir2 1 ∈ S
    rw [hc]
    exact hS _ h2

variable [NeZero K]

/-- In the chart of a box (I-10-51's proof, L5579: "Use chart coordinates in the containing box"):
for lifts `y`, `m` with `2 |m_μ - y_μ| < K`, the comb gauge at `m` is the transport of the lifted
field along the comb `axialWord o (m - y)` of `ℤ^ι`. -/
theorem combGauge_torusCast {G : Type*} [Group G] (o : List ι)
    (W : LatticeLink (ι → ZMod K) ι → G) {y m : ι → ℤ}
    (h : ∀ μ, 2 * (m μ - y μ).natAbs < K) :
    combGauge o (ZMod.torusCast K y) W (ZMod.torusCast K m) =
      pathHolonomy (Pi.single · 1) (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩) y
        (axialWord o (m - y)) := by
  rw [pathHolonomy_comp_map (ZMod.torusCast K) (ZMod.torusCast_single K), combGauge]
  congr 2
  funext μ
  rw [ZMod.torusCast_apply, ZMod.torusCast_apply, ← Int.cast_sub,
    ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt (h μ), Pi.sub_apply]

variable {A : Type*} [CStarAlgebra A]

/-- **The first bound of (I-10-52)** (Lemma I-10-51, L5560–5612): on a box `Y` of the torus
`(ℤ/K)^ι` (the image of the integer box `[a, b]`; its plaquettes within `ϖ` of `1`), for the comb
gauge `h` from `y ∈ Y` in an order `o = o₁ ++ ν :: o₂` of all directions and a bond
`b = ⟨x, x + e_ν⟩` with endpoints in `Y`, `|W^h(b) - 1| ≤ ϖ ∑_{μ ∈ o₂} |x_μ - y_μ|` (the
source's order is `3, 2, 1`, so `o₂` are the directions `ν' < ν`). The hypothesis
`2 (b_μ - y_μ), 2 (y_μ - a_μ) < K` holds when the sides of the box are less than half the torus
side (L5562–5563). -/
theorem norm_gaugeTransform_combGauge_sub_one_le {o₁ o₂ : List ι} {ν : ι}
    (ho : (o₁ ++ ν :: o₂).Nodup) (ho' : ∀ μ, μ ∈ o₁ ++ ν :: o₂)
    {W : LatticeLink (ι → ZMod K) ι → unitary A} {a b : ι → ℤ} {ϖ : ℝ}
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤ ϖ)
    {y m : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    (hm : m ∈ integerBox a b) (hm' : m + Pi.single ν 1 ∈ integerBox a b) [Finite ι] :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge (o₁ ++ ν :: o₂) (ZMod.torusCast K y) W) W ⟨ZMod.torusCast K m, ν⟩ :
          unitary A) : A) - 1‖ ≤ (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum * ϖ := by
  have hmy : ∀ μ, 2 * (m μ - y μ).natAbs < K := fun μ ↦ by
    have := hK μ
    have := hm μ
    omega
  have hmy' : ∀ μ, 2 * ((m + Pi.single ν 1 : ι → ℤ) μ - y μ).natAbs < K := fun μ ↦ by
    have := hK μ
    have := hm' μ
    omega
  have htgt : LatticeLink.target (Pi.single · 1)
      (⟨ZMod.torusCast K m, ν⟩ : LatticeLink (ι → ZMod K) ι) =
        ZMod.torusCast K (m + Pi.single ν 1) := by
    rw [map_add, ZMod.torusCast_single]
    rfl
  rw [gaugeTransform_apply, htgt]
  dsimp only
  rw [combGauge_torusCast _ W hmy, combGauge_torusCast _ W hmy',
    ← CStarRing.norm_coe_unitary_sub]
  have hend : pathEnd (Pi.single · 1) y (axialWord (o₁ ++ ν :: o₂) (m - y)) = m := by
    rw [pathEnd_axialWord_int ho ho', add_sub_cancel]
  have hstep : pathHolonomy (Pi.single · 1) (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩) y
      (axialWord (o₁ ++ ν :: o₂) (m - y) ++ [(ν, true)]) =
        pathHolonomy (Pi.single · 1) (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩) y
          (axialWord (o₁ ++ ν :: o₂) (m - y)) * W ⟨ZMod.torusCast K m, ν⟩ := by
    rw [pathHolonomy_append, hend, pathHolonomy_singleton]
    rfl
  rw [← hstep, show (m + Pi.single ν 1 - y : ι → ℤ) = (m - y) + Pi.single ν 1 by abel]
  refine norm_pathHolonomy_axialWord_append_sub_le_of_box (fun p hp hp' ↦ ?_) ho hy ?_ ?_
  · rw [plaquetteHolonomy_comp_map (ZMod.torusCast K) (ZMod.torusCast_single K)]
    exact hW p hp hp'
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel]

/-- **(I-10-52)** (L5573–5576, L5613–5616): in three dimensions, with at most `s + 1` sites in
each direction of the box, `|W^h(b) - 1| ≤ min {2 s, |x - y|₁} ϖ`: "At most two coordinates occur
in the sum, each of size at most `s`. Their total is also at most `|x - y|₁`." -/
theorem norm_gaugeTransform_combGauge_sub_one_le_min [Fintype ι] (hd : Fintype.card ι = 3)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {W : LatticeLink (ι → ZMod K) ι → unitary A} {a b : ι → ℤ} {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤ ϖ)
    {s : ℕ} (hs : ∀ μ, b μ - a μ ≤ s)
    {y m : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    (hm : m ∈ integerBox a b) {ν : ι} (hm' : m + Pi.single ν 1 ∈ integerBox a b) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge o (ZMod.torusCast K y) W) W ⟨ZMod.torusCast K m, ν⟩ : unitary A) : A) - 1‖ ≤
      (min (2 * s) (∑ μ, (m μ - y μ).natAbs) : ℕ) * ϖ := by
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem (ho' ν)
  refine (norm_gaugeTransform_combGauge_sub_one_le ho ho' hW hy hK hm hm').trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_min ?_ ?_)) hϖ)
  · have hlen : (o₁ ++ ν :: o₂).length = 3 := by
      rw [← hd, ← List.toFinset_card_of_nodup ho]
      congr 1
      ext μ
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact ho' μ
    have h₂ : o₂.length ≤ 2 := by
      simp only [List.length_append, List.length_cons] at hlen
      omega
    calc (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum ≤ (o₂.map fun μ ↦ (m μ - y μ).natAbs).length • s :=
          List.sum_le_length_nsmul _ _ fun k hk ↦ by
            obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hk
            have := hy μ
            have := hm μ
            have := hs μ
            omega
      _ ≤ 2 * s := by
          rw [List.length_map, smul_eq_mul]
          exact Nat.mul_le_mul_right _ h₂
  · have ho₂ : o₂.Nodup := (List.nodup_cons.1 (List.nodup_append.1 ho).2.1).2
    rw [← List.sum_toFinset _ ho₂]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **The logarithm clause of Lemma I-10-51** (L5577–5578, L5618–5626): if `2 s ϖ < 2`, every bond
value `u = W^h(b)` with endpoints in the box has `|u - 1| ≤ 2 s ϖ < 2`, so `u = e^{i a⁰(b)}` for the
intrinsic logarithm `a⁰(b) = arg u` (`argSelfAdjoint`), with
`|a⁰(b)| = θ(u) ≤ (π / 2) |u - 1| ≤ π s ϖ`. -/
theorem exp_argSelfAdjoint_gaugeTransform_combGauge [Fintype ι] (hd : Fintype.card ι = 3)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {W : LatticeLink (ι → ZMod K) ι → unitary A} {a b : ι → ℤ} {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤ ϖ)
    {s : ℕ} (hs : ∀ μ, b μ - a μ ≤ s) (h2 : 2 * s * ϖ < 2)
    {y m : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    (hm : m ∈ integerBox a b) {ν : ι} (hm' : m + Pi.single ν 1 ∈ integerBox a b) :
    NormedSpace.exp (Complex.I • (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (combGauge o (ZMod.torusCast K y) W) W
          ⟨ZMod.torusCast K m, ν⟩) : A)) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge o (ZMod.torusCast K y) W) W ⟨ZMod.torusCast K m, ν⟩ ∧
      ‖Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (combGauge o (ZMod.torusCast K y) W) W
          ⟨ZMod.torusCast K m, ν⟩)‖ ≤ π * s * ϖ := by
  have h := norm_gaugeTransform_combGauge_sub_one_le_min hd ho ho' hϖ hW hs hy hK hm hm'
  have h2s : ((min (2 * s) (∑ μ, (m μ - y μ).natAbs) : ℕ) : ℝ) * ϖ ≤ 2 * s * ϖ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) hϖ
  refine ⟨exp_I_smul_argSelfAdjoint (h.trans_lt (h2s.trans_lt h2)), ?_⟩
  refine (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans ?_
  nlinarith [pi_pos]

omit [NeZero K] in
/-- **Telescoping in a box**: if every link of `ℤ^ι` with both endpoints in a box carries a unitary
within `η` of `1`, the transport along a word whose sites stay in the box is within `|w| η` of
`1`. -/
theorem norm_pathHolonomy_sub_one_le_of_box {V : LatticeLink (ι → ℤ) ι → unitary A}
    {a b : ι → ℤ} {η : ℝ}
    (hV : ∀ m μ, m ∈ integerBox a b → m + Pi.single μ 1 ∈ integerBox a b →
      ‖((V ⟨m, μ⟩ : unitary A) : A) - 1‖ ≤ η) :
    ∀ (w : List (ι × Bool)) (x : ι → ℤ),
      (∀ k ≤ w.length, pathEnd (Pi.single · 1) x (w.take k) ∈ integerBox a b) →
        ‖((pathHolonomy (Pi.single · 1) V x w : unitary A) : A) - 1‖ ≤ w.length * η := by
  intro w
  induction w with
  | nil => intro x _; simp
  | cons t w ih =>
    intro x hw
    have hx : x ∈ integerBox a b := by simpa using hw 0 (Nat.zero_le _)
    have ht : stepTarget (Pi.single · 1) x t ∈ integerBox a b := by simpa using hw 1 (by simp)
    have hrest := ih (stepTarget (Pi.single · 1) x t) fun k hk ↦ by
      simpa using hw (k + 1) (by simp only [List.length_cons]; omega)
    have hstep : ‖((stepTransport (Pi.single · 1) V x t : unitary A) : A) - 1‖ ≤ η := by
      obtain ⟨μ, c⟩ := t
      cases c
      · simp only [stepTarget, stepTransport, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        rw [CStarRing.norm_coe_unitary_inv_sub_one]
        exact hV _ _ ht (by rwa [sub_add_cancel])
      · simp only [stepTarget, stepTransport, ↓reduceIte] at ht ⊢
        exact hV _ _ hx ht
    rw [pathHolonomy_cons]
    have e1 : ((stepTransport (Pi.single · 1) V x t *
        pathHolonomy (Pi.single · 1) V (stepTarget (Pi.single · 1) x t) w : unitary A) : A) - 1 =
        ((stepTransport (Pi.single · 1) V x t : unitary A) : A) *
          (((pathHolonomy (Pi.single · 1) V (stepTarget (Pi.single · 1) x t) w : unitary A) : A) -
            1) + (((stepTransport (Pi.single · 1) V x t : unitary A) : A) - 1) := by
      simp only [Submonoid.coe_mul]
      noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_coe_unitary_mul]
    simp only [List.length_cons]
    push_cast
    linarith

/-- **The path clause of Lemma I-10-51** (L5579–5581, L5627–5640): in three dimensions, on a box
whose sides are less than half the torus side, with at most `s + 1` sites in each direction and
plaquettes within `ϖ` of `1`, two paths `Γ₁`, `Γ₂` in the box with the same initial and final
points and `ℓ₁`, `ℓ₂` bonds satisfy `|W(Γ₁) - W(Γ₂)| ≤ 2 s ϖ (ℓ₁ + ℓ₂)`: in the comb gauge from
the initial point the gauge factors at the common endpoints cancel, and every bond of either path
is within `2 s ϖ` of `1` by (I-10-52). The paths are read in the chart of the box (words from a
lift `x₀` whose sites stay in `[a, b]`). -/
theorem norm_pathHolonomy_sub_pathHolonomy_le_of_box [Fintype ι] (hd : Fintype.card ι = 3)
    {W : LatticeLink (ι → ZMod K) ι → unitary A} {a b : ι → ℤ} {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤ ϖ)
    {s : ℕ} (hs : ∀ μ, b μ - a μ ≤ s) (hK : ∀ μ, 2 * (b μ - a μ) < K)
    {x₀ : ι → ℤ} {w₁ w₂ : List (ι × Bool)}
    (hw₁ : ∀ k ≤ w₁.length, pathEnd (Pi.single · 1) x₀ (w₁.take k) ∈ integerBox a b)
    (hw₂ : ∀ k ≤ w₂.length, pathEnd (Pi.single · 1) x₀ (w₂.take k) ∈ integerBox a b)
    (hend : pathEnd (Pi.single · 1) x₀ w₁ = pathEnd (Pi.single · 1) x₀ w₂) :
    ‖((pathHolonomy (Pi.single · 1) W (ZMod.torusCast K x₀) w₁ : unitary A) : A) -
        pathHolonomy (Pi.single · 1) W (ZMod.torusCast K x₀) w₂‖ ≤
      2 * s * ϖ * (w₁.length + w₂.length) := by
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun μ ↦ by simp⟩
  have hx₀ : x₀ ∈ integerBox a b := by simpa using hw₁ 0 (Nat.zero_le _)
  have hV : ∀ m μ, m ∈ integerBox a b → m + Pi.single μ 1 ∈ integerBox a b →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge o (ZMod.torusCast K x₀) W ∘ ZMod.torusCast K)
          (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩) ⟨m, μ⟩ : unitary A) : A) - 1‖ ≤
        2 * s * ϖ := by
    intro m μ hm hm'
    have hVm : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge o (ZMod.torusCast K x₀) W ∘ ZMod.torusCast K)
          (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩) ⟨m, μ⟩ =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge o (ZMod.torusCast K x₀) W) W ⟨ZMod.torusCast K m, μ⟩ := by
      simp only [gaugeTransform_apply, LatticeLink.target, Function.comp_apply, map_add,
        ZMod.torusCast_single]
    rw [hVm]
    refine (norm_gaugeTransform_combGauge_sub_one_le_min hd ho ho' hϖ hW hs hx₀
      (fun μ ↦ ?_) hm hm').trans ?_
    · have := hK μ
      have := hx₀ μ
      omega
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) hϖ
  have hgauge : ∀ w, pathHolonomy (Pi.single · 1) W (ZMod.torusCast K x₀) w =
      pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
          (combGauge o (ZMod.torusCast K x₀) W ∘ ZMod.torusCast K)
            (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩)) x₀ w *
        combGauge o (ZMod.torusCast K x₀) W
          (ZMod.torusCast K (pathEnd (Pi.single · 1) x₀ w)) := by
    intro w
    rw [← pathHolonomy_comp_map (ZMod.torusCast K) (ZMod.torusCast_single K),
      pathHolonomy_gaugeTransform]
    simp only [Function.comp_apply, combGauge_self, one_mul, inv_mul_cancel_right]
  rw [hgauge, hgauge, hend]
  have h' := CStarRing.norm_coe_unitary_mul_mul_sub 1
    (combGauge o (ZMod.torusCast K x₀) W (ZMod.torusCast K (pathEnd (Pi.single · 1) x₀ w₂)))
    (pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
          (combGauge o (ZMod.torusCast K x₀) W ∘ ZMod.torusCast K)
            (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩)) x₀ w₁)
    (pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
          (combGauge o (ZMod.torusCast K x₀) W ∘ ZMod.torusCast K)
            (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩)) x₀ w₂)
  simp only [one_mul] at h'
  rw [h']
  have h₁ := norm_pathHolonomy_sub_one_le_of_box hV w₁ x₀ hw₁
  have h₂ := norm_pathHolonomy_sub_one_le_of_box hV w₂ x₀ hw₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
  rw [norm_sub_rev 1]
  nlinarith

end Torus

/-! ### The comb logarithm of an `SU(2)` field is real -/

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {K : ℕ} [NeZero K]

/-- **The comb logarithm is real** (L5577–5578: "`W^h = e^{i a⁰}` for a real bond function
`a⁰`"; `G = SU(2)`, L463): for an `SU(2)` field the bond values `W^h(b)` lie in `SU(2)` and within
`2 s ϖ < 2` of `1`, so the intrinsic logarithm `a⁰(b) = arg W^h(b)` of
`exp_argSelfAdjoint_gaugeTransform_combGauge` is traceless, i.e. `𝔰𝔲(2)`-valued. -/
theorem trace_argSelfAdjoint_gaugeTransform_combGauge_fin_two (hd : Fintype.card ι = 3)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U : LatticeLink (ι → ZMod K) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ} {a b : ι → ℤ}
    {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l))
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ϖ)
    {s : ℕ} (hs : ∀ μ, b μ - a μ ≤ s) (h2 : 2 * s * ϖ < 2)
    {y m : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    (hm : m ∈ integerBox a b) {ν : ι} (hm' : m + Pi.single ν 1 ∈ integerBox a b) :
    (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (combGauge o (ZMod.torusCast K y) fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) ⟨ZMod.torusCast K m, ν⟩) :
          Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
  have h := norm_gaugeTransform_combGauge_sub_one_le_min hd ho ho' hϖ hW hs hy hK hm hm'
  have h2s : ((min (2 * s) (∑ μ, (m μ - y μ).natAbs) : ℕ) : ℝ) * ϖ ≤ 2 * s * ϖ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) hϖ
  have hlt := h.trans_lt (h2s.trans_lt h2)
  have e : combGauge o (ZMod.torusCast K y) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) =
      Matrix.specialUnitaryGroup.toUnitary ∘ combGauge o (ZMod.torusCast K y) U :=
    funext fun x ↦ (map_pathHolonomy U Matrix.specialUnitaryGroup.toUnitary _ _).symm
  rw [e] at hlt ⊢
  simp only [gaugeTransform_apply, Function.comp_apply, ← map_inv, ← map_mul,
    Matrix.specialUnitaryGroup.coe_toUnitary] at hlt ⊢
  refine Matrix.specialUnitaryGroup.trace_argSelfAdjoint_eq_zero_fin_two
    (by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact SetLike.coe_mem _) fun h1 ↦ ?_
  simp only [Matrix.specialUnitaryGroup.coe_toUnitary] at h1
  rw [h1] at hlt
  have e2 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = (-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [neg_smul, two_smul, neg_add]
    abel
  rw [e2, norm_smul, CStarRing.norm_one, mul_one, norm_neg] at hlt
  norm_num at hlt

end SpecialUnitary

/-! ### The comb product for a field with values in units -/

section Product

variable {X ι R : Type*} [AddCommGroup X] [NormedRing R] {e : ι → X}

/-- **Moving a forward step past a word of trivial prefixes, multiplicatively** (the comb product
of the verification of (eq:octet-comb-datum), L40348–40353: "Each remaining bond is consequently
a product of at most `2N` plaquette variables or their inverses. If their distance from `I` is
`ε`, the product is at distance at most …"): for a field `W` with values in the units of a normed
ring, if the transports along all prefixes of `w` from `x` are `1` (the comb gauge) and each
exchange loop `W(z_k; t_k ν) W(z_k; ν t_k)⁻¹` at the `k`-th site `z_k` is within `ε` of `1`, then
`‖W(x; w ν) - 1‖ ≤ (1 + ε)^{|w|} (1 + ‖W(x; ν w) - 1‖) - 1`: `W(x; w ν)` is the product of the
`|w|` exchange loops and `W(x; ν w)`. -/
theorem norm_pathHolonomy_append_true_sub_one_le {W : LatticeLink X ι → Rˣ} {ε : ℝ}
    (hε : 0 ≤ ε) (ν : ι) :
    ∀ (w : List (ι × Bool)) (x : X),
      (∀ k ≤ w.length, pathHolonomy e W x (w.take k) = 1) →
      (∀ (k : ℕ) (hk : k < w.length),
        ‖((pathHolonomy e W (pathEnd e x (w.take k)) [w[k], (ν, true)] *
          (pathHolonomy e W (pathEnd e x (w.take k)) [(ν, true), w[k]])⁻¹ : Rˣ) : R) - 1‖ ≤ ε) →
      ‖((pathHolonomy e W x (w ++ [(ν, true)]) : Rˣ) : R) - 1‖ ≤
        (1 + ε) ^ w.length * (1 + ‖((pathHolonomy e W x ((ν, true) :: w) : Rˣ) : R) - 1‖) - 1
  | [], x, _, _ => by simp
  | b :: w, x, hpre, hloop => by
    have hb : stepTransport e W x b = 1 := by
      have h := hpre 1 (by simp)
      simpa using h
    have hpre' : ∀ k ≤ w.length, pathHolonomy e W (stepTarget e x b) (w.take k) = 1 := by
      intro k hk
      have h := hpre (k + 1) (by simp; omega)
      rwa [List.take_succ_cons, pathHolonomy_cons, hb, one_mul] at h
    have hloop' : ∀ (k : ℕ) (hk : k < w.length),
        ‖((pathHolonomy e W (pathEnd e (stepTarget e x b) (w.take k)) [w[k], (ν, true)] *
          (pathHolonomy e W (pathEnd e (stepTarget e x b) (w.take k)) [(ν, true), w[k]])⁻¹ :
            Rˣ) : R) - 1‖ ≤ ε := by
      intro k hk
      have h := hloop (k + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, pathEnd_cons] using h
    have ih := norm_pathHolonomy_append_true_sub_one_le hε ν w (stepTarget e x b) hpre' hloop'
    have h0 := hloop 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, pathEnd_nil] at h0
    -- `W(x; b ν w) = L₀ W(x; ν b w)` and `W(x; b ν w) = W(x + b; ν w)`
    have e1 : pathHolonomy e W x (b :: (w ++ [(ν, true)])) =
        pathHolonomy e W (stepTarget e x b) (w ++ [(ν, true)]) := by
      rw [pathHolonomy_cons, hb, one_mul]
    have e2 : pathHolonomy e W (stepTarget e x b) ((ν, true) :: w) =
        (pathHolonomy e W x [b, (ν, true)] * (pathHolonomy e W x [(ν, true), b])⁻¹) *
          pathHolonomy e W x ((ν, true) :: b :: w) := by
      have hend : pathEnd e x [b, (ν, true)] = pathEnd e x [(ν, true), b] :=
        pathEnd_eq_of_perm (List.Perm.swap (ν, true) b []) x
      have h1 : pathHolonomy e W x (b :: (ν, true) :: w) =
          pathHolonomy e W x [b, (ν, true)] * pathHolonomy e W (pathEnd e x [b, (ν, true)]) w := by
        rw [show b :: (ν, true) :: w = [b, (ν, true)] ++ w from rfl, pathHolonomy_append]
      have h2 : pathHolonomy e W x ((ν, true) :: b :: w) =
          pathHolonomy e W x [(ν, true), b] *
            pathHolonomy e W (pathEnd e x [(ν, true), b]) w := by
        rw [show (ν, true) :: b :: w = [(ν, true), b] ++ w from rfl, pathHolonomy_append]
      have h3 : pathHolonomy e W (stepTarget e x b) ((ν, true) :: w) =
          pathHolonomy e W x (b :: (ν, true) :: w) := by
        rw [pathHolonomy_cons W x b, hb, one_mul]
      rw [h3, h1, h2, ← hend]
      group
    rw [List.cons_append, e1, List.length_cons]
    refine ih.trans ?_
    rw [e2]
    have hm := norm_mul_sub_one_le_mul_one_add h0 (le_refl
      ‖((pathHolonomy e W x ((ν, true) :: b :: w) : Rˣ) : R) - 1‖)
    rw [← Units.val_mul] at hm
    have hp : (0 : ℝ) ≤ (1 + ε) ^ w.length := by positivity
    have hm' := mul_le_mul_of_nonneg_left (by linarith : 1 + ‖((pathHolonomy e W x [b, (ν, true)] *
      (pathHolonomy e W x [(ν, true), b])⁻¹ * pathHolonomy e W x ((ν, true) :: b :: w) : Rˣ) :
        R) - 1‖ ≤ (1 + ε) * (1 + ‖((pathHolonomy e W x ((ν, true) :: b :: w) : Rˣ) : R) - 1‖))
      hp
    rw [pow_succ]
    nlinarith

end Product

end LatticeGauge
