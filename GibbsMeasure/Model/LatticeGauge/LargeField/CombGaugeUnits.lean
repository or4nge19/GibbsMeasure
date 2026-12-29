/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CombGauge
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The comb gauge of a field of units on a box

YM3_main.tex @5d883a6, verification of (eq:octet-comb-datum) (L40343–40356): "A comb has at most
`3N` edges. Comparing its product with the real comb gives `𝗄(g) ≤ e^{72 (M/L) α₁}`. […] Each
remaining bond is consequently a product of at most `2N` plaquette variables or their inverses. If
their distance from `I` is `ε`, the product is at distance at most `e^{(200/99) N ε} - 1` from `I`."
This is Lemma I-10-51's comb estimate (I-10-52, CombGauge) for a field `W` with values in the
units of a normed ring (the complex field `𝐔 = e^{iηA′} U`): the plaquette variables of the comb
gauge `W^h` are conjugates `h(s) ∂W(p)^{±1} h(s)⁻¹`, with `h(s)` the transport along a prefix of
the comb (`Units.norm_mul_mul_inv_sub_one_le`: `‖u a u⁻¹ - 1‖ ≤ ‖u‖ ‖u⁻¹‖ ‖a - 1‖`).

* `pathHolonomy_pair_mul_inv_eq`: the exchange loop of a step `t` with a forward step `ν` is the
  square at the site (`t` forward), or the square at `x - e_μ` conjugated by the link of `t`
  (`t` backward);
* `norm_mul_pathHolonomy_append_true_mul_inv_sub_one_le`: moving the step `ν` past a word `w`,
  with the result conjugated by `g`, costs `(1 + ε)^{|w|} - 1` if every exchange loop conjugated by
  `g` times the transport along the preceding prefix is within `ε` of `1`;
* `norm_pathHolonomy_le_and_norm_inv_le`: `‖W(x; u)‖, ‖W(x; u)⁻¹‖ ≤ λ^{|u|}` if every step
  transport and its inverse have norm at most `λ`.
-/

@[expose] public section

namespace LatticeGauge

section Exchange

variable {X ι R : Type*} [AddCommGroup X] [NormedRing R] {e : ι → X}

/-- **The exchange loop of a step with a forward step** (the plaquette variables of I-10-49): for a
forward step `t = (μ, true)` it is the square `W(x; μ, ν)` at `x`; for a backward step it is the
square `W(x - e_μ; ν, μ)` conjugated by the transport `W⟨x - e_μ, μ⟩⁻¹` of `t`. -/
theorem pathHolonomy_pair_mul_inv_eq {G : Type*} [Group G] (W : LatticeLink X ι → G) (x : X)
    (μ ν : ι) (b : Bool) :
    pathHolonomy e W x [(μ, b), (ν, true)] * (pathHolonomy e W x [(ν, true), (μ, b)])⁻¹ =
      if b then squareHolonomy e W x μ ν
      else (W ⟨x - e μ, μ⟩)⁻¹ * squareHolonomy e W (x - e μ) ν μ * W ⟨x - e μ, μ⟩ := by
  cases b
  · simp only [pathHolonomy_cons, pathHolonomy_nil, stepTransport, stepTarget, Bool.false_eq_true,
      ↓reduceIte, mul_one, squareHolonomy, sub_add_cancel, add_sub_right_comm]
    group
  · simp only [pathHolonomy_cons, pathHolonomy_nil, stepTransport, stepTarget, ↓reduceIte,
      mul_one, squareHolonomy]
    group

/-- **Moving a forward step past a word, conjugated** (the comb product of L40348–40353 for a field
of units): with `ℓ_k` the exchange loop of the step `ν` with the `k`-th letter of `w` (at the end
of the `k`-th prefix), if every `(g W(x; w_{<k})) ℓ_k (g W(x; w_{<k}))⁻¹` is within `ε` of `1`, then
`g W(x; w ν) W(x; ν w)⁻¹ g⁻¹` is within `(1 + ε)^{|w|} - 1` of `1`: it is the ordered product of
these conjugated loops. -/
theorem norm_mul_pathHolonomy_append_true_mul_inv_sub_one_le {W : LatticeLink X ι → Rˣ} {ε : ℝ}
    (hε : 0 ≤ ε) (ν : ι) :
    ∀ (w : List (ι × Bool)) (x : X) (g : Rˣ),
      (∀ (k : ℕ) (hk : k < w.length),
        ‖((g * pathHolonomy e W x (w.take k) *
          (pathHolonomy e W (pathEnd e x (w.take k)) [w[k], (ν, true)] *
            (pathHolonomy e W (pathEnd e x (w.take k)) [(ν, true), w[k]])⁻¹) *
          (g * pathHolonomy e W x (w.take k))⁻¹ : Rˣ) : R) - 1‖ ≤ ε) →
      ‖((g * (pathHolonomy e W x (w ++ [(ν, true)]) *
          (pathHolonomy e W x ((ν, true) :: w))⁻¹) * g⁻¹ : Rˣ) : R) - 1‖ ≤
        (1 + ε) ^ w.length - 1
  | [], x, g, _ => by simp
  | b :: w, x, g, hloop => by
    have ih := norm_mul_pathHolonomy_append_true_mul_inv_sub_one_le hε ν w (stepTarget e x b)
      (g * stepTransport e W x b) fun k hk ↦ by
        have h := hloop (k + 1) (by simp; omega)
        simpa only [List.take_succ_cons, pathHolonomy_cons, pathEnd_cons, mul_assoc,
          List.getElem_cons_succ] using h
    have h0 := hloop 0 (by simp)
    simp only [List.take_zero, pathHolonomy_nil, mul_one, pathEnd_nil,
      List.getElem_cons_zero] at h0
    have hpt : stepTarget e (stepTarget e x (ν, true)) b =
        stepTarget e (stepTarget e x b) (ν, true) :=
      pathEnd_eq_of_perm (List.Perm.swap b (ν, true) []) x
    have key : g * (pathHolonomy e W x (b :: w ++ [(ν, true)]) *
          (pathHolonomy e W x ((ν, true) :: b :: w))⁻¹) * g⁻¹ =
        ((g * stepTransport e W x b) * (pathHolonomy e W (stepTarget e x b) (w ++ [(ν, true)]) *
          (pathHolonomy e W (stepTarget e x b) ((ν, true) :: w))⁻¹) *
            (g * stepTransport e W x b)⁻¹) *
        (g * (pathHolonomy e W x [b, (ν, true)] * (pathHolonomy e W x [(ν, true), b])⁻¹) *
          g⁻¹) := by
      simp only [List.cons_append, pathHolonomy_cons, pathHolonomy_nil, mul_one, hpt]
      group
    rw [key, Units.val_mul]
    refine (norm_mul_sub_one_le_mul_one_add ih h0).trans (le_of_eq ?_)
    rw [List.length_cons, pow_succ]
    ring

/-- **The norm of a transport**: if every step transport along `u` from `x` and its inverse have
norm at most `λ`, then `‖W(x; u)‖ ≤ λ^{|u|}` and `‖W(x; u)⁻¹‖ ≤ λ^{|u|}` (`‖1‖ = 1`). -/
theorem norm_pathHolonomy_le_and_norm_inv_le [NormOneClass R] {W : LatticeLink X ι → Rˣ}
    {lam : ℝ} :
    ∀ (u : List (ι × Bool)) (x : X),
      (∀ (k : ℕ) (hk : k < u.length),
        ‖((stepTransport e W (pathEnd e x (u.take k)) u[k] : Rˣ) : R)‖ ≤ lam ∧
          ‖(((stepTransport e W (pathEnd e x (u.take k)) u[k])⁻¹ : Rˣ) : R)‖ ≤ lam) →
      ‖((pathHolonomy e W x u : Rˣ) : R)‖ ≤ lam ^ u.length ∧
        ‖(((pathHolonomy e W x u)⁻¹ : Rˣ) : R)‖ ≤ lam ^ u.length
  | [], x, _ => by simp
  | s :: u, x, h => by
    have ih := norm_pathHolonomy_le_and_norm_inv_le u (stepTarget e x s) fun k hk ↦ by
      have h' := h (k + 1) (by simp; omega)
      simpa only [List.take_succ_cons, pathEnd_cons, List.getElem_cons_succ] using h'
    have h0 := h 0 (by simp)
    simp only [List.take_zero, pathEnd_nil, List.getElem_cons_zero] at h0
    have hl : 0 ≤ lam := (norm_nonneg _).trans h0.1
    rw [pathHolonomy_cons, List.length_cons, pow_succ']
    constructor
    · rw [Units.val_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul h0.1 ih.1 (norm_nonneg _) hl)
    · rw [mul_inv_rev, Units.val_mul, mul_comm lam]
      exact (norm_mul_le _ _).trans (mul_le_mul ih.2 h0.2 (norm_nonneg _) (pow_nonneg hl _))

end Exchange

/-! ### The comb of a field of units inside a box of `ℤ^ι` -/

section Box

variable {ι R : Type*} [LinearOrder ι] [NormedRing R] [NormOneClass R]
  {W : LatticeLink (ι → ℤ) ι → Rˣ} {a b : ι → ℤ} {δ : ℝ}

omit [NormOneClass R] in
/-- The sites of an axial word from a point of a box to a point of the box lie in the box. -/
theorem pathEnd_take_axialWord_mem_integerBox {o : List ι} (ho : o.Nodup) {y n : ι → ℤ}
    (hy : y ∈ integerBox a b) (hn : y + n ∈ integerBox a b) (j : ℕ) :
    pathEnd (Pi.single · 1) y ((axialWord o n).take j) ∈ integerBox a b := by
  obtain ⟨d, hd, hend⟩ := exists_pathEnd_take_axialWord y ho n j
  rw [hend]
  intro κ
  have h₁ := hy κ
  have h₂ := hn κ
  have h₃ := hd κ
  simp only [Pi.add_apply, Int.cast_id] at h₂ ⊢
  rcases le_total 0 (n κ) with h | h
  · simp only [min_eq_left h, max_eq_right h] at h₃
    omega
  · simp only [min_eq_right h, max_eq_left h] at h₃
    omega

omit [NormOneClass R] in
/-- **The step transports of an axial word inside a box are bounded** by a bound `λ` of the links
of the box and of their inverses. -/
theorem norm_stepTransport_axialWord_le_of_box {lam : ℝ}
    (hlam : ∀ l : LatticeLink (ι → ℤ) ι, l.site ∈ integerBox a b →
      l.site + Pi.single l.dir 1 ∈ integerBox a b →
        ‖(W l : R)‖ ≤ lam ∧ ‖(((W l)⁻¹ : Rˣ) : R)‖ ≤ lam)
    {o : List ι} (ho : o.Nodup) {y n : ι → ℤ} (hy : y ∈ integerBox a b)
    (hn : y + n ∈ integerBox a b) (k : ℕ) (hk : k < (axialWord o n).length) :
    ‖((stepTransport (Pi.single · 1) W (pathEnd (Pi.single · 1) y ((axialWord o n).take k))
        (axialWord o n)[k] : Rˣ) : R)‖ ≤ lam ∧
      ‖(((stepTransport (Pi.single · 1) W (pathEnd (Pi.single · 1) y ((axialWord o n).take k))
        (axialWord o n)[k])⁻¹ : Rˣ) : R)‖ ≤ lam := by
  have h₀ := pathEnd_take_axialWord_mem_integerBox ho hy hn k
  have h₁ := pathEnd_take_axialWord_mem_integerBox ho hy hn (k + 1)
  have hend : pathEnd (Pi.single · 1) y ((axialWord o n).take (k + 1)) =
      stepTarget (Pi.single · 1) (pathEnd (Pi.single · 1) y ((axialWord o n).take k))
        (axialWord o n)[k] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, pathEnd_append,
      pathEnd_cons, pathEnd_nil]
  rw [hend] at h₁
  generalize pathEnd (Pi.single · 1) y ((axialWord o n).take k) = z at h₀ h₁ ⊢
  generalize (axialWord o n)[k] = t at h₁ ⊢
  obtain ⟨μ, c⟩ := t
  cases c
  · simp only [stepTarget, stepTransport, Bool.false_eq_true, ↓reduceIte, inv_inv] at h₁ ⊢
    have h := hlam ⟨z - Pi.single μ 1, μ⟩ h₁ (by simpa using h₀)
    exact ⟨h.2, h.1⟩
  · simp only [stepTarget, stepTransport, ↓reduceIte] at h₁ ⊢
    exact hlam ⟨z, μ⟩ h₀ h₁

/-- **A square of a field of units inside a box**: if the plaquettes of the box are within
`δ < 1` of `1`, so is every square with its corners in the box, up to `δ/(1 - δ)` (the inverse of
a plaquette variable, `Units.norm_inv_sub_one_le`). -/
theorem norm_squareHolonomy_units_sub_one_le_of_box
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Rˣ) : R) - 1‖ ≤ δ) (hδ : δ < 1)
    {w : ι → ℤ} {α β : ι} (hαβ : α ≠ β) (hw : w ∈ integerBox a b)
    (hw' : w + Pi.single α 1 + Pi.single β 1 ∈ integerBox a b) :
    ‖((squareHolonomy (Pi.single · 1) W w α β : Rˣ) : R) - 1‖ ≤ δ / (1 - δ) := by
  rcases hαβ.lt_or_gt with h | h
  · have h1 := hW ⟨w, α, β, h⟩ hw hw'
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h1
    refine h1.trans ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [squareHolonomy_swap]
    refine Units.norm_inv_sub_one_le _ (hW ⟨w, β, α, h⟩ hw ?_) hδ
    dsimp only
    rw [add_right_comm]
    exact hw'

omit [NormOneClass R] in
/-- The sites of the part of the comb `Γ_{y,y+n}` after the directions `o₁ ++ [ν]`, and their
translates by `e_ν`, lie in a box containing `y`, `y + n` and `y + n + e_ν`. -/
theorem pathEnd_take_axialWord_suffix_mem_integerBox {o₁ o₂ : List ι} {ν : ι}
    (ho : (o₁ ++ ν :: o₂).Nodup) {y n : ι → ℤ} (hy : y ∈ integerBox a b)
    (hn : y + n ∈ integerBox a b) (hn' : y + n + Pi.single ν 1 ∈ integerBox a b) (j : ℕ) :
    pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) y (axialWord o₁ n))
        (List.replicate (n ν).natAbs (ν, decide (0 ≤ n ν)))) ((axialWord o₂ n).take j) ∈
        integerBox a b ∧
      pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1)
        (pathEnd (Pi.single · 1) y (axialWord o₁ n))
          (List.replicate (n ν).natAbs (ν, decide (0 ≤ n ν)))) ((axialWord o₂ n).take j) +
            Pi.single ν 1 ∈ integerBox a b := by
  classical
  obtain ⟨ho₁, ho₂', hdisj⟩ := List.nodup_append.1 ho
  obtain ⟨hν₂, ho₂⟩ := List.nodup_cons.1 ho₂'
  have hν₁ : ν ∉ o₁ := fun h ↦ hdisj _ h _ List.mem_cons_self rfl
  have hne₂ : ∀ μ ∈ o₂, μ ≠ ν := fun μ hμ h ↦ hν₂ (h ▸ hμ)
  set z := pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) y (axialWord o₁ n))
    (List.replicate (n ν).natAbs (ν, decide (0 ≤ n ν))) with hzdef
  have hR1 : List.replicate (n ν).natAbs (ν, decide (0 ≤ n ν)) = axialWord [ν] n := by
    simp [axialWord]
  have hz : ∀ κ, z κ = y κ + (if κ ∈ o₁ then n κ else 0) + if κ = ν then n κ else 0 := by
    intro κ
    rw [hzdef, hR1, pathEnd_axialWord_apply (List.nodup_singleton ν),
      pathEnd_axialWord_apply ho₁]
    simp
  set n₂ : ι → ℤ := fun κ ↦ if κ ∈ o₂ then n κ else 0 with hn₂
  have hB₂ : axialWord o₂ n = axialWord o₂ n₂ := axialWord_congr fun μ hμ ↦ by simp [hn₂, hμ]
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

/-- **The comb estimate for a field of units on a box of `ℤ^ι`** (Lemma I-10-51's (I-10-52) for
complex fields; the verification of (eq:octet-comb-datum), L40343–40356): for the comb
`Γ_{y,x} = axialWord o n`, `x = y + n`, in an order `o = o₁ ++ ν :: o₂` and the bond
`b = ⟨x, x + e_ν⟩`, if `y`, `x`, `x + e_ν` lie in a box whose plaquettes are within `δ < 1` of `1`
and whose links and their inverses have norm at most `λ ≥ 1`, then
`|W(Γ_{y,x} ∪ b) W(Γ_{y,x+e_ν})⁻¹ - 1| ≤ (1 + λ^{2|Γ_{y,x}|} δ/(1 - δ))^{∑_{μ ∈ o₂} |n_μ|} - 1`:
the product of the `∑_{μ ∈ o₂} |n_μ|` exchanged plaquette variables, each conjugated by the
transport along a prefix of the comb (`𝗄 ≤ λ^{2|Γ|}`). -/
theorem norm_pathHolonomy_axialWord_append_mul_inv_sub_one_le_of_box
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Rˣ) : R) - 1‖ ≤ δ) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1) {lam : ℝ}
    (hlam : ∀ l : LatticeLink (ι → ℤ) ι, l.site ∈ integerBox a b →
      l.site + Pi.single l.dir 1 ∈ integerBox a b →
        ‖(W l : R)‖ ≤ lam ∧ ‖(((W l)⁻¹ : Rˣ) : R)‖ ≤ lam) (hlam1 : 1 ≤ lam)
    {o₁ o₂ : List ι} {ν : ι} (ho : (o₁ ++ ν :: o₂).Nodup) {y n : ι → ℤ}
    (hy : y ∈ integerBox a b) (hn : y + n ∈ integerBox a b)
    (hn' : y + n + Pi.single ν 1 ∈ integerBox a b) :
    ‖((pathHolonomy (Pi.single · 1) W y (axialWord (o₁ ++ ν :: o₂) n ++ [(ν, true)]) *
        (pathHolonomy (Pi.single · 1) W y (axialWord (o₁ ++ ν :: o₂) (n + Pi.single ν 1)))⁻¹ :
          Rˣ) : R) - 1‖ ≤
      (1 + lam ^ (2 * (axialWord (o₁ ++ ν :: o₂) n).length) * (δ / (1 - δ))) ^
        (o₂.map fun μ ↦ (n μ).natAbs).sum - 1 := by
  classical
  obtain ⟨ho₁, ho₂', hdisj⟩ := List.nodup_append.1 ho
  obtain ⟨hν₂, ho₂⟩ := List.nodup_cons.1 ho₂'
  have hν₁ : ν ∉ o₁ := fun h ↦ hdisj _ h _ List.mem_cons_self rfl
  have hne₁ : ∀ μ ∈ o₁, μ ≠ ν := fun μ hμ h ↦ hν₁ (h ▸ hμ)
  have hne₂ : ∀ μ ∈ o₂, μ ≠ ν := fun μ hμ h ↦ hν₂ (h ▸ hμ)
  -- the transports along the prefixes of the comb
  have hpre : ∀ m, ‖((pathHolonomy (Pi.single · 1) W y
      ((axialWord (o₁ ++ ν :: o₂) n).take m) : Rˣ) : R)‖ ≤
        lam ^ (axialWord (o₁ ++ ν :: o₂) n).length ∧
      ‖(((pathHolonomy (Pi.single · 1) W y ((axialWord (o₁ ++ ν :: o₂) n).take m))⁻¹ :
        Rˣ) : R)‖ ≤ lam ^ (axialWord (o₁ ++ ν :: o₂) n).length := by
    intro m
    have h := norm_pathHolonomy_le_and_norm_inv_le (e := (Pi.single · (1 : ℤ))) (W := W)
      ((axialWord (o₁ ++ ν :: o₂) n).take m) y fun j hj ↦ by
        have hj' : j < m ∧ j < (axialWord (o₁ ++ ν :: o₂) n).length := by
          simp only [List.length_take] at hj
          omega
        simp only [List.take_take, List.getElem_take, min_eq_left hj'.1.le]
        exact norm_stepTransport_axialWord_le_of_box hlam ho hy hn j hj'.2
    have hle := pow_le_pow_right₀ hlam1 (List.length_take_le' m (axialWord (o₁ ++ ν :: o₂) n))
    exact ⟨h.1.trans hle, h.2.trans hle⟩
  have hP : axialWord o₁ (n + Pi.single ν 1) = axialWord o₁ n :=
    axialWord_congr fun μ hμ ↦ by simp [Pi.single_eq_of_ne (hne₁ μ hμ)]
  have hB : axialWord o₂ (n + Pi.single ν 1) = axialWord o₂ n :=
    axialWord_congr fun μ hμ ↦ by simp [Pi.single_eq_of_ne (hne₂ μ hμ)]
  have hsplit (m : ι → ℤ) : axialWord (o₁ ++ ν :: o₂) m = axialWord o₁ m ++
      (List.replicate (m ν).natAbs (ν, decide (0 ≤ m ν)) ++ axialWord o₂ m) := by
    rw [axialWord_append]
    rfl
  have hnν : (n + Pi.single ν 1 : ι → ℤ) ν = n ν + 1 := by simp
  have hgeo := pathEnd_take_axialWord_suffix_mem_integerBox ho hy hn hn'
  have hlen0 : (axialWord (o₁ ++ ν :: o₂) n).length = (axialWord o₁ n).length +
      ((List.replicate (n ν).natAbs (ν, decide (0 ≤ n ν))).length +
        (axialWord o₂ n).length) := by
    rw [hsplit n, List.length_append, List.length_append]
  rw [hlen0] at hpre ⊢
  rw [hsplit n] at hpre
  rw [hsplit n, hsplit (n + Pi.single ν 1), hP, hB, hnν]
  obtain ⟨hR, hRe⟩ := pathHolonomy_replicate_append_true (e := (Pi.single · (1 : ℤ))) W
    (pathEnd (Pi.single · 1) y (axialWord o₁ n)) ν (n ν)
  have hlen : (axialWord o₂ n).length = (o₂.map fun μ ↦ (n μ).natAbs).sum := length_axialWord _ _
  rw [← hlen]
  set P := axialWord o₁ n with hPdef
  set B := axialWord o₂ n with hBdef
  set R := List.replicate (n ν).natAbs (ν, decide (0 ≤ n ν)) with hRdef
  set R' := List.replicate (n ν + 1).natAbs (ν, decide (0 ≤ n ν + 1))
  set y₁ := pathEnd (Pi.single · 1) y P
  set z := pathEnd (Pi.single · 1) y₁ R with hzdef
  set Λ := lam ^ (P.length + (R.length + B.length)) with hΛ
  have eL : pathHolonomy (Pi.single · 1) W y (P ++ (R ++ B) ++ [(ν, true)]) =
      pathHolonomy (Pi.single · 1) W y P * pathHolonomy (Pi.single · 1) W y₁ R *
        pathHolonomy (Pi.single · 1) W z (B ++ [(ν, true)]) := by
    rw [List.append_assoc, List.append_assoc, pathHolonomy_append, pathHolonomy_append,
      mul_assoc]
  have eR : pathHolonomy (Pi.single · 1) W y (P ++ (R' ++ B)) =
      pathHolonomy (Pi.single · 1) W y P * pathHolonomy (Pi.single · 1) W y₁ R *
        pathHolonomy (Pi.single · 1) W z ((ν, true) :: B) := by
    rw [pathHolonomy_append, pathHolonomy_append, ← hR, ← hRe]
    simp only [pathHolonomy_append, pathEnd_append, pathHolonomy_cons, pathHolonomy_nil,
      pathEnd_cons, pathEnd_nil, mul_one, mul_assoc, ← hzdef]
  rw [eL, eR]
  set c := pathHolonomy (Pi.single · 1) W y P * pathHolonomy (Pi.single · 1) W y₁ R with hc
  have e3 : c * pathHolonomy (Pi.single · 1) W z (B ++ [(ν, true)]) *
      (c * pathHolonomy (Pi.single · 1) W z ((ν, true) :: B))⁻¹ =
        c * (pathHolonomy (Pi.single · 1) W z (B ++ [(ν, true)]) *
          (pathHolonomy (Pi.single · 1) W z ((ν, true) :: B))⁻¹) * c⁻¹ := by
    group
  rw [e3, two_mul, pow_add, ← hΛ]
  have hε : 0 ≤ Λ * Λ * (δ / (1 - δ)) := by
    have : 0 ≤ Λ := pow_nonneg (by linarith) _
    have : 0 ≤ δ / (1 - δ) := div_nonneg hδ0 (by linarith)
    positivity
  refine norm_mul_pathHolonomy_append_true_mul_inv_sub_one_le hε ν B z c fun k hk ↦ ?_
  have hdk (j : ℕ) : c * pathHolonomy (Pi.single · 1) W z (B.take j) =
      pathHolonomy (Pi.single · 1) W y ((P ++ (R ++ B)).take (P.length + (R.length + j))) := by
    rw [List.take_length_add_append, List.take_length_add_append, pathHolonomy_append,
      pathHolonomy_append, hc, mul_assoc]
  have hd := hpre (P.length + (R.length + k))
  rw [← hdk] at hd
  have hd1 := hpre (P.length + (R.length + (k + 1)))
  have hst : pathHolonomy (Pi.single · 1) W z (B.take (k + 1)) =
      pathHolonomy (Pi.single · 1) W z (B.take k) *
        stepTransport (Pi.single · 1) W (pathEnd (Pi.single · 1) z (B.take k)) B[k] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, pathHolonomy_append,
      pathHolonomy_singleton]
  rw [← hdk, hst, ← mul_assoc] at hd1
  have hg := hgeo k
  have hg1 := hgeo (k + 1)
  have hend : pathEnd (Pi.single · 1) z (B.take (k + 1)) =
      stepTarget (Pi.single · 1) (pathEnd (Pi.single · 1) z (B.take k)) B[k] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, pathEnd_append,
      pathEnd_cons, pathEnd_nil]
  rw [hend] at hg1
  have hBk : B[k].1 ≠ ν := hne₂ _ (mem_axialWord.1 (List.getElem_mem hk)).1
  have hΛ0 : 0 ≤ Λ := pow_nonneg (by linarith) _
  generalize c * pathHolonomy (Pi.single · 1) W z (B.take k) = d at hd hd1 ⊢
  generalize pathEnd (Pi.single · 1) z (B.take k) = w at hg hg1 hd1 ⊢
  generalize B[k] = t at hg1 hd1 hBk ⊢
  obtain ⟨μ, s⟩ := t
  rw [pathHolonomy_pair_mul_inv_eq]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have e : d * ((W ⟨w - Pi.single μ 1, μ⟩)⁻¹ *
        squareHolonomy (Pi.single · 1) W (w - Pi.single μ 1) ν μ * W ⟨w - Pi.single μ 1, μ⟩) *
          d⁻¹ = (d * stepTransport (Pi.single · 1) W w (μ, false)) *
            squareHolonomy (Pi.single · 1) W (w - Pi.single μ 1) ν μ *
              (d * stepTransport (Pi.single · 1) W w (μ, false))⁻¹ := by
      simp only [stepTransport, Bool.false_eq_true, ↓reduceIte]
      group
    rw [e]
    simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at hg1
    have hsq := norm_squareHolonomy_units_sub_one_le_of_box hW hδ (Ne.symm hBk) hg1.1
      (by rw [add_right_comm, sub_add_cancel]; exact hg.2)
    rw [Units.val_mul, Units.val_mul]
    refine (Units.norm_mul_mul_inv_sub_one_le _ _).trans ?_
    exact mul_le_mul (mul_le_mul hd1.1 hd1.2 (norm_nonneg _) hΛ0) hsq (norm_nonneg _)
      (mul_nonneg hΛ0 hΛ0)
  · simp only [↓reduceIte]
    simp only [stepTarget, ↓reduceIte] at hg1
    have hsq := norm_squareHolonomy_units_sub_one_le_of_box hW hδ hBk hg.1 hg1.2
    rw [Units.val_mul, Units.val_mul]
    refine (Units.norm_mul_mul_inv_sub_one_le _ _).trans ?_
    exact mul_le_mul (mul_le_mul hd.1 hd.2 (norm_nonneg _) hΛ0) hsq (norm_nonneg _)
      (mul_nonneg hΛ0 hΛ0)

end Box

/-! ### The comb gauge of a field of units on a torus -/

section Torus

variable {ι R : Type*} [LinearOrder ι] [NormedRing R] [NormOneClass R] {K : ℕ} [NeZero K]

/-- **(I-10-52) for a field of units on a torus** (Lemma I-10-51 for complex fields; the comb
bound of (eq:octet-comb-datum), L40343–40356): on the image of an integer box `[a, b]` of the torus
`(ℤ/K)^ι` whose plaquettes are within `δ < 1` of `1` and whose links and their inverses have norm
at most `λ ≥ 1`, for the comb gauge `h` from `y` in an order `o = o₁ ++ ν :: o₂` of all directions
and a bond `b = ⟨x, x + e_ν⟩` with endpoints in the box,
`|W^h(b) - 1| ≤ (1 + λ^{2|Γ_{y,x}|} δ/(1 - δ))^{∑_{μ ∈ o₂} |x_μ - y_μ|} - 1`. -/
theorem norm_gaugeTransform_combGauge_units_sub_one_le {o₁ o₂ : List ι} {ν : ι}
    (ho : (o₁ ++ ν :: o₂).Nodup) (ho' : ∀ μ, μ ∈ o₁ ++ ν :: o₂)
    {W : LatticeLink (ι → ZMod K) ι → Rˣ} {a b : ι → ℤ} {δ lam : ℝ}
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : Rˣ) : R) - 1‖ ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hlam : ∀ l : LatticeLink (ι → ℤ) ι, l.site ∈ integerBox a b →
      l.site + Pi.single l.dir 1 ∈ integerBox a b →
        ‖(W ⟨ZMod.torusCast K l.site, l.dir⟩ : R)‖ ≤ lam ∧
          ‖(((W ⟨ZMod.torusCast K l.site, l.dir⟩)⁻¹ : Rˣ) : R)‖ ≤ lam) (hlam1 : 1 ≤ lam)
    {y m : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    (hm : m ∈ integerBox a b) (hm' : m + Pi.single ν 1 ∈ integerBox a b) [Finite ι] :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge (o₁ ++ ν :: o₂) (ZMod.torusCast K y) W) W ⟨ZMod.torusCast K m, ν⟩ :
          Rˣ) : R) - 1‖ ≤
      (1 + lam ^ (2 * (axialWord (o₁ ++ ν :: o₂) (m - y)).length) * (δ / (1 - δ))) ^
        (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum - 1 := by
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
  rw [combGauge_torusCast _ W hmy, combGauge_torusCast _ W hmy']
  have hend : pathEnd (Pi.single · 1) y (axialWord (o₁ ++ ν :: o₂) (m - y)) = m := by
    rw [pathEnd_axialWord_int ho ho', add_sub_cancel]
  have hstep : pathHolonomy (Pi.single · 1) (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩) y
      (axialWord (o₁ ++ ν :: o₂) (m - y) ++ [(ν, true)]) =
        pathHolonomy (Pi.single · 1) (fun l ↦ W ⟨ZMod.torusCast K l.site, l.dir⟩) y
          (axialWord (o₁ ++ ν :: o₂) (m - y)) * W ⟨ZMod.torusCast K m, ν⟩ := by
    rw [pathHolonomy_append, hend, pathHolonomy_singleton]
    rfl
  rw [← hstep, show (m + Pi.single ν 1 - y : ι → ℤ) = (m - y) + Pi.single ν 1 by abel]
  have hm₀ : y + (m - y) ∈ integerBox a b := by rwa [add_sub_cancel]
  have hm₁ : y + (m - y) + Pi.single ν 1 ∈ integerBox a b := by rwa [add_sub_cancel]
  refine norm_pathHolonomy_axialWord_append_mul_inv_sub_one_le_of_box (fun p hp hp' ↦ ?_) hδ0 hδ
    (fun l hl hl' ↦ hlam l hl hl') hlam1 ho hy hm₀ hm₁
  rw [plaquetteHolonomy_comp_map (ZMod.torusCast K) (ZMod.torusCast_single K)]
  exact hW p hp hp'

end Torus

end LatticeGauge
