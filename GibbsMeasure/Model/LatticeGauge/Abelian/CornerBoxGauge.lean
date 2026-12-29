/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage

/-!
# The axial gauge of a box for real fields: the linear bound

The abelian form of the axial gauge of a box (`exists_cornerBoxAxialGauge`,
`norm_sub_one_le_of_cornerBoxTransport_eq_one`), with the exact exchange count. On the torus
`(ℤ/n)^ι`, `d = #ι`, fix an order `o` of the directions and the box of side `ℓ ≤ n` (`ℓ` sites per
side) with corner `c` (`cornerBoxSite`); its plaquettes are `LatticePlaquette.InCornerBox`.

* `exists_pathSum_sub_gradient_cornerBox_eq_zero`: every real field `A` is a gradient away from the
  axial gauge of the box: `∑_{Γ(c, x)} (A - ∇χ) = 0` along the axial contour `Γ(c, x)` from the
  corner to every site `x` of the box, with `χ(c) = 0` (`χ(x) = ∑_{Γ(c, x)} A`).
* `abs_le_of_pathSum_cornerBox_eq_zero`: in that gauge, if every plaquette of the box has
  `|curl A| ≤ δ`, every link of the box has `|A| ≤ (d - 1)(ℓ - 1) δ`. The contours to the two ends
  of a link along `μ` differ by moving the step along `μ` past the steps along the directions after
  `μ` in `o`, at most `(d - 1)(ℓ - 1)` of them, one curl of the box each
  (`abs_pathSum_cons_sub_append_le_of_forall_take`, `pathSum_pair_true_sub_of_lt`).
* `exists_abs_sub_gradient_le_of_cornerBox`: both together, `|A - ∇χ| ≤ (d - 1)(ℓ - 1) δ` on the
  links of the box (`curl ∇χ = 0`).

For `d = 3` the bound is `2 s δ` for a box of side length `s = ℓ - 1` in lattice units: the bound
`‖A₀ - dλ‖_{∞,W} ≤ 2 s_W ‖dA₀‖_{∞,W}` for the fixed-order rectilinear paths of a box `W` in the
proof of FBM1 Proposition 6.2 (QED3.tex 31a47c5 `prop:determinant-small-field-gain`,
l.8466–8478, mesh-normalized there).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*}

/-! ### Moving a step past a word, with the curls along the way -/

section Swap

variable {X : Type*} [AddCommGroup X] {e : ι → X} {A : LatticeLink X ι → ℝ}

/-- **Moving one step past a word, localized** (the abelian form of
`norm_pathHolonomy_cons_sub_append_le_of_forall_take`): if exchanging the step `a` with the
`k`-th letter of `w`, at the site reached by the first `k` letters, changes the path sum by at
most `δ`, then moving `a` past `w` changes it by at most `|w| δ`. -/
theorem abs_pathSum_cons_sub_append_le_of_forall_take {δ : ℝ} (a : ι × Bool)
    (w : List (ι × Bool)) (x : X)
    (h : ∀ (k : ℕ) (hk : k < w.length),
      |pathSum e A (pathEnd e x (w.take k)) [a, w[k]] -
        pathSum e A (pathEnd e x (w.take k)) [w[k], a]| ≤ δ) :
    |pathSum e A x (a :: w) - pathSum e A x (w ++ [a])| ≤ w.length * δ := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    have hend : pathEnd e x [a, b] = pathEnd e x [b, a] :=
      pathEnd_eq_of_perm (List.Perm.swap b a []) x
    have h₁ : pathSum e A x (a :: b :: w) - pathSum e A x (b :: a :: w) =
        pathSum e A x [a, b] - pathSum e A x [b, a] := by
      rw [show a :: b :: w = [a, b] ++ w from rfl, show b :: a :: w = [b, a] ++ w from rfl,
        pathSum_append, pathSum_append, hend]
      ring
    have h₂ : pathSum e A x (b :: a :: w) - pathSum e A x (b :: (w ++ [a])) =
        pathSum e A (stepTarget e x b) (a :: w) -
          pathSum e A (stepTarget e x b) (w ++ [a]) := by
      rw [pathSum_cons A x b (a :: w), pathSum_cons A x b (w ++ [a])]
      ring
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, pathEnd_nil] at h0
    have hih := ih (stepTarget e x b) fun k hk ↦ by
      have hk' := h (k + 1) (by simp [hk])
      simp only [List.getElem_cons_succ, List.take_succ_cons, pathEnd_cons] at hk'
      exact hk'
    have hsplit : pathSum e A x (a :: b :: w) - pathSum e A x ((b :: w) ++ [a]) =
        (pathSum e A x [a, b] - pathSum e A x [b, a]) +
          (pathSum e A (stepTarget e x b) (a :: w) -
            pathSum e A (stepTarget e x b) (w ++ [a])) := by
      rw [List.cons_append]
      linarith
    rw [hsplit, List.length_cons]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

variable [LinearOrder ι] in
/-- **Exchanging two forward steps** along `μ < ν` changes the path sum by the curl of the
plaquette they span. -/
theorem pathSum_pair_true_sub_of_lt {μ ν : ι} (h : μ < ν) (x : X) :
    pathSum e A x [(μ, true), (ν, true)] - pathSum e A x [(ν, true), (μ, true)] =
      curl e A ⟨x, μ, ν, h⟩ := by
  simp only [pathSum_cons, pathSum_nil, stepTarget, ↓reduceIte, add_zero, curl_apply]
  ring

end Swap

/-! ### The axial gauge of a box -/

section CornerBox

variable [DecidableEq ι] {n : ℕ}

/-- **The abelian axial gauge of a box.** If `ℓ ≤ n`, every real field is a gradient away from
one whose path sum along the axial contour from the corner `c` to every site of the box of side
`ℓ` vanishes, with a potential vanishing at `c`. -/
theorem exists_pathSum_sub_gradient_cornerBox_eq_zero [Finite ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ℓ : ℕ} (hℓ : ℓ ≤ n) (c : ι → ZMod n)
    (A : LatticeLink (ι → ZMod n) ι → ℝ) :
    ∃ χ : (ι → ZMod n) → ℝ, χ c = 0 ∧ ∀ i : ι → Fin ℓ,
      pathSum (Pi.single · 1) (A - gradient (Pi.single · 1) χ) c
        (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) = 0 := by
  set χ : (ι → ZMod n) → ℝ := fun x ↦ pathSum (Pi.single · 1) A c
    (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) with hχ
  have hχc : χ c = 0 := by
    have h0 : (fun μ ↦ (((c μ - c μ).val : ℕ) : ℤ)) = 0 := by
      funext μ
      simp
    simp only [hχ, h0, axialWord_zero, pathSum_nil]
  refine ⟨χ, hχc, fun i ↦ ?_⟩
  have hw : (fun μ ↦ (((cornerBoxSite c i μ - c μ).val : ℕ) : ℤ)) = fun μ ↦ ((i μ : ℕ) : ℤ) := by
    funext μ
    simp only [cornerBoxSite, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt ((i μ).2.trans_le hℓ)]
  have hχi : χ (cornerBoxSite c i) =
      pathSum (Pi.single · 1) A c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) := by
    rw [hχ]
    dsimp only
    rw [hw]
  have hs : pathSum (Pi.single · 1) (A - gradient (Pi.single · 1) χ) c
      (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) =
      pathSum (Pi.single · 1) A c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) -
        pathSum (Pi.single · 1) (gradient (Pi.single · 1) χ) c
          (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) :=
    map_sub (pathSumₗ ℝ (Pi.single · 1) c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ))) A _
  rw [hs, pathSum_gradient, pathEnd_cornerBoxTransport ho ho', hχi, hχc]
  ring

variable [Fintype ι] [LinearOrder ι]

/-- **Links of the box in its abelian axial gauge.** If the path sum along the axial contour from
the corner to every site of the box of side `ℓ` vanishes and every plaquette of the box has
`|curl A| ≤ δ`, then every link of the box has `|A| ≤ (d - 1)(ℓ - 1) δ`: the step along `μ` moves
past the steps along the directions after `μ` in `o`, one curl each. -/
theorem abs_le_of_pathSum_cornerBox_eq_zero {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ℓ : ℕ} {c : ι → ZMod n} {A : LatticeLink (ι → ZMod n) ι → ℝ} {δ : ℝ}
    (hA : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      |curl (Pi.single · 1) A p| ≤ δ) (hδ : 0 ≤ δ)
    (hT : ∀ i : ι → Fin ℓ,
      pathSum (Pi.single · 1) A c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) = 0)
    (i : ι → Fin ℓ) {μ : ι} (h : (i μ : ℕ) + 1 < ℓ) :
    |A ⟨cornerBoxSite c i, μ⟩| ≤ ((Fintype.card ι : ℝ) - 1) * ((ℓ : ℝ) - 1) * δ := by
  set e : ι → ι → ZMod n := (Pi.single · 1)
  set x := cornerBoxSite c i
  set i' := update i μ ⟨i μ + 1, h⟩
  set m : ι → ℤ := fun ν ↦ ((i ν : ℕ) : ℤ)
  have hm' : (fun ν ↦ ((i' ν : ℕ) : ℤ)) = m + Pi.single μ (1 : ℤ) := by
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp [i', m]
    · simp [i', m, hν]
  have hTx : pathSum e A c (axialWord o m) = 0 := hT i
  have hTx' : pathSum e A c (axialWord o (m + Pi.single μ (1 : ℤ))) = 0 := by
    have := hT i'
    rwa [hm'] at this
  have hend : pathEnd e c (axialWord o m) = x := pathEnd_cornerBoxTransport ho ho' c i
  have hlink : pathSum e A c (axialWord o m ++ [(μ, true)]) = A ⟨x, μ⟩ := by
    rw [pathSum_append, hTx, zero_add, hend]
    simp [pathSum_cons]
  have hcountF : ∀ κ, (axialWord o m).count (κ, true) ≤ i κ :=
    fun κ ↦ count_true_axialWord_natCast_le ho (fun ν ↦ (i ν : ℕ)) κ
  have hfalseF : ∀ κ, (axialWord o m).count (κ, false) = 0 :=
    fun κ ↦ count_false_axialWord_natCast o (fun ν ↦ (i ν : ℕ)) κ
  obtain ⟨o₁, o₂, rfl⟩ := List.mem_iff_append.1 (ho' μ)
  have hμ : μ ∉ o₁ ++ o₂ := (List.nodup_cons.1 (List.nodup_middle.1 ho)).1
  have hμ₁ : ∀ ν ∈ o₁, m ν = (m + Pi.single μ (1 : ℤ) : ι → ℤ) ν := fun ν hν ↦ by
    have : ν ≠ μ := fun h ↦ hμ (h ▸ List.mem_append_left _ hν)
    simp [this]
  have hμ₂ : ∀ ν ∈ o₂, m ν = (m + Pi.single μ (1 : ℤ) : ι → ℤ) ν := fun ν hν ↦ by
    have : ν ≠ μ := fun h ↦ hμ (h ▸ List.mem_append_right _ hν)
    simp [this]
  set W₁ := axialWord o₁ m
  set W₂ := axialWord o₂ m
  set R := List.replicate (i μ : ℕ) (μ, true)
  have hsplit : ∀ m' : ι → ℤ, axialWord (o₁ ++ μ :: o₂) m' = axialWord o₁ m' ++
      (List.replicate (m' μ).natAbs (μ, decide (0 ≤ m' μ)) ++ axialWord o₂ m') := fun m' ↦ by
    rw [axialWord_append]
    rfl
  have hF : axialWord (o₁ ++ μ :: o₂) m = W₁ ++ R ++ W₂ := by
    rw [hsplit, List.append_assoc]
    simp [R, W₁, W₂, m]
  rw [hF] at hcountF hfalseF
  -- the contour to `x + e μ`: the step along `μ` comes before the directions after `μ`
  have hB : pathSum e A c (W₁ ++ R ++ (μ, true) :: W₂) = 0 := by
    rw [← hTx', hsplit, ← axialWord_congr hμ₁, ← axialWord_congr hμ₂]
    have h1 : (m + Pi.single μ (1 : ℤ) : ι → ℤ) μ = ((i μ + 1 : ℕ) : ℤ) := by simp [m]
    rw [h1, Int.natAbs_natCast, show decide (0 ≤ ((i μ + 1 : ℕ) : ℤ)) = true from
      decide_eq_true (Int.natCast_nonneg _)]
    simp [R, W₁, W₂, List.replicate_succ']
  -- each exchange of the step along `μ` with a later step is a curl of the box
  set y := pathEnd e c (W₁ ++ R)
  have hstep : ∀ (k : ℕ) (hk : k < W₂.length),
      |pathSum e A (pathEnd e y (W₂.take k)) [(μ, true), W₂[k]] -
        pathSum e A (pathEnd e y (W₂.take k)) [W₂[k], (μ, true)]| ≤ δ := by
    intro k hk
    have hb := mem_axialWord.1 (List.getElem_mem hk)
    obtain ⟨ν, hν⟩ : ∃ ν, W₂[k] = (ν, true) :=
      ⟨W₂[k].1, Prod.ext rfl (by simpa [m] using hb.2.2)⟩
    have hνo : ν ∈ o₂ := by
      have := hb.1
      rwa [hν] at this
    have hμν : μ ≠ ν := fun h ↦ hμ (h ▸ List.mem_append_right _ hνo)
    have hz : pathEnd e y (W₂.take k) = pathEnd e c (W₁ ++ R ++ W₂.take k) :=
      (pathEnd_append c _ _).symm
    have hQ : (W₁ ++ R ++ W₂.take k ++ [(ν, true)]).Sublist (W₁ ++ R ++ W₂) := by
      rw [← hν]
      simp only [List.append_assoc]
      rw [List.take_append_getElem hk]
      exact ((List.take_sublist _ _).append_left R).append_left W₁
    have hcount : ∀ κ, (W₁ ++ R ++ W₂.take k ++ [(ν, true)]).count (κ, true) ≤ i κ :=
      fun κ ↦ (hQ.count_le _).trans (hcountF κ)
    have hcountQ : ∀ κ, (W₁ ++ R ++ W₂.take k).count (κ, true) ≤ i κ :=
      fun κ ↦ ((List.sublist_append_left _ _).count_le _).trans (hcount κ)
    have hfalseQ : ∀ κ, (W₁ ++ R ++ W₂.take k).count (κ, false) = 0 := fun κ ↦
      Nat.eq_zero_of_le_zero ((((List.sublist_append_left _ _).trans hQ).count_le _).trans
        (hfalseF κ).le)
    let j : ι → Fin ℓ := fun κ ↦
      ⟨(W₁ ++ R ++ W₂.take k).count (κ, true), (hcountQ κ).trans_lt (i κ).2⟩
    have hzj : pathEnd e c (W₁ ++ R ++ W₂.take k) = cornerBoxSite c j := by
      funext κ
      rw [pathEnd_single_apply_eq_count, hfalseQ]
      simp [cornerBoxSite, j]
    have hjμ : (j μ : ℕ) + 1 < ℓ := by
      have := hcountQ μ
      simp only [j]
      omega
    have hjν : (j ν : ℕ) + 1 < ℓ := by
      have h1 := hcount ν
      have h2 := (i ν).2
      rw [List.count_append, List.count_singleton_self] at h1
      simp only [j]
      omega
    rw [hν, hz, hzj]
    rcases hμν.lt_or_gt with hlt | hlt
    · rw [pathSum_pair_true_sub_of_lt hlt]
      exact hA ⟨cornerBoxSite c j, μ, ν, hlt⟩ ⟨j, rfl, hjμ, hjν⟩
    · rw [abs_sub_comm, pathSum_pair_true_sub_of_lt hlt]
      exact hA ⟨cornerBoxSite c j, ν, μ, hlt⟩ ⟨j, rfl, hjν, hjμ⟩
  have hA' : |pathSum e A c (W₁ ++ R ++ W₂ ++ [(μ, true)]) -
      pathSum e A c (W₁ ++ R ++ (μ, true) :: W₂)| ≤ W₂.length * δ := by
    rw [List.append_assoc (W₁ ++ R) W₂, pathSum_append A c (W₁ ++ R) (W₂ ++ [(μ, true)]),
      pathSum_append A c (W₁ ++ R) ((μ, true) :: W₂), add_sub_add_left_eq_sub, abs_sub_comm]
    exact abs_pathSum_cons_sub_append_le_of_forall_take _ _ _ hstep
  have hlen : (W₂.length : ℝ) ≤ ((Fintype.card ι : ℝ) - 1) * ((ℓ : ℝ) - 1) := by
    have h1 : W₂.length ≤ o₂.length * (ℓ - 1) := by
      rw [length_axialWord]
      refine (List.sum_le_length_nsmul _ (ℓ - 1) fun k hk ↦ ?_).trans_eq (by simp)
      obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hk
      simp only [m, Int.natAbs_natCast]
      have := (i ν).2
      omega
    have h2 : o₂.length + 1 ≤ Fintype.card ι := by
      have := (ho.sublist (List.sublist_append_right o₁ (μ :: o₂))).length_le_card
      simpa using this
    have hℓ1 : 1 ≤ ℓ := by omega
    have h1' : (W₂.length : ℝ) ≤ (o₂.length : ℝ) * ((ℓ : ℝ) - 1) := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      rwa [Nat.cast_mul, Nat.cast_sub hℓ1, Nat.cast_one] at this
    have h2' : (o₂.length : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
      have := (Nat.cast_le (α := ℝ)).2 h2
      push_cast at this
      linarith
    have hℓ' : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
      have := (Nat.cast_le (α := ℝ)).2 hℓ1
      push_cast at this
      linarith
    exact h1'.trans (mul_le_mul_of_nonneg_right h2' hℓ')
  have heq : A ⟨x, μ⟩ = pathSum e A c (W₁ ++ R ++ W₂ ++ [(μ, true)]) -
      pathSum e A c (W₁ ++ R ++ (μ, true) :: W₂) := by
    rw [← hF, hlink, hB, sub_zero]
  rw [heq]
  exact hA'.trans (mul_le_mul_of_nonneg_right hlen hδ)

/-- **The linear bound of the abelian axial gauge of a box**: if `ℓ ≤ n` and every plaquette of
the box of side `ℓ` with corner `c` has `|curl A| ≤ δ`, a real potential `χ` with `χ(c) = 0` has
`|A - ∇χ| ≤ (d - 1)(ℓ - 1) δ` on every link of the box. -/
theorem exists_abs_sub_gradient_le_of_cornerBox {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) {c : ι → ZMod n} {A : LatticeLink (ι → ZMod n) ι → ℝ} {δ : ℝ}
    (hA : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      |curl (Pi.single · 1) A p| ≤ δ) (hδ : 0 ≤ δ) :
    ∃ χ : (ι → ZMod n) → ℝ, χ c = 0 ∧ ∀ (i : ι → Fin ℓ) (μ : ι), (i μ : ℕ) + 1 < ℓ →
      |A ⟨cornerBoxSite c i, μ⟩ - gradient (Pi.single · 1) χ ⟨cornerBoxSite c i, μ⟩| ≤
        ((Fintype.card ι : ℝ) - 1) * ((ℓ : ℝ) - 1) * δ := by
  obtain ⟨χ, hχc, hχ⟩ := exists_pathSum_sub_gradient_cornerBox_eq_zero ho ho' hℓ c A
  refine ⟨χ, hχc, fun i μ h ↦ ?_⟩
  have hcurl : ∀ p, curl (Pi.single · 1) (A - gradient (Pi.single · 1) χ) p =
      curl (Pi.single · 1) A p := fun p ↦ by
    rw [map_sub, curl_gradient, sub_zero]
  exact abs_le_of_pathSum_cornerBox_eq_zero ho ho' (fun p hp ↦ (hcurl p).symm ▸ hA p hp) hδ hχ
    i h

end CornerBox

end LatticeGauge.Abelian
