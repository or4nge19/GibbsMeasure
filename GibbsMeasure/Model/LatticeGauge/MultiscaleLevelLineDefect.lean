/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverageDefect
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoercive
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The line sums of a gauge direction at a background: the curvature defect on a multiscale geometry

At a gauge field `U ≠ 1` the line sums of level `j` (`levelLineSum`) of the covariant gradient of a
field with vanishing covariant cell sums (a gauge direction of `N(Q')`, `Q' = layerCellSumMatrix`)
need not vanish (a nonzero defect at a curved field:
`not_isLevelBondRows_levelLineSumMatrix_curved_witness`); the transports they use
differ from those of the cell sums by the holonomies of rectangles of side at most `L ^ j`. This
file bounds that defect by the plaquettes near the bond.

* **A local discrete Stokes bound** (`norm_pathHolonomy_sub_le_of_perm_of_subperm`): rearranging
  a word of forward steps changes the transport by at most `(length)² δ` if the plaquettes based
  at the points `pathEnd x u`, `u` a subpermutation of the word, are within `δ` of `1` (the global
  form is `norm_pathHolonomy_sub_le_of_perm`); on the torus, the plaquettes based within the
  length of the word (`norm_pathHolonomy_sub_le_of_perm_of_torusDist_le`).
* **The two transports of a level bond**, locally: the straight-then-axial and axial-then-straight
  transports of a block (`norm_blockTransport_mul_lineTransport_sub_le_of_near`, the local form of
  `norm_blockTransport_mul_lineTransport_sub_le`), and the axial transport of a `j`-block against
  the axial transport to the corner of an `i`-block followed by that of the `i`-block, `i ≤ j`
  (`norm_blockTransport_sub_mul_blockTransport_le`): at most `((d + 1) L^j)² δ`, resp.
  `(d L^j)² δ`, `δ` the plaquette bound within that distance of the block corner.
* **The exact identity of a level bond** (every `U`): for `w` with vanishing covariant cell sums
  (`averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff`: `w ∈ N(Q'(U))`) a block of layers
  `≤ j` has block sum `∑_x (T_j(x) - T_j(c(x)) T(x)) w(x)`
  (`levelBlockSum_eq_sum_sub_of_cellSum_eq_zero`), so `Q_j(D_U w)(y, μ)` is a sum of the three
  defects; hence `‖Q_j(D_U w)(y, μ)‖ ≤ ((d + 1) L^j)² δ (2 S' + S)`, `S`, `S'` the sums of `‖w‖`
  over the two blocks (`norm_levelLineSum_torusDiffMatrix_mulVec_le`).
* **The averaging energy of a gauge direction of `N(Q')`**
  (`sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le`): under
  `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` on every plaquette and separation `ϱ ≥ 2 (d + 3) L` (so that the
  plaquettes near a bond of level `j` are within `L² κ₀ L^{-2j}` of `1`,
  `div_layerScale_sq_le_of_torusDist_le`), `∑_b W_b ‖(Q (D_U w))_b‖² ≤ e' ∑ ℓ⁻⁴ ‖w‖²`,
  `e' = 24 d a ((d + 1)² L² κ₀)²`: the hypothesis `hQX` of
  `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` at a regular background, quadratic in `κ₀`.

**Reading.** T. Bałaban, CMP 99 (1985), 389, (3.114)–(3.115) prove `Q_j D λ = D̄^j Q'_j λ`
exactly, for the linear parts `Q_j(U)` of the root average of CMP 98 and `Q'_j(U)` of (3.19)
(compiled at the uniform geometry: `towerBlockSumAverage_gaugeDirection`). The objects here, the
covariant line sums along straight lines and the axial cell sums at `U`, are the covariant model
of the multiscale geometry; for them the vanishing is proved only up to this curvature defect
(a nonzero defect is INFERRED, not compiled). The plaquette hypothesis is a fair form of CMP 99a
(1.7) for `Ω₀` the torus, slightly weaker than it (it reads the layer of the base site of the
plaquette, not the largest layer of its corners, and (1.9) is omitted). No compiled
non-flat instance of the plaquette hypotheses is stated in this file.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### A local discrete Stokes bound for forward words -/

section LocalRearrange

variable [AddCommGroup X] {e : ι → X} [LinearOrder ι] {U : LatticeLink X ι → unitary A} {δ : ℝ}

/-- **Exchanging two forward steps reads one site**: for steps `s`, `t` in the positive
directions, the transport from `x` changes by at most `δ` if the plaquettes based at `x` are within
`δ` of `1`. -/
theorem norm_pathHolonomy_pair_sub_le_of_site (hδ : 0 ≤ δ) (x : X) {s t : ι × Bool}
    (hs : s.2 = true) (ht : t.2 = true)
    (hU : ∀ p : LatticePlaquette X ι, p.site = x →
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy e U x [s, t] : unitary A) : A) - pathHolonomy e U x [t, s]‖ ≤ δ := by
  obtain ⟨α, a⟩ := s
  obtain ⟨β, b⟩ := t
  dsimp only at hs ht
  subst hs ht
  by_cases hαβ : α = β
  · subst hαβ
    simpa using hδ
  · rw [CStarRing.norm_coe_unitary_sub, ← pathHolonomy_append_invRev U
      (pathEnd_eq_of_perm (List.Perm.swap (β, true) (α, true) []) x)]
    have hw : [(α, true), (β, true)] ++ FreeGroup.invRev [(β, true), (α, true)] =
        [(α, true), (β, true), (α, false), (β, false)] := by
      simp [FreeGroup.invRev]
    rw [hw]
    have h := norm_pathHolonomy_rotate_square_sub_one_le (z := x) hU hαβ
      (w₁ := []) (w₂ := [(α, true), (β, true), (α, false), (β, false)]) rfl
    simpa using h

/-- **Moving a forward step past a forward word, locally**: the cost `k δ` of
`norm_pathHolonomy_cons_sub_append_le` with the plaquettes read only at the points
`pathEnd x u`, `u` a subpermutation of the word. -/
theorem norm_pathHolonomy_cons_sub_append_le_of_subperm (hδ : 0 ≤ δ) (a : ι × Bool)
    (w : List (ι × Bool)) (x : X) (hpos : ∀ s ∈ a :: w, s.2 = true)
    (hU : ∀ u : List (ι × Bool), u.Subperm (a :: w) → ∀ p : LatticePlaquette X ι,
      p.site = pathEnd e x u → ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy e U x (a :: w) : unitary A) : A) - pathHolonomy e U x (w ++ [a])‖ ≤
      w.length * δ := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    have h₁ : ‖((pathHolonomy e U x (a :: b :: w) : unitary A) : A) -
        pathHolonomy e U x (b :: a :: w)‖ ≤ δ := by
      have hend : pathEnd e x [a, b] = pathEnd e x [b, a] :=
        pathEnd_eq_of_perm (List.Perm.swap b a []) x
      rw [show a :: b :: w = [a, b] ++ w from rfl, show b :: a :: w = [b, a] ++ w from rfl,
        pathHolonomy_append, pathHolonomy_append, ← hend]
      have h := CStarRing.norm_coe_unitary_mul_mul_sub 1
        (pathHolonomy e U (pathEnd e x [a, b]) w) (pathHolonomy e U x [a, b])
        (pathHolonomy e U x [b, a])
      simp only [one_mul] at h
      rw [h]
      exact norm_pathHolonomy_pair_sub_le_of_site hδ x (hpos a List.mem_cons_self)
        (hpos b (List.mem_cons_of_mem _ List.mem_cons_self))
        fun p hp ↦ hU [] List.nil_subperm p hp
    have h₂ : ‖((pathHolonomy e U x (b :: a :: w) : unitary A) : A) -
        pathHolonomy e U x (b :: (w ++ [a]))‖ ≤ w.length * δ := by
      rw [pathHolonomy_cons U x b (a :: w), pathHolonomy_cons U x b (w ++ [a])]
      have h := CStarRing.norm_coe_unitary_mul_mul_sub (stepTransport e U x b) 1
        (pathHolonomy e U (stepTarget e x b) (a :: w))
        (pathHolonomy e U (stepTarget e x b) (w ++ [a]))
      simp only [mul_one] at h
      rw [h]
      refine ih (stepTarget e x b) (fun s hs ↦ ?_) (fun u hu p hp ↦ ?_)
      · rcases List.mem_cons.1 hs with hs | hs
        · rw [hs]
          exact hpos a List.mem_cons_self
        · exact hpos s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
      · refine hU (b :: u) ?_ p (by rw [pathEnd_cons]; exact hp)
        exact ((List.subperm_cons b).2 hu).trans (List.Perm.swap a b w).subperm
    calc ‖((pathHolonomy e U x (a :: b :: w) : unitary A) : A) -
          pathHolonomy e U x (b :: w ++ [a])‖
        ≤ δ + w.length * δ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
      _ = (b :: w).length * δ := by simp only [List.length_cons]; push_cast; ring

/-- **A local discrete non-abelian Stokes bound**: rearranging a word of `k` forward steps changes
the transport from `x` by at most `k² δ` if the plaquettes based at the points `pathEnd x u`, `u`
a subpermutation of the word, are within `δ` of `1` (the local form of
`norm_pathHolonomy_sub_le_of_perm`). -/
theorem norm_pathHolonomy_sub_le_of_perm_of_subperm (hδ : 0 ≤ δ) {w w' : List (ι × Bool)}
    (h : w.Perm w') (x : X) (hpos : ∀ s ∈ w, s.2 = true)
    (hU : ∀ u : List (ι × Bool), u.Subperm w → ∀ p : LatticePlaquette X ι,
      p.site = pathEnd e x u → ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy e U x w : unitary A) : A) - pathHolonomy e U x w'‖ ≤ w.length ^ 2 * δ := by
  induction w generalizing w' x with
  | nil =>
    rw [← List.Perm.nil_eq h]
    simp
  | cons a w ih =>
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    have hw : w.Perm (l₁ ++ l₂) := (h.trans List.perm_middle).cons_inv
    have hl₁ : l₁.Subperm w := (List.sublist_append_left l₁ l₂).subperm.trans hw.symm.subperm
    have h₁ : ‖((pathHolonomy e U x (a :: w) : unitary A) : A) -
        pathHolonomy e U x (a :: (l₁ ++ l₂))‖ ≤ w.length ^ 2 * δ := by
      rw [pathHolonomy_cons U x a w, pathHolonomy_cons U x a (l₁ ++ l₂)]
      have h := CStarRing.norm_coe_unitary_mul_mul_sub (stepTransport e U x a) 1
        (pathHolonomy e U (stepTarget e x a) w) (pathHolonomy e U (stepTarget e x a) (l₁ ++ l₂))
      simp only [mul_one] at h
      rw [h]
      exact ih hw _ (fun s hs ↦ hpos s (List.mem_cons_of_mem _ hs)) fun u hu p hp ↦
        hU (a :: u) ((List.subperm_cons a).2 hu) p (by rw [pathEnd_cons]; exact hp)
    have h₂ : ‖((pathHolonomy e U x (a :: (l₁ ++ l₂)) : unitary A) : A) -
        pathHolonomy e U x (l₁ ++ a :: l₂)‖ ≤ w.length * δ := by
      have hend : pathEnd e x (a :: l₁) = pathEnd e x (l₁ ++ [a]) :=
        pathEnd_eq_of_perm (List.perm_append_comm (l₁ := [a]) (l₂ := l₁)) x
      rw [show a :: (l₁ ++ l₂) = (a :: l₁) ++ l₂ from rfl,
        show l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ by simp, pathHolonomy_append, pathHolonomy_append,
        ← hend]
      have h := CStarRing.norm_coe_unitary_mul_mul_sub 1
        (pathHolonomy e U (pathEnd e x (a :: l₁)) l₂) (pathHolonomy e U x (a :: l₁))
        (pathHolonomy e U x (l₁ ++ [a]))
      simp only [one_mul] at h
      rw [h]
      have hl : (l₁.length : ℝ) ≤ w.length := by exact_mod_cast hl₁.length_le
      refine (norm_pathHolonomy_cons_sub_append_le_of_subperm hδ a l₁ x (fun s hs ↦ ?_)
        (fun u hu p hp ↦ hU u (hu.trans ((List.subperm_cons a).2 hl₁)) p hp)).trans
        (mul_le_mul_of_nonneg_right hl hδ)
      rcases List.mem_cons.1 hs with hs | hs
      · rw [hs]
        exact hpos a List.mem_cons_self
      · exact hpos s (List.mem_cons_of_mem _ (hl₁.subset hs))
    calc ‖((pathHolonomy e U x (a :: w) : unitary A) : A) - pathHolonomy e U x (l₁ ++ a :: l₂)‖
        ≤ w.length ^ 2 * δ + w.length * δ :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
      _ ≤ (a :: w).length ^ 2 * δ := by
          simp only [List.length_cons]
          push_cast
          nlinarith [hδ, (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]

end LocalRearrange

section TorusRearrange

variable [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]
  {U : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ}

/-- **The local Stokes bound on the torus**: rearranging a word of `k` forward steps changes the
transport from `x` by at most `k² δ` if every plaquette based within `k` of `x` is within `δ`
of `1`. -/
theorem norm_pathHolonomy_sub_le_of_perm_of_torusDist_le (hδ : 0 ≤ δ) {w w' : List (ι × Bool)}
    (h : w.Perm w') (x : ι → ZMod M) (hpos : ∀ s ∈ w, s.2 = true)
    (hU : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site x ≤ w.length →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy (Pi.single · 1) U x w : unitary A) : A) -
      pathHolonomy (Pi.single · 1) U x w'‖ ≤ w.length ^ 2 * δ :=
  norm_pathHolonomy_sub_le_of_perm_of_subperm hδ h x hpos fun u hu p hp ↦ hU p (by
    rw [hp]
    exact (torusDist_pathEnd_le x u).trans (by exact_mod_cast hu.length_le))

end TorusRearrange

namespace Multiscale

variable [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The transports of a level bond, locally -/

omit [Fintype ι] [LinearOrder ι] in
/-- The axial word of a nonnegative offset has forward steps only. -/
theorem snd_eq_true_of_mem_axialWord_natCast {o : List ι} {m : ι → ℕ} {s : ι × Bool}
    (hs : s ∈ axialWord o fun ν ↦ (m ν : ℤ)) : s.2 = true := by
  simp only [axialWord, List.mem_flatMap, List.mem_replicate] at hs
  obtain ⟨μ, -, -, rfl⟩ := hs
  simp

omit [Fintype ι] [LinearOrder ι] in
/-- **The axial word of a sum of nonnegative offsets** is a rearrangement of the concatenation of
the two axial words. -/
theorem axialWord_natCast_add_perm (o : List ι) (a b : ι → ℕ) :
    (axialWord o fun ν ↦ ((a ν + b ν : ℕ) : ℤ)).Perm
      (axialWord o (fun ν ↦ (a ν : ℤ)) ++ axialWord o fun ν ↦ (b ν : ℤ)) := by
  induction o with
  | nil => simp [axialWord]
  | cons μ o ih =>
    have e : ∀ c : ι → ℕ, axialWord (μ :: o) (fun ν ↦ (c ν : ℤ)) =
        List.replicate (c μ) (μ, true) ++ axialWord o (fun ν ↦ (c ν : ℤ)) := fun c ↦ by
      simp [axialWord]
    rw [e (fun ν ↦ a ν + b ν), e a, e b, List.replicate_add]
    refine (ih.append_left _).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- **The two transports of a block along `μ`, locally**: the local form of
`norm_blockTransport_mul_lineTransport_sub_le`, reading only the plaquettes based within
`(d + 1) L^j` of the block corner. No compiled non-flat instance of the plaquette hypothesis. -/
theorem norm_blockTransport_mul_lineTransport_sub_le_of_near {L j : ℕ} (hL : 0 < L)
    (hLn : L ^ j ∣ n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {δ : ℝ} (hδ : 0 ≤ δ)
    (x : ι → ZMod n) (μ : ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist p.site (blockCorner L j x) ≤ (((Fintype.card ι + 1) * L ^ j : ℕ) : ℝ) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ δ) :
    ‖((blockTransport o L j U x * lineTransport U x μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) -
      ((lineTransport U (blockCorner L j x) μ (L ^ j) *
        blockTransport o L j U (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)‖ ≤
      (((Fintype.card ι + 1) * L ^ j : ℕ) : ℝ) ^ 2 * δ := by
  set a : ι → ℤ := fun ν ↦ (((x ν - blockCorner L j x ν).val : ℕ) : ℤ) with ha
  set y := blockCorner L j x
  have hy' : blockCorner L j (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := blockCorner_add_pow_smul_single hL hLn x μ
  have ha' : (fun ν ↦ ((((x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) ν -
      (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) ν).val : ℕ) : ℤ)) = a := by
    funext ν
    simp only [Pi.add_apply, add_sub_add_right_eq_sub, ha, y]
  have hb : 0 < L ^ j := pow_pos hL j
  have hval : ∀ ν, x ν - y ν = (((x ν).val % L ^ j : ℕ) : ZMod n) := by
    intro ν
    have h := Nat.mod_add_div (x ν).val (L ^ j)
    simp only [y, blockCorner]
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, mul_comm ((x ν).val / L ^ j), h,
      ZMod.natCast_zmod_val]
  have hlt : ∀ ν, (x ν).val % L ^ j < n := fun ν ↦
    (Nat.mod_lt _ hb).trans_le (Nat.le_of_dvd (NeZero.pos n) hLn)
  have ha_eq : ∀ ν, a ν = (((x ν).val % L ^ j : ℕ) : ℤ) := by
    intro ν
    simp only [ha, hval ν, ZMod.val_natCast_of_lt (hlt ν)]
  have hend : pathEnd (Pi.single · 1) y (axialWord o a) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    funext ν
    simp only [Pi.add_apply, ha_eq ν, Int.cast_natCast, ← hval ν, add_sub_cancel]
  have h1 : blockTransport o L j U x * lineTransport U x μ (L ^ j) =
      pathHolonomy (Pi.single · 1) U y (axialWord o a ++ List.replicate (L ^ j) (μ, true)) := by
    rw [pathHolonomy_append, hend]
    rfl
  have h2 : lineTransport U y μ (L ^ j) *
      blockTransport o L j U (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      pathHolonomy (Pi.single · 1) U y (List.replicate (L ^ j) (μ, true) ++ axialWord o a) := by
    rw [pathHolonomy_append, pathEnd_replicate, blockTransport, hy', ha']
    rfl
  rw [h1, h2]
  have hoff : ∀ ν, (a ν).natAbs ≤ L ^ j := fun ν ↦ by
    rw [ha_eq ν, Int.natAbs_natCast]
    exact (Nat.mod_lt _ hb).le
  have hlen : (axialWord o a ++ List.replicate (L ^ j) (μ, true)).length ≤
      (Fintype.card ι + 1) * L ^ j := by
    rw [List.length_append, List.length_replicate, add_mul, one_mul]
    exact Nat.add_le_add_right (length_axialWord_le ho hoff) _
  have hpos : ∀ s ∈ axialWord o a ++ List.replicate (L ^ j) (μ, true), s.2 = true := by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact snd_eq_true_of_mem_axialWord_natCast hs
    · rw [(List.mem_replicate.1 hs).2]
  refine (norm_pathHolonomy_sub_le_of_perm_of_torusDist_le hδ List.perm_append_comm y hpos
    fun p hp ↦ hU p (hp.trans (by exact_mod_cast hlen))).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hlen) 2) hδ

/-- **The axial transport of a `j`-block through the corner of an `i`-block**, `i ≤ j`: from the
corner `y` of the `j`-block of `x`, the axial transport to `x` and the axial transport to the
corner `c` of the `i`-block of `x` followed by the axial transport of that `i`-block differ by at
most `(d L^j)² δ`, if every plaquette based within `d L^j` of `y` is within `δ` of `1` (the two
words are rearrangements of one forward word). No compiled non-flat instance of the plaquette
hypothesis. -/
theorem norm_blockTransport_sub_mul_blockTransport_le {L i j : ℕ} (hL : 0 < L) (hij : i ≤ j)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {δ : ℝ} (hδ : 0 ≤ δ)
    (x : ι → ZMod n)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist p.site (blockCorner L j x) ≤ ((Fintype.card ι * L ^ j : ℕ) : ℝ) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ δ) :
    ‖((blockTransport o L j U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
      ((blockTransport o L j U (blockCorner L i x) * blockTransport o L i U x :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)‖ ≤
      ((Fintype.card ι * L ^ j : ℕ) : ℝ) ^ 2 * δ := by
  have hcy : blockCorner L j (blockCorner L i x) = blockCorner L j x :=
    blockCorner_eq_of_le hL hij (blockCorner_blockCorner hL i x)
  have hyc : ∀ m : ℕ, m / L ^ j * L ^ j ≤ m / L ^ i * L ^ i := fun m ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, ← Nat.div_div_eq_div_mul, mul_comm (L ^ i) (L ^ t), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hcx : ∀ m : ℕ, m / L ^ i * L ^ i ≤ m := fun m ↦ Nat.div_mul_le_self _ _
  have h1 : ∀ ν, (x ν - blockCorner L j x ν).val =
      (x ν).val - (x ν).val / L ^ j * L ^ j := fun ν ↦ by
    rw [ZMod.val_sub (by rw [val_blockCorner]; exact (hyc _).trans (hcx _)), val_blockCorner]
  have h2 : ∀ ν, (blockCorner L i x ν - blockCorner L j x ν).val =
      (x ν).val / L ^ i * L ^ i - (x ν).val / L ^ j * L ^ j := fun ν ↦ by
    rw [ZMod.val_sub (by rw [val_blockCorner, val_blockCorner]; exact hyc _), val_blockCorner,
      val_blockCorner]
  have h3 : ∀ ν, (x ν - blockCorner L i x ν).val =
      (x ν).val - (x ν).val / L ^ i * L ^ i := fun ν ↦ by
    rw [ZMod.val_sub (by rw [val_blockCorner]; exact hcx _), val_blockCorner]
  have hsum : ∀ ν, (x ν - blockCorner L j x ν).val =
      (blockCorner L i x ν - blockCorner L j x ν).val + (x ν - blockCorner L i x ν).val :=
    fun ν ↦ by
      rw [h1, h2, h3]
      have := hyc (x ν).val
      have := hcx (x ν).val
      omega
  have hend : pathEnd (Pi.single · 1) (blockCorner L j x)
      (axialWord o fun ν ↦ (((blockCorner L i x ν - blockCorner L j x ν).val : ℕ) : ℤ)) =
      blockCorner L i x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    funext ν
    simp only [Pi.add_apply, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
  have hT : blockTransport o L j U (blockCorner L i x) * blockTransport o L i U x =
      pathHolonomy (Pi.single · 1) U (blockCorner L j x)
        ((axialWord o fun ν ↦ (((blockCorner L i x ν - blockCorner L j x ν).val : ℕ) : ℤ)) ++
          axialWord o fun ν ↦ (((x ν - blockCorner L i x ν).val : ℕ) : ℤ)) := by
    rw [pathHolonomy_append, hend]
    unfold blockTransport
    rw [hcy]
  have hperm : (axialWord o fun ν ↦ (((x ν - blockCorner L j x ν).val : ℕ) : ℤ)).Perm
      ((axialWord o fun ν ↦ (((blockCorner L i x ν - blockCorner L j x ν).val : ℕ) : ℤ)) ++
        axialWord o fun ν ↦ (((x ν - blockCorner L i x ν).val : ℕ) : ℤ)) := by
    have e : (fun ν ↦ (((x ν - blockCorner L j x ν).val : ℕ) : ℤ)) = fun ν ↦
        (((blockCorner L i x ν - blockCorner L j x ν).val +
          (x ν - blockCorner L i x ν).val : ℕ) : ℤ) := funext fun ν ↦ by rw [hsum ν]
    rw [e]
    exact axialWord_natCast_add_perm o _ _
  have hoff : ∀ ν, ((((x ν - blockCorner L j x ν).val : ℕ) : ℤ)).natAbs ≤ L ^ j := fun ν ↦ by
    rw [Int.natAbs_natCast]
    exact (val_sub_blockCorner_lt hL j x ν).le
  have hlen := length_axialWord_le ho hoff
  rw [hT]
  refine (norm_pathHolonomy_sub_le_of_perm_of_torusDist_le hδ hperm (blockCorner L j x)
    (fun s hs ↦ snd_eq_true_of_mem_axialWord_natCast hs)
    fun p hp ↦ hU p (hp.trans (by exact_mod_cast hlen))).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hlen) 2) hδ

omit [LinearOrder ι] in
/-- Translating the `j`-block of `y` by `L^j e_μ` gives the `j`-block of `y + L^j e_μ`, if `L ^ j`
divides the side: the sums over the two blocks correspond. -/
theorem sum_filter_blockCorner_add_pow_smul_single [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n) (f : (ι → ZMod n) → M) (y : ι → ZMod n) (μ : ι) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
        f (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)),
        f x := by
  set a := (L ^ j) • (Pi.single μ 1 : ι → ZMod n)
  refine sum_nbij' (· + a) (· - a) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
    (fun x _ ↦ ?_) (fun x _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [blockCorner_add_pow_smul_single hL hLn, hx]
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have := blockCorner_add_pow_smul_single hL hLn (x - a) μ
    rw [sub_add_cancel, hx] at this
    exact (add_right_cancel this.symm)
  · simp
  · simp

/-! ### The block sums and the line sums of a gauge direction of `N(Q')` -/

/-- **The gauge functions of `N(Q')` at a background**: on `univ`, `Q'(U) l = 0` for the covariant
axial cell sum iff every covariant cell sum of `l` vanishes (the form at `U = 1` is
`averageOn_univ_layerCellSumMatrix_one_mulVec_eq_zero_iff`). -/
theorem averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff [DecidableEq κ] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) :
    averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0 ↔
      ∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField (fun x ↦ l ⟨x, mem_univ x.1⟩) x) = 0 := by
  have h : ∀ c i, (layerCellSumMatrix o L k Ω U *ᵥ fun x ↦ l ⟨x, mem_univ x.1⟩) (c, i) =
      (∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField (fun x ↦ l ⟨x, mem_univ x.1⟩) x)) i := fun c i ↦
    layerCellSumMatrix_mulVec _ c i
  constructor
  · intro h0 c hc
    ext i
    have := congrFun h0 ⟨(c, i), hc, mem_univ c⟩
    rw [averageOn_univ_mulVec, h] at this
    simpa using this
  · intro h0
    funext i
    obtain ⟨⟨c, j⟩, hc, hcS⟩ := i
    rw [averageOn_univ_mulVec]
    dsimp only
    rw [h, h0 c hc]
    simp

/-- **The block sum of a gauge direction of `N(Q')` at a background**: if every covariant cell sum
of `w` vanishes and every site of the `j`-block of `y` has layer `≤ j`, the block sum of level `j`
is the sum of the defects `T_j(x) - T_j(c(x)) T(x)` applied to `w(x)`, `c(x)` the corner of the
cell of `x` and `T(x)` its cell transport (at `U = 1` the defects vanish:
`levelBlockSum_one_eq_zero`). -/
theorem levelBlockSum_eq_sum_sub_of_cellSum_eq_zero {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) {j : ℕ}
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {w : (ι → ZMod n) × κ → ℂ}
    (hw : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0)
    {y : ι → ZMod n} (hy : ∀ x, blockCorner L j x = y → layer k Ω x ≤ j) :
    levelBlockSum o L j U w y = ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
      (((blockTransport o L j U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
        ((blockTransport o L j U (layerCorner L k Ω x) * layerTransport o L k Ω U x :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)) (euclideanField w x) := by
  obtain ⟨hL, -, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  have hzero : ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
      ((blockTransport o L j U (layerCorner L k Ω x) * layerTransport o L k Ω U x :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (euclideanField w x) = 0 := by
    rw [← sum_fiberwise_of_maps_to (g := layerCorner L k Ω)
      (t := (univ.filter (fun x ↦ blockCorner L j x = y)).image (layerCorner L k Ω))
      fun x hx ↦ mem_image_of_mem _ hx]
    refine sum_eq_zero fun c hc ↦ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hc
    have hx₀y : blockCorner L j x₀ = y := (mem_filter.1 hx₀).2
    have hfil : (univ.filter (fun x ↦ blockCorner L j x = y)).filter
        (fun x ↦ layerCorner L k Ω x = layerCorner L k Ω x₀) =
        univ.filter (fun x ↦ layerCorner L k Ω x = layerCorner L k Ω x₀) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hx
      have hlay : layer k Ω x = layer k Ω x₀ := by
        rw [← layer_layerCorner hL0 hΩ hblock x, hx, layer_layerCorner hL0 hΩ hblock]
      have hb : blockCorner L (layer k Ω x₀) x = blockCorner L (layer k Ω x₀) x₀ := by
        have h1 : layerCorner L k Ω x = blockCorner L (layer k Ω x₀) x := by
          rw [layerCorner, hlay]
        rw [← h1, hx]
        rfl
      rw [blockCorner_eq_of_le hL0 (hy x₀ hx₀y) hb, hx₀y]
    rw [hfil]
    have e : ∀ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = layerCorner L k Ω x₀),
        ((blockTransport o L j U (layerCorner L k Ω x) * layerTransport o L k Ω U x :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (euclideanField w x) =
        ((blockTransport o L j U (layerCorner L k Ω x₀) : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (euclideanField w x)) := by
      intro x hx
      rw [(mem_filter.1 hx).2]
      rfl
    rw [sum_congr rfl e, ← map_sum, hw _ (layerCorner_layerCorner hL0 hΩ hblock x₀), map_zero]
  rw [levelBlockSum]
  simp only [_root_.sub_apply]
  rw [sum_sub_distrib, hzero, sub_zero]

/-- **The line sums of a gauge direction of `N(Q')` on a level bond, at a background**: if every
covariant cell sum of `w` vanishes, the blocks of `y` and `y + L^j e_μ` have layers `≤ j` and every
plaquette based within `(d + 2) L^j` of `y` is within `δ` of `1`, then
`‖Q_j(D_U w)(y, μ)‖ ≤ ((d + 1) L^j)² δ (2 ∑_{x ∈ B_j(y + L^j e_μ)} ‖w x‖ + ∑_{x ∈ B_j(y)} ‖w x‖)`
(at `U = 1` the line sum vanishes: `levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec`).
No compiled non-flat instance of the plaquette hypothesis. -/
theorem norm_levelLineSum_torusDiffMatrix_mulVec_le [DecidableEq κ] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {w : (ι → ZMod n) × κ → ℂ}
    (hw : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0)
    {j : ℕ} (hjk : j ≤ k) {y : ι → ZMod n} {μ : ι}
    (hy : ∀ x, blockCorner L j x = y → layer k Ω x ≤ j)
    (hy' : ∀ x, blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) →
      layer k Ω x ≤ j)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist p.site y ≤ (((Fintype.card ι + 2) * L ^ j : ℕ) : ℝ) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ δ) :
    ‖levelLineSum o L j U (torusDiffMatrix U *ᵥ w) y μ‖ ≤
      (((Fintype.card ι + 1) * L ^ j : ℕ) : ℝ) ^ 2 * δ *
        (2 * ∑ x ∈ univ.filter
            (fun x ↦ blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)),
            ‖euclideanField w x‖ +
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖) := by
  have hL0 : 0 < L := hgeom.one_le
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  set ε := (((Fintype.card ι + 1) * L ^ j : ℕ) : ℝ) ^ 2 * δ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hya : torusDist (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) y ≤ ((L ^ j : ℕ) : ℝ) :=
    Abelian.torusDist_add_nsmul_single_le y (L ^ j) μ
  have h2 : ((Fintype.card ι * L ^ j : ℕ) : ℝ) + ((L ^ j : ℕ) : ℝ) ≤
      (((Fintype.card ι + 2) * L ^ j : ℕ) : ℝ) := by
    have : Fintype.card ι * L ^ j + L ^ j ≤ (Fintype.card ι + 2) * L ^ j := by
      rw [add_mul]
      omega
    exact_mod_cast this
  have hΔ : ∀ x, layer k Ω x ≤ j → torusDist (blockCorner L j x) y ≤ ((L ^ j : ℕ) : ℝ) →
      ‖((blockTransport o L j U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
        ((blockTransport o L j U (layerCorner L k Ω x) * layerTransport o L k Ω U x :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)‖ ≤ ε := by
    intro x hlay hz
    have hrad : ∀ p : LatticePlaquette (ι → ZMod n) ι,
        torusDist p.site (blockCorner L j x) ≤ ((Fintype.card ι * L ^ j : ℕ) : ℝ) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          δ := fun p hp ↦ hU p (by
      have t := torusDist_triangle p.site (blockCorner L j x) y
      linarith)
    have h := norm_blockTransport_sub_mul_blockTransport_le hL0 hlay ho ho' hδ x hrad
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2) hδ)
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hb1 : ∀ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
      ‖(((blockTransport o L j U x * lineTransport U x μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) -
        ((lineTransport U y μ (L ^ j) *
          blockTransport o L j U (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) :
            unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼))
        (euclideanField w (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)))‖ ≤
      ε * ‖euclideanField w (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))‖ := by
    intro x hx
    have hx' : blockCorner L j x = y := (mem_filter.1 hx).2
    have hrad : ∀ p : LatticePlaquette (ι → ZMod n) ι,
        torusDist p.site (blockCorner L j x) ≤ (((Fintype.card ι + 1) * L ^ j : ℕ) : ℝ) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          δ := fun p hp ↦ hU p (by
      rw [hx'] at hp
      exact hp.trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega)))
    have h := norm_blockTransport_mul_lineTransport_sub_le_of_near hL0 hLn ho ho' hδ x μ hrad
    rw [hx'] at h
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have e1 : ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
      ((blockTransport o L j U x * lineTransport U x μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField w (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))) =
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
        (((blockTransport o L j U x * lineTransport U x μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) -
          ((lineTransport U y μ (L ^ j) *
            blockTransport o L j U (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) :
              unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼))
          (euclideanField w (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))) +
        ((lineTransport U y μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (levelBlockSum o L j U w (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))) := by
    rw [levelBlockSum, ← sum_filter_blockCorner_add_pow_smul_single hL0 hLn
      (fun x ↦ ((blockTransport o L j U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField w x)) y μ, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [_root_.sub_apply]
    exact (sub_add_cancel _ _).symm
  rw [levelLineSum_torusDiffMatrix_mulVec, e1,
    levelBlockSum_eq_sum_sub_of_cellSum_eq_zero hgeom o U hw hy,
    levelBlockSum_eq_sum_sub_of_cellSum_eq_zero hgeom o U hw hy']
  have hS1 := (norm_sum_le _ _).trans (sum_le_sum hb1)
  rw [← mul_sum, sum_filter_blockCorner_add_pow_smul_single hL0 hLn
    (fun x ↦ ‖euclideanField w x‖) y μ] at hS1
  have hS2 : ‖((lineTransport U y μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
      (∑ x ∈ univ.filter
          (fun x ↦ blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)),
        (((blockTransport o L j U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
          ((blockTransport o L j U (layerCorner L k Ω x) * layerTransport o L k Ω U x :
            unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)) (euclideanField w x))‖ ≤
      ε * ∑ x ∈ univ.filter
          (fun x ↦ blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)),
        ‖euclideanField w x‖ := by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (lineTransport U y μ (L ^ j)).2, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ ?_)
    have hx' := (mem_filter.1 hx).2
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hΔ x (hy' x hx') (by rw [hx']; exact hya)) (norm_nonneg _))
  have hS3 : ‖∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
        (((blockTransport o L j U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
          ((blockTransport o L j U (layerCorner L k Ω x) * layerTransport o L k Ω U x :
            unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)) (euclideanField w x)‖ ≤
      ε * ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ ?_)
    have hx' := (mem_filter.1 hx).2
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hΔ x (hy x hx') ?_) (norm_nonneg _))
    rw [hx', torusDist_self]
    positivity
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  calc _ ≤ ε * ∑ x ∈ univ.filter
          (fun x ↦ blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)),
            ‖euclideanField w x‖ +
        ε * ∑ x ∈ univ.filter
          (fun x ↦ blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)),
            ‖euclideanField w x‖ +
        ε * ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖ :=
        add_le_add (add_le_add hS1 hS2) hS3
    _ = _ := by ring

/-! ### The averaging energy of a gauge direction of `N(Q')` -/

/-- From the bound `v ≤ ε (2 S' + S)` of a line sum by the block sums `S`, `S'` and the
Cauchy–Schwarz bounds `S² ≤ c T`, `S'² ≤ c T'`: `W v² ≤ 6 (W c) ε² (T + T')`. -/
theorem levelBond_mul_sq_le_of_norm_le {W v ε S S' c T T' : ℝ} (hW : 0 ≤ W) (hv0 : 0 ≤ v)
    (hv : v ≤ ε * (2 * S' + S)) (hS : S ^ 2 ≤ c * T) (hS' : S' ^ 2 ≤ c * T') :
    W * v ^ 2 ≤ 6 * (W * c) * ε ^ 2 * (T + T') := by
  have h1 : v ^ 2 ≤ (ε * (2 * S' + S)) ^ 2 := pow_le_pow_left₀ hv0 hv 2
  have h2 : (2 * S' + S) ^ 2 ≤ 6 * (c * T + c * T') := by
    nlinarith [sq_nonneg (S' - S), sq_nonneg S]
  have h3 : (ε * (2 * S' + S)) ^ 2 ≤ ε ^ 2 * (6 * (c * T + c * T')) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
  calc W * v ^ 2 ≤ W * (ε ^ 2 * (6 * (c * T + c * T'))) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) hW
    _ = 6 * (W * c) * ε ^ 2 * (T + T') := by ring

/-- **A geometric sum over the levels above a layer**: for `L ≥ 2`,
`∑_{i ≤ j ≤ k} (L^j)^{-4} ≤ 2 (L^i)^{-4}`. -/
theorem sum_range_ite_inv_pow_four_le {L : ℕ} (hL : 2 ≤ L) (i k : ℕ) :
    ∑ j ∈ range (k + 1), (if i ≤ j then (((L : ℝ) ^ j) ^ 4)⁻¹ else 0) ≤
      2 * (((L : ℝ) ^ i) ^ 4)⁻¹ := by
  set r : ℝ := ((L : ℝ) ^ 4)⁻¹ with hr
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL4 : (16 : ℝ) ≤ (L : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 4
    norm_num at h
    exact h
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 16⁻¹ := inv_anti₀ (by norm_num) hL4
  have hpow : ∀ j, (((L : ℝ) ^ j) ^ 4)⁻¹ = r ^ j := fun j ↦ by
    rw [hr, inv_pow, pow_right_comm]
  simp only [hpow]
  rw [← sum_filter]
  have hfil : (range (k + 1)).filter (fun j ↦ i ≤ j) = Ico i (k + 1) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfil]
  refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := pow_nonneg hr0 i
  nlinarith [mul_nonneg this (show (0 : ℝ) ≤ 1 - 2 * r by linarith)]

/-- **Counting the level bonds through a site**: a sum over the level bonds of `G_j` times the
sums of `f ≥ 0` over the two blocks of the bond is at most `2 d ∑_j G_j ∑_{x, j(x) ≤ j} f x`:
each site lies in the first block of `d` bonds and in the second block of `d` bonds of each level,
and the blocks of a bond of level `j` have layers `≤ j`. -/
theorem sum_ite_isLevelBond_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    (G : ℕ → ℝ) (hG : ∀ j, 0 ≤ G j) (f : (ι → ZMod n) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ j ∈ range (k + 1), ∑ y, ∑ μ, (if IsLevelBond S L k Ω j y μ then G j *
        (∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), f x +
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
            y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), f x) else 0) ≤
      ∑ j ∈ range (k + 1), G j * (2 * Fintype.card ι *
        ∑ x, (if layer k Ω x ≤ j then f x else 0)) := by
  refine sum_le_sum fun j _ ↦ ?_
  have hsum : ∀ (g : (ι → ZMod n) → ℝ) (c : (ι → ZMod n) → (ι → ZMod n)),
      ∑ y, ∑ x, (if c x = y then g x else 0) = ∑ x, g x := fun g c ↦ by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ Fintype.sum_ite_eq (c x) (fun _ ↦ g x)
  have hB : ∀ y μ, (if IsLevelBond S L k Ω j y μ then G j *
        (∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), f x +
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
            y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), f x) else 0) ≤
      G j * (∑ x, (if blockCorner L j x = y then (if layer k Ω x ≤ j then f x else 0) else 0) +
        ∑ x, (if blockCorner L j x - (L ^ j) • (Pi.single μ 1 : ι → ZMod n) = y then
          (if layer k Ω x ≤ j then f x else 0) else 0)) := by
    intro y μ
    split_ifs with hb
    · obtain ⟨-, hy, hy', -, -⟩ := hb
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hG j)
      congr 1
      · rw [sum_filter]
        refine sum_congr rfl fun x _ ↦ ?_
        split_ifs with h1 h3
        · rfl
        · exact absurd (hy x h1) h3
        · rfl
      · rw [sum_filter]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [sub_eq_iff_eq_add]
        split_ifs with h1 h3
        · rfl
        · exact absurd (hy' x h1) h3
        · rfl
    · refine mul_nonneg (hG j) (add_nonneg ?_ ?_) <;>
        exact sum_nonneg fun x _ ↦ by split_ifs <;> simp [hf x]
  calc ∑ y, ∑ μ, (if IsLevelBond S L k Ω j y μ then G j *
        (∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), f x +
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
            y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), f x) else 0)
      ≤ ∑ y, ∑ μ : ι, G j *
        (∑ x, (if blockCorner L j x = y then (if layer k Ω x ≤ j then f x else 0) else 0) +
          ∑ x, (if blockCorner L j x - (L ^ j) • (Pi.single μ 1 : ι → ZMod n) = y then
            (if layer k Ω x ≤ j then f x else 0) else 0)) :=
        sum_le_sum fun y _ ↦ sum_le_sum fun μ _ ↦ hB y μ
    _ = ∑ μ : ι, ∑ y, G j *
        (∑ x, (if blockCorner L j x = y then (if layer k Ω x ≤ j then f x else 0) else 0) +
          ∑ x, (if blockCorner L j x - (L ^ j) • (Pi.single μ 1 : ι → ZMod n) = y then
            (if layer k Ω x ≤ j then f x else 0) else 0)) := sum_comm
    _ = ∑ μ : ι, G j * (2 * ∑ x, (if layer k Ω x ≤ j then f x else 0)) := by
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [← mul_sum, sum_add_distrib,
          hsum (fun x ↦ if layer k Ω x ≤ j then f x else 0) (blockCorner L j),
          hsum (fun x ↦ if layer k Ω x ≤ j then f x else 0)
            (fun x ↦ blockCorner L j x - (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), two_mul]
    _ = G j * (2 * Fintype.card ι * ∑ x, (if layer k Ω x ≤ j then f x else 0)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **A field with vanishing covariant cell sums vanishes on the sites of layer `0`.** -/
theorem euclideanField_eq_zero_of_layer_eq_zero {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {w : (ι → ZMod n) × κ → ℂ}
    (hw : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0)
    {x : ι → ZMod n} (hx : layer k Ω x = 0) : euclideanField w x = 0 := by
  have hbc : ∀ z : ι → ZMod n, blockCorner L 0 z = z := fun z ↦ funext fun ν ↦ by simp [blockCorner]
  have hc : layerCorner L k Ω x = x := by rw [layerCorner, hx, hbc]
  have hfil : univ.filter (fun y ↦ layerCorner L k Ω y = x) = {x} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      have hly : layer k Ω y = 0 := by
        rw [← layer_layerCorner hgeom.one_le hgeom.nested hgeom.block y, h, hx]
      rwa [layerCorner, hly, hbc] at h
    · rintro rfl
      exact hc
  have h := hw x hc
  rw [hfil, sum_singleton] at h
  have hT : layerTransport o L k Ω U x = 1 := by
    have h0 : axialWord o (fun μ ↦ (((x μ - blockCorner L 0 x μ).val : ℕ) : ℤ)) = [] :=
      List.flatMap_eq_nil_iff.2 fun μ _ ↦ by simp [hbc]
    rw [layerTransport_eq_blockTransport, hx, blockTransport, h0, pathHolonomy_nil]
  simpa [hT] using h

/-- `sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le` from the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ d + 3` (level `0` reads none). -/
theorem sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le_of_near
    [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hL : 2 ≤ L) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : (Fintype.card ι : ℝ) + 3 ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {a : ℝ} (ha : 0 ≤ a) {w : (ι → ZMod n) × κ → ℂ}
    (hw : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0) :
    ∑ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
        levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
          ‖(levelLineSumMatrix univ o L k Ω U *ᵥ (torusDiffMatrix U *ᵥ w)) b‖ ^ 2 ≤
      24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2 *
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : 0 < L := hL1
  set ε₁ : ℝ := ((Fintype.card ι : ℝ) + 1) ^ 2 * L ^ 2 * κ₀ with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hbond : ∀ j ∈ range (k + 1), ∀ y μ, IsLevelBond univ L k Ω j y μ →
      levelBondWeight (Fintype.card ι) L j a *
          ‖levelLineSum o L j U (torusDiffMatrix U *ᵥ w) y μ‖ ^ 2 ≤
        (6 * a * ε₁ ^ 2 * (((L : ℝ) ^ j) ^ 4)⁻¹) *
          (∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖ ^ 2 +
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
              y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), ‖euclideanField w x‖ ^ 2) := by
    intro j hj y μ hb
    obtain ⟨hyc, hy, hy', hlay, -⟩ := hb
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
    have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      have hbc (z : ι → ZMod n) : blockCorner L 0 z = z := funext fun ν ↦ by simp [blockCorner]
      have hw0 : ∀ x, layer k Ω x = 0 → euclideanField w x = 0 := fun x hx ↦
        euclideanField_eq_zero_of_layer_eq_zero hgeom hw hx
      have e2 : (L ^ 0) • (Pi.single μ 1 : ι → ZMod n) = Pi.single μ 1 := by rw [pow_zero, one_smul]
      have hbt : ∀ (V : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
          (z : ι → ZMod n), blockTransport o L 0 V z = 1 := fun V z ↦ by
        have h0 : axialWord o (fun μ ↦ (((z μ - blockCorner L 0 z μ).val : ℕ) : ℤ)) = [] :=
          List.flatMap_eq_nil_iff.2 fun μ _ ↦ by simp [hbc]
        rw [blockTransport, h0, pathHolonomy_nil]
      have hline : levelLineSum o L 0 U (torusDiffMatrix U *ᵥ w) y μ = 0 := by
        have e1 : levelLineSum o L 0 U (torusDiffMatrix U *ᵥ w) y μ =
            euclideanField (torusDiffMatrix U *ᵥ w) (y, μ) := by
          simp [levelLineSum, hbc, hbt, lineTransport_zero, sum_filter]
        rw [e1, euclideanField_torusDiffMatrix_mulVec, hw0 y (Nat.le_zero.1 (hy y (hbc y))),
          hw0 _ (Nat.le_zero.1 (hy' _ (by rw [hbc, e2])))]
        simp
      rw [hline, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    set δ : ℝ := L ^ 2 * κ₀ / ((L : ℝ) ^ j) ^ 2 with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hUj : ∀ p : LatticePlaquette (ι → ZMod n) ι,
        torusDist p.site y ≤ (((Fintype.card ι + 2) * L ^ j : ℕ) : ℝ) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          δ := by
      intro p hp
      have hya := Abelian.torusDist_add_nsmul_single_le y (L ^ j) μ
      push_cast at hp hya
      have hnear : ∃ y', 0 < layer k Ω y' ∧ torusDist p.site y' ≤ rP * layerScale L k Ω y' := by
        have hm := mul_le_mul_of_nonneg_right hrP hLj.le
        rcases hlay with hz | hz
        · refine ⟨y, by rw [hz]; exact hj1, hp.trans ?_⟩
          rw [layerScale, hz]
          linarith
        · refine ⟨y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n), by rw [hz]; exact hj1, ?_⟩
          have t := torusDist_triangle p.site y (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))
          rw [torusDist_comm y] at t
          rw [layerScale, hz]
          linarith
      refine (hU p hnear).trans ?_
      have key : ∀ z, layer k Ω z = j → torusDist z p.site ≤
          ((Fintype.card ι : ℝ) + 3) * (L : ℝ) ^ j →
          κ₀ / layerScale L k Ω p.site ^ 2 ≤ δ := by
        intro z hz hd
        have hz' : layerScale L k Ω z = (L : ℝ) ^ j := by rw [layerScale, hz]
        rw [← hz'] at hd
        have h := div_layerScale_sq_le_of_torusDist_le hL1 hgeom.nested hsep (by positivity) hϱ
          hd hκ₀
        rw [hz'] at h
        exact h
      have hmono : ((Fintype.card ι : ℝ) + 2) * (L : ℝ) ^ j ≤
          ((Fintype.card ι : ℝ) + 3) * (L : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right (by linarith) hLj.le
      rcases hlay with hz | hz
      · refine key y hz ?_
        rw [torusDist_comm]
        linarith
      · refine key _ hz ?_
        have t := torusDist_triangle (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) y p.site
        rw [torusDist_comm y p.site] at t
        have e : ((Fintype.card ι : ℝ) + 3) * (L : ℝ) ^ j =
            (L : ℝ) ^ j + ((Fintype.card ι : ℝ) + 2) * (L : ℝ) ^ j := by ring
        rw [e]
        linarith
    have hnorm := norm_levelLineSum_torusDiffMatrix_mulVec_le hgeom ho ho' hw hjk hy hy' hδ0 hUj
    have hε : (((Fintype.card ι + 1) * L ^ j : ℕ) : ℝ) ^ 2 * δ = ε₁ := by
      have hLj' : (L : ℝ) ^ j ≠ 0 := hLj.ne'
      rw [hδ, hε₁]
      push_cast
      field_simp
    rw [hε] at hnorm
    have hcard : ∀ c : ι → ZMod n, blockCorner L j c = c →
        ((univ.filter fun x ↦ blockCorner L j x = c).card : ℝ) =
          ((L : ℝ) ^ j) ^ Fintype.card ι := by
      intro c hc
      have h := card_filter_blockCorner_eq hL0 hLn c
      rw [hc] at h
      rw [h]
      push_cast
      rfl
    have hyc' : blockCorner L j (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
        y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
      rw [blockCorner_add_pow_smul_single hL0 hLn, hyc]
    have hS := sq_sum_le_card_mul_sum_sq (s := univ.filter fun x ↦ blockCorner L j x = y)
      (f := fun x ↦ ‖euclideanField w x‖)
    have hS' := sq_sum_le_card_mul_sum_sq
      (s := univ.filter fun x ↦ blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))
      (f := fun x ↦ ‖euclideanField w x‖)
    rw [hcard y hyc] at hS
    rw [hcard _ hyc'] at hS'
    have hW : levelBondWeight (Fintype.card ι) L j a * ((L : ℝ) ^ j) ^ Fintype.card ι =
        a * (((L : ℝ) ^ j) ^ 4)⁻¹ := by
      have hLj' : (L : ℝ) ^ j ≠ 0 := hLj.ne'
      unfold levelBondWeight
      rw [pow_add]
      field_simp
    have h := levelBond_mul_sq_le_of_norm_le (W := levelBondWeight (Fintype.card ι) L j a)
      (by unfold levelBondWeight; positivity) (norm_nonneg _) hnorm hS hS'
    refine h.trans (le_of_eq ?_)
    rw [hW]
    ring
  rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq, lineAverageEnergy]
  calc _ ≤ ∑ j ∈ range (k + 1), ∑ y, ∑ μ, (if IsLevelBond univ L k Ω j y μ then
        (6 * a * ε₁ ^ 2 * (((L : ℝ) ^ j) ^ 4)⁻¹) *
          (∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖ ^ 2 +
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
              y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), ‖euclideanField w x‖ ^ 2)
        else 0) := by
        refine sum_le_sum fun j hj ↦ sum_le_sum fun y _ ↦ sum_le_sum fun μ _ ↦ ?_
        split_ifs with hb
        · exact hbond j hj y μ hb
        · exact le_rfl
    _ ≤ ∑ j ∈ range (k + 1), (6 * a * ε₁ ^ 2 * (((L : ℝ) ^ j) ^ 4)⁻¹) *
          (2 * Fintype.card ι *
            ∑ x, (if layer k Ω x ≤ j then ‖euclideanField w x‖ ^ 2 else 0)) :=
        sum_ite_isLevelBond_le univ (fun j ↦ 6 * a * ε₁ ^ 2 * (((L : ℝ) ^ j) ^ 4)⁻¹)
          (fun j ↦ by positivity) (fun x ↦ ‖euclideanField w x‖ ^ 2) (fun x ↦ by positivity)
    _ = ∑ x, (12 * Fintype.card ι * a * ε₁ ^ 2) * ‖euclideanField w x‖ ^ 2 *
          ∑ j ∈ range (k + 1), (if layer k Ω x ≤ j then (((L : ℝ) ^ j) ^ 4)⁻¹ else 0) := by
        simp only [mul_sum]
        refine sum_comm.trans (sum_congr rfl fun x _ ↦ sum_congr rfl fun j _ ↦ ?_)
        split_ifs <;> ring
    _ ≤ ∑ x, (12 * Fintype.card ι * a * ε₁ ^ 2) * ‖euclideanField w x‖ ^ 2 *
          (2 * (((L : ℝ) ^ layer k Ω x) ^ 4)⁻¹) :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (sum_range_ite_inv_pow_four_le hL (layer k Ω x) k) (by positivity)
    _ = _ := by
        rw [mul_sum, Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq, mul_sum, sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [layerScale]
        rw [show (euclideanField w x) i = w (x, i) from rfl]
        ring

/-- **The averaging energy of a gauge direction of `N(Q')` at a regular background** (the bound
`hQX` of `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` on a multiscale geometry; CMP 99 (1985),
389, (3.115) holds exactly for the print's averages `Q_j(U)`, `Q'_j(U)`, while for the covariant
line sums `levelLineSumMatrix` and the axial cell sums `layerCellSumMatrix` at `U ≠ 1` the line
sums need not vanish (INFERRED: no compiled instance of a nonzero defect)): for `L ≥ 2`, a
multiscale geometry separated by
`ϱ ≥ 2 (d + 3) L`, a field `U` whose plaquettes satisfy `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)^{-2}` and a
field `w` with vanishing covariant cell sums,
`∑_b W_b ‖(Q (D_U w))_b‖² ≤ 24 d a ((d + 1)² L² κ₀)² ∑_x ℓ(x)^{-4} ‖w x‖²`,
quadratic in `κ₀` (at `U = 1` the left side vanishes:
`levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec`). The hypothesis is on every plaquette;
it is a fair form of CMP 99a (1.7) for `Ω₀` the torus, slightly weaker than it (the layer of the
base site of the plaquette, not the largest layer of its corners; (1.9) omitted). No compiled
non-flat instance of it is stated in this file. -/
theorem sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le
    [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hL : 2 ≤ L) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {a : ℝ} (ha : 0 ≤ a) {w : (ι → ZMod n) × κ → ℂ}
    (hw : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0) :
    ∑ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
        levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
          ‖(levelLineSumMatrix univ o L k Ω U *ᵥ (torusDiffMatrix U *ᵥ w)) b‖ ^ 2 ≤
      24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2 *
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 :=
  sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le_of_near hgeom
    hL ho ho' hsep hϱ hκ₀ le_rfl (fun p _ ↦ hU p) ha hw

end Multiscale

end LatticeGauge
