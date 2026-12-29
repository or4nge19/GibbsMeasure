/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailPolymerGeometry
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.LatticeGreen
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The rooted polymer sums of the reference frame's tail

QED3.tex 31a47c5 eq:interacting-rooted-polymer-sum (l.18594–18607):
`∑_X e^{-(γ^F/4) d(u, X^+)} e^{-(κ-1) d_M(X)} ≤ 32 K_pol`. "The sum of `e^{-(γ^F/4) d(u, □^+)}`
over `M`-cubes is at most `32`. The neighboring `27` cubes contribute at most `27`; a cube `j`
layers away has distance at least `(j-1)M` … Use `γ^F M/4 ≥ 4` to sum the remaining geometric
tail. Assigning a cube of `X` and applying the anchored polymer sum `K_pol` proves" it. The same
sum at the rate `γ^F/2` is used at l.18664–18674. At the instance objects of the frame (the
polymers of `𝒫`, their unit-site one-neighbourhoods `X^+`, `d_M = Polymer.size`) the premises
`B_hpol`, `B_hpolD` and `B_hpol₁` of the tail are theorems under the print's `γ^F M ≥ 16`.

* `LatticeGauge.mul_torusSupDist_cubeIndex_le`: sites of two cubes `j` layers apart are at
  distance at least `M j - (M - 1)`.
* `AbelianGauge.Polymer.six_mul_sq_mul_exp_neg_le`, `sum_six_mul_sq_mul_exp_neg_le`: the shell
  series `∑_{j ≥ 2} 6 (2j+1)² e^{-4(j-1)} ≤ 4`.
* `AbelianGauge.Polymer.sum_cubeWeight_le`: the cube sum `∑_□ w(□) ≤ 31` of the layer weights.
* `AbelianGauge.Polymer.sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le`:
  eq:interacting-rooted-polymer-sum, `≤ 32 K₀` for `a M ≥ 4`, `κ ≥ κ₀`.
* `AbelianGauge.referenceTail_rootedPolymerSums_coarseTorus`: `B_hpol`, `B_hpolD`, `B_hpol₁` in
  the frame's form, and its witness; `AbelianGauge.eventually_sixteen_le_mul_pow`: the print's
  `γ^F M ≥ 16` for all large `m`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace LatticeGauge

/-- **Sites of two cubes `j` layers apart are at distance at least `M j - (M - 1)`** (QED3.tex
31a47c5 l.18601–18602, where the print uses the weaker `(j - 1) M`): on `(ℤ/n)^ι`, `n = M K`,
cubes of side `M`, `M d(⌊x/M⌋, ⌊y/M⌋) ≤ d(x, y) + M - 1`
(`mul_natAbs_valMinAbs_torusBlockIndex_sub_le` in the coordinate realising the cube
distance). -/
theorem mul_torusSupDist_cubeIndex_le {ι : Type*} [Fintype ι] [Nonempty ι] {Mn Kc n : ℕ}
    [NeZero Mn] [NeZero Kc] (hn : Mn * Kc = n) (x y : ι → ZMod n) :
    Mn * ZMod.torusSupDist (cubeIndex Mn Kc x) (cubeIndex Mn Kc y) ≤
      ZMod.torusSupDist x y + (Mn - 1) := by
  subst hn
  obtain ⟨μ, hμ⟩ := ZMod.exists_eq_torusSupDist (cubeIndex Mn Kc x) (cubeIndex Mn Kc y)
  rw [← hμ]
  have h := mul_natAbs_valMinAbs_torusBlockIndex_sub_le (L := Mn) (N := Kc) x y μ
  exact h.trans (Nat.add_le_add_right (ZMod.natAbs_valMinAbs_le_torusSupDist x y μ) _)

end LatticeGauge

namespace AbelianGauge.Polymer

open LatticeGauge

/-- **The shell term** `6 (2j + 1)² e^{-4(j-1)} ≤ 3 · 4^{-(j-2)}` for `j = i + 2 ≥ 2`, from
`e⁴ ≥ 50` and `(2j+3)² ≤ (49/25)(2j+1)²`. -/
theorem six_mul_sq_mul_exp_neg_le (i : ℕ) :
    6 * (2 * (i : ℝ) + 5) ^ 2 * Real.exp (-(4 * ((i : ℝ) + 1))) ≤ 3 * (1 / 4) ^ i := by
  have h50 : (50 : ℝ) ≤ Real.exp 4 := by
    have he : Real.exp 1 ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [← he]
    calc (50 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
  have hm4 : Real.exp (-4) ≤ 1 / 50 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h50
  induction i with
  | zero =>
    calc 6 * (2 * ((0 : ℕ) : ℝ) + 5) ^ 2 * Real.exp (-(4 * (((0 : ℕ) : ℝ) + 1)))
        = 150 * Real.exp (-4) := by norm_num
      _ ≤ 150 * (1 / 50) := by gcongr
      _ = 3 * (1 / 4) ^ 0 := by norm_num
  | succ i ih =>
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have e1 : -(4 * (((i + 1 : ℕ) : ℝ) + 1)) = -(4 * ((i : ℝ) + 1)) + -4 := by
      push_cast
      ring
    have e2 : 2 * ((i + 1 : ℕ) : ℝ) + 5 = 2 * (i : ℝ) + 7 := by
      push_cast
      ring
    have hsq : (2 * (i : ℝ) + 7) ^ 2 ≤ 49 / 25 * (2 * (i : ℝ) + 5) ^ 2 := by
      nlinarith [sq_nonneg (i : ℝ)]
    have hE : 0 ≤ Real.exp (-(4 * ((i : ℝ) + 1))) := (Real.exp_pos _).le
    have hP : (0 : ℝ) ≤ (1 / 4) ^ i := by positivity
    rw [e1, e2, Real.exp_add]
    calc 6 * (2 * (i : ℝ) + 7) ^ 2 * (Real.exp (-(4 * ((i : ℝ) + 1))) * Real.exp (-4))
        ≤ 6 * (49 / 25 * (2 * (i : ℝ) + 5) ^ 2) *
            (Real.exp (-(4 * ((i : ℝ) + 1))) * (1 / 50)) := by
          gcongr
      _ = 49 / 1250 * (6 * (2 * (i : ℝ) + 5) ^ 2 * Real.exp (-(4 * ((i : ℝ) + 1)))) := by ring
      _ ≤ 49 / 1250 * (3 * (1 / 4) ^ i) := by gcongr
      _ ≤ 3 * (1 / 4) ^ (i + 1) := by
          rw [pow_succ]
          linarith

/-- **The shell series** `∑_{j ∈ J} 6 (2j + 1)² e^{-4(j-1)} ≤ 4` for every finite set `J` of
naturals `j ≥ 2` (the geometric tail of QED3.tex 31a47c5 l.18603–18605, `γ^F M/4 ≥ 4`). -/
theorem sum_six_mul_sq_mul_exp_neg_le (J : Finset ℕ) (hJ : ∀ j ∈ J, 2 ≤ j) :
    ∑ j ∈ J, 6 * (2 * (j : ℝ) + 1) ^ 2 * Real.exp (-(4 * ((j : ℝ) - 1))) ≤ 4 := by
  have hinj : Set.InjOn (fun j : ℕ ↦ j - 2) J := fun a ha b hb hab ↦ by
    have h1 := hJ a ha
    have h2 := hJ b hb
    have hab' : a - 2 = b - 2 := hab
    omega
  have hterm : ∀ j ∈ J, 6 * (2 * (j : ℝ) + 1) ^ 2 * Real.exp (-(4 * ((j : ℝ) - 1))) =
      6 * (2 * ((j - 2 : ℕ) : ℝ) + 5) ^ 2 * Real.exp (-(4 * (((j - 2 : ℕ) : ℝ) + 1))) := by
    intro j hj
    have hc : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by
      rw [Nat.cast_sub (hJ j hj)]
      norm_num
    rw [hc, show -(4 * ((j : ℝ) - 2 + 1)) = -(4 * ((j : ℝ) - 1)) by ring]
    ring
  have hsum : Summable fun i : ℕ ↦ 3 * (1 / 4 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
  calc ∑ j ∈ J, 6 * (2 * (j : ℝ) + 1) ^ 2 * Real.exp (-(4 * ((j : ℝ) - 1)))
      = ∑ j ∈ J, 6 * (2 * ((j - 2 : ℕ) : ℝ) + 5) ^ 2 *
          Real.exp (-(4 * (((j - 2 : ℕ) : ℝ) + 1))) := sum_congr rfl hterm
    _ = ∑ i ∈ J.image (fun j : ℕ ↦ j - 2), 6 * (2 * ((i : ℕ) : ℝ) + 5) ^ 2 *
          Real.exp (-(4 * (((i : ℕ) : ℝ) + 1))) :=
        (sum_image (f := fun i : ℕ ↦ 6 * (2 * (i : ℝ) + 5) ^ 2 * Real.exp (-(4 * ((i : ℝ) + 1))))
          hinj).symm
    _ ≤ ∑ i ∈ J.image (fun j : ℕ ↦ j - 2), 3 * (1 / 4 : ℝ) ^ i :=
        sum_le_sum fun i _ ↦ six_mul_sq_mul_exp_neg_le i
    _ ≤ ∑' i : ℕ, 3 * (1 / 4 : ℝ) ^ i :=
        hsum.sum_le_tsum _ fun i _ ↦ by positivity
    _ = 4 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

/-- **The layer weight sum over the cubes** (QED3.tex 31a47c5 l.18598–18603): on the cube torus
`(ℤ/K)³`, with `w(□) = 1` for the cubes within one layer of `□₀` and `w(□) = e^{-4(j-1)}` for a
cube `j ≥ 2` layers away, `∑_□ w(□) ≤ 27 + 4 = 31`: at most `27` cubes within one layer
(`ZMod.card_filter_torusSupDist_le_one_le`), at most `6 (2j+1)²` at `j` layers
(`ZMod.card_filter_torusSupDist_eq_le`), and the shell series. -/
theorem sum_cubeWeight_le {Kc : ℕ} [NeZero Kc] (q₀ : Fin 3 → ZMod Kc) :
    ∑ q : Fin 3 → ZMod Kc, (if ZMod.torusSupDist q₀ q ≤ 1 then (1 : ℝ) else
      Real.exp (-(4 * ((ZMod.torusSupDist q₀ q : ℝ) - 1)))) ≤ 31 := by
  rw [sum_ite]
  have h1 : ∑ _q ∈ univ.filter (fun q : Fin 3 → ZMod Kc ↦ ZMod.torusSupDist q₀ q ≤ 1), (1 : ℝ) ≤
      27 := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    have h := (ZMod.card_filter_torusSupDist_le_one_le q₀).trans
      (by norm_num [Fintype.card_fin] : 3 ^ Fintype.card (Fin 3) ≤ 27)
    exact_mod_cast h
  have hshell : ∀ j, 1 ≤ j →
      #(univ.filter fun q : Fin 3 → ZMod Kc ↦ ZMod.torusSupDist q₀ q = j) ≤
        6 * (2 * j + 1) ^ 2 := by
    intro j hj
    have h := ZMod.card_filter_torusSupDist_eq_le (ι := Fin 3) (N := Kc) hj
    rw [Fintype.card_fin] at h
    have hmaps : ∀ q ∈ (univ.filter fun q : Fin 3 → ZMod Kc ↦ ZMod.torusSupDist q₀ q = j),
        q - q₀ ∈ (univ.filter fun p : Fin 3 → ZMod Kc ↦ ZMod.torusSupDist p 0 = j) := by
      intro q hq
      rw [mem_filter] at hq ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [← hq.2, ZMod.torusSupDist_comm q₀ q]
      have e := ZMod.torusSupDist_add_right (q - q₀) 0 q₀
      rw [sub_add_cancel, zero_add] at e
      exact e.symm
    exact le_trans (card_le_card_of_injOn (fun q ↦ q - q₀) hmaps
      (fun a _ b _ hab ↦ sub_left_injective hab)) (h.trans_eq (by norm_num))
  have h2 : ∑ q ∈ univ.filter (fun q : Fin 3 → ZMod Kc ↦ ¬ZMod.torusSupDist q₀ q ≤ 1),
      Real.exp (-(4 * ((ZMod.torusSupDist q₀ q : ℝ) - 1))) ≤ 4 := by
    rw [sum_comp (fun j : ℕ ↦ Real.exp (-(4 * ((j : ℝ) - 1))))
      (fun q ↦ ZMod.torusSupDist q₀ q)]
    have hJ : ∀ j ∈ (univ.filter (fun q : Fin 3 → ZMod Kc ↦ ¬ZMod.torusSupDist q₀ q ≤ 1)).image
        (fun q ↦ ZMod.torusSupDist q₀ q), 2 ≤ j := by
      intro j hj
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hj
      have := (mem_filter.1 hq).2
      omega
    refine le_trans (sum_le_sum fun j hj ↦ ?_) (sum_six_mul_sq_mul_exp_neg_le _ hJ)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hc : #((univ.filter (fun q : Fin 3 → ZMod Kc ↦ ¬ZMod.torusSupDist q₀ q ≤ 1)).filter
        fun q ↦ ZMod.torusSupDist q₀ q = j) ≤ 6 * (2 * j + 1) ^ 2 := by
      refine le_trans (card_le_card fun q hq ↦ ?_) (hshell j (by have := hJ j hj; omega))
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩
    exact_mod_cast hc
  linarith

/-- **eq:interacting-rooted-polymer-sum** (QED3.tex 31a47c5 l.18594–18607), a THEOREM, at any rate
`a` with `a M ≥ 4` (the print's `γ^F M/4 ≥ 4` at `a = γ^F/4`, l.18604; `a = γ^F/2` at
l.18664–18674): on the unit sites `(ℤ/n)³`, `n = M K`, for any family `𝒮` of polymers of `𝒫`
of the cube torus `(ℤ/K)³`, any site `u` and `κ ≥ κ₀`,
`∑_{X ∈ 𝒮} e^{-a d(u, X^+)} e^{-κ d_M(X)} ≤ 32 K₀`, `X^+` the unit-site one-neighbourhood,
`K₀ = count₀` (the print's `K_pol`, l.20875). The proof assigns to `X` the cube of a site next to
a point of `X^+` nearest to `u`, bounds `e^{-a d(u, X^+)}` by the layer weight of that cube
(`mul_torusSupDist_cubeIndex_le`), sums the anchored polymers (`sum_exp_neg_mul_size_le`) and the
weights (`sum_cubeWeight_le`). -/
theorem sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le {Mn Kc n : ℕ} [NeZero Mn] [NeZero Kc]
    [NeZero n] (hn : Mn * Kc = n) (𝒮 : Finset (Finset (Fin 3 → ZMod Kc)))
    (h𝒮 : ∀ X ∈ 𝒮, X ∈ connectedPolymers Kc) (u : Fin 3 → ZMod n) {a κ : ℝ}
    (ha : 4 ≤ a * Mn) (hκ : decay₀ ≤ κ) :
    ∑ X ∈ 𝒮, Real.exp (-(a * (ZMod.setTorusSupDist {u} ((univ : Finset (Fin 3 → ZMod n)).filter
        fun y ↦ ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) : ℝ))) *
      Real.exp (-(κ * size Kc X)) ≤ 32 * count₀ := by
  have hM0 : (0 : ℝ) < Mn := by exact_mod_cast NeZero.pos Mn
  have ha0 : 0 ≤ a := by
    by_contra h
    have : a * Mn < 0 := mul_neg_of_neg_of_pos (not_le.1 h) hM0
    linarith
  set w : (Fin 3 → ZMod Kc) → ℝ := fun q ↦
    if ZMod.torusSupDist (cubeIndex Mn Kc u) q ≤ 1 then (1 : ℝ) else
      Real.exp (-(4 * ((ZMod.torusSupDist (cubeIndex Mn Kc u) q : ℝ) - 1))) with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ by
    simp only [hw]
    split_ifs
    · exact zero_le_one
    · exact (Real.exp_pos _).le
  have hstep : ∀ X ∈ 𝒮,
      Real.exp (-(a * (ZMod.setTorusSupDist {u} ((univ : Finset (Fin 3 → ZMod n)).filter
        fun y ↦ ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) : ℝ))) ≤
        ∑ q ∈ univ.filter (· ∈ X), w q := by
    intro X hX
    obtain ⟨u', hu', y, hy, hdist⟩ := ZMod.exists_eq_setTorusSupDist (singleton_nonempty u)
      (nonempty_filter_exists_cubeIndex_mem hn (h𝒮 X hX))
    rw [mem_singleton.1 hu'] at hdist
    obtain ⟨s, hs, hys⟩ := (mem_filter.1 hy).2
    refine le_trans ?_ (single_le_sum (f := w) (fun q _ ↦ hw0 q)
      (mem_filter.2 ⟨mem_univ _, hs⟩))
    rw [hdist]
    have hL := mul_torusSupDist_cubeIndex_le hn u s
    have htri := ZMod.torusSupDist_triangle u y s
    have hlow : (Mn : ℝ) * ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) ≤
        ZMod.torusSupDist u y + Mn := by
      have hN : Mn * ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) ≤
          ZMod.torusSupDist u y + Mn := by
        have := NeZero.pos Mn
        omega
      exact_mod_cast hN
    have hd0 : (0 : ℝ) ≤ ZMod.torusSupDist u y := Nat.cast_nonneg _
    simp only [hw]
    split_ifs with hj
    · rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg ha0 hd0
    · rw [Real.exp_le_exp, neg_le_neg_iff]
      have hj1 : (1 : ℝ) ≤ ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) - 1 := by
        have : 2 ≤ ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) := by omega
        have : (2 : ℝ) ≤ ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) := by
          exact_mod_cast this
        linarith
      have hMd : (Mn : ℝ) * ((ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) : ℝ) - 1)
          ≤ ZMod.torusSupDist u y := by linarith
      calc 4 * ((ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) : ℝ) - 1)
          ≤ a * Mn * ((ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right ha (by linarith)
        _ = a * (Mn * ((ZMod.torusSupDist (cubeIndex Mn Kc u) (cubeIndex Mn Kc s) : ℝ) - 1)) :=
            by ring
        _ ≤ a * ZMod.torusSupDist u y := mul_le_mul_of_nonneg_left hMd ha0
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  calc ∑ X ∈ 𝒮, Real.exp (-(a * (ZMod.setTorusSupDist {u} ((univ : Finset (Fin 3 → ZMod n)).filter
        fun y ↦ ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) : ℝ))) *
        Real.exp (-(κ * size Kc X))
      ≤ ∑ X ∈ 𝒮, ∑ q ∈ univ.filter (· ∈ X), w q * Real.exp (-(κ * size Kc X)) := by
        refine sum_le_sum fun X hX ↦ ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hstep X hX) (Real.exp_pos _).le
    _ = ∑ q, ∑ X ∈ 𝒮 with q ∈ X, w q * Real.exp (-(κ * size Kc X)) := by
        simp only [sum_filter]
        exact sum_comm
    _ ≤ ∑ q, w q * count₀ := by
        refine sum_le_sum fun q _ ↦ ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 q)
        have h := sum_exp_neg_mul_size_le q (𝒮.filter (q ∈ ·))
          (fun X hX ↦ ⟨(mem_filter.1 hX).2, mem_connectedPolymers.1 (h𝒮 X (mem_filter.1 hX).1)⟩)
          hκ
        simpa only [neg_mul] using h
    _ = count₀ * ∑ q, w q := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ count₀ * 31 := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        rw [hw]
        exact sum_cubeWeight_le _
    _ ≤ 32 * count₀ := by linarith

end AbelianGauge.Polymer

namespace AbelianGauge

open LatticeGauge Polymer

/-- **The rooted polymer sums of the reference frame's tail** (QED3.tex 31a47c5
eq:interacting-rooted-polymer-sum l.18594–18607 at the rate `γ^F/4`, and at `γ^F/2`,
l.18664–18674), a THEOREM in the frame's form. WHAT DIFFERS, said first: the print's condition
`γ^F M/4 ≥ 4` (l.18604) is a hypothesis, `16 ≤ γ^F M` (not among the frame's premises; at a
fixed `γ^F > 0` it holds for all large `m`, `M = L^m`, `eventually_sixteen_le_mul_pow`); the
rate is `κ_V - 1 ≥ κ₀` and
`K_V ≥ K₀` (at the instance `κ_V = κ`, `κ - κ₀ ≥ 2`, and `K_V = K_pol = K₀`); `𝒳` is any family
of polymers of `𝒫`. On the unit sites `(ℤ/n)³`, `n = M K`, with the instance objects `X^+`,
`e_X(j) = d({π'(j)}, X^+)`, `d_Z(z, X) = d({z}, X^+)`, `d_M = Polymer.size`: the premises
`B_hpol` (rate `γ^F/4` at the generators), `B_hpolD` (rate `γ^F/2` at the sites of `P_c^+`) and
`B_hpol₁` (rate `γ^F/4` at the sites of `P_c^+`) over the fields `x ∈ Ωsf`. -/
theorem referenceTail_rootedPolymerSums_coarseTorus {Ξ F Jg : Type*} {Mn Kc n : ℕ} [NeZero Mn]
    [NeZero Kc] [NeZero n] (hn : Mn * Kc = n) (Ωsf : Set Ξ)
    (𝒳 : Ξ → Finset (Finset (Fin 3 → ZMod Kc)))
    (h𝒳 : ∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, X ∈ connectedPolymers Kc)
    (Xp : Finset (Fin 3 → ZMod Kc) → Finset (Fin 3 → ZMod n))
    (hXp : ∀ X, Xp X = univ.filter fun y ↦
      ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)
    (π' : Ξ → Jg → Fin 3 → ZMod n) (eX : Ξ → Finset (Fin 3 → ZMod Kc) → Jg → ℕ)
    (heX : ∀ x X j, eX x X j = ZMod.setTorusSupDist {π' x j} (Xp X))
    (dM : Ξ → Finset (Fin 3 → ZMod Kc) → ℝ) (hdM : ∀ x X, dM x X = Polymer.size Kc X)
    (Pz : Ξ → F → Finset (Fin 3 → ZMod n))
    (dZ : Ξ → (Fin 3 → ZMod n) → Finset (Fin 3 → ZMod Kc) → ℝ)
    (hdZ : ∀ x z X, dZ x z X = ZMod.setTorusSupDist {z} (Xp X)) {γF κV KV : ℝ}
    (hγM : 16 ≤ γF * Mn) (hκV : decay₀ + 1 ≤ κV) (hKV : count₀ ≤ KV) :
    (∀ x ∈ Ωsf, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) *
      Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 2 * dZ x z X)) *
      Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * dZ x z X)) *
      Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) := by
  have h4 : 4 ≤ γF / 4 * Mn := by linarith
  have h2 : 4 ≤ γF / 2 * Mn := by
    have hM0 : (0 : ℝ) ≤ Mn := Nat.cast_nonneg _
    nlinarith
  have hκ : decay₀ ≤ κV - 1 := by linarith
  have h32 : 32 * count₀ ≤ 32 * KV := by linarith
  refine ⟨fun x hx j ↦ ?_, fun x hx c z _ ↦ ?_, fun x hx c z _ ↦ ?_⟩
  · simp only [heX, hdM, hXp]
    exact (sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le hn (𝒳 x) (h𝒳 x hx) (π' x j) h4
      hκ).trans h32
  · simp only [hdZ, hdM, hXp]
    exact (sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le hn (𝒳 x) (h𝒳 x hx) z h2 hκ).trans h32
  · simp only [hdZ, hdM, hXp]
    exact (sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le hn (𝒳 x) (h𝒳 x hx) z h4 hκ).trans h32

/-- **The print's condition `γ^F M ≥ 16` holds for all large `m`** (QED3.tex 31a47c5 l.18604,
`γ^F M/4 ≥ 4`, `M = L^m`): for a fixed `γ^F > 0` and `L ≥ 2`, eventually in `m`,
`16 ≤ γ^F L^m`; the hypothesis `hγM` of `referenceTail_rootedPolymerSums_coarseTorus` at the
frame's cube side, in the frame's quantifier `∀ᶠ m in atTop`. -/
theorem eventually_sixteen_le_mul_pow {γF : ℝ} (hγ : 0 < γF) {L : ℕ} (hL : 2 ≤ L) :
    ∀ᶠ m in Filter.atTop, 16 ≤ γF * ((L ^ m : ℕ) : ℝ) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have h := (tendsto_pow_atTop_atTop_of_one_lt hL1).eventually_ge_atTop (16 / γF)
  filter_upwards [h] with m hm
  rw [div_le_iff₀ hγ] at hm
  rw [Nat.cast_pow]
  linarith

/-- **Witness at non-constant data** for `referenceTail_rootedPolymerSums_coarseTorus`: on
`(ℤ/48)³` with cubes of side `M = 16` (the cube torus `(ℤ/3)³`), every polymer of `𝒫`,
`γ^F = 1` (so `γ^F M = 16`), `κ_V = κ₀ + 1`, `K_V = K₀`: every hypothesis holds, and
eq:interacting-rooted-polymer-sum holds at every unit site. -/
theorem referenceTail_rootedPolymerSums_coarseTorus_witness :
    ∀ u : Fin 3 → ZMod 48, ∑ X ∈ connectedPolymers 3,
      Real.exp (-(1 / 4 * (ZMod.setTorusSupDist {u} ((univ : Finset (Fin 3 → ZMod 48)).filter
        fun y ↦ ∃ y', cubeIndex 16 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) : ℝ))) *
        Real.exp (-((decay₀ + 1 - 1) * Polymer.size 3 X)) ≤ 32 * count₀ := by
  intro u
  have H := referenceTail_rootedPolymerSums_coarseTorus (Ξ := Unit) (F := Unit)
    (Jg := Fin 3 → ZMod 48) (Mn := 16) (Kc := 3) (n := 48) (hn := by norm_num)
    (Ωsf := Set.univ) (𝒳 := fun _ ↦ connectedPolymers 3) (h𝒳 := fun _ _ _ hX ↦ hX)
    (Xp := fun X ↦ univ.filter fun y ↦ ∃ y', cubeIndex 16 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)
    (hXp := fun _ ↦ rfl) (π' := fun _ j ↦ j)
    (eX := fun _ X j ↦ ZMod.setTorusSupDist {j} (univ.filter fun y ↦
      ∃ y', cubeIndex 16 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)) (heX := fun _ _ _ ↦ rfl)
    (dM := fun _ X ↦ Polymer.size 3 X) (hdM := fun _ _ ↦ rfl) (Pz := fun _ _ ↦ ∅)
    (dZ := fun _ z X ↦ ZMod.setTorusSupDist {z} (univ.filter fun y ↦
      ∃ y', cubeIndex 16 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)) (hdZ := fun _ _ _ ↦ rfl)
    (γF := 1) (κV := decay₀ + 1) (KV := count₀) (by norm_num) le_rfl le_rfl
  exact H.1 () (Set.mem_univ _) u

end AbelianGauge

/-- info:
'LatticeGauge.mul_torusSupDist_cubeIndex_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mul_torusSupDist_cubeIndex_le

/-- info:
'AbelianGauge.Polymer.six_mul_sq_mul_exp_neg_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.six_mul_sq_mul_exp_neg_le

/-- info:
'AbelianGauge.Polymer.sum_six_mul_sq_mul_exp_neg_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.sum_six_mul_sq_mul_exp_neg_le

/-- info:
'AbelianGauge.Polymer.sum_cubeWeight_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.sum_cubeWeight_le

/-- info:
'AbelianGauge.Polymer.sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le

/-- info:
'AbelianGauge.referenceTail_rootedPolymerSums_coarseTorus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_rootedPolymerSums_coarseTorus

/-- info:
'AbelianGauge.eventually_sixteen_le_mul_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_sixteen_le_mul_pow

/-- info:
'AbelianGauge.referenceTail_rootedPolymerSums_coarseTorus_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_rootedPolymerSums_coarseTorus_witness
