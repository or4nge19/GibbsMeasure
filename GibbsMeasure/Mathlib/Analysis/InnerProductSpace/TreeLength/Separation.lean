/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import Mathlib.Data.Pi.Interval
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Domains meeting separated sets

For a finite set `X` of unit cubes of `ℤ^ι` (`EuclideanSpace.unitCube`), with linear size
`d(X) = treeLength S (unitCube '' X)` for any ambient `S` (Bałaban's `d_j` for `S = ⋃ X`, in units
of the cube side), and `d = #ι`:

* `ediam_biUnion_unitCube_le`: the union of the cubes has diameter at most `d(X) + 2√d` (a network
  meeting every cube joins any two of them, and each point is within `√d` of the network point in
  its cube);
* `ofReal_le_treeLength_add_of_dist_le`: if two points at distance `≥ D` lie within `ρ` of cubes
  of `X`, then `D ≤ d(X) + 2√d + 2ρ`;
* `card_le_of_unitCube_inter_closedBall`: at most `(2r + 2)ᵈ` cubes meet a closed ball of radius
  `r` (their corners lie in a box with at most `2r + 2` integers per side), and
  `card_le_of_unitCube_inter_unitCube_inter_closedBall`: at most `(2r + 2√d + 2)ᵈ` cubes meet a
  cube that meets it;
* in dimension four, [Y]'s forms: `ofReal_div_four_sub_four_le_treeLength` (`D/4 - 4 ≤ d(X)` for
  `ρ ≤ 3`, Lemma 3.4 (ii)) and `card_le_two_mul_add_six_pow_four` (`(2r + 6)⁴`, Lemma 3.4 (iv));
* `sum_exp_neg_mul_treeLength_le_of_separated`: on `ℤᵈ`, the wall-connected domains of a finite
  family, each with cubes within `ρ` of a set `A ⊆ closedBall x r` and of a set `B` at distance
  `≥ D` from `A`, satisfy `∑ e^{-(κ₁ + κ₂) d(X)} ≤ (2 (r + ρ) + 2)ᵈ e^{-κ₂ [D - 2√d - 2ρ]₊} K₀` for
  `κ₁ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`, `κ₂ ≥ 0`, `K₀ = e^{κ(d)} / (4d² (e - 1))` the domain count of
  `tsum_exp_neg_mul_treeLength_le`: each domain contains a cube near the ball, the domains through
  one cube sum to at most `K₀`, and each domain has `d(X) ≥ D - 2√d - 2ρ`
  (`Finset.sum_exp_neg_mul_le_card_mul`, a union bound);
* `sum_exp_neg_mul_torusTreeLength_le_of_separated`: the same on the torus `ℝᵈ / Nℤᵈ` for
  `torusTreeLength N`, every `N`, its sets represented by their periodic preimages in `ℝᵈ` (so
  that the Euclidean distance of the preimages is the torus distance): a witness near a periodic
  set is carried to every lift of a torus domain, and each torus cube near the torus ball has a
  lift near the ball in `ℝᵈ`;
* `sum_exp_neg_mul_treeLength_le_of_separated_smul`,
  `sum_exp_neg_mul_torusTreeLength_le_of_separated_smul`: both for cubes of side `s`, in the units
  of the sets: `(2 (r + ρ)/s + 2)ᵈ e^{-κ₂ [(D - 2ρ)/s - 2√d]₊} K₀`.

These are [Y] Lemma 3.4 (i)–(iv) (geometry and counting) and the sum over domains in the proof of
[Y] Lemma 3.5; Lemma 3.4 (v) (`C_tree`) is the domain count `tsum_exp_neg_mul_treeLength_le`
(torus: `tsum_exp_neg_mul_torusTreeLength_le`) at the rate `(3/4 - δ) κ ≥ κ(4)`. With `d = 4`,
`2√d = 4` and Bałaban's cubes of side `s`, (i) reads `|y₁ - y₂| ≤ s (d(X) + 8)` for points of the
hull `X⁺` (within `√d s` of `X`), and (iv) is `(2(R + 2)/s + 6)⁴`. In [Y] the torus is `𝕋_m`; its
tree length here is the host's `torusTreeLength` (the least tree length of a lift).
-/

@[expose] public section

open MeasureTheory Set SimpleGraph Metric
open scoped ENNReal NNReal

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- **The diameter of a union of cubes is at most its tree length plus `2√d`**: a network meeting
every cube of `X` joins points `t ∈ unitCube n`, `u ∈ unitCube m`, and `x ∈ unitCube n`,
`y ∈ unitCube m` are within `√d` of them. -/
theorem ediam_biUnion_unitCube_le (S : Set (EuclideanSpace ℝ ι)) (X : Finset (ι → ℤ)) :
    Metric.ediam (⋃ n ∈ X, unitCube n) ≤
      treeLength S (unitCube '' X) + ENNReal.ofReal (2 * √(Fintype.card ι)) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx
  obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
  refine le_treeLength_add_of_isConnected fun Γ hΓ _ hΓX => ?_
  obtain ⟨t, htn, htΓ⟩ := hΓX _ (mem_image_of_mem _ (Finset.mem_coe.2 hn))
  obtain ⟨u, hum, huΓ⟩ := hΓX _ (mem_image_of_mem _ (Finset.mem_coe.2 hm))
  have hs := Real.sqrt_nonneg (Fintype.card ι)
  calc edist x y ≤ edist x t + edist t u + edist u y := edist_triangle4 _ _ _ _
    _ ≤ ENNReal.ofReal √(Fintype.card ι) + μH[1] Γ + ENNReal.ofReal √(Fintype.card ι) := by
        gcongr
        · rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_le_sqrt_card_of_mem_unitCube hxn htn)
        · exact hΓ.isPreconnected.edist_le_hausdorffMeasure htΓ huΓ
        · rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_le_sqrt_card_of_mem_unitCube hum hym)
    _ = μH[1] Γ + ENNReal.ofReal (2 * √(Fintype.card ι)) := by
        rw [two_mul, ENNReal.ofReal_add hs hs]
        ring

/-- **Separated points force length** ([Y] Lemma 3.4 (i)–(iii), in units of the cube side): if
`a`, `b` with `D ≤ dist a b` lie within `ρ` of points `w`, `z` of cubes of `X`, then
`D ≤ d(X) + 2√d + 2ρ`. -/
theorem ofReal_le_treeLength_add_of_dist_le (S : Set (EuclideanSpace ℝ ι))
    {X : Finset (ι → ℤ)} {n m : ι → ℤ} (hn : n ∈ X) (hm : m ∈ X) {w z a b : EuclideanSpace ℝ ι}
    (hw : w ∈ unitCube n) (hz : z ∈ unitCube m) {ρ D : ℝ} (hwa : dist w a ≤ ρ)
    (hzb : dist z b ≤ ρ) (hD : D ≤ dist a b) :
    ENNReal.ofReal D ≤
      treeLength S (unitCube '' X) + ENNReal.ofReal (2 * √(Fintype.card ι) + 2 * ρ) := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans hwa
  have hs : 0 ≤ 2 * √(Fintype.card ι) := by positivity
  have hwz : ENNReal.ofReal (dist w z) ≤
      treeLength S (unitCube '' X) + ENNReal.ofReal (2 * √(Fintype.card ι)) := by
    rw [← edist_dist]
    exact (Metric.edist_le_ediam_of_mem (mem_biUnion (Finset.mem_coe.2 hn) hw)
      (mem_biUnion (Finset.mem_coe.2 hm) hz)).trans (ediam_biUnion_unitCube_le S X)
  calc ENNReal.ofReal D ≤ ENNReal.ofReal (dist w z + 2 * ρ) := by
        refine ENNReal.ofReal_le_ofReal (hD.trans ?_)
        calc dist a b ≤ dist a w + dist w z + dist z b := dist_triangle4 _ _ _ _
          _ ≤ dist w z + 2 * ρ := by rw [dist_comm a w]; linarith
    _ = ENNReal.ofReal (dist w z) + ENNReal.ofReal (2 * ρ) :=
        ENNReal.ofReal_add dist_nonneg (by positivity)
    _ ≤ _ := by
        rw [ENNReal.ofReal_add hs (by positivity), ← add_assoc]
        gcongr

/-- **Cubes meeting a ball** ([Y] Lemma 3.4 (iv)): at most `(2r + 2)ᵈ` unit cubes meet a closed
ball of radius `r ≥ 0`, since their corners lie in a box with at most `2r + 2` integers per side.
-/
theorem card_le_of_unitCube_inter_closedBall {x : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 ≤ r)
    {A : Finset (ι → ℤ)} (hA : ∀ n ∈ A, (unitCube n ∩ closedBall x r).Nonempty) :
    (A.card : ℝ) ≤ (2 * r + 2) ^ Fintype.card ι := by
  classical
  set lo : ι → ℤ := fun i => ⌈x i - r - 1⌉
  set hi : ι → ℤ := fun i => ⌊x i + r⌋
  have hsub : A ⊆ Finset.Icc lo hi := by
    intro n hn
    obtain ⟨w, hwn, hwx⟩ := hA n hn
    rw [Finset.mem_Icc]
    have hwi : ∀ i, |w i - x i| ≤ r := fun i => by
      have := (PiLp.dist_apply_le w x i).trans (mem_closedBall.1 hwx)
      rwa [Real.dist_eq] at this
    refine ⟨fun i => Int.ceil_le.2 ?_, fun i => Int.le_floor.2 ?_⟩
    · have := (abs_le.1 (hwi i)).1
      have := (hwn i).2
      linarith
    · have := (abs_le.1 (hwi i)).2
      have := (hwn i).1
      linarith
  calc (A.card : ℝ) ≤ (Finset.Icc lo hi).card := by exact_mod_cast Finset.card_le_card hsub
    _ = ∏ i, ((hi i + 1 - lo i).toNat : ℝ) := by
        rw [Pi.card_Icc]
        push_cast
        simp [Int.card_Icc]
    _ ≤ ∏ _i : ι, (2 * r + 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
        have h1 : ((hi i + 1 - lo i : ℤ) : ℝ) ≤ 2 * r + 2 := by
          push_cast
          have := Int.floor_le (x i + r)
          have := Int.le_ceil (x i - r - 1)
          simp only [hi, lo]
          linarith
        rcases le_or_gt 0 (hi i + 1 - lo i) with h | h
        · rw [show ((hi i + 1 - lo i).toNat : ℝ) = ((hi i + 1 - lo i : ℤ) : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg h]
          exact h1
        · rw [Int.toNat_of_nonpos h.le, Nat.cast_zero]
          positivity
    _ = (2 * r + 2) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

/-- **Cubes meeting a cube that meets a ball** ([Y] Lemma 3.4 (iv)): at most `(2r + 2√d + 2)ᵈ`
unit cubes meet a cube that meets a closed ball of radius `r ≥ 0`; for `d = 4` and a ball of
radius `(R + 2)/s` in units of the cube side `s`, this is [Y]'s `(2(R + 2)/s + 6)⁴`. -/
theorem card_le_of_unitCube_inter_unitCube_inter_closedBall {x : EuclideanSpace ℝ ι} {r : ℝ}
    (hr : 0 ≤ r) {A : Finset (ι → ℤ)}
    (hA : ∀ m ∈ A, ∃ n, (unitCube m ∩ unitCube n).Nonempty ∧
      (unitCube n ∩ closedBall x r).Nonempty) :
    (A.card : ℝ) ≤ (2 * r + 2 * √(Fintype.card ι) + 2) ^ Fintype.card ι := by
  have h := card_le_of_unitCube_inter_closedBall (x := x) (r := r + √(Fintype.card ι))
    (by positivity) (A := A) fun m hm => by
      obtain ⟨n, ⟨z, hzm, hzn⟩, w, hwn, hwx⟩ := hA m hm
      refine ⟨z, hzm, mem_closedBall.2 ?_⟩
      calc dist z x ≤ dist z w + dist w x := dist_triangle _ _ _
        _ ≤ √(Fintype.card ι) + r :=
            add_le_add (dist_le_sqrt_card_of_mem_unitCube hzn hwn) (mem_closedBall.1 hwx)
        _ = r + √(Fintype.card ι) := add_comm _ _
  calc (A.card : ℝ) ≤ (2 * (r + √(Fintype.card ι)) + 2) ^ Fintype.card ι := h
    _ = _ := by ring_nf

/-- **A union bound for size-weighted sums**: if every set of `𝒴` contains a point of `𝒜`, the
sets of `𝒴` through each point of `𝒜` have `∑ e^{-κ₁ σ(X)} ≤ K₀`, and `σ ≥ L₀` on `𝒴`, then
`∑_{X ∈ 𝒴} e^{-(κ₁ + κ₂) σ(X)} ≤ #𝒜 e^{-κ₂ L₀} K₀` for `κ₂ ≥ 0`. -/
theorem _root_.Finset.sum_exp_neg_mul_le_card_mul {α : Type*} [DecidableEq α]
    {𝒴 : Finset (Finset α)} {𝒜 : Finset α} {σ : Finset α → ℝ} {κ₁ κ₂ L₀ K₀ : ℝ}
    (hκ₂ : 0 ≤ κ₂) (hlow : ∀ X ∈ 𝒴, L₀ ≤ σ X) (hcover : ∀ X ∈ 𝒴, ∃ a ∈ 𝒜, a ∈ X)
    (hfib : ∀ a ∈ 𝒜, ∑ X ∈ 𝒴 with a ∈ X, Real.exp (-κ₁ * σ X) ≤ K₀) :
    ∑ X ∈ 𝒴, Real.exp (-(κ₁ + κ₂) * σ X) ≤ 𝒜.card * Real.exp (-κ₂ * L₀) * K₀ := by
  calc ∑ X ∈ 𝒴, Real.exp (-(κ₁ + κ₂) * σ X)
      ≤ ∑ X ∈ 𝒴, Real.exp (-κ₂ * L₀) * Real.exp (-κ₁ * σ X) :=
        Finset.sum_le_sum fun X hX => by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith [hlow X hX])
    _ = Real.exp (-κ₂ * L₀) * ∑ X ∈ 𝒴, Real.exp (-κ₁ * σ X) := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (-κ₂ * L₀) * ∑ a ∈ 𝒜, ∑ X ∈ 𝒴 with a ∈ X, Real.exp (-κ₁ * σ X) := by
        gcongr
        have hswap : ∑ a ∈ 𝒜, ∑ X ∈ 𝒴 with a ∈ X, Real.exp (-κ₁ * σ X) =
            ∑ X ∈ 𝒴, ∑ a ∈ 𝒜 with a ∈ X, Real.exp (-κ₁ * σ X) := by
          simp only [Finset.sum_filter]
          exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_le_sum fun X hX => ?_
        obtain ⟨a, ha𝒜, haX⟩ := hcover X hX
        exact Finset.single_le_sum (f := fun _ => Real.exp (-κ₁ * σ X))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_filter.2 ⟨ha𝒜, haX⟩)
    _ ≤ Real.exp (-κ₂ * L₀) * ∑ _a ∈ 𝒜, K₀ := by gcongr with a ha; exact hfib a ha
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- From `D ≤ T + c` in `ℝ≥0∞` with `T` finite and `c ≥ 0`, to `[D - c]₊ ≤ T` in `ℝ`. -/
theorem _root_.ENNReal.max_zero_sub_le_toReal {T : ℝ≥0∞} (hT : T ≠ ⊤) {D c : ℝ} (hc : 0 ≤ c)
    (h : ENNReal.ofReal D ≤ T + ENNReal.ofReal c) : max 0 (D - c) ≤ T.toReal := by
  refine max_le ENNReal.toReal_nonneg ?_
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hT, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add hT ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc] at h2
  have h3 : D ≤ (ENNReal.ofReal D).toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  linarith

/-- `√4 = 2`, the cube diameter in dimension four. -/
theorem sqrt_card_fin_four : √(Fintype.card (Fin 4) : ℝ) = 2 := by
  rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **[Y] Lemma 3.4 (ii)** in dimension four, in units of the cube side `s` (a distance `D` here is
`D L^{K-j}/M` in [Y]'s units): if two points at distance `≥ D` lie within `ρ ≤ 3` of cubes of `X`,
then `D/4 - 4 ≤ d(X)`. For [Y], the barycentres of plaquettes meeting the hull `X⁺` lie within
`√4 + ε/s ≤ 3` of `X` (`ε ≤ s`); the sharper `D - 4 - 2ρ ≤ d(X)` is
`ofReal_le_treeLength_add_of_dist_le`. -/
theorem ofReal_div_four_sub_four_le_treeLength (S : Set (EuclideanSpace ℝ (Fin 4)))
    {X : Finset (Fin 4 → ℤ)} {n m : Fin 4 → ℤ} (hn : n ∈ X) (hm : m ∈ X)
    {w z a b : EuclideanSpace ℝ (Fin 4)} (hw : w ∈ unitCube n) (hz : z ∈ unitCube m) {ρ D : ℝ}
    (hρ : ρ ≤ 3) (hwa : dist w a ≤ ρ) (hzb : dist z b ≤ ρ) (hD : D ≤ dist a b) :
    ENNReal.ofReal (D / 4 - 4) ≤ treeLength S (unitCube '' X) := by
  have h := ofReal_le_treeLength_add_of_dist_le S hn hm hw hz hwa hzb hD
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans hwa
  rw [sqrt_card_fin_four] at h
  by_cases hT : treeLength S (unitCube '' X) = ⊤
  · rw [hT]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hT]
  have h2 := ENNReal.max_zero_sub_le_toReal hT (by linarith) h
  rcases le_or_gt (D / 4 - 4) 0 with h' | h'
  · exact h'.trans ENNReal.toReal_nonneg
  · exact le_trans (by linarith) ((le_max_right _ _).trans h2)

/-- **[Y] Lemma 3.4 (iv)** in dimension four: at most `(2r + 6)⁴` unit cubes meet a cube that meets
a closed ball of radius `r ≥ 0`; for `r = (R + 2)/s` this is [Y]'s `a(R, K - j)`. -/
theorem card_le_two_mul_add_six_pow_four {x : EuclideanSpace ℝ (Fin 4)} {r : ℝ} (hr : 0 ≤ r)
    {A : Finset (Fin 4 → ℤ)}
    (hA : ∀ m ∈ A, ∃ n, (unitCube m ∩ unitCube n).Nonempty ∧
      (unitCube n ∩ closedBall x r).Nonempty) :
    (A.card : ℝ) ≤ (2 * r + 6) ^ 4 := by
  have h := card_le_of_unitCube_inter_unitCube_inter_closedBall hr hA
  rw [sqrt_card_fin_four, Fintype.card_fin] at h
  linarith

/-- The domain count `K₀ = e^{κ(d)} / (4d² (e - 1))` is nonnegative. -/
theorem domainCount_nonneg {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1)) := by
  have : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- **Domains through separated sets** (the sum over domains in [Y] Lemma 3.5): on `ℤᵈ`, let the
domains of a finite family `𝒴` be wall-connected, each with a cube within `ρ` of a set
`A ⊆ closedBall x r` and a cube within `ρ` of a set `B` at distance `≥ D` from `A`. For
`κ₁ ≥ κ(d) = 5ᵈ (2 log 2d + 1)` and `κ₂ ≥ 0`,
`∑_{X ∈ 𝒴} e^{-(κ₁ + κ₂) d(X)} ≤ (2 (r + ρ) + 2)ᵈ e^{-κ₂ [D - 2√d - 2ρ]₊} K₀`,
`K₀ = e^{κ(d)} / (4d² (e - 1))` the domain count (`tsum_exp_neg_mul_treeLength_le`). -/
theorem sum_exp_neg_mul_treeLength_le_of_separated {d : ℕ} (hd : 1 ≤ d)
    {𝒴 : Finset (Finset (Fin d → ℤ))}
    (h𝒴 : ∀ X ∈ 𝒴, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
      (X : Set (Fin d → ℤ))).Connected)
    {A B : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r ρ D κ₁ κ₂ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hκ₁ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hA : A ⊆ closedBall x r) (hAB : ∀ a ∈ A, ∀ b ∈ B, D ≤ dist a b)
    (hXA : ∀ X ∈ 𝒴, ∃ n ∈ X, ∃ w ∈ unitCube n, ∃ a ∈ A, dist w a ≤ ρ)
    (hXB : ∀ X ∈ 𝒴, ∃ n ∈ X, ∃ w ∈ unitCube n, ∃ b ∈ B, dist w b ≤ ρ) :
    ∑ X ∈ 𝒴, Real.exp (-(κ₁ + κ₂) *
        (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal) ≤
      (2 * (r + ρ) + 2) ^ d * Real.exp (-κ₂ * max 0 (D - 2 * √d - 2 * ρ)) *
        (Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1))) := by
  classical
  set 𝒜 : Finset (Fin d → ℤ) := 𝒴.biUnion fun X =>
    X.filter fun n => (unitCube n ∩ closedBall x (r + ρ)).Nonempty
  have h𝒜 : (𝒜.card : ℝ) ≤ (2 * (r + ρ) + 2) ^ d := by
    have := card_le_of_unitCube_inter_closedBall (x := x) (r := r + ρ) (by linarith) (A := 𝒜)
      fun n hn => by
        obtain ⟨X, -, hnX⟩ := Finset.mem_biUnion.1 hn
        exact (Finset.mem_filter.1 hnX).2
    rwa [Fintype.card_fin] at this
  refine (Finset.sum_exp_neg_mul_le_card_mul (𝒜 := 𝒜) hκ₂ (fun X hX => ?_) (fun X hX => ?_)
    (fun n _ => ?_)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h𝒜 (Real.exp_pos _).le) (domainCount_nonneg hd))
  · -- every domain of the family is long
    have htop : treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card)
        (le_self_add.trans (treeLength_add_one_le_card (h𝒴 X hX)))
    obtain ⟨n, hn, w, hw, a, ha, hwa⟩ := hXA X hX
    obtain ⟨m, hm, z, hz, b, hb, hzb⟩ := hXB X hX
    have h := ofReal_le_treeLength_add_of_dist_le (⋃ n ∈ X, unitCube n) hn hm hw hz hwa hzb
      (hAB a ha b hb)
    rw [Fintype.card_fin] at h
    rw [sub_sub]
    exact ENNReal.max_zero_sub_le_toReal htop (add_nonneg (by positivity) (by linarith)) h
  · -- each domain contains a cube near the ball
    obtain ⟨n, hn, w, hw, a, ha, hwa⟩ := hXA X hX
    refine ⟨n, Finset.mem_biUnion.2 ⟨X, hX, Finset.mem_filter.2 ⟨hn, w, hw, ?_⟩⟩, hn⟩
    have := mem_closedBall.1 (hA ha)
    exact mem_closedBall.2 (by linarith [dist_triangle w a x])
  · -- the domains through one cube sum to at most `K₀`
    set p : Finset (Fin d → ℤ) → Prop := fun X => n ∈ X ∧
      ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
        (X : Set (Fin d → ℤ))).Connected
    have hfilt : 𝒴.filter (n ∈ ·) = 𝒴.filter p :=
      Finset.filter_congr fun X hX => ⟨fun h => ⟨h, h𝒴 X hX⟩, fun h => h.1⟩
    rw [hfilt, ← Finset.sum_subtype_eq_sum_filter]
    exact ((summable_exp_neg_mul_treeLength hd n hκ₁).sum_le_tsum _
      fun _ _ => (Real.exp_pos _).le).trans (tsum_exp_neg_mul_treeLength_le hd n hκ₁)

/-- **Domains of the torus through separated sets** (the sum over domains in [Y] Lemma 3.5 on the
torus `ℝᵈ / Nℤᵈ`, in units of the cube side). Sets of the torus are represented by their periodic
preimages `A, B ⊆ ℝᵈ` (invariant under the lattice `Nℤᵈ` of vectors `t` with `t ≡ 0 mod N`), so
that `D ≤ dist a b` on `A × B` is the torus distance `≥ D`; `A` lies in the torus ball of radius
`r` about `x`. Let the domains `X ∈ 𝒴`, sets of torus cubes `(ℤ/N)ᵈ`, be wall-connected, each with
a lifted cube within `ρ` of `A` and one within `ρ` of `B`. For `κ₁ ≥ κ(d)`, `κ₂ ≥ 0`,
`∑_{X ∈ 𝒴} e^{-(κ₁ + κ₂) d_N(X)} ≤ (2 (r + ρ) + 2)ᵈ e^{-κ₂ [D - 2√d - 2ρ]₊} K₀`
(`d_N = torusTreeLength N`), with no condition on `N`. -/
theorem sum_exp_neg_mul_torusTreeLength_le_of_separated {d N : ℕ} (hd : 1 ≤ d)
    {𝒴 : Finset (Finset (Fin d → ZMod N))}
    (h𝒴 : ∀ X ∈ 𝒴, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).induce
      (X : Set (Fin d → ZMod N))).Connected)
    {A B : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r ρ D κ₁ κ₂ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hκ₁ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hAper : ∀ a ∈ A, ∀ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) →
      WithLp.toLp 2 (fun i => (t i : ℝ)) + a ∈ A)
    (hBper : ∀ b ∈ B, ∀ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) →
      WithLp.toLp 2 (fun i => (t i : ℝ)) + b ∈ B)
    (hA : ∀ a ∈ A, ∃ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) ∧
      dist a (WithLp.toLp 2 (fun i => (t i : ℝ)) + x) ≤ r)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, D ≤ dist a b)
    (hXA : ∀ X ∈ 𝒴, ∃ n : Fin d → ℤ, (fun i => (n i : ZMod N)) ∈ X ∧
      ∃ w ∈ unitCube n, ∃ a ∈ A, dist w a ≤ ρ)
    (hXB : ∀ X ∈ 𝒴, ∃ n : Fin d → ℤ, (fun i => (n i : ZMod N)) ∈ X ∧
      ∃ w ∈ unitCube n, ∃ b ∈ B, dist w b ≤ ρ) :
    ∑ X ∈ 𝒴, Real.exp (-(κ₁ + κ₂) * (torusTreeLength N X).toReal) ≤
      (2 * (r + ρ) + 2) ^ d * Real.exp (-κ₂ * max 0 (D - 2 * √d - 2 * ρ)) *
        (Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1))) := by
  classical
  set T : (Fin d → ℤ) → Fin d → ZMod N := fun n i => (n i : ZMod N) with hT
  have hTsub : ∀ n t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) → T (n - t) = T n := fun n t ht =>
    funext fun i => by simp [hT, ht i]
  have hcube : ∀ {n : Fin d → ℤ} {w : EuclideanSpace ℝ (Fin d)}, w ∈ unitCube n →
      ∀ t : Fin d → ℤ, WithLp.toLp 2 (fun i => (t i : ℝ)) + w ∈ unitCube (n + t) :=
    fun hw t => image_add_unitCube _ t ▸ mem_image_of_mem _ hw
  -- a witness near a periodic set is carried to every lift
  have hlift : ∀ {C : Set (EuclideanSpace ℝ (Fin d))},
      (∀ c ∈ C, ∀ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) →
        WithLp.toLp 2 (fun i => (t i : ℝ)) + c ∈ C) →
      ∀ X : Finset (Fin d → ZMod N),
      (∃ n : Fin d → ℤ, T n ∈ X ∧ ∃ w ∈ unitCube n, ∃ c ∈ C, dist w c ≤ ρ) →
      ∀ Z : Finset (Fin d → ℤ), Z.image T = X →
        ∃ n' ∈ Z, ∃ w' ∈ unitCube n', ∃ c' ∈ C, dist w' c' ≤ ρ := by
    rintro C hC X ⟨n, hnX, w, hw, c, hc, hwc⟩ Z hZ
    obtain ⟨n', hn'Z, hn'⟩ := Finset.mem_image.1 (hZ ▸ hnX : T n ∈ Z.image T)
    have ht : ∀ i, ((n' - n) i : ZMod N) = 0 := fun i => by
      have := congrFun hn' i
      simp only [hT] at this
      simp [this]
    refine ⟨n', hn'Z, WithLp.toLp 2 (fun i => ((n' - n) i : ℝ)) + w,
      by have := hcube hw (n' - n); rwa [add_sub_cancel] at this, _, hC c hc _ ht, ?_⟩
    rwa [dist_add_left]
  set 𝒜 : Finset (Fin d → ZMod N) := 𝒴.biUnion fun X =>
    X.filter fun y => ∃ n, T n = y ∧ (unitCube n ∩ closedBall x (r + ρ)).Nonempty
  have h𝒜 : (𝒜.card : ℝ) ≤ (2 * (r + ρ) + 2) ^ d := by
    set rep : (Fin d → ZMod N) → Fin d → ℤ := fun y =>
      if h : ∃ n, T n = y ∧ (unitCube n ∩ closedBall x (r + ρ)).Nonempty then h.choose else 0
    have hrep : ∀ y ∈ 𝒜, T (rep y) = y ∧ (unitCube (rep y) ∩ closedBall x (r + ρ)).Nonempty := by
      intro y hy
      obtain ⟨X, -, hyX⟩ := Finset.mem_biUnion.1 hy
      have h := (Finset.mem_filter.1 hyX).2
      simp only [rep, h, ↓reduceDIte]
      exact h.choose_spec
    have hinj : Set.InjOn rep 𝒜 := fun y hy y' hy' h => by
      rw [← (hrep y hy).1, ← (hrep y' hy').1, h]
    have := card_le_of_unitCube_inter_closedBall (x := x) (r := r + ρ) (by linarith)
      (A := 𝒜.image rep) fun n hn => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hn
        exact (hrep y hy).2
    rwa [Finset.card_image_of_injOn hinj, Fintype.card_fin] at this
  refine (Finset.sum_exp_neg_mul_le_card_mul (𝒜 := 𝒜) hκ₂ (fun X hX => ?_) (fun X hX => ?_)
    (fun y _ => ?_)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h𝒜 (Real.exp_pos _).le) (domainCount_nonneg hd))
  · -- every domain of the family is long, measured on any lift
    have htop : torusTreeLength N X ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card)
        (le_self_add.trans (torusTreeLength_add_one_le_card (h𝒴 X hX)))
    rw [sub_sub]
    refine ENNReal.max_zero_sub_le_toReal htop (add_nonneg (by positivity) (by linarith))
      (le_torusTreeLength_add fun Z hZ => ?_)
    obtain ⟨n, hn, w, hw, a, ha, hwa⟩ := hlift hAper X (hXA X hX) Z hZ
    obtain ⟨m, hm, z, hz, b, hb, hzb⟩ := hlift hBper X (hXB X hX) Z hZ
    have h := ofReal_le_treeLength_add_of_dist_le (⋃ n ∈ Z, unitCube n) hn hm hw hz hwa hzb
      (hAB a ha b hb)
    rwa [Fintype.card_fin] at h
  · -- each domain contains a torus cube with a lift near the ball
    obtain ⟨n, hn, w, hw, a, ha, hwa⟩ := hXA X hX
    obtain ⟨t, ht, hat⟩ := hA a ha
    refine ⟨T n, Finset.mem_biUnion.2 ⟨X, hX, Finset.mem_filter.2 ⟨hn, n - t,
      hTsub n t ht, _, by simpa [sub_eq_add_neg] using hcube hw (-t), ?_⟩⟩, hn⟩
    rw [mem_closedBall]
    have e : dist (WithLp.toLp 2 (fun i => -((t i : ℤ) : ℝ)) + w) x =
        dist w (WithLp.toLp 2 (fun i => (t i : ℝ)) + x) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply]
      ring
    rw [e]
    linarith [dist_triangle w a (WithLp.toLp 2 (fun i => (t i : ℝ)) + x)]
  · -- the torus domains through one torus cube sum to at most `K₀`
    set p : Finset (Fin d → ZMod N) → Prop := fun X => y ∈ X ∧
      ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).induce
        (X : Set (Fin d → ZMod N))).Connected
    have hfilt : 𝒴.filter (y ∈ ·) = 𝒴.filter p :=
      Finset.filter_congr fun X hX => ⟨fun h => ⟨h, h𝒴 X hX⟩, fun h => h.1⟩
    rw [hfilt, ← Finset.sum_subtype_eq_sum_filter]
    exact ((summable_exp_neg_mul_torusTreeLength hd y hκ₁).sum_le_tsum _
      fun _ _ => (Real.exp_pos _).le).trans (tsum_exp_neg_mul_torusTreeLength_le hd y hκ₁)

/-- **Domains through separated sets, with cubes of side `s`**:
`sum_exp_neg_mul_treeLength_le_of_separated` in the units of the sets, the cube `unitCube m` being
scaled to `s • unitCube m`. -/
theorem sum_exp_neg_mul_treeLength_le_of_separated_smul {d : ℕ} (hd : 1 ≤ d)
    {𝒴 : Finset (Finset (Fin d → ℤ))}
    (h𝒴 : ∀ X ∈ 𝒴, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
      (X : Set (Fin d → ℤ))).Connected)
    {A B : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {s r ρ D κ₁ κ₂ : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hκ₁ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hA : A ⊆ closedBall x r) (hAB : ∀ a ∈ A, ∀ b ∈ B, D ≤ dist a b)
    (hXA : ∀ X ∈ 𝒴, ∃ n ∈ X, ∃ w ∈ unitCube n, ∃ a ∈ A, dist (s • w) a ≤ ρ)
    (hXB : ∀ X ∈ 𝒴, ∃ n ∈ X, ∃ w ∈ unitCube n, ∃ b ∈ B, dist (s • w) b ≤ ρ) :
    ∑ X ∈ 𝒴, Real.exp (-(κ₁ + κ₂) *
        (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal) ≤
      (2 * (r + ρ) / s + 2) ^ d * Real.exp (-κ₂ * max 0 ((D - 2 * ρ) / s - 2 * √d)) *
        (Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1))) := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have hdist : ∀ p q : EuclideanSpace ℝ (Fin d), dist (s⁻¹ • p) (s⁻¹ • q) = dist p q / s :=
    fun p q => by rw [dist_smul₀, Real.norm_of_nonneg hs'.le, inv_mul_eq_div]
  have hdist' : ∀ (w p : EuclideanSpace ℝ (Fin d)), dist w (s⁻¹ • p) = dist (s • w) p / s :=
    fun w p => by rw [← hdist, inv_smul_smul₀ hs.ne']
  have hmem : ∀ {C : Set (EuclideanSpace ℝ (Fin d))},
      (∀ X ∈ 𝒴, ∃ n ∈ X, ∃ w ∈ unitCube n, ∃ a ∈ C, dist (s • w) a ≤ ρ) →
      ∀ X ∈ 𝒴, ∃ n ∈ X, ∃ w ∈ unitCube n, ∃ a ∈ (s⁻¹ • ·) '' C, dist w a ≤ ρ / s :=
    fun hC X hX => by
      obtain ⟨n, hn, w, hw, a, ha, h⟩ := hC X hX
      exact ⟨n, hn, w, hw, _, ⟨a, ha, rfl⟩, by rw [hdist']; gcongr⟩
  have h := sum_exp_neg_mul_treeLength_le_of_separated hd h𝒴 (A := (s⁻¹ • ·) '' A)
    (B := (s⁻¹ • ·) '' B) (x := s⁻¹ • x) (r := r / s) (ρ := ρ / s) (D := D / s)
    (by positivity) (by positivity) hκ₁ hκ₂
    (by
      rintro _ ⟨a, ha, rfl⟩
      rw [mem_closedBall, hdist]
      exact div_le_div_of_nonneg_right (mem_closedBall.1 (hA ha)) hs.le)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hdist]
      exact div_le_div_of_nonneg_right (hAB a ha b hb) hs.le)
    (hmem hXA) (hmem hXB)
  have e1 : 2 * (r / s + ρ / s) + 2 = 2 * (r + ρ) / s + 2 := by ring
  have e2 : D / s - 2 * √d - 2 * (ρ / s) = (D - 2 * ρ) / s - 2 * √d := by ring
  rwa [e1, e2] at h

/-- **Domains of the torus through separated sets, with cubes of side `s`**:
`sum_exp_neg_mul_torusTreeLength_le_of_separated` in the units of the sets, the torus being
`ℝᵈ / sNℤᵈ` and the cube `unitCube m` being scaled to `s • unitCube m`. -/
theorem sum_exp_neg_mul_torusTreeLength_le_of_separated_smul {d N : ℕ} (hd : 1 ≤ d)
    {𝒴 : Finset (Finset (Fin d → ZMod N))}
    (h𝒴 : ∀ X ∈ 𝒴, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).induce
      (X : Set (Fin d → ZMod N))).Connected)
    {A B : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {s r ρ D κ₁ κ₂ : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hκ₁ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂)
    (hAper : ∀ a ∈ A, ∀ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) →
      s • WithLp.toLp 2 (fun i => (t i : ℝ)) + a ∈ A)
    (hBper : ∀ b ∈ B, ∀ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) →
      s • WithLp.toLp 2 (fun i => (t i : ℝ)) + b ∈ B)
    (hA : ∀ a ∈ A, ∃ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) ∧
      dist a (s • WithLp.toLp 2 (fun i => (t i : ℝ)) + x) ≤ r)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, D ≤ dist a b)
    (hXA : ∀ X ∈ 𝒴, ∃ n : Fin d → ℤ, (fun i => (n i : ZMod N)) ∈ X ∧
      ∃ w ∈ unitCube n, ∃ a ∈ A, dist (s • w) a ≤ ρ)
    (hXB : ∀ X ∈ 𝒴, ∃ n : Fin d → ℤ, (fun i => (n i : ZMod N)) ∈ X ∧
      ∃ w ∈ unitCube n, ∃ b ∈ B, dist (s • w) b ≤ ρ) :
    ∑ X ∈ 𝒴, Real.exp (-(κ₁ + κ₂) * (torusTreeLength N X).toReal) ≤
      (2 * (r + ρ) / s + 2) ^ d * Real.exp (-κ₂ * max 0 ((D - 2 * ρ) / s - 2 * √d)) *
        (Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1))) := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have hdist : ∀ p q : EuclideanSpace ℝ (Fin d), dist (s⁻¹ • p) (s⁻¹ • q) = dist p q / s :=
    fun p q => by rw [dist_smul₀, Real.norm_of_nonneg hs'.le, inv_mul_eq_div]
  have hdist' : ∀ (w p : EuclideanSpace ℝ (Fin d)), dist w (s⁻¹ • p) = dist (s • w) p / s :=
    fun w p => by rw [← hdist, inv_smul_smul₀ hs.ne']
  have hshift : ∀ (t p : EuclideanSpace ℝ (Fin d)), t + s⁻¹ • p = s⁻¹ • (s • t + p) :=
    fun t p => by rw [smul_add, inv_smul_smul₀ hs.ne']
  have hper : ∀ {C : Set (EuclideanSpace ℝ (Fin d))},
      (∀ c ∈ C, ∀ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) →
        s • WithLp.toLp 2 (fun i => (t i : ℝ)) + c ∈ C) →
      ∀ c ∈ (s⁻¹ • ·) '' C, ∀ t : Fin d → ℤ, (∀ i, (t i : ZMod N) = 0) →
        WithLp.toLp 2 (fun i => (t i : ℝ)) + c ∈ (s⁻¹ • ·) '' C := by
    rintro C hC _ ⟨c, hc, rfl⟩ t ht
    exact ⟨_, hC c hc t ht, (hshift _ c).symm⟩
  have hmem : ∀ {C : Set (EuclideanSpace ℝ (Fin d))},
      (∀ X ∈ 𝒴, ∃ n : Fin d → ℤ, (fun i => (n i : ZMod N)) ∈ X ∧
        ∃ w ∈ unitCube n, ∃ a ∈ C, dist (s • w) a ≤ ρ) →
      ∀ X ∈ 𝒴, ∃ n : Fin d → ℤ, (fun i => (n i : ZMod N)) ∈ X ∧
        ∃ w ∈ unitCube n, ∃ a ∈ (s⁻¹ • ·) '' C, dist w a ≤ ρ / s :=
    fun hC X hX => by
      obtain ⟨n, hn, w, hw, a, ha, h⟩ := hC X hX
      exact ⟨n, hn, w, hw, _, ⟨a, ha, rfl⟩, by rw [hdist']; gcongr⟩
  have h := sum_exp_neg_mul_torusTreeLength_le_of_separated hd h𝒴 (A := (s⁻¹ • ·) '' A)
    (B := (s⁻¹ • ·) '' B) (x := s⁻¹ • x) (r := r / s) (ρ := ρ / s) (D := D / s)
    (by positivity) (by positivity) hκ₁ hκ₂ (hper hAper) (hper hBper)
    (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨t, ht, hat⟩ := hA a ha
      refine ⟨t, ht, ?_⟩
      rw [hshift, hdist]
      exact div_le_div_of_nonneg_right hat hs.le)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hdist]
      exact div_le_div_of_nonneg_right (hAB a ha b hb) hs.le)
    (hmem hXA) (hmem hXB)
  have e1 : 2 * (r / s + ρ / s) + 2 = 2 * (r + ρ) / s + 2 := by ring
  have e2 : D / s - 2 * √d - 2 * (ρ / s) = (D - 2 * ρ) / s - 2 * √d := by ring
  rwa [e1, e2] at h

end EuclideanSpace
