/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLiftedCube

/-!
# The level-`j` probe: its first differences and its cubes

The proof of eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18244–18259): "Put `i = k_* - j`
and `B_j = e^{-1} â_c^{[j]}`. Rescaling gives `e_j |∂B_j|_∞ ≤ a_j² a_*^{-3/2} C_β`
(eq:interacting-probe-derivative). Let `𝒬_j` be the `M`-cubes containing endpoints of the
supporting bonds of `B_j`. The buffered support cube yields
`|𝒬_j| ≤ 4((D_β^buf)³ M^{-3} a_j^{-3} + 8)`, `|𝒬_j| ≤ L^{3i} p_β`"
(eq:interacting-probe-cube-count).

WEAKER than the print, said first: eq:interacting-probe-derivative is a REDUCTION on the
first-difference clause of eq:interacting-external-probe-bound at the stop level
(`|∂ ĉ_c|_∞ ≤ C_β / e`, l.17254, from eq:interacting-uniform-probe-finite l.17200), a PREMISE; and
the level-`j` probe is written as `B_j = L^{(k_* - j)/2} ĉ` in link variables (the print's
`a^{[j]} = L^{-i/2} a^{[k_*]}` on the same fine bonds, eq:interacting-connection-rescaling
l.17110, read in link variables `η_j a^{[j]}`), not as an iterate of the carrier's one-step
scaling `connectionScale` (that identification is owed with the level family). The cube count
takes the containment of the supporting endpoints in the buffered cube (l.17214–17216,
l.17230–17231, l.18252–18258) as a PREMISE.

Units as in `ProbeLiftedCube`: fine sites `(ℤ/n)³`, cubes of side `s` (`s = L^j M` at level `j`),
`n = s N`; the print's `|∂B_j|_∞` is `L^{2j}` times the lattice first difference; a box of `w`
sites per coordinate has `w / s = D^buf / (M a_j)`.

* `LatticeGauge.exists_lt_cubeIndex_eq_add_of_val_sub_le`: a site at forward distance `≤ w` from
  `z` lies in one of the `⌊w/s⌋ + 2` cubes after the cube of `z`.
* `LatticeGauge.card_image_cubeIndex_le_of_val_sub_le`: the cubes of a set of sites in a forward
  box of `w` sites number at most `(⌊w/s⌋ + 2)^{|ι|}`.
* `AbelianGauge.add_two_pow_three_le_four_mul`: `(x + 2)³ ≤ 4 (x³ + 8)` for `x ≥ 0`.
* `AbelianGauge.card_probeCubes_le`: eq:interacting-probe-cube-count, both bounds.
* `AbelianGauge.exists_probeCubes_data`: the hypotheses of the cube count at a nonzero probe.
* `AbelianGauge.mul_sqrt_mul_abs_rescaledProbe_sub_le`: eq:interacting-probe-derivative.
* `AbelianGauge.exists_rescaledProbe_stop_data`: its premise at a nonzero stop probe.

The search (2026-11-16, `git grep -n -E` with `(theorem|lemma|def|abbrev|instance|structure|class)
+[^ ]*<fragment>`, tested on the qualified `IsWeightedImage.isUnit`; carrier, lgt and pinned
Mathlib): a level-`j` rescaled probe (fragments `[Rr]escaledProbe`, `[Ll]evelProbe`, `probeLevel`,
`[Rr]escal[^ ]*[Pp]robe`, `[Pp]robe[^ ]*[Rr]escal`, `connectionRescal`): 0 hits in each tree; a
cube count of a box (fragments `card_image_cubeIndex`, `cubeIndex[^ ]*card`): 0 hits.
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge

/-- **The cube of a site in a forward box**: on `(ℤ/n)^ι`, `n = s N`, a site `x` with
`(x_μ - z_μ).val ≤ w` lies in the cube `⌊z_μ/s⌋ + k` with `k < ⌊w/s⌋ + 2`. -/
theorem exists_lt_cubeIndex_eq_add_of_val_sub_le {ι : Type*} {s N n : ℕ} [NeZero s] [NeZero N]
    (hn : s * N = n) (z x : ι → ZMod n) (μ : ι) {w : ℕ} (hw : (x μ - z μ).val ≤ w) :
    ∃ k : ℕ, k < w / s + 2 ∧ cubeIndex s N x μ = cubeIndex s N z μ + (k : ZMod N) := by
  subst hn
  have hs := NeZero.pos s
  have hx : (x μ).val = ((z μ).val + (x μ - z μ).val) % (s * N) := by
    rw [← ZMod.val_add]
    congr 1
    ring
  have h0 : (z μ).val / s ≤ ((z μ).val + (x μ - z μ).val) / s := Nat.div_le_div_right (by omega)
  refine ⟨((z μ).val + (x μ - z μ).val) / s - (z μ).val / s, ?_, ?_⟩
  · have h1 : ((z μ).val + (x μ - z μ).val) / s ≤ ((z μ).val + w) / s :=
      Nat.div_le_div_right (by omega)
    have h2 : ((z μ).val + w) / s < (z μ).val / s + (w / s + 2) := by
      rw [Nat.div_lt_iff_lt_mul hs]
      have e1 := Nat.div_add_mod (z μ).val s
      have e2 := Nat.div_add_mod w s
      have m1 := Nat.mod_lt (z μ).val hs
      have m2 := Nat.mod_lt w hs
      nlinarith
    exact (tsub_lt_iff_left h0).2 (lt_of_le_of_lt h1 h2)
  · simp only [cubeIndex]
    rw [hx, Nat.mod_mul_right_div_self, ZMod.natCast_mod, Nat.cast_sub h0]
    ring

/-- **The cubes of a forward box**: on `(ℤ/n)^ι`, `n = s N`, the cubes of side `s` of a set of
sites `x` with `(x_μ - z_μ).val ≤ w` for every `μ` number at most `(⌊w/s⌋ + 2)^{|ι|}`. -/
theorem card_image_cubeIndex_le_of_val_sub_le {ι : Type*} [Fintype ι]
    {s N n : ℕ} [NeZero s] [NeZero N] (hn : s * N = n) (z : ι → ZMod n) {w : ℕ}
    (S : Finset (ι → ZMod n)) (hS : ∀ x ∈ S, ∀ μ, (x μ - z μ).val ≤ w) :
    (S.image (cubeIndex s N)).card ≤ (w / s + 2) ^ Fintype.card ι := by
  classical
  have hsub : S.image (cubeIndex s N) ⊆
      (Fintype.piFinset fun _ : ι ↦ range (w / s + 2)).image
        (fun k μ ↦ cubeIndex s N z μ + (k μ : ZMod N)) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    choose k hk hkx using fun μ ↦ exists_lt_cubeIndex_eq_add_of_val_sub_le hn z x μ (hS x hx μ)
    exact mem_image.2 ⟨k, Fintype.mem_piFinset.2 fun μ ↦ mem_range.2 (hk μ),
      funext fun μ ↦ (hkx μ).symm⟩
  calc (S.image (cubeIndex s N)).card
      ≤ ((Fintype.piFinset fun _ : ι ↦ range (w / s + 2)).image
          (fun k μ ↦ cubeIndex s N z μ + (k μ : ZMod N))).card := card_le_card hsub
    _ ≤ (Fintype.piFinset fun _ : ι ↦ range (w / s + 2)).card := card_image_le
    _ = (w / s + 2) ^ Fintype.card ι := by
      simp only [Fintype.card_piFinset, prod_const, card_range, card_univ]

end LatticeGauge

namespace AbelianGauge

open LatticeGauge

/-- `(x + 2)³ ≤ 4 (x³ + 8)` for `x ≥ 0` (the arithmetic of eq:interacting-probe-cube-count,
QED3.tex 31a47c5 l.18256–18257): the difference is `3 (x - 2)² (x + 2)`. -/
theorem add_two_pow_three_le_four_mul {x : ℝ} (hx : 0 ≤ x) : (x + 2) ^ 3 ≤ 4 * (x ^ 3 + 8) := by
  nlinarith [mul_nonneg (sq_nonneg (x - 2)) (by linarith : (0 : ℝ) ≤ x + 2)]

/-- **eq:interacting-probe-cube-count** (QED3.tex 31a47c5 l.18252–18259). PREMISE (named first,
the print's l.17214–17216, l.17230–17231, l.18252–18258 at level `j`): the endpoints of the
supporting bonds of the level-`j` probe
`B` lie in a forward box of `w` sites per coordinate from `z`, with `w / s ≤ D / (M a_j)` (the
buffered cube of side `D = D_β^buf` in level-`j` units over the cube side `M`). Then the cubes
`𝒬_j` of side `s` containing those endpoints obey `|𝒬_j| ≤ 4((D / (M a_j))³ + 8)`
(`= 4((D_β^buf)³ M^{-3} a_j^{-3} + 8)`), and, with `a_j Λ = a_*` (`Λ = L^i`),
`|𝒬_j| ≤ Λ³ p_β` for `p_β = (D / a_* + 2M + 4)³` (eq:interacting-support-number). -/
theorem card_probeCubes_le {s N n : ℕ} [NeZero s] [NeZero N] [NeZero n] (hn : s * N = n)
    (B : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ) (z : Fin 3 → ZMod n) {w : ℕ}
    (hB : ∀ (x : Fin 3 → ZMod n) (μ : Fin 3),
      (B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0) → ∀ ν, (x ν - z ν).val ≤ w)
    {D M aj as Λ : ℝ} (hD : 0 ≤ D) (hM : 1 ≤ M) (haj : 0 < aj) (hΛ : 1 ≤ Λ)
    (has : aj * Λ = as) (hw : (w : ℝ) / s ≤ D / (M * aj)) :
    ((((univ : Finset (Fin 3 → ZMod n)).filter fun x ↦
        ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (cubeIndex s N)).card : ℝ) ≤
        4 * ((D / (M * aj)) ^ 3 + 8) ∧
      ((((univ : Finset (Fin 3 → ZMod n)).filter fun x ↦
        ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (cubeIndex s N)).card : ℝ) ≤
        Λ ^ 3 * (D / as + 2 * M + 4) ^ 3 := by
  have hx0 : 0 ≤ D / (M * aj) := div_nonneg hD (mul_pos (by linarith) haj).le
  have hcnat := card_image_cubeIndex_le_of_val_sub_le hn z
    ((univ : Finset (Fin 3 → ZMod n)).filter fun x ↦
      ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0) (fun x hx ν ↦ by
        obtain ⟨μ, hμ⟩ := (mem_filter.1 hx).2
        exact hB x μ hμ ν)
  rw [Fintype.card_fin] at hcnat
  have hc : ((((univ : Finset (Fin 3 → ZMod n)).filter fun x ↦
      ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (cubeIndex s N)).card : ℝ) ≤
      (D / (M * aj) + 2) ^ 3 := by
    have h1 : ((((univ : Finset (Fin 3 → ZMod n)).filter fun x ↦
        ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (cubeIndex s N)).card : ℝ) ≤
        (((w / s : ℕ) : ℝ) + 2) ^ 3 := by exact_mod_cast hcnat
    have h2 : ((w / s : ℕ) : ℝ) ≤ D / (M * aj) := Nat.cast_div_le.trans hw
    exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  refine ⟨hc.trans (add_two_pow_three_le_four_mul hx0), hc.trans ?_⟩
  have hΛ0 : Λ ≠ 0 := (by linarith : (0 : ℝ) < Λ).ne'
  have h3 : D / (M * aj) ≤ Λ * (D / as) := by
    have e : Λ * (D / as) = D / aj := by
      rw [← has, mul_div_assoc', mul_comm aj Λ, mul_div_mul_left D aj hΛ0]
    rw [e]
    exact div_le_div_of_nonneg_left hD haj (le_mul_of_one_le_left haj.le hM)
  have h5 : 2 ≤ Λ * (2 * M + 4) := by nlinarith
  have h6 : Λ * (D / as + 2 * M + 4) = Λ * (D / as) + Λ * (2 * M + 4) := by ring
  have h4 : D / (M * aj) + 2 ≤ Λ * (D / as + 2 * M + 4) := by linarith
  calc (D / (M * aj) + 2) ^ 3 ≤ (Λ * (D / as + 2 * M + 4)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h4 3
    _ = Λ ^ 3 * (D / as + 2 * M + 4) ^ 3 := mul_pow _ _ _

/-- **The hypotheses of the cube count hold at a nonzero probe**: on `(ℤ/8)³`, the indicator of
the link `0 → e_0` is nonzero and the endpoints `0, e_0` of its supporting bond lie in the forward
box of one site from the origin. -/
theorem exists_probeCubes_data :
    ∃ B : LatticeLink (Fin 3 → ZMod 8) (Fin 3) → ℝ, B ≠ 0 ∧
      ∀ (x : Fin 3 → ZMod 8) (μ : Fin 3), (B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0) →
        ∀ ν, (x ν - (0 : Fin 3 → ZMod 8) ν).val ≤ 1 := by
  refine ⟨fun l ↦ if l.site = 0 ∧ l.dir = 0 then 1 else 0, fun h ↦ ?_, fun x μ h ν ↦ ?_⟩
  · have h0 := congrFun h ⟨0, 0⟩
    simp at h0
  · rw [Pi.zero_apply, sub_zero]
    rcases h with h | h
    · have hx : x = 0 := by
        by_contra hx
        exact h (by simp [hx])
      rw [hx]
      simp
    · have hx : x - Pi.single μ 1 = 0 ∧ μ = 0 := by
        by_contra hx
        exact h (by simp only [ite_eq_right_iff]; exact fun h' ↦ absurd h' hx)
      obtain ⟨hx, rfl⟩ := hx
      rw [sub_eq_zero] at hx
      rw [hx]
      rcases eq_or_ne ν 0 with rfl | hν
      · rw [Pi.single_eq_same]
        decide
      · rw [Pi.single_eq_of_ne hν, ZMod.val_zero]
        exact Nat.zero_le 1

/-- **eq:interacting-probe-derivative** (QED3.tex 31a47c5 l.18246–18251), "Rescaling gives",
REDUCTION on the first-difference clause of eq:interacting-external-probe-bound at the stop
level `k = k_*` (l.17254, `|∂ ĉ_c|_∞ ≤ C_β / e`; here `L^{2k} |Δ ĉ| ≤ C_β / e` in link
variables), a PREMISE named first. For the level-`j` probe `B_j = L^{(k - j)/2} ĉ` (link
variables; the print's `a^{[j]} = L^{-i/2} a^{[k_*]}`, `i = k - j`), with `a_j = L^{j - N}`,
`a_* = L^{k - N}` and `e_j = e √a_j` (eq:interacting-physical-scales), every lattice first
difference obeys `e_j L^{2j} |Δ B_j| ≤ a_j² a_*^{-3/2} C_β`; `L^{2j} |Δ B_j|` is the print's
`|∂B_j|_∞` at that bond. -/
theorem mul_sqrt_mul_abs_rescaledProbe_sub_le {n : ℕ} {L e Cβ : ℝ} (hL : 0 < L) (he : 0 < e)
    {j k N : ℕ} (ĉ : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hstop : ∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n),
      L ^ (2 * (k : ℝ)) * |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤ Cβ / e)
    (μ ν : Fin 3) (x : Fin 3 → ZMod n) :
    e * √(L ^ ((j : ℝ) - N)) * (L ^ (2 * (j : ℝ)) *
      |L ^ (((k : ℝ) - j) / 2) * ĉ ⟨x + Pi.single ν 1, μ⟩ -
        L ^ (((k : ℝ) - j) / 2) * ĉ ⟨x, μ⟩|) ≤
      (L ^ ((j : ℝ) - N)) ^ 2 * (L ^ ((k : ℝ) - N)) ^ (-(3 / 2 : ℝ)) * Cβ := by
  have hL2 : 0 < L ^ (2 * (k : ℝ)) := Real.rpow_pos_of_pos hL _
  have hED : e * |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤ Cβ * L ^ (-(2 * (k : ℝ))) := by
    have h' := mul_le_mul_of_nonneg_right (hstop μ ν x) he.le
    rw [div_mul_cancel₀ _ he.ne'] at h'
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ hL2]
    have hc : e * |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| * L ^ (2 * (k : ℝ)) =
        L ^ (2 * (k : ℝ)) * |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| * e := by ring
    rw [hc]
    exact h'
  have hsq : √(L ^ ((j : ℝ) - N)) = L ^ (((j : ℝ) - N) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
    congr 1
    ring
  have hp2 : (L ^ ((j : ℝ) - N)) ^ 2 = L ^ (2 * ((j : ℝ) - N)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hp3 : (L ^ ((k : ℝ) - N)) ^ (-(3 / 2 : ℝ)) = L ^ (((k : ℝ) - N) * (-(3 / 2 : ℝ))) :=
    (Real.rpow_mul hL.le _ _).symm
  have hpos : 0 < L ^ (((k : ℝ) - j) / 2) := Real.rpow_pos_of_pos hL _
  have habs : |L ^ (((k : ℝ) - j) / 2) * ĉ ⟨x + Pi.single ν 1, μ⟩ -
      L ^ (((k : ℝ) - j) / 2) * ĉ ⟨x, μ⟩| =
      L ^ (((k : ℝ) - j) / 2) * |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| := by
    rw [← mul_sub, abs_mul, abs_of_pos hpos]
  have hP : 0 ≤ L ^ (((j : ℝ) - N) / 2) * L ^ (2 * (j : ℝ)) * L ^ (((k : ℝ) - j) / 2) := by
    positivity
  have hexp : L ^ (((j : ℝ) - N) / 2) * L ^ (2 * (j : ℝ)) * L ^ (((k : ℝ) - j) / 2) *
      L ^ (-(2 * (k : ℝ))) =
      L ^ (2 * ((j : ℝ) - N)) * L ^ (((k : ℝ) - N) * (-(3 / 2 : ℝ))) := by
    rw [← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL]
    congr 1
    ring
  rw [hsq, habs, hp2, hp3]
  calc e * L ^ (((j : ℝ) - N) / 2) * (L ^ (2 * (j : ℝ)) *
        (L ^ (((k : ℝ) - j) / 2) * |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩|))
      = L ^ (((j : ℝ) - N) / 2) * L ^ (2 * (j : ℝ)) * L ^ (((k : ℝ) - j) / 2) *
          (e * |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩|) := by ring
    _ ≤ L ^ (((j : ℝ) - N) / 2) * L ^ (2 * (j : ℝ)) * L ^ (((k : ℝ) - j) / 2) *
          (Cβ * L ^ (-(2 * (k : ℝ)))) := mul_le_mul_of_nonneg_left hED hP
    _ = L ^ (2 * ((j : ℝ) - N)) * L ^ (((k : ℝ) - N) * (-(3 / 2 : ℝ))) * Cβ := by
        rw [← hexp]
        ring

/-- **The premise of eq:interacting-probe-derivative holds at a nonzero stop probe**: for every
`L > 0`, `e > 0` and stop level `k`, the indicator of the links at the origin of `(ℤ/n)³` obeys
`L^{2k} |Δ ĉ| ≤ C_β / e` with `C_β = e L^{2k}`. -/
theorem exists_rescaledProbe_stop_data {n : ℕ} [NeZero n] {L e : ℝ} (hL : 0 < L) (he : 0 < e)
    (k : ℕ) :
    ∃ ĉ : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ, ĉ ≠ 0 ∧
      ∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n),
        L ^ (2 * (k : ℝ)) * |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤
          e * L ^ (2 * (k : ℝ)) / e := by
  refine ⟨fun l ↦ if l.site = 0 then 1 else 0, fun h ↦ ?_, fun μ ν x ↦ ?_⟩
  · have h0 := congrFun h ⟨0, 0⟩
    simp at h0
  · rw [mul_div_cancel_left₀ _ he.ne']
    have hL2 : 0 < L ^ (2 * (k : ℝ)) := Real.rpow_pos_of_pos hL _
    have h1 : |(if x + Pi.single ν 1 = 0 then (1 : ℝ) else 0) - (if x = 0 then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    calc L ^ (2 * (k : ℝ)) * |(fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦
          if l.site = 0 then (1 : ℝ) else 0) ⟨x + Pi.single ν 1, μ⟩ -
          (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ if l.site = 0 then (1 : ℝ) else 0)
            ⟨x, μ⟩| =
          L ^ (2 * (k : ℝ)) * |(if x + Pi.single ν 1 = 0 then (1 : ℝ) else 0) -
            (if x = 0 then 1 else 0)| := rfl
      _ ≤ L ^ (2 * (k : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 hL2.le
      _ = L ^ (2 * (k : ℝ)) := mul_one _

end AbelianGauge
