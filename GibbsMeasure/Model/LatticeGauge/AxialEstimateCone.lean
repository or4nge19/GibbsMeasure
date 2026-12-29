/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimateLocal

/-!
# The averaging estimates on read cones: CMP 98 Proposition 2 and CMP 99a (1.65), locally

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17 (CMP 98),
Propositions 1–2, p. 25, and the remark after (54) (it is enough to assume (52) on the blocks
read by the average); T. Bałaban, *Spaces of regular gauge field configurations on a lattice and
gauge fixing conditions*, CMP 99 (1985), 75 (CMP 99a), the iteration (1.65) of its Lemma 1
((1.24)–(1.25)) and its §F, (1.128)–(1.130). CMP 102b §F applies both on the cubes of its
Proposition 8 (F.md:9: "This, Proposition 2 from [4], and the generalized axial gauge conditions
imply (145)"; F.md:15: "The inequality (1.65) [6] implies further (146)"). The carrier had both
on the whole torus (`norm_plaquetteHolonomy_towerBlockAverageMap_sub_one_le_of_sq`,
`norm_finestAverage_sub_le_of_isTowerRelativeAxial`); this file states them with hypotheses on
the read cones only (leaf L1 of rs28/rs29):

* `norm_plaquetteHolonomy_levelAverage_sub_one_le_iterate_of_near`: **CMP 98 Proposition 1
  along the tower, on the read cone.** If the plaquettes of a field of level `m + k` within
  `L^k r + ((2 d + 3) L + 1) (1 + L + ⋯ + L^{k-1})` of the iterated block centre
  (`LargeField.levelCenter`) of a site `z` of level `m` are within `a` of `1`, and the smallness
  conditions of Proposition 1 hold at every step, the plaquettes of the `k`-fold special unitary
  average within `r` of `z` are within `Φᵏ(a)` of `1`, `Φ(x) = L² x + C₀ (L² x)²`.
* `norm_plaquetteHolonomy_levelAverage_sub_one_le_of_near`: **CMP 98 Proposition 2 on the read
  cone** ((54) with the remark after it; CMP 99a (1.128)): at `a = α₀ L^{-2k}` with `L ≥ 2` and
  `C₀ α₀ ≤ 1/3`, the bound is `α₀ + 2 C₀ α₀² < 2 α₀`, uniformly in `k`, the volume and `z`; the
  special unitary average needs `4 n (d + 1)² α₀ < 1` (its generators are then traceless,
  `AveragePlaquetteSpecialUnitary`).
* `norm_finestAverage_sub_le_of_isTowerRelativeAxial_of_blocks`: **the iteration (1.65) of
  CMP 99a on the read cones.** Let `U` be in the relative axial gauge of `U₀` on every level
  (`IsTowerRelativeAxial`, CMP 99a (1.19)) and let `S i` be sets of links of the levels such that
  the links of `S 0` have their averages within `a`, and every link of `S (i + 1)` either has its
  averages within `a` (the retained data, CMP 99a (1.35) on `Λ_j`) or has its coarse link in `S i`
  and the plaquettes of both fields over the two blocks of that coarse link within `δ (i + 1)`.
  Then the averages on `S i` are within `a + C_L ∑_{1 ≤ m ≤ i} δ m`,
  `C_L = π (2 (d + 1) L)² + 2 (2 d L + L + 1)²` (the local Lemma 1,
  `norm_sub_le_of_torusSpecialUnitaryRelativeAxial_of_blocks`).

**Constants.** `C₀ = 432 κ²`, `κ = π (d + 1) (2 d + 3)`, is the constant of the carrier's
Proposition 1 (CMP 98 leaves its `C` unspecified). The printed (1.65) has `11 d² α₀ + α₁`, from the
sharp Lemma 1 `4 d² α₀ + α₁` (1.25) and `δ_m = 2 α₀ L^{-2(k-m)}`: the local Lemma 1 here has
`C_L δ`, of the same order `O(d² α₀)` at `δ = 2 α₀ L^{-2}`, not the printed coefficient. The
consumer, CMP 102b (146), absorbs any constant depending on `d` and `L` only into
`9 d L² M ε₀` by the size of `M = R₁ M₁` (F.md:15), so Proposition 8 is unchanged.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-! ### CMP 98 Propositions 1 and 2 on the read cone -/

/-- **CMP 98 Proposition 1 along the tower, on the read cone** (T. Bałaban, CMP 98 (1985), 17,
(51) iterated as before (53), with the remark after (54)): let the torus of level `m` be not too
small and let the plaquettes of the field `U` of level `m + k` within
`R_k = L^k r + ((2 d + 3) L + 1) (1 + L + ⋯ + L^{k-1})` of the iterated block centre of the site
`z` of level `m` be within `a` of `1`, with the smallness conditions of Proposition 1 at every
step (`42 κ L² Φⁱ(a) ≤ 1` and the special unitary condition `n (2 (d + 1) L)² Φⁱ(a) < 2`,
`i < k`). Then the plaquettes of the `k`-fold average (`levelAverage`) within `r` of `z` are
within `Φᵏ(a)` of `1`, `Φ(x) = L² x + C₀ (L² x)²`, `C₀ = 432 κ²`, `κ = π (d + 1) (2 d + 3)`.
The radius `R_k` is the read cone: one step reads the plaquettes within `(2 d + 3) L + 1` of the
centre of a block, and block centres are at most `L` times as far apart as their blocks. -/
theorem norm_plaquetteHolonomy_levelAverage_sub_one_le_iterate_of_near {m : ℕ}
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m) (k : ℕ)
    (U : LevelField ι n L N (m + k)) {a : ℝ}
    (hsmall : ∀ i < k, 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) *
      ((L : ℝ) ^ 2 * (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (Real.pi * (Fintype.card ι + 1) *
        (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * x) ^ 2)^[i] a) ≤ 1)
    (hn : ∀ i < k, (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
      (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (Real.pi * (Fintype.card ι + 1) *
        (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * x) ^ 2)^[i] a) < 2)
    (z : ι → ZMod (towerSize L N m)) (r : ℝ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + k))) ι,
      torusDist p.site (LargeField.levelCenter L N m k z) ≤
        (L : ℝ) ^ k * r + ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ range k, (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ a)
    (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι) (hp : torusDist p.site z ≤ r) :
    ‖((plaquetteHolonomy (Pi.single · 1) (fun c ↦ levelAverage L N m k U c) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (Real.pi * (Fintype.card ι + 1) *
        (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * x) ^ 2)^[k] a := by
  induction k generalizing a with
  | zero =>
    exact hU p (hp.trans_eq (by simp))
  | succ k ih =>
    have hNk : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N (m + k) := by
      refine hN.trans (Nat.mul_le_mul_left L ?_)
      rw [towerSize_eq, towerSize_eq, pow_add, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) k))
    have h1 : ∀ w : LatticePlaquette (ι → ZMod (towerSize L N (m + k))) ι,
        torusDist w.site (LargeField.levelCenter L N m k z) ≤
          (L : ℝ) ^ k * r + ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ range k, (L : ℝ) ^ j →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k)) U) w :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (Real.pi * (Fintype.card ι + 1) *
            (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * x) ^ 2) a := by
      rintro ⟨z', μ, ν, hμν⟩ hw
      refine norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near U z'
        hμν (fun q hq ↦ ?_) hNk (by simpa using hsmall 0 (Nat.succ_pos k))
        (by simpa using hn 0 (Nat.succ_pos k))
      refine (congrArg (fun M : Matrix n n ℂ ↦ ‖M - 1‖)
        (coe_plaquetteHolonomy_toUnitaryField (L := L) (N := towerSize L N (m + k)) U q)).trans_le
        (hU q ?_)
      have hc := LatticeGauge.torusDist_torusBlockCenter_le (L := L)
        (N := towerSize L N (m + k)) z' (LargeField.levelCenter L N m k z)
      calc torusDist q.site (LargeField.levelCenter L N m (k + 1) z)
          ≤ torusDist q.site (torusBlockCenter L (towerSize L N (m + k)) z') +
            torusDist (torusBlockCenter L (towerSize L N (m + k)) z')
              (torusBlockCenter L (towerSize L N (m + k)) (LargeField.levelCenter L N m k z)) :=
            torusDist_triangle _ _ _
        _ ≤ ((2 * Fintype.card ι + 3) * L + 1) + L * ((L : ℝ) ^ k * r +
              ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ range k, (L : ℝ) ^ j) :=
            add_le_add hq (hc.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg L)))
        _ = (L : ℝ) ^ (k + 1) * r +
              ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
            rw [geom_sum_succ]
            ring
    have h2 := ih (torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k)) U)
      (fun i hi ↦ by
        have := hsmall (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      (fun i hi ↦ by
        have := hn (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this) h1
    rw [Function.iterate_succ_apply]
    exact h2

/-- **CMP 98 Proposition 2 on the read cone** (T. Bałaban, CMP 98 (1985), 17, (54), p. 25, with
the remark after it; the form (1.128) of CMP 99a §F): let `L ≥ 2`, `0 ≤ α₀`, `C₀ α₀ ≤ 1/3`
(Bałaban's `α₀ ≤ c₂`) and `4 n (d + 1)² α₀ < 1` (the special unitary average is the
double-contour average). If the plaquettes of the field `U` of level `m + k` (spacing
`η = L^{-k}` in the units of level `m`) within the read cone `R_k` of the iterated block centre of
`z` are within `α₀ η²` of `1` ((52) on the cone), the plaquettes of the `k`-fold average within
`r` of `z` are within `α₀ + 2 C₀ α₀² < 2 α₀` of `1`, uniformly in `k`, the volume and `z`;
`C₀ = 432 κ²`, `κ = π (d + 1) (2 d + 3)`. -/
theorem norm_plaquetteHolonomy_levelAverage_sub_one_le_of_near (hL : 2 ≤ L) {m : ℕ}
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m) (k : ℕ)
    (U : LevelField ι n L N (m + k)) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * α₀ < 1)
    (z : ι → ZMod (towerSize L N m)) (r : ℝ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + k))) ι,
      torusDist p.site (LargeField.levelCenter L N m k z) ≤
        (L : ℝ) ^ k * r + ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ range k, (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * k))
    (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι) (hp : torusDist p.site z ≤ r) :
    ‖((plaquetteHolonomy (Pi.single · 1) (fun c ↦ levelAverage L N m k U c) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      α₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
        α₀ ^ 2 := by
  set κ := Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκ
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ Real.pi * (Fintype.card ι + 1) := by nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk : (0 : ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  set a := α₀ / (L : ℝ) ^ (2 * k) with ha
  have ha0 : 0 ≤ a := by positivity
  have hC0 : (0 : ℝ) ≤ 432 * κ ^ 2 := by positivity
  have hak : (L : ℝ) ^ (2 * k) * a = α₀ := by rw [ha]; field_simp
  have key (j : ℕ) (hj : j ≤ k) : (L : ℝ) ^ (2 * j) * a ≤ α₀ := by
    rw [← hak]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) ha0
  -- `L² Φⁱ(a) ≤ 2 α₀` at the steps `i < k`
  have hstep (i : ℕ) (hi : i < k) :
      (L : ℝ) ^ 2 * (fun x ↦ (L : ℝ) ^ 2 * x + 432 * κ ^ 2 * ((L : ℝ) ^ 2 * x) ^ 2)^[i] a ≤
        2 * α₀ := by
    have hi' := iterate_sq_add_le hL' hC0 hC ha0 i (key i hi.le)
    set b := (L : ℝ) ^ (2 * i) * a with hb
    have hb0 : 0 ≤ b := by positivity
    have hB : (L : ℝ) ^ 2 * b ≤ α₀ := by
      have := key (i + 1) hi
      have e : (L : ℝ) ^ (2 * (i + 1)) * a = L ^ 2 * b := by ring
      rwa [e] at this
    have hbα : b ≤ α₀ := key i hi.le
    have hCb : 432 * κ ^ 2 * b ≤ 1 / 3 := by nlinarith
    have h := mul_le_mul_of_nonneg_left hi' (by positivity : (0 : ℝ) ≤ L ^ 2)
    have e : (L : ℝ) ^ 2 * (b + 2 * (432 * κ ^ 2) * b ^ 2) =
        L ^ 2 * b * (1 + 2 * (432 * κ ^ 2 * b)) := by ring
    rw [e] at h
    have h2 : (L : ℝ) ^ 2 * b * (1 + 2 * (432 * κ ^ 2 * b)) ≤ α₀ * (1 + 2 * (1 / 3)) := by
      have : 0 ≤ (L : ℝ) ^ 2 * b := by positivity
      have : 0 ≤ 432 * κ ^ 2 * b := by positivity
      nlinarith
    linarith
  have hmain := norm_plaquetteHolonomy_levelAverage_sub_one_le_iterate_of_near hN k U
    (a := a) (fun i hi ↦ ?_) (fun i hi ↦ ?_) z r hU p hp
  · refine hmain.trans ?_
    have := iterate_sq_add_le hL' hC0 hC ha0 k (key k le_rfl)
    rwa [hak] at this
  · -- the smallness of Proposition 1 at the step `i < k`
    have h1 := hstep i hi
    have h3 : 84 * κ * α₀ ≤ 1 := by
      have : κ * α₀ ≤ κ * (κ * α₀) := by
        have : 0 ≤ κ * α₀ := by positivity
        nlinarith
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 42 * κ)
    linarith
  · -- the special unitary condition at the step `i < k`
    have h1 := hstep i hi
    set δ := (fun x ↦ (L : ℝ) ^ 2 * x + 432 * κ ^ 2 * ((L : ℝ) ^ 2 * x) ^ 2)^[i] a with hδ
    have e : (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) ^ 2 * δ =
        4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * δ) := by
      push_cast
      ring
    rw [e]
    have hd0 : (0 : ℝ) ≤ 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 hd0
    have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ _)
    nlinarith

/-! ### The iteration (1.65) of CMP 99a on the read cones -/

/-- **The iteration (1.65) of CMP 99a on the read cones** (T. Bałaban, CMP 99 (1985), 75,
p. 87, "applying Lemma 1 many times"; with the locality remark after the proof of Lemma 1, p. 80),
from a level `m₀`: let `U` be in the relative axial gauge of `U₀` (CMP 99a (1.19)) on the levels
`m₀ < i + 1 ≤ K` (`IsTowerRelativeAxial` gives it at `m₀ = 0`), `δ (i + 1) ≥ 0` with
`n (2 (d + 1) L)² δ (i + 1) < 2` on those levels, and let `S i` be sets of links of the levels
`m₀ ≤ i ≤ K`. If the averages of `U` and `U₀` on the links of `S m₀` are within `a`, and every
link `l` of `S (i + 1)` either has its averages within `a` (the retained data, (1.35) on `Λ_j`)
or has its coarse link
`⟨⌊l.site / L⌋, l.dir⟩` in `S i` and the plaquettes of the averages of both fields on level
`i + 1` over the two blocks of that coarse link within `δ (i + 1)`, then on every link of `S i`
the averages are within `a + C_L ∑_{m₀ < m ≤ i} δ m`,
`C_L = π (2 (d + 1) L)² + 2 (2 d L + L + 1)²`. Each step is the local Lemma 1
(`norm_sub_le_of_torusSpecialUnitaryRelativeAxial_of_blocks`), which reads only the two blocks of
the coarse link; no lower bound on the torus is needed. CMP 102b (146) is the case of the links
of the cube `𝔖̃` below its level `m₀` (F.md:15), with `U₀ = 1`. -/
theorem norm_finestAverage_sub_le_of_isTowerRelativeAxial_of_blocks {K m₀ : ℕ} {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {U₀ U : LevelField ι n L N K}
    (hax : ∀ i, m₀ ≤ i → i < K → ∀ x : ι → ZMod (L * towerSize L N i),
      pathHolonomy (Pi.single · 1) (LargeField.finestAverage L N (i + 1) U)
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) =
        pathHolonomy (Pi.single · 1) (LargeField.finestAverage L N (i + 1) U₀)
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)))
    {δ : ℕ → ℝ} (hδ : ∀ i, m₀ ≤ i → i < K → 0 ≤ δ (i + 1))
    (hn : ∀ i, m₀ ≤ i → i < K →
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ (i + 1)) < 2)
    (S : (i : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N i)) ι)) {a : ℝ}
    (h0 : ∀ l ∈ S m₀, ‖((LargeField.finestAverage L N m₀ U l : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - LargeField.finestAverage L N m₀ U₀ l‖ ≤ a)
    (hS : ∀ i, m₀ ≤ i → i < K → ∀ l ∈ S (i + 1),
      ‖((LargeField.finestAverage L N (i + 1) U l : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - LargeField.finestAverage L N (i + 1) U₀ l‖ ≤ a ∨
      (⟨torusBlockIndex L (towerSize L N i) l.site, l.dir⟩ ∈ S i ∧
        IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) l.site,
          torusBlockIndex L (towerSize L N i) l.site + Pi.single l.dir 1} (δ (i + 1))
          (toUnitaryLevelField (LargeField.finestAverage L N (i + 1) U₀)) ∧
        IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) l.site,
          torusBlockIndex L (towerSize L N i) l.site + Pi.single l.dir 1} (δ (i + 1))
          (toUnitaryLevelField (LargeField.finestAverage L N (i + 1) U)))) :
    ∀ i, m₀ ≤ i → i ≤ K → ∀ l ∈ S i,
      ‖((LargeField.finestAverage L N i U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        LargeField.finestAverage L N i U₀ l‖ ≤
        a + (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)) * ∑ m ∈ Icc (m₀ + 1) i, δ m := by
  have hC : 0 ≤ Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
      2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2) := by positivity
  intro i hi₀
  induction i, hi₀ using Nat.le_induction with
  | base =>
    intro _ l hl
    rw [Icc_eq_empty (by omega), sum_empty, mul_zero, add_zero]
    exact h0 l hl
  | succ i hmi ih =>
    intro hi l hl
    rcases hS i hmi (by omega) l hl with h | ⟨hc, hp₀, hp⟩
    · refine h.trans (le_add_of_nonneg_right (mul_nonneg hC (sum_nonneg fun j hj ↦ ?_)))
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.1 hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact hδ j' (by omega) (by omega)
    have hstep := norm_sub_le_of_torusSpecialUnitaryRelativeAxial_of_blocks (L := L)
      (N := towerSize L N i) (δ := δ (i + 1)) ho ho'
      (W₀ := LargeField.finestAverage L N (i + 1) U₀)
      (W := LargeField.finestAverage L N (i + 1) U) (hax i hmi (by omega)) l.site l.dir hp₀ hp
      (hδ i hmi (by omega)) (hn i hmi (by omega))
      (a := a + (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)) * ∑ m ∈ Icc (m₀ + 1) i, δ m) (by
        rw [← LargeField.finestAverage_succ hi, ← LargeField.finestAverage_succ hi]
        exact ih (by omega) _ hc)
    refine hstep.trans_eq ?_
    rw [sum_Icc_succ_top (by omega)]
    ring

/-! ### CMP 102b (145): the coarse field in the global axial gauge from a site -/

/-- **CMP 102b (145) for the coarse field** (F.md:9; CMP 99a §F, (1.128)–(1.129); the gauge
`V₀ = V^{v₀}` of the proof of CMP 98 Proposition 1): let `L ≥ 2`, `0 ≤ α₀`, `C₀ α₀ ≤ 1/3`,
`4 n (d + 1)² α₀ < 1`, and let the coarse torus of level `m` have side at least `2 (R + 1)`. If
the plaquettes of the field `U` of level `m + k` on the read cone of the ball of radius `R + 1`
about `y` are within `α₀ η²` of `1` (`η = L^{-k}`), then the `k`-fold average of `U` in the axial
gauge from `y` (`baseAxial`, the "global axial gauge conditions" `Ū(Γ_{y,x}) = 1`) has its links
`⟨x, μ⟩` with `|x - y| ≤ R` within `R (α₀ + 2 C₀ α₀²) < 2 R α₀` of `1`. In CMP 102b the cube `𝔖̃`
lies in `Ω_{k-1}`, where (2) bounds the plaquettes by `L² ε₀ η²`: `α₀ = L² ε₀`, and the bound is
(145), `|Ū^k(x, x') - 1| < |x - y| 2 L² ε₀` with `|x - y| ≤ R`. The fine gauge transformation
realising this coarse gauge together with `Ax_k(𝔖̃^{(k)}, 1)` is not constructed here. -/
theorem norm_baseAxial_levelAverage_sub_one_le (hL : 2 ≤ L) {m : ℕ}
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m) (k : ℕ)
    (U : LevelField ι n L N (m + k)) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * α₀ < 1)
    (y : ι → ZMod (towerSize L N m)) {R : ℕ} (hRM : 2 * (R + 1) ≤ towerSize L N m)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + k))) ι,
      torusDist p.site (LargeField.levelCenter L N m k y) ≤
        (L : ℝ) ^ k * (R + 1) + ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ range k, (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * k))
    (l : LatticeLink (ι → ZMod (towerSize L N m)) ι) (hl : torusDist l.site y ≤ R) :
    ‖((baseAxial (toUnitaryLevelField (fun c ↦ levelAverage L N m k U c)) y l :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
      R * (α₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
        α₀ ^ 2) := by
  refine norm_baseAxial_sub_one_le_of_le (by positivity) y hRM (fun p hp ↦ ?_) l hl
  have h := norm_plaquetteHolonomy_levelAverage_sub_one_le_of_near hL hN k U hα₀ hC hn y
    ((R : ℝ) + 1) hU p hp
  have e : plaquetteHolonomy (Pi.single · 1)
      (toUnitaryLevelField (fun c ↦ levelAverage L N m k U c)) p =
      Matrix.specialUnitaryGroup.toUnitary
        (plaquetteHolonomy (Pi.single · 1) (fun c ↦ levelAverage L N m k U c) p) := by
    simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  rw [e]
  exact h

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **Witness of the plaquette hypotheses** of this file: the flat field of every level has its
plaquettes within every `b ≥ 0` of `1`. -/
theorem norm_plaquetteHolonomy_levelField_one_sub_one_le {m : ℕ}
    (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι) {b : ℝ} (hb : 0 ≤ b) :
    ‖((plaquetteHolonomy (Pi.single · 1) (1 : LevelField ι n L N m) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ b := by
  simpa [plaquetteHolonomy, squareHolonomy] using hb

end LatticeGauge
