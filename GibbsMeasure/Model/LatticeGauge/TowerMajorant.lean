/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexLinkStep
public import GibbsMeasure.Model.LatticeGauge.CurlNorm
public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare

/-!
# Majorants of the linearised averages in the curl-aware norm

The curl-aware scaled norm of W94 (`curlScaling`, `CurlNorm.norm_le_iff`) with a constant scale `σ`
on a torus: `‖Z‖ = max (sup ‖Z(l)‖ / σ, sup ‖curl Z(p)‖ / σ²)`. One averaging step multiplies the
scale by `L`.

* the curl part is exact: the curl of the linear block average is the average of the curls over
  the `L × L` squares, `‖curl Q Z‖ ≤ L² sup ‖curl Z‖` (W94's
  `norm_curlC_linearAverageC_le_of_forall`);
* `linearAverageC_curl_bounds`, `norm_ofFun_linearAverageC_le`: **the flat one-step majorant**
  (I1): with the Stokes bound of the loops (I2, W94's `norm_linearAverageC_le_of_curl`),
  `‖Q Z‖_{Lσ} ≤ (1 + C_S σ / L) ‖Z‖_σ`, `C_S = linkStokesConstant ι L`.
* `exists_stepAverageDeriv_curl_bounds`: **the one-step bounds at a background near `1`** in the
  gauge in which `q` is read: if the plaquettes are within `a₀` of `1` and the transports from
  every block centre along the paths of the double-contour average within `ε`, then
  `‖q(W) Z (c)‖ ≤ (1 + C_S σ / L) r (L σ) + C (a₀ + ε) r σ` and
  `‖curl q(W) Z (p)‖ ≤ r (L σ)² + 4 C (a₀ + ε) r σ` (`StepAverageCompare`): in the curl-aware norm
  the defect of these bounds is `C (a₀ + ε) / σ`, of order `σ` when `a₀ + ε = O(σ²)`.
* `towerAverageDeriv_one_curl_bounds`: **the flat tower majorant** (M2 at `θ = 0`): the averaged
  fields `Q_i(1) Y` of a fluctuation of the finest torus with `‖Y‖_σ ≤ r` satisfy
  `‖Q_i(1) Y‖_{σ L^{K-i}} ≤ P r`, `P = ∏_{i ≤ j < K} (1 + C_S σ L^{K-1-j} / L)`;
  `flatTowerDefect_le_exp`: `P ≤ exp (C_S σ L^K / (L (L - 1)))` for `L ≥ 2`, **uniform in `K`,
  `i` and the volume** when the coarsest scale `σ L^K` is bounded.

Searched: carrier: `curlScaling`, `CurlNorm.norm_le_iff`, `ScaledSup` (W94); `curlC_linearAverageC`
(`AveragePlaquette`); `norm_linearAverageC_le_of_curl`, `linkStokesConstant` (`ComplexLinkStep`);
`norm_curlC_linearAverageC_le_of_forall` (`ComplexAveragePlaquette`);
`linearAverageC_coe_towerAverageDeriv_one` (`TowerStep`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### One averaging step at the flat field -/

section Step

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The flat one-step majorant** (I1), in the bounds of the curl-aware norm: if `‖Z(l)‖ ≤ r σ`
and `‖curl Z(p)‖ ≤ r σ²`, the linear block average satisfies `‖Q Z (c)‖ ≤ (1 + C_S σ / L) r (Lσ)`
and `‖curl Q Z (p)‖ ≤ r (Lσ)²`: the straight path and the Stokes bound of the loops (I2) for the
links, the exact average of the curls for the plaquettes. -/
theorem linearAverageC_curl_bounds (Z : LatticeLink (ι → ZMod (L * N)) ι → A) {σ r : ℝ}
    (hr : 0 ≤ r) (hl : ∀ l, ‖Z l‖ ≤ r * σ)
    (hc : ∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ r * σ ^ 2) :
    (∀ c, ‖linearAverageC L N Z c‖ ≤ (1 + linkStokesConstant ι L * σ / L) * r * (L * σ)) ∧
      ∀ p, ‖curlC (Pi.single · 1) (linearAverageC L N Z) p‖ ≤ r * (L * σ) ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine ⟨fun c ↦ ?_, fun p ↦ ?_⟩
  · have h := norm_linearAverageC_le_of_curl Z c hl (by positivity) fun p _ ↦ hc p
    calc _ ≤ L * (r * σ) + linkStokesConstant ι L * (r * σ ^ 2) := h
      _ = (1 + linkStokesConstant ι L * σ / L) * r * (L * σ) := by field_simp
  · obtain ⟨z, μ, ν, h⟩ := p
    calc _ ≤ L ^ 2 * (r * σ ^ 2) :=
          norm_curlC_linearAverageC_le_of_forall Z z h fun _ _ _ _ _ _ ↦ hc _
      _ = r * (L * σ) ^ 2 := by ring

variable (ι A) in
/-- The curl-aware scaling of the torus `(ℤ/M)^ι` with the constant scale `σ`. -/
noncomputable abbrev constCurlScaling (M : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ScaledSupData ℂ (LatticeLink (ι → ZMod M) ι) (LatticePlaquette (ι → ZMod M) ι) A :=
  curlScaling (A := A) (Pi.single · (1 : ZMod M)) (fun _ ↦ σ) fun _ ↦ hσ

/-- **The flat one-step majorant in W94's norm** (I1): for the constant scales `σ` on the fine and
`L σ` on the coarse torus, `‖Q Z‖_{Lσ} ≤ (1 + C_S σ / L) ‖Z‖_σ`. -/
theorem norm_ofFun_linearAverageC_le {σ : ℝ} (hσ : 0 < σ)
    (Z : ScaledSup (constCurlScaling ι A (L * N) hσ)) :
    ‖ScaledSup.ofFun (constCurlScaling ι A N (mul_pos (Nat.cast_pos.2 (NeZero.pos L)) hσ))
        (linearAverageC L N (ScaledSup.toFun Z))‖ ≤
      (1 + linkStokesConstant ι L * σ / L) * ‖Z‖ := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h0 := (CurlNorm.norm_le_iff (norm_nonneg Z)).1 le_rfl
  obtain ⟨hl, hc⟩ := linearAverageC_curl_bounds (ScaledSup.toFun Z) (norm_nonneg Z)
    h0.1 h0.2
  have hS := linkStokesConstant_nonneg (ι := ι) L
  have hD : 1 ≤ 1 + linkStokesConstant ι L * σ / L := by
    have : 0 ≤ linkStokesConstant ι L * σ / L := by positivity
    linarith
  refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun c ↦ ?_, fun p ↦ ?_⟩
  · exact (hl c).trans (le_of_eq (by ring))
  · refine (hc p).trans ?_
    change ‖Z‖ * (L * σ) ^ 2 ≤ (1 + linkStokesConstant ι L * σ / L) * ‖Z‖ * (L * σ) ^ 2
    have h2 : 0 ≤ ‖Z‖ * ((L : ℝ) * σ) ^ 2 := by positivity
    calc ‖Z‖ * (L * σ) ^ 2 = 1 * (‖Z‖ * (L * σ) ^ 2) := (one_mul _).symm
      _ ≤ (1 + linkStokesConstant ι L * σ / L) * (‖Z‖ * (L * σ) ^ 2) :=
          mul_le_mul_of_nonneg_right hD h2
      _ = _ := by ring

/-- **The one-step bounds at a background near `1`** (the flat-gauge form of (I3)): there are
`C ≥ 0` and `ρ > 0`, depending on `d`, `L` and `A` only, such that on every torus, at every
background `W` with plaquettes within `a₀ < ρ` of `1` and transports from every block centre along
the prefixes of the paths of the double-contour average within `ε` of `1`, for every field `Y`
with `‖Y(l)‖ ≤ r σ` and `‖curl Y(p)‖ ≤ r σ²`:
`‖q(W) Y (c)‖ ≤ (1 + C_S σ / L) r (L σ) + C (a₀ + ε) r σ` and
`‖curl q(W) Y (p)‖ ≤ r (L σ)² + 4 C (a₀ + ε) r σ`. -/
theorem exists_stepAverageDeriv_curl_bounds (L : ℕ) [NeZero L] :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (N : ℕ) [NeZero N]
      (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ ε : ℝ}, 0 ≤ a₀ → a₀ < ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀) →
      (∀ c : LatticeLink (ι → ZMod N) ι, ∀ t ∈ loopIndex L,
        ∀ k ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length,
        ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N c.site)
          ((blockLoopWord L c.dir t.2.1 t.2.2).take k) : unitary A) : A) - 1‖ ≤ ε) →
      (∀ c : LatticeLink (ι → ZMod N) ι, ∀ k ≤ L,
        ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N c.site)
          ((List.replicate L (c.dir, true)).take k) : unitary A) : A) - 1‖ ≤ ε) →
      ∀ (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) {σ r : ℝ}, 0 ≤ r →
        (∀ l, ‖(Y l : A)‖ ≤ r * σ) →
        (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ r * σ ^ 2) →
        (∀ c, ‖(stepAverageDeriv L N W Y c : A)‖ ≤
          (1 + linkStokesConstant ι L * σ / L) * r * (L * σ) + C * (a₀ + ε) * (r * σ)) ∧
        ∀ p, ‖curlC (Pi.single · 1) (fun c ↦ (stepAverageDeriv L N W Y c : A)) p‖ ≤
          r * (L * σ) ^ 2 + 4 * (C * (a₀ + ε) * (r * σ)) := by
  obtain ⟨C, ρ, hC, hρ, H⟩ := exists_norm_stepAverageDeriv_sub_linearAverageC_le (ι := ι)
    (A := A) L
  refine ⟨C, ρ, hC, hρ, fun N _ W a₀ ε ha₀ ha₀ρ hW hpre hstr Y σ r hr hl hc ↦ ?_⟩
  obtain ⟨hl', hc'⟩ := linearAverageC_curl_bounds (L := L) (N := N) (fun l ↦ (Y l : A)) hr hl hc
  have hD : ∀ c, ‖(stepAverageDeriv L N W Y c : A) - linearAverageC L N (fun l ↦ (Y l : A)) c‖ ≤
      C * (a₀ + ε) * (r * σ) := fun c ↦ (H N W c ha₀ ha₀ρ fun t ht ↦
        norm_pathHolonomy_blockLoopWord_sub_one_le_sq ha₀ hW _ _ ht).2 (hpre c) (hstr c) Y hl
  refine ⟨fun c ↦ ?_, fun p ↦ ?_⟩
  · calc ‖(stepAverageDeriv L N W Y c : A)‖
        ≤ ‖linearAverageC L N (fun l ↦ (Y l : A)) c‖ +
          ‖(stepAverageDeriv L N W Y c : A) - linearAverageC L N (fun l ↦ (Y l : A)) c‖ :=
          norm_le_insert' _ _
      _ ≤ _ := add_le_add (hl' c) (hD c)
  · set Z : LatticeLink (ι → ZMod N) ι → A := fun c ↦ (stepAverageDeriv L N W Y c : A) -
      linearAverageC L N (fun l ↦ (Y l : A)) c with hZ
    have hsplit : curlC (Pi.single · 1) (fun c ↦ (stepAverageDeriv L N W Y c : A)) p =
        curlC (Pi.single · 1) (linearAverageC L N (fun l ↦ (Y l : A))) p +
          curlC (Pi.single · 1) Z p := by
      simp only [curlC_eq_sub, hZ]
      abel
    have hZc : ‖curlC (Pi.single · 1) Z p‖ ≤ 4 * (C * (a₀ + ε) * (r * σ)) := by
      rw [curlC_eq_sub]
      have h₁ := norm_sub_le (Z ⟨p.site, p.dir1⟩ + Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (Z ⟨p.site, p.dir2⟩)
      have h₂ := norm_sub_le (Z ⟨p.site, p.dir1⟩ + Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
        (Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
      have h₃ := norm_add_le (Z ⟨p.site, p.dir1⟩) (Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      linarith [hD ⟨p.site, p.dir1⟩, hD ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
        hD ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, hD ⟨p.site, p.dir2⟩]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hc' p) hZc)

end Step

/-! ### The tower at the flat field -/

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- The defect of the scales `σ L^{K-1-j}` of the steps `j + 1 → j`, `i ≤ j < K`. -/
noncomputable def flatTowerDefect (L K : ℕ) (σ : ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Ico i K, (1 + linkStokesConstant ι L * (σ * L ^ (K - 1 - j)) / L)

omit [LinearOrder ι] in
theorem one_le_flatTowerDefect (L K : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (i : ℕ) :
    1 ≤ flatTowerDefect (ι := ι) L K σ i := by
  refine one_le_prod₀ fun j _ ↦ ?_
  have := linkStokesConstant_nonneg (ι := ι) L
  have : 0 ≤ linkStokesConstant ι L * (σ * L ^ (K - 1 - j)) / L := by positivity
  linarith

omit [LinearOrder ι] in
/-- **The defect of the flat tower is bounded uniformly in the depth**:
`∏_{i ≤ j < K} (1 + C_S σ L^{K-1-j} / L) ≤ exp (C_S σ L^K / (L (L - 1)))` for `L ≥ 2`. -/
theorem flatTowerDefect_le_exp {L : ℕ} (hL : 2 ≤ L) (K : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (i : ℕ) :
    flatTowerDefect (ι := ι) L K σ i ≤
      Real.exp (linkStokesConstant ι L * σ * L ^ K / (L * (L - 1))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (0 : ℝ) < L - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hS := linkStokesConstant_nonneg (ι := ι) L
  set a : ℕ → ℝ := fun j ↦ linkStokesConstant ι L * (σ * L ^ (K - 1 - j)) / L with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ by positivity
  calc flatTowerDefect (ι := ι) L K σ i ≤ ∏ j ∈ Ico i K, Real.exp (a j) :=
        prod_le_prod₀ (fun j _ ↦ by linarith [ha0 j]) fun j _ ↦ by
          linarith [Real.add_one_le_exp (a j)]
    _ = Real.exp (∑ j ∈ Ico i K, a j) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (linkStokesConstant ι L * σ * L ^ K / (L * (L - 1))) := by
        refine Real.exp_le_exp.2 ?_
        have hgeom : ∑ j ∈ Ico i K, (L : ℝ) ^ (K - 1 - j) ≤ (L : ℝ) ^ K / (L - 1) := by
          calc ∑ j ∈ Ico i K, (L : ℝ) ^ (K - 1 - j) ≤ ∑ j ∈ range K, (L : ℝ) ^ (K - 1 - j) :=
                sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
                  simp only [mem_Ico] at hj
                  exact mem_range.2 hj.2) fun j _ _ ↦ by positivity
            _ = ∑ j ∈ range K, (L : ℝ) ^ j := sum_range_reflect (fun j ↦ (L : ℝ) ^ j) K
            _ = ((L : ℝ) ^ K - 1) / (L - 1) := geom_sum_eq (by linarith) K
            _ ≤ (L : ℝ) ^ K / (L - 1) := by
                gcongr
                linarith
        calc ∑ j ∈ Ico i K, a j =
              linkStokesConstant ι L * σ / L * ∑ j ∈ Ico i K, (L : ℝ) ^ (K - 1 - j) := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [ha]
              ring
          _ ≤ linkStokesConstant ι L * σ / L * ((L : ℝ) ^ K / (L - 1)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = linkStokesConstant ι L * σ * L ^ K / (L * (L - 1)) := by
              field_simp

/-- **The flat tower majorant** (M2 at the flat field): for a fluctuation `Y` of the finest torus
with `‖Y(l)‖ ≤ r σ` and `‖curl Y(p)‖ ≤ r σ²`, the averaged field `Q_i(1) Y` of level `i ≤ K`
satisfies the bounds of the curl-aware norm at the scale `σ L^{K-i}` with the constant
`flatTowerDefect L K σ i · r`. -/
theorem towerAverageDeriv_one_curl_bounds (Y : FineField ι A L N K) {σ r : ℝ} (hσ : 0 ≤ σ)
    (hr : 0 ≤ r) (hl : ∀ l, ‖(Y l : A)‖ ≤ r * σ)
    (hc : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ r * σ ^ 2) {i : ℕ} (hi : i ≤ K) :
    (∀ l, ‖(towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y
        l : A)‖ ≤ flatTowerDefect (ι := ι) L K σ i * r * (σ * L ^ (K - i))) ∧
      ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (towerAverageDeriv
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y l : A)) p‖ ≤
          flatTowerDefect (ι := ι) L K σ i * r * (σ * L ^ (K - i)) ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [flatTowerDefect, Ico_self, prod_empty, one_mul, Nat.sub_self, pow_zero, mul_one,
      towerAverageDeriv_self, ContinuousLinearMap.id_apply]
    exact ⟨hl, hc⟩
  | of_succ i hiK ih =>
    obtain ⟨ihl, ihc⟩ := ih
    have hP0 : 0 ≤ flatTowerDefect (ι := ι) L K σ (i + 1) * r :=
      mul_nonneg ((zero_le_one).trans (one_le_flatTowerDefect L K hσ _)) hr
    have hs : σ * (L : ℝ) ^ (K - (i + 1)) * L = σ * L ^ (K - i) := by
      rw [mul_assoc, ← pow_succ, show K - (i + 1) + 1 = K - i by omega]
    have hstep := linearAverageC_curl_bounds (L := L) (N := towerSize L N i)
      (fun l ↦ (towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (i + 1) Y l : A)) hP0 ihl ihc
    rw [linearAverageC_coe_towerAverageDeriv_one hiK Y] at hstep
    have hprod : flatTowerDefect (ι := ι) L K σ i =
        (1 + linkStokesConstant ι L * (σ * L ^ (K - (i + 1))) / L) *
          flatTowerDefect (ι := ι) L K σ (i + 1) := by
      rw [flatTowerDefect, flatTowerDefect, Finset.prod_eq_prod_Ico_succ_bot hiK,
        show K - 1 - i = K - (i + 1) by omega]
    have hd : 0 ≤ linkStokesConstant ι L * (σ * L ^ (K - (i + 1))) / L := by
      have := linkStokesConstant_nonneg (ι := ι) L
      positivity
    have hs' : (L : ℝ) * (σ * L ^ (K - (i + 1))) = σ * L ^ (K - i) := by rw [mul_comm]; exact hs
    refine ⟨fun c ↦ (hstep.1 c).trans (le_of_eq ?_), fun p ↦ (hstep.2 p).trans ?_⟩
    · rw [hprod, hs']
      ring
    · rw [hs', hprod]
      have hsq : 0 ≤ (σ * (L : ℝ) ^ (K - i)) ^ 2 := sq_nonneg _
      have h1 : flatTowerDefect (ι := ι) L K σ (i + 1) * r ≤
          (1 + linkStokesConstant ι L * (σ * L ^ (K - (i + 1))) / L) *
            flatTowerDefect (ι := ι) L K σ (i + 1) * r := by
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 hsq

end Tower

end LatticeGauge
