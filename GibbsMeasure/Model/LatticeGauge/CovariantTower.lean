/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantStep

/-!
# The tower majorant in the covariant curl-aware norm

Along the tower `(ℤ/L^K N)^ι → ⋯ → (ℤ/N)^ι`, at a background `U` whose averaged fields of every
level `j` have plaquettes within `a_j < ρ` of `1` and whose loops of every level are near `1`, the
linearised averages `Q_i(U) Y` of a fluctuation with `‖Y‖ ≤ r σ`, `‖h^U_{∂p}(Y)‖ ≤ r σ²` satisfy
the bounds of the covariant curl-aware norm at the averaged background of level `i` and the scale
`σ L^{K-i}` with the constant

  `covTowerDefect L K σ C a i = ∏_{i ≤ j < K} (1 + C_S σ_{j+1} / L + C a_{j+1} / σ_{j+1})`,

`σ_j = σ L^{K-j}` (`exists_covariant_tower_bounds`, M2): the one-step bounds of
`CovariantStep` composed by the chain rule of the tower
(`exists_towerAverageDeriv_eq_comp_uniform`).
`covTowerDefect_le_exp`: if `a_j ≤ κ σ_j²` at every level (the plaquette angle of the averaged
background of level `j` in units of its scale, e.g. the constant curvature background with
transition functions of curvature `(L²)^{K-j} s θ` with `|s θ| L^{2K} ≤ κ`,
`exists_curvatureBackground_tower_bounds`, nonflat at every depth by
`exists_nonflat_curvatureBackground`), the constant is at most
`exp ((C_S / L + C κ) σ L^K / (L - 1))`, **uniformly in `K`, `i` and the volume**.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A]

variable (ι) in
/-- **The defect of the covariant tower**:
`∏_{i ≤ j < K} (1 + C_S σ_{j+1} / L + C a_{j+1} / σ_{j+1})`, `σ_j = σ L^{K-j}`. -/
noncomputable def covTowerDefect (L K : ℕ) (σ C : ℝ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Ico i K, (1 + linkStokesConstant ι L * (σ * L ^ (K - 1 - j)) / L +
    C * a (j + 1) / (σ * L ^ (K - 1 - j)))

omit [LinearOrder ι] [Nonempty ι] in
theorem one_le_covTowerDefect (L K : ℕ) {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (i : ℕ) : 1 ≤ covTowerDefect ι L K σ C a i := by
  refine one_le_prod₀ fun j _ ↦ ?_
  have := linkStokesConstant_nonneg (ι := ι) L
  have h1 : 0 ≤ linkStokesConstant ι L * (σ * L ^ (K - 1 - j)) / L := by positivity
  have h2 : 0 ≤ C * a (j + 1) / (σ * L ^ (K - 1 - j)) := by
    have := ha (j + 1)
    positivity
  linarith

omit [LinearOrder ι] [Nonempty ι] in
theorem covTowerDefect_succ {L K : ℕ} {σ C : ℝ} {a : ℕ → ℝ} {i : ℕ} (hi : i < K) :
    covTowerDefect ι L K σ C a i =
      (1 + linkStokesConstant ι L * (σ * L ^ (K - (i + 1))) / L +
        C * a (i + 1) / (σ * L ^ (K - (i + 1)))) * covTowerDefect ι L K σ C a (i + 1) := by
  rw [covTowerDefect, covTowerDefect, prod_eq_prod_Ico_succ_bot hi,
    show K - 1 - i = K - (i + 1) by omega]

/-- **The tower majorant in the covariant norm** (M2): there are `C ≥ 0`, `ρ > 0`, `r₀ > 0`,
depending on `d`, `L` and `A` only, such that on every tower with `2 (2 (d + 2) L + 4) < L N`, at
every background whose averaged field of level `j` has plaquettes within `a_j < ρ` of `1` and
whose loops of every level are within `r₀` of `1`, for every fluctuation `Y` with
`‖Y(l)‖ ≤ r σ` and `‖h^U_{∂p}(Y)‖ ≤ r σ²` (`σ L^K ≤ 1`), the linearised average `Q_i(U) Y` of
level `i` satisfies `‖Q_i Y (l)‖ ≤ P r σ_i` and `‖h^{U^i}_{∂p}(Q_i Y)‖ ≤ P r σ_i²`,
`P = covTowerDefect ι L K σ C a i`, `σ_i = σ L^{K-i}`, `U^i` the averaged background. -/
theorem exists_covariant_tower_bounds (L : ℕ) [NeZero L] :
    ∃ C ρ r₀ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ 0 < r₀ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * stepFrameRadius ι L < L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℕ → ℝ),
      (∀ j, 0 ≤ a j) → (∀ j, a j < ρ) →
      (∀ j ≤ K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p :
        unitary A) : A) - 1‖ ≤ a j) →
      TowerLoopsNear A L N K r₀ U →
      ∀ (Y : FineField ι A L N K) {σ r : ℝ}, 0 < σ → σ * L ^ K ≤ 1 → 0 ≤ r →
        (∀ l, ‖(Y l : A)‖ ≤ r * σ) →
        (∀ p, ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p‖ ≤ r * σ ^ 2) →
        ∀ {i : ℕ}, i ≤ K →
          (∀ l, ‖(towerAverageDeriv U i Y l : A)‖ ≤
            covTowerDefect ι L K σ C a i * r * (σ * L ^ (K - i))) ∧
          ∀ p, ‖covariantCurlC (Pi.single · 1) (levelFieldN A L N K U i)
            (fun l ↦ (towerAverageDeriv U i Y l : A)) p‖ ≤
              covTowerDefect ι L K σ C a i * r * (σ * L ^ (K - i)) ^ 2 := by
  obtain ⟨C, ρ, hC, hρ, hρ1, H⟩ := exists_covariant_step_bounds (ι := ι) (A := A) L
  obtain ⟨r₀, hr₀, Hchain⟩ := exists_towerAverageDeriv_eq_comp_uniform (ι := ι) (A := A) (L := L)
  refine ⟨C, ρ, r₀, hC, hρ, hr₀, fun N K _ hN U a ha haρ hpl hU Y σ r hσ hσK hr hl hc ↦ ?_⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [covTowerDefect, Ico_self, prod_empty, one_mul, Nat.sub_self, pow_zero, mul_one,
      towerAverageDeriv_self, ContinuousLinearMap.id_apply, levelFieldN_self]
    exact ⟨hl, hc⟩
  | of_succ i hiK ih =>
    obtain ⟨ihl, ihc⟩ := ih
    set σ' := σ * (L : ℝ) ^ (K - (i + 1)) with hσ'
    set P := covTowerDefect ι L K σ C a (i + 1) with hP
    have hP1 : 1 ≤ P := one_le_covTowerDefect L K hσ hC ha _
    have hσ'0 : 0 < σ' := by positivity
    have hσ'1 : σ' ≤ 1 := by
      refine le_trans ?_ hσK
      rw [hσ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hσ.le
    have hNi : 2 * stepFrameRadius ι L < L * towerSize L N i :=
      hN.trans_le (Nat.mul_le_mul_left L (le_towerSize i))
    have hchain := Hchain N K U hU hiK
    have hstep := H (towerSize L N i) hNi (levelFieldN A L N K U (i + 1)) (ha (i + 1))
      (haρ (i + 1)) (hpl (i + 1) hiK) (towerAverageDeriv U (i + 1) Y) hσ'0 hσ'1
      (mul_nonneg (by linarith) hr) (fun l ↦ ihl l) (fun p ↦ ihc p)
    rw [← levelFieldN_succ U hiK] at hstep
    have hscale : (L : ℝ) * σ' = σ * L ^ (K - i) := by
      rw [hσ', mul_comm, mul_assoc, ← pow_succ, show K - (i + 1) + 1 = K - i by omega]
    set D := 1 + linkStokesConstant ι L * σ' / L + C * a (i + 1) / σ' with hD
    have hdef : covTowerDefect ι L K σ C a i = D * P := covTowerDefect_succ hiK
    have hCa : 0 ≤ C * a (i + 1) := mul_nonneg hC (ha (i + 1))
    have hPr : 0 ≤ P * r := mul_nonneg (by linarith) hr
    refine ⟨fun c ↦ ?_, fun p ↦ ?_⟩
    · have h := hstep.1 c
      rw [hchain]
      refine le_trans (le_of_eq rfl) (h.trans ?_)
      rw [hdef, ← hscale]
      have e : (1 + linkStokesConstant ι L * σ' / L) * (P * r) * (L * σ') +
          C * a (i + 1) * (P * r * σ') =
          (1 + linkStokesConstant ι L * σ' / L + C * a (i + 1) / L) * P * r * (L * σ') := by
        field_simp
      rw [e]
      have hle : C * a (i + 1) / L ≤ C * a (i + 1) / σ' :=
        div_le_div_of_nonneg_left hCa hσ'0 (hσ'1.trans hL1)
      have hX : 0 ≤ P * r * (L * σ') := by positivity
      nlinarith
    · have h := hstep.2 p
      rw [hchain]
      refine le_trans (le_of_eq rfl) (h.trans ?_)
      rw [hdef, ← hscale]
      have e : P * r * (L * σ') ^ 2 + C * a (i + 1) * (P * r * σ') =
          (1 + C * a (i + 1) / (L ^ 2 * σ')) * P * r * (L * σ') ^ 2 := by
        field_simp
      rw [e]
      have hle : C * a (i + 1) / (L ^ 2 * σ') ≤ linkStokesConstant ι L * σ' / L +
          C * a (i + 1) / σ' := by
        have h1 : C * a (i + 1) / (L ^ 2 * σ') ≤ C * a (i + 1) / σ' :=
          div_le_div_of_nonneg_left hCa hσ'0 (le_mul_of_one_le_left hσ'0.le (by nlinarith))
        have h2 : 0 ≤ linkStokesConstant ι L * σ' / L := by
          have := linkStokesConstant_nonneg (ι := ι) L
          positivity
        linarith
      have hX : 0 ≤ P * r * (L * σ') ^ 2 := by positivity
      nlinarith

omit [LinearOrder ι] [Nonempty ι] in
/-- **The covariant tower defect is bounded uniformly in the depth and the volume**: if the
plaquette angle of every level is at most `κ` times the square of its scale, `a_{j+1} ≤ κ σ_{j+1}²`,
then `covTowerDefect ≤ exp ((C_S / L + C κ) σ L^K / (L - 1))` for `L ≥ 2`. -/
theorem covTowerDefect_le_exp {L : ℕ} (hL : 2 ≤ L) (K : ℕ) {σ C κ : ℝ} (hσ : 0 < σ)
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (haκ : ∀ j < K, a (j + 1) ≤ κ * (σ * L ^ (K - 1 - j)) ^ 2) (i : ℕ) :
    covTowerDefect ι L K σ C a i ≤
      Real.exp ((linkStokesConstant ι L / L + C * κ) * (σ * L ^ K / (L - 1))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (0 : ℝ) < L - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hS := linkStokesConstant_nonneg (ι := ι) L
  set g : ℕ → ℝ := fun j ↦ (linkStokesConstant ι L / L + C * κ) * (σ * L ^ (K - 1 - j))
    with hg
  have hfac : ∀ j ∈ Ico i K, 1 + linkStokesConstant ι L * (σ * L ^ (K - 1 - j)) / L +
      C * a (j + 1) / (σ * L ^ (K - 1 - j)) ≤ Real.exp (g j) := by
    intro j hj
    have hjK : j < K := (mem_Ico.1 hj).2
    have hs : 0 < σ * (L : ℝ) ^ (K - 1 - j) := by positivity
    have h1 : C * a (j + 1) / (σ * L ^ (K - 1 - j)) ≤ C * κ * (σ * L ^ (K - 1 - j)) := by
      rw [div_le_iff₀ hs]
      have := mul_le_mul_of_nonneg_left (haκ j hjK) hC
      nlinarith
    have h2 : linkStokesConstant ι L * (σ * L ^ (K - 1 - j)) / L =
        linkStokesConstant ι L / L * (σ * L ^ (K - 1 - j)) := by ring
    have h3 := Real.add_one_le_exp (g j)
    rw [hg] at h3 ⊢
    nlinarith
  have hnonneg : ∀ j ∈ Ico i K, 0 ≤ 1 + linkStokesConstant ι L * (σ * L ^ (K - 1 - j)) / L +
      C * a (j + 1) / (σ * L ^ (K - 1 - j)) := fun j _ ↦ by
    have := ha (j + 1)
    positivity
  calc covTowerDefect ι L K σ C a i ≤ ∏ j ∈ Ico i K, Real.exp (g j) :=
        prod_le_prod₀ hnonneg hfac
    _ = Real.exp (∑ j ∈ Ico i K, g j) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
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
        have hc0 : 0 ≤ linkStokesConstant ι L / L + C * κ := by positivity
        calc ∑ j ∈ Ico i K, g j = (linkStokesConstant ι L / L + C * κ) *
              (σ * ∑ j ∈ Ico i K, (L : ℝ) ^ (K - 1 - j)) := by
              rw [hg, mul_sum, mul_sum]
          _ ≤ (linkStokesConstant ι L / L + C * κ) * (σ * ((L : ℝ) ^ K / (L - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hσ.le) hc0
          _ = _ := by ring

end LatticeGauge
