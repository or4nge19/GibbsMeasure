/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteBlockSum
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeDeriv
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeContourRow
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeRowBound

/-!
# The linear part of the tower coordinates on the backward cone is the block-sum average

T. Bałaban, CMP 98 (1985) 17, (124), (150), PDF pp. 39–40, read on the backward cone of a link: on
Hermitian directions the `ℂ`-linear part `a_m(c)` of the tower coordinate `W ↦ z_m(W)(c)` is the
row `c` of the block-sum average `Q^B_m(U)` of the tower.

* `IsStepChartAtPlaquette.fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone` — from
  the one-step identification on the cone.
* `exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball` — at the step,
  from the fine plaquettes on one ball.
* `exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball` — the row bound (5.0) of `Q^B_m(U)`.
* `exists_fderiv_towerNewCoordC_eq_complexify_of_cone_of_ball` — on complex fields, the
  complexified block-sum average.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge.IsStepChartAtPlaquette

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B α₀ C₁' : ℝ}

/-- **The linear part of the tower coordinates on the backward cone of a link is the block-sum
average** (CMP 98 (124), (150), PDF pp. 39–40): under the premises of
`fderiv_towerNewCoordC_apply_zero_apply_eq_of_cone`, if at the links `c` of the cone of level
`m ∈ [j, K)` the derivative of the chart of the step at the root average on Hermitian directions is
the block-sum average of the step (`hQ`), then `a_m(c) Y = Q^B_m(U) Y (c)` at every link `c` of the
cone of level `m ∈ [j, K]` and every Hermitian field `Y`. -/
theorem fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c))
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    (hQ : ∀ m, j ≤ m → m < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ w : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → selfAdjoint A,
        fderiv ℂ (fun a : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (expField a * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
              (stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) 0
          (fun l ↦ (w l : A)) =
        (stepBlockSumAverage (L := L) (M := towerSize L N m) F
          (levelFieldN A L N K U (m + 1)) w c : A)) :
    ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ Y : FineField ι A L N K,
        fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 (fun l ↦ (Y l : A)) =
          (towerBlockSumAverage F U m Y c : A) := by
  intro m hjm hmK
  revert hjm
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _ c _ Y
    have hρ0 : 0 < ρ₁ := he0.trans_le he
    rw [fderiv_towerNewCoordC_self_apply F U hρ₁ (W₀ := 0) c (by simpa using hρ0),
      towerBlockSumAverage_self]
    rfl
  | of_succ m hmK ih =>
    intro hjm c hc Y
    obtain ⟨-, hαα, hp⟩ := hα (m + 1) (by omega) hmK
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    have hpc : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + 1))) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L (towerSize L N m) x = c.site ∨
          torusBlockIndex L (towerSize L N m) x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1)) p :
          unitary A) : A) - 1‖ ≤ α₀ := fun p hpx ↦
      (hp p fun x hx ↦ towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc
        (hpx x hx)).trans hαα
    have hdb : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
            towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
              c₀.site + Pi.single c₀.dir 1)) := fun l hl ↦ by
      simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ,
        true_and] at hl
      exact ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.1,
        towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.2⟩
    have hA2 := hS.fderiv_towerNewCoordC_apply_zero_apply_eq_of_cone hC hL hN U c₀ h0 α hα hρ₁
      he0 he h1 h2 hjm hmK c hc (fun l ↦ (Y l : A))
    have hP := hS.fderiv_pairChart_zero_apply_congr hM (levelFieldN A L N K U (m + 1)) c hpc
      (w := fun l ↦ fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 (fun l ↦ (Y l : A)))
      (w' := fun l ↦ ((towerBlockSumAverage F U (m + 1) Y l : selfAdjoint A) : A))
      fun l hl ↦ ih (by omega) l (hdb l hl) Y
    have hq := hQ m hjm hmK c hc (towerBlockSumAverage F U (m + 1) Y)
    rw [towerBlockSumAverage_of_lt F U hmK]
    exact hA2.trans (hP.trans hq)

end LatticeGauge.IsStepChartAtPlaquette

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The linear part of the tower coordinates on the backward cone of a link is the block-sum
average, from the fine plaquettes near the link** (CMP 98 (52) on a ball, (124), (150), PDF pp.
26, 39–40, for the step of CMP 109 (0.4) with its contour family): there is `a₀ > 0`, depending
on `d`, `L` and the algebra, such that under the plaquette premise of
`exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball`, `a_m(c) Y = Q^B_m(U) Y (c)` at every
link `c` of the cone of level `m ∈ [j, K]` and every Hermitian field `Y`. -/
theorem exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ∀ Y : FineField ι A L N K,
          fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 (fun l ↦ (Y l : A)) =
            (towerBlockSumAverage contourFamily U m Y c : A) := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨_r', _, _B', _, _r₀', _, _C', _, H'⟩ := isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog₁⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨ρ, hρ, harg, a₁, ha₁, HS⟩ := exists_cone_loops_plaquettes_of_ball (ι := ι) A hL
  obtain ⟨α₁, hα₁, HQ⟩ :=
    exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_stepBlockSumAverage (ι := ι) A L
  refine ⟨min (min (α₀ / 2) (α₁ / 2)) a₁,
    lt_min (lt_min (half_pos hα₀) (half_pos hα₁)) ha₁,
    fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha haa₀ hlam0 hlamj hU ↦ ?_⟩
  have haα : 2 * a ≤ α₀ := by
    linarith [haa₀.trans ((min_le_left _ _).trans (min_le_left (α₀ / 2) (α₁ / 2)))]
  have haα₁ : 2 * a ≤ α₁ := by
    linarith [haa₀.trans ((min_le_left _ _).trans (min_le_right (α₀ / 2) (α₁ / 2)))]
  have hN' : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N :=
    hM₀.trans (Nat.mul_le_mul_left L hN)
  have hS := H M₀ hM₀ hM₀4
  have hsup := HS N K hN' U j c₀ a lam ha (haa₀.trans (min_le_right _ _)) hlam0 hlamj hU
  have h0 := (H' M₀ hM₀ hM₀4).towerNewAverageUnits_toUnits_apply_of_cone hN U hρ harg c₀ hsup.1
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog₁ x (by rwa [Metric.mem_ball, dist_zero_right])
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hC : (0 : ℝ) ≤ C₁' := hC₁'
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun m ↦ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 :=
    ⟨_, rfl⟩
  have hαle : ∀ m, j ≤ m → α m ≤ 2 * a := fun m hjm' ↦ by
    have hq : lam * ((L : ℝ) ^ m)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (hlamj.trans (pow_le_pow_right₀ hL1 hjm'))
    have hq0 : 0 ≤ lam * ((L : ℝ) ^ m)⁻¹ := by positivity
    have hsq : (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hq0 hq
    simp only [hαdef]
    calc 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 ≤ 2 * a * 1 :=
          mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = 2 * a := mul_one _
  have hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) -
          1‖ ≤ α m := fun m hjm' hmK' ↦
    ⟨by simp only [hαdef]; positivity, (hαle m hjm'.le).trans haα, fun p hpc ↦ by
      simp only [hαdef]
      exact hsup.2 m hjm' hmK' p hpc⟩
  have hΛ : ∀ i : ℕ, 0 ≤ ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    fun i ↦ prod_nonneg fun l _ ↦ by
      simp only [hαdef]
      positivity
  obtain ⟨e', he'0, he'ρ, he'm⟩ := exists_pos_le_half_forall_mul_le hρ₁
    (a := 8 * (8 * B / r ^ 2) * ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))
    (b := 2 * ∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))
    (c := (L : ℝ) ^ 2) (d := r / 4)
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hB)
      (sq_nonneg r))) (hΛ j)) (mul_nonneg (by norm_num) (hΛ (j + 1))) (pow_pos hL0 2)
    (div_pos hr (by norm_num))
  have he' := he'm e' he'0.le le_rfl
  exact hS.fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone hC hL hN U c₀ h0 α hα
    hlog' he'0 (by linarith) he'.1 he'.2 fun m hjm hmK c hc w ↦
      HQ (towerSize L N m) (hM₀4.trans (hN.trans (by
          rw [towerSize_eq]
          exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m)))) c
        (levelFieldN A L N K U (m + 1)) (α (m + 1)) (hα (m + 1) (by omega) hmK).1
        ((hαle (m + 1) (by omega)).trans haα₁)
        (fun p hpx ↦ (hα (m + 1) (by omega) hmK).2.2 p fun x hx ↦
          towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpx x hx)) w

variable (A) in
/-- **The row bound (5.0) of the block-sum average on the backward cone of a link, from the fine
plaquettes near the link** (CMP 98 (52) on a ball, (124), (130)–(131)): with
`Γ = exp (2 d C₁′ α₀ / (L (L² - 1)))`, under the plaquette premise, if `‖Y_l‖ ≤ s` on the cone of
the finest level then `‖Q^B_m(U) Y (c)‖ ≤ 2 L^{K-m} Γ s` at every link `c` of the cone of level
`m ∈ [j, K]`. -/
theorem exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (Y : FineField ι A L N K) (s : ℝ), 0 ≤ s →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(Y l : A)‖ ≤ s) →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ‖(towerBlockSumAverage contourFamily U m Y c : A)‖ ≤
          2 * ((L : ℝ) ^ (K - m) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * s := by
  obtain ⟨α₀, hα₀, C₁', hC₁', a₁, ha₁, HB⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_le_of_cone_of_ball (ι := ι) A hL
  obtain ⟨a₂, ha₂, HI⟩ :=
    exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball (ι := ι) A hL
  refine ⟨α₀, hα₀, C₁', hC₁', min a₁ a₂, lt_min ha₁ ha₂, fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam
    ha haa₀ hlam0 hlamj hU Y s hs hY m hjm hmK c hc ↦ ?_⟩
  rw [← HI M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha (haa₀.trans (min_le_right _ _)) hlam0 hlamj hU m
    hjm hmK c hc Y]
  exact HB M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha (haa₀.trans (min_le_left _ _)) hlam0 hlamj hU
    (fun l ↦ (Y l : A)) s hs hY m hjm hmK c hc

variable (A) in
/-- **The linear part of the tower coordinates on the backward cone of a link is the complexified
block-sum average** (CMP 98 (52) on a ball, (124), (150)): under the plaquette premise, at every
link `c` of the cone of level `m ∈ [j, K]` and every complex field `Z`,
`a_m(c) Z = Q^B_m(U) (re Z) (c) + i Q^B_m(U) (im Z) (c)`. -/
theorem exists_fderiv_towerNewCoordC_eq_complexify_of_cone_of_ball [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
          fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 Z =
            (towerBlockSumAverage contourFamily U m (fun l ↦ realPart (Z l)) c : A) +
              I • (towerBlockSumAverage contourFamily U m (fun l ↦ imaginaryPart (Z l)) c : A) := by
  obtain ⟨a₀, ha₀, HI⟩ :=
    exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball (ι := ι) A hL
  refine ⟨a₀, ha₀, fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha haa₀ hlam0 hlamj hU m hjm hmK c hc
    Z ↦ ?_⟩
  have H := HI M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha haa₀ hlam0 hlamj hU m hjm hmK c hc
  have hZ : Z = (fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) +
      I • fun l ↦ ((imaginaryPart (Z l) : selfAdjoint A) : A) :=
    funext fun l ↦ (realPart_add_I_smul_imaginaryPart (Z l)).symm
  calc fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 Z =
        fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0
          ((fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) +
            I • fun l ↦ ((imaginaryPart (Z l) : selfAdjoint A) : A)) := congrArg _ hZ
    _ = _ := by
      rw [map_add, map_smul, H (fun l ↦ realPart (Z l)), H (fun l ↦ imaginaryPart (Z l))]

end LatticeGauge

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsStepChartAtPlaquette.fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone

/-- info:
'LatticeGauge.exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball

/-- info:
'LatticeGauge.exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball

/-- info:
'LatticeGauge.exists_fderiv_towerNewCoordC_eq_complexify_of_cone_of_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_towerNewCoordC_eq_complexify_of_cone_of_ball
