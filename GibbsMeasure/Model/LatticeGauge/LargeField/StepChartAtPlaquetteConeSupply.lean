/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeRate
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteColumn
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeWitnessCurved
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartComposite

/-!
# The premises of the cone theorems from the plaquette bound (52)

T. Bałaban, CMP 98 (1985) 17, (52), (130)–(131), (150), PDF pp. 26, 37–38, 40, for the step of
CMP 109 (0.4) with its contour family: the level linear parts of the continued chart at `0` form
the chain of (150) at the root averages.

* `IsStepChartAtPlaquette.fderiv_towerNewCoordC_zero_apply_eq_of_lt` — the chain of the level
  linear parts at `0`.
* `exists_fderiv_towerNewCoordC_zero_apply_eq_of_fine_plaquette` — the chain from (52).
* `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette` — (130), (131) on the cone
  from (52), the field bounded on the cone only.
* `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_layer` — the same at the cut field of a
  layered field, `e = ‖z‖ L L^{-(K-j)}`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAtPlaquette

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B α₀ C₁' : ℝ}

/-- **The level linear parts at `0` form the chain of (150)** (CMP 98 (150) differentiated at `0`,
PDF p. 40, at root-average level backgrounds with the plaquette bound (109) on the whole level
torus): under the premises of `differentiableAt_towerNewCoordC_of_plaquette` with `0 < e`, at
every level `j ≤ m < K`, `z_m′(0) v (c) = T_c′(0) (z_{m+1}′(0) v)`, `T_c` the step at the link `c`
at the root average `levelFieldN U (m + 1)`. -/
theorem fderiv_towerNewCoordC_zero_apply_eq_of_lt
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m < K) (v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    fderiv ℂ (towerNewCoordC F U m) 0 v c =
      fderiv ℂ (fun a : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A ↦
        -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (expField a * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
          (stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) 0
        (fderiv ℂ (towerNewCoordC F U (m + 1)) 0 v) := by
  have hr := hS.flat.pos
  have hd := hS.differentiableAt_towerNewCoordC_of_plaquette hC hL hN U h0 α hα hρ₁ he h1 h2
    (Z := 0) (by rwa [norm_zero]) hjm hmK.le
  have hg := (hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ (Z := 0) (e := 0)
    (le_of_eq norm_zero) (by rw [norm_zero]; linarith) (by rw [mul_zero]; positivity)
    (by rw [mul_zero]; linarith) (m := m + 1) (by omega) hmK).2.2.2
  have hz : towerNewCoordC F U (m + 1) 0 = 0 :=
    norm_le_zero_iff.1 (by rwa [mul_zero] at hg)
  obtain ⟨-, hαα, hp⟩ := hα (m + 1) (by omega) hmK
  have hM : M₀ ≤ towerSize L N m := hN.trans (by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
  have h3 := congrFun (DFunLike.congr_fun (hd.2 hmK) v) c
  rw [hz] at h3
  exact h3.trans (hS.fderiv_pairChart_apply hM (levelFieldN A L N K U (m + 1)) hαα hp
    (mem_ball_self hr) (fderiv ℂ (towerNewCoordC F U (m + 1)) 0 v) c)

end IsStepChartAtPlaquette

variable (A) in
/-- **The level linear parts at `0` form the chain of (150), from the plaquette bound (52)**
(CMP 98 (52), (150), PDF pp. 26, 40, for the step of CMP 109 (0.4) with its contour family):
there is `a₀ > 0`, depending on `d`, `L` and the algebra, such that for every background `U`
whose plaquettes are within `a η²` of `1`, `0 ≤ a ≤ a₀`, `η = L^{-K}`: `z_K′(0) v = v`, and at
every level `m < K`, `z_m′(0) v (c) = T_c′(0) (z_{m+1}′(0) v)`, `T_c` the step at the link `c`
at the root average `levelFieldN U (m + 1)`. -/
theorem exists_fderiv_towerNewCoordC_zero_apply_eq_of_fine_plaquette [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ →
      ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      (∀ v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        fderiv ℂ (towerNewCoordC contourFamily U K) 0 v = v) ∧
      ∀ m, m < K → ∀ (v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
        (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
        fderiv ℂ (towerNewCoordC contourFamily U m) 0 v c =
          fderiv ℂ (fun w : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (expField w * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
              (stepNewAverageUnits contourFamily L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) 0
            (fderiv ℂ (towerNewCoordC contourFamily U (m + 1)) 0 v) := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨a₁, ha₁, Hl⟩ := towerNewAverageUnits_toUnits_of_fine_plaquette (ι := ι) A hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  refine ⟨min (min (α₀ / 2) a₁) (1 / (3 * (432 * κ ^ 2 + 1))),
    lt_min (lt_min (by positivity) ha₁) (by positivity),
    fun M₀ hM₀ hM₀4 N K _ hN U a ha haa₀ hU ↦ ?_⟩
  have haα : a ≤ α₀ / 2 := haa₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha1 : a ≤ a₁ := haa₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) := haa₀.trans (min_le_right _ _)
  have hκa : 432 * κ ^ 2 * a ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at ha3
    nlinarith
  have hκ' : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤
      1 / 3 := by
    rw [← hκ]
    exact hκa
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    calc 2 * ((2 * Fintype.card ι + 3) * L + 1) = 2 * (coarsePlaquetteRadius ι L + 1) := by
          unfold coarsePlaquetteRadius
          ring
      _ ≤ L * M₀ := hM₀
      _ ≤ L * N := Nat.mul_le_mul_left L hN
  have h0 := Hl contourFamily N K hN' U a ha ha1 hU
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hα : ∀ m, 0 < m → m ≤ K → 0 ≤ 2 * a ∧ 2 * a ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          2 * a := fun m _ hm ↦ ⟨by linarith, by linarith, fun p ↦
    (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_inv_pow hL hN' ha hκ' hU hm p).trans
      (mul_le_of_le_one_right (by linarith)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))))⟩
  have hΛ : ∀ i : ℕ, 0 ≤ ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * (2 * a))) :=
    fun i ↦ prod_nonneg fun l _ ↦ add_nonneg hL0.le
      (mul_nonneg (by positivity) (mul_nonneg hC₁' (by linarith)))
  obtain ⟨e, he0, heρ, hem⟩ := exists_pos_le_half_forall_mul_le hρ₁
    (a := 8 * (8 * B / r ^ 2) * ∏ l ∈ Ico 0 K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * (2 * a))))
    (b := 2 * ∏ l ∈ Ico (0 + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * (2 * a))))
    (c := (L : ℝ) ^ 2) (d := r / 4)
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hB)
      (sq_nonneg r))) (hΛ 0)) (mul_nonneg (by norm_num) (hΛ (0 + 1))) (pow_pos hL0 2)
    (div_pos hr (by norm_num))
  have he := hem e he0.le le_rfl
  refine ⟨fun v ↦ by
    rw [fderiv_towerNewCoordC_self contourFamily U hlog' (Z := 0) (by rwa [norm_zero]),
      ContinuousLinearMap.id_apply], fun m hmK v c ↦ ?_⟩
  exact (H M₀ hM₀ hM₀4).fderiv_towerNewCoordC_zero_apply_eq_of_lt hC₁' hL hN U (j := 0)
    (fun m _ hm ↦ h0 m hm) (fun _ ↦ 2 * a) hα hlog' he0 (by linarith) he.1 he.2 (Nat.zero_le m)
    hmK v c

variable (A) in
/-- **The growth (131) and the closeness (130) on the backward cone of a link, from the plaquette
bound (52), uniformly in the depth** (CMP 98 (52), (130)–(131), (150), PDF pp. 26, 37–38, for the
step of CMP 109 (0.4) with its contour family). `r`, `B`, `α₀`, `C₁′`, `ρ₁` are the constants of
`exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate` and `a₀ > 0` depends on `d`, `L` and the
algebra. For every background `U` whose plaquettes are within `a η²` of `1`, `0 ≤ a ≤ a₀`,
`η = L^{-K}`, and every field with `‖Z_l‖ ≤ e`, `‖Z_l‖ < ρ₁` on the cone of the finest level of a
link `c₀` of level `j`, with `8 (8 B / r²) L^{K-j} Γ e ≤ L²`, `2 L^{K-j-1} Γ e ≤ r / 4` and
`Γ = exp (2 d C₁′ α₀ / (L (L² - 1)))`: at every link `c` of the cone of level `m ∈ [j, K]`, the
bridge (150), `‖z_m(c)‖ ≤ 2 L^{K-m} Γ e` and
`‖z_m(c) − z_m′(0) Z (c)‖ ≤ 2 (8 B / r²) (L^{K-m} Γ)² e²`. The loops, the level plaquettes and
the chain of the level linear parts are supplied from (52). WEAKER THAN THE PRINT: `L^{K-m} Γ`
in the place of `L^{K-m} e^{O(1) α₀}`, `Γ` at the threshold `α₀` of the one-step bundle. -/
theorem exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
        (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁) →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        (m < K → towerNewCoordC contourFamily U m Z c =
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (expField (towerNewCoordC contourFamily U (m + 1) Z) *
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
            (stepNewAverageUnits contourFamily L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
        ‖towerNewCoordC contourFamily U m Z c‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
          Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ∧
        ‖towerNewCoordC contourFamily U m Z c -
            fderiv ℂ (towerNewCoordC contourFamily U m) 0 Z c‖ ≤ 2 * (8 * B / r ^ 2) *
          ((L : ℝ) ^ (K - m) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, H⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate (ι := ι) A hL
  obtain ⟨a₂, ha₂, Hc⟩ :=
    exists_fderiv_towerNewCoordC_zero_apply_eq_of_fine_plaquette (ι := ι) A hL
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁,
    min (min (α₀ / 2) a₂) (min (1 / (3 * (432 * κ ^ 2 + 1))) (ρ / (4 * (q + 1)))),
    lt_min (lt_min (by positivity) ha₂) (lt_min (by positivity) (by positivity)),
    fun M₀ hM₀ hM₀4 N K _ hN U a ha haa₀ hU j c₀ Z e he hZ h1 h2 m hjm hmK c hc ↦ ?_⟩
  have haα : a ≤ α₀ / 2 := haa₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : a ≤ a₂ := haa₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) :=
    haa₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : a ≤ ρ / (4 * (q + 1)) := haa₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκa : 432 * κ ^ 2 * a ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at ha3
    nlinarith
  have hκ' : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤
      1 / 3 := by
    rw [← hκ]
    exact hκa
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    calc 2 * ((2 * Fintype.card ι + 3) * L + 1) = 2 * (coarsePlaquetteRadius ι L + 1) := by
          unfold coarsePlaquetteRadius
          ring
      _ ≤ L * M₀ := hM₀
      _ ≤ L * N := Nat.mul_le_mul_left L hN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlev : ∀ i, i ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U i) p : unitary A) : A) - 1‖ ≤
        2 * a * (((L : ℝ) ^ i)⁻¹) ^ 2 := fun i hi p ↦
    norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_inv_pow hL hN' ha hκ' hU hi p
  have hle2 : ∀ i : ℕ, 2 * a * (((L : ℝ) ^ i)⁻¹) ^ 2 ≤ 2 * a := fun i ↦
    mul_le_of_le_one_right (by linarith)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)))
  have har : 2 * a < ρ / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1) := by
    rw [← hq, lt_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ha4
    nlinarith
  have hloops : ∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c.site = c₀.site ∨
          towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ :=
    fun i _ hi _ _ t ht ↦ norm_pathHolonomy_blockLoopWord_sub_one_lt (by linarith)
      (fun p ↦ (hlev (i + 1) hi p).trans (hle2 (i + 1))) har _ _ ht
  have hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) -
        1‖ ≤ 2 * a * (1 * ((L : ℝ) ^ m)⁻¹) ^ 2 := fun m _ hm p _ ↦ by
    rw [one_mul]
    exact hlev m hm p
  have hb := Hc M₀ hM₀ hM₀4 N K hN U a ha ha2 hU
  exact H M₀ hM₀ hM₀4 N K hN U ρ hρ harg j c₀ hloops a 1 ha (by linarith) zero_le_one
    (one_le_pow₀ hL1) hp Z e he hZ h1 h2
    (fun m ↦ fderiv ℂ (towerNewCoordC contourFamily U m) 0 Z)
    (fun l _ _ ↦ congrFun (hb.1 Z) l) (fun m' _ hm' c _ ↦ hb.2 m' hm' Z c) m hjm hmK c hc

/-- **The smallness premises of the cone theorems at the cut field of a layer**: for `1 ≤ L`,
`Γ > 0`, `c ≥ 0`, `ρ₁ > 0` and
`0 ≤ x ≤ min (L / (c Γ + 1)) (min (r / (8 Γ L + 1)) (ρ₁ / (2 L)))`, the radius
`e = x L L^{-(K-j)}` has `c L^{K-j} Γ e ≤ L²`, `2 L^{K-j-1} Γ e ≤ r / 4` and `e < ρ₁`. -/
theorem mul_pow_mul_levelSpacing_le_of_le_min {L : ℕ} (hL : 1 ≤ L) {K j : ℕ} (hj : j ≤ K)
    {Γ c r ρ₁ x : ℝ} (hΓ : 0 < Γ) (hc : 0 ≤ c) (hρ₁ : 0 < ρ₁) (hx0 : 0 ≤ x)
    (hx : x ≤ min ((L : ℝ) / (c * Γ + 1)) (min (r / (8 * Γ * L + 1)) (ρ₁ / (2 * L)))) :
    c * ((L : ℝ) ^ (K - j) * Γ) * (x * (L * levelSpacing L (K - j))) ≤ (L : ℝ) ^ 2 ∧
      2 * ((L : ℝ) ^ (K - (j + 1)) * Γ) * (x * (L * levelSpacing L (K - j))) ≤ r / 4 ∧
      x * (L * levelSpacing L (K - j)) < ρ₁ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLs : (L : ℝ) ^ (K - j) * levelSpacing L (K - j) = 1 := by
    unfold levelSpacing
    exact mul_inv_cancel₀ (pow_ne_zero _ hL0.ne')
  have hs0 : 0 ≤ levelSpacing L (K - j) := (levelSpacing_pos (by omega) _).le
  have hs1 : levelSpacing L (K - j) ≤ 1 := by
    unfold levelSpacing
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hpow : (L : ℝ) ^ (K - (j + 1)) ≤ (L : ℝ) ^ (K - j) := pow_le_pow_right₀ hL1 (by omega)
  have hx1 := hx.trans (min_le_left _ _)
  have hx2 := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hE0 : 0 ≤ x * (L * levelSpacing L (K - j)) := mul_nonneg hx0 (mul_nonneg hL0.le hs0)
  have e1 : (L : ℝ) ^ (K - j) * Γ * (x * (L * levelSpacing L (K - j))) = Γ * L * x :=
    calc (L : ℝ) ^ (K - j) * Γ * (x * (L * levelSpacing L (K - j))) =
          Γ * L * x * ((L : ℝ) ^ (K - j) * levelSpacing L (K - j)) := by ring
      _ = Γ * L * x := by rw [hLs, mul_one]
  have e2 : (L : ℝ) ^ (K - (j + 1)) * Γ * (x * (L * levelSpacing L (K - j))) ≤ Γ * L * x :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hΓ.le) hE0).trans_eq e1
  have h1 := (le_div_iff₀ (by positivity : 0 < c * Γ + 1)).1 hx1
  have h2 := (le_div_iff₀ (by positivity : 0 < 8 * Γ * L + 1)).1 hx2
  have h3 := (le_div_iff₀ (by positivity : 0 < 2 * (L : ℝ))).1 hx3
  have h4 : x * (L * levelSpacing L (K - j)) ≤ x * L :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hL0.le hs1) hx0
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, e1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hL0.le, mul_nonneg hL0.le hx0]
  · rw [mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left e2 (by norm_num : (0 : ℝ) ≤ 2)]
  · nlinarith

variable (A) in
/-- **(5.3) and (5.5) at a retained row of a layer, at `x = ‖z‖`, from the plaquette bound (52)**
(CMP 98 (130)–(131) on the cone, PDF pp. 37–38, at the cut field of the layered norm of CMP 102b
(43), (152)), in the carrier's form. The constants are those of
`exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette` and `x₀ > 0`, all
independent of the depth. For a domain sequence with separation `(d (d + 3) + 2) L ≤ ϱ`, a
background with (52) at `a ≤ a₀`, a link `c₀` of level `j ≤ K` with an end point in `Λ_{K-j}`
and a layered field with `‖z‖ ≤ x₀`, put `e = ‖z‖ L L^{-(K-j)}`: at every link `c` of the cone of
`c₀` of level `m ∈ [j, K]`, `‖z_m(c)‖ ≤ 2 L^{K-m} Γ e` and
`‖z_m(c) − z_m′(0) z (c)‖ ≤ 2 (8 B / r²) (L^{K-m} Γ)² e²`; at `m = j` these are `2 Γ L ‖z‖` and
`2 (8 B / r²) Γ² L² ‖z‖²`. -/
theorem exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_layer [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∃ x₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ →
      ∀ (N K Mc : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ), j ≤ K → ∀ c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (c₀.site ∈ levelSites L N K Ω j ∨ c₀.target (Pi.single · 1) ∈ levelSites L N K Ω j) →
      ∀ z : ScaledSup (layerCurlScaling A L K N Ω), ‖z‖ ≤ x₀ →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ‖towerNewCoordC contourFamily U m (ScaledSup.toFun z) c‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
          Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) *
            (‖z‖ * (L * levelSpacing L (K - j))) ∧
        ‖towerNewCoordC contourFamily U m (ScaledSup.toFun z) c -
            fderiv ℂ (towerNewCoordC contourFamily U m) 0 (ScaledSup.toFun z) c‖ ≤
          2 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 *
              (‖z‖ * (L * levelSpacing L (K - j))) ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, a₀, ha₀, H⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette (ι := ι) A hL
  have hK₂ : 0 ≤ 8 * (8 * B / r ^ 2) :=
    mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r))
  have hΓ := Real.exp_pos (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', a₀, ha₀,
    min ((L : ℝ) / (8 * (8 * B / r ^ 2) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) + 1))
      (min (r / (8 * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * L + 1))
        (ρ₁ / (2 * L))),
    lt_min (div_pos hL0 (add_pos_of_nonneg_of_pos (mul_nonneg hK₂ hΓ.le) one_pos))
      (lt_min (div_pos hr (add_pos_of_nonneg_of_pos (by positivity) one_pos))
        (div_pos hρ₁ (mul_pos two_pos hL0))),
    fun M₀ hM₀ hM₀4 N K Mc _ hN ϱ Ω hΩ hϱ U a ha haa₀ hU j hjK c₀ hc₀ z hz m hjm hmK c hc ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := mul_pow_mul_levelSpacing_le_of_le_min (show 1 ≤ L by omega) hjK hΓ hK₂
    hρ₁ (norm_nonneg z) hz
  have g := H M₀ hM₀ hM₀4 N K hN U a ha haa₀ hU j c₀ (ScaledSup.toFun z)
    (‖z‖ * (L * levelSpacing L (K - j)))
    (mul_nonneg (norm_nonneg z) (mul_nonneg hL0.le (levelSpacing_pos (by omega) _).le))
    (fun l hl _ ↦ ⟨norm_toFun_le_of_mem_cone hΩ hϱ hjK hc₀ z hl,
      (norm_toFun_le_of_mem_cone hΩ hϱ hjK hc₀ z hl).trans_lt h3⟩) h1 h2 m hjm hmK c hc
  exact ⟨g.2.1, g.2.2⟩

end LatticeGauge

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.fderiv_towerNewCoordC_zero_apply_eq_of_lt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.fderiv_towerNewCoordC_zero_apply_eq_of_lt

/-- info:
'LatticeGauge.exists_fderiv_towerNewCoordC_zero_apply_eq_of_fine_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_towerNewCoordC_zero_apply_eq_of_fine_plaquette

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette

/-- info:
'LatticeGauge.mul_pow_mul_levelSpacing_le_of_le_min' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mul_pow_mul_levelSpacing_le_of_le_min

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_layer
