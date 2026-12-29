/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartComposite

/-!
# The derivative of the logarithmic composite (T2-3) and one level of its column bound (T2-5)

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985) 17, §D,
(148)–(154): the chain rule (150), (153) for the composite of the one-step charts and the
per-level estimate of the deviation of its derivative from the linear composite. At the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′).

* `sum_norm_comp_sub_comp_apply_le` — **T2-5 for one level, in the kernel-bound form** ((153),
  (154)): for linear maps `Pz`, `P0` from the fine to the coarse fields with the one-step bound
  (148) `‖(Pz − P0) w c‖ ≤ κ ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖w l‖` and the kernel bound (139) on `P0` with
  parameter `ε`, and `Dz`, `D0` into the fine fields,
  `∑_c ‖(Pz Dz − P0 D0) δ (c)‖ ≤ 2 d κ (∑ ‖D0 δ‖ + ∑ ‖(Dz − D0) δ‖)
  + L^{-d} (L + 2 d ε) ∑ ‖(Dz − D0) δ‖`
  (column sums; `Pz Dz − P0 D0 = (Pz − P0) Dz + P0 (Dz − D0)`, the identity (153)).
* `IsStepChart.fderiv_stepChart_apply`, `IsStepChart.norm_fderiv_stepChart_sub_apply_le` — the
  derivative of the chart read at one coarse link, and (148) (T2-2) for the whole chart at a fine
  field of sup norm at most `s ≤ r / 4`.
* `IsStepChart.towerStepChart_zero`, `IsStepChart.differentiableAt_towerStepChart`,
  `IsStepChart.fderiv_towerStepChart_of_lt`, `fderiv_towerStepChart_self` — **T2-3** ((150),
  (153)): while the finer levels are in the ball of (s1), the logarithmic composite of level `i`
  is differentiable and its derivative is `T_i′(a_{i+1}) ∘ D_{i+1}`, with `D_K = id`; at `0`
  every level is `0`, so its derivative there is `T_i′(0) ∘ D_{i+1}(0)`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### One level of the column bound -/

section Level

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- **T2-5 for one level, in the kernel-bound form** (CMP 98 (153)–(154), column sums): let
`Pz`, `P0` map the fine fields of `(ℤ/LM)^d` to the coarse ones, with the one-step bound (148)
`‖(Pz − P0) w c‖ ≤ κ ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖w l‖` and the kernel bound (139) on `P0` with
parameter `ε ≥ 0`, and let `Dz`, `D0` map a space `V` into the fine fields. Then for every `δ`,
`∑_c ‖(Pz Dz − P0 D0) δ c‖ ≤ 2 d κ (∑_l ‖D0 δ l‖ + ∑_l ‖(Dz − D0) δ l‖)
  + L^{-d} (L + 2 d ε) ∑_l ‖(Dz − D0) δ l‖`. -/
theorem sum_norm_comp_sub_comp_apply_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Pz P0 : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ] (LatticeLink (ι → ZMod M) ι → A)}
    {Dz D0 : V →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A)} {κ ε : ℝ} (hκ : 0 ≤ κ)
    (hε : 0 ≤ ε)
    (h148 : ∀ w c, ‖(Pz - P0) w c‖ ≤ κ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)
    (hP : ∀ w c, ‖P0 w c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖))
    (δ : V) :
    ∑ c, ‖((Pz.comp Dz - P0.comp D0) δ) c‖ ≤
      2 * Fintype.card ι * κ * (∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖) +
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * ε) *
          ∑ l, ‖(Dz - D0) δ l‖ := by
  have e : (Pz.comp Dz - P0.comp D0) δ = (Pz - P0) (Dz δ) + P0 ((Dz - D0) δ) := by
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have h1 : ∑ c, ‖(Pz - P0) (Dz δ) c‖ ≤ κ * (2 * Fintype.card ι * ∑ l, ‖Dz δ l‖) := by
    refine (sum_le_sum fun c _ ↦ h148 (Dz δ) c).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sum_norm_doubleBlockLinks_le (Dz δ)) hκ
  have h2 := sum_norm_le_of_lineSumKernelBound hε (hP ((Dz - D0) δ))
  have h3 : ∑ l, ‖Dz δ l‖ ≤ ∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖ := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun l _ ↦ ?_
    calc ‖Dz δ l‖ = ‖D0 δ l + (Dz - D0) δ l‖ := by simp
      _ ≤ ‖D0 δ l‖ + ‖(Dz - D0) δ l‖ := norm_add_le _ _
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 *
    Fintype.card ι) hκ)
  calc ∑ c, ‖((Pz.comp Dz - P0.comp D0) δ) c‖
      ≤ ∑ c, (‖(Pz - P0) (Dz δ) c‖ + ‖P0 ((Dz - D0) δ) c‖) :=
        sum_le_sum fun c _ ↦ by rw [e, Pi.add_apply]; exact norm_add_le _ _
    _ = ∑ c, ‖(Pz - P0) (Dz δ) c‖ + ∑ c, ‖P0 ((Dz - D0) δ) c‖ := sum_add_distrib
    _ ≤ _ := by nlinarith [h1, h2, h4]

end Level

/-! ### The derivative of the logarithmic composite -/

namespace IsStepChart

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- The derivative of the chart read at one coarse link `c` is the `c`-component of the
derivative of the chart, on the ball of (s1). -/
theorem fderiv_stepChart_apply (hS : IsStepChart L M₀ S r B) {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    {z : LatticeLink (ι → ZMod (L * M)) ι → A} (hz : z ∈ ball 0 r)
    (w : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    fderiv ℂ (stepChart S M) z w c = fderiv ℂ (fun w' ↦ stepChart S M w' c) z w := by
  have hT : HasFDerivAt (stepChart S M) (fderiv ℂ (stepChart S M) z) z :=
    (hS.analyticOnNhd M hM z hz).differentiableAt.hasFDerivAt
  have h : HasFDerivAt (fun w' ↦ stepChart S M w' c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
        c).comp (fderiv ℂ (stepChart S M) z)) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
      c).hasFDerivAt.comp z hT
  rw [h.fderiv]
  rfl

/-- **CMP 98 (148) for the whole chart** (T2-2 at a field small on the whole torus; at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′)): for a
torus `M ≥ M₀` and `‖z‖ ≤ s ≤ r / 4`,
`‖(T′(z) − T′(0)) w c‖ ≤ (8 B / r²) s ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖w l‖` at every coarse link `c`. -/
theorem norm_fderiv_stepChart_sub_apply_le (hS : IsStepChart L M₀ S r B) {M : ℕ} [NeZero M]
    (hM : M₀ ≤ M) {z : LatticeLink (ι → ZMod (L * M)) ι → A} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ r / 4) (hz : ‖z‖ ≤ s) (w : LatticeLink (ι → ZMod (L * M)) ι → A)
    (c : LatticeLink (ι → ZMod M) ι) :
    ‖(fderiv ℂ (stepChart S M) z - fderiv ℂ (stepChart S M) 0) w c‖ ≤
      8 * B / r ^ 2 * s * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ := by
  have hr := hS.pos
  have hzb : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
    mem_ball_zero_iff.2 (by linarith)
  rw [_root_.sub_apply, Pi.sub_apply, hS.fderiv_stepChart_apply hM hzb,
    hS.fderiv_stepChart_apply hM (mem_ball_self hr)]
  exact hS.norm_fderiv_sub_fderiv_zero_apply_le hM c hs0 hs
    (fun l _ ↦ (norm_le_pi_norm z l).trans hz) w

/-- **At the flat field every level of the logarithmic composite is `0`** (from `T 0 = 0`). -/
theorem towerStepChart_zero (hS : IsStepChart L M₀ S r B) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    {i : ℕ} (hi : i ≤ K) :
    towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) i = 0 := by
  induction hi using Nat.decreasingInduction with
  | self => exact towerStepChart_self S 0
  | of_succ i hiK ih =>
    have hM : M₀ ≤ towerSize L N i := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
    rw [towerStepChart_of_lt S 0 hiK, ih]
    exact hS.map_zero _ hM

/-- **T2-3: the logarithmic composite is differentiable** while the finer levels are in the ball
of (s1) (CMP 98 (150)); at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed (T2′). -/
theorem differentiableAt_towerStepChart (hS : IsStepChart L M₀ S r B) {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) {Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {i : ℕ} (hi : i ≤ K)
    (hY : ∀ m, i < m → m ≤ K → towerStepChart S Y m ∈ ball 0 r) :
    DifferentiableAt ℂ (fun Y' ↦ towerStepChart S Y' i) Y := by
  revert hY
  induction hi using Nat.decreasingInduction with
  | self =>
    intro _
    have e : (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        towerStepChart S Y' K) = id := funext fun Y' ↦ towerStepChart_self S Y'
    rw [e]
    exact differentiableAt_id
  | of_succ i hiK ih =>
    intro hY
    have hM : M₀ ≤ towerSize L N i := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
    have e : (fun Y' ↦ towerStepChart S Y' i) =
        stepChart S (towerSize L N i) ∘ fun Y' ↦ towerStepChart S Y' (i + 1) :=
      funext fun Y' ↦ towerStepChart_of_lt S Y' hiK
    rw [e]
    exact (hS.analyticOnNhd _ hM _ (hY (i + 1) (Nat.lt_succ_self i) hiK)).differentiableAt.comp
      Y (ih fun m hm hmK ↦ hY m (by omega) hmK)

/-- **T2-3: the chain rule along the composite** (CMP 98 (150), (153); at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′)): for `i < K`, while
the levels `m ∈ (i, K]` are in the ball of (s1), the derivative of the logarithmic composite of
level `i` is `T_i′(a_{i+1}) ∘ D_{i+1}`. -/
theorem fderiv_towerStepChart_of_lt (hS : IsStepChart L M₀ S r B) {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) {Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {i : ℕ} (hi : i < K)
    (hY : ∀ m, i < m → m ≤ K → towerStepChart S Y m ∈ ball 0 r) :
    fderiv ℂ (fun Y' ↦ towerStepChart S Y' i) Y =
      (fderiv ℂ (stepChart S (towerSize L N i)) (towerStepChart S Y (i + 1))).comp
        (fderiv ℂ (fun Y' ↦ towerStepChart S Y' (i + 1)) Y) := by
  have hM : M₀ ≤ towerSize L N i := hN.trans (by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
  have e : (fun Y' ↦ towerStepChart S Y' i) =
      stepChart S (towerSize L N i) ∘ fun Y' ↦ towerStepChart S Y' (i + 1) :=
    funext fun Y' ↦ towerStepChart_of_lt S Y' hi
  rw [e]
  exact fderiv_comp Y
    (hS.analyticOnNhd _ hM _ (hY (i + 1) (Nat.lt_succ_self i) hi)).differentiableAt
    (hS.differentiableAt_towerStepChart hN (Nat.succ_le_of_lt hi) fun m hm hmK ↦
      hY m (by omega) hmK)

end IsStepChart

omit [Fintype ι] [LinearOrder ι] in
/-- On the finest level the derivative of the logarithmic composite is the identity. -/
theorem fderiv_towerStepChart_self {L N K : ℕ}
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    fderiv ℂ (fun Y' ↦ towerStepChart S Y' K) Y = ContinuousLinearMap.id ℂ _ := by
  have e : (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
      towerStepChart S Y' K) = id := funext fun Y' ↦ towerStepChart_self S Y'
  rw [e, fderiv_id]

end LatticeGauge
