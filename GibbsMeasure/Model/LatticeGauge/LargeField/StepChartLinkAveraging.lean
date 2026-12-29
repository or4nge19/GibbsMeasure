/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartColumn
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartCone
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# CMP 98 Proposition 5 for the composite of normalised steps, at the flat background (T2)

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985) 17, §D,
Proposition 5, (149), (157); used as CMP 102 (1985) 277 (72). T2 delivers CMP 102b (72) at
`U₀ = 1`, the form used in §F (Proposition 8, (8)–(10)); (72) at a regular background
(§§C–E, §G) is owed as T2′.

* `isLayeredLinkAveraging_towerStepUnits` — **T2 at the flat background**: there are `ρ > 0`,
  `C ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2`, `r`, `B` and `A` only, such that for every
  normalised step `S` with the one-step hypotheses `IsStepChart L M₀ S r B` (any `M₀`), every
  domain sequence with separation `ϱ ≥ ϱ₀` on a tower with `M₀ ≤ N`, the retained rows of the
  composite `-i log towerStepUnits S (exp (i Z))` satisfy `IsLayeredLinkAveraging … ρ C`:
  `‖(Φ′(z) − Φ′(0)) (δ_l u) (j, c)‖ ≤ C ‖z‖ L^{K-j} / L^{(K-j) d} ‖u‖` on the layered ball.
  Proof per row `(j, c)`: the cut to the cone of `c` (T2-0, `towerStepUnits_apply_congr`) is
  small at every link (T2-0b, `norm_toFun_le_of_mem_cone`); on the cut field every finer level
  is in the ball of (s1) (T2-1) and the row is the logarithmic composite
  (`towerStepUnits_chart_eq`); its derivative obeys the column bound of T2-5
  (`sum_norm_fderiv_towerStepChart_le`) with `e = ‖z‖ L L^{-(K-j)}`. The finest row is
  `-i log exp (i Z) = Z` near `0` (difference `0`). `C = C₃ L`, `C₃ = 16 d (8 B / r²) L^d / L²`.
* `IsStepChart.isLayeredLinkAveraging` — the same for one step chart (the order of `r6` (iii)).
* `isLayeredLinkAveraging_structureNewCoordC` — **the instance at the new averages of (0.4)**:
  for every tower with `2 (R + 1) ≤ L N`, the retained rows `structureNewCoordC contourFamily 1`
  of `TowerLayeredChart` satisfy (72) at `U₀ = 1` with constants chosen before the volume;
  `isLayeredLinkAveraging_structureNewCoordC_univ` — its witness on the constant domain sequence
  (retained rows on the coarsest level, cones of depth `K`).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable {L : ℕ} [NeZero L]

/-- **The layered fields as fine fields, continuously**: the identity `ScaledSup.toFun` of the
layered space (link weights `L^{j}` at least `1`) is a continuous linear map of norm at most `1`
into the fine fields with the sup norm. -/
theorem exists_continuousLinearMap_toFun_layerCurlScaling {N K : ℕ} [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    ∃ T : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A), ∀ a, T a = ScaledSup.toFun a := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  refine ⟨ScaledSup.mkCLM
    { toFun := ScaledSup.toFun
      map_add' := fun a b ↦ ScaledSup.toFun_add a b
      map_smul' := fun c a ↦ ScaledSup.toFun_smul c a } 1 fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun l ↦ ?_
    exact (((CurlNorm.norm_le_iff (norm_nonneg a)).1 le_rfl).1 l).trans
      (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)))
  · rw [ScaledSup.mkCLM_apply]
    rfl

/-- **The finest row** (`j = K`): `-i log exp (i Z) (c) = Z (c)` near every field of the layered
ball of radius `ρlog` (`ρlog` a radius on which `log ∘ exp = id`), so the row is locally the
linear map `z ↦ z (c)` and its derivative does not depend on the point. -/
theorem exists_towerStepUnits_last
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    {N K : ℕ} [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {ρlog : ℝ}
    (hlog : ∀ y : A, ‖y‖ < ρlog → localLog ℂ A (NormedSpace.exp y) = y)
    (c : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ∃ ψ : ScaledSup (layerCurlScaling A L K N Ω) → A,
      (∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρlog →
        (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) K c : A)))
            =ᶠ[𝓝 z₀] ψ ∧ DifferentiableAt ℂ ψ z₀) ∧
      ∀ z₀ v, fderiv ℂ ψ z₀ v = fderiv ℂ ψ 0 v := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_toFun_layerCurlScaling (A := A) (L := L) Ω
  have hψ : (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦ ScaledSup.toFun z c) =
      ⇑((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) c).comp T) :=
    funext fun z ↦ by simp [hT]
  refine ⟨fun z ↦ ScaledSup.toFun z c, fun z₀ hz₀ ↦ ⟨?_, ?_⟩, fun z₀ v ↦ ?_⟩
  rotate_left
  · rw [hψ]
    exact ContinuousLinearMap.differentiableAt _
  · rw [hψ, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  have hcont : Continuous fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      ‖ScaledSup.toFun z c‖ :=
    (((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) c).comp
        T).continuous.norm).congr fun z ↦ by simp [hT]
  have hle : ‖ScaledSup.toFun z₀ c‖ ≤ ‖z₀‖ :=
    (((CurlNorm.norm_le_iff (norm_nonneg z₀)).1 le_rfl).1 c).trans
      (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)))
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
    (show ‖ScaledSup.toFun z₀ c‖ < ρlog from hle.trans_lt hz₀)] with z hz
  have hz' : ‖I • ScaledSup.toFun z c‖ < ρlog := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hz
  change -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) K c : A)) =
    ScaledSup.toFun z c
  rw [towerStepUnits_self, coe_expField, hlog _ hz', smul_smul, I_mul_I, neg_one_smul, neg_neg]

namespace IsStepChart

variable {M₀ : ℕ}
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **A retained row of level `j < K`** (T2 at one row, at the flat background (`U₀ = 1`), the §F
use of CMP 102b; the regular-background form is owed (T2′)): the row
`-i log towerStepUnits S (exp (i z)) j c` agrees near every field of the layered ball of radius
`ρT` with the logarithmic composite of the field cut to the cone of `c`, which is differentiable
there, and the deviation
of its derivative in the direction of one fine link `l` (value `u`) is at most
`C₃ L ‖z₀‖ L^{K-j} / L^{(K-j) d} ‖u‖`. -/
theorem exists_towerStepChart_cone (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L) {N K Mc : ℕ}
    [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ) {K₂ ρ C₃ ρT : ℝ}
    (hK₂ : K₂ = 8 * B / r ^ 2) (hρ : ρ = ((L : ℝ) ^ Fintype.card ι)⁻¹ * L)
    (hC₃ : C₃ = 16 * Fintype.card ι * K₂ * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (hρT0 : 0 < ρT) (hρT1 : ρT ≤ r / 8) (hρT2 : 4 * K₂ * ρT ≤ 1) (hρT3 : C₃ * ρT ≤ 1)
    {j : ℕ} (hj : j < K) (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hc : c.site ∈ levelSites L N K Ω j ∨ c.target (Pi.single · 1) ∈ levelSites L N K Ω j) :
    ∃ ψ : ScaledSup (layerCurlScaling A L K N Ω) → A,
      (∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
        (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A)))
            =ᶠ[𝓝 z₀] ψ ∧ DifferentiableAt ℂ ψ z₀) ∧
      ∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖fderiv ℂ ψ z₀ (ScaledSup.ofFun _ (Pi.single l u)) -
              fderiv ℂ ψ 0 (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
            C₃ * L * ‖z₀‖ * ((L : ℝ) ^ (K - j) / (L : ℝ) ^ ((K - j) * Fintype.card ι)) *
              ‖u‖ := by
  have hr := hS.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.norm_le N hN)
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact mul_nonneg (inv_nonneg.2 hLd.le) hL0.le
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hK₂0) hLd.le)
      (by positivity)
  have hLsp : (0 : ℝ) < levelSpacing L (K - j) :=
    levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
  have hw : (0 : ℝ) < L * levelSpacing L (K - j) := mul_pos hL0 hLsp
  have hpowK : (L : ℝ) ^ (K - j) = (L : ℝ) ^ (K - j - 1) * L := by
    rw [← pow_succ]
    congr 1
    omega
  have hLe : (L : ℝ) ^ (K - j) * (L * levelSpacing L (K - j)) = L := by
    have hne : (L : ℝ) ^ (K - j) ≠ 0 := (pow_pos hL0 _).ne'
    rw [levelSpacing, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
  have hLe' : (L : ℝ) ^ (K - j - 1) * (L * levelSpacing L (K - j)) = 1 := by
    have hne : (L : ℝ) ^ (K - j) ≠ 0 := (pow_pos hL0 _).ne'
    rw [levelSpacing, ← mul_assoc, ← hpowK, mul_inv_cancel₀ hne]
  -- the smallness at a field of size `s ≤ ρT` on the cone
  have hsmall (s : ℝ) (hs0 : 0 ≤ s) (hsρ : s ≤ ρT) :
      8 * K₂ * (L : ℝ) ^ (K - j) * (s * (L * levelSpacing L (K - j))) ≤ (L : ℝ) ^ 2 ∧
      2 * (L : ℝ) ^ (K - j - 1) * (s * (L * levelSpacing L (K - j))) ≤ r / 4 ∧
      C₃ * ((L : ℝ) ^ (K - j - 1) * (s * (L * levelSpacing L (K - j)))) ≤ 1 := by
    have e1 : 8 * K₂ * (L : ℝ) ^ (K - j) * (s * (L * levelSpacing L (K - j))) =
        8 * K₂ * s * ((L : ℝ) ^ (K - j) * (L * levelSpacing L (K - j))) := by ring
    have e2 : (L : ℝ) ^ (K - j - 1) * (s * (L * levelSpacing L (K - j))) =
        s * ((L : ℝ) ^ (K - j - 1) * (L * levelSpacing L (K - j))) := by ring
    rw [e1, hLe, mul_assoc 2, e2, hLe', mul_one]
    have h8 : 8 * K₂ * s ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsρ hK₂0]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right h8 hL0.le]
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hsρ hC₃0]
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_toFun_layerCurlScaling (A := A) (L := L) Ω
  -- the sharp cut to the cone of `c`
  obtain ⟨P, hP⟩ : ∃ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A), ∀ Z l, P Z l =
        if (towerIndex L N K j l.site = c.site ∨
            towerIndex L N K j l.site = c.site + Pi.single c.dir 1) ∧
          (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
            towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)
        then Z l else 0 :=
    ⟨ContinuousLinearMap.pi fun l ↦ if (towerIndex L N K j l.site = c.site ∨
        towerIndex L N K j l.site = c.site + Pi.single c.dir 1) ∧
          (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
            towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)
        then ContinuousLinearMap.proj l else 0, fun Z l ↦ by
      rw [ContinuousLinearMap.pi_apply]
      split_ifs <;> rfl⟩
  have hPnorm (z : ScaledSup (layerCurlScaling A L K N Ω)) :
      ‖P (ScaledSup.toFun z)‖ ≤ ‖z‖ * (L * levelSpacing L (K - j)) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg z) hw.le)).2 fun l ↦ ?_
    rw [hP]
    split_ifs with hl
    · exact norm_toFun_le_of_mem_cone hΩ hϱ hj.le hc z hl.1
    · rw [norm_zero]
      exact mul_nonneg (norm_nonneg z) hw.le
  have hPsum (δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
      ∑ l, ‖P δ l‖ ≤ ∑ l, ‖δ l‖ :=
    sum_le_sum fun l _ ↦ by
      rw [hP]
      split_ifs <;> simp
  have hsingle (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) :
      ∑ l', ‖(Pi.single l u : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l'‖ = ‖u‖ := by
    rw [Finset.sum_eq_single l (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, norm_zero])
      (fun h ↦ absurd (mem_univ l) h), Pi.single_eq_same]
  -- every finer level of the cut field is in the ball of (s1)
  have hE (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hY : ‖Y‖ ≤ ρT * (L * levelSpacing L (K - j))) :
      ∀ m, j < m → m ≤ K → towerStepChart S Y m ∈ ball 0 r := by
    intro m hjm hmK
    obtain ⟨h1, h2, -⟩ := hsmall ρT hρT0.le le_rfl
    have h1' : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - j) * (ρT * (L * levelSpacing L (K - j))) ≤
        (L : ℝ) ^ 2 := by
      rw [← hK₂]
      exact h1
    have hsz := (hS.norm_towerStepChart_le hL hN hY h1' h2 hjm.le hmK).2
    refine mem_ball_zero_iff.2 (hsz.trans_lt ?_)
    have hpow : (L : ℝ) ^ (K - m) ≤ (L : ℝ) ^ (K - j - 1) := pow_le_pow_right₀ hL1 (by omega)
    have he : 0 ≤ ρT * (L * levelSpacing L (K - j)) := mul_nonneg hρT0.le hw.le
    nlinarith [mul_le_mul_of_nonneg_right hpow he]
  -- the row agrees near `z₀` with the composite of the cut field
  have hU (z₀ : ScaledSup (layerCurlScaling A L K N Ω)) (hz₀ : ‖z₀‖ < ρT) :
      (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A)))
          =ᶠ[𝓝 z₀] fun z ↦ towerStepChart S (P (ScaledSup.toFun z)) j c := by
    have hcont : Continuous fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        ‖P (ScaledSup.toFun z)‖ :=
      ((P.comp T).continuous.norm).congr fun z ↦ by rw [ContinuousLinearMap.comp_apply, hT]
    have hmem : ‖P (ScaledSup.toFun z₀)‖ < ρT * (L * levelSpacing L (K - j)) :=
      (hPnorm z₀).trans_lt (mul_lt_mul_of_pos_right hz₀ hw)
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hmem] with z hz
    have hYb := hE _ (show ‖P (ScaledSup.toFun z)‖ < ρT * (L * levelSpacing L (K - j)) from
      hz).le
    change -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A)) =
      towerStepChart S (P (ScaledSup.toFun z)) j c
    have hcongr : towerStepUnits S (expField (ScaledSup.toFun z)) j c =
        towerStepUnits S (expField (P (ScaledSup.toFun z))) j c :=
      hS.towerStepUnits_apply_congr hN _ _ hj.le c fun l h1 h2 ↦ by
        change expUnit (I • ScaledSup.toFun z l) = expUnit (I • P (ScaledSup.toFun z) l)
        rw [hP, ite_eq_left ⟨h1, h2⟩]
    rw [hcongr]
    exact congrFun (hS.towerStepUnits_chart_eq hN _ hj fun m hm hmK ↦ hYb m (by omega) hmK) c
  -- the composite of the cut field has the expected derivative
  have hψ (z₀ : ScaledSup (layerCurlScaling A L K N Ω)) (hz₀ : ‖z₀‖ < ρT) :
      HasFDerivAt (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        towerStepChart S (P (ScaledSup.toFun z)) j c)
        ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ A) c).comp
          ((fderiv ℂ (fun Y ↦ towerStepChart S Y j) (P (ScaledSup.toFun z₀))).comp
            (P.comp T))) z₀ := by
    have hY0 : ‖P (ScaledSup.toFun z₀)‖ ≤ ρT * (L * levelSpacing L (K - j)) :=
      (hPnorm z₀).trans (mul_le_mul_of_nonneg_right hz₀.le hw.le)
    have hd := (hS.differentiableAt_towerStepChart hN hj.le (hE _ hY0)).hasFDerivAt
    have hfun : (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦ P (ScaledSup.toFun z)) =
        ⇑(P.comp T) := funext fun z ↦ by rw [ContinuousLinearMap.comp_apply, hT]
    have hlin : HasFDerivAt (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        P (ScaledSup.toFun z)) (P.comp T) z₀ := by
      rw [hfun]
      exact (P.comp T).hasFDerivAt
    exact (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ A) c).hasFDerivAt.comp z₀
        (hd.comp z₀ hlin)
  refine ⟨fun z ↦ towerStepChart S (P (ScaledSup.toFun z)) j c,
    fun z₀ hz₀ ↦ ⟨hU z₀ hz₀, (hψ z₀ hz₀).differentiableAt⟩, fun z₀ hz₀ l u ↦ ?_⟩
  have h0 : ‖(0 : ScaledSup (layerCurlScaling A L K N Ω))‖ < ρT := by
    rw [norm_zero]
    exact hρT0
  have hP0 : P (ScaledSup.toFun (0 : ScaledSup (layerCurlScaling A L K N Ω))) = 0 := by
    rw [ScaledSup.toFun_zero, _root_.map_zero]
  have hkey : fderiv ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        towerStepChart S (P (ScaledSup.toFun z)) j c) z₀ (ScaledSup.ofFun _ (Pi.single l u)) -
      fderiv ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        towerStepChart S (P (ScaledSup.toFun z)) j c) 0 (ScaledSup.ofFun _ (Pi.single l u)) =
      ((fderiv ℂ (fun Y ↦ towerStepChart S Y j) (P (ScaledSup.toFun z₀)) -
        fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
          towerStepChart S Y j) 0) (P (Pi.single l u))) c := by
    rw [(hψ z₀ hz₀).fderiv, (hψ 0 h0).fderiv, hP0]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hT,
      ScaledSup.toFun_ofFun, _root_.sub_apply, Pi.sub_apply]
  obtain ⟨h1, h2, h3⟩ := hsmall ‖z₀‖ (norm_nonneg _) hz₀.le
  obtain ⟨-, hγ⟩ := hS.sum_norm_fderiv_towerStepChart_le hL hN hK₂ hρ hC₃ (hPnorm z₀) h1 h2 h3
    (P (Pi.single l u)) le_rfl hj.le
  have hLz : (L : ℝ) ^ (K - j) * (‖z₀‖ * (L * levelSpacing L (K - j))) = L * ‖z₀‖ := by
    rw [mul_left_comm, hLe, mul_comm]
  have hρk : ρ ^ (K - j) = (L : ℝ) ^ (K - j) / (L : ℝ) ^ ((K - j) * Fintype.card ι) := by
    rw [hρ, mul_pow, inv_pow, ← pow_mul, mul_comm (Fintype.card ι), div_eq_mul_inv, mul_comm]
  have hτ : 0 ≤ (L : ℝ) ^ (K - j) / (L : ℝ) ^ ((K - j) * Fintype.card ι) := by positivity
  rw [hkey]
  calc ‖((fderiv ℂ (fun Y ↦ towerStepChart S Y j) (P (ScaledSup.toFun z₀)) -
        fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
          towerStepChart S Y j) 0) (P (Pi.single l u))) c‖
      ≤ ∑ c', ‖((fderiv ℂ (fun Y ↦ towerStepChart S Y j) (P (ScaledSup.toFun z₀)) -
        fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
          towerStepChart S Y j) 0) (P (Pi.single l u))) c'‖ :=
        single_le_sum (f := fun c' ↦ ‖((fderiv ℂ (fun Y ↦ towerStepChart S Y j)
          (P (ScaledSup.toFun z₀)) -
          fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y j) 0) (P (Pi.single l u))) c'‖)
          (fun _ _ ↦ norm_nonneg _) (mem_univ c)
    _ ≤ C₃ * ((L : ℝ) ^ (K - j) * (‖z₀‖ * (L * levelSpacing L (K - j)))) *
          (ρ ^ (K - j) * ∑ l', ‖P (Pi.single l u) l'‖) := hγ
    _ = C₃ * L * ‖z₀‖ * ((L : ℝ) ^ (K - j) / (L : ℝ) ^ ((K - j) * Fintype.card ι)) *
          ∑ l', ‖P (Pi.single l u) l'‖ := by
        rw [hLz, hρk]
        ring
    _ ≤ C₃ * L * ‖z₀‖ * ((L : ℝ) ^ (K - j) / (L : ℝ) ^ ((K - j) * Fintype.card ι)) * ‖u‖ :=
        mul_le_mul_of_nonneg_left ((hPsum _).trans_eq (hsingle l u))
          (mul_nonneg (mul_nonneg (mul_nonneg hC₃0 hL0.le) (norm_nonneg _)) hτ)

end IsStepChart

/-- **T2 at the flat background: CMP 98 Proposition 5 for the composite of normalised steps,
in the form CMP 102b (72)** (the §F use: Proposition 8, (8)–(10); the regular-background form is
owed as T2′): for `L ≥ 2`, `r > 0`, `B ≥ 0` there are `ρ > 0`, `C ≥ 0` and `ϱ₀`, depending on
`d`, `L`, `r`, `B` and `A` only, such that for every `M₀`, every normalised step `S` with
`IsStepChart L M₀ S r B`, every `ϱ ≥ ϱ₀` and every tower `M₀ ≤ N`, depth `K` and domain sequence
`Ω` with separation `ϱ`, the retained rows of `-i log towerStepUnits S (exp (i Z))` satisfy
`IsLayeredLinkAveraging … ρ C`. Here `C = C₃ L`, `C₃ = 16 d (8 B / r²) L^d / L²`.
This is the remainder bound (157) of CMP 98 Proposition 5 in the form CMP 102b (72), at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′). With
T2-0 (`IsStepChart.towerStepUnits_apply_congr`) it is (149). `‖z‖` is the layered norm of CMP 102b
(43) (links and curls; only the link part is used); `C = C₃ L`, the factor `L` because the cone of
a retained row reaches one layer out; `C₃ = 16 d C₁″ / L²` with `C₁″ = 8 B L^d / r²` the constant
of (148), against the print's `C₃ = 6 C₁″` under (155). ALTERNATIVE PROOF: column sums over the
rows (`IsStepChart.sum_norm_fderiv_towerStepChart_le`, the print form of Proposition 5 at
`U₀ = 1`) in place of the pointwise weights `Q_j″` of (142)–(154); the entry bound is read off
the column sum. Every retained row is differentiable on the ball
(`IsStepChart.exists_towerStepChart_cone`). The linear-part bound (147)/(156) is not part of this
statement. -/
theorem isLayeredLinkAveraging_towerStepUnits (hL : 2 ≤ L) {r B : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S r B → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling A L K N Ω))
            (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
          -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) ρ C := by
  obtain ⟨ρlog, hρlog0, hlog'⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  have hlog : ∀ y : A, ‖y‖ < ρlog → localLog ℂ A (NormedSpace.exp y) = y :=
    fun y hy ↦ hlog' y (mem_ball_zero_iff.2 hy)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 8 * B / r ^ 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ((L : ℝ) ^ Fintype.card ι)⁻¹ * L := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = 16 * Fintype.card ι * K₂ * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      hK₂0) (pow_nonneg hL0.le _)) (by positivity)
  obtain ⟨ρT, hρT⟩ : ∃ ρT : ℝ,
      ρT = min (min (r / 8) (1 / (4 * K₂ + 1))) (min (1 / (C₃ + 1)) ρlog) := ⟨_, rfl⟩
  have hρT0 : 0 < ρT := by
    rw [hρT]
    exact lt_min (lt_min (by linarith) (one_div_pos.2 (by linarith)))
      (lt_min (one_div_pos.2 (by linarith)) hρlog0)
  have hρT1 : ρT ≤ r / 8 := by
    rw [hρT]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hρT2 : 4 * K₂ * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (4 * K₂ + 1) := by
      rw [hρT]
      exact (min_le_left _ _).trans (min_le_right _ _)
    have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 4 * K₂ + 1)
    rw [mul_one_div_cancel (by linarith)] at h'
    nlinarith
  have hρT3 : C₃ * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (C₃ + 1) := by
      rw [hρT]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ C₃ + 1)
    rw [mul_one_div_cancel (by linarith)] at h'
    nlinarith
  have hρT4 : ρT ≤ ρlog := by
    rw [hρT]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρT, hρT0, C₃ * L, mul_nonneg hC₃0 hL0.le,
    ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L,
    fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN ↦ ?_⟩
  unfold IsLayeredLinkAveraging
  intro z hz j c l u
  have hz' : ‖z‖ < ρT := mem_ball_zero_iff.1 hz
  have h0 : ‖(0 : ScaledSup (layerCurlScaling A L K N Ω))‖ < ρT := by
    rw [norm_zero]
    exact hρT0
  have hcomp : ∀ (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j'),
      ∃ ψ : ScaledSup (layerCurlScaling A L K N Ω) → A,
        (∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
          (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j' c' : A)))
              =ᶠ[𝓝 z₀] ψ ∧ DifferentiableAt ℂ ψ z₀) ∧
        ∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
          ‖fderiv ℂ ψ z₀ (ScaledSup.ofFun _ (Pi.single l u)) -
              fderiv ℂ ψ 0 (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
            C₃ * L * ‖z₀‖ * ((L : ℝ) ^ (K - (j' : ℕ)) /
              (L : ℝ) ^ ((K - (j' : ℕ)) * Fintype.card ι)) * ‖u‖ := by
    intro j' c'
    rcases Nat.lt_or_ge (j' : ℕ) K with hj' | hj'
    · obtain ⟨ψ, h1, h2⟩ := hS.exists_towerStepChart_cone hL hN hΩ hϱ hK₂ hρ hC₃ hρT0 hρT1
        hρT2 hρT3 hj' c' (mem_retainedBonds.1 c'.2).1
      exact ⟨ψ, h1, fun z₀ hz₀ ↦ h2 z₀ hz₀ l u⟩
    · have hjK : j' = Fin.last K := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 j'.2) hj')
      subst hjK
      obtain ⟨ψ, h1, h2⟩ := exists_towerStepUnits_last S Ω hlog c'.1
      refine ⟨ψ, fun z₀ hz₀ ↦ h1 z₀ (hz₀.trans_le hρT4), fun z₀ _ ↦ ?_⟩
      rw [h2 z₀, sub_self, norm_zero]
      have hτ : 0 ≤ (L : ℝ) ^ (K - ((Fin.last K : Fin (K + 1)) : ℕ)) /
          (L : ℝ) ^ ((K - ((Fin.last K : Fin (K + 1)) : ℕ)) * Fintype.card ι) := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₃0 hL0.le) (norm_nonneg _)) hτ)
        (norm_nonneg _)
  have hdiff (z₀ : ScaledSup (layerCurlScaling A L K N Ω)) (hz₀ : ‖z₀‖ < ρT)
      (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j') :
      DifferentiableAt ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j' c' : A))) z₀ := by
    obtain ⟨ψ, h1, -⟩ := hcomp j' c'
    exact (h1 z₀ hz₀).2.congr_of_eventuallyEq (h1 z₀ hz₀).1
  obtain ⟨ψ, hψ1, hψ2⟩ := hcomp j c
  rw [fderiv_apply_apply_of_differentiableAt (hdiff z hz'),
    fderiv_apply_apply_of_differentiableAt (hdiff 0 h0), (hψ1 z hz').1.fderiv_eq,
    (hψ1 0 h0).1.fderiv_eq]
  exact hψ2 z hz'

namespace IsStepChart

variable {M₀ : ℕ}
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **T2 at the flat background for one step chart** (the quantifier order of the tower route,
`r6/tower.md` (iii)): `∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀, ∀ ϱ ≥ ϱ₀, ∀ N K Mc Ω`, domain sequence,
`M₀ ≤ N` ⟹ `IsLayeredLinkAveraging`; the constants depend on `d`, `L`, `r`, `B`, `A` only
(`isLayeredLinkAveraging_towerStepUnits`). At `U₀ = 1`, the §F use; T2′ owed.
This is the remainder bound (157) of CMP 98 Proposition 5 in the form CMP 102b (72), at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′). With
T2-0 (`IsStepChart.towerStepUnits_apply_congr`) it is (149). `‖z‖` is the layered norm of CMP 102b
(43) (links and curls; only the link part is used); `C = C₃ L`, the factor `L` because the cone of
a retained row reaches one layer out; `C₃ = 16 d C₁″ / L²` with `C₁″ = 8 B L^d / r²` the constant
of (148), against the print's `C₃ = 6 C₁″` under (155). ALTERNATIVE PROOF: column sums over the
rows (`IsStepChart.sum_norm_fderiv_towerStepChart_le`, the print form of Proposition 5 at
`U₀ = 1`) in place of the pointwise weights `Q_j″` of (142)–(154); the entry bound is read off
the column sum. Every retained row is differentiable on the ball
(`IsStepChart.exists_towerStepChart_cone`). The linear-part bound (147)/(156) is not part of this
statement. -/
theorem isLayeredLinkAveraging (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling A L K N Ω))
            (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
          -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) ρ C := by
  have hr := hS.pos
  have hB : 0 ≤ B := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M₀ ≤ M ∧ 0 < M := ⟨M₀ + 1, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hr (hS.norm_le M hM.1)
  obtain ⟨ρ, hρ, C, hC, ϱ₀, H⟩ := isLayeredLinkAveraging_towerStepUnits (ι := ι) (A := A) hL hr hB
  exact ⟨ρ, hρ, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN ↦ H M₀ S hS ϱ hϱ N K Mc Ω hΩ hN⟩

end IsStepChart

/-- **T2 at the new averages of (0.4), at the flat background** (CMP 102b (72) at `U₀ = 1`, the §F
use; the regular-background form is owed as T2′): there are `ρ > 0`, `C ≥ 0` and `ϱ₀`, depending
on `d`, `L ≥ 2` and `A` only, such that for every tower with `2 (R + 1) ≤ L N`, every depth and
every domain sequence with separation `ϱ ≥ ϱ₀`, the retained rows
`structureNewCoordC contourFamily 1 (retainedBonds …)` of `TowerLayeredChart` (as a function on
the layered space) satisfy `IsLayeredLinkAveraging … ρ C`. No hypothesis on the chart: the
one-step bundle is `isStepChart_stepNewAverageUnits` at `M₀ = N`.
This is the remainder bound (157) of CMP 98 Proposition 5 in the form CMP 102b (72), at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′). With
T2-0 (`IsStepChart.towerStepUnits_apply_congr`) it is (149). `‖z‖` is the layered norm of CMP 102b
(43) (links and curls; only the link part is used); `C = C₃ L`, the factor `L` because the cone of
a retained row reaches one layer out; `C₃ = 16 d C₁″ / L²` with `C₁″ = 8 B L^d / r²` the constant
of (148), against the print's `C₃ = 6 C₁″` under (155). ALTERNATIVE PROOF: column sums over the
rows (`IsStepChart.sum_norm_fderiv_towerStepChart_le`, the print form of Proposition 5 at
`U₀ = 1`) in place of the pointwise weights `Q_j″` of (142)–(154); the entry bound is read off
the column sum. Every retained row is differentiable on the ball
(`IsStepChart.exists_towerStepChart_cone`). The linear-part bound (147)/(156) is not part of this
statement. -/
theorem isLayeredLinkAveraging_structureNewCoordC [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C := by
  obtain ⟨r, hr, B, hB, H⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ, hρ, C, hC, ϱ₀, HT⟩ := isLayeredLinkAveraging_towerStepUnits (ι := ι) (A := A) hL hr hB
  refine ⟨ρ, hρ, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN ↦ ?_⟩
  have e : (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (retainedBonds L N K Ω) (ScaledSup.toFun Z)) =
      fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j) ↦
        -(I • localLog ℂ A (towerStepUnits (fun M ↦ stepNewAverageUnits contourFamily L M 1)
          (expField (ScaledSup.toFun z)) j c : A)) :=
    funext fun Z ↦ structureNewCoordC_one_eq_towerStepUnits contourFamily _ _
  rw [e]
  exact HT N _ (H N hN) ϱ hϱ N K Mc Ω hΩ le_rfl

/-- **Witness of T2 at (0.4), at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed (T2′)**: on the constant domain sequence every site has the layer
`K`, the retained rows are all the links of the coarsest torus and their cones have depth `K`.
This is CMP 98 (157) at `U₀ = 1` on the whole torus, uniformly in the depth, with `|A|` replaced
by the norm of CMP 102b (43). The layering is not exercised here; a domain sequence with two
populated levels under the same guard is `towerFlatLinearizingMap_spec_hypotheses_two_levels`. -/
theorem isLayeredLinkAveraging_structureNewCoordC_univ [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N fun _ ↦ univ) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K fun _ ↦ univ) (ScaledSup.toFun Z)) ρ C := by
  obtain ⟨ρ, hρ, C, hC, ϱ₀, H⟩ := isLayeredLinkAveraging_structureNewCoordC (ι := ι) (A := A) hL
  refine ⟨ρ, hρ, C, hC, fun N K _ hN ↦ H ϱ₀ le_rfl N K 1
    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
    hN⟩

end LatticeGauge
