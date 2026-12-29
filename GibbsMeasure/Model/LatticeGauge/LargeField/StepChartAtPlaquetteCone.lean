/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteLocalGrowth
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeLocal

/-!
# Growth and closeness on the backward cone of a link at plaquette-bounded backgrounds

T. Bałaban, CMP 98 (1985) 17, §D, (127)–(133), (150), PDF pp. 37–38, with the one-step hypotheses
`IsStepChartAtPlaquette` at the root averages `levelFieldN U m` (the print's `Ū₀ʲ`): no gauge, no
logarithm of the backgrounds, no smallness of their links. Every premise is read on the backward
cone of a link `c₀` (the links of level `m` whose end points have their sites of level `j` in
`{c₀₋, c₀₊}`), since the chart at a link reads the background and the field on its double block.

WEAKER THAN THE PRINT, said first: the carrier's new average (CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15)); the constants depend on `d`, `L` and the algebra; the level
linear parts enter as a chain `b` with the recursion of (150) at `0`; the loops and the plaquette
bounds of the level backgrounds are premises on the cone (their supply from the fine plaquette
bound near the row is not here).

* `IsStepChartAtPlaquette.fderiv_pairChart_zero_apply_congr`,
  `IsStepChartAtPlaquette.norm_pairChart_sub_fderiv_apply_le_of_doubleBlock` — one step read on
  the double block: `‖Q(V₀, z, c) − Q′(V₀, 0, c) b‖ ≤ (L + 2 d C₁′ α) t + (8 B / r²) s²`.
* `IsStepChartAtPlaquette.towerNewAverageUnits_mul_inv_apply_eq_of_lt` — the bridge (150) at one
  link.
* `IsStepChartAtPlaquette.norm_towerNewCoordC_apply_le_of_cone`,
  `IsStepChartAtPlaquette.norm_towerNewCoordC_apply_sub_le_of_cone` — (131) and (130) on the cone.
* `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette` — the instance at the step of
  (0.4).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge.IsStepChartAtPlaquette

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
    (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B α₀ C₁' : ℝ}

/-- The linear part of the chart at a link `c` reads the direction on the double block of `c`
only (CMP 98 §D, first paragraph), at a background with the plaquette bound on that double
block. -/
theorem fderiv_pairChart_zero_apply_congr (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁')
    {M : ℕ} [NeZero M] (hM : M₀ ≤ M) (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀)
    {w w' : LatticeLink (ι → ZMod (L * M)) ι → A}
    (h : ∀ l ∈ LargeField.doubleBlockLinks L M c, w l = w' l) :
    fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 w =
      fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 w' := by
  obtain ⟨g, hg⟩ : ∃ g : (LatticeLink (ι → ZMod (L * M)) ι → A) → A, g = fun z ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) := ⟨_, rfl⟩
  rw [← hg]
  have hT : HasFDerivAt g (fderiv ℂ g 0) 0 := by
    rw [hg]
    exact (hS.analyticOnNhd M hM V₀ c hp 0
      (mem_ball_self hS.flat.pos)).differentiableAt.hasFDerivAt
  have hline : ∀ v : LatticeLink (ι → ZMod (L * M)) ι → A,
      HasDerivAt (fun t : ℂ ↦ g (t • v)) (fderiv ℂ g 0 v) 0 := by
    intro v
    have h1 : HasDerivAt (fun t : ℂ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have h2 : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • v) := by
      rw [zero_smul]
      exact hT
    exact h2.comp_hasDerivAt (0 : ℂ) h1
  have heq : (fun t : ℂ ↦ g (t • w)) = fun t ↦ g (t • w') := by
    funext t
    have hSe : S M (Unitary.toUnits ∘ V₀) (expField (t • w) * (Unitary.toUnits ∘ V₀)) c =
        S M (Unitary.toUnits ∘ V₀) (expField (t • w') * (Unitary.toUnits ∘ V₀)) c :=
      hS.congr M hM _ _ _ _ c fun l hl ↦ ⟨rfl, by
        simp only [Pi.mul_apply]
        congr 1
        apply Units.ext
        simp only [coe_expField, Pi.smul_apply, h l hl]⟩
    simp only [hg, hSe]
  have hw := hline w
  rw [heq] at hw
  exact hw.unique (hline w')

/-- **One step of (128), (132) at a link, from its double block** (CMP 98, PDF pp. 37–38): at a
background with the plaquette bound `α ≤ α₀` on the double block of `c`, for fields `z`, `b` with
`‖z_l‖ ≤ s ≤ r / 4` and `‖z_l − b_l‖ ≤ t` on that double block,
`‖Q(V₀, z, c) − Q′(V₀, 0, c) b‖ ≤ (L + 2 d C₁′ α) t + (8 B / r²) s²`. -/
theorem norm_pairChart_sub_fderiv_apply_le_of_doubleBlock
    (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁') (hC : 0 ≤ C₁')
    {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι) {α : ℝ} (hα : 0 ≤ α) (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α)
    (z b : LatticeLink (ι → ZMod (L * M)) ι → A) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ r / 4) (ht0 : 0 ≤ t)
    (hz : ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖z l‖ ≤ s)
    (hzb : ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖z l - b l‖ ≤ t) :
    ‖-(I • localLog ℂ A
        ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) -
      fderiv ℂ (fun a : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField a * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 b‖ ≤
      (L + 2 * Fintype.card ι * (C₁' * α)) * t + 8 * B / r ^ 2 * s ^ 2 := by
  let w := fun l ↦ if l ∈ LargeField.doubleBlockLinks L M c then z l else 0
  let bc := fun l ↦ if l ∈ LargeField.doubleBlockLinks L M c then b l else 0
  let g := fun a : LatticeLink (ι → ZMod (L * M)) ι → A ↦
    -(I • localLog ℂ A
      ((S M (Unitary.toUnits ∘ V₀) (expField a * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))
  change ‖g z - fderiv ℂ g 0 b‖ ≤ _
  have hr := hS.flat.pos
  have hp₀ : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀ :=
    fun p hp' ↦ (hp p hp').trans hαα₀
  have han : AnalyticOnNhd ℂ g (ball 0 r) := hS.analyticOnNhd M hM V₀ c hp₀
  have hB : ∀ a ∈ ball 0 r, ‖g a‖ ≤ B := hS.norm_le M hM V₀ c hp₀
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr hB
  have hg0 : g 0 = 0 := by
    simp [g, expField_zero, (localLog_spec ℂ A).2.1]
  have he : S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c =
      S M (Unitary.toUnits ∘ V₀) (expField w * (Unitary.toUnits ∘ V₀)) c := by
    apply hS.congr M hM _ _ _ _ c
    intro l hl
    refine ⟨rfl, ?_⟩
    simp only [Pi.mul_apply]
    congr 1
    apply Units.ext
    simp only [coe_expField, w, ite_eq_left hl]
  have hgz : g z = g w := by
    simp only [g, he]
  have hbv : fderiv ℂ g 0 b = fderiv ℂ g 0 bc :=
    hS.fderiv_pairChart_zero_apply_congr hM V₀ c hp₀ fun l hl ↦ by
      simp only [bc, ite_eq_left hl]
  have hw : ‖w‖ ≤ s := (pi_norm_le_iff_of_nonneg hs0).2 fun l ↦ by
    dsimp only [w]
    split_ifs with hl
    · exact hz l hl
    · simpa only [norm_zero] using hs0
  have hwb : ‖w - bc‖ ≤ t := (pi_norm_le_iff_of_nonneg ht0).2 fun l ↦ by
    rw [Pi.sub_apply]
    dsimp only [w, bc]
    split_ifs with hl
    · exact hzb l hl
    · simpa only [sub_zero, norm_zero] using ht0
  have hrem := norm_sub_sub_fderiv_zero_le hr han hB hs hw
    (by simpa only [norm_zero] using hs0 : ‖(0 : LatticeLink (ι → ZMod (L * M)) ι → A)‖ ≤ s)
  simp only [hg0, sub_zero] at hrem
  let vk := fun c' : LatticeLink (ι → ZMod M) ι ↦
    if c' = c then fderiv ℂ g 0 (w - bc) else 0
  have hv := norm_le_of_lineSumKernelBound (w := w - bc) (v := vk) (mul_nonneg hC hα)
    (fun c' ↦ by
      by_cases hc : c' = c
      · subst c'
        simpa only [vk, ite_eq_left rfl, g] using
          hS.norm_fderiv_le M hM V₀ c α hα hαα₀ hp (w - bc)
      · simp only [vk, hc, ite_false, norm_zero]
        positivity)
  have hd : ‖fderiv ℂ g 0 (w - bc)‖ ≤
      (L + 2 * Fintype.card ι * (C₁' * α)) * ‖w - bc‖ := by
    have hvc : ‖fderiv ℂ g 0 (w - bc)‖ ≤ ‖vk‖ := by
      simpa only [vk, ite_eq_left rfl] using norm_le_pi_norm vk c
    exact hvc.trans hv
  have hK : 0 ≤ 8 * B / r ^ 2 * s := mul_nonneg (div_nonneg (by linarith) (by positivity)) hs0
  have hlam : (0 : ℝ) ≤ L + 2 * Fintype.card ι * (C₁' * α) := by positivity
  calc ‖g z - fderiv ℂ g 0 b‖ = ‖(g w - fderiv ℂ g 0 w) + fderiv ℂ g 0 (w - bc)‖ := by
        rw [hgz, hbv, map_sub]
        congr 1
        abel
    _ ≤ ‖g w - fderiv ℂ g 0 w‖ + ‖fderiv ℂ g 0 (w - bc)‖ := norm_add_le _ _
    _ ≤ 8 * B / r ^ 2 * s * ‖w‖ + (L + 2 * Fintype.card ι * (C₁' * α)) * ‖w - bc‖ :=
        add_le_add hrem hd
    _ ≤ 8 * B / r ^ 2 * s * s + (L + 2 * Fintype.card ι * (C₁' * α)) * t :=
        add_le_add (mul_le_mul_of_nonneg_left hw hK) (mul_le_mul_of_nonneg_left hwb hlam)
    _ = _ := by ring

variable {F : (ι → ℤ) → Finset (List (ι × Bool))}

/-- **The bridge (150) at one link, from its double block** (CMP 98 (120)–(121), (127), (150)):
if the new averages of `U` are its root averages at `c` and on the double block of `c`, and `log`
inverts `exp` at the values of level `i + 1` on that double block, then
`Ū^{K-i}_{new}(e^{iZ} U)_c Ū^{K-i}(U)_c⁻¹ = S(V₀, e^{i z} V₀)_c S(V₀, V₀)_c⁻¹` with the root
average `V₀ = levelFieldN U (i + 1)` and `z` the continued chart of level `i + 1`. -/
theorem towerNewAverageUnits_mul_inv_apply_eq_of_lt
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i < K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (h0i : towerNewAverageUnits F U (Unitary.toUnits ∘ U) i c =
      Unitary.toUnits (levelFieldN A L N K U i c))
    (h0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ LargeField.doubleBlockLinks L (towerSize L N i) c →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) (i + 1) l =
        Unitary.toUnits (levelFieldN A L N K U (i + 1) l))
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (hexp : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ LargeField.doubleBlockLinks L (towerSize L N i) c →
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l : A) *
          (((levelFieldN A L N K U (i + 1) l)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l : A) *
          (((levelFieldN A L N K U (i + 1) l)⁻¹ : unitary A) : A)) :
    (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c : A) *
        (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) =
      ((stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (expField (towerNewCoordC F U (i + 1) Z) *
            (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))) c *
        (stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) c)⁻¹ : Aˣ) : A) := by
  have hM : M₀ ≤ towerSize L N i := hN.trans (by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
  have hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ LargeField.doubleBlockLinks L (towerSize L N i) c →
      towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l =
        (expField (towerNewCoordC F U (i + 1) Z) *
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))) l := fun l hl ↦ by
    refine Units.ext ?_
    have hz : I • towerNewCoordC F U (i + 1) Z l = localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l : A) *
          (((levelFieldN A L N K U (i + 1) l)⁻¹ : unitary A) : A)) := by
      simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
    rw [Pi.mul_apply, Units.val_mul, Function.comp_apply, Unitary.val_toUnits_apply,
      coe_expField, hz, hexp l hl, mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
      OneMemClass.coe_one, mul_one]
  have hS1 : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c =
      stepNewAverageUnits F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
        (expField (towerNewCoordC F U (i + 1) Z) *
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))) c := by
    rw [towerNewAverageUnits_of_lt F U _ hi]
    exact hS.congr (towerSize L N i) hM _ _ _ _ c fun l hl ↦ ⟨rfl, hW l hl⟩
  have hS0 : stepNewAverageUnits F L (towerSize L N i)
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) c =
      Unitary.toUnits (levelFieldN A L N K U i c) := by
    rw [← h0i, towerNewAverageUnits_of_lt F U _ hi]
    exact hS.congr (towerSize L N i) hM _ _ _ _ c fun l hl ↦ ⟨rfl, (h0 l hl).symm⟩
  rw [hS1, hS0, Units.val_mul, ← map_inv (Unitary.toUnits (R := A)),
    Unitary.val_toUnits_apply]

/-- **The growth (131) on the backward cone of a link at root-average level backgrounds with the
plaquette bound (109)** (CMP 98 (127)–(131), (150), PDF pp. 37–38). Every premise is read on the
cone of `c₀`: the new averages of `U` are its root averages at the links of the cone of every
level `m ∈ [j, K]` (`h0`); the plaquettes of `levelFieldN U m`, `m ∈ (j, K]`, with corners whose
sites of level `j` are `c₀₋` or `c₀₊` are within `α_m ≤ α₀` of `1`; `Z` is bounded by `e` on the
cone of the finest level. With `Λ_m = ∏_{m ≤ l < K} (L + 2 d C₁′ α_{l+1})`,
`8 (8 B / r²) Λ_j e ≤ L²` and `2 Λ_{j+1} e ≤ r / 4`, at every link `c` of the cone of level
`m ∈ [j, K]`: the bridge (150) at `c` (for `m < K`), `log` inverts `exp` at the value of level `m`,
`L² ‖z_m(c)‖ ≤ L² Λ_m e + 8 (8 B / r²) Λ_m² e²` and `‖z_m(c)‖ ≤ 2 Λ_m e`. -/
theorem norm_towerNewCoordC_apply_le_of_cone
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
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {e : ℝ} (he0 : 0 ≤ e)
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    (m < K → towerNewCoordC F U m Z c =
      -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (expField (towerNewCoordC F U (m + 1) Z) *
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
        (stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
    exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
      (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
        (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) ∧
    (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z c‖ ≤
      (L : ℝ) ^ 2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e +
        8 * (8 * B / r ^ 2) *
          (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 ∧
    ‖towerNewCoordC F U m Z c‖ ≤
      2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h1' : 8 * (8 * B / r ^ 2) * (∏ l ∈ Ico j K, lam l) * e ≤ (L : ℝ) ^ 2 := by
    simp only [hlam]
    exact h1
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have key : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      (m < K → towerNewCoordC F U m Z c =
        -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (expField (towerNewCoordC F U (m + 1) Z) *
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
          (stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
      exp (localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) ∧
      (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z c‖ ≤
        (L : ℝ) ^ 2 * (∏ l ∈ Ico m K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, lam l) ^ 2 * e ^ 2 ∧
      ‖towerNewCoordC F U m Z c‖ ≤ 2 * (∏ l ∈ Ico m K, lam l) * e := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _ c hc
      obtain ⟨hZc, hZρc⟩ := hZ c hc.1 hc.2
      have hq : (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) K c : A) *
          (((levelFieldN A L N K U K c)⁻¹ : unitary A) : A) = exp (I • Z c) := by
        rw [towerNewAverageUnits_self, levelFieldN_self, Pi.mul_apply, Units.val_mul,
          coe_expField, Function.comp_apply, Unitary.val_toUnits_apply, mul_assoc,
          ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, mul_one]
      have hlogc : localLog ℂ A (exp (I • Z c)) = I • Z c := hρ₁ _ (by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact hZρc)
      have hzK : towerNewCoordC F U K Z c = Z c := by
        simp only [towerNewCoordC]
        rw [hq, hlogc, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
      refine ⟨fun h ↦ absurd h (lt_irrefl K), by rw [hq, hlogc], ?_, ?_⟩
      · simp only [hzK, Ico_self, prod_empty, one_pow, mul_one]
        have h3 := mul_le_mul_of_nonneg_left hZc (sq_nonneg (L : ℝ))
        have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) (sq_nonneg e)
        linarith
      · simp only [hzK, Ico_self, prod_empty, mul_one]
        linarith
    | of_succ m hmK ih =>
      intro hjm c hc
      obtain ⟨hαn, hαα, hp⟩ := hα (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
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
      have ih' := fun l hl ↦ ih (by omega) l (hdb l hl)
      have hpc : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + 1))) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L (towerSize L N m) x = c.site ∨
            torusBlockIndex L (towerSize L N m) x = c.site + Pi.single c.dir 1) →
          ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1)) p :
            unitary A) : A) - 1‖ ≤ α (m + 1) := fun p hpx ↦
        hp p fun x hx ↦ towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpx x hx)
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hΛ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, lam l := prod_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
        linarith [hlam1 l (by omega) hl2]
      have hX0 : 0 ≤ (L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 :=
        add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hΛ0) he0)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₂) (sq_nonneg _)) (sq_nonneg e))
      have h2Λ : 0 ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) he0
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
        linarith
      have ht0 : 0 ≤ ((L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2) / (L : ℝ) ^ 2 :=
        div_nonneg hX0 hLsq.le
      have hyt : (L : ℝ) ^ 2 * (((L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2) / (L : ℝ) ^ 2) ≤
          (L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
            8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 := by
        have h3 := (le_div_iff₀ hLsq).1 (le_refl (((L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) *
          e + 8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2) / (L : ℝ) ^ 2))
        linarith
      have hzb : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
          ‖towerNewCoordC F U (m + 1) Z l - (0 : LatticeLink (ι → ZMod (towerSize L N (m + 1)))
            ι → A) l‖ ≤ ((L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
              8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2) / (L : ℝ) ^ 2 :=
        fun l hl ↦ by
          have h3 := (ih' l hl).2.2.1
          have h4 : ‖towerNewCoordC F U (m + 1) Z l‖ * (L : ℝ) ^ 2 ≤
              (L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
                8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 := by
            linarith
          exact (congrArg Norm.norm (sub_zero (towerNewCoordC F U (m + 1) Z l))).trans_le
            ((le_div_iff₀ hLsq).2 h4)
      have hstep := hS.norm_pairChart_sub_fderiv_apply_le_of_doubleBlock hC hM
        (levelFieldN A L N K U (m + 1)) c hαn hαα hpc (towerNewCoordC F U (m + 1) Z) 0 h2Λ hx
        ht0 (fun l hl ↦ (ih' l hl).2.2.2) hzb
      rw [map_zero, sub_zero] at hstep
      have hgrow := hS.norm_pairChart_apply_le_of_doubleBlock hC hM
        (levelFieldN A L N K U (m + 1)) c hαn hαα hpc (towerNewCoordC F U (m + 1) Z) h2Λ hx
        (fun l hl ↦ (ih' l hl).2.2.2)
      have hval := hS.towerNewAverageUnits_mul_inv_apply_eq_of_lt hN U hmK c
        (h0 m hjm hmK.le c hc) (fun l hl ↦ h0 (m + 1) (by omega) hmK l (hdb l hl)) Z
        fun l hl ↦ (ih' l hl).2.1
      have hbr : towerNewCoordC F U m Z c =
          -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (expField (towerNewCoordC F U (m + 1) Z) *
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
          (stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A)) := by
        change -(I • localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) = _
        rw [hval]
      have hexp0 : exp (localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
          (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) := by
        rw [hval]
        exact hgrow.2
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hstep
      have hxm : ‖towerNewCoordC F U m Z c‖ ≤ lam m *
          (((L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
            8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2) / (L : ℝ) ^ 2) +
          8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 := by
        rw [hbr]
        exact hstep
      have hmono := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j) (b := m) le_rfl hjm
      have h1m : 8 * (8 * B / r ^ 2) * (lam m * ∏ l ∈ Ico (m + 1) K, lam l) * e ≤
          (L : ℝ) ^ 2 := by
        rw [← hΛs]
        have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)) he0
        linarith
      obtain ⟨g1, g2⟩ := growth_le_of_step hL2 (hlamL m hjm hmK) hK₂ he0 hΛ0 h1m hyt hxm
      rw [hΛs]
      exact ⟨fun _ ↦ hbr, hexp0, g1, g2⟩
  have hk := key m hjm hmK c hc
  subst hlam
  exact hk

/-- **The closeness (130) on the backward cone of a link at root-average level backgrounds with
the plaquette bound (109)** (CMP 98 (130), (132)–(133), (150), PDF p. 38). Under the premises of
`norm_towerNewCoordC_apply_le_of_cone`, for a chain `b` of the level linear parts on the cone
(`b_K = Z` on the cone of level `K`, `b_m(c) = Q′(V₀, 0, c) b_{m+1}` at the root average
`V₀ = levelFieldN U (m + 1)`), every link `c` of the cone of level `m ∈ [j, K]` has
`‖z_m(c) − b_m(c)‖ ≤ 2 (8 B / r²) Λ_m² e²`. -/
theorem norm_towerNewCoordC_apply_sub_le_of_cone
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
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {e : ℝ} (he0 : 0 ≤ e)
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    (b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A)
    (hbK : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      b K l = Z l)
    (hb : ∀ m', j ≤ m' → m' < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m')) ι,
      ((towerIndex L N m' j c.site = c₀.site ∨
        towerIndex L N m' j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      b m' c = fderiv ℂ (fun a : LatticeLink (ι → ZMod (towerSize L N (m' + 1))) ι → A ↦
        -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m')
            (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))
            (expField a * (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))) c *
          (stepNewAverageUnits F L (towerSize L N m')
            (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1)) c)⁻¹ : Aˣ) : A))) 0
          (b (m' + 1)))
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    ‖towerNewCoordC F U m Z c - b m c‖ ≤ 2 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have key : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ‖towerNewCoordC F U m Z c - b m c‖ ≤
        2 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, lam l) ^ 2 * e ^ 2 := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _ c hc
      obtain ⟨-, hZρc⟩ := hZ c hc.1 hc.2
      have hq : (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) K c : A) *
          (((levelFieldN A L N K U K c)⁻¹ : unitary A) : A) = exp (I • Z c) := by
        rw [towerNewAverageUnits_self, levelFieldN_self, Pi.mul_apply, Units.val_mul,
          coe_expField, Function.comp_apply, Unitary.val_toUnits_apply, mul_assoc,
          ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, mul_one]
      have hlogc : localLog ℂ A (exp (I • Z c)) = I • Z c := hρ₁ _ (by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact hZρc)
      have hzK : towerNewCoordC F U K Z c = Z c := by
        simp only [towerNewCoordC]
        rw [hq, hlogc, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
      rw [hzK, hbK c hc.1 hc.2, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₂) (sq_nonneg _)) (sq_nonneg e)
    | of_succ m hmK ih =>
      intro hjm c hc
      obtain ⟨hαn, hαα, hp⟩ := hα (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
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
      have hpc : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + 1))) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L (towerSize L N m) x = c.site ∨
            torusBlockIndex L (towerSize L N m) x = c.site + Pi.single c.dir 1) →
          ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1)) p :
            unitary A) : A) - 1‖ ≤ α (m + 1) := fun p hpx ↦
        hp p fun x hx ↦ towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpx x hx)
      have hbrc := (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ Z he0 hZ
        h1 h2 hjm hmK.le c hc).1 hmK
      have hgr : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
          ‖towerNewCoordC F U (m + 1) Z l‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        fun l hl ↦ by
          simp only [hlam]
          exact (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ Z he0 hZ
            h1 h2 (m := m + 1) (by omega) hmK l (hdb l hl)).2.2.2
      have hdiff : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
          ‖towerNewCoordC F U (m + 1) Z l - b (m + 1) l‖ ≤
            2 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 :=
        fun l hl ↦ ih (by omega) l (hdb l hl)
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hΛ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, lam l := prod_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
        linarith [hlam1 l (by omega) hl2]
      have h2Λ : 0 ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) he0
      have hD0 : 0 ≤ 2 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₂) (sq_nonneg _)) (sq_nonneg e)
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
        linarith
      have hstep := hS.norm_pairChart_sub_fderiv_apply_le_of_doubleBlock hC hM
        (levelFieldN A L N K U (m + 1)) c hαn hαα hpc (towerNewCoordC F U (m + 1) Z)
        (b (m + 1)) h2Λ hx hD0 hgr hdiff
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hstep
      have hxm : ‖towerNewCoordC F U m Z c - b m c‖ ≤
          lam m * (2 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2) +
            8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 := by
        rw [hbrc, hb m hjm hmK c hc]
        exact hstep
      rw [hΛs]
      exact closeness_le_of_step (by linarith [hlamL m hjm hmK]) hK₂ le_rfl hxm
  have hk := key m hjm hmK c hc
  subst hlam
  exact hk

end LatticeGauge.IsStepChartAtPlaquette

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

variable (A) in
/-- **The growth (131) and the closeness (130) on the backward cone of a link, for the step of
(0.4), at root-average level backgrounds with the plaquette bound (109)** (CMP 98 (127)–(133),
(150), PDF pp. 37–38; CMP 109 (0.4) with its contour family). The constants `r`, `B`, `α₀`, `C₁′`,
`ρ₁` depend on `d`, `L` and the algebra and are chosen before the threshold `M₀`, the torus, the
depth, the background `U`, the link `c₀`, the field `Z` and the chain `b`. Every premise is read
on the cone of `c₀`: the loops of the levels `i ∈ [j, K)` at its links (they give the new averages
of `U` as its root averages), the plaquettes of the root averages within `α_m ≤ α₀` of `1`, and
`‖Z‖ ≤ e`, `‖Z‖ < ρ₁` on the cone of the finest level. Conclusion at every link `c` of the cone of
level `m ∈ [j, K]`: the bridge (150), `‖z_m(c)‖ ≤ 2 Λ_m e` and
`‖z_m(c) − b_m(c)‖ ≤ 2 (8 B / r²) Λ_m² e²`. -/
theorem exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ : ℝ), 0 < ρ →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι),
      (∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ((towerIndex L N i j c.site = c₀.site ∨
            towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) →
      ∀ α : ℕ → ℝ, (∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
            towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
          ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) -
            1‖ ≤ α m) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁) →
      8 * (8 * B / r ^ 2) *
        (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        r / 4 →
      ∀ b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        b K l = Z l) →
      (∀ m', j ≤ m' → m' < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m')) ι,
        ((towerIndex L N m' j c.site = c₀.site ∨
          towerIndex L N m' j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        b m' c = fderiv ℂ (fun a : LatticeLink (ι → ZMod (towerSize L N (m' + 1))) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L (towerSize L N m')
              (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))
              (expField a * (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))) c *
            (stepNewAverageUnits contourFamily L (towerSize L N m')
              (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))
              (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1)) c)⁻¹ : Aˣ) : A))) 0
            (b (m' + 1))) →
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
        ‖towerNewCoordC contourFamily U m Z c‖ ≤
          2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ∧
        ‖towerNewCoordC contourFamily U m Z c - b m c‖ ≤ 2 * (8 * B / r ^ 2) *
          (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨_r', _, _B', _, _r₀', _, _C', _, H'⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j c₀
    hloops α hα Z e he hZ h1 h2 b hbK hb m hjm hmK c hc ↦ ?_⟩
  have hS := H M₀ hM₀ hM₀4
  have h0 := (H' M₀ hM₀ hM₀4).towerNewAverageUnits_toUnits_apply_of_cone hN U hρ harg c₀ hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have g := hS.norm_towerNewCoordC_apply_le_of_cone hC₁' hL hN U c₀ h0 α hα hlog' Z he hZ h1 h2
    hjm hmK c hc
  exact ⟨g.1, g.2.2.2, hS.norm_towerNewCoordC_apply_sub_le_of_cone hC₁' hL hN U c₀ h0 α hα hlog'
    Z he hZ h1 h2 b hbK hb hjm hmK c hc⟩

end LatticeGauge

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.fderiv_pairChart_zero_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.fderiv_pairChart_zero_apply_congr

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.norm_pairChart_sub_fderiv_apply_le_of_doubleBlock' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.norm_pairChart_sub_fderiv_apply_le_of_doubleBlock

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.towerNewAverageUnits_mul_inv_apply_eq_of_lt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.towerNewAverageUnits_mul_inv_apply_eq_of_lt

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.norm_towerNewCoordC_apply_le_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.norm_towerNewCoordC_apply_le_of_cone

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.norm_towerNewCoordC_apply_sub_le_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.norm_towerNewCoordC_apply_sub_le_of_cone

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette
