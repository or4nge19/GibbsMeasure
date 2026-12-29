/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtComposite
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartCone

/-!
# The composite T2-1′ on the backward cone of a link (CMP 98 (127)–(131), (150))

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (127)–(131), (150) (extract D l.147–197, l.337) and the first
paragraph of §D ("involves only the gauge fields at bonds `b ⊂ B^k(c₋) ∪ B^k(c₊)`"): the growth
(131) and the bridge (150) of `IsStepChartAt.norm_towerNewCoordC_le` with the norms and the
plaquette premise restricted to the backward cone of a link `c₀` of level `j` — at level `m` the
links whose two end points have their sites of level `j` in `{c₀₋, c₀₊}` (the read region of
`towerNewCoordC_apply_congr_of_towerIndex`). The one-step field `norm_fderiv_le` reads the
plaquettes with corners in the double block of `c`, the chart reads the field on the double block
(`IsStepChartAt.stepChartAt_apply_congr`), and the double block of a link of the cone lies in the
cone of the next level (`towerIndex_succ_eq_or_of_torusBlockIndex_eq_or`). STILL ON THE WHOLE
LEVEL TORUS: the link-smallness of the level backgrounds (`Y_m` Hermitian, `‖Y_m‖ ≤ r₀`,
`exp (i Y_m)` the level background) and the averages of the background (`h0`, from the loops of
every level). THE SCALES (extract D l.149: `U₁ = e^{iηA}`, `|A| < α₁`, `η = L^{-K}`): `Z` is the
print's `ηA`, `e` is `ηα₁`, and `Λ_m = L^{K-m} P_m`; `L^{K-m}` is the print's `L^j η / η` and `P_m`
is the print's `e^{O(1)(L^{2j} + ⋯ + L²) η² α₀}`; the bounds are uniform in the depth only when
`∑ α_m` is bounded.

* `norm_apply_sub_le_of_lineSumKernelBound_at`, `norm_apply_le_of_lineSumKernelBound_at` — T2-1
  for one level read at one coarse link, with the kernel bound at that link only.
* `towerIndex_succ_eq_or_of_torusBlockIndex_eq_or` — the cone is closed under the double blocks.
* `IsStepChartAt.towerNewAverageUnits_mul_inv_apply_eq_of_lt` — the value identity of the bridge
  at one link, from the data on its double block.
* `IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone` — **the composite T2-1′ on the cone**.
* `exists_norm_towerNewCoordC_apply_le_of_cone` — the instance at the step of (0.4).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **T2-1 for one level read at one coarse link, in the kernel-bound form** (CMP 98 (128), (132);
as `norm_sub_le_of_lineSumKernelBound`, with the kernel bound `‖P w c‖ ≤ (Q ‖w‖)(c) +
ε (Q″ ‖w‖)(c)` of `P = T′(0)` assumed at the link `c` only): for `‖a‖ ≤ x ≤ r / 4`,
`‖T a c − P b c‖ ≤ (L + 2 d ε) ‖a − b‖ + (8 B / r²) x²`. -/
theorem norm_apply_sub_le_of_lineSumKernelBound_at {L M : ℕ} [NeZero L] [NeZero M]
    {T : (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A} {r B ε : ℝ}
    (hr : 0 < r) (han : AnalyticOnNhd ℂ T (ball 0 r)) (hB : ∀ z ∈ ball 0 r, ‖T z‖ ≤ B)
    (h0 : T 0 = 0) (hε : 0 ≤ ε) (c : LatticeLink (ι → ZMod M) ι)
    (hP : ∀ w, ‖fderiv ℂ T 0 w c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖))
    {a b : LatticeLink (ι → ZMod (L * M)) ι → A} {x : ℝ} (ha : ‖a‖ ≤ x) (hx : x ≤ r / 4) :
    ‖T a c - fderiv ℂ T 0 b c‖ ≤
      (L + 2 * Fintype.card ι * ε) * ‖a - b‖ + 8 * B / r ^ 2 * x ^ 2 := by
  classical
  have hx0 : 0 ≤ x := (norm_nonneg _).trans ha
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr hB
  have h1 := norm_sub_sub_fderiv_zero_le hr han hB hx ha
    (by rw [norm_zero]; exact hx0 : ‖(0 : LatticeLink (ι → ZMod (L * M)) ι → A)‖ ≤ x)
  rw [h0, sub_zero, sub_zero] at h1
  have hv := norm_le_of_lineSumKernelBound hε (w := a - b)
    (v := fun c' ↦ if c' = c then fderiv ℂ T 0 (a - b) c else 0) fun c' ↦ by
    by_cases h : c' = c
    · subst h
      simp only [ite_true]
      exact hP (a - b)
    · simp only [h, ite_false, norm_zero]
      have hL0 : (0 : ℝ) ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
      exact add_nonneg (mul_nonneg hL0 (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _))
        (mul_nonneg hε (mul_nonneg hL0 (sum_nonneg fun _ _ ↦ norm_nonneg _)))
  have h2 : ‖fderiv ℂ T 0 (a - b) c‖ ≤ (L + 2 * Fintype.card ι * ε) * ‖a - b‖ := by
    have h := norm_le_pi_norm (fun c' ↦ if c' = c then fderiv ℂ T 0 (a - b) c else 0) c
    simp only [ite_true] at h
    exact h.trans hv
  have e : T a c - fderiv ℂ T 0 b c = (T a - fderiv ℂ T 0 a) c + fderiv ℂ T 0 (a - b) c := by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    abel
  have hK : 0 ≤ 8 * B / r ^ 2 * x := mul_nonneg (div_nonneg (by linarith) (by positivity)) hx0
  have h3 : 8 * B / r ^ 2 * x * ‖a‖ ≤ 8 * B / r ^ 2 * x ^ 2 :=
    calc 8 * B / r ^ 2 * x * ‖a‖ ≤ 8 * B / r ^ 2 * x * x := mul_le_mul_of_nonneg_left ha hK
      _ = 8 * B / r ^ 2 * x ^ 2 := by ring
  have h4 : ‖(T a - fderiv ℂ T 0 a) c‖ ≤ 8 * B / r ^ 2 * x * ‖a‖ :=
    (norm_le_pi_norm (T a - fderiv ℂ T 0 a) c).trans h1
  rw [e]
  calc ‖(T a - fderiv ℂ T 0 a) c + fderiv ℂ T 0 (a - b) c‖
      ≤ ‖(T a - fderiv ℂ T 0 a) c‖ + ‖fderiv ℂ T 0 (a - b) c‖ := norm_add_le _ _
    _ ≤ 8 * B / r ^ 2 * x * ‖a‖ + (L + 2 * Fintype.card ι * ε) * ‖a - b‖ := add_le_add h4 h2
    _ ≤ (L + 2 * Fintype.card ι * ε) * ‖a - b‖ + 8 * B / r ^ 2 * x ^ 2 := by linarith

/-- **T2-1 for one level read at one coarse link, the growth** (`b = 0` in
`norm_apply_sub_le_of_lineSumKernelBound_at`): `‖T a c‖ ≤ (L + 2 d ε) ‖a‖ + (8 B / r²) x²` when
`‖a‖ ≤ x ≤ r / 4` and the kernel bound holds at `c`. -/
theorem norm_apply_le_of_lineSumKernelBound_at {L M : ℕ} [NeZero L] [NeZero M]
    {T : (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A} {r B ε : ℝ}
    (hr : 0 < r) (han : AnalyticOnNhd ℂ T (ball 0 r)) (hB : ∀ z ∈ ball 0 r, ‖T z‖ ≤ B)
    (h0 : T 0 = 0) (hε : 0 ≤ ε) (c : LatticeLink (ι → ZMod M) ι)
    (hP : ∀ w, ‖fderiv ℂ T 0 w c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖))
    {a : LatticeLink (ι → ZMod (L * M)) ι → A} {x : ℝ} (ha : ‖a‖ ≤ x) (hx : x ≤ r / 4) :
    ‖T a c‖ ≤ (L + 2 * Fintype.card ι * ε) * ‖a‖ + 8 * B / r ^ 2 * x ^ 2 := by
  have h := norm_apply_sub_le_of_lineSumKernelBound_at hr han hB h0 hε c hP (b := 0) ha hx
  rwa [_root_.map_zero, Pi.zero_apply, sub_zero, sub_zero] at h

omit [Fintype ι] in
/-- **The backward cone of a link is closed under the double blocks**: let `c₀` be a link of level
`j ≤ m` and `c` a link of level `m` whose two end points have their sites of level `j` in
`{c₀₋, c₀₊}`. A site `y` of level `m + 1` in the block of `c₋` or of `c₊` has its site of level
`j` in `{c₀₋, c₀₊}`. -/
theorem towerIndex_succ_eq_or_of_torusBlockIndex_eq_or {L N : ℕ} [NeZero L] [NeZero N] {j m : ℕ}
    (hjm : j ≤ m) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1))
    {y : ι → ZMod (towerSize L N (m + 1))}
    (hy : torusBlockIndex L (towerSize L N m) y = c.site ∨
      torusBlockIndex L (towerSize L N m) y = c.site + Pi.single c.dir 1) :
    towerIndex L N (m + 1) j y = c₀.site ∨
      towerIndex L N (m + 1) j y = c₀.site + Pi.single c₀.dir 1 := by
  have e1 : towerIndex L N (m + 1) j y =
      towerIndex L N m j (torusBlockIndex L (towerSize L N m) y) := by
    rw [← LargeField.towerIndex_towerIndex hjm (Nat.le_succ m) y,
      towerIndex_succ_self_eq_torusBlockIndex m y]
  rw [e1]
  rcases hy with h | h
  · rw [h]
    exact hc.1
  · rw [h]
    exact hc.2


namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The value of a level of the twisted field at one link, from its double block** (CMP 98
(120)–(121), (127), (150), at one link; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y`
Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — here `Y` is any field with `exp (i Y)` the level background on
the double block, no smallness is read). For the step `S = stepNewAverageUnits F L` with the
bundle, `M₀ ≤ N`, a level `i < K` and a link `c` of level `i`: if on the double block of `c` the
background of level `i + 1` is `exp (i Y)`, the new averages of `U` itself are its averages (at
`c` and on the double block), and `log` inverts `exp` at the values of level `i + 1` of
`exp (i Z) U`, then
`Ū^{K-i}_{new}(exp (i Z) U)_c Ū^{K-i}(U)_c⁻¹ = S(V₀, exp (i z) V₀)_c S(V₀, V₀)_c⁻¹`,
`V₀ = exp (i Y)`, `z` the continued chart of level `i + 1` (the identity of
`towerNewAverageUnits_mul_inv_eq_stepNewAverageUnits_of_lt` read at `c`, by (s3)). -/
theorem towerNewAverageUnits_mul_inv_apply_eq_of_lt
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (hi : i < K) (Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hY : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ LargeField.doubleBlockLinks L (towerSize L N i) c →
      Unitary.toUnits (levelFieldN A L N K U (i + 1) l) = expField Y l)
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
      ((stepNewAverageUnits F L (towerSize L N i) (expField Y)
        (expField (towerNewCoordC F U (i + 1) Z) * expField Y) c *
        (stepNewAverageUnits F L (towerSize L N i) (expField Y) (expField Y) c)⁻¹ : Aˣ) : A) := by
  have hM : M₀ ≤ towerSize L N i := hN.trans (by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
  have hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ LargeField.doubleBlockLinks L (towerSize L N i) c →
      towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l =
        (expField (towerNewCoordC F U (i + 1) Z) * expField Y) l := fun l hl ↦ by
    refine Units.ext ?_
    have hz : I • towerNewCoordC F U (i + 1) Z l = localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l : A) *
          (((levelFieldN A L N K U (i + 1) l)⁻¹ : unitary A) : A)) := by
      simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
    have hYl : ((expField Y l : Aˣ) : A) = (levelFieldN A L N K U (i + 1) l : A) := by
      rw [← hY l hl, Unitary.val_toUnits_apply]
    rw [Pi.mul_apply, Units.val_mul, hYl, coe_expField, hz, hexp l hl, mul_assoc,
      ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, mul_one]
  have hS1 : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c =
      stepNewAverageUnits F L (towerSize L N i) (expField Y)
        (expField (towerNewCoordC F U (i + 1) Z) * expField Y) c := by
    rw [towerNewAverageUnits_of_lt F U _ hi]
    exact hS.congr (towerSize L N i) hM _ _ _ _ c fun l hl ↦ ⟨hY l hl, hW l hl⟩
  have hS0 : stepNewAverageUnits F L (towerSize L N i) (expField Y) (expField Y) c =
      Unitary.toUnits (levelFieldN A L N K U i c) := by
    rw [← h0i, towerNewAverageUnits_of_lt F U _ hi]
    exact hS.congr (towerSize L N i) hM _ _ _ _ c fun l hl ↦
      ⟨(hY l hl).symm, (hY l hl).symm.trans (h0 l hl).symm⟩
  rw [hS1, hS0, Units.val_mul, ← map_inv (Unitary.toUnits (R := A)),
    Unitary.val_toUnits_apply]

/-- **The composite T2-1′ on the backward cone of a link: the growth (131), with the bridge and
`exp ∘ log = id` at every link of the cone** (CMP 98 (127)–(131), (150), extract D l.147–197,
l.337; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed).
THE SCALES (extract D l.149: `U₁ = e^{iηA}`, `|A| < α₁`, `η = L^{-K}`): `Z` is the print's `ηA`, `e`
is `ηα₁`, and `Λ_m = L^{K-m} P_m`, `P_m = ∏_{m ≤ l < K} (1 + 2 d C₁′ α_{l+1} / L)`; `L^{K-m}` is the
print's `L^j η / η` and `P_m` is the print's `e^{O(1)(L^{2j} + ⋯ + L²) η² α₀}`. After this rescaling
the bounds are (130), (131) in the print's own supremum norm, and `h1`, `h2` are the print's
conditions on `α₁` ((129), D l.169). WEAKER THAN THE PRINT: every level background
`Ū^{K-m}(U) = exp (i Y_m)`, `j < m ≤ K`, is link-small on the WHOLE level torus (`Y_m` Hermitian,
`‖Y_m‖ ≤ r₀`) and the averages of the background are its averages on the whole levels `m ≥ j`
(`h0`); `α_m` is a free premise (the print's is `2 α₀ (L^j η)²`, from Proposition 2) and the bounds
are uniform in the depth only when `∑ α_m` is bounded (`prod_add_le_pow_card_mul_exp`); in (130)
the constant is larger than the print's by the fixed factor `L (L − 1) / 2` when `8 B / r²` is read
as the print's `C₁ L²`; the constants depend on `L` and the algebra (the print: `C₂` depends on
`d`). THE CONE: `c₀` a link of level `j`; at level `m` the links whose two end points have
their sites of level `j` in `{c₀₋, c₀₊}`. The plaquette premise is only on the plaquettes of level
`m` whose corners have their sites of level `j` in `{c₀₋, c₀₊}`, and the field `Z` is bounded only
on the cone of the finest level. Under these premises, `8 (8 B / r²) Λ_j e ≤ L²` and
`2 Λ_{j+1} e ≤ r / 4`, at every level `m ∈ [j, K]` and every link `c` of the cone of level `m`:
the bridge (150) at `c` (for `m < K`), `log` inverts `exp` at the value of level `m` at `c`,
`L² ‖z_m(c)‖ ≤ L² Λ_m e + 8 (8 B / r²) Λ_m² e²` and `‖z_m(c)‖ ≤ 2 Λ_m e`. -/
theorem norm_towerNewCoordC_apply_le_of_cone
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m)
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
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
    (m < K → towerNewCoordC F U m Z c = stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
      (Y (m + 1)) (towerNewCoordC F U (m + 1) Z) c) ∧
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
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2))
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
      (m < K → towerNewCoordC F U m Z c = stepChartAt (stepNewAverageUnits F L)
        (towerSize L N m) (Y (m + 1)) (towerNewCoordC F U (m + 1) Z) c) ∧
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
      obtain ⟨hYm, hYh, hYr, hα⟩ := hY (m + 1) (by omega) hmK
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
      obtain ⟨zt, hzt⟩ : ∃ zt : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A,
          zt = fun l ↦ if l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c then
            towerNewCoordC F U (m + 1) Z l else 0 := ⟨_, rfl⟩
      have hzt_eq : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
          zt l = towerNewCoordC F U (m + 1) Z l := fun l hl ↦ by
        simp only [hzt]
        split_ifs with h
        · rfl
        · exact absurd hl h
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
      have hzt1 : ‖zt‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e := by
        refine (pi_norm_le_iff_of_nonneg h2Λ).2 fun l ↦ ?_
        simp only [hzt]
        split_ifs with hl
        · exact (ih' l hl).2.2.2
        · rw [norm_zero]
          exact h2Λ
      have hzt2 : (L : ℝ) ^ 2 * ‖zt‖ ≤ (L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 := by
        have hb : ‖zt‖ ≤ ((L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
            8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2) / (L : ℝ) ^ 2 := by
          refine (pi_norm_le_iff_of_nonneg (div_nonneg hX0 hLsq.le)).2 fun l ↦ ?_
          simp only [hzt]
          split_ifs with hl
          · rw [le_div_iff₀ hLsq, mul_comm]
            exact (ih' l hl).2.2.1
          · rw [norm_zero]
            exact div_nonneg hX0 hLsq.le
        have h3 := (le_div_iff₀ hLsq).1 hb
        linarith
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
        linarith
      have hzb : zt ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
      have hval := hS.towerNewAverageUnits_mul_inv_apply_eq_of_lt hN U hmK (Y (m + 1)) c
        (fun l _ ↦ congrFun hYm l) (congrFun (h0 m hjm hmK.le) c)
        (fun l _ ↦ congrFun (h0 (m + 1) (by omega) hmK) l) Z fun l hl ↦ (ih' l hl).2.1
      have hcond : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
          (expField (towerNewCoordC F U (m + 1) Z) * expField (Y (m + 1))) l =
            (expField zt * expField (Y (m + 1))) l := fun l hl ↦ by
        simp only [Pi.mul_apply, expField, hzt_eq l hl]
      have hS_eq : stepNewAverageUnits F L (towerSize L N m) (expField (Y (m + 1)))
            (expField (towerNewCoordC F U (m + 1) Z) * expField (Y (m + 1))) c =
          stepNewAverageUnits F L (towerSize L N m) (expField (Y (m + 1)))
            (expField zt * expField (Y (m + 1))) c :=
        hS.congr (towerSize L N m) hM _ _ _ _ c fun l hl ↦ ⟨rfl, hcond l hl⟩
      have hbr : towerNewCoordC F U m Z c = stepChartAt (stepNewAverageUnits F L)
          (towerSize L N m) (Y (m + 1)) (towerNewCoordC F U (m + 1) Z) c := by
        change -(I • localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) = _
        rw [hval]
        rfl
      have hbr' : stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))
          (towerNewCoordC F U (m + 1) Z) c =
          stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)) zt c :=
        hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨rfl, (hzt_eq l hl).symm⟩
      have hexp0 : exp (localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
          (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) := by
        rw [hval, hS_eq]
        exact hS.exp_localLog (towerSize L N m) hM (Y (m + 1)) hYh hYr zt hzb c
      have hstep := norm_apply_le_of_lineSumKernelBound_at hr
        (hS.analyticOnNhd (towerSize L N m) hM (Y (m + 1)) hYh hYr)
        (hS.norm_le (towerSize L N m) hM (Y (m + 1)) hYh hYr)
        (stepChartAt_zero_right _ (towerSize L N m) (Y (m + 1))) (mul_nonneg hC hα) c
        (fun w ↦ hS.norm_fderiv_le (towerSize L N m) hM (Y (m + 1)) hYh hYr c (α (m + 1)) hα
          (fun p hpc ↦ hp (m + 1) (by omega) hmK p fun x hx ↦
            towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpc x hx)) w) hzt1 hx
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hstep
      have hxm : ‖towerNewCoordC F U m Z c‖ ≤ lam m * ‖zt‖ +
          8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 := by
        rw [hbr, hbr']
        exact hstep
      have hmono := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j) (b := m) le_rfl hjm
      have h1m : 8 * (8 * B / r ^ 2) * (lam m * ∏ l ∈ Ico (m + 1) K, lam l) * e ≤
          (L : ℝ) ^ 2 := by
        rw [← hΛs]
        have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)) he0
        linarith
      obtain ⟨g1, g2⟩ := growth_le_of_step hL2 (hlamL m hjm hmK) hK₂ he0 hΛ0 h1m hzt2 hxm
      rw [hΛs]
      exact ⟨fun _ ↦ hbr, hexp0, g1, g2⟩
  have hk := key m hjm hmK c hc
  subst hlam
  exact hk

end IsStepChartAt

variable (A) in
/-- **The composite T2-1′ on the backward cone of a link, for the step of (0.4), constants before
the threshold and the torus** (CMP 98 (127)–(131), (150), extract D l.147–197, l.337, on the
print's contours `contourFamily`, CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109);
the regular-background form is owed). WEAKER THAN THE PRINT: as
`IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone`; the loops of `U` are bounded on every link of
the levels `j ≤ i < K` (global in space, `towerNewAverageUnits_toUnits_of_loops`); the constants
`r`, `B`, `r₀`, `C₁′`, `ρ₁` depend on `d`, `L` and the algebra `A` (a READING of "depend on d and
L only"); the coarse side is `N ≥ M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`; `C₁′` stands for the print's
`C₁′ L³`. BINDERS: `r, B, r₀, C₁′, ρ₁` are chosen first, then the threshold `M₀`, the torus `N`
and the depth `K`, the background `U`, the loop ball `ρ`, the level `j`, the level backgrounds
`Y`, `α`, the link `c₀`, the field `Z` and its bound `e`: the constants do not depend on `M₀`,
`N`, `K`, `U`, `c₀` or `Z`. For `2 ≤ L` and finite-dimensional `A`: at every level `m ∈ [j, K]`
and every link `c` of the cone of `c₀` of level `m`, the bridge (150) at `c` (for `m < K`) and
`‖z_m(c)‖ ≤ 2 Λ_m e`. -/
theorem exists_norm_towerNewCoordC_apply_le_of_cone [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ : ℝ), 0 < ρ →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      ∀ j : ℕ, (∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) →
      ∀ (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ),
      (∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
        fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m) →
      ∀ c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m) →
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
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        (m < K → towerNewCoordC contourFamily U m Z c =
          stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m) (Y (m + 1))
            (towerNewCoordC contourFamily U (m + 1) Z) c) ∧
        ‖towerNewCoordC contourFamily U m Z c‖ ≤
          2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j
    hloops Y α hY c₀ hp Z e he hZ h1 h2 m hjm hmK c hc ↦ ?_⟩
  have h0 := towerNewAverageUnits_toUnits_of_loops contourFamily U hρ harg hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have g := (H M₀ hM₀ hM₀4).norm_towerNewCoordC_apply_le_of_cone hC₁' hL hN U h0 Y α hY c₀ hp
    hlog' Z he hZ h1 h2 hjm hmK c hc
  exact ⟨g.1, g.2.2.2⟩

end LatticeGauge
