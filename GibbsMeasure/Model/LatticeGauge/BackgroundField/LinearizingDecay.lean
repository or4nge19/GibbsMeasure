/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingStep
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LocalConstraintDecay

/-!
# Decay of the derivative of the linearising change

T. Bałaban, CMP 109 (1987), §2 after (2.10): the kernel of the derivative of the linearising
change `D` (`BackgroundField/LinearizingStep.lean`, one averaging step at the flat background)
decays exponentially, uniformly in the volume: the locality that the cluster expansion needs.

**Local operators in weighted norms** (`norm_weighted_le_of_eqOn`). If every component `j` of
`T X` depends only on the components `i` of `X` with `d(p i, q j) ≤ r`, then
`‖e^{δ d(q ·, y)} T X‖ ≤ ‖T‖ e^{δ r} ‖e^{δ d(p ·, y)} X‖` for `δ ≥ 0` and every site `y`
(`rowWeight`). Ranges add under composition (`apply_eq_of_eqOn_comp`), and kernels are read off
at `y = p i` (`norm_apply_single_le_of_weighted`).

**The two local operators.** The derivative `C′(W)` of the remainder `C = Q̃ - Q̃′(0)` of the
constraint sees on the coarse link `c` only the fine links within `R₀ = 2 d L + 2 L` of the centre
of the block of `c` (`fderiv_coarseLogC_sub_fderiv_apply_eq_of_eqOn`); Bałaban's `h` sees on a fine
link only the coarse links whose centres are within `L` (`axialBondFieldC_apply_eq_of_eqOn`, the
axial bond leaves the centre by `topOffset L` along its direction,
`torusDist_torusBlockCenter_axialBondLink_le`).

**Theorem** (`exists_norm_weighted_fderiv_linearizingChange_le`). For every rate `δ ≥ 0` and
`K₁ ≥ 0` there are `b > 0` and `K ≥ 0`, depending on `d`, `L`, `A`, `δ` and `K₁` only, such that on
every torus and for every solution `D` of `D = C(B - h D)`, differentiable on an open set in the
ball of radius `b`, with `‖D(B)‖ ≤ K₁ ‖B‖`:
`‖e^{δ d(c(·), y)} D′(B) X‖ ≤ K ‖B‖ ‖e^{δ d(·, y)} X‖` for every site `y`
(`norm_map_fderiv_linearizingChange_le` with `D′(B) = C′(B′) (1 - h D′(B))`: the Cauchy estimate
`‖C′(B′)‖ ≤ 8 ‖B′‖ / R²` makes the weighted product of `C′(B′)` and `h` at most `1 / 2`). In kernel
form (`exists_uniform_linearizingChange_decay`, with `exists_uniform_linearizingChange`):
`‖D′(B) (δ_l v) (c)‖ ≤ K ‖B‖ e^{-δ d(l, c)} ‖v‖`, `d(l, c)` the distance from the site of the fine
link `l` to the centre of the block of the coarse link `c`. The rate `δ` is arbitrary: the price is
a smaller ball, `D′(B)` being of order `‖B‖`.
-/

@[expose] public section

open Filter Topology Metric

namespace LatticeGauge

/-! ### Local operators in exponentially weighted norms -/

section Local

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-- **Ranges add under composition**: if `T₂` has range `r₂` from the positions `p` to `q` and
`T₁` has range `r₁` from `q` to `o`, then `T₁ ∘ T₂` has range `r₁ + r₂` from `p` to `o`. -/
theorem apply_eq_of_eqOn_comp {κ μ ν F G H : Type*} (T₂ : (κ → F) → (μ → G))
    (T₁ : (μ → G) → (ν → H)) (p : κ → ι → ZMod M) (q : μ → ι → ZMod M) (o : ν → ι → ZMod M)
    {r₁ r₂ : ℝ}
    (hT₂ : ∀ X X' j, (∀ i, torusDist (p i) (q j) ≤ r₂ → X i = X' i) → T₂ X j = T₂ X' j)
    (hT₁ : ∀ X X' k, (∀ j, torusDist (q j) (o k) ≤ r₁ → X j = X' j) → T₁ X k = T₁ X' k)
    (X X' : κ → F) (k : ν) (h : ∀ i, torusDist (p i) (o k) ≤ r₁ + r₂ → X i = X' i) :
    T₁ (T₂ X) k = T₁ (T₂ X') k :=
  hT₁ _ _ k fun j hj ↦ hT₂ X X' j fun i hi ↦ h i (by
    have := torusDist_triangle (p i) (q j) (o k)
    linarith)

/-- **A local operator in exponentially weighted norms**: if every component `j` of `T X` depends
only on the components `i` of `X` with `d(p i, q j) ≤ r`, then for `δ ≥ 0` and every site `y`,
`‖e^{δ d(q ·, y)} T X‖ ≤ ‖T‖ e^{δ r} ‖e^{δ d(p ·, y)} X‖`. -/
theorem norm_weighted_le_of_eqOn {κ μ F G : Type*} [Fintype κ] [Fintype μ]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (κ → F) →L[ℂ] (μ → G)) (p : κ → ι → ZMod M) (q : μ → ι → ZMod M) {r δ : ℝ}
    (hδ : 0 ≤ δ)
    (hT : ∀ X X' j, (∀ i, torusDist (p i) (q j) ≤ r → X i = X' i) → T X j = T X' j)
    (y : ι → ZMod M) (X : κ → F) :
    ‖weighted (rowWeight q δ y) (T X)‖ ≤
      ‖T‖ * Real.exp (δ * r) * ‖weighted (rowWeight p δ y) X‖ := by
  classical
  set W := ‖weighted (rowWeight p δ y) X‖
  have hW : 0 ≤ W := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  set X' : κ → F := fun i ↦ if torusDist (p i) (q j) ≤ r then X i else 0
  have hX' : T X j = T X' j := hT X X' j fun i hi ↦ by simp [X', hi]
  have hX'n : ‖X'‖ ≤ Real.exp (δ * r - δ * torusDist (q j) y) * W := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    simp only [X']
    split_ifs with hi
    · have h := norm_le_exp_neg_mul_of_norm_weighted_le (f := fun i ↦ torusDist (p i) y)
        (v := X) (b := W) le_rfl i
      refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hW)
      have := torusDist_triangle (q j) (p i) y
      rw [torusDist_comm (q j) (p i)] at this
      nlinarith
    · rw [norm_zero]
      positivity
  have hwj : rowWeight q δ y j = Real.exp (δ * torusDist (q j) y) := rfl
  rw [weighted_apply, norm_smul, Real.norm_eq_abs, hwj, abs_of_pos (Real.exp_pos _), hX']
  calc Real.exp (δ * torusDist (q j) y) * ‖T X' j‖
      ≤ Real.exp (δ * torusDist (q j) y) * (‖T‖ * ‖X'‖) := by
        gcongr
        exact (norm_le_pi_norm (T X') j).trans (T.le_opNorm X')
    _ ≤ Real.exp (δ * torusDist (q j) y) *
          (‖T‖ * (Real.exp (δ * r - δ * torusDist (q j) y) * W)) := by gcongr
    _ = ‖T‖ * Real.exp (δ * r) * W := by
        rw [Real.exp_sub]
        field_simp

/-- **Kernels read off from weighted bounds**: if `‖e^{δ d(q ·, y)} T X‖ ≤ K ‖e^{δ d(p ·, y)} X‖`
for every site `y`, then `‖T (δ_i v) (j)‖ ≤ K e^{-δ d(p i, q j)} ‖v‖`. -/
theorem norm_apply_single_le_of_weighted {κ μ F G : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {T : (κ → F) → (μ → G)} {p : κ → ι → ZMod M} {q : μ → ι → ZMod M}
    {δ K : ℝ}
    (hT : ∀ y X, ‖weighted (rowWeight q δ y) (T X)‖ ≤ K * ‖weighted (rowWeight p δ y) X‖)
    (i : κ) (j : μ) (v : F) :
    ‖T (Pi.single i v) j‖ ≤ K * Real.exp (-(δ * torusDist (p i) (q j))) * ‖v‖ := by
  have hv : ‖weighted (rowWeight p δ (p i)) (Pi.single i v)‖ = ‖v‖ := by
    rw [weighted_single, rowWeight_apply_self, one_smul, Pi.norm_single]
  have h := hT (p i) (Pi.single i v)
  rw [hv] at h
  have h' := norm_le_exp_neg_mul_of_norm_weighted_le (f := fun j ↦ torusDist (q j) (p i)) h j
  rw [torusDist_comm] at h'
  linarith

end Local

/-! ### Locality of the remainder of the constraint and of Bałaban's `h` -/

section Locality

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N]

/-- The axial bond of a coarse link is within `L` of the centre of its block. -/
theorem torusDist_torusBlockCenter_axialBondLink_le (c : LatticeLink (ι → ZMod N) ι) :
    torusDist (torusBlockCenter L N c.site) (axialBondLink L N c).site ≤ L := by
  unfold torusDist
  rw [Fintype.sum_eq_single c.dir fun ν hν ↦ by simp [axialBondLink, Pi.single_eq_of_ne hν]]
  have h := natAbs_valMinAbs_le_of_intCast_eq (M := L * N) (k := -topOffset L)
    (a := torusBlockCenter L N c.site c.dir - (axialBondLink L N c).site c.dir)
    (by simp [axialBondLink])
  have ht : (-topOffset L).natAbs ≤ L := by
    have hL := NeZero.pos L
    rw [Int.natAbs_neg, topOffset]
    omega
  exact_mod_cast h.trans ht

/-- **Bałaban's `h` is local**: `(h Y)(l)` sees only the coarse links whose block centres are
within `L` of the site of `l`. -/
theorem axialBondFieldC_apply_eq_of_eqOn {Y Y' : LatticeLink (ι → ZMod N) ι → A}
    (l : LatticeLink (ι → ZMod (L * N)) ι)
    (h : ∀ c : LatticeLink (ι → ZMod N) ι, torusDist (torusBlockCenter L N c.site) l.site ≤ L →
      Y c = Y' c) :
    axialBondFieldC L N Y l = axialBondFieldC L N Y' l := by
  classical
  by_cases hl : IsAxialBond L N l
  · have hd := torusDist_torusBlockCenter_axialBondLink_le (L := L)
      (⟨torusBlockIndex L N l.site, l.dir⟩ : LatticeLink (ι → ZMod N) ι)
    rw [← hl.eq_axialBondLink] at hd
    rw [axialBondFieldC, axialBondFieldC, ite_eq_left hl, ite_eq_left hl, h _ hd]
  · rw [axialBondFieldC, axialBondFieldC, ite_eq_right hl, ite_eq_right hl]

/-- **The derivative of the remainder of the constraint is local**: at a point `W` of
differentiability, `C′(W) X` on the coarse link `c` sees only the links of `X` within
`2 d L + 2 L` of the centre of the block of `c`, `C = Q̃ - Q̃′(0)`. -/
theorem fderiv_coarseLogC_sub_fderiv_apply_eq_of_eqOn
    {W : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hW : DifferentiableAt ℂ (coarseLogC (A := A) (ι := ι) L N) W) (c : LatticeLink (ι → ZMod N) ι)
    {X X' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : ∀ l, torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L →
      X l = X' l) :
    fderiv ℂ (fun Z ↦ coarseLogC L N Z - fderiv ℂ (coarseLogC L N) 0 Z) W X c =
      fderiv ℂ (fun Z ↦ coarseLogC L N Z - fderiv ℂ (coarseLogC L N) 0 Z) W X' c := by
  have h0 : DifferentiableAt ℂ (coarseLogC (A := A) (ι := ι) L N) 0 :=
    analyticAt_coarseLogC_zero.differentiableAt
  have hc (V : LatticeLink (ι → ZMod (L * N)) ι → A)
      (hV : DifferentiableAt ℂ (coarseLogC (A := A) (ι := ι) L N) V) (Z) :
      fderiv ℂ (coarseLogC L N) V Z c = fderiv ℂ (fun Z ↦ coarseLogC L N Z c) V Z := by
    rw [fderiv_apply hV c]
    rfl
  rw [fderiv_fun_sub hW (fderiv ℂ (coarseLogC L N) 0).differentiableAt,
    ContinuousLinearMap.fderiv]
  simp only [sub_apply, Pi.sub_apply]
  rw [hc W hW, hc W hW, hc 0 h0, hc 0 h0,
    fderiv_coarseLogC_apply_apply_eq_of_eqOn c (differentiableAt_pi.1 hW c) h,
    fderiv_coarseLogC_apply_apply_eq_of_eqOn c (differentiableAt_pi.1 h0 c) h]

end Locality

/-! ### Decay of the derivative of the linearising change -/

section Decay

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The derivative of the linearising change decays exponentially, uniformly in the volume**
(T. Bałaban, CMP 109 (1987), §2 after (2.10), at the flat background, one averaging step). For
every rate `δ ≥ 0` and `K₁ ≥ 0` there are `b > 0` and `K ≥ 0`, depending on `d`, `L`, `A`, `δ`
and `K₁` only, such that on every torus, for every `D` differentiable on an open set `s` in the
ball of radius `b` with `D(B) = C(B - h D(B))` and `‖D(B)‖ ≤ K₁ ‖B‖` on `s`
(`C = -i log M(exp (i ·)) - Q`, `h = axialBondFieldC`), every `B ∈ s` and every site `y`:
`‖e^{δ d(c(·), y)} D′(B) X‖ ≤ K ‖B‖ ‖e^{δ d(·, y)} X‖`, the weights at the block centres of the
coarse links (`coarseWeight`) and at the sites of the fine links (`rowWeight`). -/
theorem exists_norm_weighted_fderiv_linearizingChange_le (L : ℕ) [NeZero L] {δ K₁ : ℝ}
    (hδ : 0 ≤ δ) (hK₁ : 0 ≤ K₁) :
    ∃ b K : ℝ, 0 < b ∧ 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N]
      (D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A))
      (s : Set (LatticeLink (ι → ZMod (L * N)) ι → A)), IsOpen s → s ⊆ ball 0 b →
      DifferentiableOn ℂ D s →
      (∀ B ∈ s, D B = coarseLogC L N (B - axialBondFieldC L N (D B)) -
          linearAverageC L N (B - axialBondFieldC L N (D B)) ∧ ‖D B‖ ≤ K₁ * ‖B‖) →
      ∀ B ∈ s, ∀ (y : ι → ZMod (L * N)) (X : LatticeLink (ι → ZMod (L * N)) ι → A),
        ‖weighted (coarseWeight L N δ y) (fderiv ℂ D B X)‖ ≤
          K * ‖B‖ * ‖weighted (rowWeight LatticeLink.site δ y) X‖ := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) with hη
  set R₀ : ℝ := 2 * Fintype.card ι * L + 2 * L with hR₀
  set c₁ : ℝ := 1 + η * K₁ with hc₁
  have hη0 : 0 ≤ η := by positivity
  have hc₁0 : 1 ≤ c₁ := by nlinarith
  set P : ℝ := 8 / R ^ 2 * c₁ * Real.exp (δ * R₀) * (η * Real.exp (δ * L)) with hP
  have hP0 : 0 ≤ P := by positivity
  set b : ℝ := min (R / 4 / c₁) (1 / (2 * P + 1)) with hb
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  refine ⟨b, 2 * (8 / R ^ 2 * c₁ * Real.exp (δ * R₀)), hb0, by positivity,
    fun N _ D s hs hsb hD hfix B hB y X ↦ ?_⟩
  set F := coarseLogC (A := A) (ι := ι) L N with hF
  have hFan : AnalyticOnNhd ℂ F (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ (hball N c).1 Z hZ
  have hFb : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R, ‖F Z‖ ≤ 1 := fun Z hZ ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ (hball N c).2 Z hZ
  set Q := fderiv ℂ F 0 with hQ
  set hh := axialBondFieldCLM (ι := ι) A L N with hhh
  have hfix' : ∀ B ∈ s, D B = (fun Z ↦ F Z - Q Z) (B - hh (D B)) := fun B hB ↦ by
    simp only [hF, hQ, hhh, axialBondFieldCLM_apply, fderiv_coarseLogC_zero_apply]
    exact (hfix B hB).1
  -- the point `B′ = B - h D(B)` is in the quarter ball, `‖B′‖ ≤ c₁ ‖B‖`
  have hBb : ‖B‖ < b := mem_ball_zero_iff.1 (hsb hB)
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
  have hB' : ‖B - hh (D B)‖ ≤ c₁ * ‖B‖ := by
    have hhD : ‖hh (D B)‖ ≤ η * (K₁ * ‖B‖) :=
      (hh.le_opNorm _).trans (mul_le_mul norm_axialBondFieldCLM_le (hfix B hB).2 (norm_nonneg _)
        hη0)
    calc ‖B - hh (D B)‖ ≤ ‖B‖ + ‖hh (D B)‖ := norm_sub_le _ _
      _ ≤ c₁ * ‖B‖ := by rw [hc₁]; nlinarith
  have hB'R : ‖B - hh (D B)‖ ≤ R / 4 := by
    have h₁ : b ≤ R / 4 / c₁ := min_le_left _ _
    have h₂ : c₁ * b ≤ R / 4 := by
      rw [le_div_iff₀ (by linarith)] at h₁
      linarith
    nlinarith
  have hFd : DifferentiableAt ℂ F (B - hh (D B)) :=
    (hFan _ (mem_ball_zero_iff.2 (by linarith))).differentiableAt
  have hCd : DifferentiableAt ℂ (fun Z ↦ F Z - Q Z) (B - hh (D B)) :=
    hFd.sub Q.differentiableAt
  -- the Cauchy estimate `‖C′(B′)‖ ≤ 8 ‖B′‖ / R²`
  have hC'n : ‖fderiv ℂ (fun Z ↦ F Z - Q Z) (B - hh (D B))‖ ≤ 8 / R ^ 2 * (c₁ * ‖B‖) := by
    rw [fderiv_fun_sub hFd Q.differentiableAt, Q.fderiv]
    have h := norm_fderiv_sub_fderiv_le_of_ball_zero hR hFan hFb hB'R
      (by rw [norm_zero]; positivity)
    rw [sub_zero] at h
    calc ‖fderiv ℂ F (B - hh (D B)) - Q‖ ≤ 8 * 1 / R ^ 2 * ‖B - hh (D B)‖ := h
      _ ≤ 8 / R ^ 2 * (c₁ * ‖B‖) := by rw [mul_one]; gcongr
  -- the two local operators in weighted norms
  have hCw := norm_weighted_le_of_eqOn (fderiv ℂ (fun Z ↦ F Z - Q Z) (B - hh (D B)))
    LatticeLink.site (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site) hδ
    (r := R₀) (fun X X' c hX ↦ fderiv_coarseLogC_sub_fderiv_apply_eq_of_eqOn hFd c hX) y
  have hhw := norm_weighted_le_of_eqOn hh
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site) LatticeLink.site hδ
    (r := L) (fun Y Y' l hY ↦ axialBondFieldC_apply_eq_of_eqOn l hY) y
  have hat : 8 / R ^ 2 * (c₁ * ‖B‖) * Real.exp (δ * R₀) * (η * Real.exp (δ * L)) ≤ 1 / 2 := by
    have h₁ : b ≤ 1 / (2 * P + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    have e : 8 / R ^ 2 * (c₁ * ‖B‖) * Real.exp (δ * R₀) * (η * Real.exp (δ * L)) =
        P * ‖B‖ := by rw [hP]; ring
    rw [e]
    nlinarith
  have key := norm_map_fderiv_linearizingChange_le hh hs hD hfix' hB hCd
    (weightedCLM (coarseWeight L N δ y)).toLinearMap.toAddMonoidHom
    (weightedCLM (rowWeight LatticeLink.site δ y)).toLinearMap.toAddMonoidHom
    (a := 8 / R ^ 2 * (c₁ * ‖B‖) * Real.exp (δ * R₀)) (t := η * Real.exp (δ * L))
    (by positivity) (fun z ↦ (hCw z).trans (by gcongr; exact le_rfl))
    (fun w ↦ (hhw w).trans (by gcongr <;> first | exact norm_axialBondFieldCLM_le | exact le_rfl))
    hat X
  refine key.trans (le_of_eq ?_)
  change 2 * (8 / R ^ 2 * (c₁ * ‖B‖) * Real.exp (δ * R₀)) *
    ‖weighted (rowWeight LatticeLink.site δ y) X‖ = _
  ring

variable (A) in
/-- **The linearising change with exponentially decaying derivative, uniformly in the volume**
(T. Bałaban, CMP 109 (1987), §2 after (2.10), at the flat background, one averaging step). For
every rate `δ ≥ 0` there are `b > 0` and `K ≥ 0`, depending on `d`, `L`, `A` and `δ` only, such
that on every torus there is `D`, analytic on the ball of radius `b`, with, for `‖B‖ < b`:
`D(B) = C(B - h D(B))`, `-i log M(exp (i (B - h D(B)))) = Q B`, `‖D(B)‖ ≤ K ‖B‖²`, the weighted
bound `‖e^{δ d(c(·), y)} D′(B) X‖ ≤ K ‖B‖ ‖e^{δ d(·, y)} X‖` for every site `y`, and the kernel
bound `‖D′(B) (δ_l v) (c)‖ ≤ K ‖B‖ e^{-δ d(l, c)} ‖v‖`, `d(l, c)` the distance from the site of
the fine link `l` to the centre of the block of the coarse link `c`
(`exists_uniform_linearizingChange`, `exists_norm_weighted_fderiv_linearizingChange_le`,
`norm_apply_single_le_of_weighted`). -/
theorem exists_uniform_linearizingChange_decay (L : ℕ) [NeZero L] {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ b K : ℝ, 0 < b ∧ 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N],
      ∃ D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A),
        AnalyticOnNhd ℂ D (ball 0 b) ∧
        ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
          D B = coarseLogC L N (B - axialBondFieldC L N (D B)) -
            linearAverageC L N (B - axialBondFieldC L N (D B)) ∧
          coarseLogC L N (B - axialBondFieldC L N (D B)) = linearAverageC L N B ∧
          ‖D B‖ ≤ K * ‖B‖ ^ 2 ∧
          (∀ (y : ι → ZMod (L * N)) (X : LatticeLink (ι → ZMod (L * N)) ι → A),
            ‖weighted (coarseWeight L N δ y) (fderiv ℂ D B X)‖ ≤
              K * ‖B‖ * ‖weighted (rowWeight LatticeLink.site δ y) X‖) ∧
          ∀ (l : LatticeLink (ι → ZMod (L * N)) ι) (c : LatticeLink (ι → ZMod N) ι) (v : A),
            ‖fderiv ℂ D B (Pi.single l v) c‖ ≤
              K * ‖B‖ * Real.exp (-(δ * torusDist l.site (torusBlockCenter L N c.site))) *
                ‖v‖ := by
  obtain ⟨b₀, K₀, hb₀, hK₀, hmain⟩ := exists_uniform_linearizingChange (ι := ι) A L
  obtain ⟨b₁, K₂, hb₁, hK₂, hdec⟩ := exists_norm_weighted_fderiv_linearizingChange_le (ι := ι) A L
    hδ (K₁ := 2 * K₀ * b₀) (by positivity)
  set b := min b₀ b₁ with hb
  have hbb₀ : b ≤ b₀ := min_le_left _ _
  refine ⟨b, max (2 * K₀) K₂, lt_min hb₀ hb₁, le_max_of_le_right hK₂, fun N _ ↦ ?_⟩
  obtain ⟨D, hDan, hD⟩ := hmain N
  have hsub : ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b ⊆ ball 0 b₀ :=
    ball_subset_ball hbb₀
  have hD₁ : ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
      D B = coarseLogC L N (B - axialBondFieldC L N (D B)) -
        linearAverageC L N (B - axialBondFieldC L N (D B)) ∧ ‖D B‖ ≤ 2 * K₀ * b₀ * ‖B‖ :=
    fun B hB ↦ by
      obtain ⟨h₁, -, h₃, -⟩ := hD B (hsub hB)
      refine ⟨h₁, h₃.trans ?_⟩
      have hB₀ : ‖B‖ ≤ b₀ := (mem_ball_zero_iff.1 (hsub hB)).le
      have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
      nlinarith [mul_le_mul_of_nonneg_left hB₀ (by positivity : 0 ≤ 2 * K₀ * ‖B‖)]
  have hw := hdec N D (ball 0 b) isOpen_ball (ball_subset_ball (min_le_right _ _))
    ((hDan.mono hsub).differentiableOn) hD₁
  refine ⟨D, hDan.mono hsub, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := hD B (hsub hB)
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
  have hwB : ∀ (y : ι → ZMod (L * N)) (X : LatticeLink (ι → ZMod (L * N)) ι → A),
      ‖weighted (coarseWeight L N δ y) (fderiv ℂ D B X)‖ ≤
        max (2 * K₀) K₂ * ‖B‖ * ‖weighted (rowWeight LatticeLink.site δ y) X‖ := fun y X ↦
    (hw B hB y X).trans (by gcongr; exact le_max_right _ _)
  refine ⟨h₁, h₂, h₃.trans (by gcongr; exact le_max_left _ _), hwB, fun l c v ↦ ?_⟩
  exact norm_apply_single_le_of_weighted (T := fderiv ℂ D B) (p := LatticeLink.site)
    (q := fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site) hwB l c v

end Decay

end LatticeGauge
