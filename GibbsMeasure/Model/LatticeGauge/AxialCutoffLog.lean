/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexPlaquetteStep
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRemainder
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.TorusCutoff
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# The axial gauge of a background with small plaquettes, as a field of the curl-aware ball

T. Bałaban, CMP 98 (1985), 17, proof of Proposition 1 (the axial gauge `V₀ = V^{v₀}` from a site,
`|V₀(x, x + e_μ) - 1| < (|x₁ - y₁| + ⋯) α₀`, before (46)); CMP 99 (1985), 389, (1.7)–(1.8):
a unitary background whose plaquettes near `y` are within `δ` of `1` is, on the `ℓ¹` ball of
radius `R` about `y` and after the axial gauge from `y` (`baseAxial`), the exponential `exp (i Z₀)`
of a **global** Hermitian field `Z₀` whose links are at most `(π / 2) R₁ δ` and whose flat curls
are at most `δ + 12 ((π / 2) R₁ δ)² + (2 / R) (π / 2) R₁ δ`, `R₁ = d · 3 R + 1`.

The field is the argument of the axial gauge on the ball of radius `R₁`, cut off by the torus
cut-off `torusCutoff R (2 R) y` (`1` within `R + 1` of `y`, slope `≤ 1 / R`, `0` beyond
`d (3 R - 1)`): the flat curl of the cut-off field is the cut-off of the curl (`δ` and the BCH
square, `norm_curlC_le_of_eq_exp`) plus two first differences of the cut-off times links, and the
links of the axial gauge grow only linearly in the distance (`norm_baseAxial_sub_one_le_of_le`).
At fine spacing `η` with `δ ≤ ε η²` and `R₁ η` bounded this is a field of the curl-aware ball
`torusCurlScaling` of radius `O(ε)`: the background class of the uniform chart
(`exists_towerNewCoordC_curlBall`) reached by a local gauge.

* `axialCutoffLog` (data), `fieldStar_axialCutoffLog` (Hermitian).
* `unitaryField_axialCutoffLog_of_le`: `exp (i Z₀) = U^{v_y}` on the links within `R` of `y`.
* `norm_axialCutoffLog_le`, `norm_curlC_axialCutoffLog_le`: the link and curl bounds.
* `norm_ofFun_axialCutoffLog_le`: at fine spacing `η ≤ 1`, plaquettes within `ε η²` of `1` and
  `R₁ η ≤ Λ`, the field lies in the curl-aware ball (`torusCurlScaling`) of radius
  `ε ((π / 2) Λ + 1 + π (3 d + 1) + 3 π² Λ² ε)` (constants ours).
-/

@[expose] public section

open Complex
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

/-- **The cut-off axial logarithm** of `U` about `y` at radius `R`: on a link at `x`,
`χ(x) arg (U^{v_y}(l))`, `U^{v_y} = baseAxial U y` the axial gauge from `y`,
`χ = torusCutoff R (2 R) y`, the argument taken on the links based within `R₁ = d · 3 R + 1` of
`y` (`0` elsewhere). -/
noncomputable def axialCutoffLog (U : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M)
    (R : ℕ) : LatticeLink (ι → ZMod M) ι → A := fun l ↦
  torusCutoff R (2 * R) y l.site •
    if torusDist l.site y ≤ ((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) then
      (Unitary.argSelfAdjoint (baseAxial U y l) : A) else 0

omit [NeZero M] in
theorem axialCutoffLog_apply (U : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M)
    (R : ℕ) (l : LatticeLink (ι → ZMod M) ι) :
    axialCutoffLog U y R l = torusCutoff R (2 * R) y l.site •
      if torusDist l.site y ≤ ((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) then
        (Unitary.argSelfAdjoint (baseAxial U y l) : A) else 0 :=
  rfl

omit [NeZero M] in
/-- **The cut-off axial logarithm is Hermitian.** -/
theorem fieldStar_axialCutoffLog (U : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M)
    (R : ℕ) : fieldStar (axialCutoffLog U y R) = axialCutoffLog U y R := by
  funext l
  rw [fieldStar_apply, axialCutoffLog_apply, star_smul, star_trivial]
  split_ifs
  · rw [selfAdjoint.mem_iff.1 (Unitary.argSelfAdjoint (baseAxial U y l)).2]
  · rw [star_zero]

/-- **On the ball of radius `R` the cut-off axial logarithm exponentiates to the axial gauge**
`baseAxial U y` (where its links are within `2` of `1`). -/
theorem unitaryField_axialCutoffLog_of_le (U : LatticeLink (ι → ZMod M) ι → unitary A)
    (y : ι → ZMod M) {R : ℕ} (hR : 1 ≤ R) {l : LatticeLink (ι → ZMod M) ι}
    (hl : torusDist l.site y ≤ R) (hu : ‖((baseAxial U y l : unitary A) : A) - 1‖ < 2) :
    unitaryField (axialCutoffLog U y R) (fieldStar_axialCutoffLog U y R) l = baseAxial U y l := by
  have hχ : torusCutoff R (2 * R) y l.site = 1 := by
    refine torusCutoff_eq_one (by omega) ?_
    rw [torusDist_comm]
    have h1 : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    push_cast
    linarith
  have hin : torusDist l.site y ≤ ((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) := by
    refine hl.trans ?_
    have h0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨l.dir⟩
    have hd : R ≤ Fintype.card ι * (3 * R) + 1 := by nlinarith
    exact_mod_cast hd
  have hval : (⟨axialCutoffLog U y R l, congrFun (fieldStar_axialCutoffLog U y R) l⟩ :
      selfAdjoint A) = Unitary.argSelfAdjoint (baseAxial U y l) := by
    apply Subtype.ext
    change axialCutoffLog U y R l = (Unitary.argSelfAdjoint (baseAxial U y l) : A)
    rw [axialCutoffLog_apply, hχ, one_smul, ite_eq_left hin]
  change selfAdjoint.expUnitary ⟨axialCutoffLog U y R l, _⟩ = _
  rw [hval]
  exact expUnitary_argSelfAdjoint hu

/-- **The links of the axial gauge on the ball of radius `R₁`**: if the plaquettes within `R₁ + 1`
of `y` are within `δ` of `1` and the torus has side `M ≥ 2 (R₁ + 1)`, the arguments of the links
of `baseAxial U y` based within `R₁` of `y` are at most `(π / 2) R₁ δ`
(`norm_baseAxial_sub_one_le_of_le`, `Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one`). -/
theorem norm_argSelfAdjoint_baseAxial_le {U : LatticeLink (ι → ZMod M) ι → unitary A}
    {δ : ℝ} (hδ : 0 ≤ δ) (y : ι → ZMod M) {R₁ : ℕ} (hM : 2 * (R₁ + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ R₁ + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    {l : LatticeLink (ι → ZMod M) ι} (hl : torusDist l.site y ≤ R₁) :
    ‖((baseAxial U y l : unitary A) : A) - 1‖ ≤ R₁ * δ ∧
      ‖(Unitary.argSelfAdjoint (baseAxial U y l) : A)‖ ≤ π / 2 * (R₁ * δ) := by
  have h := norm_baseAxial_sub_one_le_of_le hδ y hM hp l hl
  exact ⟨h, (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
    (mul_le_mul_of_nonneg_left h (by positivity))⟩

/-- **The links of the cut-off axial logarithm** are at most `(π / 2) R₁ δ`, `R₁ = d · 3 R + 1`,
if the plaquettes within `R₁ + 1` of `y` are within `δ` of `1` and `M ≥ 2 (R₁ + 1)`. -/
theorem norm_axialCutoffLog_le {U : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ}
    (hδ : 0 ≤ δ) (y : ι → ZMod M) {R : ℕ} (hR : 1 ≤ R)
    (hM : 2 * ((Fintype.card ι * (3 * R) + 1 : ℕ) + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι,
      torusDist p.site y ≤ ((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (l : LatticeLink (ι → ZMod M) ι) :
    ‖axialCutoffLog U y R l‖ ≤ π / 2 * (((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) * δ) := by
  have hs : 0 ≤ π / 2 * (((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) * δ) := by positivity
  have hχ0 := torusCutoff_nonneg R (2 * R) y l.site
  have hχ1 := torusCutoff_le_one (by omega : 0 < R) (2 * R) y l.site
  rw [axialCutoffLog_apply, norm_smul, Real.norm_of_nonneg hχ0]
  refine (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans ?_
  split_ifs with hl
  · exact (norm_argSelfAdjoint_baseAxial_le hδ y hM hp hl).2
  · rw [norm_zero]; exact hs

/-- **The flat curls of the cut-off axial logarithm** (CMP 98 (49) with the cut-off): under the
hypotheses of `norm_axialCutoffLog_le` and `4 s ≤ 1`, `s = (π / 2) R₁ δ`, every flat curl is at
most `δ + (3 / 4) (4 s)² + (2 / R) s`. On a plaquette at `x` the curl is `χ(x)` times the curl of
the argument field (`norm_curlC_le_of_eq_exp`; the plaquettes of the axial gauge are those of `U`
conjugated, `norm_plaquetteHolonomy_gaugeTransform_sub_one`) plus the first differences of `χ` at
`x + e_μ`, `x + e_ν` (`abs_torusCutoff_add_single_sub_le`) times two links. -/
theorem norm_curlC_axialCutoffLog_le {U : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ}
    (hδ : 0 ≤ δ) (y : ι → ZMod M) {R : ℕ} (hR : 1 ≤ R)
    (hM : 2 * ((Fintype.card ι * (3 * R) + 1 : ℕ) + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι,
      torusDist p.site y ≤ ((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hs : 4 * (π / 2 * (((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) * δ)) ≤ 1)
    (p : LatticePlaquette (ι → ZMod M) ι) :
    ‖curlC (Pi.single · 1) (axialCutoffLog U y R) p‖ ≤
      δ + 3 / 4 * (4 * (π / 2 * (((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) * δ))) ^ 2 +
        2 / R * (π / 2 * (((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) * δ)) := by
  set R₁ : ℕ := Fintype.card ι * (3 * R) + 1 with hR₁
  set s : ℝ := π / 2 * ((R₁ : ℝ) * δ) with hs_def
  set χ : (ι → ZMod M) → ℝ := fun x ↦ torusCutoff R (2 * R) y x with hχ_def
  set Zc : LatticeLink (ι → ZMod M) ι → A := fun l ↦
    if torusDist l.site y ≤ (R₁ : ℝ) then (Unitary.argSelfAdjoint (baseAxial U y l) : A) else 0
    with hZc
  have hZ (l : LatticeLink (ι → ZMod M) ι) : axialCutoffLog U y R l = χ l.site • Zc l := rfl
  have hs0 : 0 ≤ s := by positivity
  have hZc_le (l : LatticeLink (ι → ZMod M) ι) : ‖Zc l‖ ≤ s := by
    change ‖if torusDist l.site y ≤ (R₁ : ℝ) then
      (Unitary.argSelfAdjoint (baseAxial U y l) : A) else 0‖ ≤ s
    split_ifs with hl
    · exact (norm_argSelfAdjoint_baseAxial_le hδ y hM hp hl).2
    · rw [norm_zero]; exact hs0
  have hdiff (x : ι → ZMod M) (κ : ι) : |χ (x + Pi.single κ 1) - χ x| ≤ 1 / R := by
    rw [one_div]
    exact abs_torusCutoff_add_single_sub_le (by omega) _ y x κ
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hdec : curlC (Pi.single · 1) (axialCutoffLog U y R) ⟨x, μ, ν, hμν⟩ =
      χ x • curlC (Pi.single · 1) Zc ⟨x, μ, ν, hμν⟩ +
        ((χ (x + Pi.single μ 1) - χ x) • Zc ⟨x + Pi.single μ 1, ν⟩ -
          (χ (x + Pi.single ν 1) - χ x) • Zc ⟨x + Pi.single ν 1, μ⟩) := by
    simp only [curlC_eq_sub, hZ]
    module
  rw [hdec]
  have h2 : ‖(χ (x + Pi.single μ 1) - χ x) • Zc ⟨x + Pi.single μ 1, ν⟩ -
      (χ (x + Pi.single ν 1) - χ x) • Zc ⟨x + Pi.single ν 1, μ⟩‖ ≤ 2 / R * s := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have a1 := mul_le_mul (hdiff x μ) (hZc_le ⟨x + Pi.single μ 1, ν⟩) (norm_nonneg _)
      (by positivity)
    have a2 := mul_le_mul (hdiff x ν) (hZc_le ⟨x + Pi.single ν 1, μ⟩) (norm_nonneg _)
      (by positivity)
    have e2 : 2 / (R : ℝ) * s = 1 / R * s + 1 / R * s := by ring
    linarith
  have h1 : ‖χ x • curlC (Pi.single · 1) Zc ⟨x, μ, ν, hμν⟩‖ ≤ δ + 3 / 4 * (4 * s) ^ 2 := by
    by_cases hχx : χ x = 0
    · rw [hχx, zero_smul, norm_zero]; positivity
    · have hdist : torusDist x y ≤ ((Fintype.card ι * (3 * R) : ℕ) : ℝ) := by
        have h := torusDist_le_of_torusCutoff_ne_zero hχx
        rw [torusDist_comm]
        refine h.trans ?_
        have hn : Fintype.card ι * (2 * R + (R - 1)) ≤ Fintype.card ι * (3 * R) :=
          Nat.mul_le_mul_left _ (by omega)
        exact_mod_cast hn
      have hlinks : ∀ l ∈ pathLinks (Pi.single · 1) x (plaquetteWord ⟨x, μ, ν, hμν⟩),
          torusDist l.site y ≤ (R₁ : ℝ) := by
        intro l hl
        rcases site_mem_of_mem_pathLinks_plaquetteWord (p := ⟨x, μ, ν, hμν⟩) hl with h | ⟨κ, h⟩
        · have h' : l.site = x := h.symm
          rw [h', hR₁]
          push_cast at hdist ⊢
          linarith
        · have h' : l.site = x + Pi.single κ 1 := by
            have h'' : x = l.site - Pi.single κ 1 := h
            rw [h'']; abel
          rw [h', hR₁]
          have t := torusDist_triangle (x + Pi.single κ 1) x y
          have t1 := torusDist_le_one_of_mem_plaquette x κ
          push_cast at hdist ⊢
          linarith
      have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
      have hV : ∀ l ∈ pathLinks (Pi.single · 1) (⟨x, μ, ν, hμν⟩ : LatticePlaquette _ ι).site
          (plaquetteWord ⟨x, μ, ν, hμν⟩),
          ((baseAxial U y l : unitary A) : A) = NormedSpace.exp (I • Zc l) ∧ ‖Zc l‖ ≤ s := by
        intro l hl
        have hl' := hlinks l hl
        refine ⟨?_, hZc_le l⟩
        have hb := (norm_argSelfAdjoint_baseAxial_le hδ y hM hp hl').1
        have hu : ‖((baseAxial U y l : unitary A) : A) - 1‖ < 2 := by
          refine hb.trans_lt ?_
          have : (R₁ : ℝ) * δ ≤ 1 / 2 := by nlinarith
          linarith
        have hZl : Zc l = (Unitary.argSelfAdjoint (baseAxial U y l) : A) := by
          change (if torusDist l.site y ≤ (R₁ : ℝ) then
            (Unitary.argSelfAdjoint (baseAxial U y l) : A) else 0) = _
          rw [ite_eq_left hl']
        rw [hZl, ← selfAdjoint.expUnitary_coe, expUnitary_argSelfAdjoint hu]
      have hc := norm_curlC_le_of_eq_exp (Pi.single · 1) (baseAxial U y) Zc ⟨x, μ, ν, hμν⟩ hV
        (by rw [hs_def]; exact hs)
      have hq : ‖((plaquetteHolonomy (Pi.single · 1) (baseAxial U y) ⟨x, μ, ν, hμν⟩ :
          unitary A) : A) - 1‖ ≤ δ := by
        rw [baseAxial, norm_plaquetteHolonomy_gaugeTransform_sub_one]
        refine hp _ ?_
        change torusDist x y ≤ ((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) + 1
        push_cast at hdist ⊢
        linarith
      rw [norm_smul, Real.norm_of_nonneg (torusCutoff_nonneg R (2 * R) y x)]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (torusCutoff_le_one (by omega) (2 * R) y x)).trans ?_
      linarith
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **The axial gauge of a background with small plaquettes is a field of the curl-aware ball**
(the background class of `exists_towerNewCoordC_curlBall`, reached by the local axial gauge from
`y`): at fine spacing `0 < η ≤ 1`, if the plaquettes within `R₁ + 1` of `y` are within `ε η²` of
`1` (CMP 99a (1.8) at the finest level), `R₁ η ≤ Λ` (`R₁ = d · 3 R + 1`), `M ≥ 2 (R₁ + 1)` and
`2 π Λ ε ≤ 1`, the cut-off axial logarithm has curl-aware norm at most
`ε ((π / 2) Λ + 1 + π (3 d + 1) + 3 π² Λ² ε)` (constants ours). -/
theorem norm_ofFun_axialCutoffLog_le {U : LatticeLink (ι → ZMod M) ι → unitary A}
    {ε η Λ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 ≤ ε) (y : ι → ZMod M) {R : ℕ} (hR : 1 ≤ R)
    (hM : 2 * ((Fintype.card ι * (3 * R) + 1 : ℕ) + 1) ≤ M)
    (hΛ : ((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) * η ≤ Λ) (hsmall : 2 * π * Λ * ε ≤ 1)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι,
      torusDist p.site y ≤ ((Fintype.card ι * (3 * R) + 1 : ℕ) : ℝ) + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε * η ^ 2) :
    ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A M η hη) (axialCutoffLog U y R)‖ ≤
      ε * (π / 2 * Λ + 1 + π * (3 * Fintype.card ι + 1) + 3 * π ^ 2 * Λ ^ 2 * ε) := by
  set R₁ : ℕ := Fintype.card ι * (3 * R) + 1 with hR₁
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have hδ : 0 ≤ ε * η ^ 2 := by positivity
  have hpi : 0 < π := Real.pi_pos
  set r : ℝ := ε * (π / 2 * Λ + 1 + π * (3 * d + 1) + 3 * π ^ 2 * Λ ^ 2 * ε) with hr
  have hr0 : 0 ≤ r := by positivity
  -- `R₁ η² ε ≤ Λ η ε` and `R₁ ≤ (3 d + 1) R`
  have hR₁η : (R₁ : ℝ) * (ε * η ^ 2) ≤ Λ * ε * η := by
    have := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ ε * η by positivity)
    nlinarith
  have hR₁R : (R₁ : ℝ) ≤ (3 * d + 1) * R := by
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    rw [hR₁, hd]
    push_cast
    nlinarith
  have hs : 4 * (π / 2 * ((R₁ : ℝ) * (ε * η ^ 2))) ≤ 1 := by
    have h1 : Λ * ε * η ≤ Λ * ε := mul_le_of_le_one_right (by positivity) hη1
    nlinarith
  rw [CurlNorm.norm_le_iff hr0]
  refine ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · rw [ScaledSup.toFun_ofFun]
    refine (norm_axialCutoffLog_le hδ y hR hM hp l).trans ?_
    change π / 2 * ((R₁ : ℝ) * (ε * η ^ 2)) ≤ r * η
    have h1 : π / 2 * ((R₁ : ℝ) * (ε * η ^ 2)) ≤ π / 2 * (Λ * ε * η) :=
      mul_le_mul_of_nonneg_left hR₁η (by positivity)
    have h2 : 0 ≤ ε * (1 + π * (3 * d + 1) + 3 * π ^ 2 * Λ ^ 2 * ε) * η := by positivity
    have e : r * η = π / 2 * (Λ * ε * η) +
        ε * (1 + π * (3 * d + 1) + 3 * π ^ 2 * Λ ^ 2 * ε) * η := by rw [hr]; ring
    linarith
  · rw [ScaledSup.toFun_ofFun]
    refine (norm_curlC_axialCutoffLog_le hδ y hR hM hp hs p).trans ?_
    change ε * η ^ 2 + 3 / 4 * (4 * (π / 2 * ((R₁ : ℝ) * (ε * η ^ 2)))) ^ 2 +
      2 / R * (π / 2 * ((R₁ : ℝ) * (ε * η ^ 2))) ≤ r * η ^ 2
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    -- the square term
    have hq0 : 0 ≤ (R₁ : ℝ) * η := by positivity
    have hq : ((R₁ : ℝ) * η) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hq0 hΛ 2
    have e1 : 3 / 4 * (4 * (π / 2 * ((R₁ : ℝ) * (ε * η ^ 2)))) ^ 2 =
        3 * π ^ 2 * ε ^ 2 * η ^ 2 * ((R₁ : ℝ) * η) ^ 2 := by ring
    have t1 : 3 * π ^ 2 * ε ^ 2 * η ^ 2 * ((R₁ : ℝ) * η) ^ 2 ≤
        3 * π ^ 2 * ε ^ 2 * η ^ 2 * Λ ^ 2 :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    -- the cut-off term
    have e2 : 2 / (R : ℝ) * (π / 2 * ((R₁ : ℝ) * (ε * η ^ 2))) =
        π * ε * η ^ 2 * ((R₁ : ℝ) / R) := by field_simp
    have hdiv : (R₁ : ℝ) / R ≤ 3 * d + 1 := by
      rw [div_le_iff₀ hR0]; exact hR₁R
    have t2 : π * ε * η ^ 2 * ((R₁ : ℝ) / R) ≤ π * ε * η ^ 2 * (3 * d + 1) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    have h3 : 0 ≤ ε * (π / 2 * Λ) * η ^ 2 := by positivity
    have e : r * η ^ 2 = ε * η ^ 2 + π * ε * η ^ 2 * (3 * d + 1) +
        3 * π ^ 2 * ε ^ 2 * η ^ 2 * Λ ^ 2 + ε * (π / 2 * Λ) * η ^ 2 := by rw [hr]; ring
    linarith

end LatticeGauge
