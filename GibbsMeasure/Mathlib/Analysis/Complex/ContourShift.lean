/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Imaginary contour shifts of entire functions

Let `f : ℂ → E` be entire and bounded on the horizontal strip between `ℝ` and `ℝ + i c` by an
integrable function of the real part: `‖f (x + i y)‖ ≤ g x` for `y` between `0` and `c`. Then
`∫ f (x + i c) dx = ∫ f (x) dx` (`Complex.integral_add_mul_I_eq`). No decay of `g` is assumed.
This is the rotation `w ↦ -i w` of the vertical shift under an integrable majorant,
`Complex.integral_add_mul_I_eq_of_norm_le` (`CauchyIntegral.lean`), which needs only continuity on
the closed strip and holomorphy in the open strip off a countable set.

On `ι → ℂ`, `ι` finite, the same holds coordinatewise for an entire `F` with an integrable bound
`G` on the product of the strips (`Complex.integral_add_I_smul_eq`):
`∫ F (ξ + i δ) dξ = ∫ F (ξ) dξ` when `‖F (ξ + i y)‖ ≤ G ξ` for all `y` with `yᵢ` between `0`
and `δᵢ`. The coordinates are shifted one at a time (`Complex.integral_add_single_mul_I_eq`),
with Fubini along the shifted coordinate.

This is the contour justification of [LP1, eq:diag-contour-identity] for one flux representative,
with the strip majorant [LP1, eq:diag-contour-strip] ([M] Prop 12.5); the sum over the flux
representatives is taken afterwards (`AbelianGauge.integral_eq_integral_shift`).

The one-variable shift had its own rectangle argument here, along a sequence `T → ∞` with
`g (T) + g (-T) → 0` (`MeasureTheory.Integrable.exists_seq_tendsto`); both are replaced by the
general vertical shift ported from or4nge19/DeSitterObservers `3e2b731`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology intervalIntegral

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Contour shift** for an entire function bounded on a horizontal strip by an integrable
function of the real part: `∫ f (x + i c) dx = ∫ f x dx`. In the variable `w = i z` the two lines
are vertical, and **`Complex.integral_add_mul_I_eq_of_norm_le`** moves one onto the other. -/
theorem integral_add_mul_I_eq {f : ℂ → E} (hf : Differentiable ℂ f) (c : ℝ) {g : ℝ → ℝ}
    (hg : Integrable g) (hb : ∀ x : ℝ, ∀ y ∈ uIcc 0 c, ‖f (x + y * I)‖ ≤ g x) :
    ∫ x : ℝ, f (x + c * I) = ∫ x : ℝ, f x := by
  set h : ℂ → E := fun w ↦ f (-I * w)
  have hh : Differentiable ℂ h := hf.comp (differentiable_id.const_mul _)
  have hrot (σ t : ℝ) : h (σ + t * I) = f (t + (-σ : ℝ) * I) := by
    simp only [h]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have key {a b : ℝ} (hab : a ≤ b) (hs : ∀ σ ∈ Icc a b, -σ ∈ uIcc 0 c) :
      ∫ t : ℝ, h (a + t * I) = ∫ t : ℝ, h (b + t * I) :=
    integral_add_mul_I_eq_of_norm_le hab countable_empty hh.continuous.continuousOn
      (fun z _ ↦ hh z) hg fun σ hσ t ↦ by
        rw [hrot]
        exact hb t _ (hs σ hσ)
  have h0 : ∫ x : ℝ, f x = ∫ t : ℝ, h ((0 : ℝ) + t * I) := by
    simp_rw [hrot, neg_zero, ofReal_zero, zero_mul, add_zero]
  have hc : ∫ x : ℝ, f (x + c * I) = ∫ t : ℝ, h ((-c : ℝ) + t * I) := by
    simp_rw [hrot, neg_neg]
  rw [h0, hc]
  rcases le_total 0 c with hc0 | hc0
  · refine key (neg_nonpos.2 hc0) fun σ hσ ↦ ?_
    rw [uIcc_of_le hc0]
    exact ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  · refine (key (neg_nonneg.2 hc0) fun σ hσ ↦ ?_).symm
    rw [uIcc_of_ge hc0]
    exact ⟨by linarith [hσ.2], by linarith [hσ.1]⟩

/-! ### Several variables -/

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inserting the coordinate `j`: `(x, ξ') ↦ ξ` with `ξ j = x` and `ξ i = ξ' i` for `i ≠ j`. -/
noncomputable def insertCoord (j : ι) : ℝ × ({i // ¬i = j} → ℝ) ≃ᵐ (ι → ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique {i // i = j} ℝ).symm
    (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = j)).symm

omit [Fintype ι] in
theorem insertCoord_apply (j : ι) (p : ℝ × ({i // ¬i = j} → ℝ)) (i : ι) :
    insertCoord j p i = if h : i = j then p.1 else p.2 ⟨i, h⟩ := by
  simp only [insertCoord, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
    Prod.map_fst, Prod.map_snd]
  split_ifs <;> rfl

theorem measurePreserving_insertCoord (j : ι) :
    MeasurePreserving (insertCoord j) (volume.prod volume) volume := by
  refine MeasurePreserving.trans ?_
    (volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = j)).symm
  have h := (volume_preserving_funUnique {i // i = j} ℝ).symm.prod
    (MeasurePreserving.id (volume : Measure ({i // ¬i = j} → ℝ)))
  refine ⟨(MeasurableEquiv.prodCongr _ _).measurable, ?_⟩
  convert h.map_eq using 2
  · rfl
  · convert Measure.volume_eq_prod ({i // i = j} → ℝ) ({i // ¬i = j} → ℝ)

/-- **Contour shift in one coordinate**: for an entire `H` on `ι → ℂ` with an integrable bound `G`
on the strip `ξ + i y eⱼ`, `y` between `0` and `c`, `∫ H (ξ + i c eⱼ) dξ = ∫ H ξ dξ`. -/
theorem integral_add_single_mul_I_eq {H : (ι → ℂ) → E} (hH : Differentiable ℂ H) (j : ι)
    (c : ℝ) {G : (ι → ℝ) → ℝ} (hG : Integrable G)
    (hb : ∀ ξ : ι → ℝ, ∀ y ∈ uIcc 0 c,
      ‖H (fun i ↦ (ξ i : ℂ) + ((Pi.single j y : ι → ℝ) i) * I)‖ ≤ G ξ) :
    ∫ ξ : ι → ℝ, H (fun i ↦ (ξ i : ℂ) + ((Pi.single j c : ι → ℝ) i) * I) =
      ∫ ξ : ι → ℝ, H (fun i ↦ (ξ i : ℂ)) := by
  have he := measurePreserving_insertCoord (ι := ι) j
  set e := insertCoord (ι := ι) j
  -- the integrands
  set Φ : ℝ → (ι → ℝ) → E := fun y ξ ↦ H (fun i ↦ (ξ i : ℂ) + ((Pi.single j y : ι → ℝ) i) * I)
  have hΦ0 : ∀ ξ : ι → ℝ, Φ 0 ξ = H (fun i ↦ (ξ i : ℂ)) := fun ξ ↦ by simp [Φ]
  have hcont : ∀ y, Continuous (Φ y) := fun y ↦ hH.continuous.comp (by fun_prop)
  have hint : ∀ y ∈ uIcc 0 c, Integrable (Φ y) := fun y hy ↦
    hG.mono' (hcont y).aestronglyMeasurable (ae_of_all _ fun ξ ↦ hb ξ y hy)
  -- the fibre over `ξ'`
  set f : ({i // ¬i = j} → ℝ) → ℂ → E := fun ξ' z ↦
    H (fun i ↦ if h : i = j then z else (ξ' ⟨i, h⟩ : ℂ))
  have hfib : ∀ y (p : ℝ × ({i // ¬i = j} → ℝ)), Φ y (e p) = f p.2 (p.1 + y * I) := by
    intro y p
    simp only [Φ, f, e]
    congr 1
    ext i
    rw [insertCoord_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have hGe : Integrable (G ∘ e) (volume.prod volume) := he.integrable_comp_emb
    e.measurableEmbedding |>.2 hG
  have hfib_int := hGe.prod_left_ae
  -- Fubini on both sides
  have hside : ∀ y ∈ uIcc 0 c, ∫ ξ, Φ y ξ = ∫ ξ', ∫ x : ℝ, f ξ' (x + y * I) := by
    intro y hy
    rw [← he.integral_comp e.measurableEmbedding, integral_prod_symm (fun p ↦ Φ y (e p))
      ((he.integrable_comp_emb e.measurableEmbedding).2 (hint y hy))]
    simp only [hfib]
  rw [show (∫ ξ : ι → ℝ, H (fun i ↦ (ξ i : ℂ))) = ∫ ξ, Φ 0 ξ by simp_rw [hΦ0]]
  change ∫ ξ, Φ c ξ = _
  rw [hside c right_mem_uIcc, hside 0 left_mem_uIcc]
  refine integral_congr_ae ?_
  filter_upwards [hfib_int] with ξ' hξ'
  have hd : Differentiable ℂ (f ξ') := hH.comp (by
    refine differentiable_pi.2 fun i ↦ ?_
    by_cases h : i = j
    · simp only [h, dite_true]
      exact differentiable_id
    · simp only [h, dite_false]
      exact differentiable_const _)
  simp only [ofReal_zero, zero_mul, add_zero]
  refine integral_add_mul_I_eq hd c hξ' fun x y hy ↦ ?_
  have h := hb (e (x, ξ')) y hy
  rwa [show (fun i ↦ ((e (x, ξ') i : ℝ) : ℂ) + ((Pi.single j y : ι → ℝ) i) * I) =
    fun i ↦ if h : i = j then (x : ℂ) + y * I else (ξ' ⟨i, h⟩ : ℂ) from
      (congrArg (fun F ↦ F) (by
        ext i
        rw [insertCoord_apply]
        by_cases h : i = j
        · subst h
          simp
        · simp [h]))] at h

omit [DecidableEq ι] in
/-- **Contour shift in several variables**: for an entire `H` on `ι → ℂ` and an integrable `G`
bounding `‖H (ξ + i y)‖` whenever each `yᵢ` lies between `0` and `δᵢ`,
`∫ H (ξ + i δ) dξ = ∫ H ξ dξ`. -/
theorem integral_add_I_smul_eq {H : (ι → ℂ) → E} (hH : Differentiable ℂ H) (δ : ι → ℝ)
    {G : (ι → ℝ) → ℝ} (hG : Integrable G)
    (hb : ∀ ξ y : ι → ℝ, (∀ i, y i ∈ uIcc 0 (δ i)) →
      ‖H (fun i ↦ (ξ i : ℂ) + (y i : ℂ) * I)‖ ≤ G ξ) :
    ∫ ξ : ι → ℝ, H (fun i ↦ (ξ i : ℂ) + (δ i : ℂ) * I) = ∫ ξ : ι → ℝ, H (fun i ↦ (ξ i : ℂ)) := by
  classical
  set δs : Finset ι → ι → ℝ := fun s i ↦ if i ∈ s then δ i else 0
  have hδs : ∀ s i, δs s i ∈ uIcc 0 (δ i) := by
    intro s i
    simp only [δs]
    split_ifs
    · exact right_mem_uIcc
    · exact left_mem_uIcc
  have key : ∀ s : Finset ι, ∫ ξ : ι → ℝ, H (fun i ↦ (ξ i : ℂ) + (δs s i : ℂ) * I) =
      ∫ ξ : ι → ℝ, H (fun i ↦ (ξ i : ℂ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [δs]
    | insert j s hj ih =>
      rw [← ih]
      set H' : (ι → ℂ) → E := fun ζ ↦ H (fun i ↦ ζ i + (δs s i : ℂ) * I)
      have hH' : Differentiable ℂ H' := hH.comp (by fun_prop)
      have hsplit : ∀ (ξ : ι → ℝ) (y : ℝ),
          (fun i ↦ ((ξ i : ℂ) + ((Pi.single j y : ι → ℝ) i) * I) + (δs s i : ℂ) * I) =
            fun i ↦ (ξ i : ℂ) + ((δs s i + (Pi.single j y : ι → ℝ) i : ℝ) : ℂ) * I := by
        intro ξ y
        ext i
        push_cast
        ring
      have h := integral_add_single_mul_I_eq hH' j (δ j) hG fun ξ y hy ↦ by
        change ‖H (fun i ↦ ((ξ i : ℂ) + ((Pi.single j y : ι → ℝ) i) * I) + (δs s i : ℂ) * I)‖ ≤ G ξ
        rw [hsplit]
        refine hb ξ _ fun i ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp [δs, hj, hy]
        · simpa [Pi.single_apply, hij] using hδs s i
      have hins : ∀ i, δs (insert j s) i = δs s i + (Pi.single j (δ j) : ι → ℝ) i := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp [δs, hj]
        · simp [δs, hij]
      have hl : (fun ξ : ι → ℝ ↦ H (fun i ↦ (ξ i : ℂ) + (δs (insert j s) i : ℂ) * I)) =
          fun ξ ↦ H' (fun i ↦ (ξ i : ℂ) + ((Pi.single j (δ j) : ι → ℝ) i) * I) := by
        ext ξ
        change _ = H (fun i ↦ ((ξ i : ℂ) + ((Pi.single j (δ j) : ι → ℝ) i) * I) + (δs s i : ℂ) * I)
        rw [hsplit]
        simp_rw [hins]
      rw [hl, h]
  have hδ : δs Finset.univ = δ := by
    ext i
    simp [δs]
  simpa [hδ] using key Finset.univ

end Pi

end Complex
