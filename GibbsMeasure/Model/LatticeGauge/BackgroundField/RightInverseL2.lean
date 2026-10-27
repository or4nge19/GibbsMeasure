/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingBackground
public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauDecay
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.LocalSchur

/-!
# The `ℓ²` bound of the right inverse of the averaged constraint at a background

For one averaging step on the torus `(ℤ/LN)^ι` and a background `V = exp (i Z₀)`, let `Q_V` be the
derivative at `0` of `B ↦ -i log M(exp (i B) V)` (`coarseLogC` composed with Bałaban's chart
`mulChart`) and `Q = Q_1` the flat linear average, with Bałaban's right inverse `h`
(`axialBondFieldCLM`, `Q h = 1`). This file proves the `ℓ²` part of the input of the transported
coercivity OBJ-POS (research note RS10 (6.11)): a right inverse of `Q_V` with an `ℓ²` bound
uniform in the volume.

* `mulChart_add_single`: the chart is link by link.
* `fderiv_coarseLogC_mulChart_sub_apply_eq_zero`: **`Q_V - Q` is local**: its component on a
  coarse link `c` does not see the fine links farther than `2 d L + 2 L` from the centre of the
  block of `c` (from `coarseLogC_add_single_of_lt` and `fderiv_comp_single_eq_zero`).
* `sum_norm_sq_fderiv_coarseLogC_mulChart_sub_le`: hence, by the Schur test for local operators
  (`sum_norm_sq_apply_le_of_local`), `∑_c ‖(Q_V - Q) x (c)‖² ≤ m² ‖Q_V - Q‖² ∑_l ‖x(l)‖²`,
  `m = d V_d(2 d L + 2 L)` the number of links in a ball (`torusBallVolume`), and
  `‖Q_V - Q‖ ≤ 8 / s² ‖Z₀‖` in the supremum norms (`exists_uniform_mulChart`).
* `sum_norm_sq_axialBondFieldC`: `∑_l ‖(h w)(l)‖² = L^{2(d-1)} ∑_c ‖w(c)‖²`.

**Theorem** (`exists_uniform_rightInverse_sum_sq_le`). There are `r₀ > 0` and `θ ≥ 0`, depending
on `d`, `L` and `A` only, such that on every torus and for every `‖Z₀‖ ≤ r₀`:
`∑_c ‖(Q_V - Q) x (c)‖² ≤ (θ ‖Z₀‖)² ∑_l ‖x(l)‖²` (the `ℓ²` closeness of the constraints), and
`h_V = h (Q_V h)⁻¹` is a right inverse of `Q_V` with `∑_l ‖(h_V w)(l)‖² ≤ 4 L^{2(d-1)} ∑_c ‖w(c)‖²`,
real for a Hermitian background: `h_V (w⋆) = (h_V w)⋆` (the constraint and `h` commute with the
adjoint, `fderiv_apply_map_of_eventually_eq_real`, `axialBondFieldC_fieldStar`). The `ℓ²` norm is
`∑ ‖·‖²` with the C⋆-norm of `A`.
-/

@[expose] public section

open Metric Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **Bałaban's chart is link by link.** -/
theorem mulChart_add_single {Y : Type*} [DecidableEq Y] (Z₀ B : Y → A) (l : Y) (a : A) :
    mulChart Z₀ (B + Pi.single l a) =
      mulChart Z₀ B + Pi.single l (mulChart Z₀ (B + Pi.single l a) l - mulChart Z₀ B l) := by
  funext l'
  by_cases h : l' = l
  · subst h
    simp
  · simp [mulChart, Pi.single_eq_of_ne h]

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The derivative of the averaged constraint at a background minus the flat one is local**:
its component on `c` vanishes on the fields that vanish within `2 d L + 2 L` of the centre of the
block of `c`. -/
theorem fderiv_coarseLogC_mulChart_sub_apply_eq_zero
    (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A)
    (hd : DifferentiableAt ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0)
    (x : LatticeLink (ι → ZMod (L * N)) ι → A) (c : LatticeLink (ι → ZMod N) ι)
    (hx : ∀ l, torusDist l.site (torusBlockCenter L N c.site) ≤
      2 * Fintype.card ι * L + 2 * L → x l = 0) :
    (fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 x -
      fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 x) c = 0 := by
  classical
  set F₁ := fun B ↦ coarseLogC L N (mulChart Z₀ B)
  set F₂ := coarseLogC (A := A) (ι := ι) L N
  have hd₂ : DifferentiableAt ℂ F₂ 0 := analyticAt_coarseLogC_zero.differentiableAt
  have hG : HasFDerivAt (fun B ↦ (F₁ B - F₂ B) c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ A) c).comp
        (fderiv ℂ F₁ 0 - fderiv ℂ F₂ 0)) 0 :=
    hasFDerivAt_pi'.1 (hd.hasFDerivAt.sub hd₂.hasFDerivAt) c
  have hzero : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      ¬ torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L →
      fderiv ℂ (fun B ↦ (F₁ B - F₂ B) c) 0 ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l = 0 := fun l hl ↦ by
    refine fderiv_comp_single_eq_zero hG.differentiableAt fun a ↦ ?_
    have hl' : (2 * Fintype.card ι * L + 2 * L : ℝ) <
        torusDist l.site (torusBlockCenter L N c.site) := not_le.1 hl
    have e1 : mulChart Z₀ (Pi.single l a) = mulChart Z₀ 0 +
        Pi.single l (mulChart Z₀ (0 + Pi.single l a) l - mulChart Z₀ 0 l) := by
      simpa using mulChart_add_single Z₀ 0 l a
    have e2 : coarseLogC L N (Pi.single l a) c = coarseLogC (A := A) L N 0 c := by
      simpa using coarseLogC_add_single_of_lt (0 : LatticeLink (ι → ZMod (L * N)) ι → A) c a hl'
    simp only [zero_add, Pi.sub_apply, F₁, F₂]
    rw [e1, coarseLogC_add_single_of_lt _ c _ hl', e2]
  have hx' : x = ∑ l, Pi.single l (x l) := (Finset.univ_sum_single x).symm
  have key : (fderiv ℂ F₁ 0 x - fderiv ℂ F₂ 0 x) c =
      fderiv ℂ (fun B ↦ (F₁ B - F₂ B) c) 0 x := by
    rw [hG.fderiv]
    rfl
  rw [key, hx', map_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L
  · rw [hx l hl, Pi.single_zero, map_zero]
  · have h := congrArg (fun T ↦ T (x l)) (hzero l hl)
    simpa using h

variable (ι L) in
/-- The bound `d V_d(2 d L + 2 L)` of the number of links within `2 d L + 2 L` of a site. -/
noncomputable def constraintCount : ℝ :=
  Fintype.card ι * Abelian.torusBallVolume (Fintype.card ι) (2 * Fintype.card ι * L + 2 * L)

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem constraintCount_nonneg : 0 ≤ constraintCount ι L := by
  have := Abelian.torusBallVolume_nonneg (Fintype.card ι) (2 * Fintype.card ι * L + 2 * L)
  unfold constraintCount
  positivity

/-- The fine links within `2 d L + 2 L` of the centre of the block of a coarse link. -/
noncomputable def constraintRange (c : LatticeLink (ι → ZMod N) ι) :
    Finset (LatticeLink (ι → ZMod (L * N)) ι) :=
  univ.filter fun l ↦ torusDist l.site (torusBlockCenter L N c.site) ≤
    2 * Fintype.card ι * L + 2 * L

theorem card_constraintRange_le (c : LatticeLink (ι → ZMod N) ι) :
    ((constraintRange (L := L) c).card : ℝ) ≤
      constraintCount ι L := by
  have h := Abelian.card_filter_torusDist_link_le (torusBlockCenter L N c.site)
    (2 * Fintype.card ι * L + 2 * L)
  simp only [torusDist_comm (torusBlockCenter L N c.site)] at h
  exact h

theorem card_filter_mem_constraintRange_le (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ((univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦ l ∈ constraintRange c).card : ℝ) ≤
      constraintCount ι L := by
  have h := Abelian.card_filter_torusDist_center_le (L := L) (N := N) l.site
    (2 * Fintype.card ι * L + 2 * L)
  simp only [constraintRange, mem_filter, mem_univ, true_and]
  exact h

/-- **The `ℓ²` bound of `Q_V - Q`**, uniformly in the volume: see the module documentation. -/
theorem sum_norm_sq_fderiv_coarseLogC_mulChart_sub_le
    (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A)
    (hd : DifferentiableAt ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0)
    (x : LatticeLink (ι → ZMod (L * N)) ι → A) :
    ∑ c, ‖(fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 -
        fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0) x c‖ ^ 2 ≤
      constraintCount ι L * constraintCount ι L *
        ‖fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 -
          fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0‖ ^ 2 * ∑ l, ‖x l‖ ^ 2 := by
  classical
  refine sum_norm_sq_apply_le_of_local _ (fun c ↦ constraintRange (L := L) c) (fun y c hy ↦ ?_)
    constraintCount_nonneg card_constraintRange_le card_filter_mem_constraintRange_le x
  have := fderiv_coarseLogC_mulChart_sub_apply_eq_zero Z₀ hd y c fun l hl ↦
    hy l (by simp [constraintRange, hl])
  simpa using this

/-- **The `ℓ²` norm of Bałaban's `h`**: `∑_l ‖(h w)(l)‖² = L^{2(d-1)} ∑_c ‖w(c)‖²`. -/
theorem sum_norm_sq_axialBondFieldC (w : LatticeLink (ι → ZMod N) ι → A) :
    ∑ l, ‖axialBondFieldC L N w l‖ ^ 2 =
      ((L : ℝ) ^ (Fintype.card ι - 1)) ^ 2 * ∑ c, ‖w c‖ ^ 2 := by
  classical
  have hsplit : ∑ l, ‖axialBondFieldC L N w l‖ ^ 2 =
      ∑ l ∈ univ.image (axialBondLink L N), ‖axialBondFieldC L N w l‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
    rw [axialBondFieldC_eq_zero w (fun ⟨c, hc⟩ ↦ hl (by simp [← hc])), norm_zero]
    norm_num
  rw [hsplit, Finset.sum_image fun c _ c' _ h ↦ axialBondLink_injective h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [axialBondFieldC_axialBondLink, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  ring

variable (A L) in
/-- **A right inverse of the averaged constraint at a background with an `ℓ²` bound uniform in the
volume**: see the module documentation. -/
theorem exists_uniform_rightInverse_sum_sq_le :
    ∃ r₀ θ : ℝ, 0 < r₀ ∧ 0 ≤ θ ∧ ∀ (N : ℕ) [NeZero N]
      (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A), ‖Z₀‖ ≤ r₀ →
      (∀ x, ∑ c, ‖(fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 -
          fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0) x c‖ ^ 2 ≤
        (θ * ‖Z₀‖) ^ 2 * ∑ l, ‖x l‖ ^ 2) ∧
      ∃ hV : (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] (LatticeLink (ι → ZMod (L * N)) ι → A),
        (∀ w, fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 (hV w) = w) ∧
        (∀ w, ∑ l, ‖hV w l‖ ^ 2 ≤
          4 * ((L : ℝ) ^ (Fintype.card ι - 1)) ^ 2 * ∑ c, ‖w c‖ ^ 2) ∧
        (fieldStar Z₀ = Z₀ → ∀ w, hV (fieldStar w) = fieldStar (hV w)) := by
  obtain ⟨R, s, hR, hs, hset⟩ := exists_uniform_mulChart (ι := ι) A L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) with hηdef
  set m : ℝ := constraintCount ι L with hmdef
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hη : 0 < η := by positivity
  have hm : 0 ≤ m := constraintCount_nonneg
  refine ⟨min (s / 4) (s ^ 2 / (16 * (m + 1) * η)), m * (8 / s ^ 2),
    lt_min (by positivity) (by positivity), by positivity, fun N _ Z₀ hZ₀ ↦ ?_⟩
  obtain ⟨-, hFan, -, -, hFQ, hstar⟩ := hset N Z₀ (hZ₀.trans (min_le_left _ _))
  set QV := fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 with hQVdef
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
  set h := axialBondFieldCLM (ι := ι) A L N with hhdef
  have hQh : ∀ w, Q (h w) = w := fun w ↦ by
    rw [hQdef, fderiv_coarseLogC_zero_apply, hhdef, axialBondFieldCLM_apply,
      linearAverageC_axialBondFieldC]
  have hd : DifferentiableAt ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 :=
    (hFan 0 (mem_ball_self (by positivity))).differentiableAt
  have hδ : ‖QV - Q‖ * η * (m + 1) ≤ 1 / 2 := by
    have h₂ : ‖Z₀‖ ≤ s ^ 2 / (16 * (m + 1) * η) := hZ₀.trans (min_le_right _ _)
    calc ‖QV - Q‖ * η * (m + 1) ≤ 8 / s ^ 2 * ‖Z₀‖ * η * (m + 1) := by gcongr
      _ ≤ 8 / s ^ 2 * (s ^ 2 / (16 * (m + 1) * η)) * η * (m + 1) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set E := (QV - Q) ∘L h with hEdef
  have hE : ‖E‖ ≤ 1 / 2 := by
    calc ‖E‖ ≤ ‖QV - Q‖ * ‖h‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖QV - Q‖ * η := mul_le_mul_of_nonneg_left norm_axialBondFieldCLM_le (norm_nonneg _)
      _ ≤ ‖QV - Q‖ * η * (m + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 1 / 2 := hδ
  have hPE : QV ∘L h = 1 + E := by
    ext1 w
    simp only [ContinuousLinearMap.comp_apply, hEdef, _root_.add_apply,
      one_apply_eq_self, _root_.sub_apply, hQh]
    abel
  have hclose : ∀ x, ∑ c, ‖(QV - Q) x c‖ ^ 2 ≤ (m * (8 / s ^ 2) * ‖Z₀‖) ^ 2 * ∑ l, ‖x l‖ ^ 2 :=
    fun x ↦ by
      refine (sum_norm_sq_fderiv_coarseLogC_mulChart_sub_le Z₀ hd x).trans ?_
      have h8 : ‖QV - Q‖ ≤ 8 / s ^ 2 * ‖Z₀‖ := hFQ
      have hx0 : 0 ≤ ∑ l, ‖x l‖ ^ 2 := Finset.sum_nonneg fun l _ ↦ sq_nonneg _
      have hsq : ‖QV - Q‖ ^ 2 ≤ (8 / s ^ 2 * ‖Z₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h8 2
      calc m * m * ‖QV - Q‖ ^ 2 * ∑ l, ‖x l‖ ^ 2
          ≤ m * m * (8 / s ^ 2 * ‖Z₀‖) ^ 2 * ∑ l, ‖x l‖ ^ 2 := by gcongr
        _ = (m * (8 / s ^ 2) * ‖Z₀‖) ^ 2 * ∑ l, ‖x l‖ ^ 2 := by ring
  refine ⟨hclose, ?_⟩
  set u := Units.oneSub (-E) (by rw [norm_neg]; linarith) with hudef
  have hu : (u : (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] (LatticeLink (ι → ZMod N) ι → A)) =
      1 + E := by
    rw [hudef, Units.val_oneSub, sub_neg_eq_add]
  obtain ⟨ui, hui1, hui2⟩ : ∃ ui : (LatticeLink (ι → ZMod N) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod N) ι → A), (∀ z, (1 + E) (ui z) = z) ∧ ∀ z, ui ((1 + E) z) = z := by
    refine ⟨↑u⁻¹, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [← hu, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    · rw [← hu, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  refine ⟨h ∘L ui, fun w ↦ ?_, fun w ↦ ?_, fun hZ w ↦ ?_⟩
  · change (QV ∘L h) (ui w) = w
    rw [hPE, hui1]
  · set v := ui w
    have hvw : v + E v = w := by
      have := hui1 w
      simpa [v] using this
    have hEv : ∑ c, ‖E v c‖ ^ 2 ≤ (1 / 4) * ∑ c, ‖v c‖ ^ 2 := by
      have h1 := sum_norm_sq_fderiv_coarseLogC_mulChart_sub_le Z₀ hd (h v)
      rw [hhdef, axialBondFieldCLM_apply, sum_norm_sq_axialBondFieldC] at h1
      have hmδ : m * ‖QV - Q‖ * η ≤ 1 / 2 := by nlinarith [norm_nonneg (QV - Q)]
      have hmδ0 : 0 ≤ m * ‖QV - Q‖ * η := by positivity
      calc ∑ c, ‖E v c‖ ^ 2 ≤ m * m * ‖QV - Q‖ ^ 2 * (η ^ 2 * ∑ c, ‖v c‖ ^ 2) := h1
        _ = (m * ‖QV - Q‖ * η) ^ 2 * ∑ c, ‖v c‖ ^ 2 := by ring
        _ ≤ (1 / 2) ^ 2 * ∑ c, ‖v c‖ ^ 2 := by gcongr
        _ = (1 / 4) * ∑ c, ‖v c‖ ^ 2 := by norm_num
    have hv : ∑ c, ‖v c‖ ^ 2 ≤ 4 * ∑ c, ‖w c‖ ^ 2 := by
      have hpt : ∀ c, ‖v c‖ ^ 2 ≤ 2 * ‖w c‖ ^ 2 + 2 * ‖E v c‖ ^ 2 := fun c ↦ by
        have hc : v c = w c - E v c := by rw [← hvw]; simp
        rw [hc]
        have := norm_sub_le (w c) (E v c)
        nlinarith [norm_nonneg (w c - E v c), norm_nonneg (w c), norm_nonneg (E v c),
          sq_nonneg (‖w c‖ - ‖E v c‖)]
      have hs := Finset.sum_le_sum fun c (_ : c ∈ univ) ↦ hpt c
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
      linarith
    change ∑ l, ‖h v l‖ ^ 2 ≤ _
    rw [hhdef, axialBondFieldCLM_apply, sum_norm_sq_axialBondFieldC]
    calc η ^ 2 * ∑ c, ‖v c‖ ^ 2 ≤ η ^ 2 * (4 * ∑ c, ‖w c‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = 4 * η ^ 2 * ∑ c, ‖w c‖ ^ 2 := by ring
  · -- the real structure: `Q_V` and `h` commute with the adjoint, hence so does `h (Q_V h)⁻¹`
    have hQVs : ∀ Y, QV (fieldStar Y) = fieldStar (QV Y) := fun Y ↦ by
      have h := fderiv_apply_map_of_eventually_eq_real (Z := 0)
        (fieldStar : (LatticeLink (ι → ZMod (L * N)) ι → A) →L[ℝ] _) fieldStar hd
        (by rw [map_zero]; exact hd)
        (Filter.eventually_of_mem (ball_mem_nhds 0 (by positivity : (0 : ℝ) < s / 2))
          fun B hB ↦ hstar hZ B hB) Y
      rwa [map_zero] at h
    have hhs : ∀ v, h (fieldStar v) = fieldStar (h v) := fun v ↦ by
      rw [hhdef, axialBondFieldCLM_apply, axialBondFieldCLM_apply, axialBondFieldC_fieldStar]
    have hPs : ∀ v, (QV ∘L h) (fieldStar v) = fieldStar ((QV ∘L h) v) := fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, hhs, hQVs]
    have hPinv : ∀ z, (QV ∘L h) (ui z) = z := fun z ↦ by rw [hPE, hui1]
    have hinvP : ∀ z, ui ((QV ∘L h) z) = z := fun z ↦ by rw [hPE, hui2]
    have hus : ui (fieldStar w) = fieldStar (ui w) := by
      conv_lhs => rw [← hPinv w, ← hPs, hinvP]
    simp only [ContinuousLinearMap.comp_apply, hus, hhs]

end LatticeGauge
