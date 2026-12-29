/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexDetGerm
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningLinearization

/-!
# The straightening factorization as a germ at an arbitrary background

Continuity fixes the determinant and logarithm branches at zero perturbation. Consequently
the native traceless chart loses no information on that germ, at every matrix rank.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The actual straightening angle is traceless near zero, at every background on the
strict contour domain and at every matrix rank. -/
theorem eventually_trace_straighteningAngle_eq_zero
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (y : ι → ZMod N) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    ∀ᶠ a : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      (straighteningAngle L N W a y m).trace = 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun _ ↦ by simp [Matrix.trace]
  let V := fun a : Form ι n (ι → ZMod (L * N)) ↦
    expField (fun l ↦ (a l : Matrix n n ℂ)) * W
  have hV₀ : V 0 = W := expField_zero_form_mul L W
  have hV (l : LatticeLink (ι → ZMod (L * N)) ι) :
      AnalyticAt ℂ (fun a ↦ (V a l : Matrix n n ℂ)) 0 :=
    (analyticAt_coe_expField_of (fun (a : Form ι n (ι → ZMod (L * N))) l ↦
      (a l : Matrix n n ℂ)) (fun l ↦ analyticAt_coe_apply l 0) l).mul analyticAt_const
  have hdet : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (L * N))),
      ∀ l, (V a l : Matrix n n ℂ).det = (V 0 l : Matrix n n ℂ).det := by
    apply Eventually.of_forall
    intro a l
    rw [hV₀]
    change (exp (Complex.I • (a l : Matrix n n ℂ)) * (W l : Matrix n n ℂ)).det = _
    have ht : (a l : Matrix n n ℂ).trace = 0 := (a l).2
    rw [Matrix.det_mul, Matrix.det_exp_l2Op, Matrix.trace_smul, ht,
      smul_zero, Complex.exp_zero, one_mul]
  have hmean := analyticAt_complexContourMean (Pi.single · 1) V hV
    (torusBlockCenter L N y) m (by simpa only [hV₀] using hd)
  have hmd := eventually_det_complexContourMean_eq (Pi.single · 1) V hV hdet
    (torusBlockCenter L N y) m (by simpa only [hV₀] using hd)
  let H := complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m
  have hH : IsUnit H := isUnit_complexContourMean_of_units _ W _ _
  have hr₀ : complexContourMean (Pi.single · 1) (V 0) (torusBlockCenter L N y) m *
      Ring.inverse H = 1 := by
    rw [hV₀]
    exact Ring.mul_inverse_cancel _ hH
  have htr := Matrix.eventually_trace_seriesLog_eq_of_det
    (fun a ↦ complexContourMean (Pi.single · 1) (V a) (torusBlockCenter L N y) m *
      Ring.inverse H) (hmean.continuousAt.mul_const _) (by rw [hr₀]; norm_num) (by
        filter_upwards [hmd] with a ha
        simp only [Matrix.det_mul, ha])
  filter_upwards [htr] with a ha
  change ((-Complex.I) • seriesLog ℂ
    (complexContourMean (Pi.single · 1) (V a) (torusBlockCenter L N y) m *
      Ring.inverse H)).trace = 0
  rw [Matrix.trace_smul, ha, hr₀, seriesLog_one, Matrix.trace_zero, smul_zero]

/-- The actual endpoint factor has determinant one locally, without a rank restriction. -/
theorem eventually_det_straighteningVertex_eq_one
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (y : ι → ZMod N)
    (hd : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
        ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
          (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    ∀ᶠ a : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      (straighteningVertex L N W a y : Matrix n n ℂ).det = 1 := by
  have ht := (blockOffsets L : Finset (ι → ℤ)).finite_toSet.eventually_all.2
    (fun m hm ↦ eventually_trace_straighteningAngle_eq_zero W y m (hd m hm))
  filter_upwards [ht] with a ha
  simp only [straighteningVertex, coe_expUnit, Matrix.det_exp_l2Op, Matrix.trace_smul,
    Matrix.trace_sum, sum_eq_zero ha, smul_zero, Complex.exp_zero]

/-- The native straightening factorization holds on a neighbourhood of zero at every
background in the plain average domain, at every matrix rank. -/
theorem eventually_straightening_factorization
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ c, W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    ∀ᶠ a : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (straighteningVertex L N W a)
          (expField (fun c ↦ (straighteningStep L N W a c : Matrix n n ℂ)) *
            complexBlockAverage L N W) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
  let V := fun a : Form ι n (ι → ZMod (L * N)) ↦
    expField (fun l ↦ (a l : Matrix n n ℂ)) * W
  have hV₀ : V 0 = W := expField_zero_form_mul L W
  have hV (l : LatticeLink (ι → ZMod (L * N)) ι) :
      AnalyticAt ℂ (fun a ↦ (V a l : Matrix n n ℂ)) 0 :=
    (analyticAt_coe_expField_of (fun (a : Form ι n (ι → ZMod (L * N))) l ↦
      (a l : Matrix n n ℂ)) (fun l ↦ analyticAt_coe_apply l 0) l).mul analyticAt_const
  have hdet : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (L * N))),
      ∀ l, (V a l : Matrix n n ℂ).det = (V 0 l : Matrix n n ℂ).det := by
    apply Eventually.of_forall
    intro a l
    rw [hV₀]
    change (exp (Complex.I • (a l : Matrix n n ℂ)) * (W l : Matrix n n ℂ)).det = _
    have ht : (a l : Matrix n n ℂ).trace = 0 := (a l).2
    rw [Matrix.det_mul, Matrix.det_exp_l2Op, Matrix.trace_smul, ht,
      smul_zero, Complex.exp_zero, one_mul]
  have hvertex₀ (y : ι → ZMod N) : straighteningVertex L N W 0 y = 1 :=
    straighteningVertex_zero_of_isUnit L W y fun m _ ↦
      isUnit_complexContourMean_of_units _ _ _ _
  have hc : ∀ c : LatticeLink (ι → ZMod N) ι,
      ∀ᶠ a : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
        complexBlockAverage L N (V a) c =
          straighteningVertex L N W a c.site *
            expUnit (Complex.I • (straighteningStep L N W a c : Matrix n n ℂ)) *
              complexBlockAverage L N W c *
                (straighteningVertex L N W a (c.site + Pi.single c.dir 1))⁻¹ := by
    intro c
    let C := complexBlockAverage L N W c
    let R := fun a : Form ι n (ι → ZMod (L * N)) ↦
      (straighteningVertex L N W a c.site)⁻¹ * complexBlockAverage L N (V a) c *
        straighteningVertex L N W a (c.site + Pi.single c.dir 1) * C⁻¹
    have hR₀ : R 0 = 1 := by
      dsimp only [R, C]
      rw [hvertex₀, hvertex₀, hV₀, inv_one, one_mul, mul_one, mul_inv_cancel]
    have hv (y : ι → ZMod N) := analyticAt_straighteningVertex L
      (fun _ : Form ι n (ι → ZMod (L * N)) ↦ W) id y
      (fun m hm ↦ analyticAt_contourLog_zero_of_diameter W y m
        (fun Γ hΓ Γ' hΓ' ↦ (hW ⟨y, c.dir⟩ m hm).1 Γ hΓ Γ' hΓ'))
    have hM := analyticAt_coe_complexBlockAverage V hV
      (by rw [hV₀]; exact hW c)
    have hR : AnalyticAt ℂ (fun a ↦ (R a : Matrix n n ℂ)) 0 :=
      ((((hv c.site).2.mul hM).mul (hv (c.site + Pi.single c.dir 1)).1).mul
        analyticAt_const)
    have hMd := eventually_det_complexBlockAverage_eq V hV hdet c
      (by rw [hV₀]; exact hW c)
    have hleft := eventually_det_straighteningVertex_eq_one W c.site
      (fun m hm ↦ (hW ⟨c.site, c.dir⟩ m hm).1)
    have hright := eventually_det_straighteningVertex_eq_one W
      (c.site + Pi.single c.dir 1) (fun m hm ↦ (hW ⟨_, c.dir⟩ m hm).1)
    have hRd : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (L * N))),
        (R a : Matrix n n ℂ).det = (R 0 : Matrix n n ℂ).det := by
      filter_upwards [hMd, hleft, hright] with a ha hl hr
      let δ := Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ)
      have hδl : δ (straighteningVertex L N W a c.site) = 1 := Units.ext hl
      have hδr : δ (straighteningVertex L N W a (c.site + Pi.single c.dir 1)) = 1 :=
        Units.ext hr
      have hδM : δ (complexBlockAverage L N (V a) c) = δ C := by
        apply Units.ext
        exact ha.trans (congrArg (fun U ↦ (complexBlockAverage L N U c : Matrix n n ℂ).det) hV₀)
      have he : δ (R a) = 1 := by
        simp only [R, map_mul, map_inv, hδl, hδr, hδM, inv_one, one_mul, mul_one,
          mul_inv_cancel]
      rw [hR₀, Units.val_one, Matrix.det_one]
      exact congrArg Units.val he
    have htrace := Matrix.eventually_trace_seriesLog_eq_of_det
      (fun a ↦ (R a : Matrix n n ℂ)) hR.continuousAt
      (by rw [hR₀, Units.val_one]; norm_num) hRd
    have hball : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (L * N))),
        ‖(R a : Matrix n n ℂ) - 1‖ < 1 := by
      apply (hR.continuousAt.sub_const 1).norm.eventually_lt continuousAt_const
      change ‖(R 0 : Matrix n n ℂ) - 1‖ < 1
      rw [hR₀, Units.val_one, sub_self, norm_zero]
      exact zero_lt_one
    filter_upwards [htrace, hball] with a hta hba
    have ht : ((-Complex.I) • seriesLog ℂ (R a : Matrix n n ℂ)).trace = 0 := by
      rw [Matrix.trace_smul, hta, hR₀, Units.val_one, seriesLog_one,
        Matrix.trace_zero, smul_zero]
    have hread : (straighteningStep L N W a c : Matrix n n ℂ) =
        (-Complex.I) • seriesLog ℂ (R a : Matrix n n ℂ) :=
      congrArg Subtype.val (toTraceless_coe ⟨_, ht⟩)
    have he : expUnit (Complex.I • (straighteningStep L N W a c : Matrix n n ℂ)) =
        R a := by
      ext1
      rw [coe_expUnit, hread, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact exp_seriesLog hba
    rw [he]
    dsimp only [R, C]
    group
  filter_upwards [eventually_all.2 hc] with a ha
  funext c
  simpa only [gaugeTransform, Pi.mul_apply, coe_expField, expField, LatticeLink.target,
    mul_assoc] using ha c

end LatticeGauge.LargeField
