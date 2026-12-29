/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRadius
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem

/-!
# The gauge covariance of the one-step straightening

YM3/YM3_main.tex @5d883a6, lem:one-step-straightening, eq:straightening-covariance
(L18905–18917) and its proof (L18981–18994): for a unitary gauge `h` of the fine sites,
`W^h(l) = h(l₋) W(l) h(l₊)⁻¹` (`gaugeTransform`) and `(Ad(h) a)(e) = Ad(h(e₋)) a(e)`
(`tracelessConj`, the existing adjoint action on `𝔰𝔩(n, ℂ)`):

* `expField_tracelessConj_mul_gaugeTransform`: `(e^{ia} W)^h = e^{i Ad(h) a} W^h`;
* `complexContourMean_mul_inverse_gaugeTransform`: the argument `W̃(y, x) W(y, x)⁻¹` of `ζ` is
  conjugated by `h(y)`;
* `straighteningAngle_gaugeTransform`: `ζ(W^h, Ad(h) a)(y, x) = Ad(h(y)) ζ(W, a)(y, x)`;
* `straighteningVertex_gaugeTransform`: `𝗏(W^h, Ad(h) a)(y) = h(y) 𝗏(W, a)(y) h(y)⁻¹`;
* `straighteningStep_gaugeTransform`: `𝒬¹(W^h, Ad(h) a)(c) = Ad(h(c₋)) 𝒬¹(W, a)(c)`, with the
  domain `straighteningStepDefined` preserved (the source's "the transformed expressions are
  defined");
* `straightening_covariance`: eq:straightening-covariance at `W = e^{ib}`,
  `‖b‖_∞, ‖a‖_∞ < r_st`;
* helpers: `norm_coe_toUnits_mul_mul_inv_sub_one` (unitary conjugation preserves `‖· - 1‖`),
  `toTraceless_units_conj` (the traceless part commutes with `Ad(u)`).

Here `y` is read at the centre of its block, as in `straighteningAngle`. The gauge is defined on
the whole fine torus; by locality (`straighteningStep_congr`) only its values on `𝖣_c` enter.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) {N : ℕ}

omit [Fintype ι] [Nonempty n] in
/-- **The perturbed field of a gauge transform** (YM3 L18982):
`(e^{ia} W)^h = e^{i Ad(h) a} W^h`. -/
theorem expField_tracelessConj_mul_gaugeTransform
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N))) :
    expField (fun l ↦ (tracelessConj n (h l.site : Matrix n n ℂ) (a l) : Matrix n n ℂ)) *
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ h) W =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  funext l
  have e1 (u : unitary (Matrix n n ℂ)) :
      ((Unitary.toUnits u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = u := rfl
  have hinv : Ring.inverse ((h l.site : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ↑(Unitary.toUnits (h l.site))⁻¹ := by
    rw [← e1, Ring.inverse_unit]
  have hexp : NormedSpace.exp (Complex.I • (tracelessConj n (h l.site : Matrix n n ℂ) (a l) :
      Matrix n n ℂ)) = ((Unitary.toUnits (h l.site) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        NormedSpace.exp (Complex.I • (a l : Matrix n n ℂ)) *
          (((Unitary.toUnits (h l.site))⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    rw [coe_tracelessConj_apply, hinv, ← exp_units_conj, ← mul_assoc, e1, mul_smul_comm,
      smul_mul_assoc]
  ext1
  simp only [Pi.mul_apply, gaugeTransform_apply, Units.val_mul, coe_expField, hexp,
    Function.comp_apply, mul_assoc, Units.inv_mul_cancel_left]

/-- **The argument of `ζ` under a unitary gauge** (YM3 L18982–18985): if the contour families of
`W` and of `e^{ia} W` at the centre of `y` have diameter `≤ 1/40` for the offset `m`, the argument
`W̃(y, x) W(y, x)⁻¹` of the transformed angle is the argument conjugated by `h(y)`. -/
theorem complexContourMean_mul_inverse_gaugeTransform
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod N) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (hd' : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ')⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40) :
    complexContourMean (Pi.single · 1)
        (expField (fun l ↦ (tracelessConj n (h l.site : Matrix n n ℂ) (a l) : Matrix n n ℂ)) *
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ h) W) (torusBlockCenter L N y) m *
        Ring.inverse (complexContourMean (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ h) W) (torusBlockCenter L N y) m) =
      ((Unitary.toUnits (h (torusBlockCenter L N y)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        (complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) m * Ring.inverse (complexContourMean (Pi.single · 1) W
            (torusBlockCenter L N y) m)) *
          (((Unitary.toUnits (h (torusBlockCenter L N y)))⁻¹ : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) := by
  obtain ⟨w, hw⟩ := isUnit_complexContourMean_of_units (Pi.single · 1) W (torusBlockCenter L N y) m
  rw [expField_tracelessConj_mul_gaugeTransform,
    complexContourMean_gaugeTransform_unitary _ h _ _ m hd',
    complexContourMean_gaugeTransform_unitary _ h W _ m hd, ← hw]
  simp only [Function.comp_apply]
  rw [← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit]
  have harg : ((Unitary.toUnits (h (torusBlockCenter L N y)) : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) *
      complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
        (torusBlockCenter L N y) m *
        (((Unitary.toUnits (h (torusBlockCenter L N y +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)))))⁻¹ : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) *
      (((Unitary.toUnits (h (torusBlockCenter L N y)) * w *
        (Unitary.toUnits (h (torusBlockCenter L N y +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)))))⁻¹)⁻¹ : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) =
      ((Unitary.toUnits (h (torusBlockCenter L N y)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        (complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) m * ((w⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) *
          (((Unitary.toUnits (h (torusBlockCenter L N y)))⁻¹ : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  rw [harg]

/-- **eq:straightening-covariance, first line, at a site** (YM3 L18908–18909): if the contour
families of `W` and of `e^{ia} W` at the centre of `y` have diameter `≤ 1/40` for the offset `m`,
then `ζ(W^h, Ad(h) a)(y, x) = h(y) ζ(W, a)(y, x) h(y)⁻¹`. -/
theorem straighteningAngle_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod N) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (hd' : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ')⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40) :
    straighteningAngle L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) W)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) y m =
      ((h (torusBlockCenter L N y) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
        straighteningAngle L N W a y m *
          star ((h (torusBlockCenter L N y) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
  unfold straighteningAngle
  rw [complexContourMean_mul_inverse_gaugeTransform L h W a y m hd hd', seriesLog_units_conj,
    mul_smul_comm, smul_mul_assoc]
  rfl

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- Unitary conjugation preserves the distance from `1`. -/
theorem norm_coe_toUnits_mul_mul_inv_sub_one (u : unitary (Matrix n n ℂ)) (x : Matrix n n ℂ) :
    ‖((Unitary.toUnits u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * x *
      (((Unitary.toUnits u)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ = ‖x - 1‖ := by
  have h : ((Unitary.toUnits u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * x *
      (((Unitary.toUnits u)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1 =
      (u : Matrix n n ℂ) * (x - 1) * (star u : unitary (Matrix n n ℂ)) := by
    change (u : Matrix n n ℂ) * x * (star u : Matrix n n ℂ) - 1 = _
    rw [mul_sub, sub_mul, mul_one, Unitary.coe_star, Unitary.mul_star_self_of_mem u.2]
  rw [h, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- The traceless part commutes with conjugation by units:
`(u Y u⁻¹)_0 = Ad(u) Y_0`. -/
theorem toTraceless_units_conj (u : (Matrix n n ℂ)ˣ) (Y : Matrix n n ℂ) :
    toTraceless n ((u : Matrix n n ℂ) * Y * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
      tracelessConj n (u : Matrix n n ℂ) (toTraceless n Y) := by
  apply Subtype.ext
  rw [coe_toTraceless, coe_tracelessConj_apply, coe_toTraceless, Ring.inverse_unit,
    Matrix.tracelessPartCLM_apply, Matrix.tracelessPartCLM_apply, Matrix.trace_units_conj,
    sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, Units.mul_inv, mul_assoc]

/-- **eq:straightening-covariance, second line, at a site** (YM3 L18910–18911): if the contour
families of `W` and of `e^{ia} W` at the centre of `y` have diameter `≤ 1/40` for every offset,
then `𝗏(W^h, Ad(h) a)(y) = h(y) 𝗏(W, a)(y) h(y)⁻¹`. -/
theorem straighteningVertex_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod N)
    (hd : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), (∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40) ∧
      (∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ')⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40)) :
    straighteningVertex L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) W)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) y =
      Unitary.toUnits (h (torusBlockCenter L N y)) * straighteningVertex L N W a y *
        (Unitary.toUnits (h (torusBlockCenter L N y)))⁻¹ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have e1 (u : unitary (Matrix n n ℂ)) :
      ((Unitary.toUnits u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = u := rfl
  have e2 (u : unitary (Matrix n n ℂ)) :
      (((Unitary.toUnits u)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star (u : Matrix n n ℂ) := rfl
  ext1
  unfold straighteningVertex
  rw [Finset.sum_congr rfl fun m hm ↦ straighteningAngle_gaugeTransform L h W a y m (hd m hm).1
    (hd m hm).2, Units.val_mul, Units.val_mul, coe_expUnit, coe_expUnit,
    ← exp_units_conj (Unitary.toUnits (h (torusBlockCenter L N y)))]
  congr 1
  simp only [e1, e2, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc,
    mul_smul_comm]

variable [NeZero L] [NeZero N]

/-- **eq:straightening-covariance, third line, and the domain** (YM3 L18905–18917): on the
domain `straighteningStepDefined L N W a c`, the transformed expressions are defined and
`𝒬¹(W^h, Ad(h) a)(c) = Ad(h(c₋)) 𝒬¹(W, a)(c)`. -/
theorem straighteningStep_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {a : Form ι n (ι → ZMod (L * N))}
    {c : LatticeLink (ι → ZMod N) ι} (hdef : straighteningStepDefined L N W a c) :
    straighteningStepDefined L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) W)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c ∧
      straighteningStep L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) W)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c =
      tracelessConj n (h (torusBlockCenter L N c.site) : Matrix n n ℂ)
        (straighteningStep L N W a c) := by
  obtain ⟨hW, hW', harg, hX⟩ := hdef
  have hWh := complexBlockAverage_gaugeTransform_unitary h hW
  have hWh' := complexBlockAverage_gaugeTransform_unitary h hW'
  rw [← expField_tracelessConj_mul_gaugeTransform] at hWh'
  have hdy (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) :
      ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), (∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40) ∧
      (∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ')⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40) := by
    intro m hm
    rcases hy with rfl | rfl
    · exact ⟨fun Γ hΓ Γ' hΓ' ↦ ((hW m hm).1 Γ hΓ Γ' hΓ').le,
        fun Γ hΓ Γ' hΓ' ↦ ((hW' m hm).1 Γ hΓ Γ' hΓ').le⟩
    · rw [torusBlockCenter_add_single]
      exact ⟨fun Γ hΓ Γ' hΓ' ↦ ((hW m hm).2.1 Γ hΓ Γ' hΓ').le,
        fun Γ hΓ Γ' hΓ' ↦ ((hW' m hm).2.1 Γ hΓ Γ' hΓ').le⟩
  have hvm := straighteningVertex_gaugeTransform L h W a c.site (hdy _ (Or.inl rfl))
  have hvp := straighteningVertex_gaugeTransform L h W a (c.site + Pi.single c.dir 1)
    (hdy _ (Or.inr rfl))
  rw [torusBlockCenter_add_single] at hvp
  have hXh : (straighteningVertex L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) W)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c.site)⁻¹ *
      complexBlockAverage L N (expField (fun l ↦
        (tracelessConj n (h l.site : Matrix n n ℂ) (a l) : Matrix n n ℂ)) *
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ h) W) c *
      straighteningVertex L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) W)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) (c.site + Pi.single c.dir 1) *
      (complexBlockAverage L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) W) c)⁻¹ =
      Unitary.toUnits (h (torusBlockCenter L N c.site)) *
        ((straighteningVertex L N W a c.site)⁻¹ *
          complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) c *
          straighteningVertex L N W a (c.site + Pi.single c.dir 1) *
          (complexBlockAverage L N W c)⁻¹) *
        (Unitary.toUnits (h (torusBlockCenter L N c.site)))⁻¹ := by
    rw [hvm, hvp, hWh.2, hWh'.2]
    simp only [Function.comp_apply]
    group
  refine ⟨⟨hWh.1, hWh'.1, fun y hy m hm ↦ ?_, ?_⟩, ?_⟩
  · have hy' : y = c.site ∨ y = c.site + Pi.single c.dir 1 := by
      rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (Set.mem_singleton_iff.1 hy)
    rw [complexContourMean_mul_inverse_gaugeTransform L h W a y m (hdy y hy' m hm).1
      (hdy y hy' m hm).2, norm_coe_toUnits_mul_mul_inv_sub_one]
    exact harg y hy m hm
  · rw [hXh, Units.val_mul, Units.val_mul, norm_coe_toUnits_mul_mul_inv_sub_one]
    exact hX
  · simp only [straighteningStep]
    rw [hXh, Units.val_mul, Units.val_mul, seriesLog_units_conj, ← smul_mul_assoc,
      ← mul_smul_comm, toTraceless_units_conj]
    rfl

/-- **eq:straightening-covariance** (YM3 lem:one-step-straightening, L18905–18917): for
`W = e^{ib}`, `‖b‖_∞, ‖a‖_∞ < r_st` and a unitary gauge `h`, the transformed expressions are
defined and `ζ(W^h, Ad(h) a)(y, x) = Ad(h(y)) ζ(W, a)(y, x)`,
`𝗏(W^h, Ad(h) a)(y) = h(y) 𝗏(W, a)(y) h(y)⁻¹`, `𝒬¹(W^h, Ad(h) a)(c) = Ad(h(c₋)) 𝒬¹(W, a)(c)`. -/
theorem straightening_covariance (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {b a : Form ι n (ι → ZMod (L * N))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) :
    (∀ y, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      straighteningAngle L N (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
          (expField fun l ↦ (b l : Matrix n n ℂ)))
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) y m =
      ((h (torusBlockCenter L N y) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
        straighteningAngle L N (expField fun l ↦ (b l : Matrix n n ℂ)) a y m *
          star ((h (torusBlockCenter L N y) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∧
    (∀ y, straighteningVertex L N (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
          (expField fun l ↦ (b l : Matrix n n ℂ)))
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) y =
      Unitary.toUnits (h (torusBlockCenter L N y)) *
        straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a y *
          (Unitary.toUnits (h (torusBlockCenter L N y)))⁻¹) ∧
    (∀ c, straighteningStepDefined L N (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
          (expField fun l ↦ (b l : Matrix n n ℂ)))
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c ∧
      straighteningStep L N (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
          (expField fun l ↦ (b l : Matrix n n ℂ)))
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c =
      tracelessConj n (h (torusBlockCenter L N c.site) : Matrix n n ℂ)
        (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c)) := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
    linarith [Real.one_le_exp hr0.le]
  have hdom (y : ι → ZMod N) {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :=
    straighteningAngle_domain L (a := a)
      (norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
        (fun l ↦ (norm_le_pi_norm b l).trans hb.le))
      (fun l ↦ norm_le_pi_norm a l) hδ0 (norm_nonneg _)
      (exp_pow_le_of_le_averageLogRadius (ha.le.trans hrr) hrr) y hm
  refine ⟨fun y m hm ↦ straighteningAngle_gaugeTransform L h _ a y m
      (fun Γ hΓ Γ' hΓ' ↦ ((hdom y hm).1 Γ hΓ Γ' hΓ').le)
      (fun Γ hΓ Γ' hΓ' ↦ ((hdom y hm).2.1 Γ hΓ Γ' hΓ').le),
    fun y ↦ straighteningVertex_gaugeTransform L h _ a y fun m hm ↦
      ⟨fun Γ hΓ Γ' hΓ' ↦ ((hdom y hm).1 Γ hΓ Γ' hΓ').le,
        fun Γ hΓ Γ' hΓ' ↦ ((hdom y hm).2.1 Γ hΓ Γ' hΓ').le⟩,
    fun c ↦ straighteningStep_gaugeTransform L h ((oneStepStraightening_bounds L hb ha).1 c)⟩

end LatticeGauge.LargeField
