/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity.FaceChessboard
public import GibbsMeasure.Specification.ComparisonState

/-!
# The folded law of a law reflection positive at parallel faces

The torus part of the proof of YM4/LP `lp:lem-fold-domination` after the chessboard
(`YM4/LP/YM4_LP.tex` L1058–1087, upstream `58f1e2e`), stated once for a finite law `μ` of a
random field `S → E` and the faces `θ k` of `FaceChessboard` (`θ a θ b θ c = θ (a - b + c)`,
`θ M = θ 0`): the folded sum `S_f = faceFoldSum (θ 0) (θ 1) M s` of a bounded real observable `s`
of the slab `0`, the folded law `μ.tilted (t S_f)` and LP's pressure bound.

* `reflObsAut_wallCopy_of_faces`, `re_wallCopy_toFun_of_faces`: the face `w` maps the copy into
  the slab `z` to the copy into the mirror slab `2w - 1 - z`.
* `faceFoldSum_toFun_of_faces`: **`S_f` is invariant under every face** (L1031–1033), and
  `faceFoldSum_eq_add_of_faces`: **`S_f = E + E ∘ θ_w`** at every face `w` (L1081–1083), `E` the
  copies into the `M` slabs above `w`, a bounded observable of their union
  (`measurable_sum_re_wallCopy_of_faces`).
* `IsReflectionPositiveOn.tilted`: tilting by `H + H ∘ θ`, `H` a bounded observable of `Λ`,
  preserves reflection positivity on `Λ` (the form of `IsReflectionPositive.tilted` with no
  finite part).
* **The folded law at a face** (L1081–1087): `measurePreserving_tilted_faceFoldSum_of_faces`
  (invariance) and `isReflectionPositiveOn_tilted_faceFoldSum_of_faces` (reflection positivity on
  every set containing the slabs above the face on which `μ` is reflection positive).
* **Equal means** (L1066–1068): `integral_faceFoldSum`, `∫ S_f dμ' = 2M ∫ s dμ'` for a finite law
  invariant under the faces `0`, `1`.
* **The pressure bound** (lp:eq-fold-pressure), torus part (L1058–1078):
  `log_integral_exp_faceFoldSum_le_of_faces`, `log μ(e^{t S_f}) ≤ 2M t μ_t(s)` (Jensen for the
  tilted law, `log_integral_exp_le_integral_tilted`, in place of LP's convexity argument
  `p_Γ(t) ≤ t p_Γ'(t)`), and with the chessboard (`integral_exp_sum_le_integral_exp_faceFoldSum`)
  `log_integral_exp_sum_le_of_faces`: `log μ(e^{t S_u}) ≤ 2M t μ_t(s)`.

Instance: the coordinate faces of the cubic tori (`LatticeGauge.FoldCoordinateSlab`). The
diagonal fold law of `LatticeGauge` (`ChessboardDiagonalSlab`, `log_integral_exp_diagFoldSum_le`)
is the same argument at the diagonal faces.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Set
open scoped ComplexConjugate ComplexOrder

namespace RandomField

variable {S E : Type*} [MeasurableSpace E]

/-! ### Tilting by a reflected source on a set of sites -/

section Tilt

variable {μ : Measure (S → E)} {θ : (S → E) → S → E}

/-- **Tilting by a reflected source preserves reflection positivity on a set**: if `μ` is
reflection positive at `θ` on the bounded observables of `Λ` and `f = H + H ∘ θ` a.e. with `H` a
bounded real observable of `Λ`, then `μ.tilted f` is reflection positive at `θ` on `Λ` (the weight
`e^{H + H ∘ θ}` is the reflected product of `e^H`; `IsReflectionPositive.tilted` is the form on
the finite parts of a half). -/
theorem IsReflectionPositiveOn.tilted [IsFiniteMeasure μ] {Λ : Set S}
    (h : IsReflectionPositiveOn μ θ Λ) {H : (S → E) → ℝ} (hH : Measurable[cylinderEvents Λ] H)
    {C : ℝ} (hC : ∀ F, |H F| ≤ C) {f : (S → E) → ℝ} (hf : f =ᵐ[μ] fun F ↦ H F + H (θ F)) :
    IsReflectionPositiveOn (μ.tilted f) θ Λ := by
  rw [tilted_congr hf]
  intro G hG ⟨CG, hCG⟩
  rw [integral_tilted]
  set Z := ∫ F, Real.exp (H F + H (θ F)) ∂μ
  set G' : (S → E) → ℂ := fun F ↦ (Real.exp (H F) : ℂ) * G F
  have hG' : Measurable[cylinderEvents Λ] G' :=
    (Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp hH)).mul hG
  have hbd : ∀ F, ‖G' F‖ ≤ Real.exp C * CG := fun F ↦ by
    simp only [G', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.2 (le_of_abs_le (hC F))) (hCG F) (norm_nonneg _)
      (Real.exp_pos _).le
  have hpos := h G' hG' ⟨_, hbd⟩
  have heq : ∀ F, (Real.exp (H F + H (θ F)) / Z) • (conj (G (θ F)) * G F) =
      ((Z⁻¹ : ℝ) : ℂ) * (conj (G' (θ F)) * G' F) := fun F ↦ by
    simp only [G', map_mul, Complex.conj_ofReal, Complex.real_smul, Real.exp_add, div_eq_mul_inv,
      Complex.ofReal_mul]
    ring
  simp_rw [heq]
  rw [integral_const_mul]
  refine mul_nonneg ?_ hpos
  exact_mod_cast inv_nonneg.2 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

end Tilt

/-! ### The copies of a bounded observable -/

section Copies

variable {θ₀ θ₁ : Transformation S E}

/-- The copies of a measurable observable by the reflections of two involutions are
measurable. -/
theorem measurable_wallCopy_reflObsAut (h₀ : θ₀ * θ₀ = 1) (h₁ : θ₁ * θ₁ = 1) (j i : ℤ)
    {x : (S → E) → ℂ} (hx : Measurable x) :
    Measurable (wallCopy (reflObsAut θ₀) (reflObsAut θ₁) j i x) := by
  have hR : ∀ θ : Transformation S E, ∀ x : (S → E) → ℂ, Measurable x →
      Measurable (reflObsAut θ x) := fun θ x hx ↦
    Complex.continuous_conj.measurable.comp (hx.comp θ.measurable_toFun)
  exact wallCopy_induction (fun g ↦ ∀ x : (S → E) → ℂ, Measurable x → Measurable (g x))
    (fun _ hx ↦ hx) (fun a b ha hb x hx ↦ by rw [MulAut.mul_apply]; exact ha _ (hb x hx))
    (reflObsAut_mul_self h₀) (reflObsAut_mul_self h₁) (hR θ₀) (hR θ₁) j i x hx

/-- The copies of an observable bounded by `C` by the reflections of two involutions are bounded
by `C`. -/
theorem norm_wallCopy_reflObsAut_apply_le (h₀ : θ₀ * θ₀ = 1) (h₁ : θ₁ * θ₁ = 1) (j i : ℤ)
    {x : (S → E) → ℂ} {C : ℝ} (hC : ∀ U, ‖x U‖ ≤ C) (U : S → E) :
    ‖wallCopy (reflObsAut θ₀) (reflObsAut θ₁) j i x U‖ ≤ C := by
  have hR : ∀ θ : Transformation S E, ∀ x : (S → E) → ℂ, (∀ U, ‖x U‖ ≤ C) →
      ∀ U, ‖reflObsAut θ x U‖ ≤ C := fun θ x hx U ↦ by
    rw [reflObsAut_apply, Complex.norm_conj]
    exact hx _
  exact wallCopy_induction (fun g ↦ ∀ x : (S → E) → ℂ, (∀ U, ‖x U‖ ≤ C) → ∀ U, ‖g x U‖ ≤ C)
    (fun _ hx ↦ hx) (fun a b ha hb x hx ↦ by rw [MulAut.mul_apply]; exact ha _ (hb x hx))
    (reflObsAut_mul_self h₀) (reflObsAut_mul_self h₁) (hR θ₀) (hR θ₁) j i x hC U

/-- The folded sum of a measurable observable is measurable. -/
theorem measurable_faceFoldSum (h₀ : θ₀ * θ₀ = 1) (h₁ : θ₁ * θ₁ = 1) (M : ℕ) [NeZero M]
    {s : (S → E) → ℝ} (hsm : Measurable s) : Measurable (faceFoldSum θ₀ θ₁ M s) :=
  Finset.measurable_sum _ fun _ _ ↦ Complex.measurable_re.comp
    (measurable_wallCopy_reflObsAut h₀ h₁ _ _ (Complex.measurable_ofReal.comp hsm))

/-- The folded sum of an observable bounded by `C` is bounded by `2MC`. -/
theorem abs_faceFoldSum_le (h₀ : θ₀ * θ₀ = 1) (h₁ : θ₁ * θ₁ = 1) (M : ℕ) [NeZero M]
    {s : (S → E) → ℝ} {C : ℝ} (hC : ∀ U, |s U| ≤ C) (U : S → E) :
    |faceFoldSum θ₀ θ₁ M s U| ≤ 2 * M * C := by
  have hb : ∀ U, ‖((s U : ℝ) : ℂ)‖ ≤ C := fun U ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC U
  calc |faceFoldSum θ₀ θ₁ M s U|
      ≤ ∑ z : ZMod (2 * M), |(wallCopy (reflObsAut θ₀) (reflObsAut θ₁) 0 (z.val : ℤ)
          (fun U ↦ (s U : ℂ)) U).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : ZMod (2 * M), C := Finset.sum_le_sum fun z _ ↦ (Complex.abs_re_le_norm _).trans
        (norm_wallCopy_reflObsAut_apply_le h₀ h₁ _ _ hb U)
    _ = 2 * M * C := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-- **The real parts of the expectations of the copies agree** for a law invariant under two
involutions (a copy is a word in the reflections `F ↦ conj (F ∘ θ)`). -/
theorem re_integral_wallCopy_reflObsAut {μ' : Measure (S → E)} (h₀ : θ₀ * θ₀ = 1)
    (h₁ : θ₁ * θ₁ = 1) (hμ₀ : MeasurePreserving θ₀.toFun μ' μ')
    (hμ₁ : MeasurePreserving θ₁.toFun μ' μ') (j i : ℤ) (x : (S → E) → ℂ) :
    (∫ U, wallCopy (reflObsAut θ₀) (reflObsAut θ₁) j i x U ∂μ').re = (∫ U, x U ∂μ').re := by
  have hR : ∀ θ : Transformation S E, MeasurePreserving θ.toFun μ' μ' →
      ∀ x : (S → E) → ℂ, (∫ U, reflObsAut θ x U ∂μ').re = (∫ U, x U ∂μ').re := fun θ hθ x ↦ by
    simp only [reflObsAut_apply]
    rw [integral_conj, Complex.conj_re,
      show ∫ U, x (θ.toFun U) ∂μ' = ∫ U, x U ∂μ' from
        MeasurePreserving.integral_comp' (f := θ.toMeasurableEquiv) hθ x]
  exact wallCopy_induction (fun g ↦ ∀ x : (S → E) → ℂ,
      (∫ U, g x U ∂μ').re = (∫ U, x U ∂μ').re) (fun _ ↦ rfl)
    (fun a b ha hb x ↦ by rw [MulAut.mul_apply, ha, hb]) (reflObsAut_mul_self h₀)
    (reflObsAut_mul_self h₁) (hR θ₀ hμ₀) (hR θ₁ hμ₁) j i x

/-- **YM4/LP L1066–1068: the `2M` terms of the folded sum have the same mean** under a finite law
invariant under the two faces: `∫ S_f dμ' = 2M ∫ s dμ'`. -/
theorem integral_faceFoldSum {μ' : Measure (S → E)} [IsFiniteMeasure μ'] (h₀ : θ₀ * θ₀ = 1)
    (h₁ : θ₁ * θ₁ = 1) (hμ₀ : MeasurePreserving θ₀.toFun μ' μ')
    (hμ₁ : MeasurePreserving θ₁.toFun μ' μ') (M : ℕ) [NeZero M] {s : (S → E) → ℝ}
    (hsm : Measurable s) {C : ℝ} (hC : ∀ U, |s U| ≤ C) :
    ∫ U, faceFoldSum θ₀ θ₁ M s U ∂μ' = 2 * M * ∫ U, s U ∂μ' := by
  have hb : ∀ U, ‖((s U : ℝ) : ℂ)‖ ≤ C := fun U ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC U
  have hint : ∀ z : ZMod (2 * M), Integrable (wallCopy (reflObsAut θ₀) (reflObsAut θ₁) 0
      (z.val : ℤ) (fun U ↦ (s U : ℂ))) μ' := fun z ↦
    Integrable.of_bound (measurable_wallCopy_reflObsAut h₀ h₁ _ _
      (Complex.measurable_ofReal.comp hsm)).aestronglyMeasurable C
      (ae_of_all _ (norm_wallCopy_reflObsAut_apply_le h₀ h₁ _ _ hb))
  unfold faceFoldSum
  rw [integral_finsetSum _ fun z _ ↦ by exact (hint z).re]
  have hre : ∀ z : ZMod (2 * M), ∫ U, (wallCopy (reflObsAut θ₀) (reflObsAut θ₁) 0 (z.val : ℤ)
      (fun U ↦ (s U : ℂ)) U).re ∂μ' = ∫ U, s U ∂μ' := fun z ↦ by
    have h := Complex.reCLM.integral_comp_comm (hint z)
    simp only [Complex.reCLM_apply] at h
    rw [h, re_integral_wallCopy_reflObsAut h₀ h₁ hμ₀ hμ₁, integral_complex_ofReal,
      Complex.ofReal_re]
  simp only [hre, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

end Copies

/-! ### The folded sum at the faces -/

section Faces

variable {θ : ℤ → Transformation S E}

/-- **A face reflects the copies**: the reflection in the face `w` maps the copy from the slab `j`
into the slab `z` to the copy into the mirror slab `2w - 1 - z`. -/
theorem reflObsAut_wallCopy_of_faces (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ}
    [NeZero M] (hM : θ M = θ 0) (w z : ZMod (2 * M)) (j : ℤ) (x : (S → E) → ℂ) :
    reflObsAut (θ (w.val : ℤ))
        (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) j (z.val : ℤ) x) =
      wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) j ((2 * w - 1 - z).val : ℤ) x := by
  have hdz : 2 * (M : ℤ) ∣ (2 * (w.val : ℤ) - 1 - z.val) - ((2 * w - 1 - z).val : ℤ) := by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ((2 * w - 1 - z).val : ℤ)
      (2 * (w.val : ℤ) - 1 - z.val) (2 * M)).1 (by
        simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
          ZMod.natCast_zmod_val])
    exact_mod_cast h
  rw [← wallReflect_reflObsAut_of_faces θ hθ, ← MulAut.mul_apply,
    wallReflect_mul_wallCopy (reflObsAut_mul_self (mul_self_of_faces θ hθ 0))
      (reflObsAut_mul_self (mul_self_of_faces θ hθ 1)),
    ← wallCopy_eq_of_dvd_right (pow_eq_one_of_faces θ hθ hM) _ hdz]

/-- **A face permutes the real copies**: the copy into the slab `z`, read on the field reflected
in the face `w`, has the real part of the copy into the mirror slab `2w - 1 - z`. -/
theorem re_wallCopy_toFun_of_faces (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ}
    [NeZero M] (hM : θ M = θ 0) (w z : ZMod (2 * M)) (j : ℤ) (x : (S → E) → ℂ) (U : S → E) :
    (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) j (z.val : ℤ) x
        ((θ (w.val : ℤ)).toFun U)).re =
      (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) j ((2 * w - 1 - z).val : ℤ) x U).re := by
  rw [← reflObsAut_wallCopy_of_faces hθ hM w z j x, reflObsAut_apply, Complex.conj_re]

/-- **The folded sum is invariant under every face** (YM4/LP L1031–1033: "invariant under `Q_f`
and all face reflections"). -/
theorem faceFoldSum_toFun_of_faces (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ}
    [NeZero M] (hM : θ M = θ 0) (s : (S → E) → ℝ) (w : ZMod (2 * M)) (U : S → E) :
    faceFoldSum (θ 0) (θ 1) M s ((θ (w.val : ℤ)).toFun U) = faceFoldSum (θ 0) (θ 1) M s U := by
  unfold faceFoldSum
  simp only [re_wallCopy_toFun_of_faces hθ hM w]
  exact Fintype.sum_equiv (Equiv.subLeft (2 * w - 1)) _ _ fun _ ↦ rfl

/-- **The folded sum is `E + E ∘ θ_w` at every face** (YM4/LP L1081–1083: "at each pair of opposite
slab faces the folded exponent has the form `E + θE`"), `E` the real copies into the `M` slabs
above the face `w`. -/
theorem faceFoldSum_eq_add_of_faces (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ}
    [NeZero M] (hM : θ M = θ 0) (s : (S → E) → ℝ) (w : ZMod (2 * M)) (U : S → E) :
    faceFoldSum (θ 0) (θ 1) M s U =
      ∑ z ∈ wallHalf M w, (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ)
        (fun U ↦ (s U : ℂ)) U).re +
      ∑ z ∈ wallHalf M w, (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ)
        (fun U ↦ (s U : ℂ)) ((θ (w.val : ℤ)).toFun U)).re := by
  simp only [re_wallCopy_toFun_of_faces hθ hM w]
  unfold faceFoldSum
  rw [← Finset.sum_add_sum_compl (wallHalf M w)]
  congr 1
  refine (Finset.sum_nbij' (fun z ↦ 2 * w - 1 - z) (fun z ↦ 2 * w - 1 - z) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) (fun z _ ↦ by ring) (fun z _ ↦ by ring) (fun z _ ↦ rfl)).symm
  · rw [Finset.mem_compl, mem_wallHalf]
    exact fun h ↦ (val_sub_lt_iff_reflect w z).1 h (mem_wallHalf.1 hz)
  · rw [Finset.mem_compl, mem_wallHalf] at hz
    rw [mem_wallHalf]
    exact (val_sub_lt_iff_reflect w z).2 hz

/-- A bounded real observable of `A` is a bounded complex observable of `A`. -/
theorem ofReal_mem_boundedObservables {A : Set S} {s : (S → E) → ℝ}
    (hsm : Measurable[cylinderEvents A] s) {C : ℝ} (hC : ∀ U, |s U| ≤ C) :
    (fun U ↦ (s U : ℂ)) ∈ boundedObservables (E := E) A :=
  ⟨Complex.measurable_ofReal.comp hsm, C, fun U ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC U⟩

variable {slab : ℤ → Set S}

/-- **The real copies of a bounded observable of the slab `0` into a set `T` of slabs** sum to a
bounded real observable of the union of those slabs. -/
theorem measurable_sum_re_wallCopy_of_faces (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c))
    (hslab₀ : ∀ j, (θ 0).sites ⁻¹' slab j ⊆ slab (-1 - j))
    (hslab₁ : ∀ j, (θ 1).sites ⁻¹' slab j ⊆ slab (1 - j)) {M : ℕ} [NeZero M]
    {x : (S → E) → ℂ} (hx : x ∈ boundedObservables (E := E) (slab 0))
    (T : Finset (ZMod (2 * M))) :
    Measurable[cylinderEvents (⋃ z ∈ T, slab (z.val : ℤ))] (fun U ↦ ∑ z ∈ T,
        (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ) x U).re) ∧
      ∃ C, ∀ U, |∑ z ∈ T,
        (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ) x U).re| ≤ C := by
  have hmem : ∑ z ∈ T, wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ) x ∈
      boundedObservables (E := E) (⋃ z ∈ T, slab (z.val : ℤ)) :=
    Submodule.sum_mem _ fun z hz ↦ boundedObservables_mono
      (Finset.subset_set_biUnion_of_mem (f := fun z : ZMod (2 * M) ↦ slab (z.val : ℤ)) hz)
      (wallCopy_mem_boundedObservables_of_faces hθ hslab₀ hslab₁ 0 _ hx)
  obtain ⟨hm, C, hC⟩ := hmem
  have he : ∀ U, ∑ z ∈ T, (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ) x U).re =
      ((∑ z ∈ T, wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ) x) U).re :=
    fun U ↦ by rw [Finset.sum_apply, Complex.re_sum]
  refine ⟨?_, C, fun U ↦ ?_⟩
  · rw [show (fun U ↦ ∑ z ∈ T,
        (wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ) x U).re) =
        fun U ↦ ((∑ z ∈ T, wallCopy (reflObsAut (θ 0)) (reflObsAut (θ 1)) 0 (z.val : ℤ) x)
          U).re from funext he]
    exact Complex.measurable_re.comp hm
  · rw [he]
    exact (Complex.abs_re_le_norm _).trans (hC U)

variable {μ : Measure (S → E)}

/-- **YM4/LP L1086–1087: the folded law is invariant under every face** ("its reflection
invariance follows from the same decomposition and invariance of the unperturbed measure"):
`μ.tilted (t S_f)` is invariant under the face `w` when `μ` is. -/
theorem measurePreserving_tilted_faceFoldSum_of_faces
    (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ} [NeZero M] (hM : θ M = θ 0)
    {w : ZMod (2 * M)} (hinv : MeasurePreserving (θ (w.val : ℤ)).toFun μ μ)
    {s : (S → E) → ℝ} (hsm : Measurable s) (t : ℝ) :
    MeasurePreserving (θ (w.val : ℤ)).toFun
      (μ.tilted fun U ↦ t * faceFoldSum (θ 0) (θ 1) M s U)
      (μ.tilted fun U ↦ t * faceFoldSum (θ 0) (θ 1) M s U) :=
  hinv.tilted ((measurable_faceFoldSum (mul_self_of_faces θ hθ 0) (mul_self_of_faces θ hθ 1) M
    hsm).const_mul t) fun U ↦ by rw [faceFoldSum_toFun_of_faces hθ hM s w U]

/-- **YM4/LP L1081–1086: reflection positivity of the folded law at every face**: at the face
`w` the folded exponent is `t E + t E ∘ θ_w`, `E` a bounded observable of the slabs above `w`
(`faceFoldSum_eq_add_of_faces`), so for every set `Λ` containing those slabs on which `μ` is
reflection positive at `θ_w`, so is `μ.tilted (t S_f)` (`IsReflectionPositiveOn.tilted`). -/
theorem isReflectionPositiveOn_tilted_faceFoldSum_of_faces [IsFiniteMeasure μ]
    (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ} [NeZero M] (hM : θ M = θ 0)
    (hslab₀ : ∀ j, (θ 0).sites ⁻¹' slab j ⊆ slab (-1 - j))
    (hslab₁ : ∀ j, (θ 1).sites ⁻¹' slab j ⊆ slab (1 - j)) {w : ZMod (2 * M)} {Λ : Set S}
    (hpos : IsReflectionPositiveOn μ (θ (w.val : ℤ)).toFun Λ)
    (hΛ : ⋃ z ∈ wallHalf M w, slab (z.val : ℤ) ⊆ Λ) {s : (S → E) → ℝ}
    (hsm : Measurable[cylinderEvents (slab 0)] s) {C : ℝ} (hC : ∀ U, |s U| ≤ C) (t : ℝ) :
    IsReflectionPositiveOn (μ.tilted fun U ↦ t * faceFoldSum (θ 0) (θ 1) M s U)
      (θ (w.val : ℤ)).toFun Λ := by
  obtain ⟨hE, C', hC'⟩ := measurable_sum_re_wallCopy_of_faces hθ hslab₀ hslab₁
    (ofReal_mem_boundedObservables hsm hC) (wallHalf M w)
  refine hpos.tilted ((hE.mono (cylinderEvents_mono hΛ) le_rfl).const_mul t) (C := |t| * C')
    (fun U ↦ ?_) (ae_of_all _ fun U ↦ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC' U) (abs_nonneg t)
  · dsimp only
    rw [faceFoldSum_eq_add_of_faces hθ hM s w U]
    ring

/-- **YM4/LP (lp:eq-fold-pressure), the torus bound on the folded side** (L1058–1078):
`log μ(e^{t S_f}) ≤ t μ_t(S_f) = 2M t μ_t(s)`, `μ_t = μ.tilted (t S_f)` the folded law, for a
probability law invariant under the faces `0`, `1`. LP derives `p_Γ(t) ≤ t p_Γ'(t)` from
convexity and `p_Γ(0) = 0`; here it is Jensen's inequality for the tilted law
(`log_integral_exp_le_integral_tilted`), the same bound without differentiation, and the `2M`
terms have the same mean under the folded law (`integral_faceFoldSum`, the folded law being
invariant under the faces `0`, `1`, `measurePreserving_tilted_faceFoldSum_of_faces`). -/
theorem log_integral_exp_faceFoldSum_le_of_faces [IsProbabilityMeasure μ]
    (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ} [NeZero M] (hM : θ M = θ 0)
    (h₀ : MeasurePreserving (θ 0).toFun μ μ) (h₁ : MeasurePreserving (θ 1).toFun μ μ)
    {s : (S → E) → ℝ} (hsm : Measurable s) {C : ℝ} (hC : ∀ U, |s U| ≤ C) (t : ℝ) :
    Real.log (∫ U, Real.exp (t * faceFoldSum (θ 0) (θ 1) M s U) ∂μ) ≤
      t * (2 * M) * ∫ U, s U ∂(μ.tilted fun U ↦ t * faceFoldSum (θ 0) (θ 1) M s U) := by
  have hθ₀ := mul_self_of_faces θ hθ 0
  have hθ₁ := mul_self_of_faces θ hθ 1
  have hJ := log_integral_exp_le_integral_tilted (μ := μ)
    (f := fun U ↦ t * faceFoldSum (θ 0) (θ 1) M s U)
    ((measurable_faceFoldSum hθ₀ hθ₁ M hsm).const_mul t) (C := |t| * (2 * M * C)) fun U ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_faceFoldSum_le hθ₀ hθ₁ M hC U) (abs_nonneg t)
  have hw₀ := measurePreserving_tilted_faceFoldSum_of_faces hθ hM (w := 0)
    (by rwa [ZMod.val_zero, Nat.cast_zero]) hsm t
  have hw₁ := measurePreserving_tilted_faceFoldSum_of_faces hθ hM (w := 1)
    (by rwa [ZMod.val_one'' (by have := NeZero.ne M; omega), Nat.cast_one]) hsm t
  rw [ZMod.val_zero, Nat.cast_zero] at hw₀
  rw [ZMod.val_one'' (by have := NeZero.ne M; omega), Nat.cast_one] at hw₁
  have hmean := integral_faceFoldSum hθ₀ hθ₁ hw₀ hw₁ M hsm hC
  calc _ ≤ _ := hJ
    _ = t * ∫ U, faceFoldSum (θ 0) (θ 1) M s U
        ∂(μ.tilted fun U ↦ t * faceFoldSum (θ 0) (θ 1) M s U) := integral_const_mul _ _
    _ = _ := by rw [hmean]; ring

/-- **YM4/LP (lp:eq-fold-pressure), the torus inequalities** `log Z_u(t) ≤ log Z_f(t) ≤
2M t μ_t(s)` (L1035–1078), for a probability law reflection positive at every face on the slabs
above it and invariant under the faces and translations `τ c` conjugating the faces and carrying
the slab `0` to the slab `c` (the hypotheses of the chessboard
`integral_exp_sum_le_integral_exp_faceFoldSum`): for a bounded real observable `s` of the slab
`0`, `log μ(exp (t ∑_z s ∘ τ_z⁻¹)) ≤ 2M t μ_t(s)`, `μ_t` the folded law. -/
theorem log_integral_exp_sum_le_of_faces [IsProbabilityMeasure μ]
    (hθ : ∀ a b c, θ a * θ b * θ c = θ (a - b + c)) {M : ℕ} [NeZero M] (hM : θ M = θ 0)
    (hinv : ∀ w : ZMod (2 * M), MeasurePreserving (θ (w.val : ℤ)).toFun μ μ)
    (hslab₀ : ∀ j, (θ 0).sites ⁻¹' slab j ⊆ slab (-1 - j))
    (hslab₁ : ∀ j, (θ 1).sites ⁻¹' slab j ⊆ slab (1 - j))
    (hpos : ∀ w : ZMod (2 * M), IsReflectionPositiveOn μ (θ (w.val : ℤ)).toFun
      (⋃ z ∈ wallHalf M w, slab (z.val : ℤ)))
    {τ : ℤ → Transformation S E} (hτθ : ∀ c k, τ c * θ k * (τ c)⁻¹ = θ (k + c))
    (hτμ : ∀ c, MeasurePreserving (τ c).toFun μ μ)
    (hτslab : ∀ c, (τ c)⁻¹.sites ⁻¹' slab 0 ⊆ slab c)
    {s : (S → E) → ℝ} (hsm : Measurable[cylinderEvents (slab 0)] s) {C : ℝ}
    (hC : ∀ U, |s U| ≤ C) (t : ℝ) :
    Real.log (∫ U, Real.exp (t * ∑ z : ZMod (2 * M), s ((τ (z.val : ℤ))⁻¹.toFun U)) ∂μ) ≤
      t * (2 * M) * ∫ U, s U ∂(μ.tilted fun U ↦ t * faceFoldSum (θ 0) (θ 1) M s U) := by
  have hsm' : Measurable s := hsm.mono cylinderEvents_le_pi le_rfl
  have hb : ∀ U, ‖Real.exp (t * ∑ z : ZMod (2 * M), s ((τ (z.val : ℤ))⁻¹.toFun U))‖ ≤
      Real.exp (|t| * ∑ _z : ZMod (2 * M), C) := fun U ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun z _ ↦ hC _)) (abs_nonneg t)
  have hZ := integral_exp_pos (μ := μ) (Integrable.of_bound (Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun z _ ↦ hsm'.comp (τ _)⁻¹.measurable_toFun).const_mul
      t)).aestronglyMeasurable _ (ae_of_all _ hb))
  have h₀ := hinv 0
  have h₁ := hinv 1
  rw [ZMod.val_zero, Nat.cast_zero] at h₀
  rw [ZMod.val_one'' (by have := NeZero.ne M; omega), Nat.cast_one] at h₁
  exact (Real.log_le_log hZ (integral_exp_sum_le_integral_exp_faceFoldSum hθ hM hinv hslab₀
    hslab₁ hpos hτθ hτμ hτslab hsm hC t)).trans
    (log_integral_exp_faceFoldSum_le_of_faces hθ hM h₀ h₁ hsm' hC t)

end Faces

end RandomField
