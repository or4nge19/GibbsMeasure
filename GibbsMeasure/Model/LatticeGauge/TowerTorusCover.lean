/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerTranslation
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLoops
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube

/-!
# The constant curvature background and the block average under finite torus covers

For `M ∣ M'` the reduction `Abelian.torusReduce : (ℤ/M')^ι → (ℤ/M)^ι` of the sites is a cover of
tori. Under link quantization the constant curvature field of the torus is the field of the cover
`ℤ^ι` read at any lift, so the field of the larger torus is the pullback of the field of the
smaller one; and the one-step coordinate commutes with the pullback, as the block average does
(`torusBlockAverageMap_comp_torusReduce`, `levelField_comp_torusReduce`, `MultiscaleCover`):

* `lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong`: if `θ` is link quantized along
  `t₀` on `(ℤ/M)^ι`, then `exp (i T t₀)`, `T = torusCurvatureField M θ c 0`, at the class of a
  link of `ℤ^ι` is `exp (i B_{θ,c} t₀)`, `B_{θ,c}(x, μ) = θ(x, e_μ) + c_μ` (the transition gauge of
  `lineField_torusCurvatureField_torusCast` has a trivial exponential);
* `IsLinkQuantizedAlong.mul`: link quantization on `(ℤ/M)^ι` gives it on `(ℤ/mM)^ι`;
* `lineField_torusCurvatureField_torusReduce`: for `M ∣ M'` and link quantization on `(ℤ/M)^ι`,
  the field of side `M'` is the pullback of the field of side `M` along the reduction;
* `stepCoord_comp_torusReduce`: for `N ∣ P` the one-step coordinate `stepCoord` on `(ℤ/P)^ι` of
  the pullbacks of a background and of a field of `(ℤ/LN)^ι` is the coordinate at the reduced
  coarse link;
* `stepAverageDeriv_comp_torusReduce`: so the linearised one-step average `stepAverageDeriv` at the
  pulled-back background, applied to a pulled-back field and read at a coarse link `c`, is the
  linearised average of the field read at the reduced link, where the coordinate of `c` at the
  pulled-back background is differentiable at `0` (the chain rule; a regime premise);
* `exists_stepAverageDeriv_comp_torusReduce_of_loops`: that premise holds when the loops of the
  double-contour average at the reduced link are within a radius `r > 0` of `1`
  (`exists_analyticAt_stepCoord_apply_of_loops`);
* `eq_of_torusReduce_eq_of_torusBlockIndex_mem`: for `N ∣ P`, `2 ≤ N`, two sites of one fibre of the
  reduction whose blocks lie in the pair `{c, c + e_μ}` of a coarse link coincide;
* `stepAverageDeriv_single_comp_torusReduce`: **the entries**: for `2 ≤ N` and a fine link `l` whose
  site lies in a block of the coarse link `c`, the linearised average at the pulled-back
  background of `δ_l x`, read at `c`, is the linearised average of `δ_{π l} x` at the reduced link
  (the pullback of `δ_{π l} x` is the sum over the fibre, of which `c` reads only `δ_l x`).

At `M = L^K N`, `M' = L^K N'` with `N ∣ N'` these compare the backgrounds
`curvatureBackground L N' K t₀ θ c s` and `curvatureBackground L N K t₀ θ c s` at a flux `s` link
quantized on the smaller finest torus. The step matrices and the composed constraint of the
Gaussian towers intertwine the pullbacks, and the entries of the composed constraint near a link
agree (`TowerMatrixCover`); the axial slices and the Hessian matrix under the cover are in
`TowerMatrixCover` (`sum_filter_sum_filter_transpose_levelAxialSlice_mul_self_torusReduce`,
`sum_filter_sum_filter_towerHessianMatrix_torusReduce`,
`exists_mapDomain_valMinAbs_blockChart_torusReduce`).
-/

@[expose] public section

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [DecidableEq ι]

/-- **Under link quantization the torus field is the field of the cover**: if `θ` is link
quantized along `t₀` on `(ℤ/M)^ι` (`IsLinkQuantizedAlong`), then at the class of every link of
`ℤ^ι` the field `exp (i T t₀)`, `T = torusCurvatureField M θ c 0`, is the constant curvature field
`exp (i B_{θ,c} t₀)` of the cover, with no gauge transformation: the transition gauge
`θ(z - z̃, z̃)`, `z - z̃ ∈ M ℤ^ι`, has a trivial exponential
(`lineField_torusCurvatureField_torusCast`). -/
theorem lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong {M : ℕ} [NeZero M]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A} (hq : IsLinkQuantizedAlong M θ t₀)
    (c : ι → ℝ) (l : LatticeLink (ι → ℤ) ι) :
    lineField t₀ (torusCurvatureField M θ c 0) ⟨ZMod.torusCast M l.site, l.dir⟩ =
      lineField t₀ (linearCurvatureField θ c) l := by
  have hG : ∀ z : ι → ℤ, selfAdjoint.expUnitary (transitionGauge M θ 0 z • t₀) = 1 := by
    intro z
    have e : z - ZMod.torusLift (ZMod.torusCast M z) = (M : ℤ) • fun i ↦ z i / M :=
      sub_eq_iff_eq_add'.2 (ZMod.eq_torusLift_torusCast_add_smul M z)
    rw [transitionGauge, AddMonoidHom.zero_apply, add_zero, e]
    exact (hq _ _).1
  have hneg : ∀ a : ℝ, selfAdjoint.expUnitary (a • t₀) = 1 →
      selfAdjoint.expUnitary ((-a) • t₀) = 1 := by
    intro a ha
    have h := expUnitary_smul_add t₀ a (-a)
    rw [add_neg_cancel, zero_smul, selfAdjoint.expUnitary_zero, ha, one_mul] at h
    exact h.symm
  rw [lineField_torusCurvatureField_torusCast hq.isFluxQuantizedAlong c 0 l]
  simp only [lineField]
  rw [show (linearCurvatureField θ c - Abelian.gradient (Pi.single · 1)
      (transitionGauge M θ 0)) l = linearCurvatureField θ c l + (transitionGauge M θ 0 l.site +
        -transitionGauge M θ 0 (l.target (Pi.single · 1))) by
    rw [Pi.sub_apply, Abelian.gradient_apply]
    ring]
  rw [expUnitary_smul_add, expUnitary_smul_add, hG, hneg _ (hG _), mul_one, mul_one]

omit [DecidableEq ι] in
/-- **Link quantization passes to the multiples of the side**: if `θ` is link quantized along
`t₀` on `(ℤ/M)^ι`, it is link quantized along `t₀` on `(ℤ/mM)^ι` (as
`MagneticKernel.IsTorusQuantized.mul` for the scalar phases). -/
theorem IsLinkQuantizedAlong.mul {M : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A}
    (hq : IsLinkQuantizedAlong M θ t₀) (m : ℕ) : IsLinkQuantizedAlong (m * M) θ t₀ := by
  intro v w
  have e : ((m * M : ℕ) : ℤ) • v = (M : ℤ) • ((m : ℤ) • v) := by
    rw [smul_smul, Nat.cast_mul, mul_comm]
  rw [e]
  exact hq _ _

/-- **The torus field is the pullback of the torus field of a smaller side**: if `M ∣ M'` and `θ`
is link quantized along `t₀` on `(ℤ/M)^ι`, then the field `exp (i T t₀)`,
`T = torusCurvatureField M' θ c 0`, on `(ℤ/M')^ι` is the pullback of the field of side `M` along
the reduction `Abelian.torusReduce` of the sites: both are the field of the cover
(`lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong`, `IsLinkQuantizedAlong.mul`). -/
theorem lineField_torusCurvatureField_torusReduce {M M' : ℕ} [NeZero M] [NeZero M']
    (h : M ∣ M') {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A}
    (hq : IsLinkQuantizedAlong M θ t₀) (c : ι → ℝ) (l : LatticeLink (ι → ZMod M') ι) :
    lineField t₀ (torusCurvatureField M θ c 0) ⟨Abelian.torusReduce ι h l.site, l.dir⟩ =
      lineField t₀ (torusCurvatureField M' θ c 0) l := by
  obtain ⟨x, μ⟩ := l
  have hq' : IsLinkQuantizedAlong M' θ t₀ := by
    obtain ⟨m, hm⟩ := h
    rw [hm, mul_comm]
    exact hq.mul m
  have hr : Abelian.torusReduce ι h x = ZMod.torusCast M (ZMod.torusLift x) := by
    funext a
    rw [Abelian.torusReduce_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.torusCast_apply,
      ZMod.torusLift_apply, Int.cast_natCast]
  have h₁ := lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong hq c
    ⟨ZMod.torusLift x, μ⟩
  have h₂ := lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong hq' c
    ⟨ZMod.torusLift x, μ⟩
  rw [ZMod.torusCast_torusLift] at h₂
  exact (congrArg (fun z ↦ lineField t₀ (torusCurvatureField M θ c 0) ⟨z, μ⟩) hr).trans
    (h₁.trans h₂.symm)

end LatticeGauge

namespace LatticeGauge

section Step

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The one-step coordinate commutes with the reduction of the tori**: for `N ∣ P`, the
coordinate on `(ℤ/P)^ι` of the pullbacks of a background `W` and of a field `Y` of `(ℤ/LN)^ι`
along the reduction of the fine tori is the coordinate of `W` and `Y` at the reduced coarse
link: the twisted field of the pullbacks is the pullback of the twisted field, and the block
average commutes with the reduction (`torusBlockAverageMap_comp_torusReduce`). -/
theorem stepCoord_comp_torusReduce {L N P : ℕ} [NeZero P] (h : N ∣ P)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod P) ι) :
    stepCoord L P (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
        (fun l ↦ Y ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      stepCoord L N W Y ⟨Abelian.torusReduce ι h c.site, c.dir⟩ := by
  have ht : twistField (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
      (fun l ↦ Y ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun l ↦ twistField W Y ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ :=
    rfl
  simp only [stepCoord]
  rw [ht, torusBlockAverageMap_comp_torusReduce h (twistField W Y),
    torusBlockAverageMap_comp_torusReduce h W]

/-- **The linearised one-step average commutes with the reduction of the tori**: for `N ∣ P`, if
the coordinate of the coarse link `c` of `(ℤ/P)^ι` at the pulled-back background is
differentiable at `0`, then the linearised average at the pulled-back background of a
pulled-back field, read at `c`, is the linearised average of the field read at the reduced link
(`stepCoord_comp_torusReduce`, the chain rule for the continuous linear pullback). The premise
`hd` is regime-dependent: it holds where the loops of the double-contour average at the reduced
link are near `1` (`exists_stepAverageDeriv_comp_torusReduce_of_loops`), together with the other
premises at the nonflat link quantized constant curvature backgrounds
(`exists_diagonal_nonflat_stepAverageDeriv_torusReduce`). -/
theorem stepAverageDeriv_comp_torusReduce {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
    (h : N ∣ P)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (c : LatticeLink (ι → ZMod P) ι)
    (hd : DifferentiableAt ℝ (fun Y ↦ stepCoord L P
      (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) Y c) 0)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :
    stepAverageDeriv L P (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
        (fun l ↦ Y ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      stepAverageDeriv L N W Y ⟨Abelian.torusReduce ι h c.site, c.dir⟩ := by
  have hcomp : (fun Y ↦ stepCoord L N W Y ⟨Abelian.torusReduce ι h c.site, c.dir⟩) =
      (fun Y ↦ stepCoord L P
        (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) Y c) ∘
        (fun (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A)
          (l : LatticeLink (ι → ZMod (L * P)) ι) ↦
            Y ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) := by
    funext Y
    exact (stepCoord_comp_torusReduce h W Y c).symm
  have hpull : HasFDerivAt (𝕜 := ℝ)
      (fun (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A)
        (l : LatticeLink (ι → ZMod (L * P)) ι) ↦
          Y ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
      (ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ selfAdjoint A)
          ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
      (0 : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :=
    (ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
      ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ selfAdjoint A)
        ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩).hasFDerivAt
  have hg : HasFDerivAt (𝕜 := ℝ) (fun Y ↦ stepCoord L P
      (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) Y c)
      (fderiv ℝ (fun Y ↦ stepCoord L P
        (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) Y c) 0)
      ((fun (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A)
        (l : LatticeLink (ι → ZMod (L * P)) ι) ↦
          Y ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) 0) :=
    hd.hasFDerivAt
  have key := HasFDerivAt.comp (𝕜 := ℝ)
    (E := LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A)
    (F := LatticeLink (ι → ZMod (L * P)) ι → selfAdjoint A) (G := selfAdjoint A)
    (0 : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) hg hpull
  rw [stepAverageDeriv_apply_eq_fderiv_apply, stepAverageDeriv_apply_eq_fderiv_apply, hcomp,
    key.fderiv]
  rfl

/-- **The linearised one-step average commutes with the reduction of the tori near the flat
field**: there is `r > 0` such that for `N ∣ P`, every background `W` of `(ℤ/LN)^ι` and every
coarse link `c` of `(ℤ/P)^ι` whose reduced link has the loops of the double-contour average of `W`
within `r` of `1`, the linearised average at the pulled-back background of a pulled-back field,
read at `c`, is the linearised average of the field read at the reduced link. The loops of the
pulled-back background at `c` are those of `W` at the reduced link (`pathHolonomy_comp_map`,
`Abelian.torusReduce_torusBlockCenter`), so the coordinate is analytic at `0`
(`exists_analyticAt_stepCoord_apply_of_loops`) and `stepAverageDeriv_comp_torusReduce` applies. -/
theorem exists_stepAverageDeriv_comp_torusReduce_of_loops {L : ℕ} [NeZero L] : ∃ r > 0,
    ∀ {N P : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (c : LatticeLink (ι → ZMod P) ι),
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W
          (torusBlockCenter L N (Abelian.torusReduce ι h c.site))
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) →
      ∀ Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A,
        stepAverageDeriv L P
            (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
            (fun l ↦ Y ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
          stepAverageDeriv L N W Y ⟨Abelian.torusReduce ι h c.site, c.dir⟩ := by
  obtain ⟨r, hr, H⟩ := exists_analyticAt_stepCoord_apply_of_loops (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun {N P} _ _ h W c hc Y ↦ stepAverageDeriv_comp_torusReduce h W c ?_ Y⟩
  refine (H (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c
    fun t ht ↦ ?_).differentiableAt
  rw [pathHolonomy_comp_map _ (Abelian.torusReduce_single _),
    Abelian.torusReduce_torusBlockCenter]
  exact hc t ht

end Step

section Separation

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Two sites of one fibre of the reduction whose blocks meet one coarse link coincide**: for
`N ∣ P` with `2 ≤ N`, if two sites of `(ℤ/LP)^ι` have the same image in `(ℤ/LN)^ι` and their
blocks (`torusBlockIndex`) lie in the pair `{c, c + e_μ}` of `(ℤ/P)^ι`, they are equal: the blocks
have the same image in `(ℤ/N)^ι` (`torusBlockIndex_torusReduce`), and `e_μ` does not vanish in
`(ℤ/N)^ι`; the offsets in the block are kept by the reduction
(`Abelian.torusBlockOffset_torusReduce`). -/
theorem eq_of_torusReduce_eq_of_torusBlockIndex_mem {L N P : ℕ} [NeZero L] [NeZero N]
    [NeZero P] (h : N ∣ P) (hN : 2 ≤ N) (c : ι → ZMod P) (μ : ι) {x x' : ι → ZMod (L * P)}
    (hx : torusBlockIndex L P x ∈ ({c, c + Pi.single μ 1} : Finset (ι → ZMod P)))
    (hx' : torusBlockIndex L P x' ∈ ({c, c + Pi.single μ 1} : Finset (ι → ZMod P)))
    (hπ : Abelian.torusReduce ι (mul_dvd_mul_left L h) x =
      Abelian.torusReduce ι (mul_dvd_mul_left L h) x') : x = x' := by
  have hb : Abelian.torusReduce ι h (torusBlockIndex L P x) =
      Abelian.torusReduce ι h (torusBlockIndex L P x') := by
    rw [← torusBlockIndex_torusReduce h, ← torusBlockIndex_torusReduce h, hπ]
  have he : Abelian.torusReduce ι h (Pi.single μ 1) ≠ 0 := by
    rw [Abelian.torusReduce_single]
    intro h0
    have h1 := congrFun h0 μ
    rw [Pi.single_eq_same, Pi.zero_apply, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
  have hbb : torusBlockIndex L P x = torusBlockIndex L P x' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with hx | hx <;> rcases hx' with hx' | hx'
    · rw [hx, hx']
    · rw [hx, hx', map_add] at hb
      exact absurd (add_eq_left.1 hb.symm) he
    · rw [hx, hx', map_add] at hb
      exact absurd (add_eq_left.1 hb) he
    · rw [hx, hx']
  have ho : torusBlockOffset L P x = torusBlockOffset L P x' := by
    rw [← Abelian.torusBlockOffset_torusReduce h, ← Abelian.torusBlockOffset_torusReduce h, hπ]
  rw [← torusBlockCenter_torusBlockIndex_add_torusBlockOffset x,
    ← torusBlockCenter_torusBlockIndex_add_torusBlockOffset x', hbb, ho]

end Separation

section Entries

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The entries of the linearised one-step average under the reduction of the tori**: for
`N ∣ P` with `2 ≤ N`, a coarse link `c` of `(ℤ/P)^ι` whose coordinate at the pulled-back background
is differentiable at `0`, and a fine link `l` whose site lies in a block of `c`, the linearised
average at the pulled-back background of the elementary field `δ_l x`, read at `c`, is the
linearised average of `δ_{π l} x` read at the reduced link. The pullback of `δ_{π l} x` is the sum
of the elementary fields of the fibre of `π l`; of these only `δ_l x` is read by `c`
(`stepAverageDeriv_apply_eq_zero`, `eq_of_torusReduce_eq_of_torusBlockIndex_mem`). The premise
`hd` is regime-dependent, discharged as for `stepAverageDeriv_comp_torusReduce`; `hN` and `hd` hold
together at the nonflat link quantized constant curvature backgrounds
(`exists_diagonal_nonflat_stepAverageDeriv_torusReduce`). -/
theorem stepAverageDeriv_single_comp_torusReduce {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
    (h : N ∣ P) (hN : 2 ≤ N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod P) ι)
    (hd : DifferentiableAt ℝ (fun Y ↦ stepCoord L P
      (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) Y c) 0)
    (l : LatticeLink (ι → ZMod (L * P)) ι)
    (hl : torusBlockIndex L P l.site ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod P))) (x : selfAdjoint A) :
    stepAverageDeriv L P (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
        (Pi.single l x) c =
      stepAverageDeriv L N W
        (Pi.single ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ x)
        ⟨Abelian.torusReduce ι h c.site, c.dir⟩ := by
  have hloc : stepAverageDeriv L P
      (fun l ↦ W ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
      ((fun l' : LatticeLink (ι → ZMod (L * P)) ι ↦
        (Pi.single (⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ :
          LatticeLink (ι → ZMod (L * N)) ι) x : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A)
          ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l'.site, l'.dir⟩) - Pi.single l x) c =
      0 := by
    refine stepAverageDeriv_apply_eq_zero fun l' h1 _ ↦ ?_
    by_cases he : (⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l'.site, l'.dir⟩ :
        LatticeLink (ι → ZMod (L * N)) ι) =
        ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩
    · obtain ⟨hs0, hd0⟩ := LatticeLink.mk.inj he
      have hs : l'.site = l.site :=
        eq_of_torusReduce_eq_of_torusBlockIndex_mem h hN c.site c.dir h1 hl hs0
      have hll : l' = l := by
        obtain ⟨s', d'⟩ := l'
        obtain ⟨s, d⟩ := l
        simp only at hs hd0
        rw [hs, hd0]
      subst hll
      simp
    · have hne : l' ≠ l := fun e ↦ he (by rw [e])
      rw [Pi.sub_apply, Pi.single_eq_of_ne he, Pi.single_eq_of_ne hne, sub_zero]
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at hloc
  rw [← hloc]
  exact stepAverageDeriv_comp_torusReduce h W c hd _

end Entries

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong

/-- info:
'LatticeGauge.IsLinkQuantizedAlong.mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsLinkQuantizedAlong.mul

/-- info:
'LatticeGauge.lineField_torusCurvatureField_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.lineField_torusCurvatureField_torusReduce

/-- info:
'LatticeGauge.stepCoord_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepCoord_comp_torusReduce

/-- info:
'LatticeGauge.stepAverageDeriv_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepAverageDeriv_comp_torusReduce

/-- info:
'LatticeGauge.exists_stepAverageDeriv_comp_torusReduce_of_loops' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_stepAverageDeriv_comp_torusReduce_of_loops

/-- info:
'LatticeGauge.eq_of_torusReduce_eq_of_torusBlockIndex_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_of_torusReduce_eq_of_torusBlockIndex_mem

/-- info:
'LatticeGauge.stepAverageDeriv_single_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepAverageDeriv_single_comp_torusReduce
