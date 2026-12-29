/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanDomain
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.LieExpMeanDet

/-!
# Fixed determinants along germs of the complex block average

At every matrix rank, the native contour and block means preserve fixed input determinants
locally along holomorphic families on their existing strict domain.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Linkwise equality of determinants implies equality of every transport determinant. -/
theorem det_coe_pathHolonomy_eq_of_det {X ι n R : Type*} [AddGroup X]
    [Fintype n] [DecidableEq n] [CommRing R] (e : ι → X)
    (U V : LatticeLink X ι → (Matrix n n R)ˣ)
    (h : ∀ l, (U l : Matrix n n R).det = (V l : Matrix n n R).det)
    (y : X) (w : List (ι × Bool)) :
    ((pathHolonomy e U y w : (Matrix n n R)ˣ) : Matrix n n R).det =
      ((pathHolonomy e V y w : (Matrix n n R)ˣ) : Matrix n n R).det := by
  let φ := Units.map (Matrix.detMonoidHom : Matrix n n R →* R)
  have he : φ ∘ U = φ ∘ V := funext fun l ↦ Units.ext (h l)
  have hu := map_pathHolonomy (e := e) U φ y w
  have hv := map_pathHolonomy (e := e) V φ y w
  exact congrArg Units.val ((hu.trans (congrArg (fun W ↦ pathHolonomy e W y w) he)).trans hv.symm)

variable {X ι n E : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι]
  [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Fixing the determinants of the links fixes the actual contour mean determinant locally,
on its strict diameter domain, without a restriction on the matrix rank. -/
theorem eventually_det_complexContourMean_eq
    (e : ι → X) (G : E → LatticeLink X ι → (Matrix n n ℂ)ˣ) {p : E}
    (hG : ∀ l, AnalyticAt ℂ (fun q ↦ (G q l : Matrix n n ℂ)) p)
    (hdet : ∀ᶠ q in 𝓝 p, ∀ l, (G q l : Matrix n n ℂ).det = (G p l : Matrix n n ℂ).det)
    (y : X) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e (G p) y Γ * (pathHolonomy e (G p) y Γ')⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    ∀ᶠ q in 𝓝 p, (complexContourMean e (G q) y m).det =
      (complexContourMean e (G p) y m).det := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun _ ↦ by simp only [Matrix.det_isEmpty]
  let j₀ : contourFamily m :=
    ⟨axialWord (univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
  have hdiam : ∀ᶠ q in 𝓝 p, ∀ Γ : contourFamily m,
      ‖((pathHolonomy e (G q) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        (↑(pathHolonomy e (G q) y j₀)⁻¹ : Matrix n n ℂ) - 1‖ ≤ 1 / 40 := by
    apply eventually_all.2
    intro Γ
    have ha := analyticAt_coe_pathHolonomy_units (e := e) hG y Γ
    have hb := analyticAt_coe_pathHolonomy_units (e := e) hG y j₀
    have hi : AnalyticAt ℂ (fun q ↦ Ring.inverse
        ((pathHolonomy e (G q) y j₀ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) p :=
      (analyticAt_inverse (𝕜 := ℂ) (pathHolonomy e (G p) y j₀)).comp_of_eq hb rfl
    have hc := (((ha.mul hi).continuousAt.sub_const (1 : Matrix n n ℂ)).norm)
    have he : ∀ᶠ q in 𝓝 p,
        ‖((pathHolonomy e (G q) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
          Ring.inverse ((pathHolonomy e (G q) y j₀ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ <
            1 / 40 := hc.eventually_lt continuousAt_const (by
      change ‖((pathHolonomy e (G p) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        Ring.inverse ((pathHolonomy e (G p) y j₀ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < _
      rw [Ring.inverse_unit]
      exact hd Γ Γ.2 j₀ j₀.2)
    filter_upwards [he] with q hq
    simpa only [Ring.inverse_unit] using hq.le
  apply Matrix.eventually_det_lieExpMean_top_eq_of_det
    (fun q (Γ : contourFamily m) ↦ pathHolonomy e (G q) y Γ) j₀
    (analyticAt_complexContourMean e G hG y m hd).continuousAt
    (fun Γ ↦ by simpa only [Units.val_mul] using (hd Γ Γ.2 j₀ j₀.2).le) hdiam
  filter_upwards [hdet] with q hq
  exact fun Γ ↦ det_coe_pathHolonomy_eq_of_det e (G q) (G p) hq y Γ

variable {L N : ℕ}

/-- Fixing each link determinant fixes the actual block average determinant locally on its
printed domain. This statement includes arbitrary complex backgrounds and matrix ranks. -/
theorem eventually_det_complexBlockAverage_eq
    (G : E → LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {p : E}
    (hG : ∀ l, AnalyticAt ℂ (fun q ↦ (G q l : Matrix n n ℂ)) p)
    (hdet : ∀ᶠ q in 𝓝 p, ∀ l, (G q l : Matrix n n ℂ).det = (G p l : Matrix n n ℂ).det)
    (c : LatticeLink (ι → ZMod N) ι)
    (hU : G p ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    ∀ᶠ q in 𝓝 p, (complexBlockAverage L N (G q) c : Matrix n n ℂ).det =
      (complexBlockAverage L N (G p) c : Matrix n n ℂ).det := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun _ ↦ by simp only [Matrix.det_isEmpty]
  have hlog : ∀ᶠ q in 𝓝 p, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      (seriesLog ℂ (complexBlockLoop (Pi.single · 1) L (G q)
        (torusBlockCenter L N c.site) c.dir m)).trace =
      (seriesLog ℂ (complexBlockLoop (Pi.single · 1) L (G p)
        (torusBlockCenter L N c.site) c.dir m)).trace := by
    apply (blockOffsets L : Finset (ι → ℤ)).finite_toSet.eventually_all.2
    intro m hm
    have hl := eventually_det_complexContourMean_eq (Pi.single · 1) G hG hdet
      (torusBlockCenter L N c.site) m (hU m hm).1
    have hr := eventually_det_complexContourMean_eq (Pi.single · 1) G hG hdet
      (torusBlockCenter L N c.site + L • (Pi.single c.dir 1)) m (hU m hm).2.1
    apply Matrix.eventually_trace_seriesLog_eq_of_det _
      (analyticAt_complexBlockLoop (Pi.single · 1) L G hG
        (torusBlockCenter L N c.site) c.dir m (by
          intro y hy
          rcases Set.mem_insert_iff.1 hy with rfl | hy
          · exact (hU m hm).1
          · rw [Set.mem_singleton_iff] at hy
            subst y
            exact (hU m hm).2.1)).continuousAt (hU m hm).2.2
    filter_upwards [hl, hr, hdet] with q hql hqr hqd
    have hpath := det_coe_pathHolonomy_eq_of_det (Pi.single · 1) (G q) (G p) hqd
    let b := pathHolonomy (Pi.single · 1) (G q) (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true))
    let b₀ := pathHolonomy (Pi.single · 1) (G p) (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true))
    have he : Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) b =
        Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) b₀ :=
      Units.ext (hpath _ _)
    have hi : (↑b⁻¹ : Matrix n n ℂ).det = (↑b₀⁻¹ : Matrix n n ℂ).det := by
      exact congrArg Units.val (congrArg Inv.inv he)
    have hri : (Ring.inverse (complexContourMean (Pi.single · 1) (G q)
        (torusBlockCenter L N c.site + L • (Pi.single c.dir 1)) m)).det =
        (Ring.inverse (complexContourMean (Pi.single · 1) (G p)
          (torusBlockCenter L N c.site + L • (Pi.single c.dir 1)) m)).det := by
      simpa only [← Matrix.nonsing_inv_eq_ringInverse, Matrix.det_nonsing_inv] using
        congrArg Ring.inverse hqr
    simp only [complexBlockLoop, Matrix.det_mul]
    exact congrArg₂ (fun x z : ℂ ↦ x * z)
      (congrArg₂ (fun x z : ℂ ↦ x * z)
        (congrArg₂ (fun x z : ℂ ↦ x * z) hql (hpath _ _)) hri) hi
  filter_upwards [hlog, hdet] with q hql hqd
  simp only [complexBlockAverage, Units.val_mul, coe_expUnit, Matrix.det_mul,
    Matrix.det_exp_l2Op, Matrix.trace_smul, Matrix.trace_sum,
    sum_congr rfl hql, det_coe_pathHolonomy_eq_of_det _ _ _ hqd]

end LatticeGauge
