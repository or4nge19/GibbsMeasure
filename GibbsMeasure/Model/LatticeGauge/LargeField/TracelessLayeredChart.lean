/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageSpecialUnitaryTowerChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariationStar
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartLink
public import GibbsMeasure.Mathlib.Analysis.Complex.SelfAdjointIdentityZero
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessPart

/-!
# The (0.4) chart is traceless on the layered ball

At the flat background (`U₀ = 1`), the §F use of CMP 102b; property (5) of a layered chart at
`𝔤 = su(n)` (CMP 99 (3.13)): the rows of `structureNewCoordC contourFamily 1` at a traceless field
of the layered ball are traceless.

* `LatticeGauge.map_curl`: a homomorphism of the values commutes with the curl;
* `norm_ofFun_tracelessPartCLM_le`: the linkwise traceless part at most doubles the layered norm;
* `exists_isTracelessLayeredChart_structureNewCoordC`: the instance of `IsTracelessLayeredChart`.
-/

@[expose] public section

open Complex Metric Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The curl commutes with a homomorphism of the values.** -/
theorem map_curl {X ι M M' F : Type*} [AddCommGroup X] [LinearOrder ι] [AddCommGroup M]
    [AddCommGroup M'] [FunLike F M M'] [AddMonoidHomClass F M M'] (e : ι → X) (T : F)
    (u : LatticeLink X ι → M) (p : LatticePlaquette X ι) :
    T (curl e u p) = curl e (fun l ↦ T (u l)) p := by
  rw [curl_apply, curl_apply, map_sub, map_sub, map_add]

section Traceless

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The linkwise traceless part at most doubles the layered norm**: `‖tracelessPartCLM‖ ≤ 2`, and
it commutes with the curl (`map_curl`). -/
theorem norm_ofFun_tracelessPartCLM_le {K N : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) :
    ‖ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω)
      (fun l ↦ Matrix.tracelessPartCLM n (ScaledSup.toFun Z l))‖ ≤ 2 * ‖Z‖ := by
  have hT (a : Matrix n n ℂ) : ‖Matrix.tracelessPartCLM n a‖ ≤ 2 * ‖a‖ :=
    ((Matrix.tracelessPartCLM n).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (Matrix.norm_tracelessPartCLM_le n) (norm_nonneg a))
  have h := (CurlNorm.norm_le_iff (norm_nonneg Z)).1 le_rfl
  refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · rw [ScaledSup.toFun_ofFun]
    refine (hT _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.1 l) zero_le_two
  · have hc : curlC (Pi.single · 1) (ScaledSup.toFun (ScaledSup.ofFun
        (layerCurlScaling (Matrix n n ℂ) L K N Ω)
          (fun l ↦ Matrix.tracelessPartCLM n (ScaledSup.toFun Z l)))) p =
        Matrix.tracelessPartCLM n (curlC (Pi.single · 1) (ScaledSup.toFun Z) p) :=
      (map_curl _ (Matrix.tracelessPartCLM n) (ScaledSup.toFun Z) p).symm
    rw [hc]
    refine (hT _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 p) zero_le_two

/-- **The (0.4) chart is traceless on the layered ball** (property (5) of a layered chart at
`𝔤 = su(n)`, at the flat background; CMP 99 (3.13)): with the radius `r` of
`exists_structureNewCoordC_star`, for every volume, depth and separated domain sequence,
`structureNewCoordC contourFamily 1 (retainedBonds …)` maps the traceless fields of the layered
ball of radius `r / 2` to traceless rows. Near `0` the rows at Hermitian traceless fields are
traceless (`exists_towerNewCoordC_one_mem_of_tracelessFields`); `x ↦ tr Φ(P x)(j, c)`, `P` the
linkwise traceless part, is holomorphic on the ball and vanishes at the self-adjoint points near
`0`, hence on the ball (`AnalyticOnNhd.eq_zero_of_eventually_selfAdjoint`). -/
theorem exists_isTracelessLayeredChart_structureNewCoordC (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
        IsTracelessLayeredChart (fun Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
          structureNewCoordC contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (retainedBonds L N K Ω) (ScaledSup.toFun Z)) (r / 2) := by
  obtain ⟨r, hr, M, -, Hst⟩ := exists_structureNewCoordC_star (ι := ι) (Matrix n n ℂ) L hL
  obtain ⟨ρ, hρ, Htr⟩ := exists_towerNewCoordC_one_mem_of_tracelessFields (ι := ι) (n := n) hL
  refine ⟨r, hr, fun N K Mc _ ϱ Ω hΩ hN hϱ ↦ ?_⟩
  intro z hz htr j c
  have han := (Hst contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ hN hϱ).1
  obtain ⟨P, hP⟩ : ∃ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      ∀ x l, P x l = Matrix.tracelessPartCLM n (x l) :=
    ⟨ContinuousLinearMap.pi fun l ↦ (Matrix.tracelessPartCLM n).comp
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ Matrix n n ℂ) l),
      fun _ _ ↦ rfl⟩
  have hPn (w : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) :
      ‖ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω) (P (ScaledSup.toFun w))‖ ≤
        2 * ‖w‖ := by
    have e : P (ScaledSup.toFun w) = fun l ↦ Matrix.tracelessPartCLM n (ScaledSup.toFun w l) :=
      funext (hP _)
    rw [e]
    exact norm_ofFun_tracelessPartCLM_le w
  have hf : AnalyticOnNhd ℂ (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ ↦
      (structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
        (retainedBonds L N K Ω) (P x) j c).trace)
      ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (r / 2)) := by
    rintro _ ⟨w, hw, rfl⟩
    have hPw : ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω)
        (P (ScaledSup.toFun w)) ∈
        ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) r := by
      rw [mem_ball_zero_iff] at hw ⊢
      linarith [hPn w]
    have h1 : AnalyticAt ℂ (structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
        (retainedBonds L N K Ω))
        ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω))
          (ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω) (P (ScaledSup.toFun w)))) :=
      (han _ hPw).comp_of_eq
        ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).symm.analyticAt _)
        ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).symm_apply_apply _)
    have h2 := h1.comp_of_eq
      (P.analyticAt ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)) w)) rfl
    have h3 := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h2 j) c
    exact ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.analyticAt _).comp h3
  have hU : IsPreconnected ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ''
      ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (r / 2)) :=
    (convex_ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (r / 2)).isPreconnected.image _
      (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).continuous.continuousOn
  have h0 : (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) ∈
      (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (r / 2) :=
    ⟨0, mem_ball_self (by positivity), map_zero _⟩
  have hstar : ∀ x ∈ (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ''
      ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (r / 2),
      star x ∈ (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (r / 2) := by
    rintro _ ⟨Z, hZ, rfl⟩
    refine ⟨ScaledSup.ofFun _ (star (ScaledSup.toFun Z)), ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_ofFun_star_curlScaling]
    exact mem_ball_zero_iff.1 hZ
  have hLK : (0 : ℝ) < (L : ℝ) ^ K := pow_pos (by exact_mod_cast (by omega : 0 < L)) K
  have hev : ∀ᶠ x in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      P x ∈ ball (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
        (ρ / (L : ℝ) ^ K) :=
    (P.continuous.tendsto' 0 0 (map_zero P)).eventually (ball_mem_nhds 0 (div_pos hρ hLK))
  have hzero : ∀ᶠ x in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      star x = x → (structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
        (retainedBonds L N K Ω) (P x) j c).trace = 0 := by
    filter_upwards [hev] with x hx hxs
    have hPs : fieldStar (P x) = P x := funext fun l ↦ by
      rw [fieldStar_apply, hP]
      exact Matrix.isSelfAdjoint_tracelessPartCLM (congrFun hxs l)
    have hPt : P x ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) :=
      mem_tracelessFields.2 fun l ↦ by
        rw [hP]
        exact Matrix.trace_tracelessPartCLM _
    have hsm : (L : ℝ) ^ (K - 0) * ‖P x‖ ≤ ρ := by
      rw [Nat.sub_zero]
      have h1 := mem_ball_zero_iff.1 hx
      rw [lt_div_iff₀ hLK] at h1
      linarith
    exact (Htr N K 0 (Nat.zero_le K) (P x) hPs hPt hsm (j : ℕ) (Nat.zero_le _)
      (Nat.le_of_lt_succ j.2) (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)).2
  have key : (structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (retainedBonds L N K Ω) (P (ScaledSup.toFun z)) j c).trace = 0 :=
    hf.eq_zero_of_eventually_selfAdjoint hU h0 hstar hzero (z := ScaledSup.toFun z) ⟨z, hz, rfl⟩
  have hPz : P (ScaledSup.toFun z) = ScaledSup.toFun z :=
    funext fun l ↦ (hP _ l).trans (Matrix.tracelessPartCLM_of_trace_eq_zero (htr l))
  rw [hPz] at key
  exact key

/-- **The derivative of the (0.4) chart at `0` maps Hermitian traceless fields to Hermitian
traceless rows** (`q` of CMP 102b (47)–(49) at `𝔤 = su(n)`, at the flat background): the chart
commutes with the adjoint near `0` (`exists_structureNewCoordC_star`,
`fderiv_star_apply_of_eventually`), and along a traceless direction its rows stay traceless
(`exists_isTracelessLayeredChart_structureNewCoordC`), so the derivative of their trace is `0`. -/
theorem isSelfAdjoint_and_trace_fderiv_structureNewCoordC_apply (hL : 2 ≤ L) {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hN : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    {v : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)}
    (hv : ∀ l, IsSelfAdjoint (ScaledSup.toFun v l) ∧ (ScaledSup.toFun v l).trace = 0)
    (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) :
    IsSelfAdjoint (fderiv ℂ (fun Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 v j c) ∧
      (fderiv ℂ (fun Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 v j c).trace = 0 := by
  obtain ⟨r, hr, Htl⟩ := exists_isTracelessLayeredChart_structureNewCoordC (ι := ι) (n := n) hL
  obtain ⟨r', hr', M, -, Hst⟩ := exists_structureNewCoordC_star (ι := ι) (Matrix n n ℂ) L hL
  have htl := Htl N K Mc ϱ Ω hΩ hN hϱ
  unfold IsTracelessLayeredChart at htl
  obtain ⟨han, -, -, hst⟩ := Hst contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ hN hϱ
  have hA : AnalyticAt ℂ (structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (retainedBonds L N K Ω)) 0 :=
    (han 0 (mem_ball_self hr')).comp_of_eq
      ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).symm.analyticAt _) rfl
  have hconv : fderiv ℂ (fun Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
      structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
        (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 v =
      fderiv ℂ (structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
        (retainedBonds L N K Ω)) 0 (ScaledSup.toFun v) := by
    have he : (fun Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) =
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (retainedBonds L N K Ω) ∘ ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω) :=
      rfl
    rw [he, ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  rw [hconv]
  have hnear : ∀ᶠ x in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω) x ∈
        ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (min (r / 2) r') :=
    ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).symm.continuous.tendsto' 0 0
      (map_zero _)).eventually (ball_mem_nhds 0 (lt_min (by positivity) hr'))
  have hloc : ∀ᶠ x in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
        (retainedBonds L N K Ω) (star x) = star (structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
        (retainedBonds L N K Ω) x) := by
    filter_upwards [hnear] with x hx
    exact hst _ (ball_subset_ball (min_le_right _ _) hx)
  have hvs : star (ScaledSup.toFun v) = ScaledSup.toFun v := funext fun l ↦ (hv l).1
  have h1 := fderiv_star_apply_of_eventually (star_zero _) hA.differentiableAt hloc
    (ScaledSup.toFun v)
  rw [hvs] at h1
  refine ⟨(congrFun (congrFun h1 j) c).symm, ?_⟩
  have hc : HasDerivAt (fun t : ℂ ↦ t • ScaledSup.toFun v) (ScaledSup.toFun v) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (ScaledSup.toFun v)
  have h2 := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hc (by simp)
  have h3 := (hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 j)) c
  have hτ := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℂ) h3
  have hev0 : (fun t : ℂ ↦ (structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (retainedBonds L N K Ω) (t • ScaledSup.toFun v) j c).trace) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    have hcont : Tendsto (fun t : ℂ ↦ t • ScaledSup.toFun v) (𝓝 0) (𝓝 0) := by
      have h := hc.continuousAt.tendsto
      simp only [zero_smul] at h
      exact h
    filter_upwards [hcont.eventually hnear] with t ht
    exact htl _ (ball_subset_ball (min_le_left _ _) ht) (fun l ↦ by
      rw [ScaledSup.toFun_ofFun, Pi.smul_apply, Matrix.trace_smul, (hv l).2, smul_zero]) j c
  exact hτ.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev0)

end Traceless

end LatticeGauge

/-- info:
'LatticeGauge.norm_ofFun_tracelessPartCLM_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_ofFun_tracelessPartCLM_le

/-- info:
'LatticeGauge.exists_isTracelessLayeredChart_structureNewCoordC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_isTracelessLayeredChart_structureNewCoordC

/-- info:
'LatticeGauge.isSelfAdjoint_and_trace_fderiv_structureNewCoordC_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.isSelfAdjoint_and_trace_fderiv_structureNewCoordC_apply
