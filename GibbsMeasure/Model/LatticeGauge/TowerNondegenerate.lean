/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.ParametricLine
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ConstrainedPositive
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SelfAdjoint

/-!
# ID-DL2 leaf (iv) near the flat field

The Hessian of the plaquette action of a positive faithful trace at a background `U` in the twist
chart, `plaquetteHessian e τ P U Y = (d/dt)² S(exp (i t Y) U) |₀`, is positive on the nonzero
fluctuations of the finest torus that satisfy the linearised constraint `Q_0(U) Y = 0` and the
tower axial gauge `Q_{i+1}(U) Y ∈ axialFields` at every level, for every background `U` near `1`:

* `eventually_plaquetteHessian_pos`: for `U = exp (i X)`, `X` near `0`;
* `exists_plaquetteHessian_pos`: for every `U` with `‖U(l) - 1‖ < r` on every link.

At `U = 1` the Hessian is the Maxwell form `∑_p τ (F_p²)` (`deriv_deriv_plaquetteAction`), and a
fluctuation in its kernel satisfying the constraints is `0` (`eq_zero_of_towerAverageDeriv_one`,
leaf (iv) at the flat field). The Hessian and the constraints are jointly continuous in the
background and the fluctuation (`continuous_plaquetteHessian_twistField_one`,
`continuousAt_coe_towerAverageDeriv_twistField_one`, through the analytic families of
`ParametricLine`), so positivity on the kernel persists near `1`
(`eventually_forall_pos_of_continuousAt`, compactness of the unit sphere; this is where
`FiniteDimensional ℝ (selfAdjoint A)` enters, e.g. `A = M_n(ℂ)`). The neighbourhood is not uniform
in the volume.
-/

@[expose] public section

open Complex Filter Topology

namespace LatticeGauge

/-! ### The Hessian of the plaquette action in the twist chart -/

section Hessian

variable {X ι A : Type*} [CStarAlgebra A] [Fintype X] [Fintype ι] [AddCommGroup X]
  [LinearOrder ι] (e : ι → X)

/-- **The Hessian of the plaquette action at `U` in the twist chart**, as a quadratic form:
`(d/dt)² S(exp (i t Y) U) |₀`. -/
noncomputable def plaquetteHessian (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι))
    (U : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A) : ℝ :=
  deriv (deriv fun t : ℝ ↦ plaquetteAction e τ P (twistField U (t • Y))) 0

omit [Fintype X] [Fintype ι] in
/-- The Hessian is a quadratic form. -/
theorem plaquetteHessian_smul (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι))
    (U : LatticeLink X ι → unitary A) (s : ℝ) (Y : LatticeLink X ι → selfAdjoint A) :
    plaquetteHessian e τ P U (s • Y) = s ^ 2 * plaquetteHessian e τ P U Y := by
  have h := deriv_deriv_comp_mul_left (fun t : ℝ ↦ plaquetteAction e τ P (twistField U (t • Y))) s
  simp only [smul_eq_mul] at h
  rw [plaquetteHessian, plaquetteHessian, ← h]
  simp only [smul_smul, mul_comm]

omit [AddCommGroup X] [LinearOrder ι] in
/-- The doubly twisted field `exp (i t Y) exp (i X)` is analytic in `(X, Y, t)`. -/
theorem analyticAt_coe_twistField_twistField_one (l : LatticeLink X ι)
    (w₀ : ((LatticeLink X ι → selfAdjoint A) × (LatticeLink X ι → selfAdjoint A)) × ℝ) :
    AnalyticAt ℝ (fun w : ((LatticeLink X ι → selfAdjoint A) ×
        (LatticeLink X ι → selfAdjoint A)) × ℝ ↦
      (twistField (twistField 1 w.1.1) (w.2 • w.1.2) l : A)) w₀ := by
  have hY₂ : AnalyticAt ℝ (fun w : ((LatticeLink X ι → selfAdjoint A) ×
      (LatticeLink X ι → selfAdjoint A)) × ℝ ↦ w.1.2) w₀ :=
    AnalyticAt.comp (g := fun p : (LatticeLink X ι → selfAdjoint A) ×
      (LatticeLink X ι → selfAdjoint A) ↦ p.2) (f := fun w : ((LatticeLink X ι → selfAdjoint A) ×
        (LatticeLink X ι → selfAdjoint A)) × ℝ ↦ w.1) analyticAt_snd analyticAt_fst
  have hY : AnalyticAt ℝ (fun w : ((LatticeLink X ι → selfAdjoint A) ×
      (LatticeLink X ι → selfAdjoint A)) × ℝ ↦ w.2 • w.1.2) w₀ :=
    analyticAt_snd.smul hY₂
  have hX : AnalyticAt ℝ (fun w : ((LatticeLink X ι → selfAdjoint A) ×
      (LatticeLink X ι → selfAdjoint A)) × ℝ ↦ w.1.1) w₀ :=
    AnalyticAt.comp (g := fun p : (LatticeLink X ι → selfAdjoint A) ×
      (LatticeLink X ι → selfAdjoint A) ↦ p.1) (f := fun w : ((LatticeLink X ι → selfAdjoint A) ×
        (LatticeLink X ι → selfAdjoint A)) × ℝ ↦ w.1) analyticAt_fst analyticAt_fst
  have h₁ := (analyticAt_coe_twistField (1 : LatticeLink X ι → unitary A) l _).comp hY
  have h₂ := (analyticAt_coe_twistField (1 : LatticeLink X ι → unitary A) l _).comp hX
  refine (h₁.mul h₂).congr (Eventually.of_forall fun w ↦ ?_)
  simp [twistField]

/-- **The plaquette action along the lines of the doubly twisted field is analytic.** -/
theorem analyticOnNhd_plaquetteAction_twistField_twistField_one (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette X ι)) :
    AnalyticOnNhd ℝ (fun w : ((LatticeLink X ι → selfAdjoint A) ×
        (LatticeLink X ι → selfAdjoint A)) × ℝ ↦
      plaquetteAction e τ P (twistField (twistField 1 w.1.1) (w.2 • w.1.2))) Set.univ := by
  intro w₀ _
  unfold plaquetteAction
  refine Finset.analyticAt_fun_sum _ fun p _ ↦ ?_
  have h := analyticAt_coe_pathHolonomy e
    (fun l ↦ analyticAt_coe_twistField_twistField_one l w₀) p.site (squareWord p)
  refine (τ.analyticAt _).comp (analyticAt_const.sub (h.congr (Eventually.of_forall fun w ↦ ?_)))
  simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy, squareWord]

omit [Fintype X] [Fintype ι] in
/-- **The Hessian is jointly continuous** in the background `exp (i X)` and the fluctuation. -/
theorem continuous_plaquetteHessian_twistField_one [Finite X] [Finite ι] (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette X ι)) :
    Continuous fun z : (LatticeLink X ι → selfAdjoint A) × (LatticeLink X ι → selfAdjoint A) ↦
      plaquetteHessian e τ P (twistField 1 z.1) z.2 := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite ι
  exact continuous_deriv_deriv_of_analyticOnNhd
    (analyticOnNhd_plaquetteAction_twistField_twistField_one e τ P)

omit [Fintype X] [Fintype ι] in
/-- **At the flat field the Hessian is the Maxwell form** `∑_p τ (F_p²)`; for a positive trace it
is nonnegative. -/
theorem plaquetteHessian_one (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A) :
    plaquetteHessian e τ P 1 Y = ∑ p ∈ P, τ ((flatCurl e Y p : A) * (flatCurl e Y p : A)) :=
  deriv_deriv_plaquetteAction e τ hτ P Y

omit [Fintype X] [Fintype ι] in
/-- **The kernel of the flat Hessian of a positive faithful trace** is the closed fluctuations. -/
theorem plaquetteHessian_one_nonneg_and (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτpos : ∀ a : selfAdjoint A, 0 ≤ τ ((a : A) * a))
    (hτdef : ∀ a : selfAdjoint A, τ ((a : A) * a) = 0 → a = 0)
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A) :
    0 ≤ plaquetteHessian e τ P 1 Y ∧
      (plaquetteHessian e τ P 1 Y = 0 → ∀ p ∈ P, curlC e (fun l ↦ (Y l : A)) p = 0) := by
  rw [plaquetteHessian_one e τ hτ]
  refine ⟨Finset.sum_nonneg fun p _ ↦ hτpos _, fun h p hp ↦ ?_⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hτpos (flatCurl e Y p)).1 h p hp
  have hF := hτdef _ h0
  rw [curlC_eq_sub]
  have := congrArg Subtype.val hF
  simpa [flatCurl_apply] using this

end Hessian

/-! ### The linearised averages near the flat field -/

section Tower

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- The averaged coordinates of level `i` at the backgrounds `exp (i X)` are jointly analytic in
`(X, Y)` at `(0, 0)`. -/
theorem analyticAt_levelCoord_twistField_one {i : ℕ} (hi : i ≤ K) :
    AnalyticAt ℝ (fun z : FineField ι A L N K × FineField ι A L N K ↦
      levelCoord (twistField 1 z.1) i z.2) (0, 0) := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set F : FineField ι A L N K × FineField ι A L N K →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ twistField (twistField 1 p.1) p.2 with hFdef
  set U : FineField ι A L N K × FineField ι A L N K →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ twistField 1 p.1 with hUdef
  have hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) (0, 0) := fun l ↦ by
    have h := analyticAt_coe_twistField_twistField_one (A := A) l
      (((0 : FineField ι A L N K), (0 : FineField ι A L N K)), (1 : ℝ))
    have h' := h.comp_of_eq (x := ((0 : FineField ι A L N K), (0 : FineField ι A L N K)))
      (f := fun p : FineField ι A L N K × FineField ι A L N K ↦ (p, (1 : ℝ)))
      (analyticAt_id.prod analyticAt_const) rfl
    refine h'.congr (Eventually.of_forall fun p ↦ ?_)
    simp [F]
  have hU : ∀ l, AnalyticAt ℝ (fun p ↦ (U p l : A)) (0, 0) := fun l ↦
    AnalyticAt.comp (f := fun p : FineField ι A L N K × FineField ι A L N K ↦ p.1)
      (analyticAt_coe_twistField (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l
        _) analyticAt_fst
  have h1 : F (0, 0) = 1 := by simp [F, twistField_zero]
  have h1' : U (0, 0) = 1 := by simp [U, twistField_zero]
  have hF0 : TowerLoopsNear A L N K r (F (0, 0)) := by rw [h1]; exact towerLoopsNear_one hr
  have hU0 : TowerLoopsNear A L N K r (U (0, 0)) := by rw [h1']; exact towerLoopsNear_one hr
  change AnalyticAt ℝ (fun p : FineField ι A L N K × FineField ι A L N K ↦ fun c ↦
    Unitary.argSelfAdjoint (levelFieldN A L N K (F p) i c * (levelFieldN A L N K (U p) i c)⁻¹))
      (0, 0)
  refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
  refine H (f := fun p ↦ levelFieldN A L N K (F p) i c * (levelFieldN A L N K (U p) i c)⁻¹)
    ?_ ?_
  · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    refine (analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hF hF0 hi c).mul ?_
    exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _ |>.comp
      (analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hU hU0 hi c)
  · simp [h1, h1', levelFieldN_one, hr]

/-- **The linearised averages are jointly continuous near the flat field**: on every link `c` of
level `i ≤ K`, `(X, Y) ↦ Q_i(exp (i X)) Y (c)` is continuous at `(0, Y₀)`. -/
theorem continuousAt_coe_towerAverageDeriv_twistField_one {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (Y₀ : FineField ι A L N K) :
    ContinuousAt (fun z : FineField ι A L N K × FineField ι A L N K ↦
      (towerAverageDeriv (twistField 1 z.1) i z.2 c : A)) (0, Y₀) := by
  have hG := analyticAt_pi_iff.1
    (analyticAt_levelCoord_twistField_one (ι := ι) (A := A) (L := L) (N := N) hi) c
  exact continuous_subtype_val.continuousAt.comp (continuousAt_fderiv_apply_of_analyticAt hG Y₀)

end Tower

/-! ### Leaf (iv) near the flat field -/

section Leaf

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N]

variable (ι A L N K) in
/-- The constraints of leaf (iv) at the background `exp (i X)`: the linearised average to the
coarsest level and the values of the linearised averages of the levels `i + 1` on the axial
trees of their blocks. -/
noncomputable def leafConstraint (o : List ι) (X Y : FineField ι A L N K) :
    (LatticeLink (ι → ZMod (towerSize L N 0)) ι → A) ×
      ((i : Fin K) → LatticeLink (ι → ZMod (L * towerSize L N i)) ι → A) :=
  (fun c ↦ (towerAverageDeriv (twistField 1 X) 0 Y c : A),
    fun i ↦ (axialLinks L (towerSize L N i) o).indicator
      fun l ↦ (towerAverageDeriv (twistField 1 X) (i + 1) Y l : A))

omit [NeZero L] [NeZero N] in
theorem leafConstraint_eq_zero_iff (o : List ι) (X Y : FineField ι A L N K) :
    leafConstraint ι A L N K o X Y = 0 ↔ towerAverageDeriv (twistField 1 X) 0 Y = 0 ∧
      ∀ i < K, (fun l ↦ (towerAverageDeriv (twistField 1 X) (i + 1) Y l : A)) ∈
        axialFields A L (towerSize L N i) o := by
  rw [leafConstraint, Prod.mk_eq_zero]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      funext c
      exact Subtype.ext (congrFun h c)
    · intro h
      funext c
      rw [h]
      rfl
  · constructor
    · intro h i hi l hl
      have := congrFun (congrFun h ⟨i, hi⟩) l
      rwa [Set.indicator_of_mem hl] at this
    · intro h
      funext i l
      by_cases hl : l ∈ axialLinks L (towerSize L N i) o
      · rw [Set.indicator_of_mem hl]
        exact h i i.2 l hl
      · rw [Set.indicator_of_notMem hl]
        rfl

theorem continuousAt_leafConstraint (o : List ι) (Y₀ : FineField ι A L N K) :
    ContinuousAt (fun z : FineField ι A L N K × FineField ι A L N K ↦
      leafConstraint ι A L N K o z.1 z.2) (0, Y₀) := by
  refine ContinuousAt.prodMk (continuousAt_pi.2 fun c ↦
    continuousAt_coe_towerAverageDeriv_twistField_one (Nat.zero_le K) c Y₀) ?_
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun l ↦ ?_
  by_cases hl : l ∈ axialLinks L (towerSize L N i) o
  · simp only [Set.indicator_of_mem hl]
    exact continuousAt_coe_towerAverageDeriv_twistField_one (i := i + 1) (by omega) l Y₀
  · simp only [Set.indicator_of_notMem hl]
    exact continuousAt_const

omit [NeZero L] [NeZero N] in
theorem leafConstraint_smul (o : List ι) (X Y : FineField ι A L N K) (t : ℝ) :
    leafConstraint ι A L N K o X (t • Y) = t • leafConstraint ι A L N K o X Y := by
  rw [leafConstraint, leafConstraint, Prod.smul_mk]
  congr 1
  · funext c
    rw [Pi.smul_apply, (towerAverageDeriv (twistField 1 X) 0).map_smul]
    rfl
  · funext i l
    by_cases hl : l ∈ axialLinks L (towerSize L N i) o
    · rw [Pi.smul_apply, Pi.smul_apply, Set.indicator_of_mem hl, Set.indicator_of_mem hl,
        (towerAverageDeriv (twistField 1 X) (i + 1)).map_smul]
      rfl
    · simp [Set.indicator_of_notMem hl]

/-- **ID-DL2 leaf (iv) near the flat field**: for a positive faithful trace `τ` and
finite-dimensional `A`, for every background `exp (i X)` with `X` near `0`, the Hessian of the
plaquette action is positive on the nonzero fluctuations `Y` with `Q_0 Y = 0` whose averaged
fields `Q_{i+1} Y` vanish on the axial trees of every level. -/
theorem eventually_plaquetteHessian_pos [FiniteDimensional ℝ (selfAdjoint A)]
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτpos : ∀ a : selfAdjoint A, 0 ≤ τ ((a : A) * a))
    (hτdef : ∀ a : selfAdjoint A, τ ((a : A) * a) = 0 → a = 0) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ X in 𝓝 (0 : FineField ι A L N K), ∀ Y : FineField ι A L N K,
      (∀ i < K, (fun l ↦ (towerAverageDeriv (twistField 1 X) (i + 1) Y l : A)) ∈
        axialFields A L (towerSize L N i) o) →
      towerAverageDeriv (twistField 1 X) 0 Y = 0 → Y ≠ 0 →
        0 < plaquetteHessian (Pi.single · 1) τ Finset.univ (twistField 1 X) Y := by
  have h1 : twistField (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (0 : FineField ι A L N K) = 1 := twistField_zero _
  have hqc : Continuous fun z : FineField ι A L N K × FineField ι A L N K ↦
      plaquetteHessian (Pi.single · 1) τ Finset.univ (twistField 1 z.1) z.2 :=
    continuous_plaquetteHessian_twistField_one (X := ι → ZMod (towerSize L N K))
      (Pi.single · 1) τ Finset.univ
  have H := eventually_forall_pos_of_continuousAt (p₀ := (0 : FineField ι A L N K))
    (q := fun X Y ↦ plaquetteHessian (Pi.single · 1) τ Finset.univ (twistField 1 X) Y)
    (C := leafConstraint ι A L N K o) (fun Y ↦ hqc.continuousAt)
    (continuousAt_leafConstraint o)
    (fun X t Y ↦ plaquetteHessian_smul _ τ _ _ t Y)
    (fun X t Y h ↦ by rw [leafConstraint_smul, h, smul_zero])
    (fun Y ↦ by
      rw [h1]
      exact (plaquetteHessian_one_nonneg_and _ τ hτ hτpos hτdef _ Y).1)
    (fun Y hq hC ↦ by
      rw [h1] at hq
      obtain ⟨hQ, hax⟩ := (leafConstraint_eq_zero_iff o 0 Y).1 hC
      rw [h1] at hQ hax
      exact eq_zero_of_towerAverageDeriv_one ho ho' Y
        (fun p ↦ (plaquetteHessian_one_nonneg_and _ τ hτ hτpos hτdef _ Y).2 hq p
          (Finset.mem_univ p)) hax hQ)
  filter_upwards [H] with X hX Y hax hQ hY
  exact hX Y ((leafConstraint_eq_zero_iff o X Y).2 ⟨hQ, hax⟩) hY

/-- **ID-DL2 leaf (iv) at the backgrounds near `1`**: there is `r > 0` such that at every
background `U` with `‖U(l) - 1‖ < r` on every link, the Hessian of the plaquette action is
positive on the nonzero fluctuations satisfying the constraints of the tower axial gauge. -/
theorem exists_plaquetteHessian_pos [FiniteDimensional ℝ (selfAdjoint A)]
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτpos : ∀ a : selfAdjoint A, 0 ≤ τ ((a : A) * a))
    (hτdef : ∀ a : selfAdjoint A, τ ((a : A) * a) = 0 → a = 0) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ r > 0, ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ l, ‖(U l : A) - 1‖ < r) → ∀ Y : FineField ι A L N K,
      (∀ i < K, (fun l ↦ (towerAverageDeriv U (i + 1) Y l : A)) ∈
        axialFields A L (towerSize L N i) o) →
      towerAverageDeriv U 0 Y = 0 → Y ≠ 0 →
        0 < plaquetteHessian (Pi.single · 1) τ Finset.univ U Y := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1
    (eventually_plaquetteHessian_pos (L := L) (N := N) (K := K) τ hτ hτpos hτdef ho ho')
  refine ⟨min 2 (ε / 2), lt_min two_pos (half_pos hε), fun U hU ↦ ?_⟩
  set X : FineField ι A L N K := fun l ↦ Unitary.argSelfAdjoint (U l) with hXdef
  have hUX : twistField 1 X = U := by
    funext l
    simp only [twistField, hXdef, Pi.one_apply, mul_one]
    exact expUnitary_argSelfAdjoint ((hU l).trans_le (min_le_left _ _))
  have hX : dist X 0 < ε := by
    rw [dist_zero_right]
    refine (pi_norm_lt_iff hε).2 fun l ↦ ?_
    calc ‖X l‖ ≤ Real.pi / 2 * ‖(U l : A) - 1‖ :=
          Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (U l)
      _ ≤ Real.pi / 2 * (ε / 2) := by
          gcongr
          exact ((hU l).trans_le (min_le_right _ _)).le
      _ < ε := by nlinarith [Real.pi_lt_four]
  have h := H hX
  rw [hUX] at h
  exact h

end Leaf

end LatticeGauge
