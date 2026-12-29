/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFlatFibre
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthForcingWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.TracelessLinearizingMap
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# Nonzero critical points in the Pauli chart

A projected forcing moves the flat field along its gauge orbit. The inverse
variational change of variables takes the new logarithm to a nonzero vector
in the real linear kernel. Its Wilson action is globally minimal.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex ScaledSup Metric
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ι₂" => Fin 2

/-- On every positive-depth full tower there are arbitrarily small, nonzero
real kernel points satisfying the retained equation for the Wilson trace.
The base point and the physical field are both nonzero. -/
theorem exists_ne_zero_critical_towerFlatLinearizingMap_pauli {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∀ N k : ℕ, ∀ [NeZero N], ν ≤ N →
    let K := k + 1
    let X := ι₂ → ZMod (towerSize L N K)
    let Ω := fun _ : ℕ ↦ (univ : Finset X)
    let Y := FineField ι₂ A L N K
    let W := (1 : LatticeLink X ι₂ → unitary A)
    let S := layerCurlScaling A L K N Ω
    let o : List ι₂ := [0, 1]
    let χ := fun x ↦ x - towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o x)
    let Q := fderiv ℂ (fun x : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (toFun x)) 0
    let data := fun (y : Y) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y b.1
    let τ := (traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap
    let act := fun w ↦ plaquetteAction (Pi.single · 1) (reCLM ∘L τ.restrictScalars ℝ)
      univ (twistField W w)
    let C := {y : Y | ∀ l, (y l : A) ∈ tracelessSelfAdjoint (Fin 2)}
    ∀ r > 0, ∃ (x : ScaledSup S) (y : Y), x ≠ 0 ∧ ‖x‖ < r ∧ y ≠ 0 ∧
    (∀ l, toFun x l ∈ tracelessSelfAdjoint (Fin 2)) ∧ Q x = 0 ∧
    toFun (χ x) = (fun l ↦ (y l : A)) ∧ data y = data 0 ∧
    IsMinimalConfiguration act data C (data y) y ∧
    IsCriticalConfiguration id act data C (data y) y ∧
    ∀ {I J B : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype B]
      (v : (I → ℂ) →ₗ[ℂ] ScaledSup S) (P : Matrix J I ℂ),
    (∀ d, P *ᵥ d = 0 → P *ᵥ star d = 0) →
    (∀ d, P *ᵥ d = 0 → star d = d →
      (∀ l, toFun (v d) l ∈ tracelessSelfAdjoint (Fin 2)) ∧ Q (v d) = 0) →
    ∀ (M : Matrix I I ℂ) (D : Matrix I B ℂ) (R : Matrix B B ℂ) (U : Matrix J J ℂ)
      (z : I → ℂ), R *ᵥ (Dᴴ *ᵥ z) = 0 →
    let F := fun w ↦ weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W (toFun (χ w))
    let f := fun i ↦ fderiv ℂ F x (v (Pi.single i 1)) - (M *ᵥ z) i
    ∀ d, P *ᵥ d = 0 → star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0 := by
  obtain ⟨ν₁, hf⟩ := exists_ne_zero_projectedDivergence_pauli hL
  obtain ⟨ν₂, ϱ₂, a₂, ha₂, hop⟩ :=
    exists_star_dotProduct_wilsonActionC_eq_zero_of_towerFlatLinearizingMap (ι := ι₂) A hL
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱ₃, -, hs⟩ := towerFlatLinearizingMap_spec (ι := ι₂) A L hL
  obtain ⟨η, ϱ₄, -, hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι₂) A L hL
  obtain ⟨a₅, ha₅, ϱ₅, hmem⟩ :=
    exists_sub_towerFlatVariationalH_towerFlatLinearizingMap_isSelfAdjoint_and_trace
      (ι := ι₂) (n := Fin 2) hL
  obtain ⟨ν₆, ϱ₆, ε, hε, a₆, ha₆, C₆, -, hrow⟩ :=
    exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι₂) A hL
  refine ⟨max (max ν₁ ν₂) (max ν₆ (2 * (coarsePlaquetteRadius ι₂ L + 1))), ?_⟩
  intro N k _ hN K X Ω Y W S o χ Q data τ act C r hr
  let ϱ₁ : ℝ := ((Fintype.card ι₂ : ℝ) * (Fintype.card ι₂ + 3) + 2) * L
  let ϱ := max (max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₄)) (max ϱ₅ ϱ₆)
  have hg : IsDomainSequence L N K 1 ϱ Ω := isDomainSequence_univ _ _ _
  have hn := (le_of_max_le_right (le_of_max_le_right hN)).trans
    (Nat.le_mul_of_pos_left N (NeZero.pos L))
  have ho : o.Nodup := by unfold o; decide
  have ho' : ∀ μ, μ ∈ o := by unfold o; decide
  have h₁ : ϱ₁ ≤ ϱ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h₂ : ϱ₂ ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h₃ : ϱ₃ ≤ ϱ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h₄ : ϱ₄ ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h₅ : ϱ₅ ≤ ϱ := (le_max_left _ _).trans (le_max_right _ _)
  have h₆ : ϱ₆ ≤ ϱ := (le_max_right _ _).trans (le_max_right _ _)
  let c := min (min a₂ a₃) (min a₅ r) / 36
  have hc : 0 < c := by unfold c; positivity
  have hc' : 36 * c ≤ min (min a₂ a₃) (min a₅ r) := by unfold c; linarith
  have hc₃ := hc'.trans ((min_le_left _ _).trans (min_le_right _ _))
  let V : Y → ScaledSup S := fun y ↦ ofFun S fun l ↦ (y l : A)
  have hV : Continuous V := (ScaledSup.equiv S).symm.continuous.comp
    (continuous_pi fun l ↦ continuous_subtype_val.comp (continuous_apply l))
  have hv : ∀ᶠ y in 𝓝 (0 : Y), ‖V y‖ < 9 * c :=
    hV.continuousAt.norm.eventually (gt_mem_nhds (by
      change ‖(0 : ScaledSup S)‖ < 9 * c
      rw [norm_zero]
      positivity))
  have hb (l : LatticeLink X ι₂) :
      ∀ᶠ y in 𝓝 (0 : Y), layerScale L K Ω l.site * ‖(y l : A)‖ < a₆ := by
    have hh : Continuous fun y : Y ↦ layerScale L K Ω l.site * ‖(y l : A)‖ := by fun_prop
    exact hh.continuousAt.eventually (gt_mem_nhds (by
      change layerScale L K Ω l.site * ‖(0 : A)‖ < a₆
      rwa [norm_zero, mul_zero]))
  obtain ⟨y, ⟨hy, hy'⟩, hne, htr, hdata, -, hact⟩ :=
    hf N k (le_of_max_le_left (le_of_max_le_left hN)) _ (hv.and (eventually_all.mpr hb))
  obtain ⟨-, hspec, -, hinv⟩ := hs ϱ h₃ N K 1 Ω hg hn o ho ho'
  obtain ⟨x, hx, hx', -⟩ := hinv c hc₃ (V y) hy
  change χ x = V y at hx'
  have hx₂ := hx.trans_le (hc'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx₅ := hx.trans_le (hc'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hx₀ : ‖x‖ < r := hx.trans_le (hc'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hpl (p : LatticePlaquette X ι₂) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2 := by
    simp only [W, plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    positivity
  let Φ := fun w : ScaledSup S ↦ structureNewCoordC contourFamily W
    (retainedBonds L N K Ω) (toFun w)
  have hΦ (z : Y) (hz : ∀ l, layerScale L K Ω l.site * ‖(z l : A)‖ < a₆)
      (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :
      Φ (V z) i b = (data z i b : A) :=
    (hrow (le_of_max_le_left (le_of_max_le_right hN)) h₆ hg W z a₆ ha₆.le le_rfl hpl
      (fun l ↦ (hz l).le) i b).2.1
  obtain ⟨h0, -, heqn⟩ := hop (le_of_max_le_right (le_of_max_le_left hN)) h₂ hg o ho ho' x hx₂
  have hxne : x ≠ 0 := by
    intro he
    have hv₀ := hx'.symm.trans (h0.mpr he)
    exact hne (funext fun l ↦ Subtype.ext (congrFun (congrArg toFun hv₀) l))
  have hqx : Q x = 0 := by
    have he : Φ (χ x) = Q x := (hspec x (mem_ball_zero_iff.mpr (hx.trans_le hc₃))).1
    have hzero : χ 0 = 0 := (hop (le_of_max_le_right (le_of_max_le_left hN)) h₂ hg o ho ho' 0
      (by rw [norm_zero]; exact ha₂)).1.mpr rfl
    have he₀ : Φ (χ 0) = Q 0 := (hspec 0 (mem_ball_self ha₃)).1
    rw [hzero, map_zero] at he₀
    refine he.symm.trans (Eq.trans ?_ he₀)
    rw [hx']
    funext i b
    change Φ (V y) i b = Φ (V 0) i b
    rw [hΦ y hy', hΦ 0 (fun l ↦ (hb l).self_of_nhds), show data y = data 0 from hdata]
  let H := towerFlatVariationalH A L K N Ω o
  let D := towerFlatLinearizingMap A L K N Ω o
  have hQH : ∀ w, Q (H w) = w := (hri ϱ h₄ N K 1 Ω hg o ho ho').1
  have hxV : x = V y - H (Q (V y)) := by
    have hh : x - H (D x) = V y := hx'
    rw [← hh, map_sub, hqx, hQH, zero_sub, map_neg, sub_neg_eq_add, sub_add_cancel]
  have hxtr (l) : toFun x l ∈ tracelessSelfAdjoint (Fin 2) := by
    have ht (i b) : IsSelfAdjoint (Q (V y) i b) ∧ (Q (V y) i b).trace = 0 :=
      isSelfAdjoint_and_trace_fderiv_structureNewCoordC_apply hL hg hn h₁ (v := V y)
        (fun j ↦ ⟨(y j).2, (htr j).2⟩) i b
    have hh := isHermitian_and_trace_towerFlatVariationalH_apply hg o (Q (V y))
      (fun i b ↦ ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr (ht i b).1, (ht i b).2⟩) l
    rw [hxV, toFun_sub, Pi.sub_apply]
    exact (tracelessSelfAdjoint (Fin 2)).sub_mem (htr l)
      ⟨Matrix.isHermitian_iff_isSelfAdjoint.mp hh.1, hh.2⟩
  let τ' := reCLM ∘L τ.restrictScalars ℝ
  have hmin : IsMinimalConfiguration act data C (data y) y := by
    refine ⟨htr, rfl, ?_⟩
    intro w _ _
    have hy₀ : act y = 0 := by
      change plaquetteAction _ τ' _ _ = _
      rw [hact τ' (fun a b ↦ congrArg Complex.re (trace_mul_comm a b))]
      simp [plaquetteAction, plaquetteHolonomy, squareHolonomy]
    rw [hy₀]
    apply sum_nonneg
    intro p _
    let u := plaquetteHolonomy (Pi.single · 1) (twistField W w) p
    have ht := (abs_le.mp (Matrix.UnitaryGroup.abs_re_trace_le_card
      (⟨(u : A), u.2⟩ : Matrix.unitaryGroup (Fin 2) ℂ))).2
    change 0 ≤ (trace (1 - (u : A))).re
    rw [trace_sub, trace_one, sub_re, natCast_re, sub_nonneg]
    exact ht
  have hcrit : IsCriticalConfiguration id act data C (data y) y :=
    hmin.isCriticalConfiguration (S' := act) (fun _ ↦ rfl)
      (analyticAt_plaquetteAction_twistField (Pi.single · 1) τ' univ W y).differentiableAt
  have hyx : toFun (χ x) = fun l ↦ (y l : A) := congrArg toFun hx'
  refine ⟨x, y, hxne, hx₀, hne, hxtr, hqx, hyx, hdata, hmin, hcrit, ?_⟩
  obtain ⟨z, -, hz, -, eqn⟩ :=
    heqn (tracelessSelfAdjoint (Fin 2)) (fun _ h ↦ h.1) hxtr (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx₅)] with u hu htu l
      exact hmem ϱ h₅ N K 1 Ω hg hn o ho ho' u hu (fun j ↦ ⟨(htu j).1, (htu j).2⟩) l)
  have he : z = y := funext fun l ↦ Subtype.ext (congrFun (hz.symm.trans hyx) l)
  subst z
  intro I J B _ _ _ _ v P hP hv M D₀ R U z hz
  exact eqn τ (fun u ↦ trace_conjTranspose u) hcrit v P hP hv M D₀ R U z hz

/-- info:
'LatticeGauge.LargeField.exists_ne_zero_critical_towerFlatLinearizingMap_pauli'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_ne_zero_critical_towerFlatLinearizingMap_pauli

end LatticeGauge.LargeField
