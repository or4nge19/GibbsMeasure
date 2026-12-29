/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataSubmersion
public import GibbsMeasure.Model.LatticeGauge.LargeField.SliceMinimumRegular
public import GibbsMeasure.Model.LatticeGauge.LargeField.SliceMinimumSubspaceWitness

/-!
# Witness of the regular minimum of `SU(n)`

For all values of the thresholds there are a domain sequence of depth two whose first domain is the
torus and an `SU(n)` background at which the field of `exists_regular_minimum_landauSlice` is not
zero. So the premises of the second-order bound
`Multiscale.exists_norm_curlAdjointCurl_le_of_isCriticalConfiguration_subrepresentation` hold
together at a nonzero field, whatever its constants.

* `LargeField.exists_regular_minimum_landauSlice_ne_zero_witness`.
-/

@[expose] public section

open Finset Filter Topology Matrix Metric Complex NormedSpace ScaledSup
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]

local notation "A" => Matrix n n ℂ

omit [Fintype κ] in
/-- **Witness of `exists_regular_minimum_landauSlice` for all values of the thresholds**: `b` is a
nonempty basis of the traceless self-adjoint matrices orthonormal for the trace form, `μ₀ < ν₀` two
directions. There is `E ≥ 0` such that for `α_* > 0`, `ϱ_*`, `ν_*` and every radius `r > 0` there
are a volume `N ≥ ν_*`, a domain sequence of depth two with `Ω₀` the torus, `Ω₁` proper and
`0 ∈ Ω₂`, `ϱ ≥ ϱ_*`, and an `SU(n)` background `W` of the class of T. Bałaban, CMP 102 (1985), 277,
(14), p. 280, `0 < α ≤ α_*`, with a traceless field `y₀ ≠ 0` of norm (43) less than `r` and at most
`E α`, with zero logarithmic averages, critical among all such fields, for which the action of
`exp(i y₀) W` is less than that of `W`, and `exp(i y₀) W` is in the class with the threshold `E α`.
The witness adds to the theorem that its premises are satisfied at a nonzero field. The links of `W`
commute, so for `n = 2` no commutator term is tested. Not shown: that `D⋆ D y₀ ≠ 0`, and a lower
bound of `‖y₀‖`. -/
theorem exists_regular_minimum_landauSlice_ne_zero_witness [Nonempty κ]
    (b : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ))
        ((b i : A) * b j) = if i = j then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ αs r : ℝ, 0 < αs → 0 < r → ∀ (ϱs : ℝ) (νs : ℕ),
    ∃ (N : ℕ) (_ : NeZero N) (ϱ α : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (U : LevelField ι n L N 2),
      let W := toUnitaryLevelField U
      let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) 2 Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) 2 Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      let act := fun y : FineField ι A L N 2 ↦
        plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W y)
      let data := fun (y : FineField ι A L N 2) (i : Fin (2 + 1)) (c : retainedBonds L N 2 Ω i) ↦
        towerNewCoord contourFamily W i y c.1
      let C := {y : FineField ι A L N 2 | ∀ l, (y l : A) ∈ tracelessSelfAdjoint n}
      νs ≤ N ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧ IsDomainSequence L N 2 1 ϱ Ω ∧ Ω 0 = univ ∧
      (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 2 Set.univ ∧
      ∃ y₀ ∈ C, y₀ ≠ 0 ∧ data y₀ = 0 ∧ ‖ofFun S fun l ↦ (y₀ l : A)‖ < r ∧
        ‖ofFun S fun l ↦ (y₀ l : A)‖ ≤ E * α ∧ act y₀ < act 0 ∧
        IsCriticalConfiguration id act data C 0 y₀ ∧
        twistField W y₀ ∈ domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (Pi.single · 1) 1) L (fun _ ↦ E * α) (fun _ ↦ E * α) Ω 2
            Set.univ := by
  have : Fintype κ := @Fintype.ofFinite κ (Module.Finite.finite_basis b)
  have : Nonempty ι := ⟨μ₀⟩
  have h𝔤 : tracelessSelfAdjoint n ≤ selfAdjoint.submodule ℝ A := fun _ hx ↦ hx.1
  have htr : ∀ x y : A, tracePositiveLinearMap n ℂ ℂ (x * y) =
      tracePositiveLinearMap n ℂ ℂ (y * x) := tracePositiveLinearMap_mul_comm
  have hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < Complex.reCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass
        (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ)) ((x : A) * x) := fun x hx ↦
    Matrix.re_map_mul_self_pos_of_tracial (tracePositiveLinearMap n ℂ ℂ) htr (fun _ h ↦ by
      have h1 : (1 : A).trace = 0 := congrArg (fun f ↦ f (1 : A)) h
      rw [Matrix.trace_one] at h1
      exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h1) x hx
  obtain ⟨r₀, E, α₁, ϱ₁, ν₁, hr₀, hE, hα₁, H1⟩ :=
    exists_regular_minimum_landauSlice (ι := ι) b hb hL one_pos
  obtain ⟨r₂, B, hr₂, hB, H2⟩ := exists_minimum_landauSlice_ne_zero_witness (ι := ι) b
    (tracePositiveLinearMap n ℂ ℂ) htr hb h𝔤 hτ0 hL one_pos hμν
  obtain ⟨ν₄, ϱ₄, ε₄, hε₄, τ₄, hτ₄, H4⟩ := exists_structureNewCoordC_coe_eq_zero_iff (ι := ι) A hL
  refine ⟨E, hE, fun αs r hαs hr ϱs νs ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min r (min r₀ τ₄) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min hr (lt_min hr₀ hτ₄)
  obtain ⟨N, hN0, ϱ, α, Ω, W', hN, hϱ, hα, hαs', hΩ, hΩ0, hout, h0, hW, ⟨h, hh𝔤, hWh⟩, H2⟩ :=
    H2 (min (min αs α₁) (min ε₄ (m / (2 * (B + E) + 1))))
      (lt_min (lt_min hαs hα₁) (lt_min hε₄ (by positivity))) (max ϱs (max ϱ₁ ϱ₄))
      (max νs (max ν₁ ν₄))
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs'
  obtain ⟨⟨hα0, hα1⟩, hα4, hαm⟩ := hαs'
  have hαm' := (le_div_iff₀ (by positivity : 0 < 2 * (B + E) + 1)).1 hαm
  have hBα : B * α < m := by nlinarith [mul_nonneg hE hα.le, mul_nonneg hB hα.le]
  have hEα : E * α < m := by nlinarith [mul_nonneg hE hα.le, mul_nonneg hB hα.le]
  have hmr : m ≤ r := hm ▸ min_le_left _ _
  have hmr₀ : m ≤ r₀ := hm ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hmτ : m ≤ τ₄ := hm ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- the background is a field of the special unitary group
  obtain ⟨U, hU⟩ : ∃ U : LevelField ι n L N 2, toUnitaryLevelField U = W' := by
    refine ⟨fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart
      (Matrix.tracelessToSelfAdjoint n ⟨(h l : A), hh𝔤 l⟩) *
        (1 : LevelField ι n L N 2) l, ?_⟩
    rw [toUnitaryLevelField_expTracelessPart_mul (1 : LevelField ι n L N 2)
      fun l ↦ ⟨(h l : A), hh𝔤 l⟩, toUnitaryLevelField_one, hWh]
    funext l
    rw [twistField, Pi.one_apply, mul_one]
    exact congrArg _ (Subtype.ext rfl)
  subst hU
  refine ⟨N, hN0, ϱ, α, Ω, U, ?_⟩
  intro W S act data C
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₄ / layerScale L 2 Ω p.site ^ 2 := fun p ↦
    (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα.le (fun _ _ ↦ le_rfl)
        hW p).trans (div_le_div_of_nonneg_right hα4 (sq_nonneg _))
  have hSw : ∀ l, layerScale L 2 Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) 2 Ω l
  have hTs : ∀ u : A, (PositiveContinuousLinearMap.ofClass (tracePositiveLinearMap n ℂ ℂ) :
      A →L[ℂ] ℂ) (star u) = star ((PositiveContinuousLinearMap.ofClass
        (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ) u) :=
    map_star_of_forall_mul_star_nonneg _ fun z ↦
      map_nonneg (tracePositiveLinearMap n ℂ ℂ) (mul_star_self_nonneg z)
  have hact (v : FineField ι A L N 2) := re_weightedWilsonActionC_coe_eq_plaquetteAction
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))
    (PositiveContinuousLinearMap.ofClass (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ) hTs W v
  -- the field of the first witness has a smaller action than the background
  obtain ⟨Y, ⟨hY𝔤, hYΦ, hYdiv⟩, -, hYn, -, hYlt, -⟩ := H2
  obtain ⟨v, hv⟩ : ∃ v : FineField ι A L N 2, ∀ l, (v l : A) = toFun Y l :=
    ⟨fun l ↦ ⟨toFun Y l, h𝔤 (hY𝔤 l)⟩, fun _ ↦ rfl⟩
  have hYv : ofFun S (fun l ↦ (v l : A)) = Y := by
    rw [show (fun l ↦ (v l : A)) = toFun Y from funext hv]
    exact ofFun_toFun Y
  have hvn : ‖ofFun S fun l ↦ (v l : A)‖ < m := (congrArg norm hYv).trans_lt (hYn.trans_lt hBα)
  have hvC : v ∈ C := fun l ↦ by
    rw [hv]
    exact hY𝔤 l
  have hvd : data v = 0 := (H4 hN.2.2 hϱ.2.2 hΩ W hWp S hSw v (hvn.le.trans hmτ)).1 (by
    rw [hYv]
    exact hYΦ)
  have hvlt : act v < act 0 := by
    have h1 := hact v
    have h2 := hact 0
    rw [show (fun l ↦ (v l : A)) = toFun Y from funext hv] at h1
    rw [show (fun l ↦ ((0 : FineField ι A L N 2) l : A)) = 0 from rfl] at h2
    exact h1.symm.trans_lt (hYlt.trans_eq h2)
  obtain ⟨y₀, hy₀C, -, hy₀d, hy₀n, -, hy₀min, hy₀c, -, hy₀W, -⟩ :=
    H1 N 2 1 hN.2.1 ϱ Ω hΩ hΩ0 hϱ.2.1 U α hα.le hα1 hW
  have hlt : act y₀ < act 0 := (hy₀min v hvC (by
    refine (mulVec_trace_mul_backgroundDivergence_eq b (tracePositiveLinearMap n ℂ ℂ) htr hb h𝔤 W _
      v).trans ?_
    rw [show (fun p : ((ι → ZMod (towerSize L N 2)) × ι) × κ ↦ tracePositiveLinearMap n ℂ ℂ
      ((b p.2 : A) * (v ⟨p.1.1, p.1.2⟩ : A))) = fun p ↦ tracePositiveLinearMap n ℂ ℂ
        ((b p.2 : A) * toFun Y ⟨p.1.1, p.1.2⟩) from funext fun p ↦ by rw [hv]]
    exact hYdiv) hvd (hvn.trans_le hmr₀)).1.trans_lt hvlt
  exact ⟨hN.1, hϱ.1, hα, hα0, hΩ, hΩ0, hout, h0, hW, y₀, hy₀C,
    fun h ↦ (h ▸ hlt).ne rfl, hy₀d, (hy₀n.trans_lt hEα).trans_le hmr, hy₀n, hlt, hy₀c, hy₀W⟩

end LatticeGauge.LargeField
