/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoefficientIdentification
public import GibbsMeasure.Model.LatticeGauge.LargeField.FreeResponseExistence
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariantDirection
public import GibbsMeasure.Model.LatticeGauge.SignedBondLimit

/-!
# The Ward identity of the localised Hessian kernel

`YM3/YM3_main.tex` @5d883a6, "Gauge cancellation and the moment tensor" (L43172–43181): "For a
polynomially growing coarse site function `χ`, (II-129-31) makes `𝖧^{[j]} ∂χ` a gradient, with
zero `DᵀD` image. Every local Hessian annihilates this vector. The summability just proved permits
the response and domain sums to be interchanged, giving the Ward identity (II-129-76)."

* `trivialPairChart_colour_gauge`: in one colour `t`, moving the trivial-pair chart along the
  gradient direction `(∇^ξ θ ⊗ t, 0)` is the gauge transformation by `u(x) = exp(-i s θ(x) t)` on
  the incident bonds (all exponents commute);
* `fderiv_fderiv_reading_gradient_eq_zero`: **every local Hessian annihilates a gradient in the
  colour of the other direction**, when the reading is analytic at `0` and invariant whenever two
  points of a ball represent pairs related by a unitary gauge transformation on the incident bonds
  (the source's property of the reading, L42686–42688);
* `responsePair_freeResponseInfinite_single`: `𝔥_X(t δ_c) = (𝔨^c ⊗ t, Dᵀ D 𝔨^c ⊗ t)`;
  `sum_responsePair_sub_eq_gradient`: if the response of `∂δ_x` is a fine gradient `∇^ξ θ`
  (II-129-31), the response pair of `t ∂δ_x` is `(∇^ξ θ ⊗ t, 0)`;
* `sum_localizedHessianOfPointed_sub_eq_zero`,
  `sum_hessianKernel_localizedHessianOfPointed_sub_eq_zero`: the Ward identity (II-129-76 at
  `χ = δ_x`) of one local Hessian and, with the summability, of the kernel `Π`;
* at the regular companion: `exists_freeResponseKernel_regularConstants` (the constants of
  (II-56-6) at level `j + 1`, `exists_freeResponseKernel_bounds`),
  `sum_hessianKernel_regularHessian_sub_eq_zero` (the Ward identity of `Π` from the estimates of
  (7.2) and the gauge invariance of the readings on the usable ball; the free-response columns
  exist and are unique, `existsUnique_isFreeResponseColumn`, and give II-129-31 by
  `exists_fineGradient_eq_sum_freeResponseKernel_sub`), and
  `moment2_regularHessianKernel_eq_of_gauge`,
  `regularCoefficient_eq_betaCoefficient_of_gauge`: **`e_j = 𝖼𝖿(Ê^{(j+1)})` (II-129-75, II-56-18)
  reduced to those inputs and the signed bond law II-129-77** of the regular Hessian kernel;
* `signedBondLaw_regularHessian_of_tendsto` (**reduction of II-129-77** at the regular companion,
  L43168–43171): the signed bond law of the regular Hessian kernel from functionals of the torus
  fields invariant under the lattice isometries whose colour-averaged Hessians converge to it
  (`signedBondLaw_of_tendsto`); at the source these are the finite totals (II-16-38,
  `ConstructionData.finiteTotal` in FiniteTotal), their invariance II-55-67 and the limit
  II-129-74.

Owed at the actual objects (YM3-STEP-PROGRAMME): the core estimate (the estimates of (7.2) at the
regular companion), the gauge invariance of the readings of the regular companion, and the signed
bond law (the isometry covariance of the finite totals, II-55-67, and the limit II-129-74). Proved:
the existence and uniqueness of the free-response columns and the bounds (II-56-6)
(`FreeResponseExistence`), and II-129-31 from them (`FreeResponseGradient`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- `exp (a T) exp (b T) = exp ((a + b) T)`: multiples of one matrix commute. -/
theorem exp_smul_mul_exp_smul (T : Matrix n n ℂ) (a b : ℂ) :
    NormedSpace.exp (a • T) * NormedSpace.exp (b • T) = NormedSpace.exp ((a + b) • T) := by
  rw [add_smul, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
    (((Commute.refl T).smul_left a).smul_right b)
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix n n ℂ)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix n n ℂ)).symm ▸ edist_lt_top _ _)]

/-- **A gradient direction in one colour is a gauge direction of the trivial-pair chart**: on an
incident bond `l` of `X`, the chart of `r (k ⊗ t, k' ⊗ t) + s (∇^ξ θ ⊗ t, 0)` is the gauge
transform of the chart of `r (k ⊗ t, k' ⊗ t)` by `u(x) = exp(-i s θ(x) t)` (`ξ = L^{-j}`). -/
theorem trivialPairChart_colour_gauge {L : ℕ} [NeZero L] (M j : ℕ) (X : Finset (ι → ℤ))
    (t : tracelessSubmodule n) (k k' : LatticeLink (ι → ℤ) ι → ℝ) (θ : (ι → ℤ) → ℝ) (r : ℂ)
    (s : ℝ) {l : LatticeLink (ι → ℤ) ι} (hl : l ∈ incidentFineLinks L M j X) :
    (trivialPairChart L M j X
        (r • ((fun l ↦ k l • t, fun l ↦ k' l • t) : IncidentPairSpace (ι := ι) n L M j X) +
          (s : ℂ) • ((fun l ↦ fineGradient L j θ l • t, 0) :
            IncidentPairSpace (ι := ι) n L M j X))).1 l =
      (pairGaugeTransform (fun i ↦ (Pi.single i 1 : ι → ℤ))
        (fun x ↦ expUnit (Complex.I • ((-(s * θ x) : ℝ) : ℂ) • (t : Matrix n n ℂ)))
        (trivialPairChart L M j X
          (r • ((fun l ↦ k l • t, fun l ↦ k' l • t) :
            IncidentPairSpace (ι := ι) n L M j X)))).1 l ∧
    (trivialPairChart L M j X
        (r • ((fun l ↦ k l • t, fun l ↦ k' l • t) : IncidentPairSpace (ι := ι) n L M j X) +
          (s : ℂ) • ((fun l ↦ fineGradient L j θ l • t, 0) :
            IncidentPairSpace (ι := ι) n L M j X))).2 l =
      (pairGaugeTransform (fun i ↦ (Pi.single i 1 : ι → ℤ))
        (fun x ↦ expUnit (Complex.I • ((-(s * θ x) : ℝ) : ℂ) • (t : Matrix n n ℂ)))
        (trivialPairChart L M j X
          (r • ((fun l ↦ k l • t, fun l ↦ k' l • t) :
            IncidentPairSpace (ι := ι) n L M j X)))).2 l := by
  have hL : ((L : ℂ) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  set T : Matrix n n ℂ := (t : Matrix n n ℂ) with hT
  constructor
  · refine Units.ext ?_
    simp only [trivialPairChart, pairTwist, pairGaugeTransform, gaugeTransform, Pi.smul_apply,
      dite_eq_left hl, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Units.val_mul, coe_expUnit,
      coe_expUnit_inv, Pi.one_apply, mul_one, Submodule.coe_smul, Submodule.coe_add,
      Submodule.coe_smul_of_tower, ← Complex.coe_smul, smul_smul, ← add_smul, ← neg_smul]
    rw [exp_smul_mul_exp_smul, exp_smul_mul_exp_smul]
    congr 2
    simp only [fineGradient, levelSpacing, Abelian.gradient_apply, LatticeLink.target]
    push_cast
    field_simp
    ring
  · simp only [trivialPairChart, pairTwist, pairGaugeTransform, Pi.smul_apply,
      dite_eq_left hl, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.zero_apply, smul_zero,
      add_zero, zero_add, coe_expUnit, coe_expUnit_inv, Submodule.coe_smul,
      Submodule.coe_smul_of_tower, ← Complex.coe_smul, smul_smul]
    have hc : Commute ((r * ((k' l : ℝ) : ℂ)) • T)
        (NormedSpace.exp ((Complex.I * ((-(s * θ l.site) : ℝ) : ℂ)) • T)) :=
      (((Commute.refl T).smul_left _).smul_right _).exp_right
    rw [← hc.eq, mul_assoc, ← neg_smul, exp_smul_mul_exp_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]

/-- **Every local Hessian annihilates a gradient in the colour of the other direction** (YM3
L43174–43176, "Every local Hessian annihilates this vector"): if the reading
`v ↦ F(P[v])` of a domain `X` is analytic at `0` and takes equal values at two points of the ball
`p v < R` whose pairs are related on the incident bonds by a unitary gauge transformation (the
source's property of the reading, L42686–42688), then for real fields `k, k'`, `θ` and a
self-adjoint colour `t`, `D²(F ∘ P)(0) [(k ⊗ t, k' ⊗ t), (∇^ξ θ ⊗ t, 0)] = 0`. -/
theorem fderiv_fderiv_reading_gradient_eq_zero {L : ℕ} [NeZero L] {M j : ℕ}
    {X : Finset (ι → ℤ)} {F : Pair ι n (ι → ℤ) → ℂ}
    (hf : AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
      F (trivialPairChart L M j X v)) 0)
    (p : Seminorm ℂ (IncidentPairSpace (ι := ι) n L M j X)) {R : ℝ} (hR : 0 < R)
    (hG : ∀ v v' : IncidentPairSpace (ι := ι) n L M j X, p v < R → p v' < R →
      ∀ u : (ι → ℤ) → (Matrix n n ℂ)ˣ, (∀ x, (u x : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      (∀ l ∈ incidentFineLinks L M j X,
        (trivialPairChart L M j X v').1 l = (pairGaugeTransform (fun i ↦ (Pi.single i 1 : ι → ℤ))
          u (trivialPairChart L M j X v)).1 l ∧
        (trivialPairChart L M j X v').2 l = (pairGaugeTransform (fun i ↦ (Pi.single i 1 : ι → ℤ))
          u (trivialPairChart L M j X v)).2 l) →
      F (trivialPairChart L M j X v') = F (trivialPairChart L M j X v))
    (t : tracelessSubmodule n) (ht : IsSelfAdjoint (t : Matrix n n ℂ))
    (k k' : LatticeLink (ι → ℤ) ι → ℝ) (θ : (ι → ℤ) → ℝ) :
    fderiv ℂ (fderiv ℂ fun v : IncidentPairSpace (ι := ι) n L M j X ↦
        F (trivialPairChart L M j X v)) 0
      ((fun l ↦ k l • t, fun l ↦ k' l • t) : IncidentPairSpace (ι := ι) n L M j X)
      ((fun l ↦ fineGradient L j θ l • t, 0) : IncidentPairSpace (ι := ι) n L M j X) = 0 := by
  set w : IncidentPairSpace (ι := ι) n L M j X := (fun l ↦ k l • t, fun l ↦ k' l • t) with hw
  set a : IncidentPairSpace (ι := ι) n L M j X := (fun l ↦ fineGradient L j θ l • t, 0) with ha
  refine fderiv_fderiv_apply_eq_zero_of_eventually_eq hf.contDiffAt w a ?_
  have hc : Continuous fun q : ℂ × ℝ ↦ ‖q.1‖ * p w + ‖q.2‖ * p a := by fun_prop
  have h0 : (fun q : ℂ × ℝ ↦ ‖q.1‖ * p w + ‖q.2‖ * p a) (0, 0) < R := by simpa using hR
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with q hq
  have hpa : 0 ≤ ‖q.2‖ * p a := mul_nonneg (norm_nonneg _) (apply_nonneg p a)
  have hw' : p (q.1 • w) < R := by
    rw [map_smul_eq_mul]
    linarith
  have hv : p (q.1 • w + (q.2 : ℂ) • a) < R := by
    refine (map_add_le_add p _ _).trans_lt ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, Complex.norm_real]
    exact hq
  refine hG _ _ hw' hv _ (fun x ↦ ?_) (fun l hl ↦ trivialPairChart_colour_gauge M j X t k k' θ
    q.1 q.2 hl)
  have hsa : IsSelfAdjoint ((-(q.2 * θ x)) • (t : Matrix n n ℂ)) := (IsSelfAdjoint.all _).smul ht
  have hu := (selfAdjoint.expUnitary ⟨_, hsa⟩).2
  rw [selfAdjoint.expUnitary_coe] at hu
  rw [coe_expUnit]
  exact hu

omit [DecidableEq n] in
/-- **The response directions of one coarse bond** (II-56-6 with `Dᵀ D = fineCurlTranspose ∘
fineCurl`): `𝔥_X(t δ_c) = (𝔨^c ⊗ t, Dᵀ D 𝔨^c ⊗ t)`, a pair of real multiples of the colour `t`. -/
theorem responsePair_freeResponseInfinite_single (D : ConstructionData ι n) (M j : ℕ)
    (X : Finset (ι → ℤ)) (c : LatticeLink (ι → ℤ) ι) (t : tracelessSubmodule n) :
    responsePair D.L M j X (freeResponseInfinite D j) (Pi.single c t) =
      ((fun l ↦ freeResponseKernel D.L j c l • t,
        fun l ↦ fineCurlTranspose D.L j (fineCurl D.L j (freeResponseKernel D.L j c)) l • t) :
          IncidentPairSpace (ι := ι) n D.L M j X) := by
  have hH : freeResponseInfinite D j (Pi.single c t) = fun b ↦ freeResponseKernel D.L j c b • t :=
    funext (freeResponseInfinite_single D j c t)
  refine Prod.ext (funext fun l ↦ freeResponseInfinite_single D j c t l) (funext fun l ↦ ?_)
  have hcomp : freeResponseInfinite D j (Pi.single c t) ∘ LatticeLink.equivCubicalCell.symm =
      fun e ↦ (LinearMap.toSpanSingleton ℝ (tracelessSubmodule n) t)
        ((freeResponseKernel D.L j c ∘ LatticeLink.equivCubicalCell.symm) e) := by
    funext e
    simp [hH, LinearMap.toSpanSingleton_apply]
  change ((D.L : ℂ) ^ (2 * j)) • CubicalCochain.codiff (fun μ ↦ Pi.single μ 1) 1
    (CubicalCochain.coboundary (fun μ ↦ Pi.single μ 1) 1
      (freeResponseInfinite D j (Pi.single c t) ∘ LatticeLink.equivCubicalCell.symm))
        (LatticeLink.equivCubicalCell (l : LatticeLink (ι → ℤ) ι)) = _
  rw [hcomp, CubicalCochain.coboundary_map_linearMap, CubicalCochain.codiff_map_linearMap]
  simp only [LinearMap.toSpanSingleton_apply]
  rw [fineCurlTranspose_fineCurl_eq, mul_smul, show ((D.L : ℂ) ^ (2 * j)) =
    (((D.L : ℝ) ^ (2 * j) : ℝ) : ℂ) by push_cast; rfl]
  rfl

omit [DecidableEq n] in
/-- **The response of a coarse gradient is a gradient** (from II-129-31 at `λ = δ_x`): if
`∑_ν (𝔨^{⟨x - e_ν, ν⟩} - 𝔨^{⟨x, ν⟩}) = ∇^ξ θ` (the response of `∂δ_x` is the fine gradient of `θ`),
then `∑_ν (𝔥_X(t δ_{⟨x - e_ν, ν⟩}) - 𝔥_X(t δ_{⟨x, ν⟩})) = (∇^ξ θ ⊗ t, 0)`: the `Dᵀ D` image of a
gradient vanishes. -/
theorem sum_responsePair_sub_eq_gradient (D : ConstructionData ι n) (M j : ℕ)
    (X : Finset (ι → ℤ)) (x : ι → ℤ) (θ : (ι → ℤ) → ℝ)
    (hθ : ∀ l, ∑ ν, (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩ l -
      freeResponseKernel D.L j ⟨x, ν⟩ l) = fineGradient D.L j θ l)
    (t : tracelessSubmodule n) :
    ∑ ν, (responsePair D.L M j X (freeResponseInfinite D j) (Pi.single ⟨x - Pi.single ν 1, ν⟩ t) -
      responsePair D.L M j X (freeResponseInfinite D j) (Pi.single ⟨x, ν⟩ t)) =
    ((fun l ↦ fineGradient D.L j θ l • t, 0) : IncidentPairSpace (ι := ι) n D.L M j X) := by
  simp only [responsePair_freeResponseInfinite_single]
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · simp only [Prod.fst_sum, Prod.fst_sub, Finset.sum_apply, Pi.sub_apply]
    rw [← hθ (l : LatticeLink (ι → ℤ) ι), Finset.sum_smul]
    simp only [sub_smul]
  · simp only [Prod.snd_sum, Prod.snd_sub, Finset.sum_apply, Pi.sub_apply, Pi.zero_apply]
    set Φ := (CubicalCochain.codiff (R := ℝ) (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 1).comp
      (CubicalCochain.coboundary (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 1) with hΦ
    have hD (h : LatticeLink (ι → ℤ) ι → ℝ) (b : LatticeLink (ι → ℤ) ι) :
        fineCurlTranspose D.L j (fineCurl D.L j h) b =
          (D.L : ℝ) ^ (2 * j) * Φ (h ∘ LatticeLink.equivCubicalCell.symm)
            (LatticeLink.equivCubicalCell b) :=
      fineCurlTranspose_fineCurl_eq D.L j h b
    have hsum : ∑ ν, (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩ ∘
          LatticeLink.equivCubicalCell.symm -
        freeResponseKernel D.L j ⟨x, ν⟩ ∘ LatticeLink.equivCubicalCell.symm) =
        fun e ↦ (levelSpacing D.L j)⁻¹ * (CubicalCochain.coboundary (fun μ ↦ Pi.single μ 1) 0
          (θ ∘ CubicalCell.vertexEquiv.symm) e) := by
      funext e
      simp only [Finset.sum_apply, Pi.sub_apply, Function.comp_apply, hθ, fineGradient]
      rw [Abelian.gradient_apply_eq_coboundary, Equiv.apply_symm_apply]
    have hzero : Φ (fun e ↦ (levelSpacing D.L j)⁻¹ * (CubicalCochain.coboundary
        (fun μ ↦ Pi.single μ 1) 0 (θ ∘ CubicalCell.vertexEquiv.symm) e)) = 0 := by
      have hcb := CubicalCochain.coboundary_map_linearMap (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ))
        (LinearMap.lsmul ℝ ℝ ((levelSpacing D.L j)⁻¹)) (θ ∘ CubicalCell.vertexEquiv.symm)
      simp only [LinearMap.lsmul_apply, smul_eq_mul] at hcb
      rw [hΦ, AddMonoidHom.comp_apply, ← hcb, CubicalCochain.coboundary_coboundary, map_zero]
    have hlin : ∑ ν, (fineCurlTranspose D.L j (fineCurl D.L j
          (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩)) l -
        fineCurlTranspose D.L j (fineCurl D.L j (freeResponseKernel D.L j ⟨x, ν⟩)) l) = 0 := by
      have h2 (ν : ι) : fineCurlTranspose D.L j (fineCurl D.L j
            (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩)) l -
          fineCurlTranspose D.L j (fineCurl D.L j (freeResponseKernel D.L j ⟨x, ν⟩)) l =
          (D.L : ℝ) ^ (2 * j) * (Φ (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩ ∘
            LatticeLink.equivCubicalCell.symm) (LatticeLink.equivCubicalCell (l :
              LatticeLink (ι → ℤ) ι)) -
            Φ (freeResponseKernel D.L j ⟨x, ν⟩ ∘ LatticeLink.equivCubicalCell.symm)
              (LatticeLink.equivCubicalCell (l : LatticeLink (ι → ℤ) ι))) := by
        rw [hD, hD, mul_sub]
      have h3 : ∑ ν, (Φ (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩ ∘
            LatticeLink.equivCubicalCell.symm) (LatticeLink.equivCubicalCell (l :
              LatticeLink (ι → ℤ) ι)) -
            Φ (freeResponseKernel D.L j ⟨x, ν⟩ ∘ LatticeLink.equivCubicalCell.symm)
              (LatticeLink.equivCubicalCell (l : LatticeLink (ι → ℤ) ι))) =
          Φ (∑ ν, (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩ ∘
            LatticeLink.equivCubicalCell.symm - freeResponseKernel D.L j ⟨x, ν⟩ ∘
              LatticeLink.equivCubicalCell.symm))
            (LatticeLink.equivCubicalCell (l : LatticeLink (ι → ℤ) ι)) := by
        rw [map_sum, Finset.sum_apply]
        simp only [map_sub, Pi.sub_apply]
      rw [Finset.sum_congr rfl fun ν _ ↦ h2 ν, ← Finset.mul_sum, h3, hsum, hzero, Pi.zero_apply,
        mul_zero]
    calc _ = (∑ ν, (fineCurlTranspose D.L j (fineCurl D.L j
          (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩)) l -
        fineCurlTranspose D.L j (fineCurl D.L j (freeResponseKernel D.L j ⟨x, ν⟩)) l)) • t := by
          rw [Finset.sum_smul]
          simp only [sub_smul]
      _ = 0 := by rw [hlin, zero_smul]

section Ward

variable {κ : Type*} [Fintype κ]

omit [DecidableEq n] [Fintype κ] in
/-- The colours of a basis of `𝔰𝔲(n)`-coordinates are self-adjoint. -/
theorem isSelfAdjoint_colourVector (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (a : κ) : IsSelfAdjoint ((colourVector b a : tracelessSubmodule n) : Matrix n n ℂ) :=
  (b a).2.1

/-- **The Ward identity of one local Hessian** (YM3 L43172–43176 at `χ = δ_x`): if the reading
`v ↦ Ê(X, P[v], z - h_M)` of a wall-connected domain `X ∋ cubeOf M z` is analytic at `0` and
gauge invariant on a `p`-ball (L42686–42688), and the response of `∂δ_x` is the fine gradient of
some `θ` (II-129-31), then
`∑_ν (Q(X, z, c, ⟨x - e_ν, ν⟩) - Q(X, z, c, ⟨x, ν⟩)) = 0` for the localised Hessian `Q` at the
infinite free response. -/
theorem sum_localizedHessianOfPointed_sub_eq_zero (D : ConstructionData ι n) [NeZero D.L]
    (M j : ℕ) {E : Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ}
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (X : Finset (ι → ℤ)) (z : ι → ℤ)
    (hf : AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n D.L M j X ↦
      E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart D.L M j X v)) 0)
    (p : Seminorm ℂ (IncidentPairSpace (ι := ι) n D.L M j X)) {R : ℝ} (hR : 0 < R)
    (hG : ∀ v v' : IncidentPairSpace (ι := ι) n D.L M j X, p v < R → p v' < R →
      ∀ u : (ι → ℤ) → (Matrix n n ℂ)ˣ, (∀ x, (u x : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      (∀ l ∈ incidentFineLinks D.L M j X,
        (trivialPairChart D.L M j X v').1 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : ι → ℤ)) u (trivialPairChart D.L M j X v)).1 l ∧
        (trivialPairChart D.L M j X v').2 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : ι → ℤ)) u (trivialPairChart D.L M j X v)).2 l) →
      E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart D.L M j X v') =
        E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart D.L M j X v))
    (x : ι → ℤ) (θ : (ι → ℤ) → ℝ)
    (hθ : ∀ l, ∑ ν, (freeResponseKernel D.L j ⟨x - Pi.single ν 1, ν⟩ l -
      freeResponseKernel D.L j ⟨x, ν⟩ l) = fineGradient D.L j θ l)
    (c : LatticeLink (ι → ℤ) ι) :
    ∑ ν, (localizedHessianOfPointed D.L M j E (freeResponseInfinite D j) b X z c
        ⟨x - Pi.single ν 1, ν⟩ -
      localizedHessianOfPointed D.L M j E (freeResponseInfinite D j) b X z c ⟨x, ν⟩) = 0 := by
  classical
  by_cases hX : cubeOf M z ∈ X ∧
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected
  · simp only [localizedHessianOfPointed, hX, and_self, ↓reduceIte]
    set G := fderiv ℂ (fderiv ℂ fun v : IncidentPairSpace (ι := ι) n D.L M j X ↦
      E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart D.L M j X v)) 0 with hGdef
    have key (a : κ) : ∑ ν, ((G (responsePair D.L M j X (freeResponseInfinite D j)
          (Pi.single c (colourVector b a))) (responsePair D.L M j X (freeResponseInfinite D j)
            (Pi.single ⟨x - Pi.single ν 1, ν⟩ (colourVector b a)))).re -
        (G (responsePair D.L M j X (freeResponseInfinite D j)
          (Pi.single c (colourVector b a))) (responsePair D.L M j X (freeResponseInfinite D j)
            (Pi.single ⟨x, ν⟩ (colourVector b a)))).re) = 0 := by
      have h1 : ∑ ν, ((G (responsePair D.L M j X (freeResponseInfinite D j)
            (Pi.single c (colourVector b a))) (responsePair D.L M j X (freeResponseInfinite D j)
              (Pi.single ⟨x - Pi.single ν 1, ν⟩ (colourVector b a)))).re -
          (G (responsePair D.L M j X (freeResponseInfinite D j)
            (Pi.single c (colourVector b a))) (responsePair D.L M j X (freeResponseInfinite D j)
              (Pi.single ⟨x, ν⟩ (colourVector b a)))).re) =
          (G (responsePair D.L M j X (freeResponseInfinite D j) (Pi.single c (colourVector b a)))
            (∑ ν, (responsePair D.L M j X (freeResponseInfinite D j)
              (Pi.single ⟨x - Pi.single ν 1, ν⟩ (colourVector b a)) -
              responsePair D.L M j X (freeResponseInfinite D j)
                (Pi.single ⟨x, ν⟩ (colourVector b a))))).re := by
        rw [map_sum, Complex.re_sum]
        simp only [map_sub, Complex.sub_re]
      rw [h1, sum_responsePair_sub_eq_gradient D M j X x θ hθ,
        responsePair_freeResponseInfinite_single, hGdef,
        fderiv_fderiv_reading_gradient_eq_zero hf p hR hG _ (isSelfAdjoint_colourVector b a) _ _
          θ, Complex.zero_re]
    rw [Finset.sum_congr rfl fun ν _ ↦ (mul_sub _ _ _).symm, ← Finset.mul_sum,
      Finset.sum_congr rfl fun ν _ ↦ (Finset.sum_sub_distrib _ _).symm, Finset.sum_comm,
      Finset.sum_congr rfl fun a _ ↦ key a, Finset.sum_const_zero, mul_zero]
  · simp only [localizedHessianOfPointed_of_not hX, sub_self, Finset.sum_const_zero]

/-- **The Ward identity of the localised Hessian kernel** (II-129-76 at `χ = δ_x`, YM3
L43172–43181): under the hypotheses of `sum_localizedHessianOfPointed_sub_eq_zero` on every
wall-connected domain (the free-response columns exist and are unique,
`existsUnique_isFreeResponseColumn`, and the response of every `∂δ_x` is a fine gradient,
II-129-31, `exists_fineGradient_eq_sum_freeResponseKernel_sub`), where the domain and base-point
series are summable (the summability of II-56-86),
`∑_ν (Π(c, ⟨x - e_ν, ν⟩) - Π(c, ⟨x, ν⟩)) = 0`. -/
theorem sum_hessianKernel_localizedHessianOfPointed_sub_eq_zero (D : ConstructionData ι n)
    [NeZero D.L] (M j : ℕ) {E : Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ}
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hf : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n D.L M j X ↦
        E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart D.L M j X v)) 0)
    (p : (X : Finset (ι → ℤ)) → Seminorm ℂ (IncidentPairSpace (ι := ι) n D.L M j X)) {R : ℝ}
    (hR : 0 < R)
    (hG : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v v' : IncidentPairSpace (ι := ι) n D.L M j X, p X v < R → p X v' < R →
      ∀ u : (ι → ℤ) → (Matrix n n ℂ)ˣ, (∀ x, (u x : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      (∀ l ∈ incidentFineLinks D.L M j X,
        (trivialPairChart D.L M j X v').1 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : ι → ℤ)) u (trivialPairChart D.L M j X v)).1 l ∧
        (trivialPairChart D.L M j X v').2 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : ι → ℤ)) u (trivialPairChart D.L M j X v)).2 l) →
      E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart D.L M j X v') =
        E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart D.L M j X v))
    (hsX : ∀ (z : ι → ℤ) (c c' : LatticeLink (ι → ℤ) ι), Summable fun X : CubeDomain (cubeOf M z) ↦
      localizedHessianOfPointed D.L M j E (freeResponseInfinite D j) b X z c c')
    (hsz : ∀ c c' : LatticeLink (ι → ℤ) ι, Summable fun z ↦
      pointedKernel M (localizedHessianOfPointed D.L M j E (freeResponseInfinite D j) b) c c' z)
    (c : LatticeLink (ι → ℤ) ι) (x : ι → ℤ) :
    ∑ ν, (hessianKernel M (localizedHessianOfPointed D.L M j E (freeResponseInfinite D j) b) c
        ⟨x - Pi.single ν 1, ν⟩ -
      hessianKernel M (localizedHessianOfPointed D.L M j E (freeResponseInfinite D j) b) c
        ⟨x, ν⟩) = 0 := by
  obtain ⟨θ, hθx⟩ := exists_fineGradient_eq_sum_freeResponseKernel_sub D.L j
    (fun c ↦ existsUnique_isFreeResponseColumn j c) x
  set Q := localizedHessianOfPointed D.L M j E (freeResponseInfinite D j) b with hQ
  have hpt (z : ι → ℤ) : ∑ ν, (pointedKernel M Q c ⟨x - Pi.single ν 1, ν⟩ z -
      pointedKernel M Q c ⟨x, ν⟩ z) = 0 := by
    unfold pointedKernel
    simp only [← Summable.tsum_sub (hsX z _ _) (hsX z _ _)]
    rw [← Summable.tsum_finsetSum fun ν _ ↦ (hsX z c _).sub (hsX z c _)]
    exact (tsum_congr fun X : CubeDomain (cubeOf M z) ↦
      sum_localizedHessianOfPointed_sub_eq_zero D M j b X.1 z (hf X.1 z X.2.1 X.2.2) (p X.1) hR
        (hG X.1 z X.2.1 X.2.2) x θ hθx c).trans tsum_zero
  unfold hessianKernel
  simp only [← Summable.tsum_sub (hsz _ _) (hsz _ _)]
  rw [← Summable.tsum_finsetSum fun ν _ ↦ (hsz c _).sub (hsz c _)]
  exact (tsum_congr hpt).trans tsum_zero

end Ward

section Regular

/-- **The constants of (II-56-6) at level `j + 1`** for the regular Hessian kernel
(`exists_freeResponseKernel_bounds`): the kernel bounds of
`exists_abs_pointedKernel_regularHessian_le` and a rate `m > 0` with `m ≤ δ_H / 3` and
`3 M m ≤ κ / 4`. -/
theorem exists_freeResponseKernel_regularConstants (D : ConstructionData (Fin 3) (Fin 2))
    [NeZero D.L] (j : ℕ) {κa : ℝ} (hκ : 4 * Real.log 9216 + 9 ≤ κa) :
    ∃ CH δH m : ℝ, 0 ≤ CH ∧ 0 < m ∧ m ≤ δH / 3 ∧ m * (D.M * 3) ≤ κa / 4 ∧
      (∀ c b : LatticeLink (Fin 3 → ℤ) (Fin 3), |freeResponseKernel D.L (j + 1) c b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖)) ∧
      (∀ (c b : LatticeLink (Fin 3 → ℤ) (Fin 3)) (ν : Fin 3), (D.L : ℝ) ^ (j + 1) *
        |freeResponseKernel D.L (j + 1) c ⟨b.site + Pi.single ν 1, b.dir⟩ -
          freeResponseKernel D.L (j + 1) c b| ≤
          CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖)) ∧
      ∀ c b : LatticeLink (Fin 3 → ℤ) (Fin 3), |fineCurlTranspose D.L (j + 1)
        (fineCurl D.L (j + 1) (freeResponseKernel D.L (j + 1) c)) b| ≤
          CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖) := by
  obtain ⟨CH, δH, hCH, hδH, -, H⟩ := exists_freeResponseKernel_bounds (ι := Fin 3) D.L
  have hκ0 : 0 < κa := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 9216)
    linarith
  have hM : (0 : ℝ) ≤ D.M := Nat.cast_nonneg _
  refine ⟨CH, δH, min (δH / 3) (κa / (4 * ((D.M : ℝ) * 3 + 1))), by linarith,
    lt_min (by positivity) (by positivity), min_le_left _ _, ?_,
    fun c b ↦ (H (j + 1) c b).1, fun c b ν ↦ (H (j + 1) c b).2.1 ν,
    fun c b ↦ (H (j + 1) c b).2.2⟩
  calc min (δH / 3) (κa / (4 * ((D.M : ℝ) * 3 + 1))) * (D.M * 3)
      ≤ κa / (4 * ((D.M : ℝ) * 3 + 1)) * (D.M * 3) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ κa / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- **The Ward identity of the regular Hessian kernel** (II-129-76 at `χ = δ_x`, YM3
L43172–43181, at the regular companion): under the estimates of (7.2) at the usable norm (with
(II-56-6), `exists_freeResponseKernel_bounds`, they give the summability of II-56-86,
`exists_abs_pointedKernel_regularHessian_le`) and the gauge invariance of the readings of the
regular companion on the usable ball (L42686–42688),
`∑_ν (Π(c, ⟨x - e_ν, ν⟩) - Π(c, ⟨x, ν⟩)) = 0`. The free-response columns at level `j + 1` exist
and are unique (`existsUnique_isFreeResponseColumn`) and give the gradient property II-129-31 at
`λ = δ_x` (`exists_fineGradient_eq_sum_freeResponseKernel_sub`). The two inputs are owed at the
actual objects (YM3-STEP-PROGRAMME). -/
theorem sum_hessianKernel_regularHessian_sub_eq_zero (D : ConstructionData (Fin 3) (Fin 2))
    [NeZero D.L]
    (j : ℕ) (p : Prefix j) {r 𝒜 κa : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜)
    (hκ : 4 * Real.log 9216 + 9 ≤ κa)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
          regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) v)
    (hA : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        ‖regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)‖ ≤
          𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hG : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v v' : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X,
      usableNorm (Fin 2) D.L D.M (j + 1) X v < r → usableNorm (Fin 2) D.L D.M (j + 1) X v' < r →
      ∀ u : (Fin 3 → ℤ) → (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (∀ x, (u x : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) →
      (∀ l ∈ incidentFineLinks D.L D.M (j + 1) X,
        (trivialPairChart D.L D.M (j + 1) X v').1 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) u (trivialPairChart D.L D.M (j + 1) X v)).1 l ∧
        (trivialPairChart D.L D.M (j + 1) X v').2 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) u (trivialPairChart D.L D.M (j + 1) X v)).2 l) →
      regularCompanion D Matrix.pauliTracelessBasis j p X (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ))
          (trivialPairChart D.L D.M (j + 1) X v') =
        regularCompanion D Matrix.pauliTracelessBasis j p X (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ))
          (trivialPairChart D.L D.M (j + 1) X v))
    (c : LatticeLink (Fin 3 → ℤ) (Fin 3)) (x : Fin 3 → ℤ) :
    ∑ ν, (hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c
        ⟨x - Pi.single ν 1, ν⟩ -
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c ⟨x, ν⟩) = 0 := by
  obtain ⟨CH, δH, m, hCH, hm, hmδ, hmA, hk, hg, hDD⟩ :=
    exists_freeResponseKernel_regularConstants D j hκ
  obtain ⟨C, hC⟩ := exists_abs_pointedKernel_regularHessian_le D j p hr h𝒜 hCH hm hmδ hmA hκ hf
    hA hk hg hDD
  have hf0 (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ) (h1 : cubeOf D.M z ∈ X)
      (h2 : ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected) :
      AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
        regularCompanion D Matrix.pauliTracelessBasis j p X
          (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) 0 :=
    hf X z h1 h2 0 (by rw [map_zero]; exact hr)
  have hsz (c c' : LatticeLink (Fin 3 → ℤ) (Fin 3)) : Summable fun z ↦
      pointedKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c c' z := by
    have hC0 : 0 ≤ C := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1
      ((abs_nonneg _).trans (hC c c' 0).2)
    refine Summable.of_norm_bounded
      (((Equiv.subLeft c'.site).summable_iff.2 (summable_exp_neg_mul_oneNorm hm)).mul_left C)
      fun z ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hC c c' z).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
    have h0 := oneNorm_nonneg (c.site - z)
    change -m * (oneNorm (c.site - z) + oneNorm (c'.site - z)) ≤ -m * oneNorm (c'.site - z)
    nlinarith
  exact sum_hessianKernel_localizedHessianOfPointed_sub_eq_zero D D.M (j + 1)
    Matrix.pauliTracelessBasis hf0 (fun X ↦ usableNorm (Fin 2) D.L D.M (j + 1) X) hr hG
    (fun z c c' ↦ (hC c c' z).1) hsz c x

/-- **`e_j = 𝖼𝖿(Ê^{(j+1)})` reduced to the signed bond law** (eq:real-progression-coefficient,
L43824–43832; II-129-75, L42772–42784; proof L43166–43229): on an admitted prefix, under the
estimates of (7.2) at the usable norm, the gauge invariance of the readings of the regular
companion on the usable ball (L42686–42688) and the signed bond law of the regular Hessian kernel
(II-129-77 with the translations),
`∑_u Π_{μν}(u) u_ρ u_σ = e_j (δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ} - 2 δ_{μν} δ_{ρσ})` for the source
displacement kernel `Π_{μν}(u) = Π(⟨0, μ⟩, ⟨u, ν⟩)`. The Ward identity II-129-76, the gradient
property II-129-31 and the absolute convergence of II-56-86 are proved here from these inputs,
with the existence of the free-response columns and the bounds (II-56-6)
(`sum_hessianKernel_regularHessian_sub_eq_zero`,
`exists_fineGradient_eq_sum_freeResponseKernel_sub`, `hasMoments3_regularHessianKernel`,
`exists_freeResponseKernel_bounds`); the inputs are owed at the actual objects
(YM3-STEP-PROGRAMME). -/
theorem moment2_regularHessianKernel_eq_of_gauge (D : ConstructionData (Fin 3) (Fin 2))
    [NeZero D.L]
    (j : ℕ) (p : Prefix j) {r 𝒜 κa : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜)
    (hκ : 4 * Real.log 9216 + 9 ≤ κa)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
          regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) v)
    (hA : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        ‖regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)‖ ≤
          𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hG : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v v' : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X,
      usableNorm (Fin 2) D.L D.M (j + 1) X v < r → usableNorm (Fin 2) D.L D.M (j + 1) X v' < r →
      ∀ u : (Fin 3 → ℤ) → (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (∀ x, (u x : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) →
      (∀ l ∈ incidentFineLinks D.L D.M (j + 1) X,
        (trivialPairChart D.L D.M (j + 1) X v').1 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) u (trivialPairChart D.L D.M (j + 1) X v)).1 l ∧
        (trivialPairChart D.L D.M (j + 1) X v').2 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) u (trivialPairChart D.L D.M (j + 1) X v)).2 l) →
      regularCompanion D Matrix.pauliTracelessBasis j p X (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ))
          (trivialPairChart D.L D.M (j + 1) X v') =
        regularCompanion D Matrix.pauliTracelessBasis j p X (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ))
          (trivialPairChart D.L D.M (j + 1) X v))
    (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p)
    (hcov : ∀ (g : AffineSignedPerm (Fin 3)) (c c' : LatticeLink (Fin 3 → ℤ) (Fin 3)),
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p)
          (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
            (fun i ↦ g.right.left (g.right.right i)) c)
          (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
            (fun i ↦ g.right.left (g.right.right i)) c') =
        ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
          ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) *
            hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c c')
    (μ ν ρ σ : Fin 3) :
    moment2 (fun μ ν u ↦
        hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) ⟨0, μ⟩ ⟨u, ν⟩)
          μ ν ρ σ =
      regularCoefficient D j p *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) μ ρ * (1 : Matrix (Fin 3) (Fin 3) ℝ) ν σ +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) μ σ * (1 : Matrix (Fin 3) (Fin 3) ℝ) ν ρ -
            2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * (1 : Matrix (Fin 3) (Fin 3) ℝ) ρ σ) := by
  obtain ⟨CH, δH, m, hCH, hm, hmδ, hmA, hk, hg, hDD⟩ :=
    exists_freeResponseKernel_regularConstants D j hκ
  exact moment2_regularHessianKernel_eq D hp
    (fun X z h1 h2 ↦ hf X z h1 h2 0 (by rw [map_zero]; exact hr))
    (hasMoments3_regularHessianKernel D j p hr h𝒜 hCH hm hmδ hmA hκ hf hA hk hg hDD) hcov
    (sum_hessianKernel_regularHessian_sub_eq_zero D j p hr h𝒜 hκ hf hA hG) μ ν ρ σ

/-- **`e_j` is the source coefficient at every distinct pair** (II-56-18, L42786–42792), reduced
as in `moment2_regularHessianKernel_eq_of_gauge`. -/
theorem regularCoefficient_eq_betaCoefficient_of_gauge (D : ConstructionData (Fin 3) (Fin 2))
    [NeZero D.L]
    (j : ℕ) (p : Prefix j) {r 𝒜 κa : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜)
    (hκ : 4 * Real.log 9216 + 9 ≤ κa)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
          regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) v)
    (hA : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        ‖regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)‖ ≤
          𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hG : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v v' : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X,
      usableNorm (Fin 2) D.L D.M (j + 1) X v < r → usableNorm (Fin 2) D.L D.M (j + 1) X v' < r →
      ∀ u : (Fin 3 → ℤ) → (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (∀ x, (u x : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) →
      (∀ l ∈ incidentFineLinks D.L D.M (j + 1) X,
        (trivialPairChart D.L D.M (j + 1) X v').1 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) u (trivialPairChart D.L D.M (j + 1) X v)).1 l ∧
        (trivialPairChart D.L D.M (j + 1) X v').2 l = (pairGaugeTransform
          (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) u (trivialPairChart D.L D.M (j + 1) X v)).2 l) →
      regularCompanion D Matrix.pauliTracelessBasis j p X (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ))
          (trivialPairChart D.L D.M (j + 1) X v') =
        regularCompanion D Matrix.pauliTracelessBasis j p X (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ))
          (trivialPairChart D.L D.M (j + 1) X v))
    (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p)
    (hcov : ∀ (g : AffineSignedPerm (Fin 3)) (c c' : LatticeLink (Fin 3 → ℤ) (Fin 3)),
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p)
          (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
            (fun i ↦ g.right.left (g.right.right i)) c)
          (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
            (fun i ↦ g.right.left (g.right.right i)) c') =
        ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
          ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) *
            hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c c')
    {μ ν : Fin 3} (hμν : μ ≠ ν) :
    regularCoefficient D j p = betaCoefficient (fun u ↦
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) ⟨0, μ⟩ ⟨u, ν⟩) μ ν := by
  obtain ⟨CH, δH, m, hCH, hm, hmδ, hmA, hk, hg, hDD⟩ :=
    exists_freeResponseKernel_regularConstants D j hκ
  exact regularCoefficient_eq_betaCoefficient D hp
    (fun X z h1 h2 ↦ hf X z h1 h2 0 (by rw [map_zero]; exact hr))
    (hasMoments3_regularHessianKernel D j p hr h𝒜 hCH hm hmδ hmA hκ hf hA hk hg hDD) hcov
    (sum_hessianKernel_regularHessian_sub_eq_zero D j p hr h𝒜 hκ hf hA hG) hμν

/-- **Reduction of the signed bond law II-129-77 at the regular companion** (YM3 L43168–43171,
"Suppose the finite totals are invariant under lattice isometries. Their Hessians then satisfy the
corresponding signed bond identity. Pass to the limit in (II-129-74)"): if functionals `F_a` of the
logarithmic fields of the tori `(ℤ/N_a)^3`, analytic at `0`, are invariant near `0` under every
lattice isometry, and their colour-averaged real Hessians
`⅓ ∑_a Re D²F_a(0)[t_a δ_{pr c}, t_a δ_{pr c'}]` (Pauli basis) converge to the regular Hessian
kernel `Π(c, c')`, then `Π(g c, g c') = ς_g(c) ς_g(c') Π(c, c')` — the hypothesis `hcov` of
`moment2_regularHessianKernel_eq_of_gauge`. At the source `F_a` are the finite totals
`𝒫[E^𝔴](e^{iB})` (II-16-38) of the regular finite families, `hinv` is Proposition II-55-67 summed
over the base points and `hlim` is (II-129-74) averaged over the colours. The totals are
`ConstructionData.finiteTotal` at the canonical axial representative `U_j(W)`
(`ConstructionData.blockBackground`, FiniteTotal); their invariance and the limit are owed at the
actual objects (YM3-STEP-PROGRAMME). -/
theorem signedBondLaw_regularHessian_of_tendsto (D : ConstructionData (Fin 3) (Fin 2)) (j : ℕ)
    (p : Prefix j) {α : Type*} {l : Filter α} [l.NeBot] (N : α → ℕ) [∀ a, NeZero (N a)]
    (F : (a : α) →
      (LatticeLink (Fin 3 → ZMod (N a)) (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ) → ℂ)
    (hF : ∀ a, AnalyticAt ℂ (F a) 0)
    (hinv : ∀ a (g : AffineSignedPerm (Fin 3)),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 3 → ZMod (N a)) (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ),
        F a (latticeIsometryCLM (ZMod (N a)) (Matrix (Fin 2) (Fin 2) ℂ) g Z) = F a Z)
    (hlim : ∀ c c' : LatticeLink (Fin 3 → ℤ) (Fin 3), Tendsto (fun a ↦
      (Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ k, (polarization (F a)
        ⟨ZMod.torusCast (N a) c.site, c.dir⟩
          ((colourVector Matrix.pauliTracelessBasis k : Matrix (Fin 2) (Fin 2) ℂ))
        ⟨ZMod.torusCast (N a) c'.site, c'.dir⟩
          ((colourVector Matrix.pauliTracelessBasis k : Matrix (Fin 2) (Fin 2) ℂ))).re) l
      (𝓝 (hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c c')))
    (g : AffineSignedPerm (Fin 3)) (c c' : LatticeLink (Fin 3 → ℤ) (Fin 3)) :
    hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p)
        (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) *
          hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c c' :=
  signedBondLaw_of_tendsto _ N F hF hinv hlim g c c'

end Regular

end LatticeGauge.LargeField
