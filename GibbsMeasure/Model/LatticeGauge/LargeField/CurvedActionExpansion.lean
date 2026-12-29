/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCubicTerm
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.FieldStrength
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementInverseWitness
public import GibbsMeasure.Model.LatticeGauge.SingleLink
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary

/-!
# The quadratic form of the action on the Landau gauge

T. Bałaban, CMP 102 (1985) 277, (41)–(43), p. 284: on the configurations with the Landau gauge
condition `R D⋆ A = 0` the quadratic form `½ ⟨A, Δ A⟩` of the expansion (26) is replaced by its
gauge-invariant extension `½ ⟨A, Δ_π A⟩` of CMP 99 (1985) 389, (3.119)–(3.120), p. 419, and the
action reads `A(U₀) + ⟨A, J⟩ + ½ ⟨A, Δ_π A⟩ + V₀(A)` (41). The carrier's `Δ_π` is
`Multiscale.gaugeComplementHessian` (`𝖲ᴴ H 𝖲`, `𝖲 = 1 - D 𝖵`, `𝖵` the Landau gauge function),
on all links of the torus `(ℤ/n)^ι` at unit spacing (the print's operators are on a domain with
Dirichlet conditions, CMP 99 p. 417).

* `star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau`: on the
  coordinates `v` of a field `Y` in a basis `b` with `R D⋆ v = 0`, `v* Δ_π v` is the Hessian
  of the action along `Y` (`backgroundHessian`), the form that enters, at `re τ = re tr` and
  `Y = η A`, the second-order term of
  `LargeField.zpow_mul_domainWilsonAction_twistField_eq_current_hessian`.
* `LargeField.zpow_mul_domainWilsonAction_twistField_eq_current_gaugeComplementHessian`: the action
  (41) on the torus: for a basis `b` of the Hermitian matrices orthonormal for `re tr`, on the
  fields whose coordinates `v` satisfy `R D⋆ v = 0`, the second-order term of the expansion is
  `½ η^{d-2} n⁻¹ Re (v* Δ_π v)`;
  `LargeField.zpow_mul_domainWilsonAction_twistField_eq_gaugeComplementHessian_hermitian`
  (the same at `Matrix.hermitianBasis`, `τ = tr` and the averaging `Q'` of the print (the cell
  matrix of `gaugeAverageKernel` of the contour family at `Ad W`)).
* `conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_zero_of_transport`: a `1`-form carried
  along its own links by `Ad U⁻¹` has no colour divergence, `D⋆ v = 0`;
  `LargeField.exists_gaugeComplementHessian_hermitian_curved_witness`: the premises of (41) hold
  together, for every averaging `Q'`, at a curved `SU(2)` background on `(ℤ/2)^2` and a field
  (`σ₁` on the links of one direction) that does not commute with the holonomy of a plaquette
  through its link (the Landau condition through `D⋆ v = 0`).
* The Landau projection does the work (namespace `Multiscale`): the pointwise locality of `D`,
  `D⋆` and `Δ_U` (`conjTranspose_torusDiffMatrix_submatrix_mulVec_apply_eq_zero`,
  `torusDiffMatrix_submatrix_mulVec_apply_eq_zero`, `laplacianOn_mulVec_apply_eq_zero`); the rows
  of layer `0` of the print's averaging are unit rows, so `Q'*` is the identity on the fields
  vanishing off layer `0` (`conjTranspose_averageOn_gaugeAverageKernel_mulVec_eq_of_layer`);
  `Δ_U f = Q'* μ` gives `R f = 0`
  (`multiscaleLandauProjection_mulVec_eq_zero_of_laplacianOn_mulVec_eq`), hence `R f = 0` for
  every `f` vanishing at the sites of positive layer and their neighbours
  (`multiscaleLandauProjection_gaugeAverageKernel_mulVec_eq_zero_of_layer`); `R ≠ 0` as soon as one
  site is not a corner (`multiscaleLandauProjection_ne_zero_of_layerCorner_ne`); the colour
  divergence of a field on one link
  (`conjTranspose_torusDiffMatrix_adjointColour_mulVec_apply_of_eq_zero`).
  `LargeField.exists_gaugeComplementHessian_hermitian_landau_range_witness`: the premises of (41)
  at the print's averaging hold together at a curved `SU(n)` background with `D⋆ v ≠ 0`,
  `R ≠ 0` and `R D⋆ v = 0`.

## The current of a domain (CMP 102b (26)–(28), p. 282)

The action (5) sums the plaquettes contained in `Ω₀`; its first-order term (27) pairs the field
with `J = D⋆ η⁻² Im ∂U₀`, `D⋆` the transpose of `D` into those plaquettes. For a finite set `P`
of plaquettes this is `J_P = η⁻¹ D⋆(1_P F)`: the codifferential `covariantCurlAdjoint` of the
field strength `F = η⁻² ℑ ∂U₀` (`plaquetteFieldStrength`) with the weights of the indicator of
`P` (the weight form of `sum_trace_covariantSquareCurl_single_mul`).

* `trace_covariantExtCurl_mul_imaginaryPart_plaquetteHolonomy`: `τ (T_p(Y) ℑ W_p) =
  -τ (i C_p(Y) W_p)`, `C_p` the linearised holonomy and `T_p` the covariant curl;
  `neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_covariantCurlAdjoint_ite`: the first variation on
  `P` is `∑_l τ (Y(l) D⋆(1_P ℑ W)(l))`; `covariantCurlAdjoint_ite_imaginaryPart_eq_pow_three_smul`:
  `D⋆(1_P ℑ W) = η³ J_P`.
* `smul_covariantCurlAdjoint_ite_univ_eq_current`: on all plaquettes `J_P` is the current;
  `smul_covariantCurlAdjoint_ite_eq_current_of_forall_mem`: so it is at a link all of whose
  plaquettes lie in `P`; `covariantCurlAdjoint_ite_eq_zero_of_forall_notMem`: it vanishes off the
  links of `P`.
* `zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_covariantCurlAdjoint`: (27) on any `P`,
  the coefficient of `t` is `⟨A, J_P⟩`.
* `LargeField.zpow_mul_domainWilsonAction_twistField_eq_covariantCurlAdjoint_hessian`: the
  expansion (26)–(27) of `domainWilsonAction Ω₀` at any domain, `P` the contained plaquettes,
  alongside the torus form `LargeField.zpow_mul_domainWilsonAction_twistField_eq_current_hessian`.
* (28) for `J_P`: `norm_covariantCurlAdjoint_ite_le` (`‖D⋆(1_P F)(l)‖` by the two squares per
  transverse direction), `norm_skewPlaquette_plaquetteFieldStrength_le` (`‖F̃‖ ≤ η⁻² ‖∂W - 1‖`),
  `norm_smul_covariantCurlAdjoint_ite_le_of_meets` (`‖J_P(l)‖ ≤ 2 |ι| ε η⁻³` when the plaquettes
  through `l` are within `ε` of `1`); in the class (2) at the constant threshold `α₀`,
  `norm_smul_covariantCurlAdjoint_ite_le_of_mem_domainRegularSet` (`‖J_P(b)‖ ≤ 2 |ι| α₀ L^{-2j} η⁻³`
  at every link of layer `j`) and, at the links all of whose plaquettes lie in `P`,
  `norm_smul_covariantCurlAdjoint_ite_lt_of_mem_domainRegularSet` (`‖J_P(b)‖ < εl_j (L^j η)⁻³`).
* (40) on the layer of the plaquette:
  `abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt_of_mem_domainRegularSet`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **`⟨A, Δ A⟩ = ⟨A, Δ_π A⟩` on the Landau gauge** (T. Bałaban, CMP 102 (1985) 277, p. 284,
before (41): on the configurations with `R D⋆ A = 0` the form `Δ` is replaced by `Δ_π`; CMP 99
(1985) 389, (3.119)–(3.120), p. 419; the print's operators are on a domain with Dirichlet
conditions, CMP 99 p. 417, here all links of the torus at unit spacing): for a positive trace `τ`
with `τ (x y) = τ (y x)`, a basis `b` of the self-adjoint part orthonormal for `re τ`, a
background `W`, the averaging `Q'` and the weight `a` of the Landau gauge function, and a field
`Y` whose coordinates `v` in `b` satisfy `R D⋆ v = 0` (`multiscaleLandauProjection` after `Dᴴ`,
at the colour field `Ad W`), the `Δ_π` form of `v` (`gaugeComplementHessian`) is the Hessian of
the action along `Y` at `re τ` (`backgroundHessian`: the second derivative at `t = 0` of
`∑_p re τ (1 - (e^{i t Y} W)(∂p))`). -/
theorem star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau
    [PartialOrder A] [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (hY : multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = 0) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((backgroundHessian (Pi.single · 1) W (Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ :
          A →L[ℂ] ℂ))) univ Y : ℝ) : ℂ) := by
  have h := star_dotProduct_add_hessianCurlCorrection_mulVec_eq_of_landau L k Ω b τ htr hb W Q'
    a hY
  simp only [hessianCurlCorrection, add_sub_cancel] at h
  rw [h]
  exact star_dotProduct_torusHessianMatrix_mulVec b _ W Y

end LatticeGauge

namespace LatticeGauge

/-! ### The current of a domain (CMP 102b (27)–(28)) -/

section DomainCurrent

open ComplexStarModule

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)

/-- **The linearised plaquette holonomy and the covariant curl pair alike with `ℑ U(∂p)`**: for a
real trace `τ` (`τ (a b) = τ (b a)`, `τ (a⋆) = τ a`), a unitary background `W`, a Lie-algebra
field `Y` and a plaquette `p` with holonomy `W_p`, `τ (T_p(Y) ℑ W_p) = -τ (i C_p(Y) W_p)`, where
`C_p` is the linearised holonomy (`pathHolonomyDeriv`, `covariantCurlC_coe`) and `T_p` the
covariant curl (`covariantExtCurl`): `C_p - T_p = (Ad_{W_p} - 1) s`
(`covariantCurlC_sub_covariantExtCurl`), and `Ad_{W_p}⁻¹` fixes `ℑ W_p`. -/
theorem trace_covariantExtCurl_mul_imaginaryPart_plaquetteHolonomy (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    τ (covariantExtCurl e W (fun l ↦ (Y l : A)) p *
        (ℑ ((plaquetteHolonomy e W p : unitary A) : A) : A)) =
      -τ ((Complex.I • pathHolonomyDeriv W e Y p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e W p : unitary A) : A)) := by
  have hC := covariantCurlC_sub_covariantExtCurl e W (fun l ↦ (Y l : A)) p
  rw [covariantCurlC_coe] at hC
  have hsa := isSelfAdjoint_pathHolonomyDeriv (e := e) (W := W) Y p.site (plaquetteWord p)
  generalize plaquetteHolonomy e W p = P at hC ⊢
  have hfix : star (P : A) * (ℑ (P : A) : A) * (P : A) = (ℑ (P : A) : A) := by
    have h := imaginaryPart_unitary_mul_mul_star (star P) (P : A)
    rw [Unitary.coe_star, star_star, Unitary.coe_star_mul_self, one_mul] at h
    exact h.symm
  have hconj (s : A) : τ (unitaryConj P s * (ℑ (P : A) : A)) = τ (s * (ℑ (P : A) : A)) := by
    rw [unitaryConj_apply, mul_assoc, mul_assoc, hτ (P : A), mul_assoc, hfix]
  rw [smul_mul_assoc, ← trace_mul_imaginaryPart τ hτ hτs hsa, eq_add_of_sub_eq' hC, add_mul,
    map_add, sub_mul, map_sub, hconj, sub_self, add_zero]

variable [Fintype ι]

/-- **The first variation on a set of plaquettes pairs the field with `D⋆(1_P ℑ ∂U)`** (T. Bałaban,
CMP 102 (1985) 277, (27), p. 282: from hermiticity of `DA`, `∑_{p ∈ Ω₀} Im tr (DA)(p) U₀(∂p)` is
the pairing of `A` with `D⋆ Im ∂U₀`, `D⋆` the transpose of `D` into the plaquettes of `Ω₀`): for a
real trace `τ`, a finite set `P` of plaquettes of a finite lattice, a unitary background `W` and a
Lie-algebra field `Y`, `-∑_{p ∈ P} τ (i C_p(Y) W_p) = ∑_l τ (Y(l) D⋆(1_P ℑ W)(l))`, `C_p` the
linearised holonomy, `W_p` the plaquette holonomy and `D⋆(1_P ℑ W)` the codifferential
(`covariantCurlAdjoint`) of `p ↦ ℑ W_p` on `P`, extended by zero. -/
theorem neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_covariantCurlAdjoint_ite [Fintype X]
    [DecidableEq X] (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτs : ∀ a, τ (star a) = τ a)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (P : Finset (LatticePlaquette X ι)) :
    -∑ p ∈ P, τ ((Complex.I • pathHolonomyDeriv W e Y p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e W p : unitary A) : A)) =
      ∑ l, τ ((Y l : A) * covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
        (ℑ ((plaquetteHolonomy e W p : unitary A) : A) : A)) l) := by
  have hB := sum_bilinear_covariantExtCurl e W ((LinearMap.mul ℝ A).compr₂ (τ : A →ₗ[ℝ] ℝ))
    (fun u v w ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', ContinuousLinearMap.coe_coe,
        unitaryConj_apply]
      have hu : star (u : A) * u = 1 := Unitary.coe_star_mul_self u
      have e : (u : A) * v * star (u : A) * ((u : A) * w * star (u : A)) =
          (u : A) * (v * w * star (u : A)) := by
        calc _ = (u : A) * v * (star (u : A) * u) * w * star (u : A) := by
              simp only [mul_assoc]
          _ = _ := by rw [hu, mul_one]; simp only [mul_assoc]
      rw [e, hτ, mul_assoc, hu, mul_one])
    (fun l ↦ (Y l : A)) (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
      (ℑ ((plaquetteHolonomy e W p : unitary A) : A) : A))
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', ContinuousLinearMap.coe_coe] at hB
  rw [← hB, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
    (Finset.sum_subset (Finset.subset_univ P) fun p _ hp ↦ ?_)
  · rw [ite_eq_left hp, one_smul,
      trace_covariantExtCurl_mul_imaginaryPart_plaquetteHolonomy e τ hτ hτs W Y p]
  · rw [ite_eq_right hp, zero_smul, mul_zero, map_zero]

/-- **`D⋆(1_P ℑ ∂U) = η³ J_P`**: for `η ≠ 0` the codifferential of `p ↦ ℑ W_p` on `P` (extended by
zero) is `η³` times `J_P = η⁻¹ D⋆(1_P F)`, `F = η⁻² ℑ ∂W` the field strength
(`plaquetteFieldStrength`, `unitsImPart_unitary`). -/
theorem covariantCurlAdjoint_ite_imaginaryPart_eq_pow_three_smul [DecidableEq X] {η : ℝ}
    (hη : η ≠ 0) (W : LatticeLink X ι → unitary A) (P : Finset (LatticePlaquette X ι))
    (l : LatticeLink X ι) :
    covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
        (ℑ ((plaquetteHolonomy e W p : unitary A) : A) : A)) l =
      η ^ 3 • (η⁻¹ • covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
        plaquetteFieldStrength (A := A) e η W p) l) := by
  have hF (p : LatticePlaquette X ι) : η ^ 2 • plaquetteFieldStrength (A := A) e η W p =
      (ℑ ((plaquetteHolonomy e W p : unitary A) : A) : A) := by
    rw [plaquetteFieldStrength, smul_inv_smul₀ (pow_ne_zero 2 hη), unitsImPart_unitary]
  have hG : (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
      (ℑ ((plaquetteHolonomy e W p : unitary A) : A) : A)) = η ^ 2 • fun p ↦
        (if p ∈ P then (1 : ℝ) else 0) • plaquetteFieldStrength (A := A) e η W p := by
    funext p
    rw [Pi.smul_apply, ← hF p, smul_comm]
  have h3 : η ^ 3 * η⁻¹ = η ^ 2 := by
    rw [pow_succ, mul_inv_cancel_right₀ hη]
  rw [hG, LinearMap.map_smul_of_tower, Pi.smul_apply, smul_smul, h3]

/-- **On all plaquettes the current of a domain is the current**: `η⁻¹ D⋆(1 F) = J_η`, `F` the
field strength (`current_eq_smul_covariantCurlAdjoint`). -/
theorem smul_covariantCurlAdjoint_ite_univ_eq_current [Fintype X] [DecidableEq X] (η : ℝ)
    (W : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    η⁻¹ • covariantCurlAdjoint e W (fun p ↦ (if p ∈ (Finset.univ :
        Finset (LatticePlaquette X ι)) then (1 : ℝ) else 0) •
          plaquetteFieldStrength (A := A) e η W p) l =
      current e (ContinuousLinearMap.id ℂ A) η W l := by
  simp only [Finset.mem_univ, ↓reduceIte, one_smul]
  exact (current_eq_smul_covariantCurlAdjoint e η W l).symm

/-- **At a link all of whose plaquettes lie in `P` the current of `P` is the current**: if every
plaquette through `l` is in `P`, then `η⁻¹ D⋆(1_P F)(l) = J_η(l)`, `F` the field strength: the
codifferential at `l` reads only the plaquettes through `l`
(`covariantCurlAdjoint_congr_of_mem_links`, `current_eq_smul_covariantCurlAdjoint`). -/
theorem smul_covariantCurlAdjoint_ite_eq_current_of_forall_mem [DecidableEq X] (η : ℝ)
    (W : LatticeLink X ι → unitary A) (P : Finset (LatticePlaquette X ι)) {l : LatticeLink X ι}
    (hl : ∀ p : LatticePlaquette X ι, l ∈ p.links e → p ∈ P) :
    η⁻¹ • covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
        plaquetteFieldStrength (A := A) e η W p) l =
      current e (ContinuousLinearMap.id ℂ A) η W l := by
  rw [current_eq_smul_covariantCurlAdjoint e η W l]
  refine congrArg (η⁻¹ • ·) (covariantCurlAdjoint_congr_of_mem_links e W fun p hp ↦ ?_)
  simp only [ite_eq_left (hl p hp), one_smul]

/-- **Off the links of `P` the current of `P` vanishes**: if no plaquette of `P` has `l` as a link,
then `D⋆(1_P F)(l) = 0` for every plaquette field `F`. -/
theorem covariantCurlAdjoint_ite_eq_zero_of_forall_notMem [DecidableEq X]
    (W : LatticeLink X ι → unitary A) (P : Finset (LatticePlaquette X ι))
    (F : LatticePlaquette X ι → A) {l : LatticeLink X ι} (hl : ∀ p ∈ P, l ∉ p.links e) :
    covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) • F p) l = 0 := by
  refine (covariantCurlAdjoint_congr_of_mem_links e W (F' := 0) fun p hp ↦ ?_).trans ?_
  · simp only [Pi.zero_apply, ite_eq_right fun h ↦ hl p h hp, zero_smul]
  · rw [map_zero, Pi.zero_apply]

/-- **The codifferential of a field restricted to `P` is bounded by the two squares per transverse
direction**: for every plaquette field `F`,
`‖D⋆(1_P F)(l)‖ ≤ ∑_ν (‖F̃(x; μ, ν)‖ + ‖F̃(x - e ν; μ, ν)‖)`, `l = ⟨x, μ⟩` and `F̃` the oriented
extension (`skewPlaquette`): each weight of `1_P` is `0` or `1` (`covariantCurlAdjoint_apply`,
`skewPlaquette_smul_weight`). -/
theorem norm_covariantCurlAdjoint_ite_le [DecidableEq X] (W : LatticeLink X ι → unitary A)
    (P : Finset (LatticePlaquette X ι)) (F : LatticePlaquette X ι → A) (l : LatticeLink X ι) :
    ‖covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) • F p) l‖ ≤
      ∑ ν, (‖skewPlaquette F l.site l.dir ν‖ + ‖skewPlaquette F (l.site - e ν) l.dir ν‖) := by
  have h01 (c : Prop) [Decidable c] : |(if c then (1 : ℝ) else 0)| ≤ 1 := by
    by_cases hc : c <;> simp [hc]
  have hq (x : X) (ν : ι) :
      |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x l.dir ν| ≤ 1 := by
    unfold symmPlaquette
    split_ifs <;> first | exact h01 _ | simp
  rw [covariantCurlAdjoint_apply e W]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
  rw [skewPlaquette_smul_weight, skewPlaquette_smul_weight, map_smul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hq _ _)
  · rw [norm_smul, Real.norm_eq_abs, norm_unitaryConj_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (hq _ _)

omit [Fintype ι] in
/-- **The field strength of a unitary configuration is bounded by its plaquette defect**:
`‖F̃(y; μ, ν)‖ ≤ η⁻² ‖∂W(y; μ, ν) - 1‖`, `F̃` the oriented extension of
`F = η⁻² ℑ ∂W` (`skewPlaquette_plaquetteFieldStrength`), from `ℑ 1 = 0` and `‖ℑ x‖ ≤ ‖x‖`. -/
theorem norm_skewPlaquette_plaquetteFieldStrength_le (η : ℝ) (W : LatticeLink X ι → unitary A)
    (y : X) (μ ν : ι) :
    ‖skewPlaquette (plaquetteFieldStrength (A := A) e η W) y μ ν‖ ≤
      (η ^ 2)⁻¹ * ‖((squareHolonomy e W y μ ν : unitary A) : A) - 1‖ := by
  have h1 : (ℑ (1 : A) : A) = 0 := by
    rw [imaginaryPart_eq_zero_iff.2 (IsSelfAdjoint.one A), ZeroMemClass.coe_zero]
  rw [skewPlaquette_plaquetteFieldStrength, unitsImPart_unitary, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (sq_nonneg η))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg η))
  calc ‖(ℑ ((squareHolonomy e W y μ ν : unitary A) : A) : A)‖ =
        ‖(ℑ (((squareHolonomy e W y μ ν : unitary A) : A) - 1) : A)‖ := by
          rw [map_sub, AddSubgroupClass.coe_sub, h1, sub_zero]
    _ ≤ ‖((squareHolonomy e W y μ ν : unitary A) : A) - 1‖ := norm_coe_imaginaryPart_le _

/-- **The current of `P` at a link is bounded by the plaquettes through it**: for `η > 0`, if
every plaquette with both end points of `l` as corners is within `ε` of `1`, then
`‖η⁻¹ D⋆(1_P F)(l)‖ ≤ 2 |ι| ε η⁻³`, `F` the field strength, for every set `P` of plaquettes (the
staples of `l`, `LargeField.norm_pathHolonomy_stapleWord_sub_one_le_of_meets`,
`norm_skewPlaquette_plaquetteFieldStrength_le`, `norm_covariantCurlAdjoint_ite_le`). -/
theorem norm_smul_covariantCurlAdjoint_ite_le_of_meets [DecidableEq X] {η : ℝ} (hη : 0 < η)
    (W : LatticeLink X ι → unitary A) (P : Finset (LatticePlaquette X ι)) (l : LatticeLink X ι)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e {l.site} → p.Meets e {l.site + e l.dir} →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε) :
    ‖η⁻¹ • covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
        plaquetteFieldStrength (A := A) e η W p) l‖ ≤ 2 * Fintype.card ι * ε * (η ^ 3)⁻¹ := by
  have hη2 : 0 ≤ (η ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg η)
  have hsq (ν : ι) : ‖skewPlaquette (plaquetteFieldStrength (A := A) e η W) l.site l.dir ν‖ +
      ‖skewPlaquette (plaquetteFieldStrength (A := A) e η W) (l.site - e ν) l.dir ν‖ ≤
        2 * ε * (η ^ 2)⁻¹ := by
    obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e W l.site l.dir ν
    have h1 := LargeField.norm_pathHolonomy_stapleWord_sub_one_le_of_meets e W l.site l.dir ν hε
      hW true
    have h2 := LargeField.norm_pathHolonomy_stapleWord_sub_one_le_of_meets e W l.site l.dir ν hε
      hW false
    rw [ht] at h1
    rw [hf, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one,
      CStarRing.norm_coe_unitary_inv_sub_one] at h2
    have b1 := norm_skewPlaquette_plaquetteFieldStrength_le e η W l.site l.dir ν
    have b2 := norm_skewPlaquette_plaquetteFieldStrength_le e η W (l.site - e ν) l.dir ν
    have c1 := mul_le_mul_of_nonneg_left h1 hη2
    have c2 := mul_le_mul_of_nonneg_left h2 hη2
    linarith
  have h3 : (η ^ 3)⁻¹ = (η ^ 2)⁻¹ * η⁻¹ := by
    rw [← mul_inv, ← pow_succ]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hη)]
  calc η⁻¹ * ‖covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
        plaquetteFieldStrength (A := A) e η W p) l‖ ≤
      η⁻¹ * ∑ ν, (‖skewPlaquette (plaquetteFieldStrength (A := A) e η W) l.site l.dir ν‖ +
        ‖skewPlaquette (plaquetteFieldStrength (A := A) e η W) (l.site - e ν) l.dir ν‖) :=
        mul_le_mul_of_nonneg_left (norm_covariantCurlAdjoint_ite_le e W P _ l)
          (inv_nonneg.2 hη.le)
    _ ≤ η⁻¹ * ∑ _ν : ι, 2 * ε * (η ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ ↦ hsq ν) (inv_nonneg.2 hη.le)
    _ = 2 * Fintype.card ι * ε * (η ^ 3)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h3]
        ring

/-- **(28) for the current of a domain, at every link of the class** (T. Bałaban, CMP 102 (1985)
277, (28), p. 282, for the current `J_P = η⁻¹ D⋆(1_P F)` of (27) on a set `P` of plaquettes): if
`U` lies in the class (2) at the constant threshold `α₀` (any link observable `S`) on `Y`, then
for every `η > 0`, every set `P` and every link `b` meeting `Y`, of layer `j`,
`‖J_P(b)‖ ≤ 2 |ι| α₀ L^{-2j} η⁻³`: the plaquettes through `b` meet `Y` and have layer at least
`j`. On the links of layer `0` this is (28) with `2 |ι| α₀` for `α₀`; on the links all of whose
plaquettes lie in `P` the current of `P` is the current, and the class with `D⋆ ∂U` gives (28)
without loss (`norm_smul_covariantCurlAdjoint_ite_lt_of_mem_domainRegularSet`). -/
theorem norm_smul_covariantCurlAdjoint_ite_le_of_mem_domainRegularSet [DecidableEq X] {L : ℕ}
    [NeZero L] {η : ℝ} (hη : 0 < η) {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A}
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {Ω : ℕ → Finset X} {k : ℕ} {Y : Set X}
    {U : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e S L (fun _ ↦ α₀) (fun _ ↦ α₀) Ω k Y)
    (P : Finset (LatticePlaquette X ι)) {b : LatticeLink X ι} (hb : b.Meets e Y) :
    ‖η⁻¹ • covariantCurlAdjoint e U (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
        plaquetteFieldStrength (A := A) e η U p) b‖ ≤
      2 * Fintype.card ι * (α₀ * levelSpacing L (linkLayer e k Ω b) ^ 2) * (η ^ 3)⁻¹ := by
  refine norm_smul_covariantCurlAdjoint_ite_le_of_meets e hη U P b
    (mul_nonneg hα₀ (pow_nonneg (levelSpacing_pos (NeZero.pos L) _).le 2)) fun p h₁ h₂ ↦ ?_
  have hpY : p.Meets e Y := by
    rcases hb with h | h
    · exact h₁.mono (Set.singleton_subset_iff.2 h)
    · exact h₂.mono (Set.singleton_subset_iff.2 h)
  have hle : linkLayer e k Ω b ≤ plaquetteLayer e k Ω p :=
    max_le (LargeField.layer_le_plaquetteLayer_of_meets e k Ω h₁)
      (LargeField.layer_le_plaquetteLayer_of_meets e k Ω h₂)
  exact (hU.1 p hpY).le.trans (antitone_const_mul_levelSpacing_pow NeZero.one_le hα₀ 2 hle)

/-- **(28) for the current of a domain at the links inside it, with no loss** (T. Bałaban, CMP 102
(1985) 277, (28), p. 282): if `U` lies in the class (2) with Bałaban's `D⋆ ∂U`
(`domainRegularSet e (plaquetteDivergence e 1)`) on `Y`, `η > 0`, and every plaquette through
the link `b` (meeting `Y`, of layer `j`) lies in `P`, then the current of `P` at `b` is the
current (`smul_covariantCurlAdjoint_ite_eq_current_of_forall_mem`) and
`‖J_P(b)‖ < εl_j (L^j η)^{-3}` (`norm_current_lt_of_mem_domainRegularSet_plaquetteDivergence`). -/
theorem norm_smul_covariantCurlAdjoint_ite_lt_of_mem_domainRegularSet [DecidableEq X] {L : ℕ}
    {η : ℝ} (hη : 0 < η) {ε εl : ℕ → ℝ} {Ω : ℕ → Finset X} {k : ℕ} {Y : Set X}
    {U : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e (plaquetteDivergence e 1) L ε εl Ω k Y)
    (P : Finset (LatticePlaquette X ι)) {b : LatticeLink X ι} (hb : b.Meets e Y)
    (hP : ∀ p : LatticePlaquette X ι, b ∈ p.links e → p ∈ P) :
    ‖η⁻¹ • covariantCurlAdjoint e U (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
        plaquetteFieldStrength (A := A) e η U p) b‖ <
      εl (linkLayer e k Ω b) * ((L : ℝ) ^ linkLayer e k Ω b * η)⁻¹ ^ 3 := by
  rw [smul_covariantCurlAdjoint_ite_eq_current_of_forall_mem e η U P hP]
  exact norm_current_lt_of_mem_domainRegularSet_plaquetteDivergence e hη hU hb

end DomainCurrent

section DomainExpansion

open ComplexStarModule
open scoped Matrix.Norms.L2Operator

variable {X ι m : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [Fintype m]
  [DecidableEq m] (e : ι → X)

/-- **The first-order term of (26) on a domain is `⟨A, J⟩` with the current of the domain**
(T. Bałaban, CMP 102 (1985) 277, (26)–(28), p. 282: `∑_{p ∈ Ω₀} η^{d-2} Im tr (DA)(p) U₀(∂p) =
⟨A, J⟩`, `J = D⋆ η⁻² Im ∂U₀`, `D⋆` the transpose of `D` into the plaquettes of `Ω₀`): on any
finite set `P` of plaquettes of a finite lattice, the coefficient of `t` in
`LargeField.zpow_mul_domainWilsonAction_twistField_eq`,
`η^{d-4} ∑_{p ∈ P} -n⁻¹ re tr ((T₂ - T₁)(z_p) U₀(∂p))` with `z_p` the background generators of
`η A`, is `η^d ∑_b n⁻¹ re tr (A(b) J_P(b))`, `J_P = η⁻¹ D⋆(1_P F)` the codifferential
(`covariantCurlAdjoint`) of the field strength `F = η⁻² ℑ ∂U₀` (`plaquetteFieldStrength`) on `P`,
extended by zero. On all plaquettes `J_P` is the current
(`smul_covariantCurlAdjoint_ite_univ_eq_current`), the case
`zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_current`. -/
theorem zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_covariantCurlAdjoint [Fintype X]
    [DecidableEq X] (d : ℤ) {η : ℝ} (hη : η ≠ 0) (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (A : LatticeLink X ι → selfAdjoint (Matrix m m ℂ)) (P : Finset (LatticePlaquette X ι)) :
    η ^ (d - 4) * ∑ p ∈ P, -(Fintype.card m : ℝ)⁻¹ * reTrace m
        ((List.expProdTaylor 2 (backgroundGenerators e W (η • A) p.site (squareWord p)) -
          List.expProdTaylor 1 (backgroundGenerators e W (η • A) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) =
      η ^ d * ∑ l : LatticeLink X ι, (Fintype.card m : ℝ)⁻¹ * reTrace m
        ((A l : Matrix m m ℂ) * (η⁻¹ • covariantCurlAdjoint e W (fun p ↦
          (if p ∈ P then (1 : ℝ) else 0) •
            plaquetteFieldStrength (A := Matrix m m ℂ) e η W p) l)) := by
  have key := neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_covariantCurlAdjoint_ite e
    (reTrace m) reTrace_mul_comm reTrace_star W (η • A) P
  have hz (p : LatticePlaquette X ι) :
      List.expProdTaylor 2 (backgroundGenerators e W (η • A) p.site (squareWord p)) -
        List.expProdTaylor 1 (backgroundGenerators e W (η • A) p.site (squareWord p)) =
      Complex.I • pathHolonomyDeriv W e (η • A) p.site (plaquetteWord p) := by
    rw [List.expProdTaylor_two, List.expProdTaylor_one, add_sub_cancel_left,
      sum_backgroundGenerators]
    rfl
  have hY (l : LatticeLink X ι) :
      reTrace m (((η • A) l : Matrix m m ℂ) * covariantCurlAdjoint e W (fun p ↦
        (if p ∈ P then (1 : ℝ) else 0) •
          (ℑ ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ) :
            Matrix m m ℂ)) l) =
      η * (η ^ 3 * reTrace m ((A l : Matrix m m ℂ) * (η⁻¹ • covariantCurlAdjoint e W (fun p ↦
        (if p ∈ P then (1 : ℝ) else 0) •
          plaquetteFieldStrength (A := Matrix m m ℂ) e η W p) l))) := by
    rw [covariantCurlAdjoint_ite_imaginaryPart_eq_pow_three_smul e hη, Pi.smul_apply,
      selfAdjoint.val_smul, smul_mul_assoc, mul_smul_comm (η ^ 3) (A l : Matrix m m ℂ),
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h4 : η ^ (d - 4) * η ^ 4 = η ^ d := by
    rw [← zpow_natCast, ← zpow_add₀ hη]
    norm_num
  have hsum : ∑ p ∈ P, -(Fintype.card m : ℝ)⁻¹ * reTrace m
      ((Complex.I • pathHolonomyDeriv W e (η • A) p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) =
      (Fintype.card m : ℝ)⁻¹ * -∑ p ∈ P, reTrace m
        ((Complex.I • pathHolonomyDeriv W e (η • A) p.site (plaquetteWord p)) *
          ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp only [hz]
  rw [hsum, key]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hY, ← h4]
  ring

end DomainExpansion

section CubicSplitLayer

open NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X ι m : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype m] [DecidableEq m]

/-- **(40) on the layer of the plaquette** (T. Bałaban, CMP 102 (1985) 277, (40), p. 284:
`|V₀′(A, ∂p)| < 64 ε₂³ (C₁ B₃ ε₁ + ε₂) (L^j η)⁻⁴` for `p ∈ Ω_j`): if the background `W` lies in
the class (2) at the constant plaquette threshold `c` (`c = C₁ B₃ ε₁` in (14); any link
thresholds and link observable) on `Y`, the plaquette `p` meets `Y` and has layer `j`, `η > 0`,
`32 ε₂ ≤ 1`, and the field is below `ε₂ (L^j η)⁻¹` on the four links of `∂p` (the first bound
(32)), then `V₀′(A, ∂p)` of `abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt` is below
`64 ε₂³ (c + ε₂) (L^j η)⁻⁴`: the class gives `‖W(∂p) - 1‖ < c η² (L^j η)⁻²`, the hypothesis
(38) of that theorem at `s = L^j η ≥ η`. -/
theorem abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt_of_mem_domainRegularSet
    [DecidableEq X] (e : ι → X) {L : ℕ} [NeZero L] {η ε₂ c : ℝ} (hη : 0 < η)
    (hε₂ : 32 * ε₂ ≤ 1)
    {S : (LatticeLink X ι → unitary (Matrix m m ℂ)) → LatticeLink X ι → Matrix m m ℂ}
    {εl : ℕ → ℝ} {Ω : ℕ → Finset X} {k : ℕ} {Y : Set X}
    {W : LatticeLink X ι → unitary (Matrix m m ℂ)}
    (hW : W ∈ domainRegularSet e S L (fun _ ↦ c) εl Ω k Y)
    (A : LatticeLink X ι → selfAdjoint (Matrix m m ℂ)) {p : LatticePlaquette X ι}
    (hp : p.Meets e Y)
    (hA : ∀ l ∈ pathLinks e p.site (squareWord p), ‖(A l : Matrix m m ℂ)‖ <
      ε₂ * ((L : ℝ) ^ plaquetteLayer e k Ω p * η)⁻¹)
    {z : List (Matrix m m ℂ)}
    (hz : z = backgroundGenerators e W (η • A) p.site (squareWord p)) :
    |(η ^ 4)⁻¹ * (-(Fintype.card m : ℝ)⁻¹ * reTrace m ((List.expProdTaylor 4 z -
          List.expProdTaylor 3 z) *
            ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) +
        -(Fintype.card m : ℝ)⁻¹ * reTrace m (((z.map exp).prod - List.expProdTaylor 4 z) *
            ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ))) -
      (η ^ 4)⁻¹ * (-(2 * (Fintype.card m : ℝ))⁻¹ *
        reTrace m (z.sum * (List.expProdDeriv₂ z - z.sum * z.sum)))| <
      64 * ε₂ ^ 3 * (c + ε₂) * (((L : ℝ) ^ plaquetteLayer e k Ω p * η) ^ 4)⁻¹ := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ plaquetteLayer e k Ω p :=
    one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have hηs : η ≤ (L : ℝ) ^ plaquetteLayer e k Ω p * η := le_mul_of_one_le_left hη.le hL1
  have hη2 : η ^ 2 * (η ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hη.ne')
  have hc : c * levelSpacing L (plaquetteLayer e k Ω p) ^ 2 =
      c * η ^ 2 * (((L : ℝ) ^ plaquetteLayer e k Ω p * η) ^ 2)⁻¹ := by
    rw [levelSpacing, inv_pow, mul_pow, mul_inv]
    linear_combination (-(c * (((L : ℝ) ^ plaquetteLayer e k Ω p) ^ 2)⁻¹)) * hη2
  exact abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt e hη hηs hε₂ W A p hA
    ((hW.1 p hp).trans_eq hc) hz

end CubicSplitLayer

end LatticeGauge

namespace LatticeGauge

namespace LargeField

section DomainExpansion

open NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The expansion (26)–(27) of the action on a domain** (T. Bałaban, CMP 102 (1985) 277, (26),
(27), (29)–(30), p. 282, at any domain `Ω₀`, `P` the plaquettes contained in `Ω₀`): if `W` is the
background `U₀` as a `U(n)` field and `U = e^{i t η A} U₀` (`twistField`), `η ≠ 0`, then
`η^{d-4} A(U) = η^{d-4} A(U₀) + t ⟨A, J⟩ + t² ½ ⟨A, Δ A⟩ + t³ V⁽³⁾(A) + V₄(t A)` for
`A = domainWilsonAction Ω₀`: `⟨A, J⟩ = η^d ∑_b n⁻¹ re tr (A(b) J(b))` with the current of the
domain `J = η⁻¹ D⋆(1_P F)`, `F = η⁻² ℑ ∂U₀`, of (27)–(28)
(`zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_covariantCurlAdjoint`),
`½ ⟨A, Δ A⟩ = ½ η^{d-4} n⁻¹` times the Hessian on `P` of the action along `η A`
(`zpow_mul_sum_neg_reTrace_expProdTaylor_three_sub_two_eq_backgroundHessian`), and the cubic
coefficient and the remainder (31) as in `zpow_mul_domainWilsonAction_twistField_eq`. At `Ω₀`
the whole torus, `J` is the current (`smul_covariantCurlAdjoint_ite_univ_eq_current`) and this is
`zpow_mul_domainWilsonAction_twistField_eq_current_hessian`. -/
theorem zpow_mul_domainWilsonAction_twistField_eq_covariantCurlAdjoint_hessian {k : ℕ} {η : ℝ}
    (hη : η ≠ 0) (Ω₀ : Set (ι → ZMod (towerSize L N k)))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N k)) ι))
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀) (t : ℝ) (U₀ U : LevelField ι n L N k)
    (W : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary (Matrix n n ℂ))
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → selfAdjoint (Matrix n n ℂ))
    (hW : toUnitaryLevelField U₀ = W) (hU : toUnitaryLevelField U = twistField W (t • η • A)) :
    η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Ω₀ U =
      η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Ω₀ U₀ +
      t * (η ^ (Fintype.card ι : ℤ) * ∑ l, (Fintype.card n : ℝ)⁻¹ * reTrace n
        ((A l : Matrix n n ℂ) * (η⁻¹ • covariantCurlAdjoint (Pi.single · 1) W (fun p ↦
          (if p ∈ P then (1 : ℝ) else 0) • plaquetteFieldStrength (A := Matrix n n ℂ)
            (Pi.single · 1) η W p) l))) +
      t ^ 2 * (2⁻¹ * (η ^ ((Fintype.card ι : ℤ) - 4) * (Fintype.card n : ℝ)⁻¹ *
        backgroundHessian (Pi.single · 1) W (reTrace n) P (η • A))) +
      t ^ 3 * (η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p ∈ P, -(Fintype.card n : ℝ)⁻¹ * reTrace n
        ((List.expProdTaylor 4 (backgroundGenerators (Pi.single · 1) W (η • A) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators (Pi.single · 1) W
            (η • A) p.site (squareWord p))) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) +
      η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p ∈ P, -(Fintype.card n : ℝ)⁻¹ * reTrace n
        (((((backgroundGenerators (Pi.single · 1) W (η • A) p.site (squareWord p)).map
          (t • ·)).map exp).prod - List.expProdTaylor 4 ((backgroundGenerators
            (Pi.single · 1) W (η • A) p.site (squareWord p)).map (t • ·))) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) := by
  rw [zpow_mul_domainWilsonAction_twistField_eq Ω₀ P hP η t U₀ U W A hW hU,
    zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_covariantCurlAdjoint _ _ hη,
    zpow_mul_sum_neg_reTrace_expProdTaylor_three_sub_two_eq_backgroundHessian]

end DomainExpansion

end LargeField

namespace LargeField

section LandauExpansion

open Multiscale NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The action (41) on the Landau gauge, on the torus** (T. Bałaban, CMP 102 (1985) 277, (41),
p. 284: on the configurations with `R D⋆ A = 0`, `A(e^{iηA} U₀) = A(U₀) + ⟨A, J⟩ +
½ ⟨A, Δ_π A⟩ + V₀(A)`, `Δ_π` of CMP 99 (1985) 389, (3.119)–(3.120), p. 419; the print's operators
are on a domain with Dirichlet conditions, CMP 99 p. 417, here all links of the torus at unit
spacing): if `W` is the background `U₀` as a `U(n)` field, `U = e^{i t η A} U₀` (`twistField`),
`η ≠ 0`, `b` a basis of the Hermitian matrices orthonormal for `re tr`, and the coordinates `v`
of `A` in `b` satisfy the Landau gauge condition `R D⋆ v = 0` (`multiscaleLandauProjection` after
`Dᴴ`, at the colour field `Ad W`, any averaging `Q'` and weight `a`), then
`η^{d-4} A(U) = η^{d-4} A(U₀) + t ⟨A, J⟩ + t² ½ η^{d-2} n⁻¹ Re (v* Δ_π v) + t³ V⁽³⁾(A) + V₄(t A)`
for `A = domainWilsonAction` on the torus, `Δ_π = gaugeComplementHessian` at `τ = tr`: the
second-order term of `zpow_mul_domainWilsonAction_twistField_eq_current_hessian` read through
`star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau`. -/
theorem zpow_mul_domainWilsonAction_twistField_eq_current_gaugeComplementHessian {k : ℕ}
    {η : ℝ} (hη : η ≠ 0) (t : ℝ) (U₀ U : LevelField ι n L N k)
    (W : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary (Matrix n n ℂ))
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → selfAdjoint (Matrix n n ℂ))
    (hW : toUnitaryLevelField U₀ = W) (hU : toUnitaryLevelField U = twistField W (t • η • A))
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ)))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap n ℂ ℂ) :
        Matrix n n ℂ →L[ℂ] ℂ)) ((b c : Matrix n n ℂ) * b c') = if c = c' then 1 else 0)
    (k' : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k)))
    (Q' : Matrix ((ι → ZMod (towerSize L N k)) × κ) ((ι → ZMod (towerSize L N k)) × κ) ℂ)
    (a : ℝ)
    (hA : multiscaleLandauProjection univ L k' Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap n ℂ ℂ) :
            Matrix n n ℂ →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (Matrix.tracePositiveLinearMap_mul_comm x y)) hb (W l))
          Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap n ℂ ℂ) :
            Matrix n n ℂ →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (Matrix.tracePositiveLinearMap_mul_comm x y)) hb
          (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod (towerSize L N k)) × ι) × κ ↦
          ((b.repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = 0) :
    η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Set.univ U =
      η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Set.univ U₀ +
      t * (η ^ (Fintype.card ι : ℤ) * ∑ l, (Fintype.card n : ℝ)⁻¹ * reTrace n
        ((A l : Matrix n n ℂ) *
          current (Pi.single · 1) (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) η W l)) +
      t ^ 2 * (2⁻¹ * (η ^ ((Fintype.card ι : ℤ) - 2) * (Fintype.card n : ℝ)⁻¹ *
        (star (fun r : ((ι → ZMod (towerSize L N k)) × ι) × κ ↦
            ((b.repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
          (gaugeComplementHessian L k' Ω b (Matrix.tracePositiveLinearMap n ℂ ℂ)
            Matrix.tracePositiveLinearMap_mul_comm hb W Q' a *ᵥ
            fun r ↦ ((b.repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ))).re)) +
      t ^ 3 * (η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p, -(Fintype.card n : ℝ)⁻¹ * reTrace n
        ((List.expProdTaylor 4 (backgroundGenerators (Pi.single · 1) W (η • A) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators (Pi.single · 1) W
            (η • A) p.site (squareWord p))) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) +
      η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p, -(Fintype.card n : ℝ)⁻¹ * reTrace n
        (((((backgroundGenerators (Pi.single · 1) W (η • A) p.site (squareWord p)).map
          (t • ·)).map exp).prod - List.expProdTaylor 4 ((backgroundGenerators
            (Pi.single · 1) W (η • A) p.site (squareWord p)).map (t • ·))) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) := by
  have hv : (fun r : ((ι → ZMod (towerSize L N k)) × ι) × κ ↦
      ((b.repr ((η • A) ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      (η : ℂ) • fun r ↦ ((b.repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ) := by
    funext r
    simp only [Pi.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hcore := star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau L k'
    Ω b (Matrix.tracePositiveLinearMap n ℂ ℂ) Matrix.tracePositiveLinearMap_mul_comm hb W Q' a
    (η • A) (by rw [hv, mulVec_smul, mulVec_smul, hA, smul_zero])
  rw [hv, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
    reCLM_comp_tracePositiveLinearMap_eq_reTrace] at hcore
  have hre := congrArg Complex.re hcore
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.ofReal_re] at hre
  have h2 : η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 2 = η ^ ((Fintype.card ι : ℤ) - 2) := by
    rw [← zpow_natCast, ← zpow_add₀ hη]
    congr 1
    push_cast
    ring
  rw [zpow_mul_domainWilsonAction_twistField_eq_current_hessian hη t U₀ U W A hW hU, ← hre,
    ← h2]
  ring

end LandauExpansion

section LeafLandau

open Multiscale NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [LinearOrder n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- The real part of the matrix trace. -/
local notation "τₕ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap n ℂ ℂ) :
    Matrix n n ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the Hermitian coordinates, at the real part of the trace. -/
local notation "𝒜ₕ" => (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := n)) τₕ
  (fun x y ↦ congrArg Complex.re (Matrix.tracePositiveLinearMap_mul_comm x y))
  (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n) :
    unitary (Matrix n n ℂ) →* unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))

/-- **The action (41) on the Landau gauge of the print's averages, on the torus** (T. Bałaban,
CMP 102 (1985) 277, (41), p. 284, with the averaging of CMP 99 (1985) 389, (3.19); the print's
operators are on a domain with Dirichlet conditions, CMP 99 p. 417, here all links of the torus):
`zpow_mul_domainWilsonAction_twistField_eq_current_gaugeComplementHessian` at the Hermitian basis
`Matrix.hermitianBasis` (orthonormal for `re tr`,
`reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul`), `τ = tr`, and `Q'` the cell matrix
(`cellKernelMatrix`) of the kernel of the average of gauge transformations of the contour family
(`gaugeAverageKernel`, `contourFamily`) at the adjoint representation of `W`, the averaging of
`exists_gaugeComplementHessian_premises_of_plaquette`: on the fields `A` whose Hermitian
coordinates `v` satisfy `R D⋆ v = 0`,
`η^{d-4} A(U) = η^{d-4} A(U₀) + t ⟨A, J⟩ + t² ½ η^{d-2} n⁻¹ Re (v* Δ_π v) + t³ V⁽³⁾(A) + V₄(t A)`
along `U = e^{i t η A} U₀`. -/
theorem zpow_mul_domainWilsonAction_twistField_eq_gaugeComplementHessian_hermitian
    {k : ℕ} {η : ℝ} (hη : η ≠ 0) (t : ℝ) (U₀ U : LevelField ι n L N k)
    (W : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary (Matrix n n ℂ))
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → selfAdjoint (Matrix n n ℂ))
    (hW : toUnitaryLevelField U₀ = W) (hU : toUnitaryLevelField U = twistField W (t • η • A))
    (k' : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) (a : ℝ)
    (hA : multiscaleLandauProjection univ L k' Ω (fun l ↦ 𝒜ₕ (W l))
        (cellKernelMatrix L k' Ω (fun c z ↦ gaugeAverageKernel L N k contourFamily k' Ω W c z 𝒜ₕ))
          a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜ₕ (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod (towerSize L N k)) × ι) × (n × n) ↦
          (((Matrix.hermitianBasis (n := n)).repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = 0) :
    η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Set.univ U =
      η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Set.univ U₀ +
      t * (η ^ (Fintype.card ι : ℤ) * ∑ l, (Fintype.card n : ℝ)⁻¹ * reTrace n
        ((A l : Matrix n n ℂ) *
          current (Pi.single · 1) (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) η W l)) +
      t ^ 2 * (2⁻¹ * (η ^ ((Fintype.card ι : ℤ) - 2) * (Fintype.card n : ℝ)⁻¹ *
        (star (fun r : ((ι → ZMod (towerSize L N k)) × ι) × (n × n) ↦
            (((Matrix.hermitianBasis (n := n)).repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
          (gaugeComplementHessian L k' Ω (Matrix.hermitianBasis (n := n))
            (Matrix.tracePositiveLinearMap n ℂ ℂ)
            Matrix.tracePositiveLinearMap_mul_comm
            (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n) W
            (cellKernelMatrix L k' Ω
              (fun c z ↦ gaugeAverageKernel L N k contourFamily k' Ω W c z 𝒜ₕ)) a *ᵥ
            fun r ↦
              (((Matrix.hermitianBasis (n := n)).repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ))).re)) +
      t ^ 3 * (η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p, -(Fintype.card n : ℝ)⁻¹ * reTrace n
        ((List.expProdTaylor 4 (backgroundGenerators (Pi.single · 1) W (η • A) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators (Pi.single · 1) W
            (η • A) p.site (squareWord p))) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) +
      η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p, -(Fintype.card n : ℝ)⁻¹ * reTrace n
        (((((backgroundGenerators (Pi.single · 1) W (η • A) p.site (squareWord p)).map
          (t • ·)).map exp).prod - List.expProdTaylor 4 ((backgroundGenerators
            (Pi.single · 1) W (η • A) p.site (squareWord p)).map (t • ·))) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) :=
  zpow_mul_domainWilsonAction_twistField_eq_current_gaugeComplementHessian hη t U₀ U W A hW hU
    (Matrix.hermitianBasis (n := n)) (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n) k'
    Ω _ a hA

end LeafLandau

end LargeField

end LatticeGauge

namespace LatticeGauge

section ParallelDivergence

open Multiscale

/-- **A `1`-form carried along its own links has no colour divergence**: if, at every site `x` and
direction `ν`, the conjugation by `U(x - e_ν, ν)⁻¹` carries `Y(x - e_ν, ν)` to `Y(x, ν)`, then
`Dᴴ v = 0` for the coordinates `v` of `Y` in an orthonormal basis `b` and `D` the covariant
differences at the colour field `Ad U` (the divergence formula
`conjTranspose_torusDiffMatrix_adjointColour_mulVec`). -/
theorem conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_zero_of_transport
    {ι A κ : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (hY : ∀ x ν, selfAdjoint.unitaryConjLinear (U ⟨x - Pi.single ν 1, ν⟩)⁻¹
      (Y ⟨x - Pi.single ν 1, ν⟩) = Y ⟨x, ν⟩) :
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *ᵥ
      (fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = 0 := by
  funext ⟨y, α⟩
  rw [conjTranspose_torusDiffMatrix_adjointColour_mulVec b hτ hb U Y y α]
  simp [hY]

end ParallelDivergence

end LatticeGauge

namespace LatticeGauge

namespace LargeField

section LandauWitness

open Multiscale Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint
open scoped Matrix.Norms.L2Operator MatrixOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- The real part of the trace on the `2 × 2` matrices. -/
local notation "τ₂" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation of `U(2)` in the Hermitian coordinates, at the real part of the
trace. -/
local notation "𝒜₂" => (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin 2)) τ₂
  (fun x y ↦ congrArg Complex.re (Matrix.tracePositiveLinearMap_mul_comm x y))
  (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul (Fin 2)) :
    unitary (Matrix (Fin 2) (Fin 2) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2)))

/-- **A curved joint witness of the action (41) on the Landau gauge** (T. Bałaban, CMP 102 (1985)
277, (41), p. 284): the premises of
`zpow_mul_domainWilsonAction_twistField_eq_current_gaugeComplementHessian` at the Hermitian basis
`Matrix.hermitianBasis` (orthonormal for `re tr`), for every averaging `Q'`, hence also those of
`zpow_mul_domainWilsonAction_twistField_eq_gaugeComplementHessian_hermitian` (whose averaging is
one such `Q'`), hold together at a curved background and a field that does not commute with its
holonomy. Exercises: (iii) non-degeneracy. On the torus `(ℤ/2)^2` (`L = N = 2`, `k = 0`): the
`SU(2)` field `U₀` equal to `exp (i diag(1/2, -1/2))` on the link `⟨0, e₀⟩` and to `1` elsewhere,
`W` the same field in `U(2)`, the field `A` equal to the Pauli matrix `σ₁` on every link of
direction `e₁` and to `0` on the links of direction `e₀`, and `U = e^{i t η A} U₀` at
`t = η = 1`, an `SU(2)` field: the Hermitian coordinates `v` of `A` satisfy `R D⋆ v = 0` for
every depth, domains, averaging and weight; the holonomy of `W` on the plaquette `⟨0, e₀, e₁⟩` is
not `1` (curved background); and `A` on the link `⟨0, e₁⟩` of that plaquette does not commute
with that holonomy (so `A` is not central). The Landau condition holds because `D⋆ v = 0` (`W` is
`1` on the links of direction `e₁`, along which `A` is constant;
`conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_zero_of_transport`): the projection `R`
is not exercised. -/
theorem exists_gaugeComplementHessian_hermitian_curved_witness :
    ∃ (U₀ U : LevelField (Fin 2) (Fin 2) 2 2 0)
      (W : LatticeLink (Fin 2 → ZMod (towerSize 2 2 0)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (A : LatticeLink (Fin 2 → ZMod (towerSize 2 2 0)) (Fin 2) →
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      toUnitaryLevelField U₀ = W ∧ toUnitaryLevelField U = twistField W ((1 : ℝ) • (1 : ℝ) • A) ∧
      (∀ (k' : ℕ) (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 2 0)))
        (Q' : Matrix ((Fin 2 → ZMod (towerSize 2 2 0)) × (Fin 2 × Fin 2))
          ((Fin 2 → ZMod (towerSize 2 2 0)) × (Fin 2 × Fin 2)) ℂ) (a : ℝ),
        multiscaleLandauProjection univ 2 k' Ω (fun l ↦ 𝒜₂ (W l)) Q' a *ᵥ
          (((torusDiffMatrix (fun l ↦ 𝒜₂ (W l))).submatrix id Subtype.val)ᴴ *ᵥ
            fun r : ((Fin 2 → ZMod (towerSize 2 2 0)) × Fin 2) × (Fin 2 × Fin 2) ↦
              (((Matrix.hermitianBasis (n := Fin 2)).repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
          0) ∧
      plaquetteHolonomy (Pi.single · 1) W ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      (A ⟨0, 1⟩ : Matrix (Fin 2) (Fin 2) ℂ) *
          ((plaquetteHolonomy (Pi.single · 1) W ⟨0, 0, 1, Fin.zero_lt_one⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ≠
        ((plaquetteHolonomy (Pi.single · 1) W ⟨0, 0, 1, Fin.zero_lt_one⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * A ⟨0, 1⟩ := by
  have hN : 2 ≤ towerSize 2 2 0 := by decide
  have ht : 0 < |(1 / 2 : ℝ)| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  have htπ : |(1 / 2 : ℝ)| < Real.pi := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.pi_gt_three]
  have hX : Matrix.pauli 0 ∈ tracelessSelfAdjoint (Fin 2) :=
    Matrix.mem_tracelessSelfAdjoint.2
      ⟨Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_pauli 0), Matrix.trace_pauli 0⟩
  obtain ⟨Aₜ, hA0, hA1⟩ : ∃ Aₜ : LatticeLink (Fin 2 → ZMod (towerSize 2 2 0)) (Fin 2) →
      tracelessSelfAdjoint (Fin 2), (∀ x ν, ν ≠ 1 → Aₜ ⟨x, ν⟩ = 0) ∧
        ∀ x, Aₜ ⟨x, 1⟩ = ⟨Matrix.pauli 0, hX⟩ :=
    ⟨fun l ↦ if l.dir = 1 then ⟨Matrix.pauli 0, hX⟩ else 0, fun _ _ hν ↦ ite_eq_right hν,
      fun _ ↦ ite_eq_left rfl⟩
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : LevelField (Fin 2) (Fin 2) 2 2 0,
      U₀ = Pi.mulSingle ⟨0, 0⟩ (expI (diagonalSub (0 : Fin 2) 1 (1 / 2))) := ⟨_, rfl⟩
  have hW : toUnitaryLevelField U₀ =
      Pi.mulSingle ⟨0, 0⟩ (toUnitary (expI (diagonalSub (0 : Fin 2) 1 (1 / 2)))) := by
    rw [hU₀]
    funext l
    exact Pi.apply_mulSingle (fun _ ↦ (toUnitary : specialUnitaryGroup (Fin 2) ℂ →
      unitary (Matrix (Fin 2) (Fin 2) ℂ))) (fun _ ↦ map_one toUnitary) _ _ l
  have hhol : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U₀)
      ⟨0, 0, 1, Fin.zero_lt_one⟩ = toUnitary (expI (diagonalSub (0 : Fin 2) 1 (1 / 2))) := by
    rw [hW]
    exact plaquetteHolonomy_mulSingle_base (Pi.single · 1) Fin.zero_lt_one
      (pi_single_ne_zero hN 1) 0 _
  have hY : ∀ (x : Fin 2 → ZMod (towerSize 2 2 0)) (ν : Fin 2),
      selfAdjoint.unitaryConjLinear (toUnitaryLevelField U₀ ⟨x - Pi.single ν 1, ν⟩)⁻¹
        (tracelessToSelfAdjoint (Fin 2) (Aₜ ⟨x - Pi.single ν 1, ν⟩)) =
        tracelessToSelfAdjoint (Fin 2) (Aₜ ⟨x, ν⟩) := by
    intro x ν
    by_cases hν : ν = 1
    · subst hν
      have hne : (⟨x - Pi.single 1 1, 1⟩ :
          LatticeLink (Fin 2 → ZMod (towerSize 2 2 0)) (Fin 2)) ≠ ⟨0, 0⟩ :=
        fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (congrArg LatticeLink.dir h)
      rw [hW, Pi.mulSingle_eq_of_ne hne, inv_one, selfAdjoint.unitaryConjLinear_one,
        LinearMap.id_apply, hA1, hA1]
    · simp only [hA0 _ _ hν, map_zero]
  have hD := conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_zero_of_transport
    (Matrix.hermitianBasis (n := Fin 2)) (τ := τ₂)
    (fun x y ↦ congrArg Complex.re (Matrix.tracePositiveLinearMap_mul_comm x y))
    (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul (Fin 2)) (toUnitaryLevelField U₀)
    (fun l ↦ tracelessToSelfAdjoint (Fin 2) (Aₜ l)) hY
  refine ⟨U₀, fun l ↦ expI (Aₜ l) * U₀ l, toUnitaryLevelField U₀,
    fun l ↦ tracelessToSelfAdjoint (Fin 2) (Aₜ l), rfl, ?_, fun k' Ω Q' a ↦ ?_, ?_, ?_⟩
  · rw [one_smul, one_smul]
    rfl
  · convert mulVec_zero (multiscaleLandauProjection univ 2 k' Ω
      (fun l ↦ 𝒜₂ (toUnitaryLevelField U₀ l)) Q' a) using 2
    exact funext fun g ↦ congrFun hD g.1
  · rw [hhol]
    intro h
    exact expI_diagonalSub_ne_one (by decide) ht htπ
      (Submonoid.inclusion_injective _ (h.trans (map_one toUnitary).symm))
  · rw [hhol]
    intro h
    have h01 := congrFun (congrFun h 0) 1
    have p00 : Matrix.pauli 0 0 0 = 0 := by simp [Matrix.pauli]
    have p01 : Matrix.pauli 0 0 1 = 1 := by simp [Matrix.pauli]
    have p11 : Matrix.pauli 0 1 1 = 0 := by simp [Matrix.pauli]
    have f0 : ((Pi.single 0 (1 / 2) - Pi.single 1 (1 / 2) : Fin 2 → ℝ) 0) = 1 / 2 := by simp
    have f1 : ((Pi.single 0 (1 / 2) - Pi.single 1 (1 / 2) : Fin 2 → ℝ) 1) = -(1 / 2) := by
      simp
    simp only [hA1, coe_tracelessToSelfAdjoint, coe_toUnitary, coe_expI_diagonalSub,
      Matrix.mul_apply, Fin.sum_univ_two] at h01
    rw [p00, p01, p11, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h01
    simp only [mul_zero, zero_add, add_zero, one_mul, mul_one] at h01
    have hi := congrArg Complex.im h01
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, f0, f1, Real.sin_neg] at hi
    have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Real.pi_gt_three])
    linarith

end LandauWitness

end LargeField

end LatticeGauge

namespace LatticeGauge.Multiscale

section LandauRangeLocal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **The adjoint covariant differences at a site read only the links through it**: if `z`
vanishes on the links with an end point at `y`, then `(Dᴴ z)(y) = 0`, `D` the covariant
differences on the fields supported on `S` (`torusDiffMatrix_apply_eq_zero`). -/
theorem conjTranspose_torusDiffMatrix_submatrix_mulVec_apply_eq_zero (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {z : ((ι → ZMod n) × ι) × κ → ℂ} (y : {x : (ι → ZMod n) × κ // x.1 ∈ S})
    (hz : ∀ b : ((ι → ZMod n) × ι) × κ,
      (b.1.1 = y.1.1 ∨ b.1.1 + Pi.single b.1.2 1 = y.1.1) → z b = 0) :
    (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ z) y = 0 := by
  simp only [mulVec, dotProduct, conjTranspose_apply, submatrix_apply, id]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : b.1.1 = y.1.1 ∨ b.1.1 + Pi.single b.1.2 1 = y.1.1
  · rw [hz b hb, mul_zero]
  · obtain ⟨h₀, h₁⟩ := not_or.1 hb
    rw [torusDiffMatrix_apply_eq_zero U (fun h ↦ h₀ h.symm) (fun h ↦ h₁ h.symm), star_zero,
      zero_mul]

/-- **The covariant difference on a link reads only its two end points**: if `f` vanishes at the
two end points of the link of `b`, then `(D f)(b) = 0`, `D` the covariant differences on the
fields supported on `S` (`torusDiffMatrix_apply_eq_zero`). -/
theorem torusDiffMatrix_submatrix_mulVec_apply_eq_zero (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (b : ((ι → ZMod n) × ι) × κ)
    (hf : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
      (x.1.1 = b.1.1 ∨ x.1.1 = b.1.1 + Pi.single b.1.2 1) → f x = 0) :
    ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ f) b = 0 := by
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x.1.1 = b.1.1 ∨ x.1.1 = b.1.1 + Pi.single b.1.2 1
  · rw [hf x hx, mul_zero]
  · obtain ⟨h₀, h₁⟩ := not_or.1 hx
    rw [torusDiffMatrix_apply_eq_zero U h₀ h₁, zero_mul]

/-- **The covariant Laplacian at a site reads only the site and its neighbours**: if `f` vanishes
at `y` and at its neighbours `y ± e_ν`, then `(Δ_U f)(y) = 0` (`laplacianOn`, `Δ_U = Dᴴ D`). -/
theorem laplacianOn_mulVec_apply_eq_zero (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (y : {x : (ι → ZMod n) × κ // x.1 ∈ S})
    (hf : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, (x.1.1 = y.1.1 ∨ ∃ ν : ι,
      x.1.1 = y.1.1 + Pi.single ν 1 ∨ x.1.1 + Pi.single ν 1 = y.1.1) → f x = 0) :
    (laplacianOn S U *ᵥ f) y = 0 := by
  rw [laplacianOn_eq_conjTranspose_mul, ← mulVec_mulVec]
  refine conjTranspose_torusDiffMatrix_submatrix_mulVec_apply_eq_zero S U y fun b hb ↦ ?_
  refine torusDiffMatrix_submatrix_mulVec_apply_eq_zero S U b fun x hx ↦ hf x ?_
  rcases hb with hb | hb <;> rcases hx with hx | hx
  · exact Or.inl (hx.trans hb)
  · exact Or.inr ⟨b.1.2, Or.inl (by rw [hx, hb])⟩
  · exact Or.inr ⟨b.1.2, Or.inr (by rw [hx, hb])⟩
  · exact Or.inl (hx.trans hb)

/-- **`R(U) ≠ 0` as soon as one site of `S` is not a corner**: then there are fewer coarse indices
than fine ones, while `1 - R = X K⁻¹ Xᴴ` (`one_sub_multiscaleLandauProjection`, `X = G' Q'*`) has
rank at most the number of coarse indices and `1` has the number of fine ones. No invertibility
is used. -/
theorem multiscaleLandauProjection_ne_zero_of_layerCorner_ne [Nonempty κ] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} (S : Finset (ι → ZMod n))
    {x : ι → ZMod n} (hxS : x ∈ S) (hx : layerCorner L k Ω x ≠ x) :
    multiscaleLandauProjection S L k Ω U Q a ≠ 0 := by
  have hlt : Fintype.card (CornerIndex L k Ω S κ) <
      Fintype.card {x : (ι → ZMod n) × κ // x.1 ∈ S} := by
    refine Fintype.card_lt_of_injective_of_notMem
      (fun c : CornerIndex L k Ω S κ ↦ (⟨c.1, c.2.2⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ S}))
      (fun c c' h ↦ by
        have h' := congrArg (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ z.1) h
        exact Subtype.ext h')
      (b := ⟨(x, Classical.arbitrary κ), hxS⟩) ?_
    rintro ⟨c, hc⟩
    have h1 := congrArg (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ z.1.1) hc
    simp only at h1
    exact hx (h1 ▸ c.2.1)
  intro hR
  have h1 := one_sub_multiscaleLandauProjection (L := L) (k := k) (Ω := Ω) (U := U) (Q := Q)
    (a := a) S
  rw [hR, sub_zero] at h1
  have hr := congrArg Matrix.rank h1
  rw [rank_one] at hr
  exact absurd (hr.trans_le ((rank_mul_le_right _ _).trans (rank_le_card_height _)))
    (not_le.2 hlt)

omit [Fintype ι] in
/-- **A site next to the block of the origin has no coordinate `L + 1` or `L + 2`**: on
`(ℤ/m)^ι` with `L + 3 < m`, if `y` lies in the block of side `L` of the origin
(`blockCorner L 1 y = 0`) and `x` is `y` or a neighbour `y ± e_ν`, then no coordinate of `x` is
`L + 1` or `L + 2`. -/
theorem ne_natCast_add_of_blockCorner_eq_zero {m L : ℕ} [NeZero m] (hL : 0 < L)
    (hm : L + 3 < m) {x y : ι → ZMod m} (hy : blockCorner L 1 y = 0)
    (hx : x = y ∨ ∃ ν : ι, x = y + Pi.single ν 1 ∨ x + Pi.single ν 1 = y) (μ : ι) :
    x μ ≠ ((L + 1 : ℕ) : ZMod m) ∧ x μ ≠ ((L + 2 : ℕ) : ZMod m) := by
  have ha : (y μ).val < L := by
    have h := congrArg ZMod.val (congrFun hy μ)
    rw [val_blockCorner, Pi.zero_apply, ZMod.val_zero, pow_one] at h
    have h1 := Nat.mod_add_div (y μ).val L
    have h2 := Nat.mod_lt (y μ).val hL
    rcases Nat.mul_eq_zero.1 h with h | h
    · rw [h, Nat.mul_zero, Nat.add_zero] at h1
      omega
    · omega
  have hv : ∀ s, s ≤ 3 → y μ ≠ ((L + s : ℕ) : ZMod m) := fun s hs h ↦ by
    have h' := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have hd : x μ = y μ ∨ x μ = y μ + 1 ∨ x μ + 1 = y μ := by
    rcases hx with rfl | ⟨ν, h | h⟩
    · exact Or.inl rfl
    · by_cases hνμ : μ = ν
      · subst hνμ
        exact Or.inr (Or.inl (by rw [h, Pi.add_apply, Pi.single_eq_same]))
      · exact Or.inl (by rw [h, Pi.add_apply, Pi.single_eq_of_ne hνμ, add_zero])
    · by_cases hνμ : μ = ν
      · subst hνμ
        exact Or.inr (Or.inr (by rw [← h, Pi.add_apply, Pi.single_eq_same]))
      · exact Or.inl (by rw [← h, Pi.add_apply, Pi.single_eq_of_ne hνμ, add_zero])
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases hd with hd | hd | hd
  · exact hv 1 (by norm_num) (by push_cast at h ⊢; linear_combination h - hd)
  · exact hv 0 (by norm_num) (by push_cast at h ⊢; linear_combination h - hd)
  · exact hv 2 (by norm_num) (by push_cast at h ⊢; linear_combination h - hd)
  · exact hv 2 (by norm_num) (by push_cast at h ⊢; linear_combination h - hd)
  · exact hv 1 (by norm_num) (by push_cast at h ⊢; linear_combination h - hd)
  · exact hv 3 (by norm_num) (by push_cast at h ⊢; linear_combination h - hd)

/-- **The colour divergence of a field carried by one link, at the start of that link**: if `Y`
vanishes off the link `⟨x₀, μ₀⟩` and no `e_ν` is `0`, then `(Dᴴ Y)(x₀) = -Y(x₀, μ₀)` in the
coordinates of `b`, at every background (`conjTranspose_torusDiffMatrix_adjointColour_mulVec`). -/
theorem conjTranspose_torusDiffMatrix_adjointColour_mulVec_apply_of_eq_zero {A : Type*}
    [CStarAlgebra A] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) {x₀ : ι → ZMod n} {μ₀ : ι}
    (hY : ∀ l, l ≠ ⟨x₀, μ₀⟩ → Y l = 0) (he : ∀ ν : ι, (Pi.single ν 1 : ι → ZMod n) ≠ 0)
    (α : κ) :
    ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *ᵥ
      fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) (x₀, α) =
        -((b.repr (Y ⟨x₀, μ₀⟩) α : ℝ) : ℂ) := by
  rw [conjTranspose_torusDiffMatrix_adjointColour_mulVec b hτ hb U Y x₀ α]
  have h1 : ∀ ν : ι, Y ⟨x₀ - Pi.single ν 1, ν⟩ = 0 := fun ν ↦ hY _ fun h ↦
    he ν (sub_eq_self.1 (congrArg LatticeLink.site h))
  have h2 : ∑ ν, Y ⟨x₀, ν⟩ = Y ⟨x₀, μ₀⟩ :=
    Fintype.sum_eq_single μ₀ fun ν hν ↦ hY _ fun h ↦ hν (congrArg LatticeLink.dir h)
  simp only [h1, map_zero, zero_sub, Finset.sum_neg_distrib, h2, map_neg, Finsupp.coe_neg,
    Pi.neg_apply, Complex.ofReal_neg]

end LandauRangeLocal

section LandauRange

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **On the fields vanishing off layer `0`, the adjoint of the print's average of gauge
transformations is the identity** (T. Bałaban, CMP 99 (1985), 389, (3.18)–(3.19), p. 393: a
cell of layer `0` is a point): the rows of the sites of layer `0` are unit rows
(`cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero`), so `Q'* (g ∘ val) = g` for every
`g` vanishing at the sites of positive layer, for every contour family `F` and every `ρ`. -/
theorem conjTranspose_averageOn_gaugeAverageKernel_mulVec_eq_of_layer {B : Type*}
    [CStarAlgebra B] {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {g : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset _)} → ℂ}
    (hg : ∀ x, layer k Ω x.1.1 ≠ 0 → g x = 0) :
    (averageOn univ L k Ω (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)))ᴴ *ᵥ
      (fun c ↦ g ⟨c.1, mem_univ _⟩) = g := by
  have hc0 : ∀ x : ι → ZMod (towerSize L N K), layer k Ω x = 0 → layerCorner L k Ω x = x :=
    fun x hx ↦ by
      ext μ
      simp [layerCorner, blockCorner, hx]
  have hterm : ∀ (c : CornerIndex L k Ω univ κ)
      (y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset _)}),
      star (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ) c.1 y.1) *
        g ⟨c.1, mem_univ _⟩ = if c.1 = y.1 then g y else 0 := by
    rintro ⟨⟨x, i⟩, hc⟩ ⟨⟨z, j⟩, hz⟩
    by_cases hl : layer k Ω x = 0
    · rw [cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U ρ hl i (z, j)]
      by_cases hzx : (z, j) = (x, i)
      · rw [ite_eq_left hzx, ite_eq_left hzx.symm, star_one, one_mul]
        simp only [Prod.mk.injEq] at hzx
        obtain ⟨rfl, rfl⟩ := hzx
        rfl
      · rw [ite_eq_right hzx, ite_eq_right (Ne.symm hzx), star_zero, zero_mul]
    · have h0 : g ⟨(x, i), mem_univ _⟩ = 0 := hg _ hl
      rw [h0, mul_zero]
      by_cases hxz : (x, i) = (z, j)
      · rw [ite_eq_left hxz]
        simp only [Prod.mk.injEq] at hxz
        obtain ⟨rfl, rfl⟩ := hxz
        exact h0.symm
      · rw [ite_eq_right hxz]
  funext y
  simp only [mulVec, dotProduct, conjTranspose_apply, averageOn, submatrix_apply]
  refine (Finset.sum_congr rfl fun c _ ↦ hterm c y).trans ?_
  by_cases hy : layerCorner L k Ω y.1.1 = y.1.1
  · rw [Fintype.sum_eq_single ⟨y.1, hy, mem_univ _⟩ fun c hc ↦
      ite_eq_right_iff.2 fun h ↦ (hc (Subtype.ext h)).elim]
    exact ite_eq_left rfl
  · have h0 : layer k Ω y.1.1 ≠ 0 := fun h ↦ hy (hc0 _ h)
    rw [hg y h0]
    simp
/-- **The Landau projection kills a field whose Laplacian is coarse** (T. Bałaban, CMP 99 (1985),
389, (3.25)): on a union of cells, with `G'` and `Q' G'² Q'*` invertible, if `Δ_U f = Q'* μ` for a
coarse `μ`, then `R f = 0`. Indeed `G'⁻¹ f = Δ_U f + Q'* a' Q' f = Q'* (μ + a' Q' f)`
(`multiscaleOperatorOn_eq_add`), so `f = G' Q'* (μ + a' Q' f)`, which `R` annihilates
(`multiscaleLandauProjection_mul_inv_multiscaleOperatorOn_mul_conjTranspose`). -/
theorem multiscaleLandauProjection_mulVec_eq_zero_of_laplacianOn_mulVec_eq {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) {f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ}
    {μ : CornerIndex L k Ω S κ → ℂ}
    (hμ : (averageOn S L k Ω Q)ᴴ *ᵥ μ = laplacianOn S U *ᵥ f) :
    multiscaleLandauProjection S L k Ω U Q a *ᵥ f = 0 := by
  have hBf : multiscaleOperatorOn S L k Ω U Q a *ᵥ f = (averageOn S L k Ω Q)ᴴ *ᵥ
      (μ + cornerWeight S L k Ω a *ᵥ (averageOn S L k Ω Q *ᵥ f)) := by
    rw [multiscaleOperatorOn_eq_add hgeom hsupp S hS, add_mulVec, mulVec_add, hμ]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hf : f = (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ((averageOn S L k Ω Q)ᴴ *ᵥ
      (μ + cornerWeight S L k Ω a *ᵥ (averageOn S L k Ω Q *ᵥ f))) := by
    rw [← hBf, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hB), one_mulVec]
  have h0 := congrArg (fun M ↦ M *ᵥ (μ + cornerWeight S L k Ω a *ᵥ (averageOn S L k Ω Q *ᵥ f)))
    (multiscaleLandauProjection_mul_inv_multiscaleOperatorOn_mul_conjTranspose S hK)
  simp only [zero_mulVec] at h0
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hf] at h0
  exact h0

/-- **The Landau projection of the print's averages kills the fields that vanish near the cells of
positive layer** (T. Bałaban, CMP 99 (1985), 389, (3.18)–(3.25)): on all of the torus, for every
contour family `F`, every `ρ` and every colour field `V`, with `G'` and `Q' G'² Q'*` invertible,
if `f` vanishes at every site of positive layer and at its neighbours, then `R f = 0`. The
Laplacian `Δ_V f` vanishes at the sites of positive layer (`laplacianOn_mulVec_apply_eq_zero`), so
it is `Q'* μ` (`conjTranspose_averageOn_gaugeAverageKernel_mulVec_eq_of_layer`), and
`multiscaleLandauProjection_mulVec_eq_zero_of_laplacianOn_mulVec_eq` applies. -/
theorem multiscaleLandauProjection_gaugeAverageKernel_mulVec_eq_zero_of_layer {B : Type*}
    [CStarAlgebra B] {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {a : ℝ}
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω V
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a))
    (hK : IsUnit (cornerGreenSq univ L k Ω V
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a))
    {f : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset _)} → ℂ}
    (hf : ∀ y x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset _)},
      layer k Ω y.1.1 ≠ 0 → (x.1.1 = y.1.1 ∨ ∃ ν : ι, x.1.1 = y.1.1 + Pi.single ν 1 ∨
        x.1.1 + Pi.single ν 1 = y.1.1) → f x = 0) :
    multiscaleLandauProjection univ L k Ω V
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a *ᵥ f = 0 :=
  multiscaleLandauProjection_mulVec_eq_zero_of_laplacianOn_mulVec_eq hgeom
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _) hB hK
    (conjTranspose_averageOn_gaugeAverageKernel_mulVec_eq_of_layer hgeom F U ρ
      (g := laplacianOn univ V *ᵥ f) fun y hy ↦
        laplacianOn_mulVec_apply_eq_zero univ V y fun x hx ↦ hf y x hy hx)


end LandauRange

end LatticeGauge.Multiscale

namespace LatticeGauge.LargeField

section LandauRangeWitness

open Multiscale Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint
open scoped Matrix.Norms.L2Operator MatrixOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [LinearOrder n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- The real part of the matrix trace. -/
local notation "τₕ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap n ℂ ℂ) :
    Matrix n n ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the Hermitian coordinates, at the real part of the trace. -/
local notation "𝒜ₕ" => (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := n)) τₕ
  (fun x y ↦ congrArg Complex.re (Matrix.tracePositiveLinearMap_mul_comm x y))
  (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n) :
    unitary (Matrix n n ℂ) →* unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))

/-- Said first: a WITNESS on the torus `(ℤ/(L N))^ι` (all links, in the place of a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417), depth one, the geometry of the
block of side `L` of the origin, `a = 1`, `n ≥ 2` colours.

**A joint witness of the action (41) on the Landau gauge in which the projection `R` does the
work** (T. Bałaban, CMP 102 (1985) 277, (41), p. 284): the premises of
`zpow_mul_domainWilsonAction_twistField_eq_gaugeComplementHessian_hermitian` (the averaging `Q'`
of the print, `gaugeAverageKernel` of the contour family at `Ad W`) hold together at a curved
`SU(n)` background `W` and a field `A` whose colour divergence `D⋆ v` is NOT zero. The statement
records, in the same example: `W` is the `SU(n)` field `U₀` read in `U(n)` and is not `1` on the
plaquette at the origin in the plane `(μ₀, ν₀)`; `U = e^{i A} U₀` is an `SU(n)` field;
`Q' G'² Q'*` is invertible, `R ≠ 0`, `D⋆ v ≠ 0` and `R D⋆ v = 0`. In the proof, `W` is chosen with
every plaquette within `ε₁ ℓ(p)⁻²` of `1` (`ε₁` of
`exists_gaugeComplementHessian_premises_of_plaquette`, which gives the invertibility), and `A` is
the traceless `diag(1, -1)`-direction on the one link `⟨(L + 1) e_{μ₀}, μ₀⟩`, `0` elsewhere (these
two choices are not stated). The proof: `D⋆ v` lives on the two ends of the link
(`conjTranspose_torusDiffMatrix_submatrix_mulVec_apply_eq_zero`), which are not next to the
block (`ne_natCast_add_of_blockCorner_eq_zero`), so
`multiscaleLandauProjection_gaugeAverageKernel_mulVec_eq_zero_of_layer` gives `R D⋆ v = 0`;
`D⋆ v = -A(x₀, μ₀) ≠ 0` at the start `x₀` of the link
(`conjTranspose_torusDiffMatrix_adjointColour_mulVec_apply_of_eq_zero`); `R ≠ 0` since the site
`e_{μ₀}` of the block is not a corner (`multiscaleLandauProjection_ne_zero_of_layerCorner_ne`).

Exercises: (i) premise satisfiability of
`zpow_mul_domainWilsonAction_twistField_eq_gaugeComplementHessian_hermitian`, jointly, with the
regime-dependent premise (the plaquette bound giving `IsUnit (Q' G'² Q'*)`) met by the choice of
the background after `ε₁`; (iii) non-degeneracy: the background is curved, `D⋆ v ≠ 0`, `R ≠ 0`,
stated in the same example, so the Landau condition `R D⋆ v = 0` holds through `R`, not through
`D⋆ v = 0` (as in `exists_gaugeComplementHessian_hermitian_curved_witness`) nor through `R = 0`.
Not (ii). NOT shown: that the curvature of `W` and the field interact (they sit on distant
links); depth above one. -/
theorem exists_gaugeComplementHessian_hermitian_landau_range_witness [Nontrivial n]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N) :
    let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ
    ∃ (U₀ U : LevelField ι n L N 1)
      (W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
      (A : LatticeLink (ι → ZMod (towerSize L N 1)) ι → selfAdjoint (Matrix n n ℂ)),
      let Q' := cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z 𝒜ₕ)
      let D := (torusDiffMatrix (fun l ↦ 𝒜ₕ (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × (n × n) //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))} → _)
      let v := fun r : ((ι → ZMod (towerSize L N 1)) × ι) × (n × n) ↦
        (((Matrix.hermitianBasis (n := n)).repr (A ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)
      toUnitaryLevelField U₀ = W ∧ toUnitaryLevelField U = twistField W ((1 : ℝ) • (1 : ℝ) • A) ∧
      plaquetteHolonomy (Pi.single · 1) W ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      IsMultiscaleGeometry L 1 Ω ∧
      IsUnit (cornerGreenSq univ L 1 Ω (fun l ↦ 𝒜ₕ (W l)) Q' 1) ∧
      multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜ₕ (W l)) Q' 1 ≠ 0 ∧
      Dᴴ *ᵥ v ≠ 0 ∧
      multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜ₕ (W l)) Q' 1 *ᵥ (Dᴴ *ᵥ v) = 0 := by
  intro Ω
  have : Nonempty ι := ⟨μ₀⟩
  have : NeZero (towerSize L N 1) := ⟨(towerSize_pos (L := L) (N := N) 1).ne'⟩
  have hn : towerSize L N 1 = L * N := by rw [towerSize_eq, pow_one]
  have hL1 : 1 ≤ L := by omega
  have hL4 : L * 4 ≤ L * N := Nat.mul_le_mul_left L (by omega)
  have hLN : L + 3 < towerSize L N 1 := by omega
  have hM : 2 ≤ towerSize L N 1 := by omega
  have h4L : 4 * L ^ 1 ≤ towerSize L N 1 := by rw [pow_one]; omega
  have hLn : L ∣ towerSize L N 1 := by
    rw [hn]
    exact dvd_mul_right L N
  have hgeom : IsMultiscaleGeometry L 1 Ω := isMultiscaleGeometry_blockOfOrigin hL1 hLn
  obtain ⟨ϱ₀, ε, hε, H⟩ := exists_gaugeComplementHessian_premises_of_plaquette
    (Matrix.hermitianBasis (n := n)) (Matrix.tracePositiveLinearMap n ℂ ℂ)
    Matrix.tracePositiveLinearMap_mul_comm (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n)
    (ι := ι) (κ := n × n) hL one_pos
  obtain ⟨U₀, hU₀, hne⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := n) hM hμν (k := 1) hL1 Ω hε
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U₀) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2 :=
    fun p ↦ by
      have h := hU₀ p
      rwa [map_plaquetteHolonomy] at h
  have Hc := H N 1 hN hN2 1 Ω le_rfl hgeom h4L ϱ₀ le_rfl (fun j h1 h2 ↦ absurd h2 (by omega))
    (toUnitaryLevelField U₀) hWp _ rfl
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → ZMod (towerSize L N 1),
      x₀ = Pi.single μ₀ ((L + 1 : ℕ) : ZMod (towerSize L N 1)) := ⟨_, rfl⟩
  obtain ⟨Aₜ, hAₜ⟩ : ∃ Aₜ : LatticeLink (ι → ZMod (towerSize L N 1)) ι → tracelessSelfAdjoint n,
      Aₜ = fun l ↦ if l = ⟨x₀, μ₀⟩ then diagonalSub i j 1 else 0 := ⟨_, rfl⟩
  have hA0 : ∀ l, l ≠ ⟨x₀, μ₀⟩ → tracelessToSelfAdjoint n (Aₜ l) = 0 := fun l hl ↦ by
    rw [hAₜ]
    exact (congrArg (tracelessToSelfAdjoint n) (ite_eq_right hl)).trans (map_zero _)
  have hA1 : tracelessToSelfAdjoint n (Aₜ ⟨x₀, μ₀⟩) =
      tracelessToSelfAdjoint n (diagonalSub i j 1) := by
    rw [hAₜ]
    exact congrArg (tracelessToSelfAdjoint n) (ite_eq_left rfl)
  refine ⟨U₀, fun l ↦ expI (Aₜ l) * U₀ l, toUnitaryLevelField U₀,
    fun l ↦ tracelessToSelfAdjoint n (Aₜ l), ?_⟩
  intro Q' D v
  have hsupp : ∀ y : {x : (ι → ZMod (towerSize L N 1)) × (n × n) //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))},
      y.1.1 μ₀ ≠ ((L + 1 : ℕ) : ZMod (towerSize L N 1)) →
      y.1.1 μ₀ ≠ ((L + 2 : ℕ) : ZMod (towerSize L N 1)) → (Dᴴ *ᵥ v) y = 0 := fun y h1 h2 ↦
    conjTranspose_torusDiffMatrix_submatrix_mulVec_apply_eq_zero univ _ y fun b hb ↦ by
      have hl : (⟨b.1.1, b.1.2⟩ : LatticeLink (ι → ZMod (towerSize L N 1)) ι) ≠ ⟨x₀, μ₀⟩ := by
        intro h
        have hs : b.1.1 = x₀ := congrArg LatticeLink.site h
        have hd : b.1.2 = μ₀ := congrArg LatticeLink.dir h
        rcases hb with hb | hb
        · exact h1 (by rw [← hb, hs, hx₀, Pi.single_eq_same])
        · refine h2 ?_
          rw [← hb, hs, hd, hx₀, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same]
          push_cast
          ring
      simp only [v, hA0 _ hl, map_zero, Finsupp.coe_zero, Pi.zero_apply, Complex.ofReal_zero]
  have hRf : multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜ₕ (toUnitaryLevelField U₀ l)) Q' 1 *ᵥ
      (Dᴴ *ᵥ v) = 0 :=
    multiscaleLandauProjection_gaugeAverageKernel_mulVec_eq_zero_of_layer hgeom contourFamily
      (toUnitaryLevelField U₀) 𝒜ₕ _ Hc.1 Hc.2.1 fun y x hy hx ↦ by
        have hyΩ : y.1.1 ∈ Ω 1 := mem_of_le_layer hgeom.nested le_rfl (by omega)
        have hyb : blockCorner L 1 y.1.1 = 0 := by simpa [Ω] using hyΩ
        have hz := ne_natCast_add_of_blockCorner_eq_zero (L := L) (by omega) hLN hyb hx μ₀
        exact hsupp x hz.1 hz.2
  have he0 : blockCorner L 1 (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)) = 0 := by
    funext ν
    have hv : ((Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)) ν).val < L ^ 1 := by
      by_cases h : ν = μ₀
      · subst h
        rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod, pow_one]
        exact (Nat.mod_le 1 _).trans_lt (by omega)
      · rw [Pi.single_eq_of_ne h, ZMod.val_zero]
        exact pow_pos (by omega) 1
    simp only [blockCorner, Pi.zero_apply]
    rw [Nat.div_eq_of_lt hv, zero_mul, Nat.cast_zero]
  have hmem : (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)) ∈ Ω 1 := by
    change (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)) ∈
      univ.filter (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0)
    exact mem_filter.2 ⟨mem_univ _, he0⟩
  have hlay : layer 1 Ω (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)) = 1 :=
    Nat.findGreatest_eq_iff.2 ⟨le_rfl, fun _ ↦ hmem, fun m h1 h2 ↦ absurd h2 (by omega)⟩
  have hne0 : tracelessToSelfAdjoint n (diagonalSub i j 1) ≠ 0 := fun h ↦ by
    have h' := congrArg (fun Z : selfAdjoint (Matrix n n ℂ) ↦ (Z : Matrix n n ℂ) i i) h
    simp [coe_tracelessToSelfAdjoint, Pi.single_eq_of_ne hij] at h'
  obtain ⟨α, hα⟩ := not_forall.1 fun hall : ∀ α, (Matrix.hermitianBasis (n := n)).repr
      (tracelessToSelfAdjoint n (diagonalSub i j 1)) α = 0 ↦
    hne0 ((Matrix.hermitianBasis (n := n)).repr.map_eq_zero_iff.1 (Finsupp.ext hall))
  refine ⟨rfl, by rw [one_smul, one_smul]; rfl, fun h ↦ ?_, hgeom, Hc.2.1, ?_, fun h0 ↦ ?_, hRf⟩
  · exact hne (Submonoid.inclusion_injective _
      (((map_plaquetteHolonomy toUnitary U₀ _).trans h).trans (map_one toUnitary).symm))
  · refine multiscaleLandauProjection_ne_zero_of_layerCorner_ne univ (x := Pi.single μ₀ 1)
      (mem_univ _) ?_
    rw [layerCorner, hlay, he0]
    exact (pi_single_ne_zero hM μ₀).symm
  · have hx := congrFun h0 ⟨(x₀, α), mem_univ _⟩
    have hdiv := conjTranspose_torusDiffMatrix_adjointColour_mulVec_apply_of_eq_zero
      (Matrix.hermitianBasis (n := n)) (τ := τₕ)
      (fun x y ↦ congrArg Complex.re (Matrix.tracePositiveLinearMap_mul_comm x y))
      (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n) (toUnitaryLevelField U₀)
      (fun l ↦ tracelessToSelfAdjoint n (Aₜ l)) hA0 (fun ν ↦ pi_single_ne_zero hM ν) α
    have h3 : -(((Matrix.hermitianBasis (n := n)).repr
        (tracelessToSelfAdjoint n (diagonalSub i j 1)) α : ℝ) : ℂ) = 0 := by
      rw [← hA1]
      exact hdiv.symm.trans hx
    exact hα (by exact_mod_cast neg_eq_zero.1 h3)

end LandauRangeWitness

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau

/-- info:
'LatticeGauge.trace_covariantExtCurl_mul_imaginaryPart_plaquetteHolonomy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.trace_covariantExtCurl_mul_imaginaryPart_plaquetteHolonomy

/-- info:
'LatticeGauge.neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_covariantCurlAdjoint_ite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_covariantCurlAdjoint_ite

/-- info:
'LatticeGauge.covariantCurlAdjoint_ite_imaginaryPart_eq_pow_three_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.covariantCurlAdjoint_ite_imaginaryPart_eq_pow_three_smul

/-- info:
'LatticeGauge.smul_covariantCurlAdjoint_ite_univ_eq_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.smul_covariantCurlAdjoint_ite_univ_eq_current

/-- info:
'LatticeGauge.smul_covariantCurlAdjoint_ite_eq_current_of_forall_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.smul_covariantCurlAdjoint_ite_eq_current_of_forall_mem

/-- info:
'LatticeGauge.covariantCurlAdjoint_ite_eq_zero_of_forall_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.covariantCurlAdjoint_ite_eq_zero_of_forall_notMem

/-- info:
'LatticeGauge.zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_covariantCurlAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_covariantCurlAdjoint

/-- info:
'LatticeGauge.LargeField.zpow_mul_domainWilsonAction_twistField_eq_covariantCurlAdjoint_hessian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.zpow_mul_domainWilsonAction_twistField_eq_covariantCurlAdjoint_hessian

/-- info:
'LatticeGauge.LargeField.zpow_mul_domainWilsonAction_twistField_eq_current_gaugeComplementHessian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.zpow_mul_domainWilsonAction_twistField_eq_current_gaugeComplementHessian

/-- info:
'LatticeGauge.LargeField.zpow_mul_domainWilsonAction_twistField_eq_gaugeComplementHessian_hermitian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.zpow_mul_domainWilsonAction_twistField_eq_gaugeComplementHessian_hermitian

/-- info:
'LatticeGauge.norm_covariantCurlAdjoint_ite_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_covariantCurlAdjoint_ite_le

/-- info:
'LatticeGauge.norm_skewPlaquette_plaquetteFieldStrength_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_skewPlaquette_plaquetteFieldStrength_le

/-- info:
'LatticeGauge.norm_smul_covariantCurlAdjoint_ite_le_of_meets'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_smul_covariantCurlAdjoint_ite_le_of_meets

/-- info:
'LatticeGauge.norm_smul_covariantCurlAdjoint_ite_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_smul_covariantCurlAdjoint_ite_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.norm_smul_covariantCurlAdjoint_ite_lt_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_smul_covariantCurlAdjoint_ite_lt_of_mem_domainRegularSet

/-- info:
'LatticeGauge.abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt_of_mem_domainRegularSet

/-- info:
'LatticeGauge.conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_zero_of_transport'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_zero_of_transport

/-- info:
'LatticeGauge.LargeField.exists_gaugeComplementHessian_hermitian_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_gaugeComplementHessian_hermitian_curved_witness

/-- info:
'LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_submatrix_mulVec_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_submatrix_mulVec_apply_eq_zero

/-- info:
'LatticeGauge.Multiscale.torusDiffMatrix_submatrix_mulVec_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusDiffMatrix_submatrix_mulVec_apply_eq_zero

/-- info:
'LatticeGauge.Multiscale.laplacianOn_mulVec_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.laplacianOn_mulVec_apply_eq_zero

/-- info:
'LatticeGauge.Multiscale.multiscaleLandauProjection_ne_zero_of_layerCorner_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleLandauProjection_ne_zero_of_layerCorner_ne

/-- info:
'LatticeGauge.Multiscale.ne_natCast_add_of_blockCorner_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.ne_natCast_add_of_blockCorner_eq_zero

/-- info:
'LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_adjointColour_mulVec_apply_of_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_adjointColour_mulVec_apply_of_eq_zero

/-- info:
'LatticeGauge.Multiscale.conjTranspose_averageOn_gaugeAverageKernel_mulVec_eq_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_averageOn_gaugeAverageKernel_mulVec_eq_of_layer

/-- info:
'LatticeGauge.Multiscale.multiscaleLandauProjection_mulVec_eq_zero_of_laplacianOn_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleLandauProjection_mulVec_eq_zero_of_laplacianOn_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.multiscaleLandauProjection_gaugeAverageKernel_mulVec_eq_zero_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleLandauProjection_gaugeAverageKernel_mulVec_eq_zero_of_layer

/-- info:
'LatticeGauge.LargeField.exists_gaugeComplementHessian_hermitian_landau_range_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_gaugeComplementHessian_hermitian_landau_range_witness
