/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerGradientRealChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurlFormTrace
public import GibbsMeasure.Model.LatticeGauge.CurlNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCubicTerm

/-!
# The whole action through the chart of the flat critical statement

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), the extract `balaban1985-3/sections` (not a scan),
F.md:87–91, (157): "𝔉(A′) = ½ ⟨A′ − HD(A′), ∂^{η*}∂^η (A′ − HD(A′))⟩ + V₀(A′ − HD(A′)) =
½ ⟨A′, ∂^{η*}∂^η A′⟩ + V(A′)". The carrier's form of (165)–(167)
(`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`, `LargeField.FlatCriticalColour`)
needs the real derivative of `c S ∘ Ψ` over every complex direction `δ` in the form
`δ ↦ Re (star δ ⬝ᵥ (Δ₁ A + f))`, `Δ₁ = ½ Cᴴ C` the flat curl form on `BondOn univ (n × n)`.
`LargeField.TowerGradientRealChart` gave this for the functional `V` alone. This file adds the
quadratic part and so reaches the whole holomorphic action `𝒜(A′ − H D(A′))` of (157):

* `hasFDerivAt_sum_mul_half_curlC_sq`: the complex derivative of the quadratic part
  `q_c(Z) = ∑_p c_p τ (curl Z(p)²) / 2` (`τ` a trace): `w ↦ ∑_p c_p τ (curl Z(p) curl w(p))`;
* `exists_hasFDerivAt_re_card_mul_half_sum_curlC_sq_hermitianPart`: its real derivative through
  the chart `χ` (the Hermitian part of the matrix of the entries) at `τ = n⁻¹ tr`;
* `re_sum_trace_curlC_mul_curlC_hermitianPart_eq`: for a Hermitian field `A′`, that derivative is
  `Re (star δ ⬝ᵥ Δ₁ vec A′)` for EVERY complex direction `δ`
  (`Multiscale.sum_trace_curlC_mul_curlC_eq_dotProduct_curlForm`, `Δ₁` with both orientations of
  each plaquette);
* `exists_hasFDerivAt_re_card_mul_action_hermitianPart_towerFlatLinearizingMap`: uniformly in the
  volume, the depth and the domains with `Ω₀` the torus, at every Hermitian `A′` of the layered
  ball, the real derivative of `x ↦ Re (n 𝒜(χ x − H D(χ x)))` at `vec A′` is
  `δ ↦ Re (star δ ⬝ᵥ (Δ₁ vec A′ + n f))` with `f` Hermitian: the form of `hφ` of the consumer.

* `re_card_mul_weightedWilsonActionC_one_eq_sum_normalizedWilsonEnergy`: on a Hermitian field
  `Y` the holomorphic action is the action (5) of the configuration `e^{iY}`:
  `Re (n 𝒜_{Ω₀}(Y)) = n ∑_{p ⊂ Ω₀} (1 − n⁻¹ Re tr (e^{iY})(∂p))`;
* `exists_chart_hasFDerivAt_card_mul_domainAction_hermitianPart`: (157) for the configurations — a
  chart `Ψ` into the `U(n)` configurations with `Ψ x = exp (i (χ x − H D(χ x)))` on the ball and the
  two premises `hS`, `hφ` of the consumer for `c S ∘ Ψ`, `S` the action (5) on `Ω₀`, `c = n`.

WEAKER THAN THE PRINT AND THE CONSUMER, said first: `Ω₀` is the torus (the consumer's `Δ₁` counts
every plaquette of the torus; the action (5) and `V` count the plaquettes in `Ω₀`, so the two agree
at `Ω₀ = T`, the torus-rooted tower of CMP 99a (1.131), F.md:53 of that extract, a READING for the
cube tower of CMP 102b F.md:51, :65); the configurations are `U(n)` fields (the leaf's are `SU(n)`
fields: the chart onto the traceless directions is owed); the chart is the (0.4) chart, not a step
with the bundle; the critical configuration is not shown to be `Ψ (vec A′)` (that is CMP 99a
Theorem 2 at the cube, F.md:59–65).

For `exists_hasFDerivAt_re_card_mul_action_hermitianPart_towerFlatLinearizingMap` and
`exists_chart_hasFDerivAt_card_mul_domainAction_hermitianPart`:
NOT SHOWN: the field `f` is existential and carries no bound; the consumer's premise `hf`
(`‖f‖ ≤ F ℓ^{-3}`, the bound (98)) for THIS `f` is not supplied here. A Hermitian `f` with
`φ δ = Re (star δ ⬝ᵥ (Δ₁ vec A′ + n f))` exists for every function of the Hermitian part that is
real-differentiable at the point (by hand), so what this statement gives the consumer is the
differentiability (and, for the configurations, the chart `Ψ`). The bound (98) is compiled for a
vector `g` paired with Hermitian directions at a step with the bundle
(`exists_hasFDerivAt_towerFlatAction_sub_and_vec_norm_le_endpoint_towerStepUnits`); that `g` and
`n f` agree is not compiled.
-/

@[expose] public section

open Finset Matrix Metric
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Generic

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [LinearOrder ι]

/-- **The first variation of the quadratic part of the action** (CMP 102b F.md:87–91, (157), the
quadratic part `½ ⟨A′, ∂*∂ A′⟩` in plaquette form): for a trace `τ` and weights `c`,
`q_c(Z) = ∑_p c_p τ (curl Z(p)²) / 2` has at every `Z` the complex derivative
`w ↦ ∑_p c_p τ (curl Z(p) curl w(p))`. At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. -/
theorem hasFDerivAt_sum_mul_half_curlC_sq [Fintype X] [Fintype ι] (e : ι → X)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (c : LatticePlaquette X ι → ℂ)
    (Z : LatticeLink X ι → A) :
    ∃ ℓ : (LatticeLink X ι → A) →L[ℂ] ℂ,
      HasFDerivAt (fun Z ↦ ∑ p, c p * (τ (curlC e Z p * curlC e Z p) / 2)) ℓ Z ∧
      ∀ w, ℓ w = ∑ p, c p * τ (curlC e Z p * curlC e w p) := by
  set M : A →L[ℂ] A →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ A A ℂ τ) ∘L ContinuousLinearMap.mul ℂ A with hM
  have hMapp (x y : A) : M x y = τ (x * y) := rfl
  set Lp : LatticePlaquette X ι → (LatticeLink X ι → A) →L[ℂ] A := fun p ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticePlaquette X ι ↦ A) p) ∘L
      (curlCLM (A := A) e) with hLp
  have hLapp (p : LatticePlaquette X ι) (x : LatticeLink X ι → A) : Lp p x = curlC e x p := rfl
  refine ⟨∑ p, (c p / 2) • (M.precompR _ (Lp p Z) (Lp p) + M.precompL _ (Lp p) (Lp p Z)), ?_,
    fun w ↦ ?_⟩
  · refine HasFDerivAt.fun_sum (u := Finset.univ) fun p (_ : p ∈ Finset.univ) ↦ ?_
    have h1 := (M.hasFDerivAt_of_bilinear ((Lp p).hasFDerivAt (x := Z))
      ((Lp p).hasFDerivAt (x := Z))).const_mul (c p / 2)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [hMapp, hLapp]
    ring
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      _root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.compL_apply, hMapp, hLapp, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hτ (curlC e w p)]
    ring

end Generic

section TorusCurl

variable {ι : Type*} [LinearOrder ι] {T : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- The curl of a complex multiple of a field of matrices. -/
theorem curlC_smul_field (z : ℂ) (h : LatticeLink (ι → ZMod T) ι → Matrix n n ℂ)
    (p : LatticePlaquette (ι → ZMod T) ι) :
    curlC (Pi.single · 1) (z • h) p = z • curlC (Pi.single · 1) h p := by
  simp only [curlC, LatticeGauge.curl_apply, Pi.smul_apply, smul_add, smul_sub]

/-- The curl commutes with the adjoint of the values. -/
theorem curlC_star_field (h : LatticeLink (ι → ZMod T) ι → Matrix n n ℂ)
    (p : LatticePlaquette (ι → ZMod T) ι) :
    curlC (Pi.single · 1) (star h) p = star (curlC (Pi.single · 1) h p) := by
  simp only [curlC, LatticeGauge.curl_apply, Pi.star_apply, star_add, star_sub]

/-- The curl commutes with the transpose of the values. -/
theorem curlC_transpose_field (h : LatticeLink (ι → ZMod T) ι → Matrix n n ℂ)
    (p : LatticePlaquette (ι → ZMod T) ι) :
    curlC (Pi.single · 1) (fun l ↦ (h l)ᵀ) p = (curlC (Pi.single · 1) h p)ᵀ := by
  simp only [curlC, LatticeGauge.curl_apply, Matrix.transpose_add, Matrix.transpose_sub]

end TorusCurl

section Torus

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ} [NeZero T] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **The pairing of curls against the Hermitian part of every complex direction is the flat curl
form** (CMP 102b F.md:87–91, (157), and F.md:145–149, the extract): for a field `A′` of Hermitian
matrices and every complex vector `δ` on `BondOn univ (n × n)`, with `χ δ` the Hermitian part of the
matrix of the entries of `δ`,
`Re ∑_p tr (curl A′(p) curl (χ δ)(p)) = Re (star δ ⬝ᵥ Δ₁ vec A′)`, `Δ₁ = ½ Cᴴ C` on the coordinates
`BondOn univ (n × n)` (the `Δ₁` of the consumer `exists_norm_le_max_of_isCriticalConfiguration_of_
chart_colour`), every plaquette of the torus counted. At the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed. -/
theorem re_sum_trace_curlC_mul_curlC_hermitianPart_eq {Y : Type*}
    (χ : (Multiscale.BondOn (univ : Finset (ι → ZMod T)) (n × n) → ℂ) → Y)
    (toF : Y → LatticeLink (ι → ZMod T) ι → Matrix n n ℂ)
    (hχ : ∀ x b, toF (χ x) b = (2 : ℂ)⁻¹ •
      (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
        star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩)))
    (A' : LatticeLink (ι → ZMod T) ι → Matrix n n ℂ) (hA' : ∀ b, (A' b).IsHermitian)
    (δ : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (n × n) → ℂ) :
    (∑ p, (curlC (Pi.single · 1) A' p * curlC (Pi.single · 1) (toF (χ δ)) p).trace).re =
      (star δ ⬝ᵥ (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((Multiscale.covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod T) ι →
            unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n))))ᴴ *
          Multiscale.covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod T) ι →
            unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))))
          (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (n × n) → _)
          (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (n × n) → _) *ᵥ
        fun y ↦ A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)).re := by
  set Xδ : LatticeLink (ι → ZMod T) ι → Matrix n n ℂ := fun b ↦
    Matrix.of (fun a c ↦ δ ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) with hXδ
  have hχδ : toF (χ δ) = (2 : ℂ)⁻¹ • (Xδ + star Xδ) := by
    funext b
    rw [hχ]
    rfl
  have hherm (p : LatticePlaquette (ι → ZMod T) ι) :
      (curlC (Pi.single · 1) A' p).IsHermitian := by
    have hs : star A' = A' := funext fun b ↦ (hA' b).eq
    have h := curlC_star_field A' p
    rw [hs] at h
    exact h.symm
  have hplaq (p : LatticePlaquette (ι → ZMod T) ι) :
      ((curlC (Pi.single · 1) A' p * curlC (Pi.single · 1) (toF (χ δ)) p).trace).re =
        ((curlC (Pi.single · 1) (fun l ↦ (star (Xδ l))ᵀ) p *
          curlC (Pi.single · 1) (fun l ↦ (A' l)ᵀ) p).trace).re := by
    rw [hχδ, curlC_smul_field, curlC_add, curlC_star_field, Matrix.trace_mul_comm,
      re_trace_hermitianPart_mul_eq _ _ (hherm p), curlC_transpose_field,
      curlC_transpose_field, ← Matrix.transpose_mul, Matrix.trace_transpose]
    have hst : (fun l ↦ star (Xδ l)) = star Xδ := rfl
    rw [hst, curlC_star_field]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply]
    refine congrArg Complex.re (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_)
    ring
  rw [Complex.re_sum]
  simp only [hplaq]
  rw [← Complex.re_sum, Multiscale.sum_trace_curlC_mul_curlC_eq_dotProduct_curlForm,
    ← Multiscale.dotProduct_curlForm_bondOn_univ]
  rfl

open Classical in
/-- **On a Hermitian field the holomorphic action is the action (5) of its configuration** (CMP 102b
Introduction.md:32, (5), the plaquettes contained in `Ω₀`, and F.md:87–91, (157), where `𝔉(A′)` is
the action of the configuration `e^{iηA}`, `A = A′ − H D(A′)`; the extract): for a field `Y` of
self-adjoint matrices and a set `Ω₀` of sites, with `τ = n⁻¹ tr` and the weight of the plaquettes
contained in `Ω₀`, `Re (n 𝒜(Y)) = n ∑_{p ⊂ Ω₀} (1 − n⁻¹ Re tr (e^{iY})(∂p))` at the flat background.
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem re_card_mul_weightedWilsonActionC_one_eq_sum_normalizedWilsonEnergy [Nonempty n]
    (Ω₀ : Set (ι → ZMod T)) (Y : LatticeLink (ι → ZMod T) ι → selfAdjoint (Matrix n n ℂ)) :
    ((Fintype.card n : ℂ) * weightedWilsonActionC (Pi.single · 1)
        ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
        (fun p ↦ if p.corners (Pi.single · 1) ⊆ Ω₀ then 1 else 0)
        (1 : LatticeLink (ι → ZMod T) ι → unitary (Matrix n n ℂ))
        (fun l ↦ (Y l : Matrix n n ℂ))).re =
      (Fintype.card n : ℝ) * ∑ p : LatticePlaquette (ι → ZMod T) ι,
        if p.corners (Pi.single · 1) ⊆ Ω₀ then
          normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (twistField 1 Y) p)
        else 0 := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hτ (M : Matrix n n ℂ) :
      ((Fintype.card n : ℂ)⁻¹ • traceCLM n) M = (Fintype.card n : ℂ)⁻¹ * M.trace := rfl
  have hW : (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod T) ι → unitary (Matrix n n ℂ))) = 1 := by
    funext l
    simp
  rw [weightedWilsonActionC_flat]
  simp only [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h := one_sub_trace_plaquetteHolonomy_expField_eq (Pi.single · 1)
    (1 : LatticeLink (ι → ZMod T) ι → unitary (Matrix n n ℂ)) Y 1 p
  rw [one_smul, one_smul, hW, mul_one] at h
  simp only [traceCLM_apply] at h
  have e2 : ((Fintype.card n : ℂ)⁻¹ • traceCLM n) 1 -
      (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          ((plaquetteHolonomy (Pi.single · 1) (expField fun l ↦ (Y l : Matrix n n ℂ)) p :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) +
        ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (((plaquetteHolonomy (Pi.single · 1) (expField fun l ↦ (Y l : Matrix n n ℂ)) p)⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) / 2 =
      (normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (twistField 1 Y) p) : ℂ) := by
    rw [← h, hτ, hτ, hτ, Matrix.trace_one, inv_mul_cancel₀ hn]
    ring
  rw [e2]
  split_ifs <;> simp

end Torus

section Chart

/-- **The real derivative of the quadratic part through the chart** (CMP 102b F.md:87–91, (157),
the quadratic part `½ ⟨A′, ∂*∂ A′⟩`, and F.md:145–149, the extract): for the chart `χ` into the
layered space, weights `c` and the normalised trace `τ = n⁻¹ tr`, the function
`x ↦ Re (n q_c(χ x))`, `q_c(Z) = ∑_p c_p τ (curl Z(p)²) / 2`, has at every `x₀` the real
derivative `δ ↦ Re (n ∑_p c_p τ (curl (χ x₀)(p) curl (χ δ)(p)))`. At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem exists_hasFDerivAt_re_card_mul_half_sum_curlC_sq_hermitianPart {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] {N K : ℕ}
    [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
      ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
    (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ)
    (x₀ : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) :
    ∃ φ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun x ↦ ((Fintype.card n : ℂ) * ∑ p, c p *
        (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (curlC (Pi.single · 1) (ScaledSup.toFun (χ x)) p *
            curlC (Pi.single · 1) (ScaledSup.toFun (χ x)) p) / 2)).re) φ x₀ ∧
      ∀ δ, φ δ = ((Fintype.card n : ℂ) * ∑ p, c p *
        ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (curlC (Pi.single · 1) (ScaledSup.toFun (χ x₀)) p *
            curlC (Pi.single · 1) (ScaledSup.toFun (χ δ)) p)).re := by
  have hτ : ∀ a b : Matrix n n ℂ, ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (a * b) =
      ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (b * a) := fun a b ↦ by
    change (Fintype.card n : ℂ)⁻¹ * (a * b).trace = (Fintype.card n : ℂ)⁻¹ * (b * a).trace
    rw [Matrix.trace_mul_comm]
  obtain ⟨ℓ, hℓ, hℓw⟩ := hasFDerivAt_sum_mul_half_curlC_sq (Pi.single · 1)
    ((Fintype.card n : ℂ)⁻¹ • traceCLM n) hτ c (ScaledSup.toFun (χ x₀))
  have hF := hℓ.comp (χ x₀)
    (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).hasFDerivAt
  have h1 := (hF.restrictScalars ℝ).comp x₀ χ.hasFDerivAt
  have h2 := h1.const_mul (Fintype.card n : ℂ)
  refine ⟨_, Complex.reCLM.hasFDerivAt.comp x₀ h2, fun δ ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    ScaledSup.equiv_apply, hℓw]

open Classical in
/-- **The real derivative of the whole action through the chart, uniformly** (CMP 102b
F.md:87–91, (157): "𝔉(A′) = ½ ⟨A′ − HD(A′), ∂*∂(A′ − HD(A′))⟩ + V₀(A′ − HD(A′)) =
½ ⟨A′, ∂*∂A′⟩ + V(A′)", and F.md:145–149; Proposition 4, D.md:157, (i) and (ii) of the interface
of (98); the extract). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. WEAKER THAN THE PRINT AND THE CONSUMER, said first: `Ω₀` is the
torus (the consumer's `Δ₁` counts every plaquette of the torus, the action (5) the plaquettes of
`Ω₀`; at `Ω₀ = T` they agree: the torus-rooted tower of CMP 99a (1.131), F.md:53 of that extract, a
READING for the cube tower of CMP 102b F.md:51, :65); the holomorphic action of the field
`χ x − H D(χ x)` at the (0.4) chart, not yet the action `S` of a configuration `Ψ x`. There are
`a > 0` and `ϱ₀`, depending on `d`, `L` and `n` only and bound before the volume, the depth, the
domains, the order, the chart and the point, such that for every domain sequence with `ϱ ≥ ϱ₀` and
`Ω₀ = T`, every complete axial order and every Hermitian `A′` of the layered ball of radius `a`:
there are a field `f` of Hermitian matrices and a real derivative `φ` at `vec A′` of
`x ↦ Re (n 𝒜(χ x − H D(χ x)))` with `φ δ = Re (star δ ⬝ᵥ (Δ₁ vec A′ + n f))` for every complex
direction `δ` — the form of the hypothesis `hφ` of
`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour` with its `c = n`
(`exists_hasFDerivAt_re_comp_hermitianPart_towerFlatLinearizingMap` for `V`,
`exists_hasFDerivAt_re_card_mul_half_sum_curlC_sq_hermitianPart` and
`re_sum_trace_curlC_mul_curlC_hermitianPart_eq` for the quadratic part). A THEOREM.
NOT SHOWN: the field `f` is existential and carries no bound; the consumer's premise `hf`
(`‖f‖ ≤ F ℓ^{-3}`, the bound (98)) for THIS `f` is not supplied here. A Hermitian `f` with
`φ δ = Re (star δ ⬝ᵥ (Δ₁ vec A′ + n f))` exists for every function of the Hermitian part that is
real-differentiable at the point (by hand), so what this statement gives the consumer is the
differentiability (and, for the configurations, the chart `Ψ`). The bound (98) is compiled for a
vector `g` paired with Hermitian directions at a step with the bundle
(`exists_hasFDerivAt_towerFlatAction_sub_and_vec_norm_le_endpoint_towerStepUnits`); that `g` and
`n f` agree is not compiled. -/
theorem exists_hasFDerivAt_re_card_mul_action_hermitianPart_towerFlatLinearizingMap
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
      (∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
        (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
          star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩))) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
        star (ScaledSup.toFun A') = ScaledSup.toFun A' →
      ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
        (∀ b, (f b).IsHermitian) ∧
      ∃ φ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ] ℝ,
        HasFDerivAt (fun x ↦ ((Fintype.card n : ℂ) *
          weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
              (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))))).re) φ
          (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) ∧
        ∀ δ, φ δ = (star δ ⬝ᵥ (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((Multiscale.covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n))))ᴴ *
          Multiscale.covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))))
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _)
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _) *ᵥ
            (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) +
          fun y ↦ (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)).re := by
  obtain ⟨a, ha, ϱ₀, H⟩ :=
    exists_hasFDerivAt_re_comp_hermitianPart_towerFlatLinearizingMap (ι := ι) (n := n) hL
  refine ⟨a, ha, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hΩ0 hN o ho ho' χ hχ A' hA' hs ↦ ?_⟩
  have hx₀ : χ (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) = A' :=
    hermitianPartCLM_vec_eq χ hχ A' hs
  obtain ⟨f, hf, φV, hφV, hφVδ⟩ := H ϱ hϱ N K Mc Ω hΩ hN o ho ho' χ hχ
    (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) (by rw [hx₀]; exact hA')
  obtain ⟨φQ, hφQ, hφQδ⟩ := exists_hasFDerivAt_re_card_mul_half_sum_curlC_sq_hermitianPart χ
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then 1 else 0) (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)
  have hc (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then (1 : ℂ) else 0) = 1 := by
    simp only [hΩ0, Finset.coe_univ, Set.subset_univ, ↓reduceIte]
  refine ⟨f, hf, φV + φQ, (hφV.add hφQ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_), fun δ ↦ ?_⟩
  · simp only [Pi.add_apply]
    rw [← Complex.add_re]
    congr 1
    ring
  · have hherm : ∀ b, (ScaledSup.toFun A' b).IsHermitian := fun b ↦ congrFun hs b
    rw [_root_.add_apply, hφVδ, hφQδ, hx₀]
    simp only [hc, one_mul]
    have hsum : (Fintype.card n : ℂ) * ∑ p, ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
        (curlC (Pi.single · 1) (ScaledSup.toFun A') p *
          curlC (Pi.single · 1) (ScaledSup.toFun (χ δ)) p) =
        ∑ p, (curlC (Pi.single · 1) (ScaledSup.toFun A') p *
          curlC (Pi.single · 1) (ScaledSup.toFun (χ δ)) p).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (Fintype.card n : ℂ) * ((Fintype.card n : ℂ)⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
      exact traceCLM_apply _
    rw [hsum, re_sum_trace_curlC_mul_curlC_hermitianPart_eq χ ScaledSup.toFun hχ _ hherm δ,
      dotProduct_add, Complex.add_re]
    exact add_comm _ _

open Classical in
/-- **CMP 102b (157) for the configurations: the two premises of the carrier's (165)–(167) for the
whole action** (F.md:87–91: "𝔉(A′) = ½ ⟨A′ − HD(A′), ∂*∂(A′ − HD(A′))⟩ + V₀(A′ − HD(A′)) =
½ ⟨A′, ∂*∂A′⟩ + V(A′)", the action (5) of the configuration `e^{iηA}`, `A = A′ − HD(A′)`, at
`η = 1`; F.md:145–149; the extract). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. WEAKER THAN THE PRINT AND THE CONSUMER, said first: `Ω₀` is the
torus (the torus-rooted tower of CMP 99a (1.131), F.md:53 of that extract, a READING for the cube
tower of CMP 102b F.md:51, :65); `U(n)` configurations and the `U(n)` action, not the `SU(n)` fields
of the leaf (the chart onto the traceless directions is owed); the (0.4) chart, not a step with the
bundle; that the critical configuration is `Ψ (vec A′)` is not shown (CMP 99a Theorem 2 at the
cube, F.md:59–65). There are `a > 0` and `ϱ₀`, depending on `d`, `L` and `n` only and bound before
the volume, the depth, the domains, the order, the chart and the point, such that for every domain
sequence with `ϱ ≥ ϱ₀` and `Ω₀ = T`, every complete axial order and every Hermitian `A′` of the
layered ball of radius `a`: there is a map `Ψ` into the `U(n)` configurations with
`Ψ x = exp (i (χ x − H D(χ x)))` link by link whenever `χ x` is in the ball, a field `f` of
Hermitian matrices and a real derivative `φ` at `vec A′` of `x ↦ n S(Ψ x)`,
`S(U) = ∑_{p ⊂ Ω₀} (1 − n⁻¹ Re tr U(∂p))` the action (5), with
`φ δ = Re (star δ ⬝ᵥ (Δ₁ vec A′ + n f))` for every complex direction `δ`: the hypotheses `hS` and
`hφ` of `exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour` with `c = n`, `κ = n × n`.
A THEOREM (`exists_hasFDerivAt_re_card_mul_action_hermitianPart_towerFlatLinearizingMap`,
`re_card_mul_weightedWilsonActionC_one_eq_sum_normalizedWilsonEnergy`; the field of a point of the
ball is Hermitian by `exists_towerFlatLinearizingMap_star` and `towerFlatVariationalH_star`).
NOT SHOWN: the field `f` is existential and carries no bound; the consumer's premise `hf`
(`‖f‖ ≤ F ℓ^{-3}`, the bound (98)) for THIS `f` is not supplied here. A Hermitian `f` with
`φ δ = Re (star δ ⬝ᵥ (Δ₁ vec A′ + n f))` exists for every function of the Hermitian part that is
real-differentiable at the point (by hand), so what this statement gives the consumer is the
differentiability (and, for the configurations, the chart `Ψ`). The bound (98) is compiled for a
vector `g` paired with Hermitian directions at a step with the bundle
(`exists_hasFDerivAt_towerFlatAction_sub_and_vec_norm_le_endpoint_towerStepUnits`); that `g` and
`n f` agree is not compiled. -/
theorem exists_chart_hasFDerivAt_card_mul_domainAction_hermitianPart {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty ι]
    [Nonempty n] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
      (∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
        (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
          star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩))) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
        star (ScaledSup.toFun A') = ScaledSup.toFun A' →
      ∃ Ψ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ),
        (∀ x, χ x ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a → ∀ l,
          ((Ψ x l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
            NormedSpace.exp (Complex.I • ScaledSup.toFun (χ x -
              towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) l)) ∧
      ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
        (∀ b, (f b).IsHermitian) ∧
      ∃ φ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ] ℝ,
        HasFDerivAt (fun x ↦ (Fintype.card n : ℝ) *
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then
                normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (Ψ x) p)
              else 0) φ
          (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) ∧
        ∀ δ, φ δ = (star δ ⬝ᵥ (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((Multiscale.covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n))))ᴴ *
          Multiscale.covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))))
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _)
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _) *ᵥ
            (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) +
          fun y ↦ (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)).re := by
  obtain ⟨a₁, ha₁, ϱ₁, H1⟩ :=
    exists_hasFDerivAt_re_card_mul_action_hermitianPart_towerFlatLinearizingMap
      (ι := ι) (n := n) hL
  obtain ⟨a₂, ha₂, ϱ₂, H2⟩ := exists_towerFlatLinearizingMap_star (ι := ι) (Matrix n n ℂ) L hL
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, max ϱ₁ ϱ₂,
    fun ϱ hϱ N K Mc _ Ω hΩ hΩ0 hN o ho ho' χ hχ A' hA' hs ↦ ?_⟩
  have hZ : ∀ x, χ x ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (min a₁ a₂) →
      fieldStar (ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
        (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x)))) =
      ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
        (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) := by
    intro x hx
    have hχs : star (ScaledSup.toFun (χ x)) = ScaledSup.toFun (χ x) :=
      star_toFun_hermitianPartCLM χ hχ x
    have hD := H2 ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' (χ x)
      (ball_subset_ball (min_le_right _ _) hx)
    have hof : ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω)
        (star (ScaledSup.toFun (χ x))) = χ x := by
      rw [hχs]
      rfl
    rw [hof] at hD
    have hH := towerFlatVariationalH_star hΩ o
      (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))
    rw [← hD] at hH
    funext l
    change star (ScaledSup.toFun (χ x) l - ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ)
      L K N Ω o (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) l) = _
    rw [star_sub, ScaledSup.toFun_sub, Pi.sub_apply]
    congr 1
    · exact congrFun hχs l
    · exact (congrFun hH l).symm
  refine ⟨fun x ↦ if h : χ x ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (min a₁ a₂) then unitaryField _ (hZ x h) else 1, fun x hx l ↦ ?_, ?_⟩
  · simp only [dite_eq_left hx, coe_unitaryField]
  · obtain ⟨f, hf, φ, hφ, hφδ⟩ := H1 ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hΩ0 hN o ho ho'
      χ hχ A' (ball_subset_ball (min_le_left _ _) hA') hs
    refine ⟨f, hf, φ, hφ.congr_of_eventuallyEq ?_, hφδ⟩
    have hx₀ : χ (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) = A' :=
      hermitianPartCLM_vec_eq χ hχ A' hs
    have hopen : IsOpen (χ ⁻¹' ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
        (min a₁ a₂)) := isOpen_ball.preimage χ.continuous
    have hmem : (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) ∈
        χ ⁻¹' ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (min a₁ a₂) := by
      rw [Set.mem_preimage, hx₀]
      exact hA'
    filter_upwards [hopen.mem_nhds hmem] with x hx
    rw [Set.mem_preimage] at hx
    simp only [dite_eq_left hx]
    have hY := re_card_mul_weightedWilsonActionC_one_eq_sum_normalizedWilsonEnergy
      (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      (fun l ↦ (⟨ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
        (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) l,
          selfAdjoint.mem_iff.2 (congrFun (hZ x hx) l)⟩ : selfAdjoint (Matrix n n ℂ)))
    have htw : twistField 1 (fun l ↦ (⟨ScaledSup.toFun (χ x -
        towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
          (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) l,
            selfAdjoint.mem_iff.2 (congrFun (hZ x hx) l)⟩ : selfAdjoint (Matrix n n ℂ))) =
        unitaryField _ (hZ x hx) := by
      funext l
      simp only [twistField, unitaryField, Pi.one_apply, mul_one]
    rw [htw] at hY
    exact hY.symm

end Chart

end LatticeGauge
