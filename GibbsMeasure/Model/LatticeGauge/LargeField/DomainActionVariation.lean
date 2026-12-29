/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMap
public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Model.LatticeGauge.CurlNorm
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdTaylor
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceDual

/-!
# The functional `V` of CMP 102b (157) at `U₀ = 1`: quadratic part and first variation

T. Bałaban, CMP 102 (1985) 277, §F (F.md:87–93, (157)): at the trivial background `J = 0` and
`𝔉(A′) = 𝒜(A′ - H D(A′)) = ½⟨A′, ∂*∂A′⟩ + V(A′)`, `𝒜` the Wilson action of the plaquettes
contained in `Ω₀` (holomorphic half-sum on `𝔤^c`, B.md:61), `⟨A, B⟩ = ∑_b tr A(b) B(b)` with the
normalised trace (D.md:75), `∂*∂` the adjoint of the curl on the contained plaquettes. Here, in the
carrier's objects (nothing parallel is defined): `𝒜 = weightedWilsonActionC e τ c 1` with a trace
`τ` and plaquette weights `c` (the indicator of the contained plaquettes, `τ = n⁻¹ tr`), and
`½⟨Z, ∂*∂Z⟩ = ½ ∑_p c_p τ (curlC e Z p ^ 2)`.

## Main statements

* `norm_weightedWilsonActionC_one_sub_le` (**the quadratic part**, (26) at `U₀ = 1`, B.md:35):
  `‖𝒜(Z) - ½ ∑_p c_p τ (curl Z(p)²)‖ ≤ (∑_p ‖c_p‖) ‖τ‖ (4‖Z‖)³ e^{4‖Z‖} / 6`: the part of degree
  `≤ 2` of each plaquette term is exactly `½ τ (F_p²)` (the degree-1 parts of `U_p` and `U_p⁻¹`
  cancel, `J = 0`; the commutators are trace-free), so `½⟨Z, ∂*∂Z⟩` is EXACTLY the quadratic part
  of the action at `0` (the remainder is cubic in `‖Z‖`).
* `exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub` (**the first variation of `V`**, (84),
  (90) at `J = 0`, D.md:67, :111): for every map `D` differentiable at `B` and every linear `T`,
  `H`, `V(B) = 𝒜(T(B - H D(B))) - ½ ∑_p c_p τ (curl (T B)(p)²)` has the derivative
  `δ ↦ 𝒜′(Z) (T (δ - H D′(B) δ)) - ∑_p c_p τ (curl (T δ)(p) curl (T B)(p))`, `Z = T(B - H D(B))`.
* `exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub_trace`: for `n × n` matrices and
  `τ = n⁻¹ tr`, the same derivative is `δ ↦ ∑_b tr ((T δ)(b) f(b))` with `f` in closed form,
  `f = (1 - 𝔇ᵀ Hᵀ) ∇𝒜(Z) - n⁻¹ ∂ᵀ c ∂ (T B)` (transposes in the matrix units, `∂ᵀ` by the
  incidence signs, `curlC_eq_sum_curl_single_smul`); Bałaban's `δV/δA′` is `n f`
  (`Matrix.apply_eq_sum_trace_mul_sum_single` is the Riesz form of the trace pairing).
* `exists_hasFDerivAt_towerFlatAction_sub_trace`: at the carrier's objects (the layered space,
  `towerFlatVariationalH`, the plaquettes contained in `Ω 0`) for every `D` differentiable at
  `A′`; `exists_hasFDerivAt_towerFlatLinearizingMap_action`: at `D = towerFlatLinearizingMap`
  on the ball of `towerFlatLinearizingMap_spec` (constants from that statement alone); witness of
  the ball hypothesis at a nonzero field: `exists_mem_ball_ne_zero_layerCurlScaling`.

NOT yet here (owed, Divergences CMP102b-P4-C4): the Hermitian clause (`f(b)` Hermitian at Hermitian
`A′`; it needs `D` to map Hermitian fields to Hermitian data, for the definition the star
equivariance of the chart and a real `H`), the bound `V = O(‖A′‖³)` itself (with
`‖H D(A′)‖ ≤ ‖H‖ K₂ ‖A′‖²`), and the bounds (88)–(98). For `Ω₀` a proper subset of the torus `H` is
the torus-geometry operator (E2-ROUTE); the averaging is `contourFamily` (CMP 109 (0.4); DATA-ID).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] (e : ι → X)

/-! ### The quadratic part of the action at the trivial background -/

section Quadratic

variable [Fintype X] [Fintype ι] [LinearOrder ι]

/-- **The quadratic part of one holomorphic plaquette term at `U₀ = 1`** (CMP 102b (24)–(26),
B.md:23–35, on `𝔤^c`, :61): for a trace `τ` and any field `Z`, with `U = exp (i Z)`,
`‖τ 1 - (τ U(∂p) + τ U(∂p)⁻¹) / 2 - τ (F_p²) / 2‖ ≤ ‖τ‖ (4‖Z‖)³ e^{4‖Z‖} / 6`,
`F_p = curlC e Z p`: the degree-1 parts cancel and the degree-2 part is `½ τ (F_p²)`. -/
theorem norm_wilsonTerm_sub_half_trace_curlC_sq_le (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    ‖τ 1 - (τ ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) +
        τ (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)) / 2 -
      τ (curlC e Z p * curlC e Z p) / 2‖ ≤
      ‖τ‖ * ((4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6) := by
  have hcoe (w : List (ι × Bool)) : ((pathHolonomy e (expField Z) p.site w : Aˣ) : A) =
      ((pathGens e Z p.site w).map NormedSpace.exp).prod := by
    have h := coe_pathHolonomy_expField_smul e Z 1 p.site w
    rw [one_smul] at h
    rw [h, List.expProd]
    simp only [one_smul]
  have h1 : ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) =
      ((pathGens e Z p.site (plaquetteWord p)).map NormedSpace.exp).prod := by
    rw [plaquetteHolonomy_eq_pathHolonomy, hcoe]
  have h2 : (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A) =
      ((pathGens e Z p.site (FreeGroup.invRev (plaquetteWord p))).map
        NormedSpace.exp).prod := by
    rw [plaquetteHolonomy_inv_eq_pathHolonomy, hcoe]
  have hsum := sum_pathGens_invRev_plaquetteWord e Z p
  have hsec := wilsonSecond_eq e τ hτ Z p
  set P := pathGens e Z p.site (plaquetteWord p) with hP
  set P' := pathGens e Z p.site (FreeGroup.invRev (plaquetteWord p)) with hP'
  set R : List A → A := fun Xs ↦
    (Xs.map NormedSpace.exp).prod - 1 - Xs.sum - (2 : ℝ)⁻¹ • List.expProdDeriv₂ Xs with hR
  have hdec (Xs : List A) : (Xs.map NormedSpace.exp).prod =
      1 + Xs.sum + (2 : ℝ)⁻¹ • List.expProdDeriv₂ Xs + R Xs := by
    simp only [hR]
    abel
  have hs2 (a : A) : τ ((2 : ℝ)⁻¹ • a) = (2 : ℂ)⁻¹ * τ a := by
    rw [ContinuousLinearMap.map_smul_of_tower, Complex.real_smul]
    push_cast
    ring
  have key : τ 1 - (τ ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) +
        τ (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)) / 2 -
      τ (curlC e Z p * curlC e Z p) / 2 = -(τ (R P) + τ (R P')) / 2 := by
    rw [h1, h2, ← hsec, hdec P, hdec P']
    simp only [map_add, hs2, hsum, map_neg]
    ring
  have hB (Xs : List A) (hXs : (Xs.map (‖·‖)).sum ≤ 4 * ‖Z‖) :
      ‖R Xs‖ ≤ (4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6 := by
    have h0 : 0 ≤ (Xs.map (‖·‖)).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hr
      exact norm_nonneg g
    have hT := List.norm_prod_exp_sub_taylor_le Xs
    have hE := Real.exp_sub_sum_range_le_pow_mul_exp 3 h0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.reduceMul, Nat.cast_ofNat] at hE
    refine hT.trans ?_
    calc Real.exp (Xs.map (‖·‖)).sum - 1 - (Xs.map (‖·‖)).sum - (Xs.map (‖·‖)).sum ^ 2 / 2
        ≤ (Xs.map (‖·‖)).sum ^ 3 * Real.exp (Xs.map (‖·‖)).sum / 6 := by linarith
      _ ≤ (4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6 := by gcongr
  have hlen (w : List (ι × Bool)) (hw : w.length = 4) :
      ((pathGens e Z p.site w).map (‖·‖)).sum ≤ 4 * ‖Z‖ := by
    have := sum_norm_pathGens_le e Z p.site w fun l _ ↦ norm_le_pi_norm Z l
    rwa [hw, Nat.cast_ofNat] at this
  have hRP := hB P (hlen _ rfl)
  have hRP' := hB P' (hlen _ (by rw [FreeGroup.invRev_length]; rfl))
  rw [key]
  calc ‖-(τ (R P) + τ (R P')) / 2‖ ≤ (‖τ‖ * ‖R P‖ + ‖τ‖ * ‖R P'‖) / 2 := by
        rw [norm_div, norm_neg, Complex.norm_two]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (τ.le_opNorm _) (τ.le_opNorm _))
    _ ≤ (‖τ‖ * ((4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6) +
          ‖τ‖ * ((4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6)) / 2 := by gcongr
    _ = ‖τ‖ * ((4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6) := by ring

/-- **The quadratic part of the action at `U₀ = 1` is `½⟨Z, ∂*∂Z⟩`** (CMP 102b (26) and (157) at
the trivial background, B.md:35, F.md:91, on `𝔤^c`, B.md:61): for a trace `τ`, plaquette weights
`c` and every complex field `Z`,
`‖𝒜(Z) - ∑_p c_p τ (F_p²) / 2‖ ≤ (∑_p ‖c_p‖) ‖τ‖ (4‖Z‖)³ e^{4‖Z‖} / 6`,
`𝒜 = weightedWilsonActionC e τ c 1`, `F_p = curlC e Z p`. With `τ = n⁻¹ tr` and `c` the indicator
of the plaquettes contained in `Ω₀`, `∑_p c_p τ (F_p²) / 2` is the printed `½⟨Z, ∂*∂Z⟩`. -/
theorem norm_weightedWilsonActionC_one_sub_le {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : LatticePlaquette X ι → ℂ) (Z : LatticeLink X ι → A) :
    ‖weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) Z -
        ∑ p, c p * (τ (curlC e Z p * curlC e Z p) / 2)‖ ≤
      (∑ p, ‖c p‖) * (‖τ‖ * ((4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6)) := by
  rw [weightedWilsonActionC_flat, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_wilsonTerm_sub_half_trace_curlC_sq_le e τ hτ Z p)
    (norm_nonneg _)

end Quadratic

/-! ### The first variation of `V` -/

section Variation

variable [Fintype X] [Fintype ι] [LinearOrder ι]

/-- **The first variation of `V` of CMP 102b (157) at `U₀ = 1`** ((84), (90) at `J = 0`, D.md:67,
:111, F.md:91): for every map `D` differentiable at `B`, continuous linear `T` (the fields of the
space of `B`) and `H`, a trace `τ` and weights `c`, the functional
`V(B) = 𝒜(T(B - H D(B))) - ½ ∑_p c_p τ (curl (T B)(p)²)`, `𝒜 = weightedWilsonActionC e τ c 1`, has
a derivative `ℓ` at `B` with
`ℓ δ = 𝒜′(Z) (T (δ - H D′(B) δ)) - ∑_p c_p τ (curl (T δ)(p) curl (T B)(p))`, `Z = T(B - H D(B))`:
the chain rule of the change of variables for `𝒜` and the derivative of the quadratic form. -/
theorem exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub {Γ : Type*} [Group Γ]
    [MulAction Γ A] [IsScalarTower Γ A A] {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (c : LatticePlaquette X ι → ℂ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) {D : E → Y} {B : E}
    (hD : DifferentiableAt ℂ D B) :
    ∃ ℓ : E →L[ℂ] ℂ, HasFDerivAt (fun B ↦ weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)
        (T (B - H (D B))) - ∑ p, c p * (τ (curlC e (T B) p * curlC e (T B) p) / 2)) ℓ B ∧
      ∀ δ, ℓ δ = fderiv ℂ (weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ))
          (T (B - H (D B))) (T (δ - H (fderiv ℂ D B δ))) -
        ∑ p, c p * τ (curlC e (T δ) p * curlC e (T B) p) := by
  have hg : HasFDerivAt (fun B ↦ T (B - H (D B))) (T ∘L (1 - H ∘L fderiv ℂ D B)) B :=
    T.hasFDerivAt.comp B ((hasFDerivAt_id B).sub (H.hasFDerivAt.comp B hD.hasFDerivAt))
  have hW := ((analyticAt_weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)
    (T (B - H (D B)))).differentiableAt.hasFDerivAt).comp B hg
  set M : A →L[ℂ] A →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ A A ℂ τ) ∘L ContinuousLinearMap.mul ℂ A with hM
  have hMapp (x y : A) : M x y = τ (x * y) := rfl
  set Lp : LatticePlaquette X ι → E →L[ℂ] A := fun p ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticePlaquette X ι ↦ A) p) ∘L
      (curlCLM (A := A) e) ∘L T with hLp
  have hLapp (p : LatticePlaquette X ι) (x : E) : Lp p x = curlC e (T x) p := rfl
  have hq (p : LatticePlaquette X ι) : HasFDerivAt
      (fun B ↦ c p * (τ (curlC e (T B) p * curlC e (T B) p) / 2))
      ((c p / 2) • (M.precompR E (Lp p B) (Lp p) + M.precompL E (Lp p) (Lp p B))) B := by
    have h1 := (M.hasFDerivAt_of_bilinear ((Lp p).hasFDerivAt (x := B))
      ((Lp p).hasFDerivAt (x := B))).const_mul (c p / 2)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [hMapp, hLapp]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun p (_ : p ∈ Finset.univ) ↦ hq p
  refine ⟨_, hW.sub hsum, fun δ ↦ ?_⟩
  simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    one_apply_eq_self, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.precompL_apply, hMapp, hLapp, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hτ (curlC e (T B) p)]
  ring

end Variation

/-! ### The first variation in the trace pairing of matrix fields -/

section Trace

open scoped Matrix.Norms.L2Operator

variable [Fintype X] [DecidableEq X] [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **The curl as an incidence sum**: `curl w (p) = ∑_b ε(b, p) w(b)`, `ε(b, p) = curl (1_b)(p)` the
signed incidence of the link `b` in the boundary of `p`. -/
theorem curlC_eq_sum_curl_single_smul (w : LatticeLink X ι → Matrix n n ℂ)
    (p : LatticePlaquette X ι) :
    curlC e w p = ∑ b, curl e (Pi.single b (1 : ℂ)) p • w b := by
  have hs (b : LatticeLink X ι) :
      curl e (Pi.single b (w b)) p = curl e (Pi.single b (1 : ℂ)) p • w b := by
    simp only [curl_apply, add_smul, sub_smul, Pi.single_apply, ite_smul, one_smul, zero_smul]
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [curlC, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ ↦ hs b

/-- **The first variation of `V` of CMP 102b (157) at `U₀ = 1` in the trace pairing** ((84),
(90) at `J = 0`, D.md:67, :111; F.md:91): for `n × n` matrix fields, the normalised trace
`τ = n⁻¹ tr` of the source (B.md:35), weights `c`, a continuous linear equivalence `T` onto the
fields, `H` and every `D` differentiable at `B`, the functional
`V(B) = 𝒜(T(B - H D(B))) - ½ ∑_p c_p τ (curl (T B)(p)²)` has a derivative `ℓ` at `B` with
`ℓ δ = ∑_b tr ((T δ)(b) f(b))` and `f` in closed form:
`f(b) = ∑_{i,j} (𝒜′(Z)(E_{ij} at b) - 𝒜′(Z)(T H D′(B) T⁻¹ (E_{ij} at b))) E_{ji}
  - n⁻¹ ∑_p c_p ε(b, p) curl (T B)(p)`,
i.e. `f = (1 - 𝔇ᵀ Hᵀ) ∇𝒜(Z) - n⁻¹ ∂ᵀ c ∂ (T B)` with `𝔇 = D′(B)`, `Z = T(B - H D(B))`, the
transposes for the pairing `∑_b tr (A(b) B(b))` written in the matrix units `E_{ij}` (the kernel
entries) and `ε(b, p) = curl (1_b)(p)` the incidence sign. In Bałaban's normalised pairing
`n⁻¹ ∑_b tr` the functional derivative is `n f`. -/
theorem exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub_trace {Γ : Type*} [Group Γ]
    [MulAction Γ (Matrix n n ℂ)] [IsScalarTower Γ (Matrix n n ℂ) (Matrix n n ℂ)] {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (c : LatticePlaquette X ι → ℂ) (T : E ≃L[ℂ] (LatticeLink X ι → Matrix n n ℂ))
    (H : Y →L[ℂ] E) {D : E → Y} {B : E} (hD : DifferentiableAt ℂ D B) :
    ∃ ℓ : E →L[ℂ] ℂ, HasFDerivAt (fun B ↦ weightedWilsonActionC e
        ((Fintype.card n : ℂ)⁻¹ • traceCLM n) c (1 : LatticeLink X ι → Γ) (T (B - H (D B))) -
        ∑ p, c p * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (curlC e (T B) p * curlC e (T B) p) / 2)) ℓ B ∧
      ∀ δ, ℓ δ = ∑ b, ((T δ) b * (∑ i, ∑ j,
        (fderiv ℂ (weightedWilsonActionC e ((Fintype.card n : ℂ)⁻¹ • traceCLM n) c
            (1 : LatticeLink X ι → Γ)) (T (B - H (D B))) (Pi.single b (Matrix.single i j 1)) -
          fderiv ℂ (weightedWilsonActionC e ((Fintype.card n : ℂ)⁻¹ • traceCLM n) c
            (1 : LatticeLink X ι → Γ)) (T (B - H (D B)))
            (T (H (fderiv ℂ D B (T.symm (Pi.single b (Matrix.single i j 1))))))) •
          Matrix.single j i 1 -
        (Fintype.card n : ℂ)⁻¹ • ∑ p, (c p * curl e (Pi.single b (1 : ℂ)) p) •
          curlC e (T B) p)).trace := by
  set τ : Matrix n n ℂ →L[ℂ] ℂ := (Fintype.card n : ℂ)⁻¹ • traceCLM n with hτdef
  have hτapp (a : Matrix n n ℂ) : τ a = (Fintype.card n : ℂ)⁻¹ * a.trace := rfl
  have hτ (a b : Matrix n n ℂ) : τ (a * b) = τ (b * a) := by
    rw [hτapp, hτapp, Matrix.trace_mul_comm]
  obtain ⟨ℓ, hℓ, hℓδ⟩ := exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub e
    (Γ := Γ) τ hτ c (T : E →L[ℂ] (LatticeLink X ι → Matrix n n ℂ)) H hD
  refine ⟨ℓ, hℓ, fun δ ↦ ?_⟩
  rw [hℓδ δ]
  simp only [ContinuousLinearEquiv.coe_coe]
  set W' := fderiv ℂ (weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)) (T (B - H (D B)))
    with hW'
  set φ : (LatticeLink X ι → Matrix n n ℂ) →L[ℂ] ℂ :=
    W' - W' ∘L (T : E →L[ℂ] (LatticeLink X ι → Matrix n n ℂ)) ∘L H ∘L fderiv ℂ D B ∘L
      (T.symm : (LatticeLink X ι → Matrix n n ℂ) →L[ℂ] E) with hφ
  have hφapp (w : LatticeLink X ι → Matrix n n ℂ) :
      φ w = W' w - W' (T (H (fderiv ℂ D B (T.symm w)))) := rfl
  have h1 : W' (T (δ - H (fderiv ℂ D B δ))) = φ (T δ) := by
    rw [hφapp, ContinuousLinearEquiv.symm_apply_apply, map_sub, map_sub]
  have h2 := Matrix.apply_eq_sum_trace_mul_sum_single (φ : _ →ₗ[ℂ] ℂ) (T δ)
  simp only [ContinuousLinearMap.coe_coe] at h2
  have h3 : ∑ p, c p * τ (curlC e (T δ) p * curlC e (T B) p) =
      ∑ b, ((T δ) b * ((Fintype.card n : ℂ)⁻¹ • ∑ p, (c p * curl e (Pi.single b (1 : ℂ)) p) •
        curlC e (T B) p)).trace := by
    simp only [hτapp, curlC_eq_sum_curl_single_smul e (T δ), Finset.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [h1, h2, h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [hφapp, Matrix.mul_sub, Matrix.trace_sub]

end Trace

/-! ### At the carrier's objects of CMP 102b (157) at `U₀ = 1` -/

section Tower

open scoped Matrix.Norms.L2Operator
open Metric

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

open Classical in
/-- **The first variation of `V` of CMP 102b (157) at `U₀ = 1`, at the carrier's objects, for every
linearising map `D`** ((84), (90) at `J = 0`, D.md:67, :111; F.md:87–93): on the layered space
`ScaledSup (layerCurlScaling …)` of `n × n` matrix fields of the finest torus, with the source `H`
(`towerFlatVariationalH`), the plaquettes contained in `Ω₀ = Ω 0` (`c_p = 1` iff the corners of
`p` lie in `Ω₀`, the plaquettes of `domainWilsonAction`), the normalised trace and the flat
background, for EVERY map `D` differentiable at `A′` (in particular every `D` with the printed
properties: analytic on a ball containing `A′`),
`V(A′) = 𝒜(A′ - H D(A′)) - ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl A′(p)²)` has a derivative `ℓ` at `A′` with
`ℓ δ = ∑_b tr (δ(b) f(b))`, `f = (1 - 𝔇ᵀ Hᵀ) ∇𝒜(A′ - H D(A′)) - n⁻¹ ∂ᵀ c ∂ A′` in the matrix
units (`exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub_trace`). Bałaban's `δV/δA′` (for
his normalised pairing) is `n f`. For `Ω₀` a proper subset of the torus `H` is that of the torus
geometry (Divergences E2-ROUTE). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace (N K : ℕ) [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι)
    (D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → Matrix n n ℂ)
    {A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)} (hD : DifferentiableAt ℂ D A') :
    ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ, HasFDerivAt
      (fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o (D B))) -
        ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
            curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
      ∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * (∑ i, ∑ j,
        (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
            (ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o (D A')))
            (Pi.single b (Matrix.single i j (1 : ℂ))) -
          fderiv ℂ (weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
            (ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o (D A')))
            (ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o (fderiv ℂ D A'
              (ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω)
                (Pi.single b (Matrix.single i j (1 : ℂ)))))))) • Matrix.single j i (1 : ℂ) -
        (Fintype.card n : ℂ)⁻¹ • ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          ((if p.corners (Pi.single · 1) ⊆
            (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0) *
          curl (Pi.single · 1) (Pi.single b (1 : ℂ)) p) •
          curlC (Pi.single · 1) (ScaledSup.toFun A') p)).trace :=
  exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub_trace (Pi.single · 1) _
    (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω))
    (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) hD

open Classical in
/-- **The first variation of `V` of CMP 102b (157) at `U₀ = 1` with `D` the definition**
(`towerFlatLinearizingMap`; (84), (90) at `J = 0`, D.md:67, :111; F.md:87–93): with the radius
`a₃` of `towerFlatLinearizingMap_spec` (depending on `d`, `L`, `n` only), for every volume, depth,
domain sequence separated by `ϱ ≥ ϱ₀`, axial order and every `A′` in the layered ball of radius
`a₃`, `V(A′) = 𝒜(A′ - H D(A′)) - ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl A′(p)²)` has a derivative `ℓ` at `A′`
with `ℓ δ = ∑_b tr (δ(b) f(b))`, `f` the closed form of
`exists_hasFDerivAt_towerFlatAction_sub_trace`. Witness of the ball hypothesis at a nonzero
field: `exists_mem_ball_ne_zero_layerCurlScaling`. -/
theorem exists_hasFDerivAt_towerFlatLinearizingMap_action [Nonempty ι] (hL : 2 ≤ L) :
    ∃ a₃ > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a₃,
      ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ, HasFDerivAt
        (fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
              (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
          ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
        ∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * (∑ i, ∑ j,
          (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
              (ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o A')))
              (Pi.single b (Matrix.single i j (1 : ℂ))) -
            fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
              (ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o A')))
              (ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (fderiv ℂ (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o) A'
                  (ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω)
                    (Pi.single b (Matrix.single i j (1 : ℂ)))))))) • Matrix.single j i (1 : ℂ) -
          (Fintype.card n : ℂ)⁻¹ • ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            ((if p.corners (Pi.single · 1) ⊆
              (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0) *
            curl (Pi.single · 1) (Pi.single b (1 : ℂ)) p) •
            curlC (Pi.single · 1) (ScaledSup.toFun A') p)).trace := by
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱ₀, -, hspec⟩ :=
    towerFlatLinearizingMap_spec (ι := ι) (Matrix n n ℂ) L hL
  refine ⟨a₃, ha₃, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' ↦ ?_⟩
  exact exists_hasFDerivAt_towerFlatAction_sub_trace N K Ω o _
    ((hspec ϱ hϱ N K Mc Ω hΩ hN o ho ho').1 A' hA').differentiableAt

/-- **Witness of the ball hypothesis at a nonzero field**: for nonempty colours, every radius
`a > 0` and every layered space of `n × n` matrix fields on a torus, the ball of radius `a`
contains a nonzero field (a multiple of the constant field `1`). -/
theorem exists_mem_ball_ne_zero_layerCurlScaling [Nonempty n] (N K : ℕ) [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) [Nonempty ι] {a : ℝ} (ha : 0 < a) :
    ∃ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a, A' ≠ 0 := by
  set v : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) :=
    ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω) fun _ ↦ 1 with hv
  have hv0 : v ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg ScaledSup.toFun h)
      ⟨0, Classical.arbitrary ι⟩
    simp only [hv, ScaledSup.toFun_ofFun, ScaledSup.toFun_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨((a / (2 * ‖v‖) : ℝ) : ℂ) • v, ?_, smul_ne_zero (by
    exact_mod_cast (div_pos ha (by positivity)).ne') hv0⟩
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc a / (2 * ‖v‖) * ‖v‖ = a / 2 := by field_simp
    _ < a := by linarith

end Tower

end LatticeGauge
