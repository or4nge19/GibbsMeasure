/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.StressDensity
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.WeightedWilson

/-!
# The small-curvature expansion of the lattice stress density at second order

The stress density `𝔰_{στ}(p)` (`StressDensity.lean`) of the matrix gauge field `exp (i t h)`,
`h` a field of `n × n` matrices, for generators `Y_b` with `Re tr Y_b = 0`: the colour components
`w_b` and the displacement vectors `u_b` vanish at `t = 0`, so `𝔰 = ∑ u_b w_b` is of second order,
and its second derivative at `t = 0` is `2 ∑ u̇_b ẇ_b`:

* the holonomy of a plaquette `q` read from its boundary link `j`, at `exp (i t h)`, is the product
  of exponentials `expProd (holonomyGens h q j) t` (`coe_holonomyAt_expField_smul`), whose
  generators sum to `± i curl h (q)`, `+` from the two links traversed forwards and `-` from the
  two traversed backwards (`sum_holonomyGens`; `curlC_eq_boundarySum` writes the curl through
  the boundary links);
* `ẇ_b(ℓ, q) = -∑_{j, ∂_j q = ℓ} Re tr (Y_b · (generators of j summed))` (`colourComponentDot`), the
  first derivative of the colour component (`hasDerivAt_colourComponent_expField`,
  `colourComponentDeriv_zero`);
* **the expansion** (`deriv_deriv_stressDensity_expField`):
  `∂_t² 𝔰_{στ}(p)(exp (i t h)) |₀ = 2 ∑_{ℓ ⊂ ∂p} a⁻¹ (x_ℓ - x_p)_σ ∑_b u̇_b(ℓ, τ) ẇ_b(ℓ, p)`,
  `u̇_b(ℓ, τ) = -½ (ẇ_b(ℓ, p(ℓ, τ)) - ẇ_b(ℓ, p(ℓ, -τ)))`.

This is the stress-density half of the small-curvature expansion that [CA] cites in the proof of
Lemma 10.4:lem-coefficient-bounds (iii) (`𝔰_{σρ}(p) = η⁴ F_{ρμ} · F_{σμ} + …`); the plaquette-action
half is `fderiv_fderiv_weightedWilsonActionC_zero_apply`. [CA] states no such lemma: the reference
"the small-curvature expansion lemma for the plaquette action and the lattice stress tensor"
(raw_III, 90641–90646) has no target in the account.
-/

@[expose] public section

noncomputable section

open Complex Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {X ι n B : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [Fintype n]
  [DecidableEq n] [Fintype B] (e : ι → X)

/-! ### The holonomies of `exp (i t h)` read from the boundary links -/

namespace LatticePlaquette

/-- The generators of the holonomy of `q` read from its boundary link `j` at `exp (i h)`: `i h`
on the links traversed forwards, `-i h` on those traversed backwards, in the order of the loop. -/
def holonomyGens (h : LatticeLink X ι → Matrix n n ℂ) (q : LatticePlaquette X ι) :
    Fin 4 → List (Matrix n n ℂ)
  | 0 => [I • h (q.boundaryLink e 0), I • h (q.boundaryLink e 1), -(I • h (q.boundaryLink e 2)),
      -(I • h (q.boundaryLink e 3))]
  | 1 => [I • h (q.boundaryLink e 1), -(I • h (q.boundaryLink e 2)),
      -(I • h (q.boundaryLink e 3)), I • h (q.boundaryLink e 0)]
  | 2 => [I • h (q.boundaryLink e 2), -(I • h (q.boundaryLink e 1)),
      -(I • h (q.boundaryLink e 0)), I • h (q.boundaryLink e 3)]
  | 3 => [I • h (q.boundaryLink e 3), I • h (q.boundaryLink e 2),
      -(I • h (q.boundaryLink e 1)), -(I • h (q.boundaryLink e 0))]

omit [DecidableEq X] [Fintype n] [DecidableEq n] in
theorem I_smul_real_smul (t : ℝ) (a : Matrix n n ℂ) : I • (t • a) = t • (I • a) :=
  smul_comm I t a

omit [DecidableEq X] in
/-- **The holonomy of `exp (i t h)` read from a boundary link is a product of exponentials.** -/
theorem coe_holonomyAt_expField_smul (h : LatticeLink X ι → Matrix n n ℂ) (t : ℝ)
    (q : LatticePlaquette X ι) (j : Fin 4) :
    ((q.holonomyAt e (expField (t • h)) j : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      List.expProd (q.holonomyGens e h j) t := by
  fin_cases j <;>
    simp only [holonomyAt, holonomyGens, List.expProd, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Units.val_mul, coe_expField, coe_expField_inv,
      Pi.smul_apply, I_smul_real_smul, smul_neg, mul_assoc]

/-- The sum of the plaquette field around `∂q`, `h(ℓ₀) + h(ℓ₁) - h(ℓ₂) - h(ℓ₃)`. -/
def boundarySum (h : LatticeLink X ι → Matrix n n ℂ) (q : LatticePlaquette X ι) : Matrix n n ℂ :=
  h (q.boundaryLink e 0) + h (q.boundaryLink e 1) - h (q.boundaryLink e 2) -
    h (q.boundaryLink e 3)

/-- The orientation of the boundary link `j`: `+1` on the two links traversed forwards, `-1` on the
two traversed backwards. -/
def linkSign : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1

omit [DecidableEq X] [Fintype n] [DecidableEq n] in
/-- **The generators of the holonomy read from `j` sum to `± i` times the boundary sum.** -/
theorem sum_holonomyGens (h : LatticeLink X ι → Matrix n n ℂ) (q : LatticePlaquette X ι)
    (j : Fin 4) :
    (q.holonomyGens e h j).sum = (linkSign j : ℂ) • (I • q.boundarySum e h) := by
  fin_cases j <;> simp [holonomyGens, linkSign, boundarySum, smul_sub] <;> abel

omit [DecidableEq X] in
/-- The holomorphic curl is the boundary sum. -/
theorem curlC_eq_boundarySum (h : LatticeLink X ι → Matrix n n ℂ) (q : LatticePlaquette X ι) :
    curlC e h q = q.boundarySum e h := by
  simp only [curlC_eq_pathGens, plaquetteWord, pathGens, stepGen, stepTarget, boundarySum,
    boundaryLink,
    List.sum_cons, List.sum_nil, ite_true, Bool.false_eq_true, ite_false]
  have h1 : q.site + e q.dir1 + e q.dir2 - e q.dir1 = q.site + e q.dir2 := by abel
  have h2 : q.site + e q.dir2 - e q.dir2 = q.site := by abel
  simp only [h1, h2, smul_add, smul_neg, add_zero, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  abel

end LatticePlaquette

/-! ### The first derivatives of the colour components -/

/-- The real functional `M ↦ -Re tr (Y M)`. -/
def colourFunctional (Y : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  -(Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ ∘L
    (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) Y).restrictScalars ℝ)

theorem colourFunctional_apply (Y M : Matrix n n ℂ) :
    colourFunctional Y M = -(trace (Y * M)).re :=
  rfl

/-- The colour component of `exp (i t h)` as a sum of functionals of products of exponentials. -/
theorem colourComponent_expField_smul (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι)
    (q : LatticePlaquette X ι) (h : LatticeLink X ι → Matrix n n ℂ) (t : ℝ) :
    q.colourComponent e (Units.coeHom (Matrix n n ℂ)) Y ℓ (expField (t • h)) =
      ∑ j : Fin 4, if q.boundaryLink e j = ℓ then
        colourFunctional Y (List.expProd (q.holonomyGens e h j) t) else 0 := by
  simp only [LatticePlaquette.colourComponent, Units.coeHom_apply,
    LatticePlaquette.coe_holonomyAt_expField_smul, colourFunctional_apply]

/-- **The first derivative of a colour component at `t = 0`**:
`ẇ_Y(ℓ, q) = -∑_{j, ∂_j q = ℓ} Re tr (Y · (generators of j summed))`. -/
def colourComponentDot (h : LatticeLink X ι → Matrix n n ℂ) (Y : Matrix n n ℂ)
    (ℓ : LatticeLink X ι) (q : LatticePlaquette X ι) : ℝ :=
  ∑ j : Fin 4, if q.boundaryLink e j = ℓ then
    colourFunctional Y (q.holonomyGens e h j).sum else 0

/-- The derivative of the colour component along the line `exp (i t h)`. -/
def colourComponentDeriv (h : LatticeLink X ι → Matrix n n ℂ) (Y : Matrix n n ℂ)
    (ℓ : LatticeLink X ι) (q : LatticePlaquette X ι) (t : ℝ) : ℝ :=
  ∑ j : Fin 4, if q.boundaryLink e j = ℓ then
    colourFunctional Y (List.expProdDeriv (q.holonomyGens e h j) t) else 0

/-- The second derivative of the colour component at `t = 0`. -/
def colourComponentDeriv₂ (h : LatticeLink X ι → Matrix n n ℂ) (Y : Matrix n n ℂ)
    (ℓ : LatticeLink X ι) (q : LatticePlaquette X ι) : ℝ :=
  ∑ j : Fin 4, if q.boundaryLink e j = ℓ then
    colourFunctional Y (List.expProdDeriv₂ (q.holonomyGens e h j)) else 0

theorem hasDerivAt_colourComponent_expField (h : LatticeLink X ι → Matrix n n ℂ)
    (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (q : LatticePlaquette X ι) (t : ℝ) :
    HasDerivAt (fun t ↦ q.colourComponent e (Units.coeHom (Matrix n n ℂ)) Y ℓ
      (expField (t • h))) (colourComponentDeriv e h Y ℓ q t) t := by
  simp only [colourComponent_expField_smul, colourComponentDeriv]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  split_ifs
  · exact (colourFunctional Y).hasFDerivAt.comp_hasDerivAt t (List.hasDerivAt_expProd _ t)
  · exact hasDerivAt_const t 0

theorem hasDerivAt_colourComponentDeriv_zero (h : LatticeLink X ι → Matrix n n ℂ)
    (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (q : LatticePlaquette X ι) :
    HasDerivAt (colourComponentDeriv e h Y ℓ q) (colourComponentDeriv₂ e h Y ℓ q) 0 := by
  unfold colourComponentDeriv colourComponentDeriv₂
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  split_ifs
  · exact (colourFunctional Y).hasFDerivAt.comp_hasDerivAt 0
      (List.hasDerivAt_expProdDeriv_zero _)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem colourComponentDeriv_zero (h : LatticeLink X ι → Matrix n n ℂ) (Y : Matrix n n ℂ)
    (ℓ : LatticeLink X ι) (q : LatticePlaquette X ι) :
    colourComponentDeriv e h Y ℓ q 0 = colourComponentDot e h Y ℓ q := by
  simp [colourComponentDeriv, colourComponentDot]

/-- **The colour components vanish at the flat field** for a generator with `Re tr Y = 0`. -/
theorem colourComponent_expField_zero (Y : Matrix n n ℂ) (hY : (trace Y).re = 0)
    (ℓ : LatticeLink X ι) (q : LatticePlaquette X ι) (h : LatticeLink X ι → Matrix n n ℂ) :
    q.colourComponent e (Units.coeHom (Matrix n n ℂ)) Y ℓ (expField ((0 : ℝ) • h)) = 0 := by
  rw [colourComponent_expField_smul]
  refine sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · rw [List.expProd_zero, colourFunctional_apply, mul_one, hY, neg_zero]
  · rfl

/-! ### The product rule at a double zero -/

/-- **The second derivative of a product of two functions vanishing at `0`** is `2 f′(0) g′(0)`. -/
theorem hasDerivAt_deriv_mul_of_eq_zero {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hf' : HasDerivAt f' a 0) (hg' : HasDerivAt g' b 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun t ↦ f' t * g t + f t * g' t) (2 * (f' 0 * g' 0)) 0 := by
  have h := (hf'.mul (hg 0)).add ((hf 0).mul hg')
  rw [hf0, hg0] at h
  convert h using 1
  ring

/-! ### The displacement vectors and the stress density along the line -/

section Line

variable (h : LatticeLink X ι → Matrix n n ℂ)

/-- The derivative of the displacement vector along the line `exp (i t h)`. -/
def displacementDeriv (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (τ : ι) (t : ℝ) : ℝ :=
  if hd : ℓ.dir = τ then 0
  else -(colourComponentDeriv e h Y ℓ (ℓ.plaquettePos τ hd) t -
    colourComponentDeriv e h Y ℓ (ℓ.plaquetteNeg e τ hd) t) / 2

/-- The second derivative of the displacement vector at `t = 0`. -/
def displacementDeriv₂ (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (τ : ι) : ℝ :=
  if hd : ℓ.dir = τ then 0
  else -(colourComponentDeriv₂ e h Y ℓ (ℓ.plaquettePos τ hd) -
    colourComponentDeriv₂ e h Y ℓ (ℓ.plaquetteNeg e τ hd)) / 2

/-- **The first derivative of the displacement vector at `t = 0`**:
`u̇_Y(ℓ, τ) = -½ (ẇ_Y(ℓ, p(ℓ, τ)) - ẇ_Y(ℓ, p(ℓ, -τ)))`. -/
def displacementDot (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (τ : ι) : ℝ :=
  if hd : ℓ.dir = τ then 0
  else -(colourComponentDot e h Y ℓ (ℓ.plaquettePos τ hd) -
    colourComponentDot e h Y ℓ (ℓ.plaquetteNeg e τ hd)) / 2

theorem hasDerivAt_displacementVector_expField (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι)
    (τ : ι) (t : ℝ) :
    HasDerivAt (fun t ↦ displacementVector e (Units.coeHom (Matrix n n ℂ)) Y ℓ τ
      (expField (t • h))) (displacementDeriv e h Y ℓ τ t) t := by
  unfold displacementVector displacementDeriv
  split_ifs with hd
  · exact hasDerivAt_const t 0
  · exact (((hasDerivAt_colourComponent_expField e h Y ℓ _ t).sub
      (hasDerivAt_colourComponent_expField e h Y ℓ _ t)).neg).div_const 2

theorem hasDerivAt_displacementDeriv_zero (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (τ : ι) :
    HasDerivAt (displacementDeriv e h Y ℓ τ) (displacementDeriv₂ e h Y ℓ τ) 0 := by
  have hfun : displacementDeriv e h Y ℓ τ = fun t ↦ if hd : ℓ.dir = τ then 0
      else -(colourComponentDeriv e h Y ℓ (ℓ.plaquettePos τ hd) t -
        colourComponentDeriv e h Y ℓ (ℓ.plaquetteNeg e τ hd) t) / 2 := rfl
  rw [hfun]
  unfold displacementDeriv₂
  split_ifs with hd
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact (((hasDerivAt_colourComponentDeriv_zero e h Y ℓ _).sub
      (hasDerivAt_colourComponentDeriv_zero e h Y ℓ _)).neg).div_const 2

theorem displacementDeriv_zero (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (τ : ι) :
    displacementDeriv e h Y ℓ τ 0 = displacementDot e h Y ℓ τ := by
  simp only [displacementDeriv, displacementDot, colourComponentDeriv_zero]

theorem displacementVector_expField_zero (Y : Matrix n n ℂ) (hY : (trace Y).re = 0)
    (ℓ : LatticeLink X ι) (τ : ι) :
    displacementVector e (Units.coeHom (Matrix n n ℂ)) Y ℓ τ (expField ((0 : ℝ) • h)) = 0 := by
  unfold displacementVector
  split_ifs
  · rfl
  · rw [colourComponent_expField_zero e Y hY, colourComponent_expField_zero e Y hY]
    simp

/-- **The small-curvature expansion of the stress density at second order**: for generators with
`Re tr Y_b = 0`, along the line `exp (i t h)`,
`∂_t² 𝔰_{στ}(p) |₀ = 2 ∑_{ℓ ⊂ ∂p} a⁻¹ (x_ℓ - x_p)_σ ∑_b u̇_b(ℓ, τ) ẇ_b(ℓ, p)`. -/
theorem deriv_deriv_stressDensity_expField (Y : B → Matrix n n ℂ)
    (hY : ∀ b, (trace (Y b)).re = 0) (p : LatticePlaquette X ι) (σ τ : ι) :
    deriv (deriv fun t : ℝ ↦ stressDensity e (Units.coeHom (Matrix n n ℂ)) Y p σ τ
        (expField (t • h))) 0 =
      2 * ∑ k : Fin 4, p.linkOffset k σ * ∑ b, displacementDot e h (Y b) (p.boundaryLink e k) τ *
        colourComponentDot e h (Y b) (p.boundaryLink e k) p := by
  -- the first derivative, at every `t`
  set D1 : ℝ → ℝ := fun t ↦ ∑ k : Fin 4, p.linkOffset k σ * ∑ b,
    (displacementDeriv e h (Y b) (p.boundaryLink e k) τ t *
        p.colourComponent e (Units.coeHom (Matrix n n ℂ)) (Y b) (p.boundaryLink e k)
          (expField (t • h)) +
      displacementVector e (Units.coeHom (Matrix n n ℂ)) (Y b) (p.boundaryLink e k) τ
          (expField (t • h)) *
        colourComponentDeriv e h (Y b) (p.boundaryLink e k) p t) with hD1
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ stressDensity e (Units.coeHom (Matrix n n ℂ)) Y p σ τ
      (expField (t • h))) (D1 t) t := by
    simp only [stressDensity, elementaryDensity, hD1]
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun b _ ↦ ?_)
    exact (hasDerivAt_displacementVector_expField e h (Y b) _ τ t).mul
      (hasDerivAt_colourComponent_expField e h (Y b) _ p t)
  have hderiv : deriv (fun t : ℝ ↦ stressDensity e (Units.coeHom (Matrix n n ℂ)) Y p σ τ
      (expField (t • h))) = D1 := funext fun t ↦ (hd t).deriv
  rw [hderiv]
  refine HasDerivAt.deriv ?_
  have hsum : HasDerivAt D1 (∑ k : Fin 4, p.linkOffset k σ * ∑ b,
      2 * (displacementDeriv e h (Y b) (p.boundaryLink e k) τ 0 *
        colourComponentDeriv e h (Y b) (p.boundaryLink e k) p 0)) 0 := by
    simp only [hD1]
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun b _ ↦ ?_)
    exact hasDerivAt_deriv_mul_of_eq_zero
      (fun t ↦ hasDerivAt_displacementVector_expField e h (Y b) _ τ t)
      (fun t ↦ hasDerivAt_colourComponent_expField e h (Y b) _ p t)
      (hasDerivAt_displacementDeriv_zero e h (Y b) _ τ)
      (hasDerivAt_colourComponentDeriv_zero e h (Y b) _ p)
      (displacementVector_expField_zero e h (Y b) (hY b) _ τ)
      (colourComponent_expField_zero e (Y b) (hY b) _ p h)
  convert hsum using 1
  simp only [displacementDeriv_zero, colourComponentDeriv_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end Line

end LatticeGauge
