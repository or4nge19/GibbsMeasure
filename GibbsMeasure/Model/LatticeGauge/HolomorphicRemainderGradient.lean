/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicActionSplitAt
public import GibbsMeasure.Model.LatticeGauge.HolomorphicCubicGradient
public import GibbsMeasure.Model.LatticeGauge.HolomorphicQuarticGradient
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.HomogeneousRemainder

/-!
# The derivative of the cubic remainder of the holomorphic Wilson action

T. Bałaban, CMP 102 (1985), 277, (39), (90)–(96), pp. 284, 291–292: at a unitary background `W`
of any flux and a complex field `Z`, the derivative of the Taylor remainder of order three of the
action of a plaquette set, `f(Z) = 𝒜′(Z) - 𝒜′(0) - 𝒜″(0) Z`, is minus the sum of the derivatives
of the flat-form cubic of the covariant generators `F₃` (the commutator terms (91)–(96)), of the
cubic part carrying `W_p - 1` and of the part of degree `≥ 4`. The generators are transported from
the base site of the plaquette (the carrier's cut); the last two parts together are the remainder
of the split (39) at that cut. The print orders the generators from the opposite corner,
(24)–(25).

* `fderiv_weightedWilsonActionC_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq`: the identity;
* `norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil`: the derivative of the
  cubic part carrying `W_p - 1` at one link, on a local stencil;
* `norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil`: the derivative of the cubic
  Taylor remainder of the action at one link, on a local stencil (and its case `P = univ`);
* `norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil`: the
  derivative of the remainder of (39) at the carrier's cut, of order `(δ + a) a²` per link.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [LinearOrder ι] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- The plaquette half-sums of the homogeneous parts `T_{k+1} - T_k` of the covariant
generators, with factors `B_p`, `B′_p`, are homogeneous of degree `k` over `ℂ`. -/
theorem sum_halfSum_expProdTaylor_succ_sub_mul_smul (τ : A →L[ℂ] ℂ)
    (P : Finset (LatticePlaquette X ι)) (B B' : LatticePlaquette X ι → A) (k : ℕ) (s : ℂ)
    (Z : LatticeLink X ι → A) :
    ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor (k + 1) ((covPathGens e W (s • Z) p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor k ((covPathGens e W (s • Z) p.site
            (squareWord p)).map (Complex.I • ·))) * B p) +
        τ (B' p * (List.expProdTaylor (k + 1) ((covPathGens e W (s • Z) p.site
          (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor k
            ((covPathGens e W (s • Z) p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·))))) =
      s ^ k • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor (k + 1) ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor k ((covPathGens e W Z p.site
              (squareWord p)).map (Complex.I • ·))) * B p) +
          τ (B' p * (List.expProdTaylor (k + 1) ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor k
              ((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·))))) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : (covPathGens e W (s • Z) p.site (squareWord p)).map (Complex.I • ·) =
      ((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map (s • ·) := by
    rw [covPathGens_smul, List.map_map, List.map_map]
    exact List.map_congr_left fun g _ ↦ smul_comm _ _ _
  have h2 : (covPathGens e W (s • Z) p.site (squareWord p)).reverse.map ((-Complex.I) • ·) =
      ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·)).map
        (s • ·) := by
    rw [covPathGens_smul, List.map_reverse, List.map_reverse, List.map_reverse, List.map_map,
      List.map_map]
    exact congrArg List.reverse (List.map_congr_left fun g _ ↦ smul_comm _ _ _)
  rw [h1, h2, List.expProdTaylor_succ_sub_map_smul s k,
    List.expProdTaylor_succ_sub_map_smul s k, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The plaquette half-sums of `T_n - T_m` of the covariant generators, with factors `B_p`,
`B′_p`, are `C^k` over `ℂ` on a finite lattice. -/
theorem contDiff_sum_halfSum_expProdTaylor_sub_mul [Fintype X] [Fintype ι] {k : WithTop ℕ∞}
    (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι)) (B B' : LatticePlaquette X ι → A)
    (n m : ℕ) :
    ContDiff ℂ k fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor n ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor m ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) * B p) +
        τ (B' p * (List.expProdTaylor n ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor m ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·))))) := by
  refine ContDiff.sum fun p _ ↦ contDiff_const.mul (ContDiff.add ?_ ?_)
  · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) Complex.I).1
    simp only [hM]
    exact τ.contDiff.comp (((List.contDiff_expProdTaylor_clm n M).sub
      (List.contDiff_expProdTaylor_clm m M)).mul contDiff_const)
  · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) (-Complex.I)).2
    simp only [hM]
    exact τ.contDiff.comp (contDiff_const.mul ((List.contDiff_expProdTaylor_clm n M).sub
      (List.contDiff_expProdTaylor_clm m M)))

/-- The plaquette half-sums of the Taylor remainders `∏ exp - T_n` of the covariant generators,
with factors `B_p`, `B′_p`, are `C^k` over `ℂ` on a finite lattice. -/
theorem contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul [Fintype X] [Fintype ι]
    {k : WithTop ℕ∞} (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι))
    (B B' : LatticePlaquette X ι → A) (n : ℕ) :
    ContDiff ℂ k fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
          List.expProdTaylor n ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·))) * B p) +
        τ (B' p * ((((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor n
            ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) := by
  refine ContDiff.sum fun p _ ↦ contDiff_const.mul (ContDiff.add ?_ ?_)
  · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) Complex.I).1
    simp only [hM]
    exact τ.contDiff.comp ((List.contDiff_prod_exp_sub_expProdTaylor_clm n M).mul
      contDiff_const)
  · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) (-Complex.I)).2
    simp only [hM]
    exact τ.contDiff.comp (contDiff_const.mul (List.contDiff_prod_exp_sub_expProdTaylor_clm n M))

/-- **The derivative of the cubic Taylor remainder of the action** (the derivative form of the
split (39) of CMP 102 at a background of any flux, complex fields): for the action `𝒜` of the
plaquettes of `P` and its flat-form cubic `F₃`, cubic part `C₃` carrying `W_p - 1` and part `R₄` of
degree `≥ 4` (`weightedWilsonActionC_eq_sub_linear_sub_quadratic_sub_cubic_sub_quartic`),
`𝒜′(Z) - 𝒜′(0) - 𝒜″(0) Z = -(F₃′(Z) + C₃′(Z) + (R₄′(Z) - R₄′(0) - R₄″(0) Z))`. -/
theorem fderiv_weightedWilsonActionC_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq
    [Fintype X] [DecidableEq X] [Fintype ι] (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι))
    {F₃ C₃ R₄ : (LatticeLink X ι → A) → ℂ}
    (hF₃ : ∀ Z, F₃ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)))))
    (hC₃ : ∀ Z, C₃ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
        τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
          (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))))))
    (hR₄ : ∀ Z, R₄ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
          List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          ((((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))))
    (Z : LatticeLink X ι → A) :
    fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) Z -
        fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) 0 -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W)) 0 Z =
      -(fderiv ℂ F₃ Z + fderiv ℂ C₃ Z +
        (fderiv ℂ R₄ Z - fderiv ℂ R₄ 0 - fderiv ℂ (fderiv ℂ R₄) 0 Z)) := by
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : (LatticeLink X ι → A) → ℂ, ∀ Z, L₁ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 2 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 1 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          (List.expProdTaylor 2 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 1 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : (LatticeLink X ι → A) → ℂ, ∀ Z, Q₂ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 2 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          (List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 2 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))))) := ⟨_, fun _ ↦ rfl⟩
  have hsplit (V : LatticeLink X ι → A) :
      weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W V =
        weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W 0 + -L₁ V + -Q₂ V +
          (-F₃ V - C₃ V) + -R₄ V := by
    have hs := weightedWilsonActionC_eq_sub_linear_sub_quadratic_sub_cubic_sub_quartic e τ
      (fun p ↦ if p ∈ P then 1 else 0) W V
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at hs
    rw [hs, hL₁, hQ₂, hF₃, hC₃, hR₄]
    ring
  have hL₁c : ContDiff ℂ 2 L₁ := by
    rw [funext hL₁]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 2 1
  have hQ₂c : ContDiff ℂ 2 Q₂ := by
    rw [funext hQ₂]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 3 2
  have hF₃c : ContDiff ℂ 2 F₃ := by
    rw [funext hF₃]
    exact contDiff_sum_halfSum_flatCubicTerm e W τ P
  have hC₃c : ContDiff ℂ 2 C₃ := by
    rw [funext hC₃]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1)
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) 4 3
  have hR₄c : ContDiff ℂ 2 R₄ := by
    rw [funext hR₄]
    exact contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 4
  have hL₁h (s : ℂ) (V : LatticeLink X ι → A) : L₁ (s • V) = s • L₁ V := by
    rw [hL₁, hL₁]
    simpa only [pow_one] using sum_halfSum_expProdTaylor_succ_sub_mul_smul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 1 s V
  have hQ₂h (s : ℂ) (V : LatticeLink X ι → A) : Q₂ (s • V) = s ^ 2 • Q₂ V := by
    rw [hQ₂, hQ₂]
    simpa only using sum_halfSum_expProdTaylor_succ_sub_mul_smul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 2 s V
  have hF₃h (s : ℂ) (V : LatticeLink X ι → A) : F₃ (s • V) = s ^ 3 • F₃ V := by
    rw [hF₃, hF₃]
    exact sum_halfSum_flatCubicTerm_smul e W τ P s V
  have hC₃h (s : ℂ) (V : LatticeLink X ι → A) : C₃ (s • V) = s ^ 3 • C₃ V := by
    rw [hC₃, hC₃]
    simpa only using sum_halfSum_expProdTaylor_succ_sub_mul_smul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1)
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) 3 s V
  have key := fderiv_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq_of_homogeneous (𝕜 := ℂ)
    (g₁ := fun V ↦ -L₁ V) (g₂ := fun V ↦ -Q₂ V) (g₃ := fun V ↦ -F₃ V - C₃ V)
    (R := fun V ↦ -R₄ V) (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W 0)
    hsplit hL₁c.neg hQ₂c.neg (hF₃c.neg.sub hC₃c) hR₄c.neg
    (fun s V ↦ by simp only [hL₁h, smul_neg]) (fun s V ↦ by simp only [hQ₂h, smul_neg])
    (fun s V ↦ by simp only [hF₃h, hC₃h, smul_sub, smul_neg]) Z
  have hF₃d : DifferentiableAt ℂ F₃ Z := hF₃c.differentiable (by norm_num) Z
  have hC₃d : DifferentiableAt ℂ C₃ Z := hC₃c.differentiable (by norm_num) Z
  have hF₃n : DifferentiableAt ℂ (fun V ↦ -F₃ V) Z := hF₃d.neg
  have h3 : fderiv ℂ (fun V ↦ -F₃ V - C₃ V) Z = -fderiv ℂ F₃ Z - fderiv ℂ C₃ Z := by
    rw [fderiv_fun_sub hF₃n hC₃d, fderiv_fun_neg]
  have hn : fderiv ℂ (fun V ↦ -R₄ V) = fun V ↦ -fderiv ℂ R₄ V :=
    funext fun V ↦ fderiv_fun_neg
  rw [key, h3]
  simp only [hn, fderiv_fun_neg, _root_.neg_apply]
  abel

/-- **The derivative of the cubic part carrying the background defect at one link, on a local
stencil** (the complex form of `abs_deriv_cubicTerm_mul_single_le_of_stencil` at
`B_p = W_p - 1`): on a finite lattice, for `‖τ a‖ ≤ ν a`, if on the plaquettes of `P` through `b`
the field is at most `a` on the boundary links and `‖W_p - 1‖ ≤ δ`, the derivative of
`C₃(Z) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y) (W_p - 1)) + τ ((W_p⁻¹ - 1) (T₄ - T₃)(y′)))` in the direction
`z δ_b` is at most `16 (d - 1) δ a² ν z`. Proof: `C₃′(Z) w = ½ C₃″(Z) Z w` (degree three) and the
Hessian bound `norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm`. -/
theorem norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil [Finite X]
    [DecidableEq X] [Fintype ι] {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (Z : LatticeLink X ι → A) (b : LatticeLink X ι)
    {a δ : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hδ : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ) (z : A) :
    ‖fderiv ℂ (fun V : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Z
        (Pi.single b z : LatticeLink X ι → A)‖ ≤
      16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 * ν z := by
  cases nonempty_fintype X
  obtain ⟨C, hC⟩ : ∃ C : (LatticeLink X ι → A) → ℂ, C = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  have hH := norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm e W hl hr τ hτ P Z
    (Pi.single b z : LatticeLink X ι → A) Z
  rw [← hC] at hH ⊢
  have hCc : ContDiff ℂ 3 C := by
    rw [hC]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1)
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) 4 3
  have hhom (s : ℂ) (V : LatticeLink X ι → A) : C (s • V) = s ^ 3 • C V := by
    rw [hC]
    simpa only using sum_halfSum_expProdTaylor_succ_sub_mul_smul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1)
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) 3 s V
  have hd : DifferentiableAt ℂ (fderiv ℂ (fderiv ℂ C)) 0 :=
    ((hCc.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) 0
  have hE : fderiv ℂ C Z (Pi.single b z) =
      (2⁻¹ : ℂ) • fderiv ℂ (fderiv ℂ C) Z Z (Pi.single b z) := by
    rw [fderiv_apply_eq_inv_two_smul_of_homogeneous_three hCc hhom Z,
      fderiv_fderiv_eq_fderiv_fderiv_fderiv_zero_apply_of_homogeneous hd hhom Z]
  have hp (p : LatticePlaquette X ι) (hp : p ∈ P) :
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        ((pathLinks e p.site (squareWord p)).map fun l ↦
          ν ((Pi.single b z : LatticeLink X ι → A) l)).sum *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * (16 * δ * a ^ 2 * ν z) := by
    rw [sum_seminorm_single_apply]
    by_cases hb : b ∈ pathLinks e p.site (squareWord p)
    · have h0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
          exact norm_nonneg _
      have h4 := sum_norm_pathLinks_squareWord_le e (p := p) (ha p hp hb)
      have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z :=
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
      have h1 := mul_le_mul_of_nonneg_right (hδ p hp hb) hc
      have h2 := mul_le_mul h1 h4 h0 (mul_nonneg hδ0 hc)
      have h3 := mul_le_mul h2 h4 h0
        (mul_nonneg (mul_nonneg hδ0 hc) (by linarith : (0 : ℝ) ≤ 4 * a))
      exact h3.trans_eq (by ring)
    · rw [show (((pathLinks e p.site (squareWord p)).count b : ℕ) : ℝ) = 0 by
        exact_mod_cast List.count_eq_zero.2 hb]
      simp
  have hsum := sum_le_two_mul_of_le_count_mul e P b hp fun _ _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ0) (sq_nonneg a)) (apply_nonneg ν z)
  rw [hE, norm_smul, norm_inv, Complex.norm_two]
  refine (mul_le_mul_of_nonneg_left (hH.trans hsum) (by norm_num)).trans_eq ?_
  ring


/-- **The derivative of the cubic Taylor remainder of the action at one link, on a local
stencil** (CMP 102, (90)–(96), p. 291–292, at a background of any flux and complex fields, per
link): for the action `𝒜` of the plaquettes of `P`, a cyclic `⋆`-functional `τ`, a field at most
`a` on the links of the plaquettes of `P` through `b = (x, μ)`, with covariant differences at most
`g` and `‖W_p - 1‖ ≤ δ` there, and the pair condition of
`norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_stencil`,
`‖𝒜′(Z) w - 𝒜′(0) w - 𝒜″(0) Z w‖ ≤ ‖τ‖ ‖z‖ (8 ((d - 1)(20 a g + 2 g² + 32 δ a²) + 6 a² β) +
16 (d - 1) δ a² + (64/3) (d - 1) a³ e^{4a})`, `w = z δ_b`, `β` the boundary term of `P` at `b`. -/
theorem norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil [Fintype X]
    [DecidableEq X] [Fintype ι] (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u))
    (hτs : ∀ u, τ (star u) = star (τ u)) (P : Finset (LatticePlaquette X ι))
    (Z : LatticeLink X ι → A) (x : X) (μ : ι) {a g δ : ℝ} (ha0 : 0 ≤ a) (hg0 : 0 ≤ g)
    (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Z ⟨p.site + e p.dir1, p.dir2⟩) - Z ⟨p.site, p.dir2⟩‖ ≤ g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Z ⟨p.site + e p.dir2, p.dir1⟩) - Z ⟨p.site, p.dir1⟩‖ ≤
          g)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖Z ⟨x, μ⟩‖ ≤ a ∧ ‖Z ⟨x, ν⟩‖ ≤ a ∧ ‖Z ⟨x - e ν, μ⟩‖ ≤ a ∧ ‖Z ⟨x - e ν, ν⟩‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Z ⟨x + e μ, ν⟩) - Z ⟨x, ν⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Z ⟨x + e ν, μ⟩) - Z ⟨x, μ⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Z ⟨x - e ν + e μ, ν⟩) - Z ⟨x - e ν, ν⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Z ⟨x, μ⟩) - Z ⟨x - e ν, μ⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Z ⟨x, ν⟩) - Z ⟨x - e ν, ν⟩‖ ≤ g)
    (z : A) :
    ‖fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) Z
          (Pi.single ⟨x, μ⟩ z) -
        fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) 0
          (Pi.single ⟨x, μ⟩ z) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W)) 0 Z
          (Pi.single ⟨x, μ⟩ z)‖ ≤
      ‖τ‖ * ‖z‖ * (8 * (((Fintype.card ι - 1 : ℕ) : ℝ) *
          (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2) +
          6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
            symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) +
        16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 +
        64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a)) := by
  obtain ⟨F₃, hF₃⟩ : ∃ F₃ : (LatticeLink X ι → A) → ℂ, F₃ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).map (Complex.I • ·))) +
          τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : (LatticeLink X ι → A) → ℂ, C₃ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  obtain ⟨R₄, hR₄⟩ : ∃ R₄ : (LatticeLink X ι → A) → ℂ, R₄ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W V p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W V p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  have hid := congrArg (fun T : (LatticeLink X ι → A) →L[ℂ] ℂ ↦ T (Pi.single ⟨x, μ⟩ z))
    (fderiv_weightedWilsonActionC_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq e W τ P
      (F₃ := F₃) (C₃ := C₃) (R₄ := R₄) (fun V ↦ by rw [hF₃]) (fun V ↦ by rw [hC₃])
      (fun V ↦ by rw [hR₄]) Z)
  simp only [_root_.sub_apply, _root_.neg_apply, _root_.add_apply] at hid
  rw [hid, norm_neg]
  obtain ⟨ν, hν⟩ : ∃ ν : Seminorm ℂ A, ∀ u, ν u = ‖τ‖ * ‖u‖ :=
    ⟨‖τ‖₊ • normSeminorm ℂ A, fun u ↦ by
      rw [_root_.smul_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul, coe_nnnorm]⟩
  have hνc : Continuous ν := by
    have h : (ν : A → ℝ) = fun u ↦ ‖τ‖ * ‖u‖ := funext hν
    rw [h]
    exact continuous_const.mul continuous_norm
  have hνl : ∀ u v : A, ν (u * v) ≤ ‖u‖ * ν v := fun u v ↦ by
    rw [hν, hν]
    calc ‖τ‖ * ‖u * v‖ ≤ ‖τ‖ * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖u‖ * (‖τ‖ * ‖v‖) := by ring
  have hνr : ∀ u v : A, ν (u * v) ≤ ν u * ‖v‖ := fun u v ↦ by
    rw [hν, hν]
    calc ‖τ‖ * ‖u * v‖ ≤ ‖τ‖ * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖τ‖ * ‖u‖ * ‖v‖ := by ring
  have hτν : ∀ u, ‖τ u‖ ≤ ν u := fun u ↦ by
    rw [hν]
    exact τ.le_opNorm u
  have hR₄c : ContDiff ℂ 1 R₄ := by
    rw [hR₄]
    exact contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 4
  have hline (V : LatticeLink X ι → A) : deriv (fun t : ℝ ↦ R₄ (V + t •
      (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → A))) 0 = fderiv ℂ R₄ V (Pi.single ⟨x, μ⟩ z) :=
    (hasDerivAt_add_real_smul_of_differentiableAt (hR₄c.differentiable one_ne_zero V) _).deriv
  have hF := norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_stencil e W τ hτ hτs P Z x μ
    ha0 hg0 hδ0 ha hg hδ hpair z
  rw [← hF₃] at hF
  have hC := norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil e W hνl hνr τ
    hτν P Z ⟨x, μ⟩ ha0 hδ0 ha hδ z
  rw [← hC₃, hν] at hC
  have hR : ‖fderiv ℂ R₄ Z (Pi.single ⟨x, μ⟩ z)‖ ≤
      ‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a) * ‖z‖ := by
    rw [← hline, hR₄]
    exact norm_deriv_quarticRemainder_halfSum_single_le_of_stencil e W τ P Z ⟨x, μ⟩ ha0 ha z
  have hR0 : ‖fderiv ℂ R₄ 0 (Pi.single ⟨x, μ⟩ z)‖ ≤ 0 := by
    rw [← hline, hR₄]
    refine (norm_deriv_quarticRemainder_halfSum_single_le_of_stencil e W τ P 0 ⟨x, μ⟩ le_rfl
      (fun _ _ _ _ _ ↦ by simp) z).trans_eq ?_
    simp
  have hR00 : ‖fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single ⟨x, μ⟩ z)‖ ≤ 0 := by
    rw [hR₄]
    refine (norm_fderiv_fderiv_quarticRemainder_halfSum_single_le_seminorm e W hνc hνl hνr τ hτν
      P (Y := 0) (k := Z) (u := 0) (v := ‖Z‖) (fun _ ↦ by simp) (fun l ↦ norm_le_pi_norm Z l)
      ⟨x, μ⟩ z).trans_eq ?_
    simp
  have htri : ‖fderiv ℂ F₃ Z (Pi.single ⟨x, μ⟩ z) + fderiv ℂ C₃ Z (Pi.single ⟨x, μ⟩ z) +
      (fderiv ℂ R₄ Z (Pi.single ⟨x, μ⟩ z) - fderiv ℂ R₄ 0 (Pi.single ⟨x, μ⟩ z) -
        fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single ⟨x, μ⟩ z))‖ ≤
      ‖fderiv ℂ F₃ Z (Pi.single ⟨x, μ⟩ z)‖ + ‖fderiv ℂ C₃ Z (Pi.single ⟨x, μ⟩ z)‖ +
        (‖fderiv ℂ R₄ Z (Pi.single ⟨x, μ⟩ z)‖ + ‖fderiv ℂ R₄ 0 (Pi.single ⟨x, μ⟩ z)‖ +
          ‖fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single ⟨x, μ⟩ z)‖) :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
      ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)))
  refine (htri.trans (add_le_add (add_le_add hF hC)
    (add_le_add (add_le_add hR hR0) hR00))).trans_eq ?_
  ring

/-- **The stencil bound for the action of all plaquettes**: the case `P = univ` (unit weights) of
`norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil`, where the boundary term vanishes. -/
theorem norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil_univ [Fintype X]
    [DecidableEq X] [Fintype ι] (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u))
    (hτs : ∀ u, τ (star u) = star (τ u)) (Z : LatticeLink X ι → A) (x : X) (μ : ι)
    {a g δ : ℝ} (ha0 : 0 ≤ a) (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ)
    (ha : ∀ p : LatticePlaquette X ι,
      (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
        ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hg : ∀ p : LatticePlaquette X ι,
      (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
        ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Z ⟨p.site + e p.dir1, p.dir2⟩) - Z ⟨p.site, p.dir2⟩‖ ≤
          g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Z ⟨p.site + e p.dir2, p.dir1⟩) - Z ⟨p.site, p.dir1⟩‖ ≤
          g)
    (hδ : ∀ p : LatticePlaquette X ι,
      (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
        ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (hpair : ∀ ν, ‖Z ⟨x, μ⟩‖ ≤ a ∧ ‖Z ⟨x, ν⟩‖ ≤ a ∧ ‖Z ⟨x - e ν, μ⟩‖ ≤ a ∧
      ‖Z ⟨x - e ν, ν⟩‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Z ⟨x + e μ, ν⟩) - Z ⟨x, ν⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Z ⟨x + e ν, μ⟩) - Z ⟨x, μ⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Z ⟨x - e ν + e μ, ν⟩) - Z ⟨x - e ν, ν⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Z ⟨x, μ⟩) - Z ⟨x - e ν, μ⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Z ⟨x, ν⟩) - Z ⟨x - e ν, ν⟩‖ ≤ g)
    (z : A) :
    ‖fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) Z (Pi.single ⟨x, μ⟩ z) -
        fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0 (Pi.single ⟨x, μ⟩ z) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W)) 0 Z
          (Pi.single ⟨x, μ⟩ z)‖ ≤
      ‖τ‖ * ‖z‖ * (8 * (((Fintype.card ι - 1 : ℕ) : ℝ) *
          (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2)) +
        16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 +
        64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a)) := by
  have h := norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil e W τ hτ hτs Finset.univ Z
    x μ ha0 hg0 hδ0 (fun p _ ↦ ha p) (fun p _ ↦ hg p) (fun p _ ↦ hδ p) (fun ν _ ↦ hpair ν) z
  have hβ : ∑ ν, |symmPlaquette (fun p : LatticePlaquette X ι ↦
        if p ∈ Finset.univ then (1 : ℝ) else 0) x μ ν -
      symmPlaquette (fun p : LatticePlaquette X ι ↦
        if p ∈ Finset.univ then (1 : ℝ) else 0) (x - e ν) μ ν| = 0 :=
    Finset.sum_eq_zero fun ν _ ↦ by
      rw [symmPlaquette_indicator_eq_of_forall_mem e (fun p _ ↦ Finset.mem_univ p) ν, sub_self,
        abs_zero]
  have hc : (fun p : LatticePlaquette X ι ↦ if p ∈ Finset.univ then (1 : ℂ) else 0) =
      fun _ ↦ 1 :=
    funext fun p ↦ ite_eq_left (Finset.mem_univ p)
  rw [hc, hβ, mul_zero, add_zero] at h
  exact h

/-- **The derivative of the remainder of the split (39) at one link, on a local stencil** (CMP 102,
(39)–(40), (90), pp. 284, 291, at the carrier's cut, generators transported from `p.site`): for the
action `𝒜` of the plaquettes of `P`, its flat-form cubic `F₃` and a field at most `a` on the links
of the plaquettes of `P` through `b` with `‖W_p - 1‖ ≤ δ` there, in the direction `w = z δ_b`,
`‖𝒜′(Z) w - 𝒜′(0) w - 𝒜″(0) Z w + F₃′(Z) w‖ ≤ ‖τ‖ ‖z‖ (16 (d - 1) δ a² + (64/3)(d - 1) a³ e^{4a})`.
-/
theorem norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil
    [Fintype X] [DecidableEq X] [Fintype ι] (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι))
    (Z : LatticeLink X ι → A) (b : LatticeLink X ι) {a δ : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hδ : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ) (z : A) :
    ‖fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) Z (Pi.single b z) -
        fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) 0
          (Pi.single b z) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W)) 0 Z
          (Pi.single b z) +
        fderiv ℂ (fun V : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
          (τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
              (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).map (Complex.I • ·))) +
            τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·))))) Z (Pi.single b z)‖ ≤
      ‖τ‖ * ‖z‖ * (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 +
        64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a)) := by
  obtain ⟨F₃, hF₃⟩ : ∃ F₃ : (LatticeLink X ι → A) → ℂ, F₃ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).map (Complex.I • ·))) +
          τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : (LatticeLink X ι → A) → ℂ, C₃ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  obtain ⟨R₄, hR₄⟩ : ∃ R₄ : (LatticeLink X ι → A) → ℂ, R₄ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W V p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W V p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  have hid := congrArg (fun T : (LatticeLink X ι → A) →L[ℂ] ℂ ↦ T (Pi.single b z))
    (fderiv_weightedWilsonActionC_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq e W τ P
      (F₃ := F₃) (C₃ := C₃) (R₄ := R₄) (fun V ↦ by rw [hF₃]) (fun V ↦ by rw [hC₃])
      (fun V ↦ by rw [hR₄]) Z)
  simp only [_root_.sub_apply, _root_.neg_apply, _root_.add_apply] at hid
  rw [hid, ← hF₃]
  have hcancel : -(fderiv ℂ F₃ Z (Pi.single b z) + fderiv ℂ C₃ Z (Pi.single b z) +
      (fderiv ℂ R₄ Z (Pi.single b z) - fderiv ℂ R₄ 0 (Pi.single b z) -
        fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z))) + fderiv ℂ F₃ Z (Pi.single b z) =
      -(fderiv ℂ C₃ Z (Pi.single b z) + (fderiv ℂ R₄ Z (Pi.single b z) -
        fderiv ℂ R₄ 0 (Pi.single b z) - fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z))) := by
    abel
  rw [hcancel, norm_neg]
  obtain ⟨ν, hν⟩ : ∃ ν : Seminorm ℂ A, ∀ u, ν u = ‖τ‖ * ‖u‖ :=
    ⟨‖τ‖₊ • normSeminorm ℂ A, fun u ↦ by
      rw [_root_.smul_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul, coe_nnnorm]⟩
  have hνc : Continuous ν := by
    have h : (ν : A → ℝ) = fun u ↦ ‖τ‖ * ‖u‖ := funext hν
    rw [h]
    exact continuous_const.mul continuous_norm
  have hνl : ∀ u v : A, ν (u * v) ≤ ‖u‖ * ν v := fun u v ↦ by
    rw [hν, hν]
    calc ‖τ‖ * ‖u * v‖ ≤ ‖τ‖ * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖u‖ * (‖τ‖ * ‖v‖) := by ring
  have hνr : ∀ u v : A, ν (u * v) ≤ ν u * ‖v‖ := fun u v ↦ by
    rw [hν, hν]
    calc ‖τ‖ * ‖u * v‖ ≤ ‖τ‖ * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖τ‖ * ‖u‖ * ‖v‖ := by ring
  have hτν : ∀ u, ‖τ u‖ ≤ ν u := fun u ↦ by
    rw [hν]
    exact τ.le_opNorm u
  have hR₄c : ContDiff ℂ 1 R₄ := by
    rw [hR₄]
    exact contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 4
  have hline (V : LatticeLink X ι → A) : deriv (fun t : ℝ ↦ R₄ (V + t •
      (Pi.single b z : LatticeLink X ι → A))) 0 = fderiv ℂ R₄ V (Pi.single b z) :=
    (hasDerivAt_add_real_smul_of_differentiableAt (hR₄c.differentiable one_ne_zero V) _).deriv
  have hC := norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil e W hνl hνr τ
    hτν P Z b ha0 hδ0 ha hδ z
  rw [← hC₃, hν] at hC
  have hR : ‖fderiv ℂ R₄ Z (Pi.single b z)‖ ≤
      ‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a) * ‖z‖ := by
    rw [← hline, hR₄]
    exact norm_deriv_quarticRemainder_halfSum_single_le_of_stencil e W τ P Z b ha0 ha z
  have hR0 : ‖fderiv ℂ R₄ 0 (Pi.single b z)‖ ≤ 0 := by
    rw [← hline, hR₄]
    refine (norm_deriv_quarticRemainder_halfSum_single_le_of_stencil e W τ P 0 b le_rfl
      (fun _ _ _ _ _ ↦ by simp) z).trans_eq ?_
    simp
  have hR00 : ‖fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z)‖ ≤ 0 := by
    rw [hR₄]
    refine (norm_fderiv_fderiv_quarticRemainder_halfSum_single_le_seminorm e W hνc hνl hνr τ hτν
      P (Y := 0) (k := Z) (u := 0) (v := ‖Z‖) (fun _ ↦ by simp) (fun l ↦ norm_le_pi_norm Z l)
      b z).trans_eq ?_
    simp
  have htri : ‖fderiv ℂ C₃ Z (Pi.single b z) +
      (fderiv ℂ R₄ Z (Pi.single b z) - fderiv ℂ R₄ 0 (Pi.single b z) -
        fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z))‖ ≤
      ‖fderiv ℂ C₃ Z (Pi.single b z)‖ +
        (‖fderiv ℂ R₄ Z (Pi.single b z)‖ + ‖fderiv ℂ R₄ 0 (Pi.single b z)‖ +
          ‖fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z)‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)))
  refine (htri.trans (add_le_add hC (add_le_add (add_le_add hR hR0) hR00))).trans_eq ?_
  ring

/-- **The remainder of (39) for the action of all plaquettes**: the case `P = univ` (unit
weights) of `norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil`. -/
theorem norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil_univ
    [Fintype X] [DecidableEq X] [Fintype ι] (τ : A →L[ℂ] ℂ) (Z : LatticeLink X ι → A)
    (b : LatticeLink X ι) {a δ : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ)
    (ha : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hδ : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ) (z : A) :
    ‖fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) Z (Pi.single b z) -
        fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0 (Pi.single b z) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W)) 0 Z (Pi.single b z) +
        fderiv ℂ (fun V : LatticeLink X ι → A ↦ ∑ p, (2 : ℂ)⁻¹ *
          (τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
              (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).map (Complex.I • ·))) +
            τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·))))) Z (Pi.single b z)‖ ≤
      ‖τ‖ * ‖z‖ * (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 +
        64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a)) := by
  have h := norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil e W τ
    Finset.univ Z b ha0 hδ0 (fun p _ ↦ ha p) (fun p _ ↦ hδ p) z
  have hc : (fun p : LatticePlaquette X ι ↦ if p ∈ Finset.univ then (1 : ℂ) else 0) =
      fun _ ↦ 1 :=
    funext fun p ↦ ite_eq_left (Finset.mem_univ p)
  rw [hc] at h
  exact h

/-- info: 'LatticeGauge.sum_halfSum_expProdTaylor_succ_sub_mul_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_halfSum_expProdTaylor_succ_sub_mul_smul

/-- info: 'LatticeGauge.contDiff_sum_halfSum_expProdTaylor_sub_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.contDiff_sum_halfSum_expProdTaylor_sub_mul

/-- info: 'LatticeGauge.contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul

/-- info:
'LatticeGauge.fderiv_weightedWilsonActionC_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.fderiv_weightedWilsonActionC_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq

/-- info: 'LatticeGauge.norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil

/-- info: 'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil

/-- info: 'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil_univ'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil_univ

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil_univ

end LatticeGauge
