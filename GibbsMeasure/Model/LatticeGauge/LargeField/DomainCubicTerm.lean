/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredAction
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.SelfAdjointComplexify
public import GibbsMeasure.Model.LatticeGauge.BackgroundCubicCurl
public import GibbsMeasure.Model.LatticeGauge.CurrentGradient
public import GibbsMeasure.Model.LatticeGauge.CurrentRemainder
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoreMinimizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.LandauChart
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCutoff
public import GibbsMeasure.Model.LatticeGauge.TruncatedResponseMetric

/-!
# The cubic Wilson term on a domain: the expansion and the outer closure

T. Bałaban, CMP 102 (1985) 277, (5) (`balaban1985-3/sections/Introduction.md`:32) sums the Wilson
action over the plaquettes **contained** in `Ω₀`, all four vertices in `Ω₀` (:42), the selection
of `LargeField.domainWilsonAction`. Every boundary link of such a plaquette has both end points
in `Ω₀` (`endpoints_mem_of_mem_domainLinks`), so the level-zero bound `‖A b‖ ≤ r/η` of the Landau
chart (`Multiscale.IsChartRegular`, CMP 99 (1985) 75, (1.36)) bounds the field on every link the
cubic term reads, whatever the field outside `Ω₀`.

## Main statements

* `zpow_mul_domainWilsonAction_twistField_eq` (CMP 102b (26), (29)–(30),
  `balaban1985-3/sections/B. An Expansion of the Action.md`:35, :53, :59): along the chart
  `U = e^{i t η A} U₀`, `η^{d-4} A(U) = η^{d-4} A(U₀) + t a₁ + t² a₂ + t³ V⁽³⁾(A) + V₄(t A)` for
  `A = domainWilsonAction`, with `a_k` and the cubic `V⁽³⁾` the homogeneous parts
  `T_{k+1} - T_k` (`List.expProdTaylor`) of the plaquette products of the background generators
  of `η A`, and `V₄` the part of degree `≥ 4`, `|V₄(t A)| ≤ η^d ∑_p (|t A|(∂p))⁴ e^{η|t A|(∂p)}/4!`
  (CMP 102b (31), :65; for Hermitian `A`: `abs_zpow_mul_sum_quarticRemainder_le`, for complex
  `A`: `norm_quarticRemainder_expField_smul_le`). This
  identifies the cubic term of the gradient bounds below with the degree-three Taylor coefficient
  in `t` of `domainWilsonAction` at `e^{i η A} U₀`. The plaquette form is
  `normalizedWilsonEnergy_plaquetteHolonomy_twistField_smul`.
* **The complexified chart** (CMP 102b (24)–(31) for `A` in the complexified Lie algebra, :61,
  research note rs77 (2.4)): for every complex field `Z` and `V = exp (i t Z) W` (`expField`), the
  holomorphic plaquette term `1 - (2n)⁻¹ (tr V(∂p) + tr V(∂p)⁻¹)` splits by degree in `t`, with the
  covariant generators `covPathGens` of `Z` on `∂p` and their reversal
  (`trace_plaquetteHolonomy_expField_smul_add_inv_eq`, from `trace_prod_exp_smul_add_eq`); its part
  of degree `≥ 4` obeys (31), `|V₄(t A, ∂p)| ≤ (|t A|(∂p))⁴ e^{η |t A|(∂p)} / 4!`
  (`norm_trace_quarticRemainder_expField_le`, in the source normalisation
  `norm_quarticRemainder_expField_smul_le`); on Hermitian fields it is the Wilson energy of the
  twisted field (`one_sub_trace_plaquetteHolonomy_expField_eq`). The generators have the norms of
  the field on the links (`sum_norm_covPathGens`).
* `mem_domainLinks_of_mem_pathLinks_squareWord`: the boundary links of a plaquette contained in `Ξ`
  are links read by the action on `Ξ` (`domainLinks`).
* `norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_isChartRegular` (research note rs75 (5.2)–(5.3),
  rs77 (2.6), in lattice units `Y = η A`): on any set of plaquettes contained in `Ω₀`, at the
  background `U₀` of the chart and a Hermitian `A` with `IsChartRegular η L Ω K r U₀ A`, the
  gradient at any link of the cubic part `∑_p re tr ((T₄ - T₃)(z_p(η A)) U₀(∂p))` is at most
  `16 (d - 1) r²` in operator norm and its traceless part at most `32 (d - 1) r²`, uniformly in
  the colour rank, the depth `K`, the torus and the field outside `Ω₀`.
* `norm_le_of_physical_gradient_cubicTerm_of_isChartRegular` (rs75 (5.3)): the same for the
  gradient of the cubic coefficient `V⁽³⁾` of the action (with its factor `η^{d-4}`) in the
  physical pairing `η^d ∑_b n⁻¹ re tr (·)`: `‖G‖ ≤ 16 (d - 1) r² η⁻³`, its traceless part
  `≤ 32 (d - 1) r² η⁻³`.
* `norm_plaquetteHolonomy_twistField_smul_sub_one_le` (research note rs100 (4.6)): the plaquette
  defect of `e^{i ξ h} U` is at most `(1 + 4 ξ a) ‖U(∂p) - 1‖ + ξ² (2 g + 8 a²)` when `h` is at most
  `a` on the boundary links and its two covariant derivatives at the corner at most `g`
  (`Unitary.norm_coe_expUnitary_smul_mul_mul_inv_mul_inv_sub_one_le`); auxiliary to the
  reconstruction of CMP 122 (1989) 175, (1.80), whose response bounds are owed.
* `norm_plaquetteHolonomy_twistField_smul_sub_one_lt_of_le_mul` and
  `norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven` (research note rs100 (4.7)): if the
  reference has `‖U(∂p) - 1‖ < 2 ε η²`, `0 < η ≤ 1`, `ε ≤ 1 / 4`, and `h` on the four boundary
  links of `p` and its two covariant derivatives at the corner are at most `c z` (`0 ≤ c, z ≤ 1`),
  then `‖(e^{i η h} U)(∂p) - 1‖ < 2 ε η² + 12 c η² z`; at the core amplitude `c = C_H B₃ R_ε`
  (`LargeField.exists_coreCritical_of_coercive_of_ceiling`) this is
  `< 2 ε η² + 3 C_H B₃ B₇ M⁷ ε η² z`, the corrected `M⁷` form of (1.80), auxiliary and NOT the
  source statement: the decay `c z` for `U₀ = U_{k,Z}(V_Λ)` is owed (Divergences row
  CMP122a-1.80-LOC). The decay of a supported scalar response at the native metric is
  `TruncatedResponseTower.mul_norm_apply_le_of_hasDerivAt_measuredApply_layerCorner`.
* `norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven_of_hasDerivAt` (rs100 (4.4)–(4.7)
  assembled, auxiliary, NOT (1.80)): an `A`-valued response `Φ`, `Φ 0 = 0`, whose derivative is an
  operator-valued measured kernel of row norm `C_H B₃` at rate `ρ`, applied to a field `b` at the
  core radius `R_ε` supported in `S`, with value and gradient readout rows of `h` at distance
  `D ≥ 0` from `S`, gives `< 2 ε η² + 3 C_H B₃ B₇ M⁷ ε η² e^{-ρ D}`
  (`Matrix.mul_norm_apply_le_of_hasDerivAt_measuredApply`).
* `norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven_of_hasDerivAt_layerCorner`: the
  same at the native metric, positions the block labels of the sites of a truncated response
  tower at the hierarchy distance: `< 2 ε η² + 3 C_H B₃ B₇ M⁷ ε η² e^{-ρ (L^{-k} D - 2 #ι)}` for
  readout rows at torus distance `≥ D` from `S`, `2 #ι ≤ L^{-k} D` (rs100 (4.5a)).
* `exists_coreCritical_norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven` (rs100
  (3.3)–(4.7) assembled, auxiliary, NOT (1.80)): the core minimizer `b` of
  `LargeField.exists_coreCritical_of_coercive_of_ceiling` at `D = 100 M` exists, and if the
  response hypotheses hold on the core ball for the zero extension of `b` along `e_J` through
  `κ` (`W_J ‖κ‖ ≤ 1`), its relative field `h b` has the defect bound above.
* `Multiscale.IsChartRegular.indicator_meets` (rs77 §2.2): on a domain sequence with separation
  `ϱ ≥ 1`, the zero extension of a regular chart field off the links meeting `Ω₀` is regular at
  radius `2 r`; its exterior amplitude is zero, so the outer closure applies to it.
* `current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence` (CMP 102b (28), p. 282): the current
  of the background is `J = Im η⁻² D⋆ ∂U₀` exactly.
* `norm_current_lt_of_mem_domainRegularSet_plaquetteDivergence` (CMP 102b (28), p. 282): in the
  class (2) with Bałaban's `D⋆ ∂U` at the link threshold `εl`, `|J_η| < εl_j (L^j η)^{-3}` on the
  links of layer `j`, with no loss.
* `abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt` (CMP 102b (39)–(40), p. 284): at a
  plaquette, `V₀(A, ∂p)` minus the commutator term `½ tr (DA)(p) ∑_{b₁ ≺ b₂} i [A′(b₁), A′(b₂)]` is
  below `64 ε₂³ (c₁ + ε₂) s⁻⁴` when `A` is below `ε₂ s⁻¹` on `∂p`, `‖U₀(∂p) - 1‖ < c₁ η² s⁻²`,
  `η ≤ s` and `32 ε₂ ≤ 1`.
  Witness of its premises at a nonzero field:
  `exists_abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt_witness`.
* `zpow_mul_sum_neg_reTrace_expProdTaylor_three_sub_two_eq_backgroundHessian` (CMP 102b (26),
  p. 282): the coefficient of `t²` of the expansion is `½ ⟨A, Δ A⟩`, `½ η^{d-4} n⁻¹` times the
  Hessian of the action along `A` (`backgroundHessian`), on any set of plaquettes.
* `zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_current` (CMP 102b (26)–(27), p. 282):
  over all plaquettes of a finite lattice the coefficient of `t` is `⟨A, J⟩`, the current paired
  with `A` in the physical pairing.
* `LargeField.zpow_mul_domainWilsonAction_twistField_eq_current_hessian` (CMP 102b (26)–(27),
  p. 282, on the torus): `η^{d-4} A(U) = η^{d-4} A(U₀) + t ⟨A, J⟩ + t² ½ ⟨A, Δ A⟩ + t³ V⁽³⁾(A)
  + V₄(t A)` along `U = e^{i t η A} U₀`.

This is the crude (one power of the scale lost) outer-layer leaf of the remainder estimate in the
proof of CMP 102b Proposition 4 (`D.md`:157); the summation by parts that recovers that power is
`norm_le_of_re_trace_mul_eq_deriv_cubicTerm`. Not proved here (Divergences row CMP102b-P4-C4): the
source-chart instance (exterior data), the conversion to the source norms, the nonlinear
constraint pullback of the source's `V` (80), and Proposition 4 itself.
-/

@[expose] public section

namespace LatticeGauge

/-- **The boundary links of a plaquette contained in `Ξ` are read by the action on `Ξ`.** -/
theorem mem_domainLinks_of_mem_pathLinks_squareWord {X ι : Type*} [AddCommGroup X]
    [DecidableEq X] [LinearOrder ι] {e : ι → X} {Ξ : Set X} {p : LatticePlaquette X ι}
    (hp : p.corners e ⊆ Ξ) {l : LatticeLink X ι} (hl : l ∈ pathLinks e p.site (squareWord p)) :
    l ∈ domainLinks e Ξ := by
  refine ⟨p, hp, LatticePlaquette.mem_links.2 ?_⟩
  rw [pathLinks_squareWord] at hl
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hl

open Multiscale NormedSpace
open scoped Matrix.Norms.L2Operator

/-! ### The expansion of the action along the chart (CMP 102b (24)–(31)) -/

section Expansion

variable {X ι m : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype m] [DecidableEq m]

/-- The Wilson energy in terms of `re tr`: `1 - Re tr U = 1 - n⁻¹ re tr U` (normalised trace). -/
theorem normalizedWilsonEnergy_eq_one_sub_reTrace (U : unitary (Matrix m m ℂ)) :
    normalizedWilsonEnergy m U = 1 - (Fintype.card m : ℝ)⁻¹ * reTrace m (U : Matrix m m ℂ) := by
  rw [normalizedWilsonEnergy, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, reTrace_apply]

/-- **The plaquette term along the chart `exp (i t Y) W`, split by degree in `t`** (CMP 102b
(24)–(25), `balaban1985-3/sections/B. An Expansion of the Action.md`:23, :29): with `z` the
background generators of `Y` on the boundary of `p` and `W_p` the background holonomy,
`1 - n⁻¹ re tr U_p(e^{i t Y} W) = (1 - n⁻¹ re tr W_p) + ∑_{k=1}^{3} t^k (-n⁻¹ re tr ((T_{k+1} -
T_k)(z) W_p)) - n⁻¹ re tr (R₄(t z) W_p)`, `R₄ = ∏ exp - T₄` (`List.expProdTaylor`). The degree-`k`
coefficient is the homogeneous part `T_{k+1} - T_k` (`List.expProdTaylor_map_smul`). -/
theorem normalizedWilsonEnergy_plaquetteHolonomy_twistField_smul (e : ι → X)
    (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (Y : LatticeLink X ι → selfAdjoint (Matrix m m ℂ)) (t : ℝ) (p : LatticePlaquette X ι) :
    normalizedWilsonEnergy m (plaquetteHolonomy e (twistField W (t • Y)) p) =
      normalizedWilsonEnergy m (plaquetteHolonomy e W p) +
      t * (-(Fintype.card m : ℝ)⁻¹ * reTrace m ((List.expProdTaylor 2
        (backgroundGenerators e W Y p.site (squareWord p)) - List.expProdTaylor 1
          (backgroundGenerators e W Y p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ))) +
      t ^ 2 * (-(Fintype.card m : ℝ)⁻¹ * reTrace m ((List.expProdTaylor 3
        (backgroundGenerators e W Y p.site (squareWord p)) - List.expProdTaylor 2
          (backgroundGenerators e W Y p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ))) +
      t ^ 3 * (-(Fintype.card m : ℝ)⁻¹ * reTrace m ((List.expProdTaylor 4
        (backgroundGenerators e W Y p.site (squareWord p)) - List.expProdTaylor 3
          (backgroundGenerators e W Y p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ))) +
      -(Fintype.card m : ℝ)⁻¹ * reTrace m (((((backgroundGenerators e W Y p.site
        (squareWord p)).map (t • ·)).map exp).prod - List.expProdTaylor 4
          ((backgroundGenerators e W Y p.site (squareWord p)).map (t • ·))) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) := by
  set z := backgroundGenerators e W Y p.site (squareWord p)
  set Wp : Matrix m m ℂ := ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)
  have hhol := coe_plaquetteHolonomy_twistField e W Y t p
  have hexp : List.expProd z t = ((z.map (t • ·)).map exp).prod := by
    rw [List.expProd, List.map_map]
    rfl
  have hT := List.expProdTaylor_map_smul t 4 z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    one_smul, List.expProdTaylor_one, List.expProdTaylor_zero, sub_zero, pow_one,
    Nat.reduceAdd] at hT
  have key : ((plaquetteHolonomy e (twistField W (t • Y)) p : unitary (Matrix m m ℂ)) :
      Matrix m m ℂ) = Wp + t • ((List.expProdTaylor 2 z - List.expProdTaylor 1 z) * Wp) +
        t ^ 2 • ((List.expProdTaylor 3 z - List.expProdTaylor 2 z) * Wp) +
        t ^ 3 • ((List.expProdTaylor 4 z - List.expProdTaylor 3 z) * Wp) +
        (((z.map (t • ·)).map exp).prod - List.expProdTaylor 4 (z.map (t • ·))) * Wp := by
    rw [hhol, hexp, hT, List.expProdTaylor_one]
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul]
    abel
  simp only [normalizedWilsonEnergy_eq_one_sub_reTrace, key, map_add, map_smul, smul_eq_mul]
  ring

/-- **The bound (31) of the quartic remainder for Hermitian fields** (CMP 102b (30)–(31),
`balaban1985-3/sections/B. An Expansion of the Action.md`:59, :65, its Hermitian instance; the
source statement for `A` in the complexified Lie algebra, :61, is
`norm_quarticRemainder_expField_smul_le`): with the factor
`η^{d-4}` of the action and lattice units `z = z_p(η A)`, the part of degree `≥ 4` of the action
on `P` along `e^{i t η A} W` obeys
`|η^{d-4} ∑_{p ∈ P} -n⁻¹ re tr (R₄(t z_p) W_p)| ≤ η^d ∑_{p ∈ P} (|t A|(∂p))⁴ e^{η |t A|(∂p)} / 4!`,
`|A|(∂p) = ∑_{b ∈ ∂p} ‖A b‖` (`pathMass`), operator norms, any background `W`. -/
theorem abs_zpow_mul_sum_quarticRemainder_le (e : ι → X) (d : ℤ) {η : ℝ} (hη : 0 < η) (t : ℝ)
    (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (A : LatticeLink X ι → selfAdjoint (Matrix m m ℂ)) (P : Finset (LatticePlaquette X ι)) :
    |η ^ (d - 4) * ∑ p ∈ P, -(Fintype.card m : ℝ)⁻¹ * reTrace m (((((backgroundGenerators e W
        (η • A) p.site (squareWord p)).map (t • ·)).map exp).prod - List.expProdTaylor 4
          ((backgroundGenerators e W (η • A) p.site (squareWord p)).map (t • ·))) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ))| ≤
      η ^ d * ∑ p ∈ P, (|t| * pathMass e A p.site (squareWord p)) ^ 4 *
        Real.exp (η * (|t| * pathMass e A p.site (squareWord p))) / 24 := by
  have hη4 : η ^ (d - 4) * η ^ 4 = η ^ d := by
    rw [← zpow_natCast, ← zpow_add₀ hη.ne']
    norm_num
  rw [abs_mul, abs_of_pos (zpow_pos hη _), ← hη4, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  set z := backgroundGenerators e W (η • A) p.site (squareWord p)
  set M : Matrix m m ℂ := (((z.map (t • ·)).map exp).prod - List.expProdTaylor 4 (z.map (t • ·)))
  set a := |t| * pathMass e A p.site (squareWord p) with ha_def
  have ha : 0 ≤ a := mul_nonneg (abs_nonneg t) (pathMass_nonneg e A _ _)
  have hR : 0 ≤ η ^ 4 * (a ^ 4 * Real.exp (η * a) / 24) := by positivity
  rcases isEmpty_or_nonempty m with hm | hm
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, inv_zero, neg_zero, zero_mul, abs_zero]
    exact hR
  have hσ : ((z.map (t • ·)).map (‖·‖)).sum = η * a := by
    rw [List.map_map]
    have : ((‖·‖) ∘ (t • ·) : Matrix m m ℂ → ℝ) = fun x ↦ |t| * ‖x‖ := by
      funext x
      simp [norm_smul]
    rw [this, List.sum_map_mul_left, sum_norm_backgroundGenerators, ha_def, pathMass_eq]
    have : (fun l ↦ ‖((η • A) l : Matrix m m ℂ)‖) = fun l ↦ η * ‖(A l : Matrix m m ℂ)‖ := by
      funext l
      rw [Pi.smul_apply, selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg hη.le]
    rw [this, List.sum_map_mul_left]
    ring
  have hM : ‖M‖ ≤ η ^ 4 * (a ^ 4 * Real.exp (η * a) / 24) := by
    refine (List.norm_prod_exp_sub_expProdTaylor_le 4 _).trans ?_
    rw [hσ]
    refine (Real.exp_sub_sum_range_le_pow_mul_exp 4 (by positivity)).trans_eq ?_
    simp only [Nat.factorial]
    norm_num
    ring
  have hc : (0 : ℝ) < Fintype.card m := Nat.cast_pos.2 Fintype.card_pos
  rw [abs_mul, abs_neg, abs_inv, abs_of_pos hc, reTrace_apply]
  calc (Fintype.card m : ℝ)⁻¹ * |(M * _).trace.re|
      ≤ (Fintype.card m : ℝ)⁻¹ * (Fintype.card m * ‖M‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Complex.abs_re_le_norm _).trans ((MagneticKernel.norm_trace_le _).trans ?_)
        rw [CStarRing.norm_mul_coe_unitary]
    _ = ‖M‖ := by field_simp
    _ ≤ _ := hM

end Expansion

/-! ### The plaquette defect of the chart field (research note rs100 (4.6)) -/

section PlaquetteDefect

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A]

/-- **The plaquette defect of the chart field `e^{i ξ h} U` to second order in the mesh**
(research note rs100 (4.6), on the lattice): on a plaquette `p` at `x` spanned by `μ < ν`, if the
relative field `h` is at most `a` on the four boundary links of `p` and its two covariant
derivatives `∇^ξ_{U, μ} h_ν(x)`, `∇^ξ_{U, ν} h_μ(x)` (`covariantGrad`, CMP 109 (1.13)) are at most
`g`, then `‖(e^{i ξ h} U)(∂p) - 1‖ ≤ (1 + 4 ξ a) ‖U(∂p) - 1‖ + ξ² (2 g + 8 a²)`
(`Unitary.norm_coe_expUnitary_smul_mul_mul_inv_mul_inv_sub_one_le`). This is the plaquette step
of the reconstruction of T. Bałaban, CMP 122 (1989) 175, (1.80) in rs100 §4.4, an auxiliary lemma,
NOT the source statement: the bounds on `a` and `g` for the actual background `U₀ = U_{k,Z}(V_Λ)`
are owed (Divergences row CMP122a-1.80-LOC). -/
theorem norm_plaquetteHolonomy_twistField_smul_sub_one_le (e : ι → X)
    (U : LatticeLink X ι → unitary A) (h : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {ξ a g : ℝ} (hξ : 0 < ξ)
    (ha₁ : ‖h ⟨p.site, p.dir1⟩‖ ≤ a) (ha₂ : ‖h ⟨p.site + e p.dir1, p.dir2⟩‖ ≤ a)
    (ha₃ : ‖h ⟨p.site + e p.dir2, p.dir1⟩‖ ≤ a) (ha₄ : ‖h ⟨p.site, p.dir2⟩‖ ≤ a)
    (hμ : ‖covariantGrad e ξ U (fun l ↦ (h l : A)) p.dir1 ⟨p.site, p.dir2⟩‖ ≤ g)
    (hν : ‖covariantGrad e ξ U (fun l ↦ (h l : A)) p.dir2 ⟨p.site, p.dir1⟩‖ ≤ g) :
    ‖((plaquetteHolonomy e (twistField U (ξ • h)) p : unitary A) : A) - 1‖ ≤
      (1 + 4 * ξ * a) * ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ +
        ξ ^ 2 * (2 * g + 8 * a ^ 2) := by
  have hc (ν : ι) (l : LatticeLink X ι) :
      ‖(U ⟨l.site, ν⟩ : A) * (h ⟨l.site + e ν, l.dir⟩ : A) * star (U ⟨l.site, ν⟩ : A) -
        (h l : A)‖ = ξ * ‖covariantGrad e ξ U (fun l ↦ (h l : A)) ν l‖ := by
    have h1 := smul_covariantGrad e hξ.ne' U (fun l ↦ (h l : A)) ν l
    simp only [unitaryConj_apply] at h1
    rw [← h1, norm_smul, Real.norm_of_nonneg hξ.le]
  simp only [plaquetteHolonomy, squareHolonomy, twistField, Pi.smul_apply]
  exact Unitary.norm_coe_expUnitary_smul_mul_mul_inv_mul_inv_sub_one_le _ _ _ _ _ _ _ _ hξ.le
    ha₁ ha₂ ha₃ ha₄ ((hc _ _).trans_le (mul_le_mul_of_nonneg_left hμ hξ.le))
    ((hc _ _).trans_le (mul_le_mul_of_nonneg_left hν hξ.le))

/-- **The localized plaquette defect from a decaying relative field** (research note rs100 (4.7)):
on a plaquette `p` at `x` spanned by `μ < ν`, let the reference `U` have
`‖U(∂p) - 1‖ < 2 ε η²` with `0 < η ≤ 1`, `ε ≤ 1 / 4`, and let the relative field `h` on the
four boundary links of `p` and its two covariant derivatives at the corner be at most `c z`,
`0 ≤ c ≤ 1`, `0 ≤ z ≤ 1` (`z = e^{-δ dist(p, Λ)}` in rs100 §4.4). Then
`‖(e^{i η h} U)(∂p) - 1‖ < 2 ε η² + 12 c η² z`, by the second-order plaquette lemma
`norm_plaquetteHolonomy_twistField_smul_sub_one_le` at `a = g = c z`. Auxiliary to CMP 122 (1989)
175, (1.80), NOT the source statement: the decay of the relative field of `U₀ = U_{k,Z}(V_Λ)` is
owed (Divergences row CMP122a-1.80-LOC). -/
theorem norm_plaquetteHolonomy_twistField_smul_sub_one_lt_of_le_mul (e : ι → X)
    (U : LatticeLink X ι → unitary A) (h : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {η ε c z : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hε4 : ε ≤ 1 / 4)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hU : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < 2 * ε * η ^ 2)
    (ha₁ : ‖h ⟨p.site, p.dir1⟩‖ ≤ c * z) (ha₂ : ‖h ⟨p.site + e p.dir1, p.dir2⟩‖ ≤ c * z)
    (ha₃ : ‖h ⟨p.site + e p.dir2, p.dir1⟩‖ ≤ c * z) (ha₄ : ‖h ⟨p.site, p.dir2⟩‖ ≤ c * z)
    (hμ : ‖covariantGrad e η U (fun l ↦ (h l : A)) p.dir1 ⟨p.site, p.dir2⟩‖ ≤ c * z)
    (hν : ‖covariantGrad e η U (fun l ↦ (h l : A)) p.dir2 ⟨p.site, p.dir1⟩‖ ≤ c * z) :
    ‖((plaquetteHolonomy e (twistField U (η • h)) p : unitary A) : A) - 1‖ <
      2 * ε * η ^ 2 + 12 * c * η ^ 2 * z := by
  have h46 := norm_plaquetteHolonomy_twistField_smul_sub_one_le e U h p hη ha₁ ha₂ ha₃ ha₄ hμ hν
  have hpos : 0 < 1 + 4 * η * (c * z) := by positivity
  have hlt := mul_lt_mul_of_pos_left hU hpos
  have hηε : η * ε ≤ 1 / 4 := by nlinarith
  have hcz : c * z ≤ 1 := (mul_le_mul_of_nonneg_right hc1 hz).trans (by linarith)
  have hq : 0 ≤ η ^ 2 * c * z := by positivity
  have hkey : η ^ 2 * c * z * (8 * (η * ε) + 8 * (c * z)) ≤ η ^ 2 * c * z * 10 :=
    mul_le_mul_of_nonneg_left (by linarith) hq
  calc _ ≤ _ := h46
    _ < (1 + 4 * η * (c * z)) * (2 * ε * η ^ 2) + η ^ 2 * (2 * (c * z) + 8 * (c * z) ^ 2) := by
        linarith
    _ ≤ 2 * ε * η ^ 2 + 12 * c * η ^ 2 * z := by linear_combination hkey

/-- **The localized plaquette defect at the core radius: `M⁷`** (research note rs100 (4.7),
§4.4): at the amplitude `c = C_H B₃ R_ε`, `R_ε = 512 B₃² (100 M)⁷ ε / γ₀` the radius of the core
minimizer (`LargeField.exists_coreCritical_of_coercive_of_ceiling`, `LargeField.coreRadius_eq`),
`norm_plaquetteHolonomy_twistField_smul_sub_one_lt_of_le_mul` gives
`‖(e^{i η h} U)(∂p) - 1‖ < 2 ε η² + 3 C_H B₃ B₇ M⁷ ε η² z`, `B₇ = 3 + 2048 · 100⁷ γ₀⁻¹ B₃²` the
coarse constant of `LargeField.norm_coreHolonomy_sub_one_le_pow_seven_of_three`: the localization
loses no further power of `M`. This is CMP 122 (1989) 175, (1.80)
(`1104178393/sections/1. The Basic Step of the Operation ℝ.md`:646, printed
`2 ε_k η² + O(1) B₃ B₅ M⁵ e^{-δ dist(p, Λ)} ε_k η²`) in its corrected `M⁷` form with
`O(1) = 3 C_H`, reduced to the decay `c z` of the relative field and of its covariant derivatives
on `p`; NOT the source statement: that decay for `U₀ = U_{k,Z}(V_Λ)` is owed (Divergences row
CMP122a-1.80-LOC). -/
theorem norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven (e : ι → X)
    (U : LatticeLink X ι → unitary A) (h : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {η ε z c C_H B₃ γ₀ M : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hCB : 0 ≤ C_H * B₃)
    (hγ₀ : 0 < γ₀) (hM : 0 ≤ M) (hc : c = C_H * B₃ * (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀))
    (hc1 : c ≤ 1) (hU : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < 2 * ε * η ^ 2)
    (ha₁ : ‖h ⟨p.site, p.dir1⟩‖ ≤ c * z) (ha₂ : ‖h ⟨p.site + e p.dir1, p.dir2⟩‖ ≤ c * z)
    (ha₃ : ‖h ⟨p.site + e p.dir2, p.dir1⟩‖ ≤ c * z) (ha₄ : ‖h ⟨p.site, p.dir2⟩‖ ≤ c * z)
    (hμ : ‖covariantGrad e η U (fun l ↦ (h l : A)) p.dir1 ⟨p.site, p.dir2⟩‖ ≤ c * z)
    (hν : ‖covariantGrad e η U (fun l ↦ (h l : A)) p.dir2 ⟨p.site, p.dir1⟩‖ ≤ c * z) :
    ‖((plaquetteHolonomy e (twistField U (η • h)) p : unitary A) : A) - 1‖ <
      2 * ε * η ^ 2 +
        3 * C_H * B₃ * (3 + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 7 * ε * η ^ 2 * z := by
  have hR : 0 ≤ 512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀ := by positivity
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg hCB hR
  refine (norm_plaquetteHolonomy_twistField_smul_sub_one_lt_of_le_mul e U h p hη hη1 hε4 hc0
    hc1 hz hz1 hU ha₁ ha₂ ha₃ ha₄ hμ hν).trans_le ?_
  have h7 : 0 ≤ C_H * B₃ * M ^ 7 * ε := mul_nonneg (mul_nonneg hCB (pow_nonneg hM 7)) hε
  have hkey : 12 * c ≤ 3 * C_H * B₃ * (3 + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 7 * ε := by
    rw [hc]
    linear_combination 9 * h7
  have hq : 0 ≤ η ^ 2 * z := by positivity
  have h12 := mul_le_mul_of_nonneg_right hkey hq
  linear_combination h12

/-- **The localized plaquette defect from the core radius by supported interpolation** (research
note rs100 (4.4)–(4.7), assembled): let `Φ` map the `A`-valued fields on `J` to those on `I`,
`Φ 0 = 0`, with derivative along `t ↦ t b`, `0 ≤ t ≤ 1`, the measured action of an
operator-valued kernel `K t` (entries in `R` acting boundedly on `A`, e.g. `A →L[ℝ] A`) whose
forward kernel has weighted row norm at most `C_H B₃` at rate `ρ ≥ 0`. Let `b` vanish off `S`
and be bounded by the core radius, `W_J ‖b‖ ≤ R_ε = 512 B₃² (100 M)⁷ ε / γ₀`
(`LargeField.exists_coreCritical_of_coercive_of_ceiling` at `D = 100 M`), and let six rows
`r 0, …, r 5` of `I` with `|W_I| ≥ 1`, at distance at least `D ≥ 0` from the positions of `S`,
read the relative field `h` on the four boundary links of `p` and its two covariant derivatives
at the corner (value and gradient readouts of one operator). If `C_H B₃ R_ε ≤ 1` and
`‖U(∂p) - 1‖ < 2 ε η²`, then `‖(e^{i η h} U)(∂p) - 1‖ < 2 ε η² + 3 C_H B₃ B₇ M⁷ ε η² e^{-ρ D}`
(`Matrix.mul_norm_apply_le_of_hasDerivAt_measuredApply` on each row, then
`norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven`). Auxiliary, NOT CMP 122 (1989)
175, (1.80): the response map of `U₀ = U_{k,Z}(V_Λ)`, its kernel bound and its readout rows are
owed (Divergences row CMP122a-1.80-LOC). -/
theorem norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven_of_hasDerivAt
    {I J P R : Type*} [Fintype I] [Fintype J] [PseudoMetricSpace P] [NormedRing R]
    [NormedAlgebra ℝ R] [Module R A] [IsBoundedSMul R A] (e : ι → X)
    (U : LatticeLink X ι → unitary A) (h : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {η ε C_H B₃ γ₀ M ρ D : ℝ} {cK : NNReal} (hη : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hγ₀ : 0 < γ₀) (hM : 0 ≤ M)
    (hcK : (cK : ℝ) = C_H * B₃) (hc1 : C_H * B₃ * (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) ≤ 1)
    (hU : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < 2 * ε * η ^ 2) (hρ : 0 ≤ ρ)
    (hD0 : 0 ≤ D) {pI : I → P} {pJ : J → P} {μJ : J → ℝ} {WI : I → ℝ} {WJ : J → ℝ}
    (hWJ : ∀ z, 0 < WJ z) {Φ : (J → A) → I → A} (h0 : Φ 0 = 0) {b : J → A}
    {K : ℝ → Matrix I J R}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ (s • b)) (Matrix.measuredApply μJ (K t) b) t)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.weightedRowNorm (Matrix.expWeight ρ
      fun x z ↦ dist (pI x) (pJ z)) (Matrix.forwardKernel μJ WI WJ (K t)) ≤ cK)
    (hb : ∀ z, WJ z * ‖b z‖ ≤ 512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) {S : Set J}
    (hS : ∀ z ∉ S, b z = 0) (r : Fin 6 → I) (hWr : ∀ k, 1 ≤ |WI (r k)|)
    (hD : ∀ k, ∀ z ∈ S, D ≤ dist (pI (r k)) (pJ z))
    (hr₀ : Φ b (r 0) = (h ⟨p.site, p.dir1⟩ : A))
    (hr₁ : Φ b (r 1) = (h ⟨p.site + e p.dir1, p.dir2⟩ : A))
    (hr₂ : Φ b (r 2) = (h ⟨p.site + e p.dir2, p.dir1⟩ : A))
    (hr₃ : Φ b (r 3) = (h ⟨p.site, p.dir2⟩ : A))
    (hr₄ : Φ b (r 4) = covariantGrad e η U (fun l ↦ (h l : A)) p.dir1 ⟨p.site, p.dir2⟩)
    (hr₅ : Φ b (r 5) = covariantGrad e η U (fun l ↦ (h l : A)) p.dir2 ⟨p.site, p.dir1⟩) :
    ‖((plaquetteHolonomy e (twistField U (η • h)) p : unitary A) : A) - 1‖ <
      2 * ε * η ^ 2 + 3 * C_H * B₃ * (3 + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 7 * ε *
        η ^ 2 * Real.exp (-(ρ * D)) := by
  have hQ : 0 ≤ 512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀ := by positivity
  have hrow (k : Fin 6) : ‖Φ b (r k)‖ ≤
      C_H * B₃ * (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) * Real.exp (-(ρ * D)) := by
    have hk := Matrix.mul_norm_apply_le_of_hasDerivAt_measuredApply hρ hWJ h0 hd hK hQ hb hS
      (r k) (hD k)
    rw [hcK] at hk
    exact (le_mul_of_one_le_left (norm_nonneg _) (hWr k)).trans hk
  have hz1 : Real.exp (-(ρ * D)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hρ hD0))
  have hCB : 0 ≤ C_H * B₃ := hcK ▸ cK.2
  have h0' := hrow 0
  have h1' := hrow 1
  have h2' := hrow 2
  have h3' := hrow 3
  have h4' := hrow 4
  have h5' := hrow 5
  rw [hr₀] at h0'
  rw [hr₁] at h1'
  rw [hr₂] at h2'
  rw [hr₃] at h3'
  rw [hr₄] at h4'
  rw [hr₅] at h5'
  exact norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven e U h p hη hη1 hε hε4
    (Real.exp_pos _).le hz1 hCB hγ₀ hM rfl hc1 hU h0' h1' h2' h3' h4' h5'

/-- **The localized plaquette defect at the native metric** (research note rs100 (4.4)–(4.7) with
(4.5a)): `norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven_of_hasDerivAt` with the
kernel positions the block labels `⌊s⌋ = layerCorner s` at depth `k` of torus sites `sI`, `sJ` of
a truncated response tower `T`, at the hierarchy distance `T.dist`
(`TruncatedResponseTower.pseudoMetricSpace`): if the six readout rows are at torus distance at
least `D` from the sites of `S` and `2 #ι ≤ L^{-k} D`, then `‖(e^{i η h} U)(∂p) - 1‖ <
2 ε η² + 3 C_H B₃ B₇ M⁷ ε η² e^{-ρ (L^{-k} D - 2 #ι)}`
(`TruncatedResponseTower.pow_mul_dist_sub_le_dist_layerCorner`). Auxiliary, NOT CMP 122 (1989)
175, (1.80) (Divergences row CMP122a-1.80-LOC). -/
theorem norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven_of_hasDerivAt_layerCorner
    {ιT I J R : Type*} [Fintype ιT] [DecidableEq ιT] (T : TruncatedResponseTower ιT)
    [Fintype I] [Fintype J] [NormedRing R] [NormedAlgebra ℝ R] [Module R A] [IsBoundedSMul R A]
    (e : ι → X) (U : LatticeLink X ι → unitary A) (h : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {η ε C_H B₃ γ₀ M ρ D : ℝ} {cK : NNReal} (hη : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hγ₀ : 0 < γ₀) (hM : 0 ≤ M)
    (hcK : (cK : ℝ) = C_H * B₃) (hc1 : C_H * B₃ * (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) ≤ 1)
    (hU : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < 2 * ε * η ^ 2) (hρ : 0 ≤ ρ)
    (hD0 : 2 * (Fintype.card ιT : ℝ) ≤ (T.L : ℝ)⁻¹ ^ T.depth * D)
    {sI : I → ιT → ZMod T.n} {sJ : J → ιT → ZMod T.n} {μJ : J → ℝ} {WI : I → ℝ}
    {WJ : J → ℝ} (hWJ : ∀ z, 0 < WJ z) {Φ : (J → A) → I → A} (h0 : Φ 0 = 0) {b : J → A}
    {K : ℝ → Matrix I J R}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ (s • b)) (Matrix.measuredApply μJ (K t) b) t)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.weightedRowNorm (Matrix.expWeight ρ fun x z ↦
      T.dist (Multiscale.layerCorner T.L T.depth T.Ω (sI x))
        (Multiscale.layerCorner T.L T.depth T.Ω (sJ z)))
        (Matrix.forwardKernel μJ WI WJ (K t)) ≤ cK)
    (hb : ∀ z, WJ z * ‖b z‖ ≤ 512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) {S : Set J}
    (hS : ∀ z ∉ S, b z = 0) (r : Fin 6 → I) (hWr : ∀ k, 1 ≤ |WI (r k)|)
    (hD : ∀ k, ∀ z ∈ S, D ≤ (SimpleGraph.addCayley
      (Set.range fun μ : ιT ↦ (Pi.single μ 1 : ιT → ZMod T.n))).dist (sI (r k)) (sJ z))
    (hr₀ : Φ b (r 0) = (h ⟨p.site, p.dir1⟩ : A))
    (hr₁ : Φ b (r 1) = (h ⟨p.site + e p.dir1, p.dir2⟩ : A))
    (hr₂ : Φ b (r 2) = (h ⟨p.site + e p.dir2, p.dir1⟩ : A))
    (hr₃ : Φ b (r 3) = (h ⟨p.site, p.dir2⟩ : A))
    (hr₄ : Φ b (r 4) = covariantGrad e η U (fun l ↦ (h l : A)) p.dir1 ⟨p.site, p.dir2⟩)
    (hr₅ : Φ b (r 5) = covariantGrad e η U (fun l ↦ (h l : A)) p.dir2 ⟨p.site, p.dir1⟩) :
    ‖((plaquetteHolonomy e (twistField U (η • h)) p : unitary A) : A) - 1‖ <
      2 * ε * η ^ 2 + 3 * C_H * B₃ * (3 + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 7 * ε *
        η ^ 2 * Real.exp (-(ρ * ((T.L : ℝ)⁻¹ ^ T.depth * D - 2 * Fintype.card ιT))) := by
  let _ : PseudoMetricSpace (ιT → ZMod T.n) := T.pseudoMetricSpace
  have hLk : 0 ≤ (T.L : ℝ)⁻¹ ^ T.depth := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  refine norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven_of_hasDerivAt e U h p hη
    hη1 hε hε4 hγ₀ hM hcK hc1 hU hρ (sub_nonneg.2 hD0)
    (pI := fun x ↦ Multiscale.layerCorner T.L T.depth T.Ω (sI x))
    (pJ := fun z ↦ Multiscale.layerCorner T.L T.depth T.Ω (sJ z)) hWJ h0 hd hK hb hS r hWr
    (fun k z hz ↦ ?_) hr₀ hr₁ hr₂ hr₃ hr₄ hr₅
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (hD k z hz) hLk) _).trans
    (T.pow_mul_dist_sub_le_dist_layerCorner (sI (r k)) (sJ z))

/-- **The core minimizer and the localized defect of its response** (research note rs100
(3.3)–(3.4) and (4.4)–(4.7), assembled with the core field extended by zero): the core problem of
`LargeField.exists_coreCritical_of_coercive_of_ceiling` at `D = 100 M` on `ℓ²(ι_c, B)` has a
critical point `b` of radius `R_ε = 512 B₃² (100 M)⁷ ε / γ₀`, unique in that ball and a strict
minimum there, and, if every core field `b` of that ball, extended by zero along the injective
`e_J : ι_c → J` through `κ : B →L[ℝ] A` with `W_J(e_J i) ‖κ‖ ≤ 1`, has a response `Φ` and readout
rows of the relative field `h b` as in
`norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven_of_hasDerivAt`, at distance at least
`D ≥ 0` from the core positions, then `‖(e^{i η h b} U)(∂p) - 1‖ <
2 ε η² + 3 C_H B₃ B₇ M⁷ ε η² e^{-ρ D}`. Auxiliary, NOT CMP 122 (1989) 175, (1.80): the box problem
of `U_{k,Z}(V_Λ)`, its response map, kernel bound and readout rows are owed (Divergences row
CMP122a-1.80-LOC). -/
theorem exists_coreCritical_norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven
    {ιc B I J P R : Type*} [Fintype ιc] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B]
    [Fintype I] [Fintype J] [PseudoMetricSpace P] [NormedRing R] [NormedAlgebra ℝ R]
    [Module R A] [IsBoundedSMul R A] (e : ι → X) (U : LatticeLink X ι → unitary A)
    (p : LatticePlaquette X ι) {η ε C_H B₃ γ₀ M ρ D C_N r₀ : ℝ} {cK : NNReal} (hη : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hγ₀ : 0 < γ₀) (hM : 0 < M)
    {Kc : PiLp 2 (fun _ : ιc ↦ B) →L[ℝ] PiLp 2 (fun _ : ιc ↦ B)} {f : PiLp 2 (fun _ : ιc ↦ B)}
    {N : PiLp 2 (fun _ : ιc ↦ B) → PiLp 2 (fun _ : ιc ↦ B)} {Act : PiLp 2 (fun _ : ιc ↦ B) → ℝ}
    (hC_N : 0 ≤ C_N) (hKc : ∀ x, γ₀ / (8 * (100 * M) ^ 5) * ‖x‖ ^ 2 ≤ inner ℝ x (Kc x))
    (hcard : (Fintype.card ιc : ℝ) ≤ 64 * (100 * M) ^ 4) (hf : ∀ i, ‖f i‖ ≤ 4 * B₃ ^ 2 * ε)
    (hN0 : N 0 = 0)
    (hN : ∀ s ≤ r₀, ∀ x y : PiLp 2 (fun _ : ιc ↦ B), ‖WithLp.ofLp x‖ ≤ s →
      ‖WithLp.ofLp y‖ ≤ s → ‖WithLp.ofLp (N x - N y)‖ ≤ C_N * s * ‖WithLp.ofLp (x - y)‖)
    (hr₀ : 512 * B₃ ^ 2 * (100 * M) ^ 7 * ε ≤ γ₀ * r₀)
    (hceil : 65536 * C_N * B₃ ^ 2 * (100 * M) ^ 14 * ε ≤ γ₀ ^ 2)
    (hA : ∀ x ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ιc ↦ B))
      (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀), HasGradientAt Act (Kc x + f + N x) x)
    (hcK : (cK : ℝ) = C_H * B₃) (hc1 : C_H * B₃ * (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) ≤ 1)
    (hU : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < 2 * ε * η ^ 2) (hρ : 0 ≤ ρ)
    (hD0 : 0 ≤ D) {pI : I → P} {pJ : J → P} {μJ : J → ℝ} {WI : I → ℝ} {WJ : J → ℝ}
    (hWJ : ∀ z, 0 < WJ z) (eJ : ιc → J) (heJ : Function.Injective eJ) (κ : B →L[ℝ] A)
    (hWκ : ∀ i, WJ (eJ i) * ‖κ‖ ≤ 1) {Φ : (J → A) → I → A} (h0 : Φ 0 = 0)
    {K : PiLp 2 (fun _ : ιc ↦ B) → ℝ → Matrix I J R}
    (h : PiLp 2 (fun _ : ιc ↦ B) → LatticeLink X ι → selfAdjoint A) (r : Fin 6 → I)
    (hWr : ∀ k, 1 ≤ |WI (r k)|) (hD : ∀ k i, D ≤ dist (pI (r k)) (pJ (eJ i)))
    (hresp : ∀ b ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ιc ↦ B))
        (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ ↦ Φ (s • Function.extend eJ (fun i ↦ κ (b i)) 0))
        (Matrix.measuredApply μJ (K b t) (Function.extend eJ (fun i ↦ κ (b i)) 0)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.weightedRowNorm (Matrix.expWeight ρ
        fun x z ↦ dist (pI x) (pJ z)) (Matrix.forwardKernel μJ WI WJ (K b t)) ≤ cK) ∧
      Φ (Function.extend eJ (fun i ↦ κ (b i)) 0) (r 0) = (h b ⟨p.site, p.dir1⟩ : A) ∧
      Φ (Function.extend eJ (fun i ↦ κ (b i)) 0) (r 1) =
        (h b ⟨p.site + e p.dir1, p.dir2⟩ : A) ∧
      Φ (Function.extend eJ (fun i ↦ κ (b i)) 0) (r 2) =
        (h b ⟨p.site + e p.dir2, p.dir1⟩ : A) ∧
      Φ (Function.extend eJ (fun i ↦ κ (b i)) 0) (r 3) = (h b ⟨p.site, p.dir2⟩ : A) ∧
      Φ (Function.extend eJ (fun i ↦ κ (b i)) 0) (r 4) =
        covariantGrad e η U (fun l ↦ (h b l : A)) p.dir1 ⟨p.site, p.dir2⟩ ∧
      Φ (Function.extend eJ (fun i ↦ κ (b i)) 0) (r 5) =
        covariantGrad e η U (fun l ↦ (h b l : A)) p.dir2 ⟨p.site, p.dir1⟩) :
    ∃ b ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ιc ↦ B))
        (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀), Kc b + f + N b = 0 ∧
      (∀ b' ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ιc ↦ B))
        (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀), Kc b' + f + N b' = 0 → b' = b) ∧
      (∀ c ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ιc ↦ B))
        (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀),
        Act b + γ₀ / (32 * (100 * M) ^ 5) * ‖c - b‖ ^ 2 ≤ Act c) ∧
      ‖((plaquetteHolonomy e (twistField U (η • h b)) p : unitary A) : A) - 1‖ <
        2 * ε * η ^ 2 + 3 * C_H * B₃ * (3 + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 7 * ε *
          η ^ 2 * Real.exp (-(ρ * D)) := by
  refine (LargeField.exists_coreCritical_of_coercive_of_ceiling hγ₀ (by positivity) hε hC_N hKc
    hcard hf hN0 hN hr₀ hceil hA).elim fun b hb ↦ ?_
  obtain ⟨hbR, hcrit, huniq, hmin, hi⟩ := hb
  obtain ⟨hd, hK, h₀, h₁, h₂, h₃, h₄, h₅⟩ := hresp b hbR
  have hR0 : 0 ≤ 512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀ := by positivity
  have hext : ∀ z, WJ z * ‖Function.extend eJ (fun i ↦ κ (b i)) (0 : J → A) z‖ ≤
      512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀ := fun z ↦ by
    by_cases hz : ∃ i, eJ i = z
    · obtain ⟨i, rfl⟩ := hz
      rw [heJ.extend_apply]
      calc WJ (eJ i) * ‖κ (b i)‖ ≤ WJ (eJ i) * (‖κ‖ * ‖b i‖) :=
            mul_le_mul_of_nonneg_left (κ.le_opNorm _) (hWJ _).le
        _ = WJ (eJ i) * ‖κ‖ * ‖b i‖ := (mul_assoc _ _ _).symm
        _ ≤ 1 * (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) :=
            mul_le_mul (hWκ i) (hi i) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [Function.extend_apply' _ _ _ hz, Pi.zero_apply, norm_zero, mul_zero]
      exact hR0
  have hS : ∀ z ∉ Set.range eJ, Function.extend eJ (fun i ↦ κ (b i)) (0 : J → A) z = 0 :=
    fun z hz ↦ by rw [Function.extend_apply' _ _ _ hz, Pi.zero_apply]
  have hDS : ∀ k, ∀ z ∈ Set.range eJ, D ≤ dist (pI (r k)) (pJ z) := by
    rintro k _ ⟨i, rfl⟩
    exact hD k i
  exact ⟨b, hbR, hcrit, huniq, hmin,
    norm_plaquetteHolonomy_twistField_smul_sub_one_lt_pow_seven_of_hasDerivAt e U (h b) p hη hη1
      hε hε4 hγ₀ hM.le hcK hc1 hU hρ hD0 hWJ h0 hd hK hext hS r hWr hDS h₀ h₁ h₂ h₃ h₄ h₅⟩

end PlaquetteDefect

/-! ### The expansion on the complexified chart (CMP 102b (24)–(31) for `A ∈ 𝔤^c`) -/

section ComplexExpansion

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A]

omit [LinearOrder ι] in
/-- **The covariant generators at a unitary background have the norms of the field on the links
of the path** (the complex form of `sum_norm_backgroundGenerators`). -/
theorem sum_norm_covPathGens (e : ι → X) (W : LatticeLink X ι → unitary A)
    (Z : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    ((covPathGens e W Z x w).map (‖·‖)).sum = ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [covPathGens_cons, pathLinks_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.map_map, ← ih]
    have h : (fun z : A ↦ ‖z‖) ∘ unitaryConj (stepTransport e W x s) = fun z ↦ ‖z‖ :=
      funext fun z ↦ norm_unitaryConj_apply _ z
    rw [h]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;>
      simp [covStepGen_unitary, stepLink, norm_neg, norm_unitaryConj_apply]

/-- **A trace of products of exponentials along a line, split by degree**: for lists `y`, `y′`,
elements `P`, `P′` and real `t`, `τ (∏ exp (t y) P) + τ (P′ ∏ exp (t y′))` is
`∑_{k<n} t^k (τ ((T_{k+1} - T_k)(y) P) + τ (P′ (T_{k+1} - T_k)(y′)))` plus the remainder
`τ (R_n(t y) P) + τ (P′ R_n(t y′))`, `R_n = ∏ exp - T_n` (`List.expProdTaylor_map_smul`). -/
theorem trace_prod_exp_smul_add_eq (τ : A →L[ℂ] ℂ) (y y' : List A) (P P' : A) (t : ℝ)
    (n : ℕ) :
    τ (((y.map (t • ·)).map exp).prod * P) + τ (P' * ((y'.map (t • ·)).map exp).prod) =
      ∑ k ∈ Finset.range n, (t : ℂ) ^ k * (τ ((List.expProdTaylor (k + 1) y -
          List.expProdTaylor k y) * P) + τ (P' * (List.expProdTaylor (k + 1) y' -
            List.expProdTaylor k y'))) +
        (τ ((((y.map (t • ·)).map exp).prod - List.expProdTaylor n (y.map (t • ·))) * P) +
          τ (P' * (((y'.map (t • ·)).map exp).prod - List.expProdTaylor n (y'.map (t • ·))))) := by
  have h1 := List.expProdTaylor_map_smul t n y
  have h2 := List.expProdTaylor_map_smul t n y'
  have hs (k : ℕ) (a : A) : τ ((t ^ k : ℝ) • a) = (t : ℂ) ^ k * τ a := by
    rw [ContinuousLinearMap.map_smul_of_tower, Complex.real_smul, Complex.ofReal_pow]
  generalize ((y.map (t • ·)).map exp).prod = E at *
  generalize ((y'.map (t • ·)).map exp).prod = E' at *
  rw [show E = List.expProdTaylor n (y.map (t • ·)) + (E - List.expProdTaylor n (y.map (t • ·)))
      by abel,
    show E' = List.expProdTaylor n (y'.map (t • ·)) +
      (E' - List.expProdTaylor n (y'.map (t • ·))) by abel]
  rw [add_sub_cancel_left, add_sub_cancel_left, h1, h2]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, map_add, map_sum, smul_mul_assoc,
    mul_smul_comm, hs, Finset.sum_add_distrib]
  ring

/-- **The holomorphic plaquette term along the complexified chart, split by degree** (T. Bałaban,
CMP 102 (1985) 277, (24)–(25), `balaban1985-3/sections/B. An Expansion of the Action.md`:23, :29,
for `A` in the complexified Lie algebra, :61; the holomorphic half-sum of research note rs77
(2.4)): for any field `Z` with values in `A`, real `t` and `V = exp (i t Z) W` (`expField`), with
`y = i g`, `y′ = -i g^{rev}`, `g` the covariant generators of `Z` on the boundary of `p`
(`covPathGens`) and `W_p` the background holonomy,
`τ V(∂p) + τ V(∂p)⁻¹ = ∑_{k<4} t^k (τ ((T_{k+1} - T_k)(y) W_p) + τ (W_p⁻¹ (T_{k+1} - T_k)(y′))) +
τ (R₄(t y) W_p) + τ (W_p⁻¹ R₄(t y′))`, `R₄ = ∏ exp - T₄`. -/
theorem trace_plaquetteHolonomy_expField_smul_add_inv_eq (e : ι → X) (τ : A →L[ℂ] ℂ)
    (W : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A) (t : ℝ)
    (p : LatticePlaquette X ι) {y y' : List A}
    (hy : y = (covPathGens e W Z p.site (plaquetteWord p)).map (Complex.I • ·))
    (hy' : y' = (covPathGens e W Z p.site (plaquetteWord p)).reverse.map ((-Complex.I) • ·)) :
    τ ((plaquetteHolonomy e (expField (t • Z) * (Unitary.toUnits ∘ W)) p : Aˣ) : A) +
        τ (((plaquetteHolonomy e (expField (t • Z) * (Unitary.toUnits ∘ W)) p)⁻¹ : Aˣ) : A) =
      ∑ k ∈ Finset.range 4, (t : ℂ) ^ k * (τ ((List.expProdTaylor (k + 1) y -
          List.expProdTaylor k y) * ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) * (List.expProdTaylor (k + 1) y' -
          List.expProdTaylor k y'))) +
      (τ ((((y.map (t • ·)).map exp).prod - List.expProdTaylor 4 (y.map (t • ·))) *
          ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          (((y'.map (t • ·)).map exp).prod - List.expProdTaylor 4 (y'.map (t • ·))))) := by
  rw [← trace_prod_exp_smul_add_eq]
  have hc : (t • Z : LatticeLink X ι → A) = (t : ℂ) • Z := (Complex.coe_smul t Z).symm
  have hf (c : ℂ) (a : A) : c • ((t : ℂ) • a) = t • (c • a) := by
    rw [smul_comm, Complex.coe_smul]
  congr 2
  · rw [plaquetteHolonomy_eq_pathHolonomy, hc, coe_pathHolonomy_expField_mul, covPathGens_smul,
      ← plaquetteHolonomy_eq_pathHolonomy, hy]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a _ ↦ by simp only [Function.comp_apply, hf]
  · rw [plaquetteHolonomy_eq_pathHolonomy, hc, coe_pathHolonomy_expField_mul_inv,
      covPathGens_smul, ← plaquetteHolonomy_eq_pathHolonomy, hy', ← List.map_reverse]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a _ ↦ by simp only [Function.comp_apply, hf]

/-- **The quartic remainder on the complexified chart** (T. Bałaban, CMP 102 (1985) 277, (31),
`balaban1985-3/sections/B. An Expansion of the Action.md`:65, for `A` in the complexified Lie
algebra, :61): in the setting of `trace_plaquetteHolonomy_expField_smul_add_inv_eq` for
`m × m` matrices with the trace, the part of degree `≥ 4` of the holomorphic plaquette term
`1 - (2m)⁻¹ (tr V(∂p) + tr V(∂p)⁻¹)` is at most `(|t| |Z|(∂p))⁴ e^{|t| |Z|(∂p)} / 4!`,
`|Z|(∂p) = ∑_{b ∈ ∂p} ‖Z b‖` (operator norms), for every complex field `Z`. -/
theorem norm_trace_quarticRemainder_expField_le {m : Type*} [Fintype m] [DecidableEq m]
    (e : ι → X) (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (Z : LatticeLink X ι → Matrix m m ℂ) (t : ℝ) (p : LatticePlaquette X ι)
    {y y' : List (Matrix m m ℂ)}
    (hy : y = (covPathGens e W Z p.site (plaquetteWord p)).map (Complex.I • ·))
    (hy' : y' = (covPathGens e W Z p.site (plaquetteWord p)).reverse.map ((-Complex.I) • ·)) :
    ‖-(2 * (Fintype.card m : ℂ))⁻¹ * (traceCLM m ((((y.map (t • ·)).map exp).prod -
        List.expProdTaylor 4 (y.map (t • ·))) *
          ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) +
      traceCLM m ((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix m m ℂ)) : Matrix m m ℂ) *
        (((y'.map (t • ·)).map exp).prod - List.expProdTaylor 4 (y'.map (t • ·)))))‖ ≤
      (|t| * ((pathLinks e p.site (plaquetteWord p)).map fun l ↦ ‖Z l‖).sum) ^ 4 *
        Real.exp (|t| * ((pathLinks e p.site (plaquetteWord p)).map fun l ↦ ‖Z l‖).sum) / 24 := by
  set σ := ((pathLinks e p.site (plaquetteWord p)).map fun l ↦ ‖Z l‖).sum with hσ_def
  have hσ0 : 0 ≤ σ := List.sum_nonneg fun _ h ↦ by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
    exact norm_nonneg _
  rcases isEmpty_or_nonempty m with hm | hm
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, inv_zero, neg_zero, zero_mul,
      norm_zero]
    positivity
  have hg := sum_norm_covPathGens e W Z p.site (plaquetteWord p)
  rw [← hσ_def] at hg
  have hn (c : ℂ) (hc : ‖c‖ = 1) (L : List (Matrix m m ℂ)) :
      (((L.map (c • ·)).map (t • ·)).map (‖·‖)).sum = |t| * (L.map (‖·‖)).sum := by
    simp only [List.map_map]
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun a _ ↦ by
      simp only [Function.comp_apply, norm_smul, hc, one_mul, Real.norm_eq_abs]
  have hR (L : List (Matrix m m ℂ)) (hL : (L.map (‖·‖)).sum = |t| * σ) :
      ‖((L.map exp).prod - List.expProdTaylor 4 L)‖ ≤ (|t| * σ) ^ 4 * Real.exp (|t| * σ) / 24 := by
    refine (List.norm_prod_exp_sub_expProdTaylor_le 4 _).trans ?_
    rw [hL]
    refine (Real.exp_sub_sum_range_le_pow_mul_exp 4 (by positivity)).trans_eq ?_
    simp only [Nat.factorial]
    norm_num
  have h1 := hR (y.map (t • ·)) (by rw [hy, hn Complex.I Complex.norm_I, hg])
  have h2 := hR (y'.map (t • ·)) (by
    rw [hy', hn (-Complex.I) (by rw [norm_neg, Complex.norm_I]), List.map_reverse,
      List.sum_reverse, hg])
  have hc : (0 : ℝ) < Fintype.card m := Nat.cast_pos.2 Fintype.card_pos
  have t1 := (MagneticKernel.norm_trace_le ((((y.map (t • ·)).map exp).prod -
    List.expProdTaylor 4 (y.map (t • ·))) *
      ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)))
  have t2 := (MagneticKernel.norm_trace_le
    ((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix m m ℂ)) : Matrix m m ℂ) *
      (((y'.map (t • ·)).map exp).prod - List.expProdTaylor 4 (y'.map (t • ·)))))
  rw [CStarRing.norm_mul_coe_unitary] at t1
  rw [CStarRing.norm_coe_unitary_mul] at t2
  rw [norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_two,
    traceCLM_apply, traceCLM_apply]
  calc (2 * (Fintype.card m : ℝ))⁻¹ * ‖_ + _‖
      ≤ (2 * (Fintype.card m : ℝ))⁻¹ *
          (Fintype.card m * ((|t| * σ) ^ 4 * Real.exp (|t| * σ) / 24) +
            Fintype.card m * ((|t| * σ) ^ 4 * Real.exp (|t| * σ) / 24)) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (by positivity)
        · exact t1.trans (mul_le_mul_of_nonneg_left h1 hc.le)
        · exact t2.trans (mul_le_mul_of_nonneg_left h2 hc.le)
    _ = (|t| * σ) ^ 4 * Real.exp (|t| * σ) / 24 := by
        field_simp
        ring

/-- **(31) in the normalisation of the source** (T. Bałaban, CMP 102 (1985) 277, (30)–(31),
`balaban1985-3/sections/B. An Expansion of the Action.md`:59, :65, for `A` in the complexified Lie
algebra, :61): along `V = exp (i t η A) W`, the plaquette term `V₀(A, ∂p)` of
`V₀(A) = ∑_p η^d V₀(A, ∂p)` is `η^{-4}` times the holomorphic plaquette term
`1 - (2m)⁻¹ (tr V(∂p) + tr V(∂p)⁻¹)` of the action `η^{d-4} ∑_p (⋯)`, and its part of degree
`≥ 4` obeys `|V₄(t A, ∂p)| ≤ (|t A|(∂p))⁴ e^{η |t A|(∂p)} / 4!`, `|A|(∂p) = ∑_{b ∈ ∂p} ‖A b‖`,
for every complex matrix field `A`. -/
theorem norm_quarticRemainder_expField_smul_le {m : Type*} [Fintype m] [DecidableEq m]
    (e : ι → X) {η : ℝ} (hη : 0 < η) (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (A : LatticeLink X ι → Matrix m m ℂ) (t : ℝ) (p : LatticePlaquette X ι)
    {y y' : List (Matrix m m ℂ)}
    (hy : y = (covPathGens e W (η • A) p.site (plaquetteWord p)).map (Complex.I • ·))
    (hy' : y' =
      (covPathGens e W (η • A) p.site (plaquetteWord p)).reverse.map ((-Complex.I) • ·)) :
    ‖((η : ℂ) ^ 4)⁻¹ * (-(2 * (Fintype.card m : ℂ))⁻¹ *
      (traceCLM m ((((y.map (t • ·)).map exp).prod - List.expProdTaylor 4 (y.map (t • ·))) *
          ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) +
        traceCLM m ((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix m m ℂ)) : Matrix m m ℂ) *
          (((y'.map (t • ·)).map exp).prod - List.expProdTaylor 4 (y'.map (t • ·))))))‖ ≤
      (|t| * ((pathLinks e p.site (plaquetteWord p)).map fun l ↦ ‖A l‖).sum) ^ 4 *
        Real.exp (η * (|t| * ((pathLinks e p.site (plaquetteWord p)).map fun l ↦ ‖A l‖).sum)) /
          24 := by
  have h := norm_trace_quarticRemainder_expField_le e W (η • A) t p hy hy'
  have hs : ((pathLinks e p.site (plaquetteWord p)).map fun l ↦ ‖(η • A) l‖).sum =
      η * ((pathLinks e p.site (plaquetteWord p)).map fun l ↦ ‖A l‖).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun l _ ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hη.le]
  rw [hs] at h
  generalize ((pathLinks e p.site (plaquetteWord p)).map fun l ↦ ‖A l‖).sum = S at h ⊢
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg hη.le]
  have hη4 : (η ^ 4)⁻¹ * η ^ 4 = 1 := inv_mul_cancel₀ (pow_ne_zero 4 hη.ne')
  calc (η ^ 4)⁻¹ * ‖_‖
      ≤ (η ^ 4)⁻¹ * ((|t| * (η * S)) ^ 4 * Real.exp (|t| * (η * S)) / 24) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((η ^ 4)⁻¹ * η ^ 4) * ((|t| * S) ^ 4 * Real.exp (η * (|t| * S)) / 24) := by
        rw [show |t| * (η * S) = η * (|t| * S) by ring, mul_pow]
        ring
    _ = (|t| * S) ^ 4 * Real.exp (η * (|t| * S)) / 24 := by rw [hη4, one_mul]

omit [AddCommGroup X] [LinearOrder ι] in
/-- **The exponential of a Hermitian field at a unitary background is the twisted field**:
`exp (i Y) W = e^{i Y} W` (`twistField`) in the units. -/
theorem expField_coe_mul_toUnits_eq (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ W) = Unitary.toUnits ∘ twistField W Y := by
  funext l
  ext
  simp [coe_expField, twistField, selfAdjoint.expUnitary_coe]

/-- **On the real slice the holomorphic plaquette term is the Wilson energy** (research note rs77
(2.4)): for a Hermitian field `Y`, real `t` and `V = exp (i t Y) W`,
`1 - (2m)⁻¹ (tr V(∂p) + tr V(∂p)⁻¹) = 1 - m⁻¹ Re tr (e^{i t Y} W)(∂p)`
(`normalizedWilsonEnergy`, `twistField`): the expansions above are those of the action (5) on
the Hermitian chart (`LargeField.zpow_mul_domainWilsonAction_twistField_eq`). -/
theorem one_sub_trace_plaquetteHolonomy_expField_eq {m : Type*} [Fintype m] [DecidableEq m]
    (e : ι → X) (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (Y : LatticeLink X ι → selfAdjoint (Matrix m m ℂ)) (t : ℝ) (p : LatticePlaquette X ι) :
    1 - (2 * (Fintype.card m : ℂ))⁻¹ *
      (traceCLM m ((plaquetteHolonomy e (expField (t • fun l ↦ (Y l : Matrix m m ℂ)) *
          (Unitary.toUnits ∘ W)) p : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) +
        traceCLM m (((plaquetteHolonomy e (expField (t • fun l ↦ (Y l : Matrix m m ℂ)) *
          (Unitary.toUnits ∘ W)) p)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)) =
      (normalizedWilsonEnergy m (plaquetteHolonomy e (twistField W (t • Y)) p) : ℂ) := by
  have hY : (t • fun l ↦ (Y l : Matrix m m ℂ)) = fun l ↦ ((t • Y) l : Matrix m m ℂ) := by
    funext l
    simp [selfAdjoint.val_smul]
  have hV : plaquetteHolonomy e (expField (t • fun l ↦ (Y l : Matrix m m ℂ)) *
      (Unitary.toUnits ∘ W)) p =
        Unitary.toUnits (plaquetteHolonomy e (twistField W (t • Y)) p) := by
    rw [hY, expField_coe_mul_toUnits_eq]
    simp [plaquetteHolonomy, squareHolonomy]
  set V := plaquetteHolonomy e (twistField W (t • Y)) p
  rw [hV, ← map_inv, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply, traceCLM_apply,
    traceCLM_apply, ← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose, normalizedWilsonEnergy_eq_one_sub_reTrace, reTrace_apply,
    Complex.star_def, Complex.add_conj]
  push_cast
  ring

end ComplexExpansion

namespace LargeField

section DomainExpansion

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The expansion of the action on `Ω₀` along the chart** (CMP 102b (26), (29)–(30),
`balaban1985-3/sections/B. An Expansion of the Action.md`:35, :53, :59, with its factor `η^{d-4}`,
`domainWilsonAction` the action (5) on the plaquettes contained in `Ω₀`): if `W` is the background
`U₀` as a `U(n)` field and `U = e^{i t η A} U₀` (`twistField`), then `η^{d-4} A(U)` is
`η^{d-4} A(U₀) + t a₁ + t² a₂ + t³ V⁽³⁾(A) + V₄(t A)`, where `a_k = η^{d-4} ∑_p -n⁻¹ re tr ((T_{k+1}
- T_k)(z_p) W_p)` with `z_p` the background generators of `η A` on `∂p`. The coefficient of `t³`
is the cubic `V⁽³⁾(A)` whose gradient `norm_le_of_physical_gradient_cubicTerm_of_isChartRegular`
bounds, and the rest `V₄` is of order `t⁴` by (31) (`abs_zpow_mul_sum_quarticRemainder_le`). `P`
is any finite set listing the contained plaquettes. For `A` in the complexified Lie algebra (:61)
the plaquette terms are the holomorphic half-sums `1 - (2n)⁻¹ (tr V(∂p) + tr V(∂p)⁻¹)`, expanded
in `trace_plaquetteHolonomy_expField_smul_add_inv_eq` with the remainder (31)
`norm_quarticRemainder_expField_smul_le`; on Hermitian `A` they are the terms here
(`one_sub_trace_plaquetteHolonomy_expField_eq`). -/
theorem zpow_mul_domainWilsonAction_twistField_eq {k : ℕ}
    (Ω₀ : Set (ι → ZMod (towerSize L N k)))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N k)) ι))
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀) (η t : ℝ) (U₀ U : LevelField ι n L N k)
    (W : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary (Matrix n n ℂ))
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → selfAdjoint (Matrix n n ℂ))
    (hW : toUnitaryLevelField U₀ = W) (hU : toUnitaryLevelField U = twistField W (t • η • A)) :
    η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Ω₀ U =
      η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Ω₀ U₀ +
      t * (η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p ∈ P, -(Fintype.card n : ℝ)⁻¹ * reTrace n
        ((List.expProdTaylor 2 (backgroundGenerators (Pi.single · 1) W (η • A) p.site
          (squareWord p)) - List.expProdTaylor 1 (backgroundGenerators (Pi.single · 1) W
            (η • A) p.site (squareWord p))) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) +
      t ^ 2 * (η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p ∈ P, -(Fintype.card n : ℝ)⁻¹ * reTrace n
        ((List.expProdTaylor 3 (backgroundGenerators (Pi.single · 1) W (η • A) p.site
          (squareWord p)) - List.expProdTaylor 2 (backgroundGenerators (Pi.single · 1) W
            (η • A) p.site (squareWord p))) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) +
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
  have hsum (V : LevelField ι n L N k) : domainWilsonAction Ω₀ V = ∑ p ∈ P,
      normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V) p) := by
    classical
    rw [domainWilsonAction, ← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun p ↦ by simp [hP]) fun _ _ ↦ rfl
  rw [hsum U, hsum U₀, hU, hW]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [normalizedWilsonEnergy_plaquetteHolonomy_twistField_smul]
  ring

end DomainExpansion

end LargeField

section Gradient

variable {ι m : Type*} [Fintype ι] [LinearOrder ι] [Fintype m] [DecidableEq m]
  {n : ℕ} [NeZero n]

/-- **The outer closure of the cubic Wilson term on a domain** (research note rs75 (5.2)–(5.3),
rs77 (2.6), background holonomy kept, trace normalization, lattice units `Y = η A`): on the torus
`(ℤ/n)^ι`, let `P` be a set of plaquettes all four corners of which lie in `Ω₀` (as those of
`LargeField.domainWilsonAction`, CMP 102b (5)) and `A` a Hermitian 1-form with the regularity
bounds `IsChartRegular η L Ω K r U₀ A` of the Landau chart, `η > 0`. If `G` is the gradient at a
link `b` in the trace pairing of `∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(η A)) U₀(∂p))`, then
`‖G‖ ≤ 16 (d - 1) r²` and its traceless part is at most `32 (d - 1) r²`, independently of the
colour rank, `K`, `n` and of `A` outside `Ω₀`. -/
theorem norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_isChartRegular {η : ℝ} (hη : 0 < η)
    {L : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {K : ℕ} {r : ℝ}
    (U₀ : LatticeLink (ι → ZMod n) ι → unitary (Matrix m m ℂ))
    (A : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ))
    (hA : IsChartRegular η L Ω K r U₀ fun l ↦ (A l : Matrix m m ℂ))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (hP : ∀ p ∈ P, p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod n)))
    (b : LatticeLink (ι → ZMod n) ι) {G : selfAdjoint (Matrix m m ℂ)}
    (hG : ∀ z : selfAdjoint (Matrix m m ℂ), ((G : Matrix m m ℂ) * z).trace.re =
      deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace m ((List.expProdTaylor 4 (backgroundGenerators
        (Pi.single · 1) U₀ (η • A + t • (Pi.single b z :
          LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ))) p.site (squareWord p)) -
        List.expProdTaylor 3 (backgroundGenerators (Pi.single · 1) U₀ (η • A + t • (Pi.single b z :
          LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ))) p.site (squareWord p))) *
        ((plaquetteHolonomy (Pi.single · 1) U₀ p : unitary (Matrix m m ℂ)) : Matrix m m ℂ))) 0) :
    ‖(G : Matrix m m ℂ)‖ ≤ 16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * r ^ 2 ∧
      ‖(G : Matrix m m ℂ) - ((G : Matrix m m ℂ).trace.re / Fintype.card m) • 1‖ ≤
        2 * (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * r ^ 2) := by
  refine norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_norm_le (Pi.single · 1) U₀ P (η • A) b
    (fun p hp _ l hl ↦ ?_) hG
  have hd : l ∈ domainLinks (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)) (Ω 0 : Set (ι → ZMod n)) :=
    mem_domainLinks_of_mem_pathLinks_squareWord (hP p hp) hl
  have hs : l.site ∈ Ω 0 := (endpoints_mem_of_mem_domainLinks hd).1
  have h : ‖(A l : Matrix m m ℂ)‖ ≤ r * ((L : ℝ) ^ 0 * η)⁻¹ :=
    IsChartRegular.norm_le (A := fun l ↦ (A l : Matrix m m ℂ)) (b := l) hA (Nat.zero_le K)
      (Or.inl hs)
  rw [pow_zero, one_mul] at h
  have e : ((η • A) l : Matrix m m ℂ) = (η : ℂ) • (A l : Matrix m m ℂ) := by
    rw [Pi.smul_apply, selfAdjoint.val_smul, Complex.coe_smul]
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  calc η * ‖(A l : Matrix m m ℂ)‖ ≤ η * (r * η⁻¹) := mul_le_mul_of_nonneg_left h hη.le
    _ = r := by field_simp

/-- **The outer closure in the physical pairing** (research note rs75 (5.1)–(5.3)): the pairing
`⟨A, B⟩ = η^d ∑_b n⁻¹ re tr (A_b B_b)` is rs75's convention for the scalar product "with respect
to bonds in `Ω₀` in `η`-scale" of CMP 102b (`G.md`:111; consistent with (27), `B.md`:41), not a
printed display. Let `P`, `A` and `U₀` be as in
`norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_isChartRegular`, and `V⁽³⁾(A) = η^{d-4} ∑_{p ∈ P}
-n⁻¹ re tr ((T₄ - T₃)(z_p(η A)) U₀(∂p))` the cubic coefficient of the action on `Ω₀` along the
chart (`LargeField.zpow_mul_domainWilsonAction_twistField_eq`). If `G` represents its gradient at
`b` in the physical pairing, `η^d n⁻¹ re tr (G z) = d/dt V⁽³⁾(A + t z δ_b)|₀`, then
`‖G‖ ≤ 16 (d - 1) r² η⁻³` and its traceless part is at most twice this (the proof: `-η³ G`
represents the lattice-unit gradient of that theorem). -/
theorem norm_le_of_physical_gradient_cubicTerm_of_isChartRegular {η : ℝ} (hη : 0 < η)
    {L : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {K : ℕ} {r : ℝ}
    (U₀ : LatticeLink (ι → ZMod n) ι → unitary (Matrix m m ℂ))
    (A : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ))
    (hA : IsChartRegular η L Ω K r U₀ fun l ↦ (A l : Matrix m m ℂ))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (hP : ∀ p ∈ P, p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod n)))
    (b : LatticeLink (ι → ZMod n) ι) {G : selfAdjoint (Matrix m m ℂ)}
    (hG : ∀ z : selfAdjoint (Matrix m m ℂ),
      η ^ Fintype.card ι * ((Fintype.card m : ℝ)⁻¹ * ((G : Matrix m m ℂ) * z).trace.re) =
        deriv (fun t : ℝ ↦ η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p ∈ P,
          -(Fintype.card m : ℝ)⁻¹ * reTrace m ((List.expProdTaylor 4
            (backgroundGenerators (Pi.single · 1) U₀
              (η • (A + t • (Pi.single b z : LatticeLink (ι → ZMod n) ι →
                selfAdjoint (Matrix m m ℂ)))) p.site (squareWord p)) -
            List.expProdTaylor 3 (backgroundGenerators (Pi.single · 1) U₀
              (η • (A + t • (Pi.single b z : LatticeLink (ι → ZMod n) ι →
                selfAdjoint (Matrix m m ℂ)))) p.site (squareWord p))) *
            ((plaquetteHolonomy (Pi.single · 1) U₀ p : unitary (Matrix m m ℂ)) :
              Matrix m m ℂ))) 0) :
    ‖(G : Matrix m m ℂ)‖ ≤ 16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * r ^ 2 / η ^ 3 ∧
      ‖(G : Matrix m m ℂ) - ((G : Matrix m m ℂ).trace.re / Fintype.card m) • 1‖ ≤
        2 * (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * r ^ 2 / η ^ 3) := by
  have hη3 : 0 < η ^ 3 := pow_pos hη 3
  rcases isEmpty_or_nonempty m with hm | hm
  · have h0 : ∀ M : Matrix m m ℂ, ‖M‖ = 0 := fun M ↦ by rw [Subsingleton.elim M 0, norm_zero]
    rw [h0, h0]
    have : 0 ≤ 16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * r ^ 2 / η ^ 3 :=
      div_nonneg (by positivity) hη3.le
    exact ⟨this, by linarith⟩
  have hc : (Fintype.card m : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have hGl (z : selfAdjoint (Matrix m m ℂ)) :
      ((((-η ^ 3) • G : selfAdjoint (Matrix m m ℂ)) : Matrix m m ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace m ((List.expProdTaylor 4 (backgroundGenerators
          (Pi.single · 1) U₀ (η • A + t • (Pi.single b z : LatticeLink (ι → ZMod n) ι →
            selfAdjoint (Matrix m m ℂ))) p.site (squareWord p)) - List.expProdTaylor 3
              (backgroundGenerators (Pi.single · 1) U₀ (η • A + t • (Pi.single b z :
                LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ))) p.site
                  (squareWord p))) * ((plaquetteHolonomy (Pi.single · 1) U₀ p :
                    unitary (Matrix m m ℂ)) : Matrix m m ℂ))) 0 := by
    generalize hF : (fun t : ℝ ↦ ∑ p ∈ P, reTrace m ((List.expProdTaylor 4 (backgroundGenerators
          (Pi.single · 1) U₀ (η • A + t • (Pi.single b z : LatticeLink (ι → ZMod n) ι →
            selfAdjoint (Matrix m m ℂ))) p.site (squareWord p)) - List.expProdTaylor 3
              (backgroundGenerators (Pi.single · 1) U₀ (η • A + t • (Pi.single b z :
                LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ))) p.site
                  (squareWord p))) * ((plaquetteHolonomy (Pi.single · 1) U₀ p :
                    unitary (Matrix m m ℂ)) : Matrix m m ℂ))) = F
    have h := hG z
    have e1 : (fun t : ℝ ↦ η ^ ((Fintype.card ι : ℤ) - 4) * ∑ p ∈ P,
          -(Fintype.card m : ℝ)⁻¹ * reTrace m ((List.expProdTaylor 4
            (backgroundGenerators (Pi.single · 1) U₀
              (η • (A + t • (Pi.single b z : LatticeLink (ι → ZMod n) ι →
                selfAdjoint (Matrix m m ℂ)))) p.site (squareWord p)) -
            List.expProdTaylor 3 (backgroundGenerators (Pi.single · 1) U₀
              (η • (A + t • (Pi.single b z : LatticeLink (ι → ZMod n) ι →
                selfAdjoint (Matrix m m ℂ)))) p.site (squareWord p))) *
            ((plaquetteHolonomy (Pi.single · 1) U₀ p : unitary (Matrix m m ℂ)) :
              Matrix m m ℂ))) =
        fun t ↦ -(η ^ ((Fintype.card ι : ℤ) - 4) * (Fintype.card m : ℝ)⁻¹) * F (η * t) := by
      funext t
      rw [← hF]
      simp only [smul_add, smul_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [e1, deriv_const_mul_field, deriv_comp_mul_left, mul_zero, smul_eq_mul,
      zpow_sub₀ hη.ne', zpow_natCast] at h
    rw [selfAdjoint.val_smul, smul_mul_assoc, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    field_simp at h
    linarith
  obtain ⟨h1, h2⟩ := norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_isChartRegular hη U₀ A hA P hP
    b hGl
  rw [selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη3] at h1
  have e : (((-η ^ 3) • G : selfAdjoint (Matrix m m ℂ)) : Matrix m m ℂ) -
      (((((-η ^ 3) • G : selfAdjoint (Matrix m m ℂ)) : Matrix m m ℂ)).trace.re /
        Fintype.card m) • 1 =
      (-η ^ 3) • ((G : Matrix m m ℂ) - ((G : Matrix m m ℂ).trace.re / Fintype.card m) • 1) := by
    rw [selfAdjoint.val_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, smul_sub,
      smul_smul, mul_div_assoc]
  rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη3] at h2
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hη3]
    linarith
  · rw [← mul_div_assoc, le_div_iff₀ hη3]
    linarith


end Gradient

/-! ### The zero extension of a chart field (research note rs77 §2.2) -/

section ZeroExtension

variable {ι m : Type*} [Fintype ι] [LinearOrder ι] [Fintype m] [DecidableEq m]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}

/-- **The zero extension of a regular chart field is regular at twice the radius** (research note
rs77 §2.2): on a domain sequence with separation `ϱ ≥ 1`, if `A` obeys the Landau-chart bounds
`IsChartRegular η L Ω K r U₀ A`, then so does `A` restricted to the links meeting `Ω₀` and
extended by zero (`Set.indicator`), with `2 r` for `r`: the values on the tested bonds are
unchanged, a covariant difference over a bond meeting `Ω_j`, `j ≥ 1`, reads only links meeting
`Ω₀`, and at `j = 0` each of its two terms is at most `r/η`. Its exterior amplitude is zero, so
the outer closure `norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_isChartRegular` applies to it on
any plaquette set, at radius `2 r`. -/
theorem Multiscale.IsChartRegular.indicator_meets {η : ℝ} (hη : 0 < η)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 1 ≤ ϱ) {r : ℝ}
    {U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.unitaryGroup m ℂ}
    {A : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix m m ℂ}
    (hA : Multiscale.IsChartRegular η L Ω K r U₀ A) :
    Multiscale.IsChartRegular η L Ω K (2 * r) U₀
      ({l | l.site ∈ Ω 0 ∨ l.site + Pi.single l.dir 1 ∈ Ω 0}.indicator A) := by
  set S : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι) :=
    {l | l.site ∈ Ω 0 ∨ l.site + Pi.single l.dir 1 ∈ Ω 0} with hS
  intro j hj b hb
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hx : 0 < ((L : ℝ) ^ j * η)⁻¹ := by positivity
  obtain ⟨hv, hg⟩ := hA j hj b hb
  have hr : 0 ≤ r := (mul_nonneg_iff_of_pos_right hx).1 ((norm_nonneg _).trans hv)
  have hbS : b ∈ S := hb.imp (fun h ↦ hΩ.antitone_le (Nat.zero_le j) hj h)
    (fun h ↦ hΩ.antitone_le (Nat.zero_le j) hj h)
  refine ⟨?_, fun ν ↦ ?_⟩
  · rw [Set.indicator_of_mem hbS]
    refine hv.trans ?_
    have := mul_nonneg hr hx.le
    linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have hc (c : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
        ‖S.indicator A c‖ ≤ r * ((L : ℝ) ^ 0 * η)⁻¹ := by
      by_cases hcS : c ∈ S
      · rw [Set.indicator_of_mem hcS]
        exact hA.norm_le (Nat.zero_le K) hcS
      · rw [Set.indicator_of_notMem hcS, norm_zero]
        exact mul_nonneg hr hx.le
    rw [Multiscale.oneFormGradientAt_eq]
    have hconj : ‖(U₀ ⟨b.site, b.dir⟩ : Matrix m m ℂ) *
        S.indicator A ⟨b.site + Pi.single b.dir 1, ν⟩ * star (U₀ ⟨b.site, b.dir⟩ : Matrix m m ℂ)‖ =
          ‖S.indicator A ⟨b.site + Pi.single b.dir 1, ν⟩‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (U₀ ⟨b.site, b.dir⟩).2),
        CStarRing.norm_coe_unitary_mul]
    calc η⁻¹ * ‖(U₀ ⟨b.site, b.dir⟩ : Matrix m m ℂ) *
          S.indicator A ⟨b.site + Pi.single b.dir 1, ν⟩ * star (U₀ ⟨b.site, b.dir⟩ :
            Matrix m m ℂ) - S.indicator A ⟨b.site, ν⟩‖
        ≤ η⁻¹ * (r * ((L : ℝ) ^ 0 * η)⁻¹ + r * ((L : ℝ) ^ 0 * η)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_nonneg.2 hη.le)
          rw [hconj]
          exact add_le_add (hc _) (hc _)
      _ = 2 * r * ((L : ℝ) ^ 0 * η)⁻¹ ^ 2 := by
          rw [pow_zero, one_mul]
          ring
  · have hK : 0 < K := lt_of_lt_of_le hj1 hj
    have nb (x y : ι → ZMod (towerSize L N K)) (hy : y ∈ Ω j)
        (hd : (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 :
          ι → ZMod (towerSize L N K)))).dist x y ≤ 1) : x ∈ Ω 0 := by
      by_contra hx0
      have h1 := hΩ.separated 0 hK x hx0 y (hΩ.antitone_le hj1 hj hy)
      rw [pow_zero, mul_one] at h1
      have h2 : ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 :
          ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ 1 := by exact_mod_cast hd
      linarith
    have hd := Multiscale.dist_add_single_le_one b.site b.dir
    have hboth : b.site ∈ Ω 0 ∧ b.site + Pi.single b.dir 1 ∈ Ω 0 := by
      rcases hb with hb | hb
      · exact ⟨hΩ.antitone_le (Nat.zero_le j) hj hb,
          nb _ _ hb (by rw [SimpleGraph.dist_comm]; exact hd)⟩
      · exact ⟨nb _ _ hb hd, hΩ.antitone_le (Nat.zero_le j) hj hb⟩
    have h1 : (⟨b.site + Pi.single b.dir 1, ν⟩ : LatticeLink _ ι) ∈ S := Or.inl hboth.2
    have h2 : (⟨b.site, ν⟩ : LatticeLink _ ι) ∈ S := Or.inl hboth.1
    rw [Multiscale.oneFormGradientAt_eq, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
      ← Multiscale.oneFormGradientAt_eq]
    refine (hg ν).trans ?_
    have := mul_nonneg hr (pow_nonneg hx.le 2)
    linarith

end ZeroExtension
/-! ### The current of the background (CMP 102b (27)–(28)) -/

section Current

open ComplexStarModule

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  (e : ι → X)

/-- **The current is the imaginary part of `η⁻² D⋆ ∂U`** (T. Bałaban, CMP 102 (1985) 277, (28),
p. 282: `J = D⋆ η⁻² Im ∂U₀ = Im η⁻² D⋆ ∂U₀`): for every spacing `η ≠ 0`, configuration `U` and
link `l`, the current `J_η(U)(l)` (`current`, with no projection) is `η⁻²` times the imaginary
part `ℑ x = (x - x⋆) / 2i` of Bałaban's `D^{η⋆}_U ∂U` (`plaquetteDivergence e η`). The staples of
`l` enter `η D⋆ ∂U` as `S₋ - S₊⁻¹` and `S₊ - S₋⁻¹` (`smul_plaquetteDivergence`), whose imaginary
parts are both `ℑ S₋ + ℑ S₊`, so the identity is exact; the real part of `D⋆ ∂U` is the one
bounded in `norm_smul_plaquetteDivergence_sub_le`. -/
theorem current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence {η : ℝ} (hη : η ≠ 0)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    current e (ContinuousLinearMap.id ℂ A) η U l =
      (η ^ 2)⁻¹ • (ℑ (plaquetteDivergence e η U l) : A) := by
  have hT := smul_plaquetteDivergence e hη U l
  have hinv (u : unitary A) : ((u⁻¹ : unitary A) : A) = star (u : A) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
  have hIm : (ℑ (η • plaquetteDivergence e η U l) : A) = ∑ ν, ∑ b : Bool,
      (ℑ ((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) : A) := by
    rw [hT, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Fintype.sum_bool]
    split_ifs with h₁ h₂
    · rw [map_sub, AddSubgroupClass.coe_sub, hinv, coe_imaginaryPart_star]
      abel
    · rw [map_sub, AddSubgroupClass.coe_sub, hinv, coe_imaginaryPart_star]
      abel
    · have hν : ν = l.dir := le_antisymm (not_lt.1 h₂) (not_lt.1 h₁)
      subst hν
      have h0 : (ℑ (1 : A) : A) = 0 := by
        rw [imaginaryPart_eq_zero_iff.2 (IsSelfAdjoint.one A), ZeroMemClass.coe_zero]
      simp [pathHolonomy_stapleWord_self, h0]
  have hJ : η ^ 3 • current e (ContinuousLinearMap.id ℂ A) η U l = ∑ ν, ∑ b : Bool,
      (ℑ ((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) : A) := by
    rw [current_unitary, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hη), one_smul]
    rfl
  have hs : (ℑ (η • plaquetteDivergence e η U l) : A) =
      η • (ℑ (plaquetteDivergence e η U l) : A) := by
    rw [map_smul, selfAdjoint.val_smul]
  have h3 : current e (ContinuousLinearMap.id ℂ A) η U l =
      (η ^ 3)⁻¹ • (η ^ 3 • current e (ContinuousLinearMap.id ℂ A) η U l) := by
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 3 hη), one_smul]
  rw [h3, hJ, ← hIm, hs, smul_smul]
  congr 1
  field_simp

/-- **The bound (28) of the current, with no loss** (T. Bałaban, CMP 102 (1985) 277, (28),
p. 282: `|J| < C₁ B₃ ε₁ (L^j η)^{-3}` on `Ω_j`, "by the assumption (14)"): if `U` lies in the
class (2) with Bałaban's `D⋆ ∂U` (`domainRegularSet e (plaquetteDivergence e 1)`, thresholds `ε`,
`εl`) on a region `Y`, then for every spacing `η > 0` the current `J_η(U)` (no projection) on
every link `b` meeting `Y` is below `εl_j (L^j η)^{-3}`, `j` the layer of `b` (`linkLayer`). At
the constant link threshold `εl = C₁ B₃ ε₁` of (14) this is (28). The proof reads the identity
`J = Im η⁻² D⋆ ∂U` of (28) (`current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence`) and
`‖Im x‖ ≤ ‖x‖`; the comparison through the real part (`mem_domainRegularSet_of_plaquetteDivergence`)
loses the factor `1 + |ι| α₀`. -/
theorem norm_current_lt_of_mem_domainRegularSet_plaquetteDivergence [DecidableEq X] {L : ℕ}
    {η : ℝ} (hη : 0 < η) {ε εl : ℕ → ℝ} {Ω : ℕ → Finset X} {k : ℕ} {Y : Set X}
    {U : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e (plaquetteDivergence e 1) L ε εl Ω k Y)
    {b : LatticeLink X ι} (hb : b.Meets e Y) :
    ‖current e (ContinuousLinearMap.id ℂ A) η U b‖ <
      εl (linkLayer e k Ω b) * ((L : ℝ) ^ linkLayer e k Ω b * η)⁻¹ ^ 3 := by
  have hD : ‖plaquetteDivergence e 1 U b‖ <
      εl (linkLayer e k Ω b) * levelSpacing L (linkLayer e k Ω b) ^ 3 := hU.2 b hb
  have hDη : ‖plaquetteDivergence e η U b‖ = η⁻¹ * ‖plaquetteDivergence e 1 U b‖ := by
    simp only [plaquetteDivergence, inv_one, one_smul, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hη]
  rw [current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence e hη.ne', norm_smul, norm_inv,
    norm_pow, Real.norm_eq_abs, abs_of_pos hη]
  calc (η ^ 2)⁻¹ * ‖(ℑ (plaquetteDivergence e η U b) : A)‖
      ≤ (η ^ 2)⁻¹ * ‖plaquetteDivergence e η U b‖ :=
        mul_le_mul_of_nonneg_left (norm_coe_imaginaryPart_le _) (by positivity)
    _ = (η ^ 3)⁻¹ * ‖plaquetteDivergence e 1 U b‖ := by
        rw [hDη]
        ring
    _ < (η ^ 3)⁻¹ * (εl (linkLayer e k Ω b) * levelSpacing L (linkLayer e k Ω b) ^ 3) :=
        mul_lt_mul_of_pos_left hD (by positivity)
    _ = εl (linkLayer e k Ω b) * ((L : ℝ) ^ linkLayer e k Ω b * η)⁻¹ ^ 3 := by
        rw [levelSpacing]
        ring

end Current

/-! ### The cubic split of `V₀` (CMP 102b (36)–(40)) -/

section CubicSplit

variable {X ι m : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype m] [DecidableEq m]

/-- **The cubic split (39) and the bound (40) of `V₀′`** (T. Bałaban, CMP 102 (1985) 277,
(29)–(31), p. 282, and (34)–(40), pp. 283–284), at one plaquette, in lattice units. Let `W` be
the background `U₀`, `A` a Hermitian field, `η > 0` and `z` the background generators of `η A` on
the boundary of `p` (`backgroundGenerators`: `z = i η A′`, `A′` the transported variables of
(34)). The cubic coefficient plus the remainder (31) of the plaquette term along
`e^{i η A} U₀` (`normalizedWilsonEnergy_plaquetteHolonomy_twistField_smul` at `t = 1`) is
`η⁴ V₀(A, ∂p)`, `V₀ = V⁽³⁾ + V₄` of (30). The commutator part
`-(2n)⁻¹ η⁻⁴ re tr (S C)`, `S = ∑ z`, `C = f″(0) - S² = ∑_{b₁ ≺ b₂} [z(b₁), z(b₂)]`, is the first
term `½ tr (DA)(p) ∑_{b₁ ≺ b₂} i [A′(b₁), A′(b₂)]` of (39), with the normalised trace
(`S = i η² (DA)(p)`, `C = -η² ∑_{b₁ ≺ b₂} [A′(b₁), A′(b₂)]`), and the rest `V₀′(A, ∂p)` obeys
(40): if, at a scale `s ≥ η`, the field is below `ε₂ s⁻¹` on the four links of `∂p` (the first
bound (32) at `s = L^j η`), `‖U₀(∂p) - 1‖ < c₁ η² s⁻²` (the class (14) at `c₁ = C₁ B₃ ε₁`, which
gives (38)) and `32 ε₂ ≤ 1`, then `|V₀′(A, ∂p)| < 64 ε₂³ (c₁ + ε₂) s⁻⁴`. The contour of `∂p` starts
at the site of `p` (the print's (24) at the corner `z`). -/
theorem abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt (e : ι → X) {η s ε₂ c₁ : ℝ}
    (hη : 0 < η) (hηs : η ≤ s) (hε₂ : 32 * ε₂ ≤ 1)
    (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (A : LatticeLink X ι → selfAdjoint (Matrix m m ℂ)) (p : LatticePlaquette X ι)
    (hA : ∀ l ∈ pathLinks e p.site (squareWord p), ‖(A l : Matrix m m ℂ)‖ < ε₂ * s⁻¹)
    (hW : ‖((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1‖ <
      c₁ * η ^ 2 * (s ^ 2)⁻¹)
    {z : List (Matrix m m ℂ)}
    (hz : z = backgroundGenerators e W (η • A) p.site (squareWord p)) :
    |(η ^ 4)⁻¹ * (-(Fintype.card m : ℝ)⁻¹ * reTrace m ((List.expProdTaylor 4 z -
          List.expProdTaylor 3 z) *
            ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) +
        -(Fintype.card m : ℝ)⁻¹ * reTrace m (((z.map exp).prod - List.expProdTaylor 4 z) *
            ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ))) -
      (η ^ 4)⁻¹ * (-(2 * (Fintype.card m : ℝ))⁻¹ *
        reTrace m (z.sum * (List.expProdDeriv₂ z - z.sum * z.sum)))| <
      64 * ε₂ ^ 3 * (c₁ + ε₂) * (s ^ 4)⁻¹ := by
  have hs : 0 < s := hη.trans_le hηs
  -- the mass of the field on the boundary of `p`
  set a := pathMass e A p.site (squareWord p) with ha_def
  have ha0 : 0 ≤ a := pathMass_nonneg e A _ _
  have ha : a < 4 * (ε₂ * s⁻¹) := by
    obtain ⟨l₁, l₂, l₃, l₄, hl⟩ : ∃ l₁ l₂ l₃ l₄ : LatticeLink X ι,
        pathLinks e p.site (squareWord p) = [l₁, l₂, l₃, l₄] := ⟨_, _, _, _, rfl⟩
    rw [hl] at hA
    have h₁ := hA l₁ (by simp)
    have h₂ := hA l₂ (by simp)
    have h₃ := hA l₃ (by simp)
    have h₄ := hA l₄ (by simp)
    rw [ha_def, pathMass_eq, hl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith
  have hε₂pos : 0 < ε₂ := by nlinarith [inv_pos.2 hs]
  have hε₂0 : 0 ≤ ε₂ := hε₂pos.le
  have hc₁ : 0 ≤ c₁ := by
    nlinarith [norm_nonneg (((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) :
      Matrix m m ℂ) - 1), mul_pos (pow_pos hη 2) (inv_pos.2 (pow_pos hs 2))]
  rcases isEmpty_or_nonempty m with hm | hm
  · have h0 (N : Matrix m m ℂ) : reTrace m N = 0 := by
      rw [reTrace_apply, Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re]
    simp only [h0, mul_zero, add_zero, sub_self, abs_zero]
    positivity
  have hσ : (z.map (‖·‖)).sum = η * a := by
    rw [hz, sum_norm_backgroundGenerators, ha_def, pathMass_eq, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun l _ ↦ by
      rw [Pi.smul_apply, selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg hη.le]
  -- the cubic part of the trace is the commutator term
  have htr := trace_expProdTaylor_four_sub_three_backgroundGenerators e W (reTrace m)
    reTrace_mul_comm reTrace_star (η • A) p.site (squareWord p)
  rw [← hz] at htr
  set Wp : Matrix m m ℂ := ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)
    with hWp
  set M := List.expProdTaylor 4 z - List.expProdTaylor 3 z with hM
  set R := (z.map exp).prod - List.expProdTaylor 4 z with hR
  set c : ℝ := (Fintype.card m : ℝ) with hc
  have hsplit : (η ^ 4)⁻¹ * (-c⁻¹ * reTrace m (M * Wp) + -c⁻¹ * reTrace m (R * Wp)) -
      (η ^ 4)⁻¹ * (-(2 * c)⁻¹ * reTrace m (z.sum * (List.expProdDeriv₂ z - z.sum * z.sum))) =
      (η ^ 4)⁻¹ * (-c⁻¹ * reTrace m (M * (Wp - 1)) + -c⁻¹ * reTrace m (R * Wp)) := by
    have hMW : M * Wp = M + M * (Wp - 1) := by
      rw [mul_sub, mul_one]
      abel
    rw [hMW, map_add, htr]
    ring
  -- `|n⁻¹ re tr N| ≤ ‖N‖`
  have hc0 (N : Matrix m m ℂ) : |-c⁻¹ * reTrace m N| ≤ ‖N‖ := by
    rcases isEmpty_or_nonempty m with hm | hm
    · rw [hc, Fintype.card_eq_zero, Nat.cast_zero, inv_zero, neg_zero, zero_mul, abs_zero]
      exact norm_nonneg _
    · have hc' : (0 : ℝ) < c := Nat.cast_pos.2 Fintype.card_pos
      rw [abs_mul, abs_neg, abs_inv, abs_of_pos hc', reTrace_apply]
      calc c⁻¹ * |N.trace.re| ≤ c⁻¹ * (c * ‖N‖) :=
            mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
              (MagneticKernel.norm_trace_le _)) (inv_nonneg.2 hc'.le)
        _ = ‖N‖ := by rw [← mul_assoc, inv_mul_cancel₀ hc'.ne', one_mul]
  -- the cubic part and the remainder (31)
  have hM3 : ‖M‖ ≤ (η * a) ^ 3 / 6 := by
    have h := List.norm_expProdTaylor_succ_sub_le 3 z
    rw [hσ] at h
    have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h
    exact h
  have hR4 : ‖R‖ ≤ (η * a) ^ 4 * Real.exp (η * a) / 24 := by
    refine (List.norm_prod_exp_sub_expProdTaylor_le 4 z).trans ?_
    rw [hσ]
    refine (Real.exp_sub_sum_range_le_pow_mul_exp 4 (by positivity)).trans_eq ?_
    rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]]
  have hX : |-c⁻¹ * reTrace m (M * (Wp - 1)) + -c⁻¹ * reTrace m (R * Wp)| ≤
      (η * a) ^ 3 / 6 * ‖Wp - 1‖ + (η * a) ^ 4 * Real.exp (η * a) / 24 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (hc0 _).trans ((norm_mul_le _ _).trans ?_)
      exact mul_le_mul_of_nonneg_right hM3 (norm_nonneg _)
    · refine (hc0 _).trans ?_
      rw [hWp, CStarRing.norm_mul_coe_unitary]
      exact hR4
  -- the scales: `η a ≤ 4 ε₂ ≤ 1 / 8`, so `e^{η a} < 2`
  have hηa : η * a ≤ 1 / 8 := by
    have h1 : η * s⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hs).2 hηs
    calc η * a ≤ η * (4 * (ε₂ * s⁻¹)) := mul_le_mul_of_nonneg_left ha.le hη.le
      _ = 4 * ε₂ * (η * s⁻¹) := by ring
      _ ≤ 4 * ε₂ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 8 := by linarith
  have hE : Real.exp (η * a) < 2 := by
    have h8 : Real.exp (1 / 8) < 1 / (1 - 1 / 8) :=
      Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    have h87 : (1 : ℝ) / (1 - 1 / 8) < 2 := by norm_num
    exact ((Real.exp_le_exp.2 hηa).trans_lt h8).trans h87
  have hN := hW.le
  have ha' := ha.le
  have hE' := hE.le
  have hT1 : (η ^ 4)⁻¹ * ((η * a) ^ 3 / 6 * ‖Wp - 1‖) ≤
      32 / 3 * (ε₂ ^ 3 * c₁ * (s ^ 4)⁻¹) := by
    calc (η ^ 4)⁻¹ * ((η * a) ^ 3 / 6 * ‖Wp - 1‖)
        ≤ (η ^ 4)⁻¹ * ((η * a) ^ 3 / 6 * (c₁ * η ^ 2 * (s ^ 2)⁻¹)) := by gcongr
      _ = η * a ^ 3 * c₁ * (s ^ 2)⁻¹ / 6 := by field_simp [hη.ne']
      _ ≤ s * (4 * (ε₂ * s⁻¹)) ^ 3 * c₁ * (s ^ 2)⁻¹ / 6 := by gcongr
      _ = 32 / 3 * (ε₂ ^ 3 * c₁ * (s ^ 4)⁻¹) := by
        field_simp [hs.ne']
        ring
  have hT2 : (η ^ 4)⁻¹ * ((η * a) ^ 4 * Real.exp (η * a) / 24) <
      64 / 3 * (ε₂ ^ 4 * (s ^ 4)⁻¹) := by
    calc (η ^ 4)⁻¹ * ((η * a) ^ 4 * Real.exp (η * a) / 24)
        = a ^ 4 * Real.exp (η * a) / 24 := by field_simp [hη.ne']
      _ ≤ a ^ 4 * 2 / 24 := by gcongr
      _ < (4 * (ε₂ * s⁻¹)) ^ 4 * 2 / 24 := by gcongr
      _ = 64 / 3 * (ε₂ ^ 4 * (s ^ 4)⁻¹) := by ring
  rw [hsplit, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (η ^ 4)⁻¹)]
  have hfin : 64 * ε₂ ^ 3 * (c₁ + ε₂) * (s ^ 4)⁻¹ =
      64 * (ε₂ ^ 3 * c₁ * (s ^ 4)⁻¹) + 64 * (ε₂ ^ 4 * (s ^ 4)⁻¹) := by ring
  have hp1 : 0 ≤ ε₂ ^ 3 * c₁ * (s ^ 4)⁻¹ := by positivity
  have hp2 : 0 ≤ ε₂ ^ 4 * (s ^ 4)⁻¹ := by positivity
  calc (η ^ 4)⁻¹ * |-c⁻¹ * reTrace m (M * (Wp - 1)) + -c⁻¹ * reTrace m (R * Wp)|
      ≤ (η ^ 4)⁻¹ * ((η * a) ^ 3 / 6 * ‖Wp - 1‖ + (η * a) ^ 4 * Real.exp (η * a) / 24) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = (η ^ 4)⁻¹ * ((η * a) ^ 3 / 6 * ‖Wp - 1‖) +
        (η ^ 4)⁻¹ * ((η * a) ^ 4 * Real.exp (η * a) / 24) := mul_add _ _ _
    _ < 64 * ε₂ ^ 3 * (c₁ + ε₂) * (s ^ 4)⁻¹ := by
        rw [hfin]
        linarith

/-- **The second-order term of (26) is the Hessian form** (T. Bałaban, CMP 102 (1985) 277, (26),
p. 282: `A(e^{iηA} U₀) = A(U₀) + ⋯ + ½ ⟨A, Δ A⟩ + V₀(A)`, `Δ` the Hessian of the action at `U₀`,
CMP 99 (1985) 389, (3.7), (3.10)): on any set `P` of plaquettes, the coefficient of `t²` in
`zpow_mul_domainWilsonAction_twistField_eq`, `η^{d-4} ∑_{p ∈ P} -n⁻¹ re tr ((T₃ - T₂)(z_p) U₀(∂p))`
with `z_p` the background generators of `η A`, is `½ η^{d-4} n⁻¹` times the second derivative at
`t = 0` of `∑_{p ∈ P} re tr (1 - (e^{i t η A} U₀)(∂p))` (`backgroundHessian` at `τ = re tr`): the
homogeneous part of degree two is `T₃ - T₂ = f″(0) / 2` (`List.expProdTaylor_three`,
`backgroundHessian_eq`). -/
theorem zpow_mul_sum_neg_reTrace_expProdTaylor_three_sub_two_eq_backgroundHessian
    (e : ι → X) (d : ℤ) (η : ℝ) (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (A : LatticeLink X ι → selfAdjoint (Matrix m m ℂ)) (P : Finset (LatticePlaquette X ι)) :
    η ^ (d - 4) * ∑ p ∈ P, -(Fintype.card m : ℝ)⁻¹ * reTrace m ((List.expProdTaylor 3
        (backgroundGenerators e W (η • A) p.site (squareWord p)) - List.expProdTaylor 2
          (backgroundGenerators e W (η • A) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) =
      2⁻¹ * (η ^ (d - 4) * (Fintype.card m : ℝ)⁻¹ *
        backgroundHessian e W (reTrace m) P (η • A)) := by
  rw [backgroundHessian_eq]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [List.expProdTaylor_three, List.expProdTaylor_two, add_sub_cancel_left, smul_mul_assoc,
    map_smul, smul_eq_mul]
  ring

/-- **The first-order term of (26) is `⟨A, J⟩`** (T. Bałaban, CMP 102 (1985) 277, (26)–(27),
p. 282: `∑_{p ∈ Ω₀} η^{d-2} Im tr (DA)(p) U₀(∂p) = ⟨A, J⟩`, `J = D⋆ η⁻² Im ∂U₀`), at `Ω₀` the
whole finite lattice: the coefficient of `t` in `zpow_mul_domainWilsonAction_twistField_eq` over
all plaquettes, `η^{d-4} ∑_p -n⁻¹ re tr ((T₂ - T₁)(z_p) U₀(∂p))` with `z_p` the background
generators of `η A`, is `η^d ∑_b n⁻¹ re tr (A(b) J_η(U₀)(b))`: the current (`current`, with no
projection) paired with `A` in the physical pairing `⟨A, B⟩ = η^d ∑_b n⁻¹ re tr (A(b) B(b))` of
`norm_le_of_physical_gradient_cubicTerm_of_isChartRegular`. The degree-one part is
`T₂ - T₁ = ∑ z_p = i h_{∂p}(η A)` (`sum_backgroundGenerators`), and the regrouping by links is
`neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_current`. -/
theorem zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_current [Fintype X] [Fintype ι]
    (e : ι → X) (d : ℤ) {η : ℝ} (hη : η ≠ 0) (W : LatticeLink X ι → unitary (Matrix m m ℂ))
    (A : LatticeLink X ι → selfAdjoint (Matrix m m ℂ)) :
    η ^ (d - 4) * ∑ p : LatticePlaquette X ι, -(Fintype.card m : ℝ)⁻¹ * reTrace m
        ((List.expProdTaylor 2 (backgroundGenerators e W (η • A) p.site (squareWord p)) -
          List.expProdTaylor 1 (backgroundGenerators e W (η • A) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) =
      η ^ d * ∑ l : LatticeLink X ι, (Fintype.card m : ℝ)⁻¹ * reTrace m
        ((A l : Matrix m m ℂ) * current e (ContinuousLinearMap.id ℂ (Matrix m m ℂ)) η W l) := by
  have key := neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_current e (reTrace m)
    reTrace_mul_comm reTrace_star (ContinuousLinearMap.id ℂ (Matrix m m ℂ)) hη W (η • A)
    fun _ _ ↦ rfl
  have hz (p : LatticePlaquette X ι) :
      List.expProdTaylor 2 (backgroundGenerators e W (η • A) p.site (squareWord p)) -
        List.expProdTaylor 1 (backgroundGenerators e W (η • A) p.site (squareWord p)) =
      Complex.I • pathHolonomyDeriv W e (η • A) p.site (plaquetteWord p) := by
    rw [List.expProdTaylor_two, List.expProdTaylor_one, add_sub_cancel_left,
      sum_backgroundGenerators]
    rfl
  have hY (l : LatticeLink X ι) :
      reTrace m (((η • A) l : Matrix m m ℂ) *
        current e (ContinuousLinearMap.id ℂ (Matrix m m ℂ)) η W l) =
      η * reTrace m ((A l : Matrix m m ℂ) *
        current e (ContinuousLinearMap.id ℂ (Matrix m m ℂ)) η W l) := by
    rw [Pi.smul_apply, selfAdjoint.val_smul, smul_mul_assoc, map_smul, smul_eq_mul]
  have h4 : η ^ (d - 4) * η ^ 4 = η ^ d := by
    rw [← zpow_natCast, ← zpow_add₀ hη]
    norm_num
  have hsum : ∑ p : LatticePlaquette X ι, -(Fintype.card m : ℝ)⁻¹ * reTrace m
      ((Complex.I • pathHolonomyDeriv W e (η • A) p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) =
      (Fintype.card m : ℝ)⁻¹ * -∑ p : LatticePlaquette X ι, reTrace m
        ((Complex.I • pathHolonomyDeriv W e (η • A) p.site (plaquetteWord p)) *
          ((plaquetteHolonomy e W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ)) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp only [hz]
  rw [hsum, key]
  simp only [hY]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← h4]
  ring

/-- **A joint witness of the premises of
`abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt`** (CMP 102b (32) at `s = η`, the
class bound that gives (38), and `32 ε₂ ≤ 1`). Exercises: (i) premise satisfiability, with (iii)
a nonzero field: on the torus `(ℤ/2)²` with `1 × 1` matrices, at `η = s = 1`, `ε₂ = 1/32`,
`c₁ = 1`, the flat background `W = 1` and the constant field `A = 1/64` (nonzero on every link)
satisfy the field bound on the four links of the plaquette `⟨0, e₀, e₁⟩` and the plaquette bound
together, so the theorem applies there. The background is flat and the colour algebra is
commutative: the commutator term and the defect term vanish at these data, and only the quartic
remainder (31) is nonzero. -/
theorem exists_abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt_witness :
    ∃ (W : LatticeLink (Fin 2 → ZMod 2) (Fin 2) → unitary (Matrix (Fin 1) (Fin 1) ℂ))
      (A : LatticeLink (Fin 2 → ZMod 2) (Fin 2) → selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ))
      (p : LatticePlaquette (Fin 2 → ZMod 2) (Fin 2)),
      (∀ l ∈ pathLinks (fun μ : Fin 2 ↦ (Pi.single μ 1 : Fin 2 → ZMod 2)) p.site (squareWord p),
        ‖(A l : Matrix (Fin 1) (Fin 1) ℂ)‖ < 1 / 32 * (1 : ℝ)⁻¹) ∧
      ‖((plaquetteHolonomy (fun μ : Fin 2 ↦ (Pi.single μ 1 : Fin 2 → ZMod 2)) W p :
        unitary (Matrix (Fin 1) (Fin 1) ℂ)) : Matrix (Fin 1) (Fin 1) ℂ) - 1‖ <
          1 * (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2)⁻¹ ∧
      (1 : ℝ) ≤ 1 ∧ 32 * (1 / 32 : ℝ) ≤ 1 ∧
      ∀ l, (A l : Matrix (Fin 1) (Fin 1) ℂ) ≠ 0 := by
  have h1 : ((⟨1, IsSelfAdjoint.one _⟩ : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ)) :
      Matrix (Fin 1) (Fin 1) ℂ) = 1 := rfl
  refine ⟨1, fun _ ↦ (1 / 64 : ℝ) • ⟨1, IsSelfAdjoint.one _⟩, ⟨0, 0, 1, Fin.zero_lt_one⟩,
    fun l _ ↦ ?_, ?_, le_rfl, by norm_num, fun l ↦ ?_⟩
  · rw [selfAdjoint.val_smul, h1, norm_smul, norm_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    norm_num
  · rw [selfAdjoint.val_smul, h1]
    exact smul_ne_zero (by norm_num) one_ne_zero

end CubicSplit

namespace LargeField

section TorusExpansion

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The expansion (26)–(27) of the action on the torus** (T. Bałaban, CMP 102 (1985) 277, (26),
(27), (29)–(30), p. 282, at `Ω₀` the whole torus): if `W` is the background `U₀` as a `U(n)` field
and `U = e^{i t η A} U₀` (`twistField`), `η ≠ 0`, then
`η^{d-4} A(U) = η^{d-4} A(U₀) + t ⟨A, J⟩ + t² ½ ⟨A, Δ A⟩ + t³ V⁽³⁾(A) + V₄(t A)` for
`A = domainWilsonAction` on the torus: `⟨A, J⟩ = η^d ∑_b n⁻¹ re tr (A(b) J_η(U₀)(b))` with the
current `J` of (28) (`zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_current`),
`½ ⟨A, Δ A⟩ = ½ η^{d-4} n⁻¹` times the Hessian of the action along `η A`
(`zpow_mul_sum_neg_reTrace_expProdTaylor_three_sub_two_eq_backgroundHessian`), and the cubic
coefficient and the remainder (31) as in `zpow_mul_domainWilsonAction_twistField_eq`. -/
theorem zpow_mul_domainWilsonAction_twistField_eq_current_hessian {k : ℕ} {η : ℝ} (hη : η ≠ 0)
    (t : ℝ) (U₀ U : LevelField ι n L N k)
    (W : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary (Matrix n n ℂ))
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → selfAdjoint (Matrix n n ℂ))
    (hW : toUnitaryLevelField U₀ = W) (hU : toUnitaryLevelField U = twistField W (t • η • A)) :
    η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Set.univ U =
      η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Set.univ U₀ +
      t * (η ^ (Fintype.card ι : ℤ) * ∑ l, (Fintype.card n : ℝ)⁻¹ * reTrace n
        ((A l : Matrix n n ℂ) *
          current (Pi.single · 1) (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) η W l)) +
      t ^ 2 * (2⁻¹ * (η ^ ((Fintype.card ι : ℤ) - 4) * (Fintype.card n : ℝ)⁻¹ *
        backgroundHessian (Pi.single · 1) W (reTrace n) Finset.univ (η • A))) +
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
  rw [zpow_mul_domainWilsonAction_twistField_eq Set.univ Finset.univ (fun p ↦ by simp) η t U₀ U
      W A hW hU, zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_current _ _ hη,
    zpow_mul_sum_neg_reTrace_expProdTaylor_three_sub_two_eq_backgroundHessian]

end TorusExpansion

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence

/-- info:
'LatticeGauge.norm_current_lt_of_mem_domainRegularSet_plaquetteDivergence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_current_lt_of_mem_domainRegularSet_plaquetteDivergence

/-- info:
'LatticeGauge.abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt

/-- info:
'LatticeGauge.zpow_mul_sum_neg_reTrace_expProdTaylor_three_sub_two_eq_backgroundHessian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.zpow_mul_sum_neg_reTrace_expProdTaylor_three_sub_two_eq_backgroundHessian

/-- info:
'LatticeGauge.zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.zpow_mul_sum_neg_reTrace_expProdTaylor_two_sub_one_eq_current

/-- info:
'LatticeGauge.LargeField.zpow_mul_domainWilsonAction_twistField_eq_current_hessian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.zpow_mul_domainWilsonAction_twistField_eq_current_hessian

/-- info:
'LatticeGauge.exists_abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_abs_cubicTerm_add_quarticRemainder_sub_commutatorTerm_lt_witness
