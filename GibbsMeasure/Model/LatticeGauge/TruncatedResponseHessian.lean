/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticHessian
public import GibbsMeasure.Model.LatticeGauge.TruncatedResponseMetric
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Model.LatticeGauge.HolomorphicRemainderHessian

/-!
# The measured Hessian kernels of the Wilson action on the layers of a truncated response tower

The layer instance of the measured quartic and curvature-cubic Hessian kernels of the `U(n)`
Wilson action at mesh `η` (`isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_
quarticRemainder`, `_scaled_cubicTerm_mul_sub_one`) on a truncated response tower `T`
(`TruncatedResponseTower`): the torus `(ℤ/n)^ι` with unit steps, the link positions the base
sites at the hierarchy distance (`TruncatedResponseTower.pseudoMetricSpace`), the link scales
`ℓ_b = η L^{j(b)}`, `j(b)` the layer of the base site (`TruncatedResponseTower.srcScale`).

* `TruncatedResponseTower.dist_site_le_two_of_mem_pathLinks_squareWord`: the links of one
  plaquette have base sites within hierarchy distance `2` (each bond costs at most `1`,
  `Multiscale.layerDist_add_single_le`): the position hypothesis at `a₀ = 2`;
* `TruncatedResponseTower.layer_le_add_one_of_mem_pathLinks_squareWord`,
  `TruncatedResponseTower.srcScale_le_mul_of_mem_pathLinks_squareWord`: for `L ≥ 2` the
  separation `ϱ L^j`, `ϱ > 1`, of the tower puts the base sites of one plaquette (torus distance at
  most `2`) in layers within one of each other (`Multiscale.layer_le_add_one_of_torusDist_le`), so
  their scales have ratio at most `L`: the scale hypothesis at `χ = L`;
* `TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_reTraceForce_quarticRemainder` and
  `TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_reTraceForce_cubicTerm_mul_sub_one`:
  the quartic and curvature-cubic lines of research note rs103 (5.8),
  `64 (d - 1) L³ r² e^{4r} e^{2ρ}` and `32 (d - 1) L³ α r e^{2ρ}`, with no factor of the depth;
* `TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_reTraceForce_quadraticTerm_mul_sub_
  one`: `8 (d - 1) L³ α e^{2ρ}` for the Hessian of the quadratic term times the background
  defect, and the same bound for the raw curvature defect `K - CᵗC` itself in the source
  normalization
  (`TruncatedResponseTower.isKernelBounded_reTraceForce_backgroundHessian_sub_covariantCurlC`):
  the first line of (5.8) (rs103 (4.12) on the layers).

* `TruncatedResponseTower.pow_layer_sub_one_le_srcScale`, `TruncatedResponseTower.flatCubicTerm_
  stencil`: sites within torus distance two of `x` have scale at least `L^{j(x) - 1}` (natural
  subtraction), so the stencil of the flat-trace cubic force at `b` is read at scale
  `s = L^{j(b) - 1}`, with `‖W_p - 1‖ ≤ α / s²` (rs103 (5.7));
* `TruncatedResponseTower.forall_mem_or_layer_eq_zero`: for the source selection `P = P_in(Ω₀)`
  (plaquettes with all corners in `Ω₀`, CMP 102b (5)) and a collar `> 2` between `Ω₀ᶜ` and the
  layers `j ≥ 1` (`hcol`), every link is an interior row (all its plaquettes selected: a full
  star) or lies in the outer layer `j = 0`
  (`TruncatedResponseTower.torusDist_site_le_two_of_mem_corners`);
* `IsDomainSequence.two_lt_torusDist_of_notMem`, `IsDomainSequence.forall_mem_or_layer_eq_zero`:
  **the source collar** (T. Bałaban, CMP 99 (1985), 75, (1.4) at `j = 0`; rs103 §5.4,
  `R M₁ ℓ₀ > 2 η`): on the tower of a domain sequence (`IsDomainSequence.toTruncatedResponseTower`)
  with separation `ϱ = R M₁ ≥ 2`, `hcol` holds at the source's `Ω₀ = Ω 0`; for Bałaban's maximal
  domain sequences of `X` (`Ω₀ = X`) at every `R ≥ 2`, `M₁ ≥ 1`
  (`two_lt_torusDist_of_notMem_maximalDomains`); the other witnesses are
  `TruncatedResponseTower.two_lt_torusDist_of_notMem_nbhd` and `Ω₀ = univ`;
* `TruncatedResponseTower.srcScale_pow_three_mul_norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_
  le`, `TruncatedResponseTower.srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_
  le`: over `P_in(Ω₀)`, boundary rows included (crude outer-layer bounds `32 (d - 1)`,
  `128 (d - 1)`), the real and complexified flat-trace cubic Hessians in the layer jet norm
  `max (sup L^{j(l)} ‖Y(l)‖, sup L^{2 j(l)} ‖(∇_ν Y)(l)‖)`, `L^{3 j(b)} ‖H(a, u)(b)‖ ≤
  4 (22 + 32 α)(d - 1) L³ ‖a‖ ‖u‖` (complexified: `16`), the flat-cubic line of rs103 (5.9);
* `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_reTraceForce_scaled_flatCubicTerm_le`:
  the same at mesh `η` in physical units, `ℓ_b = η L^{j(b)}`, in the physical jet norm;
  complexified: `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_complexify_
  iteratedFDeriv_scaled_flatCubicTerm_le` (`H^ℂ_η = η⁻¹ H^ℂ`, constant `16`);
* `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_reTraceForce_scaled_cubicRemainder_le`:
  the raw Wilson Hessian of rs103 (5.9), real form: the Hessian force of the cubic remainder
  `η^{d-4} ∑_{p ∈ P_in(Ω₀)} re tr ((∏ exp z_p(η a) - T₃(z_p(η a))) W_p)` at a field of physical
  jet norm `≤ r`
  has `ℓ_b³ ‖(…)(b)‖ ≤ (d - 1) (4 (22 + 32 α) L³ r + 32 L³ α r + 64 L³ r² e^{4r}) ‖u‖_η`;
* `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_quarticRemainder_
  halfSum_le`, `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_
  cubicTerm_mul_sub_one_halfSum_le`: the quartic and curvature-cubic pieces of (5.9) at complex
  fields (holomorphic half-sums, complex second derivative, `τ = tr`), trace-dual rows in the
  physical jet norm, `ℓ_b³ ‖η^{-d} D²S(Y)[u][z δ_b]‖ ≤ 64 (d - 1) L³ r² e^{4r} ‖u‖_η ‖z‖₁`, resp.
  `32 (d - 1) L³ α r ‖u‖_η ‖z‖₁`;
* `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_flatCubicTerm_
  halfSum_le`: the flat-cubic piece at complex fields over `P_in(Ω₀)`,
  `16 (22 + 32 α)(d - 1) L³ ‖Y‖_η ‖u‖_η ‖z‖₁` (its row is the complexified force Hessian in the
  trace pairing, `smul_fderiv_fderiv_scaled_halfSum_flatCubicTerm_single_eq`);
* `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_
  halfSum_le`: the raw Wilson Hessian of rs103 (5.9) at complex fields, the holomorphic cubic
  remainder `η^{d-4} ∑_{p ∈ P_in(Ω₀)} ½ (tr ((∏ exp y - T₃(y)) W_p) + tr (W_p⁻¹ (∏ exp y′ -
  T₃(y′))))` at a complex field of physical jet norm `≤ r`:
  `ℓ_b³ ‖η^{-d} D²N(Y)[u][z δ_b]‖ ≤ (d - 1) (16 (22 + 32 α) L³ r + 32 L³ α r + 64 L³ r² e^{4r})
  ‖u‖_η ‖z‖₁`; force-valued:
  `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_traceForce_scaled_cubicRemainder_halfSum_
  le`, `ℓ_b³ ‖(traceForce (η^{-d} D²N(Y)) u)(b)‖ ≤ (same constant) ‖u‖_η`;
* `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_
  halfSum_le_exp`, `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_traceForce_scaled_
  cubicRemainder_halfSum_le_exp`: the same rows with **supported-input decay** (rs103 §5.3, (6.8)
  at `a₀ = 2`): if `u` vanishes off a set of links at hierarchy distance `≥ D` from `b`, the bound
  carries `e^{2ρ} e^{-ρ D}` at every rate `ρ ≥ 0`
  (`fderiv_fderiv_smul_sum_covPathGens_single_eq_zero`);
* `TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_traceForce_quarticRemainder_halfSum`,
  `TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_traceForce_cubicTerm_mul_sub_one_
  halfSum`: the quartic and curvature-cubic lines of rs103 (5.8) at complex fields, the
  operator-valued measured kernels of the complex forces (`traceForce`) two-sided bounded by
  `64 (d - 1) L³ r² e^{4r} e^{2ρ}` and `32 (d - 1) L³ α r e^{2ρ}` for `‖a_b‖ ≤ r / ℓ_b`.

Here the factor `L³` comes from the scale ratio `χ = L` on each plaquette, which the separation of
the tower gives at every layer, with the field bound `‖a_b‖ ≤ r / ℓ_b` at the scale of each link
(rs103 (5.2)); rs103 §5.4 obtains the same `L³` through the collar between `Ω_{j-1}ᶜ` and `Ω_j` with
the field bounds (5.7) at the preceding layer. All are auxiliary toward the Hessian bound CMP 102b
(189) (T. Bałaban, CMP 102 (1985), 277), NOT the source statement: the action is the source
selection `P_in(Ω₀)` on the tower torus with the collar `hcol`, which holds at the source's `Ω₀ = Ω
0` of a domain sequence with `R M₁ ≥ 2` (`IsDomainSequence.two_lt_torusDist_of_notMem`; the selected
plaquettes read only links with both ends in `Ω₀`, `mem_domainLinks_of_mem_pathLinks_squareWord`,
`endpoints_mem_of_mem_domainLinks`, so the exterior field does not enter; the source chart with its
exterior constraints is not modelled), the complex flat-cubic and raw (5.9) bounds here are rows
(the flat cubic is bounded only in the jet norm; the complex quartic and curvature-cubic pieces
have operator-valued measured kernel bounds; the jet kernel of the whole raw Hessian is
`TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_traceForce_cubicRemainder_jet` in
`GibbsMeasure.Model.LatticeGauge.FlatCubicJetKernel`), the quadratic-term and `K - CᵗC` kernels are
over all plaquettes, and the nonlocal factors `H`, `d` and the source chart are owed (Divergences
row CMP102b-P4-C4).
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

open Multiscale

section CubicRemainderSplit

open scoped Matrix.Norms.L2Operator

variable {X ι n : Type*} [AddCommGroup X] [Finite X] [Finite ι] [LinearOrder ι] [Fintype n]
  [DecidableEq n] (e : ι → X) (W : LatticeLink X ι → unitary (Matrix n n ℂ))

/-- **The Hessian of the holomorphic cubic remainder is the sum of the quartic, curvature-cubic
and flat-cubic Hessians**: from `(∏ exp - T₃) W = (∏ exp - T₄) W + (T₄ - T₃)(W - 1) + (T₄ - T₃)`
and its reversed half, on a finite lattice, for every plaquette set `P`, scale `η`, prefactor `c`
and complex field `Y`, `D²N(Y) = D²Q(Y) + D²C(Y) + D²F(Y)`, where
`N(Z) = c ∑_{p ∈ P} ½ (tr ((∏ exp y - T₃(y)) W_p) + tr (W_p⁻¹ (∏ exp y′ - T₃(y′))))`,
`y = i g_p(η Z)`, `y′ = -i g_p(η Z)^{rev}`, and `Q`, `C`, `F` are the half-sums of the quartic
remainder, of the cubic term times `W_p - 1` and of the flat cubic (each `C²`:
`List.contDiff_prod_exp_sub_expProdTaylor_clm`, `List.contDiff_expProdTaylor_clm`). -/
theorem fderiv_fderiv_smul_sum_halfSum_cubicRemainder_eq (P : Finset (LatticePlaquette X ι))
    (η c : ℂ) (Y : LatticeLink X ι → Matrix n n ℂ) :
    fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → Matrix n n ℂ ↦ c • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n ((((((covPathGens e W (η • Z) p.site (squareWord p)).map
            (Complex.I • ·))).map exp).prod -
          List.expProdTaylor 3 ((covPathGens e W (η • Z) p.site (squareWord p)).map
            (Complex.I • ·))) *
          ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) +
        traceCLM n ((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
          (((((covPathGens e W (η • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·))).map exp).prod -
            List.expProdTaylor 3 ((covPathGens e W (η • Z) p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)))))) Y =
      fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → Matrix n n ℂ ↦ c • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n ((((((covPathGens e W (η • Z) p.site (squareWord p)).map
            (Complex.I • ·))).map exp).prod -
          List.expProdTaylor 4 ((covPathGens e W (η • Z) p.site (squareWord p)).map
            (Complex.I • ·))) *
          ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) +
        traceCLM n ((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
          (((((covPathGens e W (η • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·))).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W (η • Z) p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)))))) Y +
      fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → Matrix n n ℂ ↦ c • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n ((List.expProdTaylor 4 ((covPathGens e W (η • Z) p.site
            (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens e W (η • Z) p.site (squareWord p)).map
            (Complex.I • ·))) *
          (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)) +
        traceCLM n (((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - 1) *
          (List.expProdTaylor 4 ((covPathGens e W (η • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) -
            List.expProdTaylor 3 ((covPathGens e W (η • Z) p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)))))) Y +
      fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → Matrix n n ℂ ↦ c • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n (List.expProdTaylor 4 ((covPathGens e W (η • Z) p.site
            (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens e W (η • Z) p.site (squareWord p)).map
            (Complex.I • ·))) +
        traceCLM n (List.expProdTaylor 4 ((covPathGens e W (η • Z) p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens e W (η • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·))))) Y := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsplit (a t₃ t₄ a' t₃' t₄' V V' : Matrix n n ℂ) :
      (2 : ℂ)⁻¹ * (traceCLM n ((a - t₃) * V) + traceCLM n (V' * (a' - t₃'))) =
        (2 : ℂ)⁻¹ * (traceCLM n ((a - t₄) * V) + traceCLM n (V' * (a' - t₄'))) +
        (2 : ℂ)⁻¹ * (traceCLM n ((t₄ - t₃) * (V - 1)) + traceCLM n ((V' - 1) * (t₄' - t₃'))) +
        (2 : ℂ)⁻¹ * (traceCLM n (t₄ - t₃) + traceCLM n (t₄' - t₃')) := by
    have h1 : (a - t₃) * V = (a - t₄) * V + (t₄ - t₃) * (V - 1) + (t₄ - t₃) := by noncomm_ring
    have h2 : V' * (a' - t₃') = V' * (a' - t₄') + (V' - 1) * (t₄' - t₃') + (t₄' - t₃') := by
      noncomm_ring
    rw [h1, h2]
    simp only [map_add]
    ring
  have hadd : ∀ {f g h : (LatticeLink X ι → Matrix n n ℂ) → ℂ},
      ContDiff ℂ 2 f → ContDiff ℂ 2 g → ContDiff ℂ 2 h →
      fderiv ℂ (fderiv ℂ fun Z ↦ f Z + g Z + h Z) Y =
        fderiv ℂ (fderiv ℂ f) Y + fderiv ℂ (fderiv ℂ g) Y + fderiv ℂ (fderiv ℂ h) Y :=
    fun {f g h} hf hg hh ↦ by
    have h1 : fderiv ℂ (fun Z ↦ f Z + g Z + h Z) =
        fun Z ↦ fderiv ℂ f Z + fderiv ℂ g Z + fderiv ℂ h Z := funext fun Z ↦
      ((((hf.differentiable two_ne_zero Z).hasFDerivAt).add
        (hg.differentiable two_ne_zero Z).hasFDerivAt).add
          (hh.differentiable two_ne_zero Z).hasFDerivAt).fderiv
    have d1 := fun {F : (LatticeLink X ι → Matrix n n ℂ) → ℂ} (hF : ContDiff ℂ 2 F) ↦
        (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero Y
    rw [h1]
    exact (((d1 hf).hasFDerivAt.add (d1 hg).hasFDerivAt).add (d1 hh).hasFDerivAt).fderiv
  choose M hM using fun p : LatticePlaquette X ι ↦
    (exists_clm_covPathGens_smul e W p.site (squareWord p) Complex.I).1
  choose M' hM' using fun p : LatticePlaquette X ι ↦
    (exists_clm_covPathGens_smul e W p.site (squareWord p) (-Complex.I)).2
  have hsm : ContDiff ℂ 2 fun Z : LatticeLink X ι → Matrix n n ℂ ↦ η • Z :=
    contDiff_const_smul η
  refine Eq.trans ?_ (hadd ?_ ?_ ?_)
  · refine congrArg (fun f ↦ fderiv ℂ (fderiv ℂ f) Y) (funext fun Z ↦ ?_)
    rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ hsplit _ _ _ _ _ _ _ _)
  · simp only [hM, hM']
    exact (ContDiff.sum fun p _ ↦ contDiff_const.mul ((traceCLM n).contDiff.comp
      (((List.contDiff_prod_exp_sub_expProdTaylor_clm 4 (M p)).comp hsm).mul
        contDiff_const) |>.add ((traceCLM n).contDiff.comp (contDiff_const.mul
          ((List.contDiff_prod_exp_sub_expProdTaylor_clm 4 (M' p)).comp hsm))))).const_smul _
  · simp only [hM, hM']
    exact (ContDiff.sum fun p _ ↦ contDiff_const.mul ((traceCLM n).contDiff.comp
      ((((List.contDiff_expProdTaylor_clm 4 (M p)).sub
        (List.contDiff_expProdTaylor_clm 3 (M p))).comp hsm).mul contDiff_const) |>.add
          ((traceCLM n).contDiff.comp (contDiff_const.mul
            (((List.contDiff_expProdTaylor_clm 4 (M' p)).sub
              (List.contDiff_expProdTaylor_clm 3 (M' p))).comp hsm))))).const_smul _
  · simp only [hM, hM']
    exact (ContDiff.sum fun p _ ↦ contDiff_const.mul ((traceCLM n).contDiff.comp
      (((List.contDiff_expProdTaylor_clm 4 (M p)).sub
        (List.contDiff_expProdTaylor_clm 3 (M p))).comp hsm) |>.add
          ((traceCLM n).contDiff.comp
            (((List.contDiff_expProdTaylor_clm 4 (M' p)).sub
              (List.contDiff_expProdTaylor_clm 3 (M' p))).comp hsm)))).const_smul _

end CubicRemainderSplit

/-- The base site of a plaquette is within torus distance `1` of the base site of each of its
links. -/
theorem torusDist_le_one_of_mem_pathLinks_squareWord {ι : Type*} [Fintype ι] [LinearOrder ι]
    {n : ℕ} [NeZero n] (p : LatticePlaquette (ι → ZMod n) ι) {l : LatticeLink (ι → ZMod n) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) p.site (squareWord p)) : torusDist p.site l.site ≤ 1 := by
  rcases site_eq_or_of_mem_pathLinks_squareWord (Pi.single · 1) p hl with h | h | h <;> rw [h]
  · exact (torusDist_self p.site).trans_le zero_le_one
  · exact torusDist_add_single_le p.site p.dir1
  · exact torusDist_add_single_le p.site p.dir2

/-- The base site of a link of a plaquette is within torus distance `1` of the plaquette's base
site. -/
theorem torusDist_link_site_le_one_of_mem_pathLinks_squareWord {ι : Type*} [Fintype ι]
    [LinearOrder ι] {n : ℕ} [NeZero n] {x : ι → ZMod n} {μ : ι}
    {p : LatticePlaquette (ι → ZMod n) ι}
    (hb : (⟨x, μ⟩ : LatticeLink (ι → ZMod n) ι) ∈ pathLinks (Pi.single · 1) p.site (squareWord p)) :
    torusDist x p.site ≤ 1 := by
  rcases site_eq_or_of_mem_pathLinks_squareWord (Pi.single · 1) p hb with h | h | h <;>
    dsimp only at h <;> rw [h]
  · exact (torusDist_self p.site).trans_le zero_le_one
  · exact (torusDist_comm _ _).trans_le (torusDist_add_single_le p.site p.dir1)
  · exact (torusDist_comm _ _).trans_le (torusDist_add_single_le p.site p.dir2)

/-- **The stencil of a link**: the base sites of two links of one plaquette are within torus
distance `2`. -/
theorem torusDist_link_site_le_two_of_mem_pathLinks_squareWord {ι : Type*} [Fintype ι]
    [LinearOrder ι] {n : ℕ} [NeZero n] {x : ι → ZMod n} {μ : ι}
    {p : LatticePlaquette (ι → ZMod n) ι}
    (hb : (⟨x, μ⟩ : LatticeLink (ι → ZMod n) ι) ∈ pathLinks (Pi.single · 1) p.site (squareWord p))
    {l : LatticeLink (ι → ZMod n) ι} (hl : l ∈ pathLinks (Pi.single · 1) p.site (squareWord p)) :
    torusDist x l.site ≤ 2 := by
  have h1 := torusDist_link_site_le_one_of_mem_pathLinks_squareWord hb
  have h2 := torusDist_le_one_of_mem_pathLinks_squareWord p hl
  have h3 := torusDist_triangle x p.site l.site
  linarith only [h1, h2, h3]

namespace TruncatedResponseTower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (T : TruncatedResponseTower ι)

/-- **The links of one plaquette have base sites within hierarchy distance two**: the position
hypothesis of the measured Hessian kernels at `a₀ = 2` on the tower. -/
theorem dist_site_le_two_of_mem_pathLinks_squareWord (p : LatticePlaquette (ι → ZMod T.n) ι)
    {b b' : LatticeLink (ι → ZMod T.n) ι}
    (hb : b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p))
    (hb' : b' ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p)) :
    T.dist b.site b'.site ≤ 2 := by
  have hL := T.geom.one_le
  have h1 (μ : ι) : T.dist p.site (p.site + Pi.single μ 1) ≤ 1 :=
    (layerDist_add_single_le hL p.site μ).1.trans
      (inv_le_one_of_one_le₀ (one_le_layerScale hL p.site))
  have h (y : ι → ZMod T.n) (hy : y = p.site ∨ y = p.site + Pi.single p.dir1 1 ∨
      y = p.site + Pi.single p.dir2 1) : T.dist p.site y ≤ 1 := by
    rcases hy with rfl | rfl | rfl
    · rw [T.dist_self]
      exact zero_le_one
    · exact h1 p.dir1
    · exact h1 p.dir2
  calc T.dist b.site b'.site ≤ T.dist b.site p.site + T.dist p.site b'.site :=
        T.dist_triangle _ _ _
    _ = T.dist p.site b.site + T.dist p.site b'.site := by rw [T.dist_comm b.site]
    _ ≤ 1 + 1 := add_le_add (h _ (site_eq_or_of_mem_pathLinks_squareWord _ p hb))
        (h _ (site_eq_or_of_mem_pathLinks_squareWord _ p hb'))
    _ = 2 := by norm_num

/-- The base site of a plaquette is within torus distance one of the base site of each of its
links. -/
theorem torusDist_site_le_one_of_mem_pathLinks_squareWord
    (p : LatticePlaquette (ι → ZMod T.n) ι) {b : LatticeLink (ι → ZMod T.n) ι}
    (hb : b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p)) :
    torusDist p.site b.site ≤ 1 :=
  LatticeGauge.torusDist_le_one_of_mem_pathLinks_squareWord p (l := b) hb

/-- The links of one plaquette have base sites within torus distance two. -/
theorem torusDist_site_le_two_of_mem_pathLinks_squareWord
    (p : LatticePlaquette (ι → ZMod T.n) ι) {b b' : LatticeLink (ι → ZMod T.n) ι}
    (hb : b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p))
    (hb' : b' ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p)) :
    torusDist b.site b'.site ≤ 2 :=
  LatticeGauge.torusDist_link_site_le_two_of_mem_pathLinks_squareWord (x := b.site) (μ := b.dir)
    (p := p) hb (l := b') hb'

/-- **Sites within torus distance two lie in layers within one of each other** for `L ≥ 2`: the
separation `ϱ L^j`, `ϱ > 1`, of the tower exceeds `2`. -/
theorem layer_le_add_one_of_torusDist_le_two (hL : 2 ≤ T.L) {x y : ι → ZMod T.n}
    (h : torusDist x y ≤ 2) : layer T.depth T.Ω y ≤ layer T.depth T.Ω x + 1 := by
  refine layer_le_add_one_of_torusDist_le T.geom.nested T.sep ?_
  have hL' : (2 : ℝ) ≤ T.L := by exact_mod_cast hL
  have hpow : (T.L : ℝ) ≤ (T.L : ℝ) ^ (layer T.depth T.Ω x + 1) :=
    le_self_pow₀ (by linarith only [hL']) (Nat.succ_ne_zero _)
  calc torusDist x y ≤ 2 := h
    _ ≤ (T.L : ℝ) ^ (layer T.depth T.Ω x + 1) := hL'.trans hpow
    _ ≤ T.ϱ * (T.L : ℝ) ^ (layer T.depth T.Ω x + 1) :=
        le_mul_of_one_le_left (by positivity) T.one_lt_ϱ.le

/-- **The stencil scale of a site**: for `L ≥ 2`, every site within torus distance two of `x` has
scale at least `L^{j(x) - 1}` (natural subtraction: `1` at `j(x) = 0`). -/
theorem pow_layer_sub_one_le_srcScale (hL : 2 ≤ T.L) {x y : ι → ZMod T.n}
    (h : torusDist x y ≤ 2) : (T.L : ℝ) ^ (layer T.depth T.Ω x - 1) ≤ T.srcScale y := by
  have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
  have hl := T.layer_le_add_one_of_torusDist_le_two hL (y := x) (by rwa [torusDist_comm])
  rw [srcScale, layerScale]
  exact pow_le_pow_right₀ h1 (by omega)

/-- The scale of a site is at most `L` times its stencil scale `L^{j(x) - 1}`. -/
theorem srcScale_le_mul_pow_layer_sub_one (x : ι → ZMod T.n) :
    T.srcScale x ≤ T.L * (T.L : ℝ) ^ (layer T.depth T.Ω x - 1) := by
  have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
  rw [srcScale, layerScale, ← pow_succ']
  exact pow_le_pow_right₀ h1 (by omega)

/-- **The base sites of one plaquette lie in layers within one of each other** for `L ≥ 2`: the
separation `ϱ L^j`, `ϱ > 1`, exceeds their torus distance `2`. -/
theorem layer_le_add_one_of_mem_pathLinks_squareWord (hL : 2 ≤ T.L)
    (p : LatticePlaquette (ι → ZMod T.n) ι) {b b' : LatticeLink (ι → ZMod T.n) ι}
    (hb : b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p))
    (hb' : b' ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p)) :
    layer T.depth T.Ω b'.site ≤ layer T.depth T.Ω b.site + 1 :=
  T.layer_le_add_one_of_torusDist_le_two hL
    (T.torusDist_site_le_two_of_mem_pathLinks_squareWord p hb hb')

/-- **The scales of the base sites of one plaquette have ratio at most `L`** for `L ≥ 2`: the
scale hypothesis of the measured Hessian kernels at `χ = L` on the tower. -/
theorem srcScale_le_mul_of_mem_pathLinks_squareWord (hL : 2 ≤ T.L)
    (p : LatticePlaquette (ι → ZMod T.n) ι) {b b' : LatticeLink (ι → ZMod T.n) ι}
    (hb : b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p))
    (hb' : b' ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p)) :
    T.srcScale b'.site ≤ T.L * T.srcScale b.site := by
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
  rw [srcScale, srcScale, layerScale, layerScale, ← pow_succ']
  exact pow_le_pow_right₀ hL1 (T.layer_le_add_one_of_mem_pathLinks_squareWord hL p hb hb')

/-- **The corners of a plaquette are within torus distance two of the base site of each of its
links**. -/
theorem torusDist_site_le_two_of_mem_corners (p : LatticePlaquette (ι → ZMod T.n) ι)
    {b : LatticeLink (ι → ZMod T.n) ι}
    (hb : b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p)) {c : ι → ZMod T.n}
    (hc : c ∈ p.corners (Pi.single · 1)) : torusDist b.site c ≤ 2 := by
  have h1 : ∀ (x : ι → ZMod T.n) κ, torusDist x (x + Pi.single κ 1) ≤ 1 :=
    torusDist_add_single_le
  have h1' : ∀ (x : ι → ZMod T.n) κ, torusDist (x + Pi.single κ 1) x ≤ 1 := fun x κ ↦ by
    rw [torusDist_comm]
    exact torusDist_add_single_le x κ
  have h2 : ∀ x y z : ι → ZMod T.n, torusDist x y ≤ 1 → torusDist y z ≤ 1 →
      torusDist x z ≤ 2 := fun x y z h h' ↦
    (torusDist_triangle x y z).trans (by linarith only [h, h'])
  have hb' := site_eq_or_of_mem_pathLinks_squareWord _ p hb
  have hc' : c = p.site ∨ c = p.site + Pi.single p.dir1 1 ∨ c = p.site + Pi.single p.dir2 1 ∨
      c = p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 := by
    rw [corners_eq] at hc
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hc
  have h0 : ∀ x : ι → ZMod T.n, torusDist x x ≤ 2 := fun x ↦ by
    rw [torusDist_self]
    exact zero_le_two
  rcases hb' with h | h | h <;> rcases hc' with h' | h' | h' | h' <;> rw [h, h']
  · exact h0 _
  · exact (h1 p.site p.dir1).trans one_le_two
  · exact (h1 p.site p.dir2).trans one_le_two
  · exact h2 _ _ _ (h1 p.site p.dir1) (h1 _ p.dir2)
  · exact (h1' p.site p.dir1).trans one_le_two
  · exact h0 _
  · exact h2 _ p.site _ (h1' p.site p.dir1) (h1 p.site p.dir2)
  · exact (h1 _ p.dir2).trans one_le_two
  · exact (h1' p.site p.dir2).trans one_le_two
  · exact h2 _ p.site _ (h1' p.site p.dir2) (h1 p.site p.dir1)
  · exact h0 _
  · rw [add_right_comm]
    exact (h1 _ p.dir1).trans one_le_two

/-- **Interior and boundary rows of the source selection** (research note rs103 §5.4): let `P` be
the plaquettes all of whose corners lie in `Ω₀` (`P_in(Ω₀)`, CMP 102b (5),
`LargeField.domainWilsonAction`), and let every site outside `Ω₀` be at torus distance `> 2` from
every site of layer `j ≥ 1` (`hcol`: the collar between `Ω₀ᶜ` and `Ω₁` exceeds the stencil
distance two; rs103 §5.4: the collar between `Ω_{j-1}ᶜ` and `Ω_j` contains the distance-two
stencil, from `R M₁ ℓ_{j-1} > 2 η`; at a domain sequence `IsDomainSequence.two_lt_torusDist_of_
notMem`). Then at every link `b` either all plaquettes through `b` are selected (an interior row:
a full star of `P`), or `b` lies in the outer layer, `j(b) = 0`. -/
theorem forall_mem_or_layer_eq_zero {Ω₀ : Set (ι → ZMod T.n)}
    {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (b : LatticeLink (ι → ZMod T.n) ι) :
    (∀ p : LatticePlaquette (ι → ZMod T.n) ι,
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) → p ∈ P) ∨
      layer T.depth T.Ω b.site = 0 := by
  by_cases h : ∀ p : LatticePlaquette (ι → ZMod T.n) ι,
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) → p ∈ P
  · exact Or.inl h
  · right
    simp only [not_forall] at h
    obtain ⟨p, hb, hp⟩ := h
    rw [hP, Set.not_subset] at hp
    obtain ⟨c, hc, hc0⟩ := hp
    have hd := T.torusDist_site_le_two_of_mem_corners p hb hc
    by_contra h0
    have h3 := hcol c hc0 b.site h0
    rw [torusDist_comm] at h3
    linarith only [h3, hd]

/-- **The collar hypothesis is satisfiable** by a proper subdomain: the complement of the
distance-two neighbourhood of the layers `j ≥ 1` is at distance `> 2` from them (a witness for
`hcol` of `forall_mem_or_layer_eq_zero` with `Ω₀` the neighbourhood; `Ω₀ = univ` is the other
extreme; the source's `Ω₀` of a domain sequence: `IsDomainSequence.two_lt_torusDist_of_notMem`). -/
theorem two_lt_torusDist_of_notMem_nbhd :
    ∀ x ∉ {x : ι → ZMod T.n | ∃ y, layer T.depth T.Ω y ≠ 0 ∧ torusDist x y ≤ 2}, ∀ y,
      layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y :=
  fun _ hx y hy ↦ lt_of_not_ge fun h ↦ hx ⟨y, hy, h⟩

/-- **The sites of the layers `j ≥ 1` lie in `Ω₁`**: a collar `> 2` between `Ω₀ᶜ` and `Ω₁` gives
the collar hypothesis `hcol` of `forall_mem_or_layer_eq_zero`. -/
theorem two_lt_torusDist_of_forall_mem_one {Ω₀ : Set (ι → ZMod T.n)}
    (h : ∀ x ∉ Ω₀, ∀ y ∈ T.Ω 1, 2 < torusDist x y) :
    ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y :=
  fun x hx y hy ↦ h x hx y (mem_of_le_layer T.geom.nested le_rfl (by omega))

section Kernel

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]
  (W : LatticeLink (ι → ZMod T.n) ι → unitary (Matrix n n ℂ))

/-- **The measured quartic Hessian kernel on the layers of the tower** (the quartic line of
research note rs103 (5.8), in the trace normalization; auxiliary toward CMP 102b (189), NOT the
source statement): on a truncated response tower with `L ≥ 2`, for the quartic remainder
`S(a) = η^{d-4} V₄(η a)` of the `U(n)` Wilson action at mesh `η > 0` over a plaquette set `P` (the
source selection `P_in(Ω₀)`, or all plaquettes), a background of any flux and
a Hermitian field with `‖a_b‖ ≤ r / (η L^{j(b)})`, the operator-valued measured kernel (measure
`η^d`, positions the base sites at the hierarchy distance) of the force `η^{-d} D²S(a)` is
two-sided bounded, from the value normalizer `ℓ_b = η L^{j(b)}` to the force normalizer `ℓ_b³`
(paired normalizers interchanged), by `64 (d - 1) L³ r² e^{4r} e^{2ρ}` at every rate `ρ ≥ 0`,
uniformly in the depth, the volume, the domains, `n` and `η`. -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_quarticRemainder (hL : 2 ≤ T.L)
    (P : Finset (LatticePlaquette (ι → ZMod T.n) ι)) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η)
    {a : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)} {r : ℝ}
    (ha : ∀ b, ‖(a b : Matrix n n ℂ)‖ ≤ r / (η * T.srcScale b.site)) :
    letI := T.pseudoMetricSpace
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site) (fun b ↦ b.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (fun b ↦ η * T.srcScale b.site) (fun b ↦ (η * T.srcScale b.site) ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P,
            reTrace n ((((backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site
              (squareWord p)).map exp).prod - List.expProdTaylor 4 (backgroundGenerators
                (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p))) *
                ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
                  Matrix n n ℂ))) a)))
      (64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * r ^ 2 * Real.exp (4 * r) *
        Real.exp (ρ * 2)).toNNReal :=
  letI := T.pseudoMetricSpace
  LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quarticRemainder
    (fun μ ↦ Pi.single μ 1) W P (fun b ↦ b.site)
    (fun p _ _ hb hb' ↦ T.dist_site_le_two_of_mem_pathLinks_squareWord p hb hb') hρ hη
    (fun b ↦ le_mul_of_one_le_right hη.le (one_le_layerScale T.geom.one_le _))
    (fun p _ _ hb hb' ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb' hb) hη.le) ha

/-- **The measured curvature-cubic Hessian kernel on the layers of the tower** (the
curvature-cubic line of research note rs103 (5.8), in the trace normalization; auxiliary toward
CMP 102b (189), NOT the source statement): on a truncated response tower with `L ≥ 2`, for the
cubic term times the background defect,
`S(a) = η^{d-4} ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(η a)) (W_p - 1))` at mesh `η > 0` over a plaquette
set `P`, a background with `‖W_p - 1‖ ≤ α L^{-2 j}` at the smallest layer `j` of the base
sites of `p` (some `b ∈ ∂p` with `‖W_p - 1‖ L^{2 j(b)} ≤ α`) and a Hermitian field with
`‖a_b‖ ≤ r / (η L^{j(b)})`, the operator-valued measured kernel of the force `η^{-d} D²S(a)` is
two-sided bounded, from `ℓ_b = η L^{j(b)}` to `ℓ_b³`, by `32 (d - 1) L³ α r e^{2ρ}` at every rate
`ρ ≥ 0`, uniformly in the depth, the volume, the domains, `n` and `η`. -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_cubicTerm_mul_sub_one (hL : 2 ≤ T.L)
    (P : Finset (LatticePlaquette (ι → ZMod T.n) ι)) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η)
    {α : ℝ}
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {a : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)} {r : ℝ}
    (ha : ∀ b, ‖(a b : Matrix n n ℂ)‖ ≤ r / (η * T.srcScale b.site)) :
    letI := T.pseudoMetricSpace
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site) (fun b ↦ b.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (fun b ↦ η * T.srcScale b.site) (fun b ↦ (η * T.srcScale b.site) ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P,
            reTrace n ((List.expProdTaylor 4 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W
              (η • Z) p.site (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators
                (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p))) *
                  (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
                    Matrix n n ℂ) - 1))) a)))
      (32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * α * r *
        Real.exp (ρ * 2)).toNNReal :=
  letI := T.pseudoMetricSpace
  LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_cubicTerm_mul_sub_one
    (fun μ ↦ Pi.single μ 1) W P (fun b ↦ b.site)
    (fun p _ _ hb hb' ↦ T.dist_site_le_two_of_mem_pathLinks_squareWord p hb hb') hρ hη
    (fun b ↦ le_mul_of_one_le_right hη.le (one_le_layerScale T.geom.one_le _))
    (fun p _ _ hb hb' ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb' hb) hη.le)
    (fun p ↦ (hW p).imp fun b hb ↦ ⟨hb.1, by
      rw [mul_pow, mul_left_comm, mul_comm α]
      exact mul_le_mul_of_nonneg_left hb.2 (sq_nonneg η)⟩) ha

/-- **The measured complex quartic Hessian kernel on the layers of the tower** (the quartic line
of research note rs103 (5.8) on the complexified chart, in the trace normalization; auxiliary
toward CMP 102b (189), NOT the source statement): on a truncated response tower with `L ≥ 2`, for
the holomorphic quartic remainder `S(Z) = η^{d-4} V₄(η Z)` of the `U(n)` Wilson action at mesh
`η > 0` over a plaquette set `P` (`τ = tr`; the source selection `P_in(Ω₀)`, or all plaquettes), a
background of any flux and a complex field with `‖a_b‖ ≤ r / (η L^{j(b)})`, the operator-valued
measured kernel (measure `η^d`, positions the base sites at the hierarchy distance) of the complex
force `η^{-d} D²S(a)` (`traceForce`) is two-sided bounded, from `ℓ_b = η L^{j(b)}` to `ℓ_b³`
(paired normalizers interchanged), by `64 (d - 1) L³ r² e^{4r} e^{2ρ}` at every rate `ρ ≥ 0`,
uniformly in the depth, the volume, the domains, `n` and `η`
(`isKernelBounded_measuredKernelOfCLM_traceForce_scaled_quarticRemainder_halfSum` at `χ = L`,
`a₀ = 2`). -/
theorem isKernelBounded_measuredKernelOfCLM_traceForce_quarticRemainder_halfSum (hL : 2 ≤ T.L)
    (P : Finset (LatticePlaquette (ι → ZMod T.n) ι)) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η)
    {a : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (ha : ∀ b, ‖a b‖ ≤ r / (η * T.srcScale b.site)) :
    letI := T.pseudoMetricSpace
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site) (fun b ↦ b.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (fun b ↦ η * T.srcScale b.site) (fun b ↦ (η * T.srcScale b.site) ^ 3)
      (Matrix.measuredKernelOfCLM (V := Matrix n n ℂ) (fun _ ↦ η ^ Fintype.card ι)
        ((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
          fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
            (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (traceCLM n (((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).map (Complex.I • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                  (squareWord p)).map (Complex.I • ·))) *
                    ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
                      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) +
              traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
                  ((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                    (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
                      List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                        ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                          ((-Complex.I) • ·)))))) a)).restrictScalars ℝ))
      (64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * r ^ 2 * Real.exp (4 * r) *
        Real.exp (ρ * 2)).toNNReal :=
  letI := T.pseudoMetricSpace
  LatticeGauge.isKernelBounded_measuredKernelOfCLM_traceForce_scaled_quarticRemainder_halfSum
    (fun μ ↦ Pi.single μ 1) W P (fun b ↦ b.site)
    (fun p _ _ hb hb' ↦ T.dist_site_le_two_of_mem_pathLinks_squareWord p hb hb') hρ hη
    (fun b ↦ le_mul_of_one_le_right hη.le (one_le_layerScale T.geom.one_le _))
    (fun p _ _ hb hb' ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb' hb) hη.le) ha

/-- **The measured complex curvature-cubic Hessian kernel on the layers of the tower** (the
curvature-cubic line of research note rs103 (5.8) on the complexified chart, in the trace
normalization; auxiliary toward CMP 102b (189), NOT the source statement): on a truncated response
tower with `L ≥ 2`, for the holomorphic cubic term times the background defect at mesh `η > 0` over
a plaquette set `P`, a background with `‖W_p - 1‖ L^{2 j(b)} ≤ α` at some `b ∈ ∂p` and a complex
field with `‖a_b‖ ≤ r / (η L^{j(b)})`, the operator-valued measured kernel of the complex force
`η^{-d} D²S(a)` (`traceForce`) is two-sided bounded, from `ℓ_b = η L^{j(b)}` to `ℓ_b³`, by
`32 (d - 1) L³ α r e^{2ρ}` at every rate `ρ ≥ 0`, uniformly in the depth, the volume, the domains,
`n` and `η` (`isKernelBounded_measuredKernelOfCLM_traceForce_scaled_cubicTerm_mul_sub_one_halfSum`
at `χ = L`, `a₀ = 2`). -/
theorem isKernelBounded_measuredKernelOfCLM_traceForce_cubicTerm_mul_sub_one_halfSum
    (hL : 2 ≤ T.L) (P : Finset (LatticePlaquette (ι → ZMod T.n) ι)) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ}
    (hη : 0 < η) {α : ℝ}
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {a : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (ha : ∀ b, ‖a b‖ ≤ r / (η * T.srcScale b.site)) :
    letI := T.pseudoMetricSpace
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site) (fun b ↦ b.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (fun b ↦ η * T.srcScale b.site) (fun b ↦ (η * T.srcScale b.site) ^ 3)
      (Matrix.measuredKernelOfCLM (V := Matrix n n ℂ) (fun _ ↦ η ^ Fintype.card ι)
        ((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
          fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
            (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (traceCLM n ((List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z)
                  p.site (squareWord p)).map (Complex.I • ·))) *
                    (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
                      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)) +
              traceCLM n (((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1) * (List.expProdTaylor 4
                  ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                    (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                      ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                        (squareWord p)).reverse.map ((-Complex.I) • ·)))))) a)).restrictScalars ℝ))
      (32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * α * r *
        Real.exp (ρ * 2)).toNNReal :=
  letI := T.pseudoMetricSpace
  LatticeGauge.isKernelBounded_measuredKernelOfCLM_traceForce_scaled_cubicTerm_mul_sub_one_halfSum
    (fun μ ↦ Pi.single μ 1) W P (fun b ↦ b.site)
    (fun p _ _ hb hb' ↦ T.dist_site_le_two_of_mem_pathLinks_squareWord p hb hb') hρ hη
    (fun b ↦ le_mul_of_one_le_right hη.le (one_le_layerScale T.geom.one_le _))
    (fun p _ _ hb hb' ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb' hb) hη.le)
    (fun p ↦ (hW p).imp fun b hb ↦ ⟨hb.1, by
      rw [mul_pow, mul_left_comm, mul_comm α]
      exact mul_le_mul_of_nonneg_left hb.2 (sq_nonneg η)⟩) ha

/-- **The measured curvature-defect Hessian kernel on the layers of the tower** (the raw
curvature defect of research note rs103 (4.12) on the layers, the first line of (5.8), for the
Hessian of the quadratic term times the background defect; auxiliary toward CMP 102b (189), NOT
the source statement): on a truncated response tower with `L ≥ 2`, for
`S(a) = η^{d-4} ∑_p re tr ((T₃ - T₂)(z_p(η a)) (W_p - 1))` at mesh `η > 0` and a background with
`‖W_p - 1‖ L^{2 j(b)} ≤ α` at some `b ∈ ∂p`, the operator-valued measured kernel of the force
`η^{-d} D²S(a)` is two-sided bounded, from `ℓ_b = η L^{j(b)}` to `ℓ_b³`, by
`8 (d - 1) L³ α e^{2ρ}` at every rate `ρ ≥ 0` and every field `a`, uniformly in the depth, the
volume, the domains, `n` and `η`. The raw `K - CᵗC` itself:
`TruncatedResponseTower.isKernelBounded_reTraceForce_backgroundHessian_sub_covariantCurlC`. -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_quadraticTerm_mul_sub_one
    (hL : 2 ≤ T.L) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η) {α : ℝ}
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    (a : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)) :
    letI := T.pseudoMetricSpace
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site) (fun b ↦ b.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (fun b ↦ η * T.srcScale b.site) (fun b ↦ (η * T.srcScale b.site) ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p,
            reTrace n ((List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W
              (η • Z) p.site (squareWord p)) - List.expProdTaylor 2 (backgroundGenerators
                (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p))) *
                  (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
                    Matrix n n ℂ) - 1))) a)))
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * α * Real.exp (ρ * 2)).toNNReal :=
  letI := T.pseudoMetricSpace
  LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quadraticTerm_mul_sub_one
    (fun μ ↦ Pi.single μ 1) W (fun b ↦ b.site)
    (fun p _ _ hb hb' ↦ T.dist_site_le_two_of_mem_pathLinks_squareWord p hb hb') hρ hη
    (fun b ↦ le_mul_of_one_le_right hη.le (one_le_layerScale T.geom.one_le _))
    (fun p _ _ hb hb' ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb' hb) hη.le)
    (fun p ↦ (hW p).imp fun b hb ↦ ⟨hb.1, by
      rw [mul_pow, mul_left_comm, mul_comm α]
      exact mul_le_mul_of_nonneg_left hb.2 (sq_nonneg η)⟩) a

/-- **The measured kernel of the raw curvature defect `K - CᵗC` on the layers of the tower**
(research note rs103 (4.12) on the layers, the first line of (5.8), in the source normalization;
auxiliary toward CMP 102b (189), NOT the source statement): on a truncated response tower with
`L ≥ 2`, for `Φ_η(a) = η^{d-4} (K(η a) - ∑_p re tr (C_p(η a)²))` at mesh `η > 0` (`K` the `U(n)`
Hessian at `re tr`, `C_p` the covariant curl) and a background with `‖W_p - 1‖ L^{2 j(b)} ≤ α` at
some `b ∈ ∂p`, the operator-valued measured kernel of the force `η^{-d} ½ D²Φ_η(0)` of
`K - CᵗC` is two-sided bounded, from `ℓ_b = η L^{j(b)}` to `ℓ_b³`, by `8 (d - 1) L³ α e^{2ρ}` at
every rate `ρ ≥ 0`, uniformly in the depth, the volume, the domains, `n` and `η`
(`isKernelBounded_reTraceForce_scaled_backgroundHessian_sub_covariantCurlC` at `χ = L`,
`a₀ = 2`). -/
theorem isKernelBounded_reTraceForce_backgroundHessian_sub_covariantCurlC (hL : 2 ≤ T.L) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η) {α : ℝ}
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α) :
    letI := T.pseudoMetricSpace
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site) (fun b ↦ b.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (fun b ↦ η * T.srcScale b.site) (fun b ↦ (η * T.srcScale b.site) ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • (backgroundHessian (fun μ ↦ Pi.single μ 1) W
              (reTrace n) Finset.univ (η • Z) - ∑ p, reTrace n (covariantCurlC
                (fun μ ↦ Pi.single μ 1) W (fun l ↦ ((η • Z) l : Matrix n n ℂ)) p *
                  covariantCurlC (fun μ ↦ Pi.single μ 1) W
                    (fun l ↦ ((η • Z) l : Matrix n n ℂ)) p))) 0)))
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * α * Real.exp (ρ * 2)).toNNReal :=
  letI := T.pseudoMetricSpace
  LatticeGauge.isKernelBounded_reTraceForce_scaled_backgroundHessian_sub_covariantCurlC
    (fun μ ↦ Pi.single μ 1) W (fun b ↦ b.site)
    (fun p _ _ hb hb' ↦ T.dist_site_le_two_of_mem_pathLinks_squareWord p hb hb') hρ hη
    (fun b ↦ le_mul_of_one_le_right hη.le (one_le_layerScale T.geom.one_le _))
    (fun p _ _ hb hb' ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb' hb) hη.le)
    (fun p ↦ (hW p).imp fun b hb ↦ ⟨hb.1, by
      rw [mul_pow, mul_left_comm, mul_comm α]
      exact mul_le_mul_of_nonneg_left hb.2 (sq_nonneg η)⟩)

/-- **The stencil hypotheses of the flat-trace cubic Hessian on the tower**: for `L ≥ 2`, a
background with `‖W_p - 1‖ L^{2 j(b')} ≤ α` at some `b' ∈ ∂p` and a link `b`, at the stencil scale
`s = L^{j(b) - 1}` (natural subtraction): `‖W_p - 1‖ ≤ α / s²` on the plaquettes through `b`, and
`s` is at most the scale of every base site read by the stencil at `b` (the links of the plaquettes
through `b`, their base sites, `x` and `x - e_ν`, `x` the base site of `b`): these sites are within
torus distance two of `x`, hence in layers at least `j(b) - 1` (`pow_layer_sub_one_le_srcScale`).
These witness the hypotheses `hδ`, `hwl`, `hwg`, `hwp` of
`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling` on the tower. -/
theorem flatCubicTerm_stencil (hL : 2 ≤ T.L) {α : ℝ}
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    (b : LatticeLink (ι → ZMod T.n) ι) :
    (∀ p ∈ (Finset.univ : Finset (LatticePlaquette (ι → ZMod T.n) ι)),
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ α / ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2) ∧
    (∀ p ∈ (Finset.univ : Finset (LatticePlaquette (ι → ZMod T.n) ι)),
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
      ∀ l ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
        (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤ T.srcScale l.site) ∧
    (∀ p ∈ (Finset.univ : Finset (LatticePlaquette (ι → ZMod T.n) ι)),
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
        ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 ≤ T.srcScale p.site ^ 2) ∧
    ∀ ν : ι, ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤ T.srcScale b.site ∧
      (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤ T.srcScale (b.site - Pi.single ν 1)) := by
  have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
  have hs0 : 0 < (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) :=
    zero_lt_one.trans_le (one_le_pow₀ h1)
  have hpl : ∀ p (l : LatticeLink (ι → ZMod T.n) ι),
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
      l ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
        (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤ T.srcScale l.site := fun p l hb hl ↦
    T.pow_layer_sub_one_le_srcScale hL
      (T.torusDist_site_le_two_of_mem_pathLinks_squareWord p hb hl)
  refine ⟨fun p _ hb ↦ ?_, fun p _ hb l hl ↦ hpl p l hb hl, fun p _ hb ↦ ?_, fun ν ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨b', hb', hδ⟩ := hW p
    rw [le_div_iff₀ (pow_pos hs0 2)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le (hpl p b' hb hb') 2)
      (norm_nonneg _)).trans hδ
  · refine pow_le_pow_left₀ hs0.le (T.pow_layer_sub_one_le_srcScale hL ?_) 2
    rw [torusDist_comm]
    exact (T.torusDist_site_le_one_of_mem_pathLinks_squareWord p hb).trans one_le_two
  · exact T.pow_layer_sub_one_le_srcScale hL (by rw [torusDist_self]; exact zero_le_two)
  · refine T.pow_layer_sub_one_le_srcScale hL ?_
    have h := torusDist_add_single_le (b.site - Pi.single ν 1) ν
    rw [sub_add_cancel, torusDist_comm] at h
    exact h.trans one_le_two
/-- **The flat-trace cubic Hessian on the layers of the tower, over the source selection** (research
note rs103 (5.5) real form, the flat-cubic line of (5.9) in lattice units with the collar loss
`L³` of (5.7) and the outer-layer rows of §5.3; auxiliary toward CMP 102b (189), NOT the source
statement): on a truncated response tower with `L ≥ 2`, a background with
`‖W_p - 1‖ L^{2 j(b')} ≤ α` at some `b' ∈ ∂p` (`α ≥ 0`), the plaquettes `P = P_in(Ω₀)` all of
whose corners lie in `Ω₀` (`hP`; CMP 102b (5)) with a collar `> 2` between `Ω₀ᶜ` and the
layers `j ≥ 1` (`hcol`), Hermitian fields `a`, `u` and any link `b`, the force of the Hessian of
the flat-trace
cubic term `F(Y) = ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(Y)))` obeys
`L^{3 j(b)} ‖(reTraceForce (D²F(a)) u)(b)‖ ≤ 4 (22 + 32 α)(d - 1) L³ ‖a‖ ‖u‖` in the layer jet
norm `max (sup_l L^{j(l)} ‖Y(l)‖, sup_{l, ν} L^{2 j(l)} ‖(∇_ν Y)(l)‖)` (`covariantGradScaling`).
At an interior row (`forall_mem_or_layer_eq_zero`) the star of `b` is full
(`symmPlaquette_indicator_eq_of_forall_mem`) and
`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling` applies at the stencil
scale `s = L^{j(b) - 1}` (`flatCubicTerm_stencil`), `κ = α`, `L^{j(b)} ≤ L s`; at a boundary row
`j(b) = 0` and the crude bound `32 (d - 1) ‖a‖ ‖u‖`
(`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_forall_norm_le`) is smaller (rs103's
`max {16, L³ (22 + 32 α)}` is its second entry). At `Ω₀ = univ` (`hcol` vacuous) `P` is all
plaquettes of the torus. Uniform in the depth, the volume, the domains and `n`. -/
theorem srcScale_pow_three_mul_norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le
    (hL : 2 ≤ T.L) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (a u : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ))
    (b : LatticeLink (ι → ZMod T.n) ι) :
    T.srcScale b.site ^ 3 * ‖((Matrix.reTraceForce (fderiv ℝ (fderiv ℝ
      fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P,
        reTrace n (List.expProdTaylor 4 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W Z
          p.site (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators
            (fun μ ↦ Pi.single μ 1) W Z p.site (squareWord p)))) a) u b :
              selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      4 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ T.srcScale l.site) (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _)
            fun l ↦ (a l : Matrix n n ℂ)‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ T.srcScale l.site) (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _)
            fun l ↦ (u l : Matrix n n ℂ)‖ := by
  have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
  have hb0 := T.srcScale_pos (zero_lt_two.trans_le hL) b.site
  rcases T.forall_mem_or_layer_eq_zero hP hcol b with hint | h0
  · have hs1 : (1 : ℝ) ≤ (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) := one_le_pow₀ h1
    have hs0 := zero_lt_one.trans_le hs1
    obtain ⟨hδ, hwl, hwg, hwp⟩ := T.flatCubicTerm_stencil W hL hW b
    have key := norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling
      (fun μ ↦ Pi.single μ 1) W P b.site b.dir hs1 hα
      (fun p _ hb ↦ hδ p (Finset.mem_univ p) hb)
      (symmPlaquette_indicator_eq_of_forall_mem _ hint)
      (w := fun l ↦ T.srcScale l.site)
      (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
      (w' := fun k ↦ T.srcScale k.1.site ^ 2) (fun _ ↦ sq_nonneg _)
      (fun p _ hb ↦ hwl p (Finset.mem_univ p) hb)
      (fun p _ hb ↦ ⟨hwg p (Finset.mem_univ p) hb, hwg p (Finset.mem_univ p) hb⟩)
      (fun ν _ ↦ ⟨(hwp ν).1, (hwp ν).1, (hwp ν).2, (hwp ν).2,
        pow_le_pow_left₀ hs0.le (hwp ν).1 2, pow_le_pow_left₀ hs0.le (hwp ν).1 2,
        pow_le_pow_left₀ hs0.le (hwp ν).2 2, pow_le_pow_left₀ hs0.le (hwp ν).2 2,
        pow_le_pow_left₀ hs0.le (hwp ν).2 2⟩) a u
    refine (mul_le_mul_of_nonneg_left key (pow_pos hb0 3).le).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0.le
      (T.srcScale_le_mul_pow_layer_sub_one b.site) 3) (by positivity)).trans_eq ?_
    field_simp
  · have hs : T.srcScale b.site = 1 := by rw [srcScale, layerScale, h0, pow_zero]
    have hv : ∀ (Y : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ))
        (l : LatticeLink (ι → ZMod T.n) ι), ‖(Y l : Matrix n n ℂ)‖ ≤
          ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
            (fun l ↦ T.srcScale l.site)
            (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
            (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _)
              fun l ↦ (Y l : Matrix n n ℂ)‖ := fun Y l ↦
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_layerScale T.geom.one_le _)).trans
        (weight_mul_norm_le_covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (w := fun l ↦ T.srcScale l.site)
          (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (w' := fun k ↦ T.srcScale k.1.site ^ 2) (fun _ ↦ sq_nonneg _)
          (fun l ↦ (Y l : Matrix n n ℂ)) l)
    rw [hs, one_pow, one_mul]
    refine (norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_forall_norm_le
      (fun μ ↦ Pi.single μ 1) W P b (norm_nonneg _) (norm_nonneg _)
      (fun _ _ _ l _ ↦ hv a l) (fun _ _ _ l _ ↦ hv u l)).trans ?_
    have hL3 : (1 : ℝ) ≤ (T.L : ℝ) ^ 3 := one_le_pow₀ h1
    have hc : (32 : ℝ) ≤ 4 * (22 + 32 * α) * (T.L : ℝ) ^ 3 := by
      nlinarith only [hL3, hα]
    have hn : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ‖ScaledSup.ofFun (covariantGradScaling
        (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W (fun l ↦ T.srcScale l.site)
          (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _)
            fun l ↦ (a l : Matrix n n ℂ)‖ * ‖ScaledSup.ofFun (covariantGradScaling
        (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W (fun l ↦ T.srcScale l.site)
          (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _)
            fun l ↦ (u l : Matrix n n ℂ)‖ := by positivity
    calc _ = 32 * (((Fintype.card ι - 1 : ℕ) : ℝ) * _ * _) := by ring
      _ ≤ 4 * (22 + 32 * α) * (T.L : ℝ) ^ 3 * (((Fintype.card ι - 1 : ℕ) : ℝ) * _ * _) :=
          mul_le_mul_of_nonneg_right hc hn
      _ = _ := by ring

/-- **The complexified flat-trace cubic Hessian on the layers of the tower, over the source
selection** (research note rs103 (5.5), (5.6) in lattice units with the collar loss `L³` of (5.7)
and the outer-layer rows of §5.3; auxiliary toward CMP 102b (189), NOT the source statement): in
the setting of `srcScale_pow_three_mul_norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le`
(`P = P_in(Ω₀)` with the collar `hcol`), the `ℂ`-bilinear extension `H^ℂ` of the real Hessian
force at `b` (`complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_ofReal`) obeys
`L^{3 j(b)} ‖H^ℂ(z, w)‖ ≤ 16 (22 + 32 α)(d - 1) L³ ‖z‖ ‖w‖` for complex matrix fields in the
layer jet norm: at interior rows
`norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le` at
`s = L^{j(b) - 1}`, `κ = α`; at boundary rows (`j(b) = 0`) the crude `128 (d - 1)`
(`norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le_of_one_le`). rs103
(5.6) has `24 (22 + 32 α χ²)(d - 1) χ⁴` at scale ratio `χ`. -/
theorem srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le
    (hL : 2 ≤ T.L) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (z w : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι) :
    T.srcScale b.site ^ 3 * ‖MultilinearMap.complexify
      (LinearMap.compLeft realPart (LatticeLink (ι → ZMod T.n) ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink (ι → ZMod T.n) ι))
      LinearMap.compLeft_realPart_I_smul LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink (ι → ZMod T.n) ι →
            selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink (ι → ZMod T.n) ι →
            selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
              (backgroundGenerators (fun μ ↦ Pi.single μ 1) W Z p.site (squareWord p)) -
                List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W Z p.site
                  (squareWord p)))) Y) b) 0).toMultilinearMap) ![z, w]‖ ≤
      16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ T.srcScale l.site) (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _) z‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ T.srcScale l.site) (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _) w‖ := by
  have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
  have hb0 := T.srcScale_pos (zero_lt_two.trans_le hL) b.site
  rcases T.forall_mem_or_layer_eq_zero hP hcol b with hint | h0
  · have hs1 : (1 : ℝ) ≤ (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) := one_le_pow₀ h1
    have hs0 := zero_lt_one.trans_le hs1
    obtain ⟨hδ, hwl, hwg, hwp⟩ := T.flatCubicTerm_stencil W hL hW b
    have key := norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le
      (fun μ ↦ Pi.single μ 1) W P b.site b.dir hs1 hα
      (fun p _ hb ↦ hδ p (Finset.mem_univ p) hb)
      (symmPlaquette_indicator_eq_of_forall_mem _ hint)
      (v := fun l ↦ T.srcScale l.site)
      (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
      (w' := fun k ↦ T.srcScale k.1.site ^ 2) (fun _ ↦ sq_nonneg _)
      (fun p _ hb ↦ hwl p (Finset.mem_univ p) hb)
      (fun p _ hb ↦ ⟨hwg p (Finset.mem_univ p) hb, hwg p (Finset.mem_univ p) hb⟩)
      (fun ν _ ↦ ⟨(hwp ν).1, (hwp ν).1, (hwp ν).2, (hwp ν).2,
        pow_le_pow_left₀ hs0.le (hwp ν).1 2, pow_le_pow_left₀ hs0.le (hwp ν).1 2,
        pow_le_pow_left₀ hs0.le (hwp ν).2 2, pow_le_pow_left₀ hs0.le (hwp ν).2 2,
        pow_le_pow_left₀ hs0.le (hwp ν).2 2⟩) z w
    refine (mul_le_mul_of_nonneg_left key (pow_pos hb0 3).le).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0.le
      (T.srcScale_le_mul_pow_layer_sub_one b.site) 3) (by positivity)).trans_eq ?_
    field_simp
  · have hs : T.srcScale b.site = 1 := by rw [srcScale, layerScale, h0, pow_zero]
    rw [hs, one_pow, one_mul]
    refine (norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le_of_one_le
      (fun μ ↦ Pi.single μ 1) W P b (v := fun l ↦ T.srcScale l.site)
      (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
      (w' := fun k ↦ T.srcScale k.1.site ^ 2) (fun _ ↦ sq_nonneg _)
      (fun _ _ _ _ _ ↦ one_le_layerScale T.geom.one_le _) z w).trans ?_
    have hL3 : (1 : ℝ) ≤ (T.L : ℝ) ^ 3 := one_le_pow₀ h1
    have hc : (128 : ℝ) ≤ 16 * (22 + 32 * α) * (T.L : ℝ) ^ 3 := by
      nlinarith only [hL3, hα]
    have hn : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ‖ScaledSup.ofFun (covariantGradScaling
        (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W (fun l ↦ T.srcScale l.site)
          (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _) z‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ T.srcScale l.site) (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
          (fun k ↦ T.srcScale k.1.site ^ 2) fun _ ↦ sq_nonneg _) w‖ := by positivity
    calc _ = 128 * (((Fintype.card ι - 1 : ℕ) : ℝ) * _ * _) := by ring
      _ ≤ 16 * (22 + 32 * α) * (T.L : ℝ) ^ 3 * (((Fintype.card ι - 1 : ℕ) : ℝ) * _ * _) :=
          mul_le_mul_of_nonneg_right hc hn
      _ = _ := by ring

/-- **The flat-trace cubic Hessian at mesh `η` on the layers of the tower, over the source
selection** (the flat-cubic line of research note rs103 (5.9), real form, in physical units;
auxiliary toward CMP 102b (189), NOT the source statement): in the setting of
`srcScale_pow_three_mul_norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le` (`P = P_in(Ω₀)` with
the collar `hcol`), for the flat-trace cubic term `S(a) = η^{d-4} F(η a)`,
`F = ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p))`, at mesh `η > 0`, the force `η^{-d} D²S(a)` (density
pairing `η^d`) obeys `ℓ_b³ ‖(η^{-d} reTraceForce (D²S(a)) u)(b)‖ ≤ 4 (22 + 32 α)(d - 1) L³ ‖a‖_η
‖u‖_η`, `ℓ_b = η L^{j(b)}`, in the physical jet norm `‖Y‖_η = max (sup_l ℓ_l ‖Y(l)‖,
sup_{l, ν} ℓ_l² ‖η⁻¹ (∇_ν Y)(l)‖)` (`covariantGradScaling` with weights `η L^{j(l)}`,
`η L^{2 j(l)}`; `norm_ofFun_covariantGradScaling_const_mul`): `S = η^{d-1} F` by homogeneity
(`sum_flatCubicTerm_smul`); uniformly in `η`, the depth, the volume, the domains and `n`. -/
theorem mul_srcScale_pow_three_mul_norm_reTraceForce_scaled_flatCubicTerm_le (hL : 2 ≤ T.L)
    {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (a u : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ))
    (b : LatticeLink (ι → ZMod T.n) ι) :
    (η * T.srcScale b.site) ^ 3 * ‖((Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ •
      fderiv ℝ (fderiv ℝ fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
        η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)) -
            List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z)
              p.site (squareWord p)))) a) u b : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      4 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _))
            fun l ↦ (a l : Matrix n n ℂ)‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _))
            fun l ↦ (u l : Matrix n n ℂ)‖ := by
  have hfun : (fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
      η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n (List.expProdTaylor 4
        (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z)
            p.site (squareWord p)))) = fun Z ↦ (η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 3) •
      ∑ p ∈ P, reTrace n (List.expProdTaylor 4 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W
        ((1 : ℝ) • Z) p.site (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators
          (fun μ ↦ Pi.single μ 1) W ((1 : ℝ) • Z) p.site (squareWord p))) := by
    funext Z
    rw [one_smul, sum_flatCubicTerm_smul, smul_smul]
  have key : fderiv ℝ (fderiv ℝ fun Z : LatticeLink (ι → ZMod T.n) ι →
      selfAdjoint (Matrix n n ℂ) ↦ η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n
        (List.expProdTaylor 4 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W
            (η • Z) p.site (squareWord p)))) a =
      (η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 3 * 1 ^ 2) • fderiv ℝ (fderiv ℝ
        fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n
          (List.expProdTaylor 4 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W Z p.site
            (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1)
              W Z p.site (squareWord p)))) ((1 : ℝ) • a) := by
    rw [hfun]
    exact fderiv_fderiv_const_smul_comp_smul (𝕜 := ℝ) (fun Z : LatticeLink (ι → ZMod T.n) ι →
      selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4 (backgroundGenerators
        (fun μ ↦ Pi.single μ 1) W Z p.site (squareWord p)) - List.expProdTaylor 3
          (backgroundGenerators (fun μ ↦ Pi.single μ 1) W Z p.site (squareWord p)))) _ 1 a
  rw [key, one_smul]
  have hB : ∀ D : (LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)) →L[ℝ]
      (LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ,
      (η ^ Fintype.card ι)⁻¹ • ((η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 3 * 1 ^ 2) • D) =
        η⁻¹ • D := fun D ↦ by
    ext w w'
    change (η ^ Fintype.card ι)⁻¹ * ((η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 3 * 1 ^ 2) *
      D w w') = η⁻¹ * D w w'
    rw [zpow_sub₀ hη.ne', zpow_natCast]
    field_simp
  rw [hB, Matrix.reTraceForce, ContinuousLinearMap.comp_smul, _root_.smul_apply, Pi.smul_apply,
    selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hη).le]
  have hsc := fun Y ↦ norm_ofFun_covariantGradScaling_const_mul (A := Matrix n n ℂ)
    (fun μ ↦ Pi.single μ 1) W hη (w := fun l ↦ T.srcScale l.site)
    (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
    (w' := fun k ↦ T.srcScale k.1.site ^ 2) (fun _ ↦ sq_nonneg _) Y
  rw [hsc, hsc]
  have h := T.srcScale_pow_three_mul_norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le W hL hα
    hW hP hcol a u b
  rw [Matrix.reTraceForce] at h
  have hη2 : (η * T.srcScale b.site) ^ 3 * η⁻¹ = η ^ 2 * T.srcScale b.site ^ 3 := by
    field_simp
  rw [← mul_assoc, hη2, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg η)).trans_eq ?_
  ring

/-- **The complexified flat-trace cubic Hessian at mesh `η` on the layers of the tower** (research
note rs103 (5.5), (5.6) in physical units with the collar loss `L³` of (5.7); auxiliary toward
CMP 102b (189), NOT the source statement): over the source selection `P = P_in(Ω₀)` with the
collar `hcol`, in the setting of
`mul_srcScale_pow_three_mul_norm_reTraceForce_scaled_flatCubicTerm_le`, the `ℂ`-bilinear extension
`H^ℂ_η = η⁻¹ H^ℂ` of the Hessian at `0` of the physical force
`G_η(Y) = (η^{-d} reTraceGradient (DS(Y)))(b)`, `S(Z) = η^{d-4} F(η Z)`
(`complexify_iteratedFDeriv_reTraceGradient_fderiv_scaled_sum_flatCubicTerm`), obeys
`ℓ_b³ ‖H^ℂ_η(z, w)‖ ≤ 16 (22 + 32 α)(d - 1) L³ ‖z‖_η ‖w‖_η` for complex matrix fields in the
physical jet norm, `ℓ_b = η L^{j(b)}`, uniformly in `η`, the depth, the volume, the domains and
`n` (`srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le`,
`norm_ofFun_covariantGradScaling_const_mul`). rs103 (5.6) has `24 (22 + 32 α χ²)(d - 1) χ⁴`. -/
theorem mul_srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_scaled_flatCubicTerm_le
    (hL : 2 ≤ T.L) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (z w : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι) :
    (η * T.srcScale b.site) ^ 3 * ‖MultilinearMap.complexify
      (LinearMap.compLeft realPart (LatticeLink (ι → ZMod T.n) ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink (ι → ZMod T.n) ι))
      LinearMap.compLeft_realPart_I_smul LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink (ι → ZMod T.n) ι →
            selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ
            (fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
              η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n (List.expProdTaylor 4
                (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)) -
                  List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z)
                    p.site (squareWord p)))) Y) b) 0).toMultilinearMap) ![z, w]‖ ≤
      16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) z‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) w‖ := by
  rw [complexify_iteratedFDeriv_reTraceGradient_fderiv_scaled_sum_flatCubicTerm _ W
    P b hη, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hη).le]
  have hsc := fun Y ↦ norm_ofFun_covariantGradScaling_const_mul (A := Matrix n n ℂ)
    (fun μ ↦ Pi.single μ 1) W hη (w := fun l ↦ T.srcScale l.site)
    (fun l ↦ T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
    (w' := fun k ↦ T.srcScale k.1.site ^ 2) (fun _ ↦ sq_nonneg _) Y
  rw [hsc, hsc]
  have h := T.srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le W hL hα
    hW hP hcol z w b
  have hη2 : (η * T.srcScale b.site) ^ 3 * η⁻¹ = η ^ 2 * T.srcScale b.site ^ 3 := by
    field_simp
  rw [← mul_assoc, hη2, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg η)).trans_eq ?_
  ring

/-- **The raw Wilson Hessian at mesh `η` on the layers of the tower, over the source selection**
(research note rs103 (5.9), real form; auxiliary toward CMP 102b (189), NOT the source statement):
on a truncated response tower with `L ≥ 2`, a background with `‖W_p - 1‖ L^{2 j(b')} ≤ α` at some
`b' ∈ ∂p` (`α ≥ 0`), the plaquettes `P = P_in(Ω₀)` all of whose corners lie in `Ω₀` (`hP`; CMP
102b (5), the selection of `LargeField.domainWilsonAction`) with a collar `> 2` between `Ω₀ᶜ` and
the layers `j ≥ 1` (`hcol`; at the source's `Ω₀` of a domain sequence:
`IsDomainSequence.two_lt_torusDist_of_notMem`) and a Hermitian field with physical jet norm
`‖a‖_η ≤ r`, the cubic remainder of the
`U(n)` Wilson action at mesh `η > 0`,
`N(a) = η^{d-4} ∑_{p ∈ P} re tr ((∏ exp z_p(η a) - T₃(z_p(η a))) W_p)` (the Wilson plaquette terms
minus their quadratic Taylor polynomial in the background generators), has the Hessian force bound
`ℓ_b³ ‖(η^{-d} reTraceForce (D²N(a)) u)(b)‖ ≤
(d - 1) (4 (22 + 32 α) L³ r + 32 L³ α r + 64 L³ r² e^{4r}) ‖u‖_η` at every link `b`,
`ℓ_b = η L^{j(b)}`, boundary rows of `P` included: `N` is the sum of the flat cubic, the cubic
times `W_p - 1` and the quartic remainder over `P`, whose Hessian forces are bounded by
`mul_srcScale_pow_three_mul_norm_reTraceForce_scaled_flatCubicTerm_le` and the forward lines at
`ρ = 0` of `isKernelBounded_measuredKernelOfCLM_reTraceForce_cubicTerm_mul_sub_one` and
`isKernelBounded_measuredKernelOfCLM_reTraceForce_quarticRemainder`. rs103 (5.9) has
`24 max {16, L³ (22 + 32 α)}` for the complexified flat cubic with the outer-layer domain cubic;
here, real, the outer-layer rows cost `32 (d - 1) r` in the proof
(`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_forall_norm_le`) and the interior rows
`4 (22 + 32 α) L³ r`, the maximum being the second since `L ≥ 2`. At `Ω₀ = univ` (`hcol` vacuous)
`P` is all plaquettes of the torus. -/
theorem mul_srcScale_pow_three_mul_norm_reTraceForce_scaled_cubicRemainder_le (hL : 2 ≤ T.L)
    {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    {a : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)} {r : ℝ}
    (ha : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) fun l ↦ (a
              l : Matrix n n ℂ)‖ ≤ r)
    (u : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ))
    (b : LatticeLink (ι → ZMod T.n) ι) :
    (η * T.srcScale b.site) ^ 3 * ‖((Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ •
      fderiv ℝ (fderiv ℝ fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
        η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n ((((backgroundGenerators
          (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)).map exp).prod -
            List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site
              (squareWord p))) * ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ))) a) u b :
                  selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (4 * (22 + 32 * α) * (T.L : ℝ) ^ 3 * r +
        32 * (T.L : ℝ) ^ 3 * α * r + 64 * (T.L : ℝ) ^ 3 * r ^ 2 * Real.exp (4 * r)) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) fun l ↦ (u
              l : Matrix n n ℂ)‖ := by
  have hL0 : 0 < T.L := zero_lt_two.trans_le hL
  have hℓ : ∀ l : LatticeLink (ι → ZMod T.n) ι, 0 < η * T.srcScale l.site :=
    fun l ↦ mul_pos hη (T.srcScale_pos hL0 l.site)
  have hr : 0 ≤ r := (norm_nonneg _).trans ha
  have ha' : ∀ l, ‖(a l : Matrix n n ℂ)‖ ≤ r / (η * T.srcScale l.site) := fun l ↦ by
    rw [le_div_iff₀' (hℓ l)]
    exact (weight_mul_norm_le_covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
      (w := fun l ↦ η * T.srcScale l.site) hℓ (w' := fun k ↦ η * T.srcScale k.1.site ^ 2)
      (fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) (fun l ↦ (a l : Matrix n n ℂ)) l).trans ha
  have hu' : ∀ l, (η * T.srcScale l.site) * ‖u l‖ ≤
      ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) fun l ↦ (u
              l : Matrix n n ℂ)‖ := fun l ↦
    weight_mul_norm_le_covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
      (w := fun l ↦ η * T.srcScale l.site) hℓ (w' := fun k ↦ η * T.srcScale k.1.site ^ 2)
      (fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) (fun l ↦ (u l : Matrix n n ℂ)) l
  let _ := T.pseudoMetricSpace
  have hpt : ∀ {Tm : (LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)) →L[ℝ]
      (LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ))} {c : NNReal},
      Matrix.IsKernelBounded 0 (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site) (fun b ↦ b.site)
        (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
        (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
        (fun b ↦ η * T.srcScale b.site) (fun b ↦ (η * T.srcScale b.site) ^ 3)
        (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ))
          (fun _ ↦ η ^ Fintype.card ι) Tm) c →
      (η * T.srcScale b.site) ^ 3 * ‖((Tm u b : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
        c * ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) fun l ↦ (u
              l : Matrix n n ℂ)‖ := fun {Tm c} hK ↦ by
    have h := hK.mul_norm_measuredApply_le le_rfl hℓ (norm_nonneg _) hu' b
    rwa [Matrix.measuredApply_measuredKernelOfCLM (fun _ ↦ (pow_pos hη _).ne'),
      abs_of_pos (pow_pos (hℓ b) 3)] at h
  have hadd : ∀ {f g h : (LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)) → ℝ},
      ContDiff ℝ 2 f → ContDiff ℝ 2 g → ContDiff ℝ 2 h →
      fderiv ℝ (fderiv ℝ fun Z ↦ f Z + g Z + h Z) a =
        fderiv ℝ (fderiv ℝ f) a + fderiv ℝ (fderiv ℝ g) a + fderiv ℝ (fderiv ℝ h) a :=
    fun {f g h} hf hg hh ↦ by
    have h1 : fderiv ℝ (fun Z ↦ f Z + g Z + h Z) =
        fun Z ↦ fderiv ℝ f Z + fderiv ℝ g Z + fderiv ℝ h Z := funext fun Z ↦
      ((((hf.differentiable two_ne_zero Z).hasFDerivAt).add
        (hg.differentiable two_ne_zero Z).hasFDerivAt).add
          (hh.differentiable two_ne_zero Z).hasFDerivAt).fderiv
    have d1 := fun {F : (LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)) → ℝ}
      (hF : ContDiff ℝ 2 F) ↦
        (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero a
    rw [h1]
    exact (((d1 hf).hasFDerivAt.add (d1 hg).hasFDerivAt).add (d1 hh).hasFDerivAt).fderiv
  choose M hM using fun p : LatticePlaquette (ι → ZMod T.n) ι ↦
    exists_clm_backgroundGenerators (fun μ ↦ Pi.single μ 1) W p.site (squareWord p)
  have hsm : ContDiff ℝ 2 fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
      η • Z := contDiff_const_smul η
  have hFl : ContDiff ℝ 2 fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
      η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n (List.expProdTaylor 4
        (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)) -
          List.expProdTaylor 3
          (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p))) := by
    simp only [hM]
    exact (ContDiff.sum fun p _ ↦ (reTrace n).contDiff.comp
      (((List.contDiff_expProdTaylor_clm (𝕜 := ℝ) 4 (M p)).sub
        (List.contDiff_expProdTaylor_clm (𝕜 := ℝ) 3 (M p))).comp hsm)).const_smul _
  have hCu : ContDiff ℝ 2 fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
      η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n ((List.expProdTaylor 4
        (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site
            (squareWord p))) * (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)) := by
    simp only [hM]
    exact (ContDiff.sum fun p _ ↦ (reTrace n).contDiff.comp
      ((((List.contDiff_expProdTaylor_clm (𝕜 := ℝ) 4 (M p)).sub
        (List.contDiff_expProdTaylor_clm (𝕜 := ℝ) 3 (M p))).comp hsm).mul
          contDiff_const)).const_smul _
  have hQ : ContDiff ℝ 2 fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
      η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n ((((backgroundGenerators
        (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site
            (squareWord p))) * ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ)) := by
    simp only [hM]
    exact (ContDiff.sum fun p _ ↦ (reTrace n).contDiff.comp
      (((List.contDiff_prod_exp_sub_expProdTaylor_clm (𝕜 := ℝ) 4 (M p)).comp hsm).mul
        contDiff_const)).const_smul _
  have hN : (fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
      η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n ((((backgroundGenerators
        (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site
            (squareWord p))) * ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ))) = fun Z ↦
      η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n (List.expProdTaylor 4
        (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)) -
          List.expProdTaylor 3
          (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p))) +
      η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n ((List.expProdTaylor 4
        (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site
            (squareWord p))) * (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)) +
      η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n ((((backgroundGenerators
        (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site
            (squareWord p))) * ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ)) := funext fun Z ↦ by
    simp only [← smul_add, ← Finset.sum_add_distrib, ← map_add]
    refine congrArg (fun t : ℝ ↦ η ^ ((Fintype.card ι : ℤ) - 4) • t)
      (Finset.sum_congr rfl fun p _ ↦ congrArg (reTrace n) ?_)
    noncomm_ring
  rw [hN, hadd hFl hCu hQ]
  have hsplit : ∀ B₁ B₂ B₃ : (LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)) →L[ℝ]
      (LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ,
      Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • (B₁ + B₂ + B₃)) u b =
        Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • B₁) u b +
          Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • B₂) u b +
            Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • B₃) u b := fun B₁ B₂ B₃ ↦ by
    have hB : (η ^ Fintype.card ι)⁻¹ • (B₁ + B₂ + B₃) = (η ^ Fintype.card ι)⁻¹ • B₁ +
        (η ^ Fintype.card ι)⁻¹ • B₂ + (η ^ Fintype.card ι)⁻¹ • B₃ := by
      ext w w'
      change (η ^ Fintype.card ι)⁻¹ * (B₁ w w' + B₂ w w' + B₃ w w') =
        (η ^ Fintype.card ι)⁻¹ * B₁ w w' + (η ^ Fintype.card ι)⁻¹ * B₂ w w' +
          (η ^ Fintype.card ι)⁻¹ * B₃ w w'
      ring
    rw [hB, Matrix.reTraceForce, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
    rfl
  rw [hsplit, AddSubgroup.coe_add, AddSubgroup.coe_add]
  have hF := T.mul_srcScale_pow_three_mul_norm_reTraceForce_scaled_flatCubicTerm_le W hL hη hα hW
      hP hcol a u b
  have hC := hpt (T.isKernelBounded_measuredKernelOfCLM_reTraceForce_cubicTerm_mul_sub_one W hL
    P le_rfl hη hW ha')
  have hQ' := hpt (T.isKernelBounded_measuredKernelOfCLM_reTraceForce_quarticRemainder W hL
    P le_rfl hη ha')
  rw [zero_mul, Real.exp_zero, mul_one, Real.coe_toNNReal _ (by positivity)] at hC hQ'
  have hb3 := pow_pos (hℓ b) 3
  refine (mul_le_mul_of_nonneg_left (norm_add₃_le) hb3.le).trans ?_
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add hF hC) hQ').trans ?_
  have hK : 0 ≤ 4 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
      ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _))
            fun l ↦ (u l : Matrix n n ℂ)‖ := by positivity
  have h := mul_le_mul_of_nonneg_left ha hK
  linarith only [h]

/-- **The complex Hessian row of the holomorphic quartic remainder on the layers of the tower**
(the quartic piece of research note rs103 (5.9) at complex fields, trace-dual row form; auxiliary
toward CMP 102b (189), NOT the source statement): on a truncated response tower with `L ≥ 2`,
for the holomorphic quartic remainder `S(Z) = η^{d-4} V₄(η Z)` of the `U(n)` Wilson action at
mesh `η > 0` over a plaquette set `P` (`τ = tr`, `ν` the trace norm), a background of any flux
and complex fields `Y`, `u` with physical jet norm `‖Y‖_η ≤ r` (`ℓ_l = η L^{j(l)}`),
`ℓ_b³ ‖η^{-d} D²S(Y)[u][z δ_b]‖ ≤ 64 (d - 1) L³ r² e^{4r} ‖u‖_η ‖z‖₁` at every link `b`
(`mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_single_le` at `χ = L`), uniformly in
the depth, the volume, the domains, `n` and `η`. -/
theorem mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_le
    (hL : 2 ≤ T.L) (P : Finset (LatticePlaquette (ι → ZMod T.n) ι)) {η : ℝ} (hη : 0 < η)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r)
    (u : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι)
    (z : Matrix n n ℂ) :
    (η * T.srcScale b.site) ^ 3 * ‖((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n (((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
            (squareWord p)).map (Complex.I • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                (squareWord p)).map (Complex.I • ·))) *
                  ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
                    Matrix n n ℂ)) +
          traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
            ((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
                List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z)
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Y u
        (Pi.single b z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ)‖ ≤
      64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * r ^ 2 * Real.exp (4 * r) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) u‖ *
        Matrix.traceNorm z := by
  have hℓ : ∀ l : LatticeLink (ι → ZMod T.n) ι, 0 < η * T.srcScale l.site :=
    fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
  have hw (v : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (l : LatticeLink (ι → ZMod T.n) ι) :
      η * T.srcScale l.site * ‖v l‖ ≤
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) v‖ :=
    weight_mul_norm_le_covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
      (w := fun l ↦ η * T.srcScale l.site) hℓ (w' := fun k ↦ η * T.srcScale k.1.site ^ 2)
      (fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) v l
  exact LatticeGauge.mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_single_le
    (fun μ ↦ Pi.single μ 1) W (ν := Matrix.traceNormSeminorm)
    Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (traceCLM n)
    (fun a ↦ by rw [traceCLM_apply]; exact Matrix.norm_trace_le_traceNorm a) P hη
    (ℓ := fun l ↦ η * T.srcScale l.site)
    (fun l ↦ le_mul_of_one_le_right hη.le (one_le_layerScale T.geom.one_le _))
    (χ := (T.L : ℝ)) (fun p _ _ hb hb' ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb' hb) hη.le)
    b (fun _ _ l _ ↦ (hw Y l).trans hY) (fun _ _ l _ ↦ hw u l) z

/-- **The complex Hessian row of the holomorphic curvature cubic on the layers of the tower**
(the curvature-cubic piece of research note rs103 (5.9) at complex fields, trace-dual row form;
auxiliary toward CMP 102b (189), NOT the source statement): in the setting of
`mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_le`, for the
holomorphic cubic term times the background defect at mesh `η` and a background with
`‖W_p - 1‖ L^{2 j(b')} ≤ α` at some `b' ∈ ∂p`,
`ℓ_b³ ‖η^{-d} D²S(Y)[u][z δ_b]‖ ≤ 32 (d - 1) L³ α r ‖u‖_η ‖z‖₁`
(`mul_norm_fderiv_fderiv_scaled_cubicTerm_mul_sub_one_halfSum_single_le` at `χ = L`). -/
theorem mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicTerm_mul_sub_one_halfSum_le
    (hL : 2 ≤ T.L) (P : Finset (LatticePlaquette (ι → ZMod T.n) ι)) {η : ℝ} (hη : 0 < η)
    {α : ℝ} (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r)
    (u : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι)
    (z : Matrix n n ℂ) :
    (η * T.srcScale b.site) ^ 3 * ‖((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n ((List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
            ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
              ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                (squareWord p)).map (Complex.I • ·))) *
                  (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
                    Matrix n n ℂ) - 1)) +
          traceCLM n (((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1) *
            (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z)
              p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Y u
        (Pi.single b z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ)‖ ≤
      32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * α * r *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) u‖ *
        Matrix.traceNorm z := by
  have hℓ : ∀ l : LatticeLink (ι → ZMod T.n) ι, 0 < η * T.srcScale l.site :=
    fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
  have hw (v : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (l : LatticeLink (ι → ZMod T.n) ι) :
      η * T.srcScale l.site * ‖v l‖ ≤
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) v‖ :=
    weight_mul_norm_le_covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
      (w := fun l ↦ η * T.srcScale l.site) hℓ (w' := fun k ↦ η * T.srcScale k.1.site ^ 2)
      (fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) v l
  exact LatticeGauge.mul_norm_fderiv_fderiv_scaled_cubicTerm_mul_sub_one_halfSum_single_le
    (fun μ ↦ Pi.single μ 1) W (ν := Matrix.traceNormSeminorm)
    Matrix.traceNorm_mul_le_norm_mul Matrix.traceNorm_mul_le_mul_norm (traceCLM n)
    (fun a ↦ by rw [traceCLM_apply]; exact Matrix.norm_trace_le_traceNorm a) P hη
    (ℓ := fun l ↦ η * T.srcScale l.site)
    (fun l ↦ le_mul_of_one_le_right hη.le (one_le_layerScale T.geom.one_le _))
    (χ := (T.L : ℝ)) (fun p _ _ hb hb' ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb' hb) hη.le)
    (fun p ↦ (hW p).imp fun b hb ↦ ⟨hb.1, by
      rw [mul_pow, mul_left_comm, mul_comm α]
      exact mul_le_mul_of_nonneg_left hb.2 (sq_nonneg η)⟩)
    b (fun _ _ l _ ↦ (hw Y l).trans hY) (fun _ _ l _ ↦ hw u l) z

/-- **The complex Hessian row of the holomorphic flat cubic on the layers of the tower** (the
flat-cubic piece of research note rs103 (5.9) at complex fields, trace-dual row form; auxiliary
toward CMP 102b (189), NOT the source statement): over the source selection `P = P_in(Ω₀)` with
the collar `hcol` and a background with `‖W_p - 1‖ L^{2 j(b')} ≤ α` at some `b' ∈ ∂p`, the
holomorphic flat cubic at mesh `η`,
`S(Z) = η^{d-4} ∑_{p ∈ P} ½ (tr ((T₄ - T₃)(y)) + tr ((T₄ - T₃)(y′)))`, `y`, `y′` the generators
at `η Z`, has `ℓ_b³ ‖η^{-d} D²S(Y)[u][z δ_b]‖ ≤ 16 (22 + 32 α)(d - 1) L³ ‖Y‖_η ‖u‖_η ‖z‖₁` at
all complex fields `Y`, `u`, `ℓ_b = η L^{j(b)}`: the row is `tr (H^ℂ_η(Y, u) z)`
(`smul_fderiv_fderiv_scaled_halfSum_flatCubicTerm_single_eq`), `|tr (H z)| ≤ ‖H‖ ‖z‖₁`, and
`mul_srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_scaled_flatCubicTerm_le`. -/
theorem mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_flatCubicTerm_halfSum_le
    (hL : 2 ≤ T.L) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (Y u : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι)
    (z : Matrix n n ℂ) :
    (η * T.srcScale b.site) ^ 3 * ‖((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))) +
        traceCLM n (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·))))) Y u
        (Pi.single b z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ)‖ ≤
      16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) u‖ *
        Matrix.traceNorm z := by
  rw [smul_fderiv_fderiv_scaled_halfSum_flatCubicTerm_single_eq _ W P b hη, traceCLM_apply]
  have h := T.mul_srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_scaled_flatCubicTerm_le W
    hL hη hα hW hP hcol Y u b
  have hℓ : 0 ≤ (η * T.srcScale b.site) ^ 3 :=
    pow_nonneg (mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) b.site)).le 3
  refine (mul_le_mul_of_nonneg_left ((Matrix.norm_trace_le_traceNorm _).trans
    (Matrix.traceNorm_mul_le_norm_mul _ _)) hℓ).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h ((norm_nonneg _).trans (Matrix.norm_trace_le_traceNorm z))

/-- **The complex raw Wilson Hessian row at mesh `η` on the layers of the tower, over the source
selection** (research note rs103 (5.9) at complex fields, trace-dual row form; auxiliary toward
CMP 102b (189), NOT the source statement): in the setting of
`mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_flatCubicTerm_halfSum_le`, the holomorphic
cubic remainder of the `U(n)` Wilson action at mesh `η`,
`N(Z) = η^{d-4} ∑_{p ∈ P} ½ (tr ((∏ exp y - T₃(y)) W_p) + tr (W_p⁻¹ (∏ exp y′ - T₃(y′))))`,
`y = i g_p(η Z)`, `y′ = -i g_p(η Z)^{rev}` (the holomorphic half-sums of the plaquette terms
minus their quadratic Taylor polynomial), has at every complex field `Y` of physical jet norm
`‖Y‖_η ≤ r` the row bound `ℓ_b³ ‖η^{-d} D²N(Y)[u][z δ_b]‖ ≤
(d - 1) (16 (22 + 32 α) L³ r + 32 L³ α r + 64 L³ r² e^{4r}) ‖u‖_η ‖z‖₁` at every link `b`,
`ℓ_b = η L^{j(b)}`, boundary rows of `P` included. `N` is the sum of the holomorphic quartic
remainder, curvature cubic and flat cubic
(`fderiv_fderiv_smul_sum_halfSum_cubicRemainder_eq`), bounded by
`mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_le`,
`mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicTerm_mul_sub_one_halfSum_le` and
`mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_flatCubicTerm_halfSum_le`; on Hermitian
fields the three half-sums are the real pieces (`halfSum_quarticRemainder_eq_re`,
`halfSum_cubicTerm_mul_sub_one_eq_re`, `halfSum_flatCubicTerm_eq_re`). rs103 (5.9) prints
`24 max {16, L³ (22 + 32 α)}` for the flat-cubic coefficient (a re-polarized complexification);
the multilinear complexification gives `16 (22 + 32 α) L³`. -/
theorem mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_halfSum_le
    (hL : 2 ≤ T.L) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r)
    (u : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι)
    (z : Matrix n n ℂ) :
    (η * T.srcScale b.site) ^ 3 * ‖((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n ((((((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))).map exp).prod -
          List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))) *
          ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) +
        traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
          (((((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·))).map exp).prod -
            List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)))))) Y u
        (Pi.single b z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ)‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (16 * (22 + 32 * α) * (T.L : ℝ) ^ 3 * r +
        32 * (T.L : ℝ) ^ 3 * α * r + 64 * (T.L : ℝ) ^ 3 * r ^ 2 * Real.exp (4 * r)) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) u‖ *
        Matrix.traceNorm z := by
  have hQ' := T.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_le
    W hL P hη hY u b z
  have hC' :=
    T.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicTerm_mul_sub_one_halfSum_le
      W hL P hη hW hY u b z
  have hF' := T.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_flatCubicTerm_halfSum_le
    W hL hη hα hW hP hcol Y u b z
  rw [fderiv_fderiv_smul_sum_halfSum_cubicRemainder_eq (fun μ ↦ Pi.single μ 1) W P (η : ℂ) _ Y,
    _root_.add_apply, _root_.add_apply, _root_.add_apply, _root_.add_apply, smul_add, smul_add]
  have hb3 : 0 ≤ (η * T.srcScale b.site) ^ 3 :=
    pow_nonneg (mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) b.site)).le 3
  refine (mul_le_mul_of_nonneg_left norm_add₃_le hb3).trans ?_
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add hQ' hC') hF').trans ?_
  have hK : 0 ≤ 16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
      ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) u‖ *
        Matrix.traceNorm z := by
    have := (norm_nonneg _).trans (Matrix.norm_trace_le_traceNorm z)
    positivity
  have h := mul_le_mul_of_nonneg_left hY hK
  linarith only [h]

/-- **The complex force of the raw Wilson Hessian at mesh `η` on the layers of the tower**
(research note rs103 (5.9) at complex fields, force-valued; auxiliary toward CMP 102b (189), NOT
the source statement): in the setting of
`mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_halfSum_le`, the complex
trace-dual force `F(Y) = traceForce (η^{-d} D²N(Y))` of the holomorphic cubic remainder `N` (the
complex form of `Matrix.reTraceForce`) obeys
`ℓ_b³ ‖(F(Y) u)(b)‖ ≤ (d - 1) (16 (22 + 32 α) L³ r + 32 L³ α r + 64 L³ r² e^{4r}) ‖u‖_η` at every
complex field `Y` with `‖Y‖_η ≤ r`, complex direction `u` and link `b`
(`norm_traceForce_apply_le`): the complex row of the real
`mul_srcScale_pow_three_mul_norm_reTraceForce_scaled_cubicRemainder_le` (flat-cubic coefficient
`16` for `4`). -/
theorem mul_srcScale_pow_three_mul_norm_traceForce_scaled_cubicRemainder_halfSum_le
    (hL : 2 ≤ T.L) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r)
    (u : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι) :
    (η * T.srcScale b.site) ^ 3 * ‖traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n ((((((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))).map exp).prod -
          List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))) *
          ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) +
        traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
          (((((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·))).map exp).prod -
            List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)))))) Y) u b‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (16 * (22 + 32 * α) * (T.L : ℝ) ^ 3 * r +
        32 * (T.L : ℝ) ^ 3 * α * r + 64 * (T.L : ℝ) ^ 3 * r ^ 2 * Real.exp (4 * r)) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) u‖  := by
  have hℓ : 0 < (η * T.srcScale b.site) ^ 3 :=
    pow_pos (mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) b.site)) 3
  have hr : 0 ≤ r := (norm_nonneg _).trans hY
  rw [mul_comm, ← le_div_iff₀ hℓ]
  refine norm_traceForce_apply_le (by positivity) fun z ↦ ?_
  have h := T.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_halfSum_le W hL
    hη hα hW hP hcol hY u b z
  simp only [FunLike.coe_smul, Pi.smul_apply]
  rw [div_mul_eq_mul_div, le_div_iff₀ hℓ, mul_comm]
  exact h

/-- **The complex raw Wilson Hessian row with supported-input decay** (research note rs103 (5.9)
with the localized input of §5.3, the form (6.8) at `a₀ = 2`; auxiliary toward CMP 102b (189),
NOT the source statement): in the setting of
`mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_halfSum_le`, if `u` vanishes
off a set `S` of links whose base sites are at hierarchy distance at least `D` from that of `b`,
then at every rate `ρ ≥ 0`, `ℓ_b³ ‖η^{-d} D²N(Y)[u][z δ_b]‖ ≤ (d - 1) (16 (22 + 32 α) L³ r +
32 L³ α r + 64 L³ r² e^{4r}) ‖u‖_η ‖z‖₁ e^{2ρ} e^{-ρ D}`: the row reads `u` only on the links of
the plaquettes through `b` (`fderiv_fderiv_smul_sum_covPathGens_single_eq_zero`), whose base
sites are within hierarchy distance `2` of that of `b`
(`dist_site_le_two_of_mem_pathLinks_squareWord`). -/
theorem mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_halfSum_le_exp
    (hL : 2 ≤ T.L) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r)
    (u : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι)
    (z : Matrix n n ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) {S : Set (LatticeLink (ι → ZMod T.n) ι)}
    (hS : ∀ l ∉ S, u l = 0) {D : ℝ} (hD : ∀ l ∈ S, D ≤ T.dist b.site l.site) :
    (η * T.srcScale b.site) ^ 3 * ‖((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n ((((((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))).map exp).prod -
          List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))) *
          ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) +
        traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
          (((((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·))).map exp).prod -
            List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)))))) Y u
        (Pi.single b z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ)‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (16 * (22 + 32 * α) * (T.L : ℝ) ^ 3 * r +
        32 * (T.L : ℝ) ^ 3 * α * r + 64 * (T.L : ℝ) ^ 3 * r ^ 2 * Real.exp (4 * r)) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) u‖ *
        Matrix.traceNorm z * (Real.exp (ρ * 2) * Real.exp (-(ρ * D))) := by
  have hrow := T.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_halfSum_le W
    hL hη hα hW hP hcol hY u b z
  have hR0 := (mul_nonneg (pow_nonneg (mul_pos hη
    (T.srcScale_pos (zero_lt_two.trans_le hL) b.site)).le 3) (norm_nonneg _)).trans hrow
  by_cases h : ∃ p : LatticePlaquette (ι → ZMod T.n) ι,
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) ∧
        ∃ l ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p), l ∈ S
  · obtain ⟨p, hb, l, hl, hlS⟩ := h
    have hD2 : D ≤ 2 :=
      (hD l hlS).trans (T.dist_site_le_two_of_mem_pathLinks_squareWord p hb hl)
    have h1 : 1 ≤ Real.exp (ρ * 2) * Real.exp (-(ρ * D)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h2 := mul_nonneg hρ (sub_nonneg.2 hD2)
      rw [mul_sub] at h2
      linarith only [h2]
    exact hrow.trans (le_mul_of_one_le_right hR0 h1)
  · have h0 := fderiv_fderiv_smul_sum_covPathGens_single_eq_zero (fun μ ↦ Pi.single μ 1) W P
      (g := fun p L ↦ (2 : ℂ)⁻¹ *
          (traceCLM n ((((L.map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 3 (L.map (Complex.I • ·))) *
              ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ)) +
          traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
              (((L.reverse.map ((-Complex.I) • ·)).map exp).prod -
                List.expProdTaylor 3 (L.reverse.map ((-Complex.I) • ·))))))
      (η : ℂ) ((η : ℂ) ^ ((Fintype.card ι : ℤ) - 4)) ?_ Y u b z
      fun p _ hb l hl ↦ hS l fun hlS ↦ h ⟨p, hb, l, hl, hlS⟩
    · beta_reduce at h0
      rw [h0, smul_zero, norm_zero, mul_zero]
      exact mul_nonneg hR0 (by positivity)
    · refine ContDiff.const_smul _ (ContDiff.sum fun p _ ↦
        contDiff_const.mul (ContDiff.add ?_ ?_))
      · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul (fun μ ↦ Pi.single μ 1) W p.site
          (squareWord p) Complex.I).1
        simp only [hM]
        exact ((traceCLM n).contDiff.comp ((List.contDiff_prod_exp_sub_expProdTaylor_clm 3
          M).mul contDiff_const)).comp (contDiff_const_smul _)
      · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul (fun μ ↦ Pi.single μ 1) W p.site
          (squareWord p) (-Complex.I)).2
        simp only [hM]
        exact ((traceCLM n).contDiff.comp (contDiff_const.mul
          (List.contDiff_prod_exp_sub_expProdTaylor_clm 3 M))).comp (contDiff_const_smul _)

/-- **The complex raw Wilson Hessian force with supported-input decay** (the force form of
`mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_halfSum_le_exp`; auxiliary
toward CMP 102b (189), NOT the source statement): if `u` vanishes off `S` and the base sites of `S`
are at hierarchy distance at least `D` from that of `b`, then at every rate `ρ ≥ 0`
`ℓ_b³ ‖(traceForce (η^{-d} D²N(Y)) u)(b)‖ ≤ (d - 1) (16 (22 + 32 α) L³ r + 32 L³ α r +
64 L³ r² e^{4r}) ‖u‖_η e^{2ρ} e^{-ρ D}` (`norm_traceForce_apply_le`). -/
theorem mul_srcScale_pow_three_mul_norm_traceForce_scaled_cubicRemainder_halfSum_le_exp
    (hL : 2 ≤ T.L) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r)
    (u : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) (b : LatticeLink (ι → ZMod T.n) ι)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {S : Set (LatticeLink (ι → ZMod T.n) ι)} (hS : ∀ l ∉ S, u l = 0) {D : ℝ}
    (hD : ∀ l ∈ S, D ≤ T.dist b.site l.site) :
    (η * T.srcScale b.site) ^ 3 * ‖traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n ((((((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))).map exp).prod -
          List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·))) *
          ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) +
        traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
          (((((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·))).map exp).prod -
            List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)))))) Y) u b‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (16 * (22 + 32 * α) * (T.L : ℝ) ^ 3 * r +
        32 * (T.L : ℝ) ^ 3 * α * r + 64 * (T.L : ℝ) ^ 3 * r ^ 2 * Real.exp (4 * r)) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * T.srcScale l.site)
          (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
          (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) u‖ *
        (Real.exp (ρ * 2) * Real.exp (-(ρ * D))) := by
  have hℓ : 0 < (η * T.srcScale b.site) ^ 3 :=
    pow_pos (mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) b.site)) 3
  have hr : 0 ≤ r := (norm_nonneg _).trans hY
  rw [mul_comm, ← le_div_iff₀ hℓ]
  refine norm_traceForce_apply_le (by positivity) fun z ↦ ?_
  have h := T.mul_srcScale_pow_three_mul_norm_fderiv_fderiv_scaled_cubicRemainder_halfSum_le_exp W
    hL hη hα hW hP hcol hY u b z hρ hS hD
  simp only [FunLike.coe_smul, Pi.smul_apply]
  rw [div_mul_eq_mul_div, le_div_iff₀ hℓ, mul_comm]
  exact h.trans_eq (by ring)

end Kernel

end TruncatedResponseTower

/-! ### The source collar of a domain sequence -/

section SourceCollar

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The source collar** (T. Bałaban, CMP 99 (1985), 75, (1.4) at `j = 0`:
`η⁻¹ dist(Ω₀ᶜ, Ω₁) > R M₁`; research note rs103 §5.4: `R M₁ ℓ₀ > 2 η`, `ℓ₀ = η`): for a domain
sequence with separation `ϱ = R M₁ ≥ 2` (in units of the finest mesh), every site outside the
source's `Ω₀ = Ω 0` is at torus distance `> 2` from every site of layer `j ≥ 1`. This is the
collar hypothesis `hcol` of `TruncatedResponseTower.forall_mem_or_layer_eq_zero` and of the tower
Hessian bounds at the tower of the sequence (`IsDomainSequence.toTruncatedResponseTower`: its
domains, depth and torus are those of the sequence) with `Ω₀ = Ω 0`, at every depth `k`. -/
theorem IsDomainSequence.two_lt_torusDist_of_notMem (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hϱ : 2 ≤ ϱ) :
    ∀ x ∉ (Ω 0 : Set (ι → ZMod (towerSize L N k))), ∀ y, layer k Ω y ≠ 0 →
      2 < torusDist x y := by
  intro x hx y hy
  have hk := layer_le k Ω y
  have hy1 : y ∈ Ω 1 := mem_of_le_layer (fun j _ hj ↦ hΩ.antitone j hj) le_rfl (by omega)
  have h := hΩ.separated 0 (by omega) x hx y hy1
  have hd : (((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y : ℕ) : ℝ) ≤ torusNatDist x y := by
    exact_mod_cast dist_le_torusNatDist x y
  rw [pow_zero, mul_one] at h
  rw [torusDist_eq_torusNatDist]
  linarith only [h, hd, hϱ]

/-- **The source selection at the source collar**: on the tower of a domain sequence with
`ϱ = R M₁ ≥ 2`, for the plaquettes `P = P_in(Ω₀)` all of whose corners lie in the source's
`Ω₀ = Ω 0` (CMP 102b (5)), every link is an interior row (all its plaquettes selected) or lies in
the outer layer `j = 0` (`TruncatedResponseTower.forall_mem_or_layer_eq_zero` with `hcol` from
`IsDomainSequence.two_lt_torusDist_of_notMem`). -/
theorem IsDomainSequence.forall_mem_or_layer_eq_zero (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hϱ : 2 ≤ ϱ) {P : Finset (LatticePlaquette (ι → ZMod (towerSize L N k)) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N k))))
    (b : LatticeLink (ι → ZMod (towerSize L N k)) ι) :
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) → p ∈ P) ∨
      layer k Ω b.site = 0 :=
  (hΩ.toTruncatedResponseTower (by linarith only [hϱ])).forall_mem_or_layer_eq_zero hP
    (hΩ.two_lt_torusDist_of_notMem hϱ) b

/-- **Bałaban's maximal domain sequences have the source collar** at every `R ≥ 2`, `M₁ ≥ 1`
(CMP 109 (1987), condition (iv), `Ω₀ = X`; CMP 99 (1985), 75, (1.4), `ϱ = R M₁`, with `R` a
power `L^m`, `m ≥ 1`, of `L ≥ 2`): for `X` a union of cubes of side `M`, every site outside `X` is
at torus distance `> 2` from every site of layer `j ≥ 1` of `maximalDomains L N M (R M₁) X`. -/
theorem two_lt_torusDist_of_notMem_maximalDomains {R M₁ : ℕ} (hR : 2 ≤ R) (hM₁ : 1 ≤ M₁)
    {X : Finset (ι → ZMod (towerSize L N k))}
    (hX : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ 0) = (y μ).val / (M * L ^ 0)) → x ∈ X → y ∈ X) :
    ∀ x ∉ (X : Set (ι → ZMod (towerSize L N k))), ∀ y,
      layer k (maximalDomains L N M ((R * M₁ : ℕ) : ℝ) X) y ≠ 0 → 2 < torusDist x y := by
  have h2 : (2 : ℝ) ≤ ((R * M₁ : ℕ) : ℝ) := by
    exact_mod_cast hR.trans (Nat.le_mul_of_pos_right R hM₁)
  exact (isDomainSequence_maximalDomains (Nat.cast_nonneg _) hX).two_lt_torusDist_of_notMem h2

end SourceCollar

end LatticeGauge

/-- info: 'LatticeGauge.torusDist_le_one_of_mem_pathLinks_squareWord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_le_one_of_mem_pathLinks_squareWord

/-- info: 'LatticeGauge.torusDist_link_site_le_one_of_mem_pathLinks_squareWord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_link_site_le_one_of_mem_pathLinks_squareWord

/-- info: 'LatticeGauge.torusDist_link_site_le_two_of_mem_pathLinks_squareWord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_link_site_le_two_of_mem_pathLinks_squareWord
