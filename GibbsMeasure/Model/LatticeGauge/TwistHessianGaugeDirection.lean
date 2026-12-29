/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurrentGradient
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianCurvature
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.CurrentInsertion
public import GibbsMeasure.Model.LatticeGauge.BasicEstimate
public import GibbsMeasure.Mathlib.Analysis.Calculus.Gradient.Hessian

/-!
# The Hessian of the plaquette action at a gauge direction

T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.117), pp. 418–419. The source's operators are on the
`1`-forms of a domain with Dirichlet conditions on its complement (p. 417); here the plaquette
action `S(Z) = ∑_{p ∈ P} τ (1 - U_p (exp (i Z) W))` of a trace over a finite set of plaquettes of
a finite lattice, at any unitary background `W`, in the twist chart (`twistField`).

* `trace_expProdDeriv₂_telescope_sub`: the polarised second-order term of a word of four letters
  whose increments telescope, `y_j ± (d_{j-1} - d_j)` with `d₄ P = P d₀`: inside a trace it is
  `4 τ (i ∑_j (i/2) [d_{j-1} + d_j, y_j] P)`.
* `isSelfAdjoint_gaugeChartCross`: the cross term `c⁽¹⁾(Y, ω)` of (3.116) is self-adjoint for
  self-adjoint `Y` and `ω`.
* `fderiv_fderiv_plaquetteAction_gaugeDirection_apply`: **the linear half of (3.117)**, at every
  background (no criticality): `S″(0)(D(W) ω, Y) = -S′(0)(c⁽¹⁾(Y, ω))`. Here
  `D(W) ω = ω(b₋) - R_b ω(b₊)` (`gaugeDirection`) is minus the source's `Dλ` (p. 418).
* `fderiv_fderiv_plaquetteAction_gaugeDirection_apply_eq_sum_currentLinkInsertion`: over all
  plaquettes, with the current `J` of the action, `S″(0)(D(W) ω, Y) = -ξ³ ∑_l τ (Y(l) 𝔨_J(ω)(l))`
  (`currentLinkInsertion`): the Hessian at a gauge direction is minus the link insertion of `J`.

At a critical background the right sides vanish, as in
`fderiv_fderiv_plaquetteAction_gaugeDirection_eq_zero`.
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-- **The polarised second-order term of a word with telescoping increments** (the algebra of
T. Bałaban, CMP 99 (1985), 389, (3.117), p. 419): for a trace `τ`, the letters
`y_j ± (d_{j-1} - d_j)` and `d₄ P = P d₀`,
`τ (f″[y + b] P) - τ (f″[y - b] P) = 4 τ ((i ∑_j (i/2) [d_{j-1} + d_j, y_j]) P)`, with
`f″ = List.expProdDeriv₂`. -/
theorem trace_expProdDeriv₂_telescope_sub (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (y₁ y₂ y₃ y₄ d₀ d₁ d₂ d₃ d₄ P : A) (hP : d₄ * P = P * d₀) :
    τ (List.expProdDeriv₂ [y₁ + (d₀ - d₁), y₂ + (d₁ - d₂), y₃ + (d₂ - d₃), y₄ + (d₃ - d₄)] *
        P) -
      τ (List.expProdDeriv₂ [y₁ - (d₀ - d₁), y₂ - (d₁ - d₂), y₃ - (d₂ - d₃), y₄ - (d₃ - d₄)] *
        P) =
      4 * τ ((I • [(I / 2) • ⁅d₀ + d₁, y₁⁆, (I / 2) • ⁅d₁ + d₂, y₂⁆, (I / 2) • ⁅d₂ + d₃, y₃⁆,
        (I / 2) • ⁅d₃ + d₄, y₄⁆].sum) * P) := by
  set T := d₀ * (y₁ + y₂ + y₃ + y₄) - (y₁ + y₂ + y₃ + y₄) * d₄ with hT
  have key : List.expProdDeriv₂ [y₁ + (d₀ - d₁), y₂ + (d₁ - d₂), y₃ + (d₂ - d₃),
        y₄ + (d₃ - d₄)] -
      List.expProdDeriv₂ [y₁ - (d₀ - d₁), y₂ - (d₁ - d₂), y₃ - (d₂ - d₃), y₄ - (d₃ - d₄)] =
      -(⁅d₀ + d₁, y₁⁆ + ⁅d₁ + d₂, y₂⁆ + ⁅d₂ + d₃, y₃⁆ + ⁅d₃ + d₄, y₄⁆ +
        (⁅d₀ + d₁, y₁⁆ + ⁅d₁ + d₂, y₂⁆ + ⁅d₂ + d₃, y₃⁆ + ⁅d₃ + d₄, y₄⁆)) +
        (T + T + T + T) := by
    simp only [List.expProdDeriv₂, List.sum_cons, List.sum_nil, Ring.lie_def, hT]
    noncomm_ring
  have hTP : τ (T * P) = 0 := by
    rw [hT, sub_mul, mul_assoc (y₁ + y₂ + y₃ + y₄) d₄ P, hP, mul_assoc d₀,
      ← mul_assoc (y₁ + y₂ + y₃ + y₄) P d₀, map_sub, hτ d₀, sub_self]
  have hc : I * (I / 2) = ((-(2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [mul_div_assoc', I_mul_I, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  rw [← map_sub, ← sub_mul, key]
  simp only [List.sum_cons, List.sum_nil, add_zero, smul_add, smul_smul, hc, Complex.coe_smul,
    add_mul, neg_mul, smul_mul_assoc, map_add, map_neg, map_smul, smul_eq_mul, hTP]
  ring

section Chart

variable [AddCommGroup X] (e : ι → X)

/-- **The cross term of the gauge chart is self-adjoint** for self-adjoint fields (T. Bałaban,
CMP 99 (1985), 389, (3.116), p. 418): `c⁽¹⁾(Y, ω)(b) = (i/2) [ω(b₋) + R_b ω(b₊), Y(b)]`. -/
theorem isSelfAdjoint_gaugeChartCross (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (ω : X → selfAdjoint A) (l : LatticeLink X ι) :
    IsSelfAdjoint (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l) := by
  have hc : IsSelfAdjoint ((ω l.site : A) + (W l : A) * (ω (l.target e) : A) * star (W l : A)) :=
    (ω l.site).2.add ((ω _).2.conjugate _)
  have hy : IsSelfAdjoint (Y l : A) := (Y l).2
  have hI : star (I / 2 : ℂ) = -(I / 2) := by
    rw [star_div₀, show star I = -I from Complex.conj_I, star_ofNat, neg_div]
  change star ((I / 2) • ⁅(ω l.site : A) + (W l : A) * (ω (l.target e) : A) * star (W l : A),
    (Y l : A)⁆) = (I / 2) • ⁅(ω l.site : A) + (W l : A) * (ω (l.target e) : A) *
      star (W l : A), (Y l : A)⁆
  rw [star_smul, hI, Ring.lie_def, star_sub, star_mul, star_mul, hc.star_eq, hy.star_eq,
    neg_smul, ← smul_neg, neg_sub]

end Chart

section Action

variable [Fintype X] [Fintype ι] [AddCommGroup X] [LinearOrder ι] (e : ι → X)

omit [Fintype X] [Fintype ι] in
/-- **The Hessian of the plaquette action at a gauge direction** (the linear half of T. Bałaban,
CMP 99 (1985), 389, (3.117), p. 419; the source's operator is on a domain with Dirichlet
conditions, p. 417, here any finite set `P` of plaquettes of a finite lattice): for a trace `τ`,
every background `W`, gauge function `ω` and field `Y`,
`S″(0)(D(W) ω, Y) = -S′(0)(c⁽¹⁾(Y, ω))`, `S(Z) = ∑_{p ∈ P} τ (1 - U_p (exp (i Z) W))`, with
`c⁽¹⁾(Y, ω)(b) = (i/2) [ω(b₋) + R_b ω(b₊), Y(b)]` the cross term of (3.116) (`gaugeChartCross`).
No criticality is assumed. `D(W) ω = ω(b₋) - R_b ω(b₊)` (`gaugeDirection`) is minus the source's
`Dλ` (p. 418). -/
theorem fderiv_fderiv_plaquetteAction_gaugeDirection_apply [Finite X] [Finite ι] (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (W : LatticeLink X ι → unitary A) (ω : X → selfAdjoint A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    fderiv ℝ (fderiv ℝ fun Z ↦ plaquetteAction e τ P (twistField W Z)) 0
        (gaugeDirection e W ω) Y =
      -fderiv ℝ (fun Z ↦ plaquetteAction e τ P (twistField W Z)) 0
        (fun l ↦ selfAdjointPart ℝ
          (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l)) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite ι
  obtain ⟨K, hK⟩ : ∃ K : LatticeLink X ι → selfAdjoint A, K = fun l ↦ selfAdjointPart ℝ
      (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l) := ⟨_, rfl⟩
  rw [← hK]
  have hKc (l : LatticeLink X ι) : (K l : A) =
      (I / 2) • ⁅(ω l.site : A) + unitaryConj (W l) (ω (l.target e) : A), (Y l : A)⁆ := by
    rw [hK]
    change (selfAdjointPart ℝ (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l) :
      A) = _
    rw [(isSelfAdjoint_gaugeChartCross e W Y ω l).coe_selfAdjointPart_apply ℝ, gaugeChartCross,
      unitaryConj_apply]
  have hF : AnalyticAt ℝ (fun Z : LatticeLink X ι → selfAdjoint A ↦
      plaquetteAction e τ P (twistField W Z)) 0 :=
    analyticAt_plaquetteAction_twistField e τ P W 0
  have hsymm := hF.contDiffAt.isSymmSndFDerivAt_of_omega
  have hq (V : LatticeLink X ι → selfAdjoint A) :
      fderiv ℝ (fderiv ℝ fun Z ↦ plaquetteAction e τ P (twistField W Z)) 0 V V =
        backgroundHessian e W τ P V := by
    rw [← deriv_deriv_comp_add_smul hF.contDiffAt V, backgroundHessian]
    simp only [zero_add]
  have hpol : backgroundHessian e W τ P (Y + gaugeDirection e W ω) -
      backgroundHessian e W τ P (Y - gaugeDirection e W ω) =
      4 * fderiv ℝ (fderiv ℝ fun Z ↦ plaquetteAction e τ P (twistField W Z)) 0
        (gaugeDirection e W ω) Y := by
    rw [← hq, ← hq]
    simp only [map_add, map_sub, add_apply, sub_apply]
    rw [hsymm Y (gaugeDirection e W ω)]
    ring
  have hL : fderiv ℝ (fun Z ↦ plaquetteAction e τ P (twistField W Z)) 0 K =
      -∑ p ∈ P, τ ((I • pathHolonomyDeriv W e K p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e W p : unitary A) : A)) := by
    have hline : HasDerivAt (fun t : ℝ ↦ t • K) K 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const K
    exact (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
      (by simp)).unique (hasDerivAt_plaquetteAction_twistField e τ P W K)
  have hplaq (p : LatticePlaquette X ι) :
      -τ (List.expProdDeriv₂ (backgroundGenerators e W (Y + gaugeDirection e W ω) p.site
          (squareWord p)) * ((plaquetteHolonomy e W p : unitary A) : A)) -
        -τ (List.expProdDeriv₂ (backgroundGenerators e W (Y - gaugeDirection e W ω) p.site
          (squareWord p)) * ((plaquetteHolonomy e W p : unitary A) : A)) =
        4 * τ ((I • pathHolonomyDeriv W e K p.site (plaquetteWord p)) *
          ((plaquetteHolonomy e W p : unitary A) : A)) := by
    obtain ⟨y₁, hy₁⟩ : ∃ z : A, z = (Y ⟨p.site, p.dir1⟩ : A) := ⟨_, rfl⟩
    obtain ⟨y₂, hy₂⟩ : ∃ z : A,
        z = unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩ : A) := ⟨_, rfl⟩
    obtain ⟨y₃, hy₃⟩ : ∃ z : A, z = unitaryConj (plaquetteHolonomy e W p)
        (-unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩ : A)) := ⟨_, rfl⟩
    obtain ⟨y₄, hy₄⟩ : ∃ z : A,
        z = unitaryConj (plaquetteHolonomy e W p) (-(Y ⟨p.site, p.dir2⟩ : A)) := ⟨_, rfl⟩
    obtain ⟨d₀, hd₀⟩ : ∃ z : A, z = (ω p.site : A) := ⟨_, rfl⟩
    obtain ⟨d₁, hd₁⟩ : ∃ z : A,
        z = unitaryConj (W ⟨p.site, p.dir1⟩) (ω (p.site + e p.dir1) : A) := ⟨_, rfl⟩
    obtain ⟨d₂, hd₂⟩ : ∃ z : A, z = unitaryConj (W ⟨p.site, p.dir1⟩)
        (unitaryConj (W ⟨p.site + e p.dir1, p.dir2⟩) (ω (p.site + e p.dir1 + e p.dir2) : A)) :=
      ⟨_, rfl⟩
    obtain ⟨d₃, hd₃⟩ : ∃ z : A, z = unitaryConj (plaquetteHolonomy e W p)
        (unitaryConj (W ⟨p.site, p.dir2⟩) (ω (p.site + e p.dir2) : A)) := ⟨_, rfl⟩
    obtain ⟨d₄, hd₄⟩ : ∃ z : A, z = unitaryConj (plaquetteHolonomy e W p) (ω p.site : A) :=
      ⟨_, rfl⟩
    have hs : p.site + e p.dir2 + e p.dir1 = p.site + e p.dir1 + e p.dir2 :=
      add_right_comm _ _ _
    have hgrp : plaquetteHolonomy e W p * W ⟨p.site, p.dir2⟩ * W ⟨p.site + e p.dir2, p.dir1⟩ =
        W ⟨p.site, p.dir1⟩ * W ⟨p.site + e p.dir1, p.dir2⟩ := by
      simp only [plaquetteHolonomy, squareHolonomy]
      group
    have hQ (a : A) : unitaryConj (plaquetteHolonomy e W p) (unitaryConj (W ⟨p.site, p.dir2⟩)
        (unitaryConj (W ⟨p.site + e p.dir2, p.dir1⟩) a)) =
        unitaryConj (W ⟨p.site, p.dir1⟩) (unitaryConj (W ⟨p.site + e p.dir1, p.dir2⟩) a) := by
      rw [← unitaryConj_mul_apply, ← unitaryConj_mul_apply, ← unitaryConj_mul_apply, hgrp]
    have hP : d₄ * ((plaquetteHolonomy e W p : unitary A) : A) =
        ((plaquetteHolonomy e W p : unitary A) : A) * d₀ := by
      rw [hd₄, hd₀, unitaryConj_apply, mul_assoc,
        Unitary.star_mul_self_of_mem (plaquetteHolonomy e W p).2, mul_one]
    have hgp : backgroundGenerators e W (Y + gaugeDirection e W ω) p.site (squareWord p) =
        [y₁ + (d₀ - d₁), y₂ + (d₁ - d₂), y₃ + (d₂ - d₃), y₄ + (d₃ - d₄)].map (I • ·) := by
      rw [backgroundGenerators_squareWord_eq]
      congr 1
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [hy₁, hy₂, hy₃, hy₄, hd₀, hd₁, hd₂, hd₃, hd₄, Pi.add_apply,
          AddSubgroup.coe_add, coe_gaugeDirection_apply, LatticeLink.target_mk,
          ← unitaryConj_apply, hs, map_add, map_sub, map_neg, hQ] <;>
        abel
    have hgm : backgroundGenerators e W (Y - gaugeDirection e W ω) p.site (squareWord p) =
        [y₁ - (d₀ - d₁), y₂ - (d₁ - d₂), y₃ - (d₂ - d₃), y₄ - (d₃ - d₄)].map (I • ·) := by
      rw [backgroundGenerators_squareWord_eq]
      congr 1
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [hy₁, hy₂, hy₃, hy₄, hd₀, hd₁, hd₂, hd₃, hd₄, Pi.sub_apply,
          AddSubgroup.coe_sub, coe_gaugeDirection_apply, LatticeLink.target_mk,
          ← unitaryConj_apply, hs, map_sub, map_neg, hQ] <;>
        abel
    have hgK : backgroundGenerators e W K p.site (plaquetteWord p) =
        [(I / 2) • ⁅d₀ + d₁, y₁⁆, (I / 2) • ⁅d₁ + d₂, y₂⁆, (I / 2) • ⁅d₂ + d₃, y₃⁆,
          (I / 2) • ⁅d₃ + d₄, y₄⁆].map (I • ·) := by
      rw [show plaquetteWord p = squareWord p from rfl, backgroundGenerators_squareWord_eq]
      congr 1
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [hy₁, hy₂, hy₃, hy₄, hd₀, hd₁, hd₂, hd₃, hd₄, hKc, LatticeLink.target_mk, hs,
          Ring.lie_def, map_add, map_sub, map_neg, unitaryConj_smul_complex, unitaryConj_mul, hQ,
          add_mul, mul_add, mul_neg, neg_mul, smul_add, smul_sub, smul_neg] <;>
        abel
    rw [hgp, hgm, pathHolonomyDeriv_eq_sum e hgK, expProdDeriv₂_map_I_smul,
      expProdDeriv₂_map_I_smul, neg_mul, neg_mul, map_neg τ, map_neg τ, neg_neg, neg_neg]
    exact trace_expProdDeriv₂_telescope_sub τ hτ y₁ y₂ y₃ y₄ d₀ d₁ d₂ d₃ d₄ _ hP
  have hsum : backgroundHessian e W τ P (Y + gaugeDirection e W ω) -
      backgroundHessian e W τ P (Y - gaugeDirection e W ω) =
      4 * ∑ p ∈ P, τ ((I • pathHolonomyDeriv W e K p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e W p : unitary A) : A)) := by
    rw [backgroundHessian_eq, backgroundHessian_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ hplaq p
  rw [hL]
  linarith [hpol, hsum]

/-- **The Hessian at a gauge direction is minus the link insertion of the current** (T. Bałaban,
CMP 99 (1985), 389, (3.117), p. 419; the source's operator is on a domain with Dirichlet
conditions, p. 417, here all plaquettes of a finite lattice): for a trace `τ` with
`τ (a⋆) = τ a`, `ξ ≠ 0` and a projection `proj` that the cross term `c⁽¹⁾(Y, ω)` does not see
(`proj = id` for `U(n)`), `S″(0)(D(W) ω, Y) = -ξ³ ∑_l τ (Y(l) 𝔨_J(ω)(l))`, with
`J = current e proj ξ W` and `𝔨_J(ω)(b) = (i/2) [J(b), ω(b₋) + R_b ω(b₊)]`
(`currentLinkInsertion`). -/
theorem fderiv_fderiv_plaquetteAction_gaugeDirection_apply_eq_sum_currentLinkInsertion
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
    (proj : A →L[ℂ] A) {ξ : ℝ} (hξ : ξ ≠ 0) (W : LatticeLink X ι → unitary A)
    (ω : X → selfAdjoint A) (Y : LatticeLink X ι → selfAdjoint A)
    (hproj : ∀ l z, τ (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l * proj z) =
      τ (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l * z)) :
    fderiv ℝ (fderiv ℝ fun Z ↦ plaquetteAction e τ univ (twistField W Z)) 0
        (gaugeDirection e W ω) Y =
      -(ξ ^ 3 * ∑ l, τ ((Y l : A) *
        currentLinkInsertion e W (current e proj ξ W) (fun x ↦ (ω x : A)) l)) := by
  rw [fderiv_fderiv_plaquetteAction_gaugeDirection_apply e τ hτ univ W ω Y]
  obtain ⟨K, hK⟩ : ∃ K : LatticeLink X ι → selfAdjoint A, K = fun l ↦ selfAdjointPart ℝ
      (gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l) := ⟨_, rfl⟩
  rw [← hK]
  have hKc (l : LatticeLink X ι) :
      (K l : A) = gaugeChartCross e W (fun l ↦ (Y l : A)) (fun x ↦ (ω x : A)) l := by
    rw [hK]
    exact (isSelfAdjoint_gaugeChartCross e W Y ω l).coe_selfAdjointPart_apply ℝ
  have hF := (analyticAt_plaquetteAction_twistField e τ univ W 0).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ t • K) K 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const K
  have h₁ := (hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique
    (hasDerivAt_plaquetteAction_twistField_current e τ hτ hτs proj hξ W K
      fun l z ↦ by rw [hKc]; exact hproj l z)
  have h₂ : ∑ l, τ ((K l : A) * current e proj ξ W l) = ∑ l, τ ((Y l : A) *
      currentLinkInsertion e W (current e proj ξ W) (fun x ↦ (ω x : A)) l) := by
    simp only [hKc]
    exact sum_trace_gaugeChartCross_mul τ hτ e W (current e proj ξ W) _ _
  rw [h₁, h₂]

end Action

end LatticeGauge
