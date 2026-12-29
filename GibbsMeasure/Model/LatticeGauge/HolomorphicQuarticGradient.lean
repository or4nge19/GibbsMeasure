/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicRemainderHessian

/-!
# The first derivative of the holomorphic quartic Wilson remainder on complex fields

T. Bałaban, CMP 102 (1985) 277, (90) (D.md:107–113, journal p. 291): "The derivative
`((∂/∂A(b))V₀′)(A, ∂p)` satisfies a bound similar to the bound (40) for the function
`V₀′(A, ∂p)`, but with the power of `|A|` lower by 1, and with a different absolute constant" —
here for the part of degree `≥ 4` of the holomorphic plaquette terms at COMPLEX fields (the print
takes `A′` with values in the complexified Lie algebra, Proposition 4). For a complex field `Z`,
a unitary background `W` (any flux) and
`V₄(Z) = ∑_{p ∈ P} ½ (τ (R₄(y_p) W_p) + τ (W_p⁻¹ R₄(y′_p)))`, `y = i g`, `y′ = -i g^{rev}`, `g`
the covariant generators of `Z` on `∂p` (`covPathGens`), `R₄ = ∏ exp - T₄`
(`trace_plaquetteHolonomy_expField_smul_add_inv_eq` splits the holomorphic plaquette term so):

* `norm_deriv_quarticRemainder_halfSum_le`: along every real line `Z + t h`,
  `‖d/dt V₄(Z + t h)|₀‖ ≤ ‖τ‖ ∑_p |h|(∂p) |Z|(∂p)³ e^{|Z|(∂p)} / 6`,
  `|Z|(∂p) = ∑_{l ∈ ∂p} ‖Z l‖`;
* `norm_deriv_quarticRemainder_halfSum_single_le_of_stencil`: at one link `b`, on a finite
  lattice, if `‖Z(l)‖ ≤ u` on the links of the plaquettes of `P` through `b` (the stencil of
  `b`), then `‖d/dt V₄(Z + t z δ_b)|₀‖ ≤ ‖τ‖ (64/3) (d - 1) u³ e^{4u} ‖z‖`.

The proof is the line bound `List.norm_deriv_prod_exp_sub_expProdTaylor_four_line_le` in the
normed `ℝ`-algebra `A` (no Cauchy estimate): the generators are complex linear in the field
(`exists_clm_covPathGens`), so along a real line they move on a real line, and their mass is at
most that of the field on the path (`sum_seminorm_covPathGens_le`). It is the complex form of the
Hermitian `abs_deriv_quarticRemainder_single_le` (the same constant `64/3`) with a local stencil
in place of a global bound. The print's (40) at `U₀ = 1` has no factor `e^{|A|(∂p)}`: at complex
fields the exponential series is not dominated by its quartic term alone, and the factor is
`≤ e^{4u}`, a constant on the small ball of Proposition 4.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

section Complex

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [LinearOrder ι] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The first derivative of the holomorphic quartic remainder along a real line** (CMP 102b
(90), the bound "similar to (40) … with the power of `|A|` lower by 1", at complex fields and
any unitary background): for every `τ`, plaquette set `P`, complex fields `Z`, `h`,
`‖d/dt V₄(Z + t h)|₀‖ ≤ ‖τ‖ ∑_{p ∈ P} |h|(∂p) |Z|(∂p)³ e^{|Z|(∂p)} / 6`, `V₄` the degree `≥ 4`
half-sum of the holomorphic plaquette terms. -/
theorem norm_deriv_quarticRemainder_halfSum_le (τ : A →L[ℂ] ℂ)
    (P : Finset (LatticePlaquette X ι)) (Z h : LatticeLink X ι → A) :
    ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W (Z + t • h) p.site (squareWord p)).map (Complex.I • ·)).map
            exp).prod - List.expProdTaylor 4 ((covPathGens e W (Z + t • h) p.site
              (squareWord p)).map (Complex.I • ·))) *
            ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W (Z + t • h) p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W (Z + t • h) p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·)))))) 0‖ ≤
      ‖τ‖ * ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖h l‖).sum *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum ^ 3 *
          Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum / 6 := by
  have key (p : LatticePlaquette X ι) : ∃ v : ℂ, HasDerivAt (fun t : ℝ ↦ (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W (Z + t • h) p.site (squareWord p)).map (Complex.I • ·)).map
            exp).prod - List.expProdTaylor 4 ((covPathGens e W (Z + t • h) p.site
              (squareWord p)).map (Complex.I • ·))) *
            ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W (Z + t • h) p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W (Z + t • h) p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·)))))) v 0 ∧
      ‖v‖ ≤ ‖τ‖ * (((pathLinks e p.site (squareWord p)).map fun l ↦ ‖h l‖).sum *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum ^ 3 *
          Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum / 6) := by
    obtain ⟨mh, hmh⟩ : ∃ m : ℝ,
        m = ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖h l‖).sum := ⟨_, rfl⟩
    obtain ⟨mZ, hmZ⟩ : ∃ m : ℝ,
        m = ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum := ⟨_, rfl⟩
    rw [← hmh, ← hmZ]
    have hmh0 : 0 ≤ mh := by
      rw [hmh]
      exact List.sum_nonneg fun x hx ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        exact norm_nonneg _
    have hmZ0 : 0 ≤ mZ := by
      rw [hmZ]
      exact List.sum_nonneg fun x hx ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        exact norm_nonneg _
    have hbd0 : 0 ≤ ‖τ‖ * (mh * mZ ^ 3 * Real.exp mZ / 6) :=
      mul_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg hmh0 (pow_nonneg hmZ0 3))
        (Real.exp_pos _).le) (by norm_num))
    rcases subsingleton_or_nontrivial A with hA | hA
    · refine ⟨0, ?_, by rw [norm_zero]; exact hbd0⟩
      refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Subsingleton.elim (_ * _ : A) 0, Subsingleton.elim (_ * _ : A) 0, map_zero, add_zero,
        mul_zero]
    obtain ⟨M, hM⟩ := exists_clm_covPathGens e W p.site (squareWord p)
    obtain ⟨Lp, hLp⟩ : ∃ Lp : List (A × A),
        Lp = M.map fun m ↦ (Complex.I • m Z, Complex.I • m h) := ⟨_, rfl⟩
    obtain ⟨Lq, hLq⟩ : ∃ Lq : List (A × A),
        Lq = (M.map fun m ↦ ((-Complex.I) • m Z, (-Complex.I) • m h)).reverse := ⟨_, rfl⟩
    have hy (t : ℝ) : (covPathGens e W (Z + t • h) p.site (squareWord p)).map (Complex.I • ·) =
        Lp.map fun q ↦ q.1 + t • q.2 := by
      rw [hM, hLp, List.map_map, List.map_map]
      refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [map_add, LinearMapClass.map_smul_of_tower m t h, smul_add, smul_comm Complex.I t]
    have hy' (t : ℝ) : (covPathGens e W (Z + t • h) p.site (squareWord p)).reverse.map
        ((-Complex.I) • ·) = Lq.map fun q ↦ q.1 + t • q.2 := by
      rw [hM, hLq, List.map_reverse, List.map_reverse, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [map_add, LinearMapClass.map_smul_of_tower m t h, smul_add, smul_comm (-Complex.I) t]
    -- the masses of the generators
    have hgZ : ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum ≤ mZ := by
      have := sum_seminorm_covPathGens_le e W (ν := normSeminorm ℂ A)
        (fun a b ↦ by simpa only [coe_normSeminorm] using norm_mul_le a b)
        (fun a b ↦ by simpa only [coe_normSeminorm] using norm_mul_le a b) Z p.site (squareWord p)
      rw [hmZ]
      simpa only [coe_normSeminorm] using this
    have hgh : ((covPathGens e W h p.site (squareWord p)).map (‖·‖)).sum ≤ mh := by
      have := sum_seminorm_covPathGens_le e W (ν := normSeminorm ℂ A)
        (fun a b ↦ by simpa only [coe_normSeminorm] using norm_mul_le a b)
        (fun a b ↦ by simpa only [coe_normSeminorm] using norm_mul_le a b) h p.site (squareWord p)
      rw [hmh]
      simpa only [coe_normSeminorm] using this
    have hp1 : (Lp.map fun q ↦ ‖q.1‖).sum = ((covPathGens e W Z p.site (squareWord p)).map
        (‖·‖)).sum := by
      rw [hLp, hM, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
      simp only [Function.comp_apply, norm_smul, Complex.norm_I, one_mul]
    have hp2 : (Lp.map fun q ↦ ‖q.2‖).sum = ((covPathGens e W h p.site (squareWord p)).map
        (‖·‖)).sum := by
      rw [hLp, hM, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
      simp only [Function.comp_apply, norm_smul, Complex.norm_I, one_mul]
    have hq1 : (Lq.map fun q ↦ ‖q.1‖).sum = ((covPathGens e W Z p.site (squareWord p)).map
        (‖·‖)).sum := by
      rw [hLq, List.map_reverse, List.sum_reverse, hM, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
      simp only [Function.comp_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have hq2 : (Lq.map fun q ↦ ‖q.2‖).sum = ((covPathGens e W h p.site (squareWord p)).map
        (‖·‖)).sum := by
      rw [hLq, List.map_reverse, List.sum_reverse, hM, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
      simp only [Function.comp_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
    obtain ⟨σZ, hσZ⟩ : ∃ σ : ℝ,
        σ = ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum := ⟨_, rfl⟩
    obtain ⟨σh, hσh⟩ : ∃ σ : ℝ,
        σ = ((covPathGens e W h p.site (squareWord p)).map (‖·‖)).sum := ⟨_, rfl⟩
    rw [← hσZ] at hgZ hp1 hq1
    rw [← hσh] at hgh hp2 hq2
    have hσZ0 : 0 ≤ σZ := by
      rw [hσZ]
      exact List.sum_nonneg fun x hx ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        exact norm_nonneg _
    have hσh0 : 0 ≤ σh := by
      rw [hσh]
      exact List.sum_nonneg fun x hx ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        exact norm_nonneg _
    have hmono : σh * σZ ^ 3 * Real.exp σZ / 6 ≤ mh * mZ ^ 3 * Real.exp mZ / 6 := by
      have h3 : σZ ^ 3 ≤ mZ ^ 3 := pow_le_pow_left₀ hσZ0 hgZ 3
      have he : Real.exp σZ ≤ Real.exp mZ := Real.exp_le_exp.2 hgZ
      have h4 : σh * σZ ^ 3 ≤ mh * mZ ^ 3 := mul_le_mul hgh h3 (pow_nonneg hσZ0 3) hmh0
      have h5 := mul_le_mul h4 he (Real.exp_pos _).le
        (mul_nonneg hmh0 (pow_nonneg hmZ0 3))
      linarith
    have hB := List.norm_deriv_prod_exp_sub_expProdTaylor_four_line_le Lp
    have hB' := List.norm_deriv_prod_exp_sub_expProdTaylor_four_line_le Lq
    rw [hp1, hp2] at hB
    rw [hq1, hq2] at hB'
    have hRd := (List.differentiable_prod_exp_sub_expProdTaylor_line 4 Lp 0).hasDerivAt
    have hRd' := (List.differentiable_prod_exp_sub_expProdTaylor_line 4 Lq 0).hasDerivAt
    have H := ((((τ.hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt (0 : ℝ)
      (hRd.mul_const ((plaquetteHolonomy e W p : unitary A) : A))).add
      (((τ.hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt (0 : ℝ)
        (hRd'.const_mul (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)))).const_mul
      ((2 : ℂ)⁻¹)
    refine ⟨_, H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_), ?_⟩
    · simp only [Pi.add_apply, Function.comp_apply, hy t, hy' t]
    · simp only [ContinuousLinearMap.coe_restrictScalars']
      refine (norm_mul_le _ _).trans ?_
      have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
      rw [h2]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add (τ.le_opNorm _) (τ.le_opNorm _))
        (by norm_num)).trans ?_
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      have e1 := mul_le_mul_of_nonneg_left (hB.trans hmono) (norm_nonneg τ)
      have e2 := mul_le_mul_of_nonneg_left (hB'.trans hmono) (norm_nonneg τ)
      linarith
  choose v hv hvb using key
  rw [(HasDerivAt.fun_sum fun p _ ↦ hv p).deriv, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ hvb p)

/-- **The first derivative of the holomorphic quartic remainder at one link, on a local stencil**
(CMP 102b (90), the derivative bound "similar to (40) with the power of `|A|` lower by 1", at
complex fields, any unitary background): on a finite lattice, for every `τ`, plaquette set `P`
(the plaquettes contained in `Ω₀`, or all of them), complex field `Z` and link `b`, if
`‖Z(l)‖ ≤ u` on every link `l` of every plaquette of `P` through `b`, then the derivative of `V₄`
in the direction `z` at `b` is at most `‖τ‖ (64/3) (d - 1) u³ e^{4u} ‖z‖`: each of the at most
`2 (d - 1)` plaquettes through `b` contributes `‖z‖ (4u)³ e^{4u}/6`. The print's `(2/4!)`-term of
(40) at `U₀ = 1` gives the power `u³`; the constant differs (the print: "a different absolute
constant"), and `e^{4u}` is the factor of complex fields. -/
theorem norm_deriv_quarticRemainder_halfSum_single_le_of_stencil [Finite X] [DecidableEq X]
    [Fintype ι] (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι)) (Z : LatticeLink X ι → A)
    (b : LatticeLink X ι) {u : ℝ} (hu : 0 ≤ u)
    (hZ : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ u) (z : A) :
    ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W (Z + t • (Pi.single b z : LatticeLink X ι → A)) p.site
            (squareWord p)).map (Complex.I • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e W (Z + t • (Pi.single b z : LatticeLink X ι → A)) p.site
                (squareWord p)).map (Complex.I • ·))) *
            ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W (Z + t • (Pi.single b z : LatticeLink X ι → A)) p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens e W
                (Z + t • (Pi.single b z : LatticeLink X ι → A)) p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)))))) 0‖ ≤
      ‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 3 * Real.exp (4 * u) * ‖z‖ := by
  cases nonempty_fintype X
  refine (norm_deriv_quarticRemainder_halfSum_le e W τ P Z
    (Pi.single b z : LatticeLink X ι → A)).trans ?_
  have hK : 0 ≤ (4 * u) ^ 3 * Real.exp (4 * u) / 6 :=
    div_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (Real.exp_pos _).le) (by norm_num)
  have hp (p : LatticePlaquette X ι) (hp : p ∈ P) :
      ((pathLinks e p.site (squareWord p)).map fun l ↦
          ‖(Pi.single b z : LatticeLink X ι → A) l‖).sum *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum ^ 3 *
          Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum / 6 ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * ‖z‖ *
          ((4 * u) ^ 3 * Real.exp (4 * u) / 6) := by
    have hs := sum_seminorm_single_apply (normSeminorm ℂ A) b z
      (pathLinks e p.site (squareWord p))
    simp only [coe_normSeminorm] at hs
    rw [hs]
    by_cases hb : b ∈ pathLinks e p.site (squareWord p)
    · have h4 := sum_norm_pathLinks_squareWord_le e (hZ p hp hb)
      have h0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
          exact norm_nonneg _
      have h3 : ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum ^ 3 *
          Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum ≤
            (4 * u) ^ 3 * Real.exp (4 * u) :=
        mul_le_mul (pow_le_pow_left₀ h0 h4 3) (Real.exp_le_exp.2 h4) (Real.exp_pos _).le
          (pow_nonneg (by linarith) 3)
      have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ‖z‖ := by positivity
      have h5 := mul_le_mul_of_nonneg_left h3 hc
      linarith
    · rw [List.count_eq_zero.2 hb]
      simp
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp) (norm_nonneg _)).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hcount : ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count b : ℝ) ≤
      2 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    have hsum := sum_count_pathLinks_squareWord e b
    calc ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count b : ℝ)
        ≤ ∑ p, ((pathLinks e p.site (squareWord p)).count b : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      _ = 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, hsum, Nat.cast_mul, Nat.cast_ofNat]
  calc ‖τ‖ * ((∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count b : ℝ)) * ‖z‖ *
        ((4 * u) ^ 3 * Real.exp (4 * u) / 6))
      ≤ ‖τ‖ * (2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ‖z‖ *
        ((4 * u) ^ 3 * Real.exp (4 * u) / 6)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcount (norm_nonneg _)) hK) (norm_nonneg _)
    _ = _ := by ring

end Complex

end LatticeGauge
