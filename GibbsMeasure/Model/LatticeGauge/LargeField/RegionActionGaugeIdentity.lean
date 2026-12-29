/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.CurveSecondOrder
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.GaugeChartExpansion
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerBackgroundSystemCurrent
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionJetNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartGauge
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryCovariance
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalResponseAnalytic

/-!
# The second identity (3.117) of the region action at a fixed background

T. Bałaban, CMP 99 (1985), 389, PDF pp. 418–419: under the non-linear gauge transformation
`U′ ↦ U′ᵘ`, `U′ = e^{iηA}`, `u = e^{iλ}`, with the background `U` fixed,
`A^η(U′ᵘU) = A^η(U′U)`; the gauge transform of a bond variable has the expansion (3.116)
`(iη)⁻¹ log e^{iλ(b₋)} e^{iηA(b)} e^{-iR_bλ(b₊)} = A(b) − (Dλ)(b) + ½ i[λ(b₋), A(b)]
− ½ i[A(b), R_bλ(b₊)] − ½ η⁻¹ i[λ(b₋), R_bλ(b₊)] + ⋯`, and comparing the terms of second order
of the expansion (3.12) (PDF p. 392) on both sides gives (3.117),
`⟨A − Dλ, Δ(A − Dλ)⟩ = ⟨A, ΔA⟩ − ⟨i[λ(b₋), A(b)] − i[A(b), R_bλ(b₊)] − i[λ(b₋), (Dλ)(b)], J⟩`.

The action read here is the region action `regionActionIn L N K Ω (Ω 0)` at a unitary background
`U₀`: its bond fields live on the inner bonds of `Ω₀` (both end points in `Ω₀`) and its
plaquettes are those with all corners in `Ω₀`; the print's operators are defined with Dirichlet
conditions on `Ω₀` (PDF p. 394) on the bonds with at least one end point in `Ω₀` (CMP 96 (1984),
223, p. 224); at the first domain equal to the torus (admitted there) the two readings agree.

* `exists_eventually_norm_toTraceless_linkChart_sub_le`: (3.116) for the curve
  `t ↦ ξ⁻¹ linkChart(t λ(b₋), ξ t A(b), R_b(t λ(b₊)))` of inner-bond fields (`linkChart` is
  `-i log (e^{ia} e^{iz} e^{-ia′})`, `ξ = L^{-K}`, the traceless part taken):
  it is `t (A − Dλ) + t² κ / 2 + O(t³)` as `t → 0⁺`, with
  `κ(b) = i[λ(b₋), A(b)] − i[A(b), R_bλ(b₊)] − i[λ(b₋), (Dλ)(b)]`, the bracket of (3.117);
* `LatticeGauge.weightedWilsonActionC_eq_of_links_eq_gaugeTransform`,
  `LatticeGauge.conjExp_mul_coe_unitary`: the weighted action at a fixed background is unchanged
  when the field is moved by a gauge transformation on the links of its weighted plaquettes, and a
  unitary moves through the right frame of the link chart;
* `eventually_regionActionIn_toTraceless_linkChart_eq`: `A^η(U′ᵘU) = A^η(U′U)` for the region
  action along that curve, for small `t > 0`;
* `fderiv_regionActionIn_regionGradientOp_eq_zero`,
  `fderiv_fderiv_regionActionIn_sub_regionGradientOp`:
  the two identities (3.117), `⟨Dλ, J⟩ = 0` and the second one, as `dS(0)(Dλ) = 0` and
  `d²S(0)(A − Dλ, A − Dλ) = d²S(0)(A, A) − dS(0)(κ)` for the region action `S`;
* `towerBackgroundSystem_actionForm_sub_gradient_of_fderiv_eq`,
  `towerBackgroundSystem_hessian_sub_currentOperator_eq_of_fderiv_eq`,
  `towerBackgroundSystem_hessian_sub_currentOperator_apply_gradient_eq_zero_of_fderiv_eq`: the three
  reductions of `TowerBackgroundSystemCurrent` with their premise (3.117) discharged; the premise
  that `J` is the first-order coefficient of the action stays, named first.
-/

@[expose] public section

open Filter Finset Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section GaugeCurve

variable {A : Type*} [CStarAlgebra A]

/-- **A unitary moves through the right frame of the link chart**: for a unitary `u`,
`e^{ia} e^{iz} e^{-i u w u⋆} u = e^{ia} (e^{iz} u) e^{-iw}`. -/
theorem conjExp_mul_coe_unitary (u : unitary A) (a z w : A) :
    conjExp a z ((u : A) * w * star (u : A)) * (u : A) =
      NormedSpace.exp (Complex.I • a) * (NormedSpace.exp (Complex.I • z) * (u : A)) *
        NormedSpace.exp (-(Complex.I • w)) := by
  have h : NormedSpace.exp (-(Complex.I • ((u : A) * w * star (u : A)))) =
      (u : A) * NormedSpace.exp (-(Complex.I • w)) * star (u : A) := by
    rw [← exp_unitaryConj, unitaryConj_apply, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  rw [conjExp, h]
  simp only [mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]

variable {X ι : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype ι] [LinearOrder ι]
  (e : ι → X)

/-- **The weighted holomorphic Wilson action at a fixed background is invariant under a gauge
transformation of the field on the links of its weighted plaquettes**: if at every link `l` of
every plaquette of non-zero weight `e^{i Z₁(l)} W(l) = g(l₋) (e^{i Z₂(l)} W(l)) g(l₊)⁻¹`, the two
actions agree, for a trace `τ` invariant under conjugation by units. -/
theorem weightedWilsonActionC_eq_of_links_eq_gaugeTransform (τ : A →L[ℂ] ℂ)
    (hτ : ∀ (u : Aˣ) (a : A), τ ((u : A) * a * ↑u⁻¹) = τ a) (c : LatticePlaquette X ι → ℂ)
    (W : LatticeLink X ι → Aˣ) (Z₁ Z₂ : LatticeLink X ι → A) (g : X → Aˣ)
    (h : ∀ p, c p ≠ 0 → ∀ l ∈ p.links e,
      NormedSpace.exp (Complex.I • Z₁ l) * (W l : A) =
        (g l.site : A) * (NormedSpace.exp (Complex.I • Z₂ l) * (W l : A)) *
          ↑(g (l.target e))⁻¹) :
    weightedWilsonActionC e τ c W Z₁ = weightedWilsonActionC e τ c W Z₂ := by
  unfold weightedWilsonActionC
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : c p = 0
  · rw [hp, zero_mul, zero_mul]
  have hs (w : Aˣ) : (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits w = w :=
    Units.ext (by simp [MonoidHom.smulOneHom, Units.smul_def])
  have hV : plaquetteHolonomy e
      (expField Z₁ * ((MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ W)) p =
      plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g
        (expField Z₂ * ((MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ W))) p := by
    refine plaquetteHolonomy_congr_of_links fun l hl ↦ Units.ext ?_
    simp only [Pi.mul_apply, Function.comp_apply, hs, gaugeTransform_apply, Units.val_mul,
      coe_expField]
    exact h p hp l hl
  have hinv (H : Aˣ) : (g p.site * H * (g p.site)⁻¹)⁻¹ = g p.site * H⁻¹ * (g p.site)⁻¹ := by
    group
  rw [hV, plaquetteHolonomy_gaugeTransform, hinv, Units.val_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, hτ, hτ]

end GaugeCurve

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
variable (L N K : ℕ) [NeZero L] [NeZero N]

/-- Said first: the fields are those of the inner bonds of `Ω₀` (the print's bonds have at least
one end point in `Ω₀`, CMP 96 (1984), 223, p. 224; the same at `Ω 0 = univ`); bond by bond the
expansion is the print's.

**The link chart of the gauge transform to second order** (T. Bałaban, CMP 99 (1985), 389,
(3.116), PDF p. 418): at a unitary background `U₀`, for an inner-bond field `A` and a gauge
function `λ` on `Ω₀`, the traceless part of
`ξ⁻¹ linkChart(t λ(b₋), ξ t A(b), U₀(b) (t λ(b₊)) U₀(b)⋆)` (`ξ = L^{-K}`, `t` real) is
`t (A − Dλ)(b) + t² κ(b) / 2` up to `C t³` for small `t > 0`, with
`κ(b) = i[λ(b₋), A(b)] − i[A(b), R_bλ(b₊)] − i[λ(b₋), (Dλ)(b)]` (the bracket of (3.117),
PDF p. 419; `R_b = Ad U₀(b)`). -/
theorem exists_eventually_norm_toTraceless_linkChart_sub_le (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (χ : ↥(Ω 0) → tracelessSubmodule n) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖(fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ toTraceless n
          ((((levelSpacing L K)⁻¹ : ℝ) : ℂ) • linkChart
            ((t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ))
            (((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ)))
            ((U₀ b.1 : Matrix n n ℂ) * ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
              star (U₀ b.1 : Matrix n n ℂ)))) -
        ((t : ℂ) • (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
            (Unitary.toUnits ∘ U₀) χ) +
          (t : ℂ) ^ 2 • ((2 : ℂ)⁻¹ • fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦
            toTraceless n (Complex.I •
              (((χ (innerBondStart _ b) : Matrix n n ℂ) * A b -
                  (A b : Matrix n n ℂ) * χ (innerBondStart _ b)) -
                ((A b : Matrix n n ℂ) * tracelessConj n (U₀ b.1 : Matrix n n ℂ)
                    (χ (innerBondEnd _ b)) -
                  (tracelessConj n (U₀ b.1 : Matrix n n ℂ) (χ (innerBondEnd _ b)) :
                    Matrix n n ℂ) * A b) -
                ((χ (innerBondStart _ b) : Matrix n n ℂ) *
                    regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b -
                  (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b : Matrix n n ℂ) *
                    χ (innerBondStart _ b))))))‖ ≤ C * t ^ 3 := by
  classical
  have hξ : 0 < levelSpacing L K := levelSpacing_pos (NeZero.pos L) K
  have htr : ∀ X Y : Matrix n n ℂ, (X * Y - Y * X).trace = 0 := fun X Y ↦ by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hT : ∀ x : tracelessSubmodule n, toTraceless n (x : Matrix n n ℂ) = x := fun x ↦ by
    have hx := x.2
    simp only [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply] at hx
    exact Subtype.ext (by rw [coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero hx])
  have key : ∀ (M BR : Matrix n n ℂ) (Y : tracelessSubmodule n), (Y : Matrix n n ℂ) = BR →
      ‖toTraceless n M - Y‖ ≤ ‖toTraceless n‖ * ‖M - BR‖ := fun M BR Y h ↦ by
    rw [← hT Y, ← map_sub, h]
    exact (toTraceless n).le_opNorm _
  have h4 : (4 * Complex.I)⁻¹ = -(Complex.I / 4) := by
    rw [mul_inv, Complex.inv_I]
    ring
  obtain ⟨ρ, hρ, hexp⟩ := exists_norm_linkChart_sub_gaugeChart_le
    (X := BareSite ι L N K) (Pi.single · 1) U₀
  obtain ⟨χ', hχ'⟩ : ∃ f : BareSite ι L N K → Matrix n n ℂ,
      ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)),
        f b.1.site = (χ (innerBondStart _ b) : Matrix n n ℂ) ∧
          f (b.1.target (Pi.single · 1)) = (χ (innerBondEnd _ b) : Matrix n n ℂ) :=
    ⟨fun x ↦ if h : x ∈ Ω 0 then (χ ⟨x, h⟩ : Matrix n n ℂ) else 0, fun b ↦
      ⟨dite_eq_left (Finset.mem_filter.1 b.2).2.1, dite_eq_left (Finset.mem_filter.1 b.2).2.2⟩⟩
  obtain ⟨A', hA'⟩ : ∃ f : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ,
      ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)), f b.1 = (A b : Matrix n n ℂ) :=
    ⟨fun l ↦ (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ), fun b ↦
      congrArg Subtype.val (innerExtend_apply_of_mem (Pi.single · 1) A b.2)⟩
  have hnn : ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)),
      0 ≤ ‖(χ (innerBondStart _ b) : Matrix n n ℂ)‖ +
        levelSpacing L K * ‖(A b : Matrix n n ℂ)‖ + ‖(χ (innerBondEnd _ b) : Matrix n n ℂ)‖ :=
    fun b ↦ add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hξ.le (norm_nonneg _)))
      (norm_nonneg _)
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)),
      ‖(χ (innerBondStart _ b) : Matrix n n ℂ)‖ + levelSpacing L K * ‖(A b : Matrix n n ℂ)‖ +
        ‖(χ (innerBondEnd _ b) : Matrix n n ℂ)‖ ≤ m :=
    ⟨∑ b, (‖(χ (innerBondStart _ b) : Matrix n n ℂ)‖ +
        levelSpacing L K * ‖(A b : Matrix n n ℂ)‖ + ‖(χ (innerBondEnd _ b) : Matrix n n ℂ)‖),
      Finset.sum_nonneg fun b _ ↦ hnn b,
      fun b ↦ Finset.single_le_sum (fun b _ ↦ hnn b) (Finset.mem_univ b)⟩
  refine ⟨‖toTraceless n‖ * ((levelSpacing L K)⁻¹ * (59 * m ^ 3)), ?_⟩
  have hm1 : 0 < ρ / (m + 1) := div_pos hρ (by linarith)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hm1).filter_mono nhdsWithin_le_nhds]
    with t htp htm
  have htp : 0 < t := htp
  have htm' : t * (m + 1) < ρ := (lt_div_iff₀ (by linarith)).1 htm
  have hC0 : 0 ≤ ‖toTraceless n‖ * ((levelSpacing L K)⁻¹ * (59 * m ^ 3)) * t ^ 3 :=
    mul_nonneg (mul_nonneg (toTraceless n).opNorm_nonneg (mul_nonneg (inv_nonneg.2 hξ.le)
      (mul_nonneg (by norm_num) (pow_nonneg hm0 3)))) (pow_nonneg htp.le 3)
  refine (pi_norm_le_iff_of_nonneg hC0).2 fun b ↦ ?_
  have hX : ∀ X : ℝ, 0 ≤ X → X ≤ t * m →
      ‖toTraceless n‖ * ((levelSpacing L K)⁻¹ * (59 * X ^ 3)) ≤
        ‖toTraceless n‖ * ((levelSpacing L K)⁻¹ * (59 * m ^ 3)) * t ^ 3 := fun X hX0 hXm ↦ by
    calc _ ≤ ‖toTraceless n‖ * ((levelSpacing L K)⁻¹ * (59 * (t * m) ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hX0 hXm 3) (by norm_num)) (inv_nonneg.2 hξ.le))
            (toTraceless n).opNorm_nonneg
      _ = _ := by ring
  have hb := hexp (levelSpacing L K) hξ ((t : ℂ) • A') ((t : ℂ) • χ') b.1 (by
    simp only [Pi.smul_apply, (hχ' b).1, (hχ' b).2, hA' b, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos htp]
    nlinarith [mul_le_mul_of_nonneg_left (hm b) htp.le, htm', htp])
  simp only [Pi.smul_apply, (hχ' b).1, (hχ' b).2, hA' b, ← Complex.coe_smul] at hb
  have hR : (tracelessConj n (U₀ b.1 : Matrix n n ℂ) (χ (innerBondEnd _ b)) : Matrix n n ℂ) =
      (U₀ b.1 : Matrix n n ℂ) * (χ (innerBondEnd _ b) : Matrix n n ℂ) *
        star (U₀ b.1 : Matrix n n ℂ) := by
    rw [coe_tracelessConj_apply, ring_inverse_coe_unitary, mul_assoc]
  have hD : (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ b :
      Matrix n n ℂ) = (((levelSpacing L K)⁻¹ : ℝ) : ℂ) • ((U₀ b.1 : Matrix n n ℂ) *
        (χ (innerBondEnd _ b) : Matrix n n ℂ) * star (U₀ b.1 : Matrix n n ℂ) -
          (χ (innerBondStart _ b) : Matrix n n ℂ)) := by
    simp only [regionGradientOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_smul, Submodule.coe_sub,
      Function.comp_apply, Unitary.val_toUnits_apply]
    rw [hR]
  simp only [Pi.sub_apply]
  refine (key _ _ _ ?_).trans ((mul_le_mul_of_nonneg_left hb (toTraceless n).opNorm_nonneg).trans
    (hX _ (add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hξ.le (norm_nonneg _)))
      (norm_nonneg _)) ?_))
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_sub, coe_toTraceless]
    rw [Matrix.tracelessPartCLM_of_trace_eq_zero (by
      rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub, htr, htr, htr, sub_self,
        sub_zero, smul_zero])]
    rw [hD, hR]
    simp only [Pi.smul_apply, gaugeChartCross, gaugeChartQuad, covariantDiffC_apply,
      (hχ' b).1, (hχ' b).2, hA' b, h4]
    simp only [Ring.lie_def, ← Complex.coe_smul, mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
    module
  · simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp]
    nlinarith [mul_le_mul_of_nonneg_left (hm b) htp.le]

/-- Said first: the action is that of the plaquettes inside `Ω₀` on the inner bonds of `Ω₀`; the
print's operators are on the bonds with at least one end point in `Ω₀`, with Dirichlet conditions
(PDF p. 394; CMP 96 (1984), 223, p. 224), and the two readings agree at `Ω 0 = univ`.

**The region action is constant along the gauge curve** (T. Bałaban, CMP 99 (1985), 389, PDF
p. 418: `A^η(U′ᵘU) = A^η(U′U)` with the background `U` fixed, `U′ = e^{iηtA}`, `u = e^{itλ}`): for
all small `t > 0` the region action at the unitary background `U₀` takes the same value at `t A`
and at the traceless part of `ξ⁻¹ linkChart(t λ(b₋), ξ t A(b), U₀(b) (t λ(b₊)) U₀(b)⋆)`. -/
theorem eventually_regionActionIn_toTraceless_linkChart_eq (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (χ : ↥(Ω 0) → tracelessSubmodule n) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)
          (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ toTraceless n
            ((((levelSpacing L K)⁻¹ : ℝ) : ℂ) •
              linkChart ((t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ))
                (((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ)))
                ((U₀ b.1 : Matrix n n ℂ) * ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
                  star (U₀ b.1 : Matrix n n ℂ)))) =
        regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀) ((t : ℂ) • A) := by
  classical
  have hξ : 0 < levelSpacing L K := levelSpacing_pos (NeZero.pos L) K
  have hz : ∀ x : tracelessSubmodule n, (x : Matrix n n ℂ).trace = 0 := fun x ↦ by
    have hx := x.2
    simp only [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply] at hx
    exact hx
  have hev : ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)), ∀ᶠ t : ℝ in 𝓝 0,
      (linkChart ((t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ))
            (((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ)))
            ((U₀ b.1 : Matrix n n ℂ) * ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
              star (U₀ b.1 : Matrix n n ℂ))).trace = 0 ∧
        NormedSpace.exp (Complex.I •
          linkChart ((t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ))
            (((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ)))
            ((U₀ b.1 : Matrix n n ℂ) * ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
              star (U₀ b.1 : Matrix n n ℂ))) =
          conjExp
            ((t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ))
            (((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ)))
            ((U₀ b.1 : Matrix n n ℂ) * ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
              star (U₀ b.1 : Matrix n n ℂ)) := by
    intro b
    have hc : Tendsto (fun t : ℝ ↦ ((t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ),
        ((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ)),
        (U₀ b.1 : Matrix n n ℂ) * ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
          star (U₀ b.1 : Matrix n n ℂ))) (𝓝 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ ↦
          (t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ)).tendsto' 0 0 (by simp)).prodMk_nhds
        (((by fun_prop : Continuous fun t : ℝ ↦
          ((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ))).tendsto' 0 0
            (by simp)).prodMk_nhds
          ((by fun_prop : Continuous fun t : ℝ ↦ (U₀ b.1 : Matrix n n ℂ) *
            ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
              star (U₀ b.1 : Matrix n n ℂ)).tendsto' 0 0 (by simp)))
    filter_upwards [hc.eventually eventually_trace_linkChart,
      hc.eventually eventually_exp_linkChart] with t h1 h2
    refine ⟨h1 ?_ ?_ ?_, h2⟩
    · simp only [Matrix.trace_smul, hz, smul_zero]
    · simp only [Matrix.trace_smul, hz, smul_zero]
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem (U₀ b.1).2,
        Matrix.one_mul, Matrix.trace_smul, hz, smul_zero]
  obtain ⟨χ', hχ'⟩ : ∃ f : BareSite ι L N K → Matrix n n ℂ,
      ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)),
        f b.1.site = (χ (innerBondStart _ b) : Matrix n n ℂ) ∧
          f (b.1.target (Pi.single · 1)) = (χ (innerBondEnd _ b) : Matrix n n ℂ) :=
    ⟨fun x ↦ if h : x ∈ Ω 0 then (χ ⟨x, h⟩ : Matrix n n ℂ) else 0, fun b ↦
      ⟨dite_eq_left (Finset.mem_filter.1 b.2).2.1, dite_eq_left (Finset.mem_filter.1 b.2).2.2⟩⟩
  filter_upwards [(Filter.eventually_all.2 hev).filter_mono nhdsWithin_le_nhds] with t ht
  have hcv : ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)),
      ((levelSpacing L K : ℝ) : ℂ) • (toTraceless n ((((levelSpacing L K)⁻¹ : ℝ) : ℂ) •
        linkChart ((t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ))
          (((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ)))
          ((U₀ b.1 : Matrix n n ℂ) * ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
            star (U₀ b.1 : Matrix n n ℂ))) : Matrix n n ℂ) =
        linkChart ((t : ℂ) • (χ (innerBondStart _ b) : Matrix n n ℂ))
          (((levelSpacing L K : ℝ) : ℂ) • ((t : ℂ) • (A b : Matrix n n ℂ)))
          ((U₀ b.1 : Matrix n n ℂ) * ((t : ℂ) • (χ (innerBondEnd _ b) : Matrix n n ℂ)) *
            star (U₀ b.1 : Matrix n n ℂ)) := fun b ↦ by
    rw [coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero (by
      rw [Matrix.trace_smul, (ht b).1, smul_zero]), smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hξ.ne', Complex.ofReal_one, one_smul]
  unfold regionActionIn
  refine weightedWilsonActionC_eq_of_links_eq_gaugeTransform (Pi.single · 1) _ (fun u a ↦ ?_) _ _
    _ _ (fun x ↦ expUnit (Complex.I • ((t : ℂ) • χ' x))) (fun p hp l hl ↦ ?_)
  · change (2 : ℂ)⁻¹ • ((u : Matrix n n ℂ) * a * (↑u⁻¹ : Matrix n n ℂ)).trace =
      (2 : ℂ)⁻¹ • a.trace
    rw [Matrix.trace_units_conj]
  · have hpc : p.corners (Pi.single · 1) ⊆ ↑(Ω 0) := by
      by_contra hn
      exact hp (by simp [hn])
    have hmem : l ∈ innerBonds (Pi.single · 1) (Ω 0) := Finset.mem_filter.2
      ⟨Finset.mem_univ _,
        Finset.mem_coe.1 (hpc (show l.site ∈ p.corners (Pi.single · 1) from ⟨l, hl, Or.inl rfl⟩)),
        Finset.mem_coe.1 (hpc (show l.site + Pi.single l.dir 1 ∈ p.corners (Pi.single · 1) from
          ⟨l, hl, Or.inr rfl⟩))⟩
    have h1 : χ' l.site = (χ (innerBondStart _
        (⟨l, hmem⟩ : ↥(innerBonds (Pi.single · 1) (Ω 0)))) : Matrix n n ℂ) := (hχ' ⟨l, hmem⟩).1
    have h2 : χ' (l.target (Pi.single · 1)) = (χ (innerBondEnd _
        (⟨l, hmem⟩ : ↥(innerBonds (Pi.single · 1) (Ω 0)))) : Matrix n n ℂ) := (hχ' ⟨l, hmem⟩).2
    simp only [Function.comp_apply, Unitary.val_toUnits_apply, coe_expUnit, coe_expUnit_inv,
      innerExtend_apply_of_mem (Pi.single · 1) _ hmem, Pi.smul_apply, Submodule.coe_smul, h1, h2,
      hcv ⟨l, hmem⟩, (ht ⟨l, hmem⟩).2]
    exact conjExp_mul_coe_unitary (U₀ l) _ _ _

/-- Said first: the action is that of the plaquettes inside `Ω₀` on the inner bonds of `Ω₀` (the
print: bonds with at least one end point in `Ω₀`, PDF p. 394, CMP 96 (1984), 223, p. 224; the same
at `Ω 0 = univ`).

**The first identity of (3.117)** (T. Bałaban, CMP 99 (1985), 389, PDF p. 419: `⟨Dλ, J⟩ = 0`),
as the vanishing of the first derivative at `0` of the region action of `Ω₀` at the unitary
background `U₀` on the covariant gradients. -/
theorem fderiv_regionActionIn_regionGradientOp_eq_zero (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (χ : ↥(Ω 0) → tracelessSubmodule n) :
    fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0
      (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ) = 0 := by
  obtain ⟨C, hC⟩ := exists_eventually_norm_toTraceless_linkChart_sub_le L N K Ω U₀ 0 χ
  have hS := analyticAt_regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀) 0
  have h := (fderiv_apply_eq_and_fderiv_fderiv_apply_add_two_smul_eq_of_eventually_eq
    (hS.eventually_analyticAt.mono fun _ hy ↦ hy.differentiableAt) hS.fderiv.differentiableAt hC
    (eventually_regionActionIn_toTraceless_linkChart_eq L N K Ω U₀ 0 χ)).1
  rwa [zero_sub, map_neg, map_zero, neg_eq_zero] at h

/-- Said first: the action is that of the plaquettes inside `Ω₀` on the inner bonds of `Ω₀`, and
the identity reads the Hessian of that action (the print: bonds with at least one end point in
`Ω₀`, PDF p. 394, CMP 96 (1984), 223, p. 224; the same at `Ω 0 = univ`).

**The second identity of (3.117)** (T. Bałaban, CMP 99 (1985), 389, PDF p. 419):
`⟨A − Dλ, Δ(A − Dλ)⟩ = ⟨A, ΔA⟩ − ⟨i[λ(b₋), A(b)] − i[A(b), R_bλ(b₊)] − i[λ(b₋), (Dλ)(b)], J⟩`,
for every bond field `A` and every gauge function `λ`, as
`d²S(0)(A − Dλ, A − Dλ) = d²S(0)(A, A) − dS(0)(κ)` for the region action `S` of `Ω₀` at the unitary
background `U₀`. The proof is the print's: the action is constant along the gauge curve (PDF
p. 418) whose expansion is (3.116), and the `t²` coefficients agree
(`fderiv_apply_eq_and_fderiv_fderiv_apply_add_two_smul_eq_of_eventually_eq`). This is the premise
`h317` of the statements of `TowerBackgroundSystemCurrent`. -/
theorem fderiv_fderiv_regionActionIn_sub_regionGradientOp (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (χ : ↥(Ω 0) → tracelessSubmodule n) :
    fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0
        (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ)
        (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ) =
      fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0 A A -
        fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0
          (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦
            toTraceless n (Complex.I •
              (((χ (innerBondStart _ b) : Matrix n n ℂ) * A b -
                  (A b : Matrix n n ℂ) * χ (innerBondStart _ b)) -
                ((A b : Matrix n n ℂ) * tracelessConj n (U₀ b.1 : Matrix n n ℂ)
                    (χ (innerBondEnd _ b)) -
                  (tracelessConj n (U₀ b.1 : Matrix n n ℂ) (χ (innerBondEnd _ b)) :
                    Matrix n n ℂ) * A b) -
                ((χ (innerBondStart _ b) : Matrix n n ℂ) *
                    regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b -
                  (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b : Matrix n n ℂ) *
                    χ (innerBondStart _ b))))) := by
  obtain ⟨C, hC⟩ := exists_eventually_norm_toTraceless_linkChart_sub_le L N K Ω U₀ A χ
  have hS := analyticAt_regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀) 0
  have h := (fderiv_apply_eq_and_fderiv_fderiv_apply_add_two_smul_eq_of_eventually_eq
    (hS.eventually_analyticAt.mono fun _ hy ↦ hy.differentiableAt) hS.fderiv.differentiableAt hC
    (eventually_regionActionIn_toTraceless_linkChart_eq L N K Ω U₀ A χ)).2
  rw [map_smul (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0), smul_smul,
    mul_inv_cancel₀ two_ne_zero, one_smul] at h
  exact eq_sub_of_add_eq h

/-- Said first: a REDUCTION; the premise `hJ`, that `J` is the first-order coefficient of the
region action of `Ω₀` at `U₀`, `dS(0) X = ∑_b ξ^d ½ tr (X(b) J(b))` ((3.11)–(3.12), PDF p. 392), is
named first and is not shown here; the premise (3.117) of
`towerBackgroundSystem_actionForm_sub_gradient` is discharged by
`fderiv_fderiv_regionActionIn_sub_regionGradientOp`. The system reads the inner bonds of `Ω₀`
(the print: bonds with at least one end point in `Ω₀`, CMP 96 (1984), 223, p. 224).

**(3.117) in the operators of the system of the new-average chart**:
`(A − Dλ, Δ(A − Dλ)) = (A, ΔA) − 𝔮_𝐉(A, λ)` for `towerBackgroundSystem L N K Ω U₀ J`. -/
theorem towerBackgroundSystem_actionForm_sub_gradient_of_fderiv_eq
    (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ)
    (hJ : ∀ X : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n,
      fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 X =
        ∑ b, ((levelSpacing L K ^ Fintype.card ι : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * ((X b : Matrix n n ℂ) * J b.1).trace))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (χ : ↥(Ω 0) → tracelessSubmodule n) :
    (towerBackgroundSystem L N K Ω U₀ J).actionForm
        (A - (towerBackgroundSystem L N K Ω U₀ J).gradient χ)
        (A - (towerBackgroundSystem L N K Ω U₀ J).gradient χ) =
      (towerBackgroundSystem L N K Ω U₀ J).actionForm A A -
        ((towerBackgroundSystem L N K Ω U₀ J).currentBondForm A χ +
          (towerBackgroundSystem L N K Ω U₀ J).currentSiteForm χ χ) :=
  towerBackgroundSystem_actionForm_sub_gradient L N K Ω U₀ J
    (fderiv_fderiv_regionActionIn_sub_regionGradientOp L N K Ω U₀) hJ A χ

/-- Said first: a REDUCTION; the premise `hJ` (`J` is the first-order coefficient of the region
action of `Ω₀` at `U₀`, (3.11)–(3.12), PDF p. 392) is named first and is not shown here; (3.117) is
discharged by `fderiv_fderiv_regionActionIn_sub_regionGradientOp`. The system reads the inner bonds
of `Ω₀` (the print: bonds with at least one end point in `Ω₀`, CMP 96 (1984), 223, p. 224).

**The identity (3.119) = (3.120)** (CMP 99b PDF p. 419): `Δ − Δ′_π[𝐉] = 𝖲ᵀ Δ 𝖲` for
`towerBackgroundSystem L N K Ω U₀ J`. -/
theorem towerBackgroundSystem_hessian_sub_currentOperator_eq_of_fderiv_eq
    (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ)
    (hJ : ∀ X : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n,
      fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 X =
        ∑ b, ((levelSpacing L K ^ Fintype.card ι : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * ((X b : Matrix n n ℂ) * J b.1).trace)) :
    (towerBackgroundSystem L N K Ω U₀ J).hessian -
        (towerBackgroundSystem L N K Ω U₀ J).currentOperator =
      pairingTranspose (towerBackgroundSystem L N K Ω U₀ J).bondWeight
          (towerBackgroundSystem L N K Ω U₀ J).bondWeight
          (towerBackgroundSystem L N K Ω U₀ J).gaugeComplement ∘ₗ
        (towerBackgroundSystem L N K Ω U₀ J).hessian ∘ₗ
          (towerBackgroundSystem L N K Ω U₀ J).gaugeComplement :=
  towerBackgroundSystem_hessian_sub_currentOperator_eq L N K Ω U₀ J
    (fderiv_fderiv_regionActionIn_sub_regionGradientOp L N K Ω U₀) hJ

/-- Said first: a REDUCTION; the premise `hJ` (`J` is the first-order coefficient of the region
action of `Ω₀` at `U₀`, (3.11)–(3.12), PDF p. 392) is named first and is not shown here; (3.117) is
discharged by `fderiv_fderiv_regionActionIn_sub_regionGradientOp`; `Δ'_a` is asked to be a unit,
and the separation of the domain sequence to be at least `1`. The system reads the inner bonds of
`Ω₀` (the print: bonds with at least one end point in `Ω₀`, CMP 96 (1984), 223, p. 224).

**The gauge invariance of `Δ − Δ′_π` under `λ ∈ N(Q′)`** (CMP 99b PDF p. 419):
`(Δ − Δ′_π[𝐉]) D χ = 0` for every `χ` with `Q′ χ = 0`, for `towerBackgroundSystem L N K Ω U₀ J`. -/
theorem towerBackgroundSystem_hessian_sub_currentOperator_apply_gradient_eq_zero_of_fderiv_eq
    (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ)
    (hJ : ∀ X : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n,
      fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 X =
        ∑ b, ((levelSpacing L K ^ Fintype.card ι : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * ((X b : Matrix n n ℂ) * J b.1).trace))
    {M : ℕ} {ϱ : ℝ} (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 ≤ ϱ)
    (hΔ : IsUnit (towerBackgroundSystem L N K Ω U₀ J).scalarOperator) :
    ∀ χ, (towerBackgroundSystem L N K Ω U₀ J).scalarMean χ = 0 →
      ((towerBackgroundSystem L N K Ω U₀ J).hessian -
          (towerBackgroundSystem L N K Ω U₀ J).currentOperator)
        ((towerBackgroundSystem L N K Ω U₀ J).gradient χ) = 0 :=
  towerBackgroundSystem_hessian_sub_currentOperator_apply_gradient_eq_zero L N K Ω U₀ J
    (fderiv_fderiv_regionActionIn_sub_regionGradientOp L N K Ω U₀) hJ hΩ hϱ hΔ

end LatticeGauge.LargeField
