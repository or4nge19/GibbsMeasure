/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Covariant
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# The free-current insertions

At a background `U` with spacing `η`, transport `R_b ω = U(b) ω U(b)⋆` and covariant difference
`(D_U ω)(b) = η⁻¹ (R_b ω(b₊) - ω(b₋))` (`η⁻¹ • covariantDiffC`), the gauge transform of a bond
variable `A` by a gauge function `ω` has the second-order terms (T. Bałaban, CMP 99 (1985), 389,
(3.116); [CA] I:13688–13701)

  `c⁽¹⁾(A, ω)(b) = (i/2) [ω(b₋) + R_b ω(b₊), A(b)]` (`gaugeChartCross`),
  `c⁽²⁾(ω, ω)(b) = (2i)⁻¹ [ω(b₋), (D_U ω)(b)]` (`gaugeChartQuad`, polarised).

For a current `J`, a free link field (neither `current e proj ξ U` nor conserved), the insertions
are defined in [CA] I:13703–13709 by trace duality,
`⟨ω, 𝔧_J A⟩ = ⟨A, 𝔨_J ω⟩ = ⟨c⁽¹⁾(A, ω), J⟩` and `⟨ω₁, 𝔪_J ω₂⟩ = 2 ⟨c⁽²⁾(ω₁, ω₂), J⟩`. Their closed
forms (research note rs19 (R4-27)–(R4-28)) are the definitions here:

  `𝔨_J(ω)(b) = (i/2) [J(b), ω(b₋) + R_b ω(b₊)]` (`currentLinkInsertion`),
  `𝔧_J(A)(x) = (i/2) (∑_{b₋ = x} [A(b), J(b)] + ∑_{b₊ = x} R_b⁻¹ [A(b), J(b)])`
  (`currentSiteInsertion`),
  `𝔪_J = m₃ + D_Uᵀ m₄` (`currentGaugeInsertion`), `m₃(ω)(x) = (2i)⁻¹ ∑_{b₋ = x} [(D_U ω)(b), J(b)]`
  (`currentGaugeInsertionSite`), `m₄(ω)(b) = (2i)⁻¹ [J(b), ω(b₋)]` (`currentGaugeInsertionLink`),
  with `D_Uᵀ = η⁻¹` times the covariant cubical codifferential `covariantCodiff`.

## Main statements

For any additive `τ` with `τ (a b) = τ (b a)` (`τ = re tr` or `tr`), on a finite lattice:
* `sum_trace_gaugeChartCross_mul`: `⟨c⁽¹⁾(A, ω), J⟩ = ⟨A, 𝔨_J ω⟩`;
* `sum_trace_mul_currentSiteInsertion`: `⟨ω, 𝔧_J A⟩ = ⟨c⁽¹⁾(A, ω), J⟩`; so `𝔧_J = 𝔨_Jᵀ`
  (`sum_trace_mul_currentSiteInsertion_eq_sum_trace_mul_currentLinkInsertion`);
* `sum_trace_covariantDiffC_mul`: `D_Uᵀ` is the transpose of `D_U`;
* `sum_trace_mul_currentGaugeInsertion`: `⟨ω₁, 𝔪_J ω₂⟩ = 2 ⟨c⁽²⁾(ω₁, ω₂), J⟩`;
  `sum_trace_mul_currentGaugeInsertion_comm`: `𝔪_J` is symmetric.
* rs19 (R4-29) and [CA] I:13711–13715: `norm_currentSiteInsertion_le` (`|𝔧_J(A)| ≤ 2d |A| |J|`),
  `norm_currentLinkInsertion_le` (`|𝔨_J(ω)| ≤ 2 |ω| |J|`), `norm_currentGaugeInsertionSite_le`,
  `norm_currentGaugeInsertionLink_le`: the sup-norm forms of the [CA] weighted bounds, whose
  weights add, `(-1) + (-3) = (-4)` and `0 + (-3) = (-3)`.

The identification of `c⁽¹⁾ + c⁽²⁾` with the second-order term of
`(iη)⁻¹ log [e^{i ω(b₋)} e^{i η A(b)} e^{-i R_b ω(b₊)}]` (Baker–Campbell–Hausdorff) is
`LatticeGauge.exists_norm_linkChart_sub_gaugeChart_le` (`BackgroundField/GaugeChartExpansion`);
`gaugeChartQuad_self_eq` records the cancellation of the printed `η⁻¹` of (3.116).
-/

@[expose] public section

open Complex Finset CubicalCell CubicalCochain

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A]

/-- `‖⁅a, b⁆‖ ≤ 2 ‖a‖ ‖b‖` for the ring commutator of a normed ring. -/
theorem norm_lie_le {R : Type*} [NormedRing R] (a b : R) : ‖⁅a, b⁆‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := norm_mul_le a b
  have h₂ := norm_mul_le b a
  linarith [mul_comm ‖a‖ ‖b‖]

/-- `‖u⋆ a u‖ = ‖a‖` for a unitary `u` of a C⋆-algebra. -/
theorem norm_star_mul_mul_coe_unitary (u : unitary A) (a : A) :
    ‖star (u : A) * a * (u : A)‖ = ‖a‖ := by
  rw [← Unitary.coe_star, mul_assoc, CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]

/-! ### The second-order terms of the gauge chart -/

section Chart

variable (e : ι → X) (U : LatticeLink X ι → unitary A)

/-- **The cross term of the gauge chart** (T. Bałaban, CMP 99 (1985), 389, (3.116); [CA] I:13699):
`c⁽¹⁾(a, ω)(b) = (i/2) [ω(b₋) + R_b ω(b₊), a(b)]`, `R_b ω = U(b) ω U(b)⋆`. -/
noncomputable def gaugeChartCross (a : LatticeLink X ι → A) (ω : X → A) (l : LatticeLink X ι) :
    A :=
  (I / 2) • ⁅ω l.site + (U l : A) * ω (l.target e) * star (U l : A), a l⁆

/-- **The gauge term of the gauge chart**, polarised ([CA] I:13700–13703): `c⁽²⁾(ω₁, ω₂)(b)` is the
symmetric part of `(2i)⁻¹ [ω₁(b₋), (D_U ω₂)(b)]`, `D_U = η⁻¹ covariantDiffC`. -/
noncomputable def gaugeChartQuad (η : ℝ) (ω₁ ω₂ : X → A) (l : LatticeLink X ι) : A :=
  (4 * I)⁻¹ • (⁅ω₁ l.site, η⁻¹ • covariantDiffC e U ω₂ l⁆ +
    ⁅ω₂ l.site, η⁻¹ • covariantDiffC e U ω₁ l⁆)

theorem gaugeChartQuad_comm (η : ℝ) (ω₁ ω₂ : X → A) :
    gaugeChartQuad e U η ω₁ ω₂ = gaugeChartQuad e U η ω₂ ω₁ := by
  funext l
  simp only [gaugeChartQuad, add_comm]

/-- On the diagonal `c⁽²⁾(ω, ω)(b) = (2i)⁻¹ [ω(b₋), (D_U ω)(b)]` ([CA] I:13700). -/
theorem gaugeChartQuad_self (η : ℝ) (ω : X → A) (l : LatticeLink X ι) :
    gaugeChartQuad e U η ω ω l = (2 * I)⁻¹ • ⁅ω l.site, η⁻¹ • covariantDiffC e U ω l⁆ := by
  rw [gaugeChartQuad, ← two_smul ℂ, smul_smul, mul_inv, mul_inv]
  congr 1
  ring

/-- The commutator with the covariant difference sees only the transported value. -/
theorem lie_covariantDiffC (ω : X → A) (l : LatticeLink X ι) :
    ⁅ω l.site, covariantDiffC e U ω l⁆ =
      ⁅ω l.site, (U l : A) * ω (l.target e) * star (U l : A)⁆ := by
  simp only [covariantDiffC_apply, Ring.lie_def, mul_sub, sub_mul]
  abel

/-- **The printed form of (3.116)**: `c⁽²⁾(ω, ω)(b) = (2iη)⁻¹ [ω(b₋), R_b ω(b₊)]`; the apparent
`η⁻¹` cancels against `D_U` ([CA] I:13702, no negative power of `η`). -/
theorem gaugeChartQuad_self_eq (η : ℝ) (ω : X → A) (l : LatticeLink X ι) :
    gaugeChartQuad e U η ω ω l =
      (2 * I * η)⁻¹ • ⁅ω l.site, (U l : A) * ω (l.target e) * star (U l : A)⁆ := by
  rw [gaugeChartQuad_self, ← lie_covariantDiffC, Ring.lie_def, Ring.lie_def, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, ← mul_inv]

end Chart

/-! ### The insertions -/

section Insertion

variable (e : ι → X) (U : LatticeLink X ι → unitary A) (J : LatticeLink X ι → A)

/-- **The link insertion** ([CA] I:13706, rs19 (R4-27)):
`𝔨_J(ω)(b) = (i/2) [J(b), ω(b₋) + R_b ω(b₊)]`. -/
noncomputable def currentLinkInsertion : (X → A) →ₗ[ℂ] (LatticeLink X ι → A) where
  toFun ω l := (I / 2) • ⁅J l, ω l.site + (U l : A) * ω (l.target e) * star (U l : A)⁆
  map_add' ω ω' := by
    funext l
    simp only [Pi.add_apply, Ring.lie_def, mul_add, add_mul]
    module
  map_smul' c ω := by
    funext l
    simp only [Pi.smul_apply, RingHom.id_apply, Ring.lie_def, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul]
    module

/-- **The `m₄` part of the gauge insertion** (rs19 (R4-28)): `m₄(ω)(b) = (2i)⁻¹ [J(b), ω(b₋)]`. -/
noncomputable def currentGaugeInsertionLink : (X → A) →ₗ[ℂ] (LatticeLink X ι → A) where
  toFun ω l := (2 * I)⁻¹ • ⁅J l, ω l.site⁆
  map_add' ω ω' := by
    funext l
    simp only [Pi.add_apply, Ring.lie_def, mul_add, add_mul]
    module
  map_smul' c ω := by
    funext l
    simp only [Pi.smul_apply, RingHom.id_apply, Ring.lie_def, mul_smul_comm, smul_mul_assoc]
    module

variable [Fintype ι]

/-- **The site insertion** ([CA] I:13706, rs19 (R4-27)):
`𝔧_J(a)(x) = (i/2) ∑_μ ([a, J](x, μ) + R⁻¹ [a, J](x - e_μ, μ))`, the second sum over the links
`⟨x - e_μ, μ⟩` ending at `x`. -/
noncomputable def currentSiteInsertion : (LatticeLink X ι → A) →ₗ[ℂ] (X → A) where
  toFun a x := (I / 2) • ∑ μ, (⁅a ⟨x, μ⟩, J ⟨x, μ⟩⁆ +
    star (U ⟨x - e μ, μ⟩ : A) * ⁅a ⟨x - e μ, μ⟩, J ⟨x - e μ, μ⟩⁆ * (U ⟨x - e μ, μ⟩ : A))
  map_add' a a' := by
    funext x
    simp only [Pi.add_apply, ← smul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul]
    abel
  map_smul' c a := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    module

/-- **The `m₃` part of the gauge insertion** (rs19 (R4-28)):
`m₃(ω)(x) = (2i)⁻¹ ∑_μ [(D_U ω)(x, μ), J(x, μ)]`, `D_U = η⁻¹ covariantDiffC`. -/
noncomputable def currentGaugeInsertionSite (η : ℝ) : (X → A) →ₗ[ℂ] (X → A) where
  toFun ω x := (2 * I)⁻¹ • ∑ μ, ⁅η⁻¹ • covariantDiffC e U ω ⟨x, μ⟩, J ⟨x, μ⟩⁆
  map_add' ω ω' := by
    funext x
    simp only [map_add, Pi.add_apply, ← smul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [smul_add, Ring.lie_def, add_mul, mul_add]
    abel
  map_smul' c ω := by
    funext x
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc]
    module

variable [LinearOrder ι]

/-- **The gauge insertion** ([CA] I:13707, I:13716–13718; rs19 (R4-28)): `𝔪_J = m₃ + D_Uᵀ m₄`, with
`D_Uᵀ = η⁻¹` times the covariant cubical codifferential `covariantCodiff` of the adjoint transport
of `U` (`currentGaugeInsertion_apply`). -/
noncomputable def currentGaugeInsertion (η : ℝ) : (X → A) →ₗ[ℂ] (X → A) :=
  currentGaugeInsertionSite e U J η + (η⁻¹ : ℂ) • (LinearMap.funLeft ℂ A vertexEquiv ∘ₗ
    covariantCodiffₗ ℂ e (fun c ↦ (Unitary.conjStarAlgAut ℂ A
      (U (LatticeLink.equivCubicalCell.symm c))).toAlgEquiv.toLinearEquiv) 0 ∘ₗ
    LinearMap.funLeft ℂ A LatticeLink.equivCubicalCell.symm) ∘ₗ currentGaugeInsertionLink J

theorem currentGaugeInsertion_apply (η : ℝ) (ω : X → A) (x : X) :
    currentGaugeInsertion e U J η ω x = currentGaugeInsertionSite e U J η ω x +
      η⁻¹ • ∑ μ, (star (U ⟨x - e μ, μ⟩ : A) * currentGaugeInsertionLink J ω ⟨x - e μ, μ⟩ *
        (U ⟨x - e μ, μ⟩ : A) - currentGaugeInsertionLink J ω ⟨x, μ⟩) := by
  simp only [currentGaugeInsertion, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Pi.add_apply, Pi.smul_apply, LinearMap.funLeft_apply,
    covariantCodiffₗ_apply, covariantCodiff_zero_apply, LatticeLink.equivCubicalCell_symm_linkEquiv,
    ← Complex.coe_smul, Complex.ofReal_inv]
  rfl

end Insertion

/-! ### Summation over links -/

section LinkSum

variable [Fintype X] [Fintype ι] (e : ι → X)

/-- Summation over the incoming links: `∑_l f(l₊, l) = ∑_x ∑_μ f(x, ⟨x - e_μ, μ⟩)`. -/
theorem sum_link_target_eq {M : Type*} [AddCommMonoid M] (f : X → LatticeLink X ι → M) :
    ∑ l : LatticeLink X ι, f (l.target e) l = ∑ x, ∑ μ, f x ⟨x - e μ, μ⟩ := by
  rw [← (LatticeLink.equivProd (X := X) (ι := ι)).symm.sum_comp, Fintype.sum_prod_type, sum_comm,
    sum_comm (f := fun x μ ↦ f x ⟨x - e μ, μ⟩)]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [← (Equiv.subRight (e μ)).sum_comp]
  simp [LatticeLink.equivProd_symm_apply]

omit [AddCommGroup X] in
/-- Summation over the outgoing links: `∑_l f(l₋, l) = ∑_x ∑_μ f(x, ⟨x, μ⟩)`. -/
theorem sum_link_site_eq {M : Type*} [AddCommMonoid M] (f : X → LatticeLink X ι → M) :
    ∑ l : LatticeLink X ι, f l.site l = ∑ x, ∑ μ, f x ⟨x, μ⟩ := by
  rw [← (LatticeLink.equivProd (X := X) (ι := ι)).symm.sum_comp, Fintype.sum_prod_type]
  simp [LatticeLink.equivProd_symm_apply]

end LinkSum

/-! ### Trace duality -/

section Duality

variable {P F : Type*} [AddCommGroup P] [FunLike F A P] [AddMonoidHomClass F A P] (τ : F)
  (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
include hτ

/-- `τ ((c [s, a]) j) = τ (a (c [j, s]))`. -/
theorem trace_smul_lie_mul (c : ℂ) (s a j : A) : τ ((c • ⁅s, a⁆) * j) = τ (a * (c • ⁅j, s⁆)) := by
  have h : τ ((c • s) * (a * j)) = τ ((a * j) * (c • s)) := hτ _ _
  simp only [Ring.lie_def, smul_sub, sub_mul, mul_sub, map_sub, smul_mul_assoc, mul_smul_comm,
    mul_assoc] at h ⊢
  rw [h]

/-- `τ ((c [s, a]) j) = τ (s (c [a, j]))`. -/
theorem trace_smul_lie_mul' (c : ℂ) (s a j : A) : τ ((c • ⁅s, a⁆) * j) = τ (s * (c • ⁅a, j⁆)) := by
  have h : τ ((c • a) * (s * j)) = τ ((s * j) * (c • a)) := hτ _ _
  simp only [Ring.lie_def, smul_sub, sub_mul, mul_sub, map_sub, smul_mul_assoc, mul_smul_comm,
    mul_assoc] at h ⊢
  rw [h]

omit [AddCommGroup P] [AddMonoidHomClass F A P] in
/-- `τ (u a u⋆ b) = τ (a u⋆ b u)`. -/
theorem trace_conj_mul (u : unitary A) (a b : A) :
    τ ((u : A) * a * star (u : A) * b) = τ (a * (star (u : A) * b * (u : A))) :=
  calc τ ((u : A) * a * star (u : A) * b) = τ ((u : A) * (a * star (u : A) * b)) := by
        simp only [mul_assoc]
    _ = τ (a * star (u : A) * b * (u : A)) := hτ _ _
    _ = τ (a * (star (u : A) * b * (u : A))) := by simp only [mul_assoc]

variable [Fintype X] [Fintype ι] (e : ι → X) (U : LatticeLink X ι → unitary A)
  (J : LatticeLink X ι → A)

/-- **`𝔨_J` by trace duality** ([CA] I:13706): `⟨c⁽¹⁾(a, ω), J⟩ = ⟨a, 𝔨_J ω⟩`. -/
theorem sum_trace_gaugeChartCross_mul (a : LatticeLink X ι → A) (ω : X → A) :
    ∑ l, τ (gaugeChartCross e U a ω l * J l) = ∑ l, τ (a l * currentLinkInsertion e U J ω l) :=
  sum_congr rfl fun _ _ ↦ trace_smul_lie_mul τ hτ _ _ _ _

/-- **`𝔧_J` by trace duality** ([CA] I:13706): `⟨ω, 𝔧_J a⟩ = ⟨c⁽¹⁾(a, ω), J⟩`; with
`sum_trace_gaugeChartCross_mul`, `𝔧_J = 𝔨_Jᵀ`. -/
theorem sum_trace_mul_currentSiteInsertion (a : LatticeLink X ι → A) (ω : X → A) :
    ∑ x, τ (ω x * currentSiteInsertion e U J a x) =
      ∑ l, τ (gaugeChartCross e U a ω l * J l) := by
  have hl (l : LatticeLink X ι) : τ (gaugeChartCross e U a ω l * J l) =
      τ (ω l.site * ((I / 2) • ⁅a l, J l⁆)) +
        τ (ω (l.target e) * (star (U l : A) * ((I / 2) • ⁅a l, J l⁆) * (U l : A))) := by
    rw [gaugeChartCross, trace_smul_lie_mul' τ hτ, add_mul, map_add, trace_conj_mul τ hτ]
  simp only [hl, sum_add_distrib]
  rw [sum_link_site_eq (fun x l ↦ τ (ω x * ((I / 2) • ⁅a l, J l⁆))),
    sum_link_target_eq e (fun x l ↦
      τ (ω x * (star (U l : A) * ((I / 2) • ⁅a l, J l⁆) * (U l : A)))),
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [currentSiteInsertion, LinearMap.coe_mk, AddHom.coe_mk, smul_sum, mul_sum, map_sum,
    smul_add, mul_add, map_add, sum_add_distrib, mul_smul_comm, smul_mul_assoc]

/-- **`𝔧_J = 𝔨_Jᵀ`** ([CA] I:13706): `⟨ω, 𝔧_J a⟩ = ⟨a, 𝔨_J ω⟩`. -/
theorem sum_trace_mul_currentSiteInsertion_eq_sum_trace_mul_currentLinkInsertion
    (a : LatticeLink X ι → A) (ω : X → A) :
    ∑ x, τ (ω x * currentSiteInsertion e U J a x) =
      ∑ l, τ (a l * currentLinkInsertion e U J ω l) := by
  rw [sum_trace_mul_currentSiteInsertion τ hτ, sum_trace_gaugeChartCross_mul τ hτ]

/-- **The transpose of the covariant difference**: `⟨D_U ω, m⟩ = ⟨ω, D_Uᵀ m⟩` (unscaled), with
`(D_Uᵀ m)(x) = ∑_μ (R⁻¹ m(x - e_μ, μ) - m(x, μ))`. -/
theorem sum_trace_covariantDiffC_mul (ω : X → A) (m : LatticeLink X ι → A) :
    ∑ l, τ (covariantDiffC e U ω l * m l) = ∑ x, τ (ω x * ∑ μ,
      (star (U ⟨x - e μ, μ⟩ : A) * m ⟨x - e μ, μ⟩ * (U ⟨x - e μ, μ⟩ : A) - m ⟨x, μ⟩)) := by
  simp only [covariantDiffC_apply, sub_mul, map_sub, sum_sub_distrib, trace_conj_mul τ hτ]
  rw [sum_link_target_eq e (fun x l ↦ τ (ω x * (star (U l : A) * m l * (U l : A)))),
    sum_link_site_eq (fun x l ↦ τ (ω x * m l)), ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [mul_sum, mul_sub, map_sum, map_sub]

end Duality

section GaugeDuality

variable {P F : Type*} [AddCommGroup P] [FunLike F A P] [AddMonoidHomClass F A P] (τ : F)
  (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
include hτ

variable [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X) (U : LatticeLink X ι → unitary A)
  (J : LatticeLink X ι → A)

/-- **`𝔪_J` by trace duality** ([CA] I:13707, rs19 (R4-28)):
`⟨ω₁, 𝔪_J ω₂⟩ = 2 ⟨c⁽²⁾(ω₁, ω₂), J⟩`. -/
theorem sum_trace_mul_currentGaugeInsertion (η : ℝ) (ω₁ ω₂ : X → A) :
    ∑ x, τ (ω₁ x * currentGaugeInsertion e U J η ω₂ x) =
      2 • ∑ l, τ (gaugeChartQuad e U η ω₁ ω₂ l * J l) := by
  have hc : (2 : ℂ) * (4 * I)⁻¹ = (2 * I)⁻¹ := by
    rw [mul_inv, mul_inv]
    ring
  have hl (l : LatticeLink X ι) : 2 • τ (gaugeChartQuad e U η ω₁ ω₂ l * J l) =
      τ (ω₁ l.site * ((2 * I)⁻¹ • ⁅η⁻¹ • covariantDiffC e U ω₂ l, J l⁆)) +
        τ (covariantDiffC e U ω₁ l * (η⁻¹ • currentGaugeInsertionLink J ω₂ l)) := by
    rw [two_nsmul, ← map_add, ← add_mul, gaugeChartQuad, ← two_smul ℂ, smul_smul, hc, smul_add,
      add_mul, map_add, trace_smul_lie_mul' τ hτ, trace_smul_lie_mul τ hτ]
    congr 2
    simp only [currentGaugeInsertionLink, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc,
      mul_smul_comm]
    exact smul_comm _ _ _
  rw [smul_sum]
  simp only [hl, sum_add_distrib]
  rw [sum_link_site_eq (fun x l ↦
      τ (ω₁ x * ((2 * I)⁻¹ • ⁅η⁻¹ • covariantDiffC e U ω₂ l, J l⁆))),
    sum_trace_covariantDiffC_mul τ hτ e U, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [currentGaugeInsertion_apply, mul_add, map_add]
  congr 1
  · simp only [currentGaugeInsertionSite, LinearMap.coe_mk, AddHom.coe_mk, smul_sum, mul_sum,
      map_sum]
  · simp only [smul_sum, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- **`𝔪_J` is symmetric** for the trace pairing, since `c⁽²⁾` is ([CA] I:13707). -/
theorem sum_trace_mul_currentGaugeInsertion_comm (η : ℝ) (ω₁ ω₂ : X → A) :
    ∑ x, τ (ω₁ x * currentGaugeInsertion e U J η ω₂ x) =
      ∑ x, τ (ω₂ x * currentGaugeInsertion e U J η ω₁ x) := by
  rw [sum_trace_mul_currentGaugeInsertion τ hτ, sum_trace_mul_currentGaugeInsertion τ hτ,
    gaugeChartQuad_comm]

end GaugeDuality

open scoped Matrix.Norms.L2Operator in
/-- The trace hypothesis holds for `τ = re tr` on `M_n(ℂ)`: `𝔧_J = 𝔨_Jᵀ` for `U(n)`. -/
theorem sum_reTrace_mul_currentSiteInsertion {n : Type*} [Fintype n] [DecidableEq n]
    [Fintype X] [Fintype ι] (e : ι → X) (U : LatticeLink X ι → unitary (Matrix n n ℂ))
    (J a : LatticeLink X ι → Matrix n n ℂ) (ω : X → Matrix n n ℂ) :
    ∑ x, reTrace n (ω x * currentSiteInsertion e U J a x) =
      ∑ l, reTrace n (gaugeChartCross e U a ω l * J l) :=
  sum_trace_mul_currentSiteInsertion (reTrace n) reTrace_mul_comm e U J a ω

/-! ### Pointwise bounds -/

section Bounds

variable (e : ι → X) (U : LatticeLink X ι → unitary A) (J : LatticeLink X ι → A)

/-- **The link insertion is pointwise in `J`** (rs19 (R4-29)):
`‖𝔨_J(ω)(b)‖ ≤ ‖J(b)‖ (‖ω(b₋)‖ + ‖ω(b₊)‖)`. -/
theorem norm_currentLinkInsertion_le (ω : X → A) (l : LatticeLink X ι) :
    ‖currentLinkInsertion e U J ω l‖ ≤ ‖J l‖ * (‖ω l.site‖ + ‖ω (l.target e)‖) := by
  have h := norm_lie_le (J l) (ω l.site + (U l : A) * ω (l.target e) * star (U l : A))
  have hs : ‖ω l.site + (U l : A) * ω (l.target e) * star (U l : A)‖ ≤
      ‖ω l.site‖ + ‖ω (l.target e)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [← unitaryConj_apply, norm_unitaryConj_apply]
  simp only [currentLinkInsertion, LinearMap.coe_mk, AddHom.coe_mk]
  rw [norm_smul, show ‖(I / 2 : ℂ)‖ = 1 / 2 by simp]
  nlinarith [norm_nonneg (J l)]

/-- **[CA] I:13713**: `|𝔨_J(ω)| ≤ 2 |ω| |J|`. -/
theorem norm_currentLinkInsertion_le_of_le {w : ℝ} (ω : X → A) (hω : ∀ x, ‖ω x‖ ≤ w)
    (l : LatticeLink X ι) : ‖currentLinkInsertion e U J ω l‖ ≤ 2 * w * ‖J l‖ := by
  refine (norm_currentLinkInsertion_le e U J ω l).trans ?_
  nlinarith [norm_nonneg (J l), hω l.site, hω (l.target e)]

omit [AddCommGroup X] in
/-- **`m₄` is pointwise in `J`** (rs19 (R4-29)): `‖m₄(ω)(b)‖ ≤ ‖J(b)‖ ‖ω(b₋)‖`. -/
theorem norm_currentGaugeInsertionLink_le (ω : X → A) (l : LatticeLink X ι) :
    ‖currentGaugeInsertionLink J ω l‖ ≤ ‖J l‖ * ‖ω l.site‖ := by
  simp only [currentGaugeInsertionLink, LinearMap.coe_mk, AddHom.coe_mk]
  rw [norm_smul, show ‖(2 * I)⁻¹‖ = 1 / 2 by simp]
  nlinarith [norm_lie_le (J l) (ω l.site)]

variable [Fintype ι]

/-- **The site insertion is pointwise in `J`** (rs19 (R4-29)): `‖𝔧_J(a)(x)‖` is at most the sum of
`‖a(b)‖ ‖J(b)‖` over the `2 d` links `b` at `x`. -/
theorem norm_currentSiteInsertion_le (a : LatticeLink X ι → A) (x : X) :
    ‖currentSiteInsertion e U J a x‖ ≤
      ∑ μ, (‖a ⟨x, μ⟩‖ * ‖J ⟨x, μ⟩‖ + ‖a ⟨x - e μ, μ⟩‖ * ‖J ⟨x - e μ, μ⟩‖) := by
  simp only [currentSiteInsertion, LinearMap.coe_mk, AddHom.coe_mk]
  rw [norm_smul, show ‖(I / 2 : ℂ)‖ = 1 / 2 by simp]
  have h : ‖∑ μ, (⁅a ⟨x, μ⟩, J ⟨x, μ⟩⁆ + star (U ⟨x - e μ, μ⟩ : A) *
      ⁅a ⟨x - e μ, μ⟩, J ⟨x - e μ, μ⟩⁆ * (U ⟨x - e μ, μ⟩ : A))‖ ≤
      ∑ μ, 2 * (‖a ⟨x, μ⟩‖ * ‖J ⟨x, μ⟩‖ + ‖a ⟨x - e μ, μ⟩‖ * ‖J ⟨x - e μ, μ⟩‖) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun μ _ ↦ (norm_add_le _ _).trans ?_)
    rw [norm_star_mul_mul_coe_unitary]
    linarith [norm_lie_le (a ⟨x, μ⟩) (J ⟨x, μ⟩),
      norm_lie_le (a ⟨x - e μ, μ⟩) (J ⟨x - e μ, μ⟩)]
  rw [← mul_sum] at h
  linarith

/-- **[CA] I:13712**: `|𝔧_J(a)| ≤ 2 d |a| |J|`, `d = card ι`. -/
theorem norm_currentSiteInsertion_le_of_le {α j : ℝ} (a : LatticeLink X ι → A)
    (ha : ∀ l, ‖a l‖ ≤ α) (hJ : ∀ l, ‖J l‖ ≤ j) (x : X) :
    ‖currentSiteInsertion e U J a x‖ ≤ 2 * Fintype.card ι * α * j := by
  refine (norm_currentSiteInsertion_le e U J a x).trans ?_
  have hb (l : LatticeLink X ι) : ‖a l‖ * ‖J l‖ ≤ α * j :=
    mul_le_mul (ha l) (hJ l) (norm_nonneg _) ((norm_nonneg _).trans (ha l))
  calc ∑ μ, (‖a ⟨x, μ⟩‖ * ‖J ⟨x, μ⟩‖ + ‖a ⟨x - e μ, μ⟩‖ * ‖J ⟨x - e μ, μ⟩‖)
      ≤ ∑ _μ : ι, 2 * (α * j) := sum_le_sum fun μ _ ↦ by linarith [hb ⟨x, μ⟩, hb ⟨x - e μ, μ⟩]
    _ = 2 * Fintype.card ι * α * j := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring

/-- **`m₃` is pointwise in `J`** (rs19 (R4-29)):
`‖m₃(ω)(x)‖ ≤ ∑_μ ‖(D_U ω)(x, μ)‖ ‖J(x, μ)‖`. -/
theorem norm_currentGaugeInsertionSite_le (η : ℝ) (ω : X → A) (x : X) :
    ‖currentGaugeInsertionSite e U J η ω x‖ ≤
      ∑ μ, ‖η⁻¹ • covariantDiffC e U ω ⟨x, μ⟩‖ * ‖J ⟨x, μ⟩‖ := by
  simp only [currentGaugeInsertionSite, LinearMap.coe_mk, AddHom.coe_mk]
  rw [norm_smul, show ‖(2 * I)⁻¹‖ = 1 / 2 by simp]
  have h := norm_sum_le univ fun μ ↦ ⁅η⁻¹ • covariantDiffC e U ω ⟨x, μ⟩, J ⟨x, μ⟩⁆
  have h' : ∑ μ, ‖⁅η⁻¹ • covariantDiffC e U ω ⟨x, μ⟩, J ⟨x, μ⟩⁆‖ ≤
      ∑ μ, 2 * (‖η⁻¹ • covariantDiffC e U ω ⟨x, μ⟩‖ * ‖J ⟨x, μ⟩‖) :=
    sum_le_sum fun μ _ ↦ by linarith [norm_lie_le (η⁻¹ • covariantDiffC e U ω ⟨x, μ⟩) (J ⟨x, μ⟩)]
  rw [← mul_sum] at h'
  linarith

end Bounds

end LatticeGauge
