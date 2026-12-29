/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional
public import GibbsMeasure.Model.AbelianGauge.ReflectionPositivity
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxConfiguration
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffBound

/-!
# The chamber functional on insertions of Gaussian growth

The Grassmann functional `Z_𝕋[G] = ∫ e^{-‖F‖²/2} ∫dψ e^{-S} G` (`chamberFunctional`) on
insertions `G = ∑_S a_S ψ^S` whose coefficients grow at most like `C e^{(1/2 - ε) ‖F‖²}`,
`ε > 0`: the growth of the box observables ([QED3, eq:slab-box-growth], QED3.tex 31a47c5
L1484–1487) and of the upper class `𝒢⁺` ([LP1, eq:reg-upper-growth]). The Maxwell weight absorbs
the growth into the Gaussian `e^{-ε ‖F‖²}` (`integrable_exp_neg_mul_sum_sq_fieldStrength`).

* `berezin_exp_mul_eq_sum_repr`: the Berezin integral of `e^{-S} x` in the coefficients of `x`.
* `measurable_berezin_exp_mul_linkField`: continuous functions of the link field are measurable.
* `integrable_berezin_of_norm_repr_le`: the integrand of an insertion of Gaussian growth with
  measurable coefficients is integrable for the Maxwell measure.
* `tendsto_chamberFunctional_of_tendsto_repr`: **dominated convergence** — if the coefficients of
  `G_i` converge pointwise to those of `G` along a countably generated filter, all `G_i` with
  measurable coefficients of one growth bound `C e^{(1/2 - ε) ‖F‖²}`, then `Z_𝕋[G_i] → Z_𝕋[G]`.

## References

* [QED3] the QED₃ manuscript (`QED3/QED3.tex`, 31a47c5), §`subsec:slab-local`.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.3 `eq:reg-upper-growth`.
-/

@[expose] public section

open MeasureTheory Filter Topology CubicalCochain CubicalCell Matrix AffineSignedPerm
  ExteriorAlgebra Real

namespace ExteriorAlgebra

variable {α I : Type*} [LinearOrder I]

/-- **Unit-weight coefficient norm from a coefficient bound**: `‖x‖₁ ≤ 2^{|I|} B` for
`|x_S| ≤ B`. -/
theorem weightedCoeffNorm_le_card_mul [Fintype I] {x : ExteriorAlgebra ℂ (I → ℂ)} {B : ℝ}
    (h : ∀ S, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖ ≤ B) :
    weightedCoeffNorm (Pi.basisFun ℂ I) (fun _ ↦ 1) x ≤ Fintype.card (Finset I) * B := by
  rw [weightedCoeffNorm]
  simp only [Finset.prod_const_one, mul_one]
  refine (Finset.sum_le_sum fun S _ ↦ h S).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

variable [Finite I]

/-- **The coefficients of an indicator** are the indicator of the coefficients. -/
theorem repr_indicator_apply (A : Set α) (Ψ : α → ExteriorAlgebra ℂ (I → ℂ)) (a : α)
    (S : Finset I) :
    (Pi.basisFun ℂ I).ExteriorAlgebra.repr (A.indicator Ψ a) S =
      A.indicator (fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (Ψ a) S) a := by
  by_cases h : a ∈ A <;> simp [h]

theorem norm_repr_indicator_le (A : Set α) (Ψ : α → ExteriorAlgebra ℂ (I → ℂ)) (a : α)
    (S : Finset I) :
    ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (A.indicator Ψ a) S‖ ≤
      ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (Ψ a) S‖ := by
  rw [repr_indicator_apply]
  by_cases h : a ∈ A
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

theorem measurable_repr_indicator [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A)
    {Ψ : α → ExteriorAlgebra ℂ (I → ℂ)}
    (hΨ : ∀ S, Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (Ψ a) S) (S : Finset I) :
    Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (A.indicator Ψ a) S := by
  simp only [repr_indicator_apply]
  exact (hΨ S).indicator hA

end ExteriorAlgebra

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The truncation sets exhaust**: for finitely many real coordinates `v a`, every `a` lies in
`{a | ∀ i, |v a i| ≤ R}` for all large `R`. -/
theorem eventually_forall_abs_le {α ι : Type*} [Finite ι] (v : α → ι → ℝ) (a : α) :
    ∀ᶠ R : ℕ in atTop, ∀ i, |v a i| ≤ R :=
  eventually_all.2 fun i ↦ (eventually_ge_atTop ⌈|v a i|⌉₊).mono fun _ hR ↦
    (Nat.le_ceil _).trans (Nat.cast_le.2 hR)

theorem measurableSet_forall_abs_le {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {v : α → ι → ℝ} (hv : ∀ i, Measurable fun a ↦ v a i) (R : ℝ) :
    MeasurableSet {a | ∀ i, |v a i| ≤ R} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (continuous_abs.measurable.comp (hv i)) measurable_const

omit [AddCommGroup X] [DecidableEq X] [DecidableEq s] in
/-- **The Berezin integral in the coefficients**: `∫dψ e^{-S} x = ∑_S x_S ∫dψ e^{-S} ψ^S`. -/
theorem berezin_exp_mul_eq_sum_repr (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm A) * x) =
      ∑ S, (Pi.basisFun ℂ _).ExteriorAlgebra.repr x S * berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm A) * (Pi.basisFun ℂ _).ExteriorAlgebra S) := by
  conv_lhs => rw [← (Pi.basisFun ℂ _).ExteriorAlgebra.sum_repr x]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]

/-- **The Berezin integrals of a fixed element are measurable** in the configuration. -/
theorem measurable_berezin_exp_mul_linkField
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
        (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * x) := by
  have hG : Continuous fun v : CubicalCell X (Fin (n + 1)) 1 → AddCircle r ↦
      berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
        (gaussianForm (chamberDirac p γ w ρ M (τ * fun b ↦ (v b).toCircle))) * x) :=
    (continuous_berezin_exp_gaussianForm_mul x).comp ((continuous_chamberDirac p γ w ρ M).comp
      (continuous_const.mul (continuous_pi fun b ↦
        AddCircle.continuous_toCircle.comp (continuous_apply b))))
  exact hG.measurable.comp measurable_phase

/-- **Measurable coefficients give a measurable Berezin integral** `∫dψ e^{-S} G(c)`. -/
theorem measurable_berezin_exp_mul_of_repr
    {G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hm : ∀ S, Measurable fun c ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (G c) S) :
    Measurable fun c ↦ (exp (-(∑ σ, fieldStrength _ r 1 c σ ^ 2) / 2) : ℂ) *
      berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G c) := by
  have h : (fun c ↦ berezin (Pi.basisFun ℂ _)
      (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G c)) =
      fun c ↦ ∑ S, (Pi.basisFun ℂ _).ExteriorAlgebra.repr (G c) S * berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
          (Pi.basisFun ℂ _).ExteriorAlgebra S) :=
    funext fun c ↦ berezin_exp_mul_eq_sum_repr _ _
  refine (Complex.measurable_ofReal.comp (measurable_maxwellWeight p r)).mul ?_
  rw [h]
  exact Finset.measurable_sum _ fun S _ ↦
    (hm S).mul (measurable_berezin_exp_mul_linkField p γ w ρ M τ _)

/-- **The integrand of an insertion of Gaussian growth is dominated** by `e^{-ε ‖F‖²}`: for
`|x_S(c)| ≤ C e^{(1/2 - ε) ‖F‖²}`, `‖e^{-‖F‖²/2} ∫dψ e^{-S} x(c)‖ ≤ (∑_S K_S) C e^{-ε ‖F‖²}`,
`K_S` the bounds of `∫dψ e^{-S(u)} ψ^S` over the torus of link fields. -/
theorem exists_norm_integrand_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {C ε : ℝ} (x : ExteriorAlgebra ℂ
        (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
      (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1),
      (∀ S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr x S‖ ≤
        C * exp ((1 / 2 - ε) * ∑ σ, fieldStrength _ r 1 c σ ^ 2)) →
      ‖(exp (-(∑ σ, fieldStrength _ r 1 c σ ^ 2) / 2) : ℂ) * berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * x)‖ ≤
        K * (C * exp (-(ε * ∑ σ, fieldStrength _ r 1 c σ ^ 2))) := by
  choose K hK using fun S ↦ exists_norm_berezin_exp_gaussianForm_chamberDirac_mul_le p γ w ρ M
    ((Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)).ExteriorAlgebra S)
  have hK0 : ∀ S, 0 ≤ K S := fun S ↦ (norm_nonneg _).trans (hK S 1)
  refine ⟨∑ S, K S, Finset.sum_nonneg fun S _ ↦ hK0 S, fun {C ε} x c hx ↦ ?_⟩
  set Q := ∑ σ, fieldStrength _ r 1 c σ ^ 2
  have hE : exp (-Q / 2) * (C * exp ((1 / 2 - ε) * Q)) = C * exp (-(ε * Q)) := by
    rw [mul_left_comm, ← exp_add]
    ring_nf
  have hQ : ∀ S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr x S‖ * ‖berezin (Pi.basisFun ℂ _)
      (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (Pi.basisFun ℂ _).ExteriorAlgebra S)‖ ≤ K S * (C * exp ((1 / 2 - ε) * Q)) := fun S ↦ by
    rw [mul_comm (K S)]
    exact mul_le_mul (hx S) (hK S _) (norm_nonneg _) ((norm_nonneg _).trans (hx S))
  rw [berezin_exp_mul_eq_sum_repr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
    ← hE, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [norm_mul, mul_left_comm (K S)]
  exact mul_le_mul_of_nonneg_left (hQ S) (exp_pos _).le

/-- **Integrability for insertions of Gaussian growth**: if the coefficients of `G` are measurable
and `|G_S(c)| ≤ C e^{(1/2 - ε) ‖F‖²}`, `ε > 0`, then `e^{-‖F‖²/2} ∫dψ e^{-S} G` is integrable. -/
theorem integrable_maxwellWeight_mul_berezin_of_norm_repr_le (hr : 0 < r)
    {G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hm : ∀ S, Measurable fun c ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (G c) S)
    {C ε : ℝ} (hε : 0 < ε)
    (hb : ∀ c S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (G c) S‖ ≤
      C * exp ((1 / 2 - ε) * ∑ σ, fieldStrength _ r 1 c σ ^ 2)) :
    Integrable fun c ↦ (exp (-(∑ σ, fieldStrength _ r 1 c σ ^ 2) / 2) : ℂ) *
      berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G c) := by
  obtain ⟨K, -, hK⟩ := exists_norm_integrand_le p γ w ρ M τ (r := r)
  refine (((integrable_exp_neg_mul_sum_sq_fieldStrength hε hr).const_mul C).const_mul K).mono'
    (measurable_berezin_exp_mul_of_repr p γ w ρ M τ hm).aestronglyMeasurable
    (ae_of_all _ fun c ↦ hK (G c) c (hb c))

/-- **Integrability for the Maxwell measure** (the hypothesis of `chamberFunctional_add`) for
insertions of Gaussian growth with measurable coefficients. -/
theorem integrable_berezin_of_norm_repr_le (hr : 0 < r)
    {G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hm : ∀ S, Measurable fun c ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (G c) S)
    {C ε : ℝ} (hε : 0 < ε)
    (hb : ∀ c S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (G c) S‖ ≤
      C * exp ((1 / 2 - ε) * ∑ σ, fieldStrength _ r 1 c σ ^ 2)) :
    Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G c))
        (maxwellMeasure p r) := by
  rw [maxwellMeasure, integrable_withDensity_iff_integrable_smul'
    (f := fun c ↦ ENNReal.ofReal (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)))
    (ENNReal.measurable_ofReal.comp (measurable_maxwellWeight p r))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_maxwellWeight_mul_berezin_of_norm_repr_le p γ w ρ M τ hr hm hε hb).congr
    (ae_of_all _ fun c ↦ ?_)
  simp only [neg_neg, ENNReal.toReal_ofReal (exp_pos _).le, Complex.real_smul]

/-- **Dominated convergence for the chamber functional** ([QED3, §subsec:slab-local], the limit
of truncated insertions of growth eq:slab-box-growth, QED3.tex 31a47c5 L1484–1487): if the
coefficients of `G_i` are measurable, of one Gaussian growth `|G_{i,S}(c)| ≤ C e^{(1/2 - ε) ‖F‖²}`,
`ε > 0`, eventually along a countably generated filter, and converge pointwise to those of `G`,
then `Z_𝕋[G_i] → Z_𝕋[G]`. -/
theorem tendsto_chamberFunctional_of_tendsto_repr (hr : 0 < r) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {G : ι → Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    {G₀ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hm : ∀ᶠ i in l, ∀ S, Measurable fun c ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (G i c) S)
    {C ε : ℝ} (hε : 0 < ε)
    (hb : ∀ᶠ i in l, ∀ c S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (G i c) S‖ ≤
      C * exp ((1 / 2 - ε) * ∑ σ, fieldStrength _ r 1 c σ ^ 2))
    (hlim : ∀ c S, Tendsto (fun i ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (G i c) S) l
      (𝓝 ((Pi.basisFun ℂ _).ExteriorAlgebra.repr (G₀ c) S))) :
    Tendsto (fun i ↦ chamberFunctional p γ w ρ M τ r (G i)) l
      (𝓝 (chamberFunctional p γ w ρ M τ r G₀)) := by
  obtain ⟨K, -, hK⟩ := exists_norm_integrand_le p γ w ρ M τ (r := r)
  simp only [chamberFunctional_eq_integral]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun c ↦ K * (C * exp (-(ε * ∑ σ, fieldStrength _ r 1 c σ ^ 2)))) ?_ ?_ ?_ ?_
  · filter_upwards [hm] with i hi
    exact (measurable_berezin_exp_mul_of_repr p γ w ρ M τ hi).aestronglyMeasurable
  · filter_upwards [hb] with i hi
    exact ae_of_all _ fun c ↦ hK (G i c) c (hi c)
  · exact ((integrable_exp_neg_mul_sum_sq_fieldStrength hε hr).const_mul C).const_mul K
  · refine ae_of_all _ fun c ↦ ?_
    have h : ∀ x, berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * x) =
        ∑ S, (Pi.basisFun ℂ _).ExteriorAlgebra.repr x S * berezin (Pi.basisFun ℂ _)
          (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
            (Pi.basisFun ℂ _).ExteriorAlgebra S) := fun x ↦ berezin_exp_mul_eq_sum_repr _ x
    rw [h (G₀ c)]
    exact (tendsto_const_nhds.mul (tendsto_finsetSum _ fun S _ ↦ (hlim c S).mul_const _)).congr
      fun i ↦ by rw [h (G i c)]

end AbelianGauge
