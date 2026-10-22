/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Determinant
public import GibbsMeasure.Model.AbelianGauge.ImaginaryShift
public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive
public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetDeriv
public import GibbsMeasure.Mathlib.Analysis.Calculus.IteratedDeriv.LogJet
public import GibbsMeasure.Mathlib.Analysis.Complex.RealAxis

/-!
# The free chamber determinant ratio and its response coefficients

[PR1] §5.1: for a real probe connection `B` on the links of a finite quotient of `ℤ^{n+1}` and a
background link field `τ` (the boundary character), the **free determinant ratio**

  `N₀(t) = det (D^ch[τ e^{itB}] + m) / det (D^ch[τ] + m)`

(`chamberFreeRatio`; the chamber Dirac matrix `chamberDirac` contains the mass, its lattice mass
`m = M - (ρ/2) ∑ᵢ wᵢ`) is taken at complex `t` through the complex link field `τ e^{itB}`
(`probeLink`, `chamberDiracC`). Its logarithmic coefficients are
`a_ch = (log N₀)''(0)` (`secondChamberResponse`) and `b_ch = (log N₀)''''(0)`
(`quarticChamberResponse`).

## Main results

* `differentiable_chamberFreeRatio`: `N₀` is entire (Jacobi's formula `HasDerivAt.matrix_det`).
* `chamberFreeRatio_zero`: `N₀(0) = 1` for positive lattice mass (`isUnit_chamberDirac`:
  `Re 𝒟 ≥ m > 0`, [M] Lemma 2.10); `det_chamberDirac_fromBlocks_neg_pos`: for the doubled spins
  the chamber determinant is positive.
* `even_chamberFreeRatio`: `N₀(-t) = N₀(t)` for all complex `t`, for Hermitian spin matrices with
  a charge conjugation `V γ̄_μ V' = -γ_μ` and a real background `τ⁻¹ = τ`: on the real axis this is
  `det_chamberDirac_inv`, and the identity principle extends it (`Complex.eq_of_forall_ofReal_eq`).
* `chamberFreeRatio_ofReal_pos`: for `γ_μ = diag(σ_μ, -σ_μ)`, `N₀(t) > 0` for real `t`
  (`det 𝒟 = |det 𝒟_σ|²` and `𝒟_σ` is invertible).
* `conj_iteratedDeriv_chamberFreeRatio`: then the Taylor coefficients `c_k = N₀⁽ᵏ⁾(0)` are real.
* `iteratedDeriv_chamberFreeRatio_of_odd`, `iteratedDeriv_two_chamberFreeRatio`,
  `iteratedDeriv_four_chamberFreeRatio` ([PR1] (response-coefficient-relations)):
  `c_{2j+1} = 0`, `c₂ = a_ch`, `c₄ = b_ch + 3 c₂²` (`Function.Even.iteratedDeriv_two_clog_comp`,
  `Function.Even.iteratedDeriv_four_clog_comp`).
* `chamberResponse_trace_expansion` ([PR1] §5.1): with `G = 𝒟[τ]⁻¹`, the probe vertices
  `Dⱼ = ∂ᵗʲ 𝒟[τ e^{itB}]|₀` (`probeVertex`) and `Yⱼ = G Dⱼ`, `a_ch = Tr Y₂ - Tr Y₁²` and
  `b_ch = Tr Y₄ - 4 Tr Y₁Y₃ - 3 Tr Y₂² + 12 Tr Y₁²Y₂ - 6 Tr Y₁⁴` (Jacobi's formula and the resolvent
  derivatives `HasDerivAt.map_ringInverse_mul_third` of `Mathlib/Analysis/Matrix/LogDetDeriv`).
* `fromBlocks_pauli_one_mul_map_star_mul`, `isHermitian_fromBlocks_pauli`: the three-dimensional
  instance `γ_μ = diag(σ_μ, -σ_μ)`, `C = σ₂ ⊕ σ₂` ([LP1] §3.1).

The convergence bounds of [PR1] Theorem B, `|b_ch(η, R) - b_R(f)| ≤ C₁ η^{1/4}` and
`|b_R(f) - b(f)| ≤ C₂ e^{-m̄(R - D_β)}`, are not proved here.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), Theorem B `prop:response-fourth`, §5.1.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice*, §3.1.
* [M] the QED₃ manuscript, Lemma 2.10.
-/

@[expose] public section

noncomputable section

open Matrix Complex ComplexConjugate
open scoped ComplexOrder

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
  (B : CubicalCell X (Fin (n + 1)) 1 → ℝ)

/-- **The probe link field** `b ↦ τ_b e^{itB_b}` at complex `t`. -/
def probeLink (t : ℂ) : CubicalCell X (Fin (n + 1)) 1 → ℂ :=
  fun b ↦ (τ b : ℂ) * cexp (t * B b * I)

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
theorem probeLink_ofReal (t : ℝ) :
    probeLink τ B t = fun b ↦ (((τ * fun b ↦ Circle.exp (t * B b)) b : Circle) : ℂ) := by
  funext b
  simp only [probeLink, Pi.mul_apply, Circle.coe_mul, Circle.coe_exp, ofReal_mul]

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
theorem differentiable_probeLink (b : CubicalCell X (Fin (n + 1)) 1) :
    Differentiable ℂ fun t ↦ probeLink τ B t b :=
  (differentiable_const _).mul ((differentiable_id.mul_const _).mul_const _).cexp

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
theorem probeLink_ne_zero (t : ℂ) (b : CubicalCell X (Fin (n + 1)) 1) : probeLink τ B t b ≠ 0 :=
  mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _)

omit [Fintype X] [Fintype s] in
theorem differentiable_chamberDiracC_probeLink_apply
    (a a' : (X × SignedPerm (Fin (n + 1))) × s) :
    Differentiable ℂ fun t ↦ chamberDiracC p γ w ρ M (probeLink τ B t) a a' := by
  simp only [chamberDiracC, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    hoppingMatrix_apply]
  refine (differentiable_const _).sub (Differentiable.fun_sum fun i _ ↦ ?_)
  split_ifs
  · simp only [smul_eq_mul]
    refine Differentiable.mul ?_ (differentiable_const _)
    unfold bondPhaseC
    split_ifs
    · exact differentiable_probeLink τ B _
    · exact (differentiable_probeLink τ B _).inv fun t ↦ probeLink_ne_zero τ B t _
    · exact differentiable_const _
  · exact differentiable_const _

/-- **The free determinant ratio** ([PR1] §5.1):
`N₀(t) = det 𝒟[τ e^{itB}] / det 𝒟[τ]`. -/
def chamberFreeRatio (t : ℂ) : ℂ :=
  det (chamberDiracC p γ w ρ M (probeLink τ B t)) / det (chamberDirac p γ w ρ M τ)

/-- **The second logarithmic coefficient** `a_ch = (log N₀)''(0)`. -/
def secondChamberResponse : ℂ :=
  iteratedDeriv 2 (fun t ↦ log (chamberFreeRatio p γ w ρ M τ B t)) 0

/-- **The quartic logarithmic coefficient** `b_ch = (log N₀)''''(0)`. -/
def quarticChamberResponse : ℂ :=
  iteratedDeriv 4 (fun t ↦ log (chamberFreeRatio p γ w ρ M τ B t)) 0

/-- On the real axis the ratio is one of `U(1)` chamber determinants. -/
theorem chamberFreeRatio_ofReal (t : ℝ) :
    chamberFreeRatio p γ w ρ M τ B t =
      det (chamberDirac p γ w ρ M (τ * fun b ↦ Circle.exp (t * B b))) /
        det (chamberDirac p γ w ρ M τ) := by
  rw [chamberFreeRatio, probeLink_ofReal, chamberDiracC_coe]

/-- **`N₀` is entire.** -/
theorem differentiable_chamberFreeRatio : Differentiable ℂ (chamberFreeRatio p γ w ρ M τ B) := by
  intro z
  have hT : HasDerivAt (fun t ↦ chamberDiracC p γ w ρ M (probeLink τ B t))
      (fun i j ↦ deriv (fun t ↦ chamberDiracC p γ w ρ M (probeLink τ B t) i j) z) z :=
    hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦
      (differentiable_chamberDiracC_probeLink_apply p γ w ρ M τ B i j z).hasDerivAt
  exact hT.matrix_det.differentiableAt.div_const _

/-- **Positive lattice mass makes the chamber Dirac matrix invertible** ([M] Lemma 2.10):
`Re ⟨v, 𝒟 v⟩ ≥ m ‖v‖²` with `m = M - (ρ/2) ∑ᵢ wᵢ > 0`. -/
theorem isUnit_chamberDirac {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < M - ρ / 2 * ∑ i, w i)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) : IsUnit (chamberDirac p γ w ρ M u) :=
  isUnit_of_mul_re_dotProduct_le hm fun v ↦ by
    simpa using mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec p u w ρ M hγ hρ hw v

theorem det_chamberDirac_ne_zero {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < M - ρ / 2 * ∑ i, w i)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) : det (chamberDirac p γ w ρ M u) ≠ 0 :=
  ((isUnit_iff_isUnit_det _).1 (isUnit_chamberDirac p w ρ M hγ hρ hw hm u)).ne_zero

/-- **The doubled chamber determinant is positive** ([PR1] §5.1): for `γ_μ = diag(σ_μ, -σ_μ)`
and positive lattice mass, `det 𝒟 = |det 𝒟_σ|² > 0` for every `U(1)` link field. -/
theorem det_chamberDirac_fromBlocks_neg_pos {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    0 < det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u) := by
  rw [det_chamberDirac_fromBlocks_neg_eq_normSq p w ρ M u hσ]
  exact zero_lt_real.2 (normSq_pos.2 (det_chamberDirac_ne_zero p w ρ M hσ hρ hw hm u))

/-- **`N₀(0) = 1`** for positive lattice mass. -/
theorem chamberFreeRatio_zero {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < M - ρ / 2 * ∑ i, w i) :
    chamberFreeRatio p γ w ρ M τ B 0 = 1 := by
  rw [← ofReal_zero, chamberFreeRatio_ofReal]
  have h : (τ * fun b ↦ Circle.exp (0 * B b)) = τ := by
    funext b
    simp
  rw [h, div_self (det_chamberDirac_ne_zero p w ρ M hγ hρ hw hm τ)]

/-- **Evenness on the real axis** ([PR1] §5.1, charge conjugation `C 𝒟_Bᵀ C⁻¹ = 𝒟_{-B}`). -/
theorem chamberFreeRatio_neg_ofReal {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hC : ∀ μ, V * (γ μ).map star * V' = -γ μ) (hτ : τ⁻¹ = τ) (t : ℝ) :
    chamberFreeRatio p γ w ρ M τ B (-t) = chamberFreeRatio p γ w ρ M τ B t := by
  rw [← ofReal_neg, chamberFreeRatio_ofReal, chamberFreeRatio_ofReal]
  have h : (τ * fun b ↦ Circle.exp (-t * B b)) = (τ * fun b ↦ Circle.exp (t * B b))⁻¹ := by
    rw [mul_inv, hτ]
    congr 1
    funext b
    simp only [neg_mul, Circle.exp_neg, Pi.inv_apply]
  rw [h, det_chamberDirac_inv p w ρ M hγ hV hC]

/-- **`N₀` is even** on the whole complex plane ([PR1] §5.1). -/
theorem even_chamberFreeRatio {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hC : ∀ μ, V * (γ μ).map star * V' = -γ μ) (hτ : τ⁻¹ = τ) :
    (chamberFreeRatio p γ w ρ M τ B).Even := by
  have hN := differentiable_chamberFreeRatio p γ w ρ M τ B
  have h := Complex.eq_of_forall_ofReal_eq (hN.comp differentiable_neg) hN
    fun t ↦ chamberFreeRatio_neg_ofReal p w ρ M τ B hγ hV hC hτ t
  exact fun t ↦ congrFun h t

/-- **The odd Taylor coefficients vanish**: `c_{2j+1} = 0`. -/
theorem iteratedDeriv_chamberFreeRatio_of_odd {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hC : ∀ μ, V * (γ μ).map star * V' = -γ μ) (hτ : τ⁻¹ = τ) {k : ℕ} (hk : Odd k) :
    iteratedDeriv k (chamberFreeRatio p γ w ρ M τ B) 0 = 0 :=
  (even_chamberFreeRatio p w ρ M τ B hγ hV hC hτ).iteratedDeriv_eq_zero_of_odd hk

/-- **`c₂ = a_ch`** ([PR1] (response-coefficient-relations)). -/
theorem iteratedDeriv_two_chamberFreeRatio {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hC : ∀ μ, V * (γ μ).map star * V' = -γ μ) (hτ : τ⁻¹ = τ) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < M - ρ / 2 * ∑ i, w i) :
    iteratedDeriv 2 (chamberFreeRatio p γ w ρ M τ B) 0 = secondChamberResponse p γ w ρ M τ B :=
  ((even_chamberFreeRatio p w ρ M τ B hγ hV hC hτ).iteratedDeriv_two_clog_comp
    ((differentiable_chamberFreeRatio p γ w ρ M τ B).analyticAt 0)
    (chamberFreeRatio_zero p w ρ M τ B hγ hρ hw hm)).symm

/-- **`c₄ = b_ch + 3 c₂²`** ([PR1] (response-coefficient-relations)). -/
theorem iteratedDeriv_four_chamberFreeRatio {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hC : ∀ μ, V * (γ μ).map star * V' = -γ μ) (hτ : τ⁻¹ = τ) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < M - ρ / 2 * ∑ i, w i) :
    iteratedDeriv 4 (chamberFreeRatio p γ w ρ M τ B) 0 =
      quarticChamberResponse p γ w ρ M τ B +
        3 * iteratedDeriv 2 (chamberFreeRatio p γ w ρ M τ B) 0 ^ 2 := by
  rw [quarticChamberResponse,
    (even_chamberFreeRatio p w ρ M τ B hγ hV hC hτ).iteratedDeriv_four_clog_comp
      ((differentiable_chamberFreeRatio p γ w ρ M τ B).analyticAt 0)
      (chamberFreeRatio_zero p w ρ M τ B hγ hρ hw hm)]
  ring

/-! ### The trace expansion -/

omit [Fintype X] [Fintype s] in
/-- At `t = 0` the probe link field is the background: `𝒟[τ e^{i0B}] = 𝒟[τ]`. -/
theorem chamberDiracC_probeLink_zero :
    chamberDiracC p γ w ρ M (probeLink τ B 0) = chamberDirac p γ w ρ M τ := by
  have h := probeLink_ofReal τ B 0
  rw [ofReal_zero] at h
  rw [h, chamberDiracC_coe]
  congr 1
  funext b
  simp

omit [Fintype X] [Fintype s] in
/-- **`t ↦ 𝒟[τ e^{itB}]` is entire.** -/
theorem differentiable_chamberDiracC_probeLink [Finite X] [Finite s] :
    Differentiable ℂ fun t ↦ chamberDiracC p γ w ρ M (probeLink τ B t) := fun z ↦ by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite s
  exact differentiableAt_pi.2 fun i ↦ differentiableAt_pi.2 fun j ↦
    differentiable_chamberDiracC_probeLink_apply p γ w ρ M τ B i j z

/-- **The probe vertices** `D_j = ∂_t^j 𝒟[τ e^{itB}]|_{t=0}` ([PR1] §5.1). -/
noncomputable def probeVertex (j : ℕ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  deriv^[j] (fun t ↦ chamberDiracC p γ w ρ M (probeLink τ B t)) 0

section TraceExpansion

open scoped Matrix.Norms.Operator Ring
open Filter Topology

/-- **The trace expansion of the response coefficients** ([PR1] §5.1, QEO1 T03): with
`G = 𝒟[τ]⁻¹` and `Yⱼ = G Dⱼ`, `a_ch = Tr Y₂ - Tr Y₁²` and
`b_ch = Tr Y₄ - 4 Tr Y₁Y₃ - 3 Tr Y₂² + 12 Tr Y₁²Y₂ - 6 Tr Y₁⁴`. -/
theorem chamberResponse_trace_expansion {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) :
    secondChamberResponse p γ w ρ M τ B =
        trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 2) -
          trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1 *
            (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1) ∧
    quarticChamberResponse p γ w ρ M τ B =
        trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 4) -
          4 * trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1 *
            (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 3) -
          3 * trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 2 *
            (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 2) +
          12 * trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1 *
            (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1 *
            (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 2) -
          6 * trace (((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1) ^ 4) := by
  set T := fun t ↦ chamberDiracC p γ w ρ M (probeLink τ B t) with hTdef
  have hTd : Differentiable ℂ T := differentiable_chamberDiracC_probeLink p γ w ρ M τ B
  set T₁ := deriv T
  set T₂ := deriv T₁
  set T₃ := deriv T₂
  have hT₁d : Differentiable ℂ T₁ := hTd.deriv
  have hT₂d : Differentiable ℂ T₂ := hT₁d.deriv
  have hT₃d : Differentiable ℂ T₃ := hT₂d.deriv
  have hT : ∀ t, HasDerivAt T (T₁ t) t := fun t ↦ (hTd t).hasDerivAt
  have hT₁ : ∀ t, HasDerivAt T₁ (T₂ t) t := fun t ↦ (hT₁d t).hasDerivAt
  have hT₂ : ∀ t, HasDerivAt T₂ (T₃ t) t := fun t ↦ (hT₂d t).hasDerivAt
  have hT₃ : HasDerivAt T₃ (deriv T₃ 0) 0 := (hT₃d 0).hasDerivAt
  set c := det (chamberDirac p γ w ρ M τ)
  have hc : c ≠ 0 := det_chamberDirac_ne_zero p w ρ M hγ hρ hw hm τ
  set L := fun t ↦ log (chamberFreeRatio p γ w ρ M τ B t)
  have hN : ∀ t, chamberFreeRatio p γ w ρ M τ B t = det (T t) / c := fun t ↦ rfl
  have h0 : chamberFreeRatio p γ w ρ M τ B 0 ∈ slitPlane := by
    rw [chamberFreeRatio_zero p w ρ M τ B hγ hρ hw hm]
    exact one_mem_slitPlane
  have hslit : ∀ᶠ t in 𝓝 (0 : ℂ), chamberFreeRatio p γ w ρ M τ B t ∈ slitPlane :=
    (differentiable_chamberFreeRatio p γ w ρ M τ B).continuous.continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds h0)
  have hunit : ∀ t, chamberFreeRatio p γ w ρ M τ B t ∈ slitPlane → IsUnit (T t) := fun t ht ↦ by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    have := slitPlane_ne_zero ht
    rw [hN, hz, zero_div] at this
    exact this rfl
  set τc : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ →L[ℂ]
    ℂ := (traceLinearMap ((X × SignedPerm (Fin (n + 1))) × s) ℂ ℂ).toContinuousLinearMap
  have hτ : ∀ a b, τc (a * b) = τc (b * a) := fun a b ↦ trace_mul_comm a b
  have hτc : ∀ a, τc a = trace a := fun a ↦ rfl
  have hL : ∀ t, chamberFreeRatio p γ w ρ M τ B t ∈ slitPlane →
      HasDerivAt L (τc ((T t)⁻¹ʳ * T₁ t)) t := by
    intro t ht
    have hu := hunit t ht
    have hdet : det (T t) ≠ 0 := ((isUnit_iff_isUnit_det _).1 hu).ne_zero
    have hd := ((hT t).matrix_det_of_isUnit ((isUnit_iff_isUnit_det _).1 hu)).div_const c
    have hl := hd.clog (f := fun t ↦ det (T t) / c) ht
    convert hl using 1
    · rfl
    rw [hτc, ← nonsing_inv_eq_ringInverse]
    field_simp
  have hg₁ : ∀ t, chamberFreeRatio p γ w ρ M τ B t ∈ slitPlane →
      HasDerivAt (fun t ↦ τc ((T t)⁻¹ʳ * T₁ t))
        (τc ((T t)⁻¹ʳ * T₂ t - (T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₁ t)) t := fun t ht ↦
    τc.hasFDerivAt.comp_hasDerivAt t ((hT t).ringInverse_mul (hT₁ t) (hunit t ht))
  have hg₂ : ∀ t, chamberFreeRatio p γ w ρ M τ B t ∈ slitPlane →
      HasDerivAt (fun t ↦ τc ((T t)⁻¹ʳ * T₂ t - (T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₁ t))
        (τc ((T t)⁻¹ʳ * T₃ t) - 3 • τc ((T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₂ t) +
          2 • τc ((T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₁ t)) t := fun t ht ↦
    (hT t).map_ringInverse_mul_sub τc hτ (hT₁ t) (hT₂ t) (hunit t ht)
  have hg₃ := HasDerivAt.map_ringInverse_mul_third τc hτ (hT 0) (hT₁ 0) (hT₂ 0) hT₃
    (hunit 0 h0)
  have e₁ : deriv L =ᶠ[𝓝 0] fun t ↦ τc ((T t)⁻¹ʳ * T₁ t) :=
    hslit.mono fun t ht ↦ (hL t ht).deriv
  have e₂ : deriv (deriv L) =ᶠ[𝓝 0]
      fun t ↦ τc ((T t)⁻¹ʳ * T₂ t - (T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₁ t) :=
    e₁.deriv.trans (hslit.mono fun t ht ↦ (hg₁ t ht).deriv)
  have e₃ : deriv (deriv (deriv L)) =ᶠ[𝓝 0]
      fun t ↦ τc ((T t)⁻¹ʳ * T₃ t) - 3 • τc ((T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₂ t) +
        2 • τc ((T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₁ t * (T t)⁻¹ʳ * T₁ t) :=
    e₂.deriv.trans (hslit.mono fun t ht ↦ (hg₂ t ht).deriv)
  have hT0 : T 0 = chamberDirac p γ w ρ M τ := chamberDiracC_probeLink_zero p γ w ρ M τ B
  have hD : ∀ j, probeVertex p γ w ρ M τ B j = deriv^[j] T 0 := fun j ↦ rfl
  simp only [hD, Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [nonsing_inv_eq_ringInverse, ← hT0]
  constructor
  · rw [secondChamberResponse, iteratedDeriv_eq_iterate, Function.iterate_succ_apply',
      Function.iterate_one, e₂.eq_of_nhds, hτc, trace_sub]
  · rw [quarticChamberResponse, iteratedDeriv_eq_iterate, Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      e₃.deriv_eq]
    refine hg₃.deriv.trans ?_
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    rfl

theorem secondChamberResponse_eq_trace {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) :
    secondChamberResponse p γ w ρ M τ B =
      trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 2) -
        trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1 *
          (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1) :=
  (chamberResponse_trace_expansion p w ρ M τ B hγ hρ hw hm).1

theorem quarticChamberResponse_eq_trace {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) :
    quarticChamberResponse p γ w ρ M τ B =
      trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 4) -
        4 * trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1 *
          (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 3) -
        3 * trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 2 *
          (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 2) +
        12 * trace ((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1 *
          (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1 *
          (chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 2) -
        6 * trace (((chamberDirac p γ w ρ M τ)⁻¹ * probeVertex p γ w ρ M τ B 1) ^ 4) :=
  (chamberResponse_trace_expansion p w ρ M τ B hγ hρ hw hm).2

end TraceExpansion

/-! ### The doubled spin: positivity and real coefficients -/

/-- **`N₀ > 0` on the real axis** ([PR1] §5.1): for `γ_μ = diag(σ_μ, -σ_μ)` with Hermitian `σ`,
`det 𝒟 = |det 𝒟_σ|² > 0` for every `U(1)` link field. -/
theorem chamberFreeRatio_ofReal_pos {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) (t : ℝ) :
    0 < chamberFreeRatio p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ B t := by
  rw [chamberFreeRatio_ofReal, det_chamberDirac_fromBlocks_neg_eq_normSq p w ρ M _ hσ,
    det_chamberDirac_fromBlocks_neg_eq_normSq p w ρ M _ hσ, ← ofReal_div]
  exact zero_lt_real.2 (div_pos (normSq_pos.2 (det_chamberDirac_ne_zero p w ρ M hσ hρ hw hm _))
    (normSq_pos.2 (det_chamberDirac_ne_zero p w ρ M hσ hρ hw hm _)))

/-- **The Taylor coefficients are real**: `N₀` is entire and real on `ℝ`. -/
theorem conj_iteratedDeriv_chamberFreeRatio {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) (k : ℕ) :
    conj (iteratedDeriv k (chamberFreeRatio p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ B)
      0) = iteratedDeriv k (chamberFreeRatio p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ B)
        0 := by
  have h := Complex.conj_iteratedDeriv_ofReal (differentiable_chamberFreeRatio p _ w ρ M τ B)
    (fun t ↦ conj_eq_iff_im.2 (lt_def.1 (chamberFreeRatio_ofReal_pos p w ρ M τ B hσ hρ hw hm
      t)).2.symm) k 0
  rwa [ofReal_zero] at h

/-! ### Three dimensions: `γ_μ = diag(σ_μ, -σ_μ)`, `C = σ₂ ⊕ σ₂` -/

theorem isHermitian_fromBlocks_pauli (μ : Fin 3) :
    (fromBlocks (pauli μ) 0 0 (-pauli μ)).IsHermitian :=
  (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg

theorem fromBlocks_pauli_one_mul_self :
    fromBlocks (pauli 1) 0 0 (pauli 1) * fromBlocks (pauli 1) 0 0 (pauli 1) = 1 := by
  rw [fromBlocks_multiply]
  simp [pauli_one_mul_pauli_one, fromBlocks_one]

/-- **The charge conjugation `C = σ₂ ⊕ σ₂`** ([LP1] §3.1): `C γ̄_μ C = -γ_μ` for
`γ_μ = diag(σ_μ, -σ_μ)`. -/
theorem fromBlocks_pauli_one_mul_map_star_mul (μ : Fin 3) :
    fromBlocks (pauli 1) 0 0 (pauli 1) * (fromBlocks (pauli μ) 0 0 (-pauli μ)).map star *
      fromBlocks (pauli 1) 0 0 (pauli 1) = -fromBlocks (pauli μ) 0 0 (-pauli μ) := by
  rw [fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
  have h := pauli_one_mul_map_star_mul_pauli_one μ
  simp only [Complex.star_def] at h
  have hneg : (-pauli μ).map (starRingEnd ℂ) = -(pauli μ).map (starRingEnd ℂ) := by
    ext i j
    simp
  simp [hneg, h]

end AffineSignedPerm
