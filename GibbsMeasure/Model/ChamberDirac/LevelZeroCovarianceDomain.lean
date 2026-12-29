/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroTranspose
public import GibbsMeasure.Model.ChamberDirac.LevelZeroDomain

/-!
# The level-zero covariance near local pure gauges

FBM1 §4.3 at `k = 0` (QED3.tex 31a47c5 eq:local-level-zero-families, l.7757–7767, and
l.7768–7771: "At `s = 1` these are the exact operators; … The exponential formulas for the
averaging phases and prop:weakened-polymer-propagators give analyticity on the same domains", with
prop:weakened-polymer-propagators l.7543–7545: the weakened operators are "analytic in `A` for each
fixed parameter value, including boundary values") at FBM1's level-zero objects: the link field
`z = e^{i q A}` (`expLinkC`) and the phases `e^{i q τ₁ A}` of `P_L`
(`expPhaseC q (nestedPhaseMap p L 1 lift)`), for connections `A` within `θ₁` of a real `A₀` that is
within `θ₀` of local pure gauges `dν_k` on the `L`-blocks meeting the enlarged cubes (the data of
`norm_sub_le_of_expLinkC_levelZeroData` at `j = 1`).

* `norm_bondPhaseC_inv_expLinkC_le`: the bond phases of `z⁻¹ = e^{-i q A}` (the reversed bonds
  read by the left walks) have modulus at most `e^𝔦` when `|q Im A| ≤ 𝔦`.
* `analyticOnNhd_interior_levelZeroPolymerKernel_apply`: Osgood's lemma for an entry of a
  level-zero polymer propagator along data that are entire on complex lines and satisfy the local
  conclusions of `exists_levelZeroPolymerKernel_spec` on a set `D`.
* `exists_analyticOnNhd_levelZeroCovariance_interior`: **the entries of `Γ_0(s, A)` are analytic
  in `A` for every fixed `s`** on the interior of the reference ball `‖A - A₀‖ ≤ θ₁` (the `k = 0`
  form of `analyticOnNhd_weakenedCovariance_interior`): the right walks by
  `exists_levelZeroPolymerKernel_spec`, the left ones by transposition
  (`levelZeroPolymerKernelLeft_eq_transpose`) and the same spec at `-γ_μᵀ`, `Γᵀ`, `z⁻¹`, `φ_L⁻¹`
  (`levelZeroData_inv`).
* `exists_levelZeroCovariance_one_eq_inv_of_gauge`: **`Γ_0(1, A) = F_0(A)⁻¹`** on the reference
  ball at FBM1's level-zero objects, with no hypothesis on the reversed bonds (at `z = e^{i q A}`
  both orientations obey `|z^{±1}| ≤ e^{|q| θ₁}`).

## References

* QED3.tex (31a47c5), FBM1 §4.1–4.3 (l.7522–7614) and eq:local-level-zero-families
  (l.7757–7771).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

section Bond

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- **The reversed bond phases of a complex connection**: the bond phases of the inverse link
field `(e^{i q A})⁻¹ = e^{-i q A}` have modulus at most `e^𝔦` when `|q Im A| ≤ 𝔦`
(`norm_bondPhaseC_expLinkC_le` at `-A`, `expLinkC_neg`). -/
theorem norm_bondPhaseC_inv_expLinkC_le (p : (Fin (n + 1) → ℤ) →+ X) (q : ℝ)
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) {𝔦 : ℝ} (h𝔦 : 0 ≤ 𝔦)
    (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ‖bondPhaseC p (expLinkC q A)⁻¹ x i‖ ≤ Real.exp 𝔦 := by
  rw [← expLinkC_neg]
  exact norm_bondPhaseC_expLinkC_le p q (-A) h𝔦 (fun l ↦ by
    rw [Pi.neg_apply, Complex.neg_im, mul_neg, norm_neg]
    exact hIm l) x i

end Bond

section Osgood

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (sc : ℕ)

/-- **Osgood's lemma for the level-zero polymer propagators** (the argument of
`analyticOnNhd_weakenedCovariance_interior` at `k = 0`): for data `A ↦ (z(A), φ_L(A))` of nowhere
vanishing link fields and unit phases that are entire on every complex line, with invertible local
operators, majorants of the local pieces and defects at most `C` and `q_d < 1`, and a polymer
propagator `S_{0,y}(Z)` of weighted row norm at most `C_b` (weights `≥ 1`) at every point of a
set `D`, every entry of `S_{0,y}(Z)(z(A), φ_L(A))` is analytic on the interior of `D`
(`differentiableOn_levelZeroPolymerKernel_apply` on the complex lines inside `D`,
`analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul`). -/
theorem analyticOnNhd_interior_levelZeroPolymerKernel_apply
    {D : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)}
    {u : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) →
      CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φL : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) →
      (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ A V l, Differentiable ℂ fun t : ℂ ↦ u (A + t • V) l) (hu0 : ∀ A l, u A l ≠ 0)
    (hφL : ∀ A V v, Differentiable ℂ fun t : ℂ ↦ (φL (A + t • V) v : ℂ)) (y : ℝ)
    (hloc : ∀ A ∈ D, ∀ k : Fin (n + 1) → ZMod K, IsUnit (levelZeroLocalOperator γ w ρ p β ℓ M Γ
      bL (3 * (sc / ℓ) / 2) sc (u A) (φL A) y k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω1 : ∀ i j, 1 ≤ ω i j) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C qd : ℝ≥0}
    (hP : ∀ A ∈ D, weightedRowNorm ω (∑ k : Fin (n + 1) → ZMod K,
      (levelZeroPiece γ w ρ p β ℓ M Γ bL sc (u A) (φL A) y k).map (‖·‖)) ≤ C)
    (hT : ∀ A ∈ D, weightedRowNorm ω (∑ k : Fin (n + 1) → ZMod K,
      (levelZeroDefect γ w ρ p β ℓ M Γ bL sc (u A) (φL A) y k).map (‖·‖)) ≤ qd) (hq : qd < 1)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {Cb : ℝ} (hb : ∀ A ∈ D, (weightedRowNorm ω
      (levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc (u A) (φL A) X' Z y) : ℝ) ≤ Cb)
    (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    AnalyticOnNhd ℂ
      (fun A ↦ levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc (u A) (φL A) X' Z y a b)
      (interior D) := by
  refine analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul
    (fun A hA ↦ le_trans ?_ (hb A hA)) fun A V U hU hAU ↦ ?_
  · have h : ‖levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc (u A) (φL A) X' Z y a b‖₊ ≤
        weightedRowNorm ω (levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc (u A) (φL A) X' Z y) :=
      (le_mul_of_one_le_left (by positivity) (hω1 a b)).trans (mul_nnnorm_le_weightedRowNorm a b)
    exact_mod_cast h
  · exact differentiableOn_levelZeroPolymerKernel_apply γ w ρ p β ℓ M Γ bL sc hU
      (u := fun t ↦ u (A + t • V)) (φL := fun t ↦ φL (A + t • V))
      (fun l ↦ (hu A V l).differentiableOn) (fun t _ l ↦ hu0 _ l)
      (fun v ↦ (hφL A V v).differentiableOn) y (fun t ht ↦ hloc _ (hAU t ht))
      (fun i j ↦ (zero_lt_one.trans_le (hω1 i j)).ne') hωm (fun t ht ↦ hP _ (hAU t ht))
      (fun t ht ↦ hT _ (hAU t ht)) hq X' Z a b

end Osgood

section Covariance

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The level-zero covariance is analytic in the connection near local pure gauges** (the `k = 0`
form of `analyticOnNhd_weakenedCovariance_interior`; FBM1 §4.3 at `k = 0`, QED3.tex 31a47c5
l.7768–7771, "the exponential formulas for the averaging phases and
prop:weakened-polymer-propagators give analyticity on the same domains", with l.7543–7545,
"analytic in `A` for each fixed parameter value, including boundary values"; reduction to the
local gauges, the reference form of `exists_levelZero_localDeterminantZero_of_gauge`): there are
constants `G₀`, `C_V`, `C_C` (uniform in `γ₅`) such that, at FBM1's level-zero objects — the link
field `e^{i q A}` and the phases `e^{i q τ₁ A}` of `P_L` (`nestedPhaseMap p L 1 lift`) — for a real
connection `A₀` within `θ₀` of local pure gauges `dν_k` on the `L`-blocks meeting the enlarged
cubes, under `2 |q| (n + 1) L θ₁ ≤ 1`, `C_V |q| (n + 1) L (θ₀ + 2 θ₁) G₀ ≤ 1/2` and
`2^(n+3) C_C G₀ ≤ s_c`, for EVERY parameter `s : κ' → ℂ` every entry of `Γ_0(s, A)` is analytic
in `A` on the interior of `{A | ‖A - A₀‖ ≤ θ₁}`. Proof: `Γ_0(s) = ∑_Z s^Z (S_{0,0}(Z) +
S'_{0,0}(Z)) / 2`; each entry of the right propagators is analytic by Osgood's lemma
(`analyticOnNhd_interior_levelZeroPolymerKernel_apply` with the conclusions of
`exists_levelZeroPolymerKernel_spec` at `r = 1`, the data hypotheses being
`norm_sub_le_of_expLinkC_levelZeroData`), and the left ones are the transposed right ones of
`-γ_μᵀ`, `Γᵀ`, `e^{-i q A}`, `e^{-i q τ₁ A}` (`levelZeroPolymerKernelLeft_eq_transpose`,
`levelZeroData_inv`, `norm_bondPhaseC_inv_expLinkC_le`). -/
theorem exists_analyticOnNhd_levelZeroCovariance_interior (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks L β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L ∣ sc → Odd (sc / L) → 3 * sc + L ≤ N →
      4 * L < sc → (2 : ℝ) ^ (n + 3) * CC * G₀ ≤ sc →
      ∀ (q : ℝ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ), (∀ x, p (lift x) = x) →
      (∀ x x', β x = β x' → blockIndex L (lift x) = blockIndex L (lift x')) →
      (∀ z x, blockIndex L z = blockIndex L (lift x) → β (p z) = β x) →
      ∀ (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      2 * |q| * ((n + 1) * L * θ₁) ≤ 1 →
      CV * (|q| * ((n + 1) * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (t : κ' → ℂ) (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s),
      AnalyticOnNhd ℂ (fun A ↦ levelZeroCovariance γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc
          (expLinkC q A) (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' t a b)
        (interior {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ |
          ∀ l, ‖A l - A₀ l‖ ≤ θ₁}) := by
  have hγ' : ∀ μ, (-(γ μ)ᵀ).IsHermitian := fun μ ↦ (hγ μ).transpose.neg
  have hγγ' : ∀ μ ν, -(γ μ)ᵀ * -(γ ν)ᵀ + -(γ ν)ᵀ * -(γ μ)ᵀ = if μ = ν then 2 else 0 := by
    intro μ ν
    rw [neg_mul_neg, neg_mul_neg, ← transpose_mul, ← transpose_mul, ← transpose_add, hγγ ν μ]
    by_cases h : μ = ν
    · subst h
      simp
    · simp [h, Ne.symm h]
  obtain ⟨G₁, hG₁, α₁, hα₁, CV₁, hCV₁, CC₁, hCC₁, H₁⟩ :=
    exists_levelZeroPolymerKernel_spec γ w ρ hn hγ hγγ hρ hw0 L hbL (Real.exp_pos 1).le
  obtain ⟨G₂, hG₂, α₂, hα₂, CV₂, hCV₂, CC₂, hCC₂, H₂⟩ :=
    exists_levelZeroPolymerKernel_spec (fun μ ↦ -(γ μ)ᵀ) w ρ hn hγ' hγγ' hρ hw0 L hbL
      (Real.exp_pos 1).le
  refine ⟨max G₁ G₂, le_max_of_le_left hG₁, max CV₁ CV₂, le_max_of_le_left hCV₁, max CC₁ CC₂,
    le_max_of_le_left hCC₁, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβ m hm sc K _ hNK hdvd hodd hN3
    hsc hM q lift hlift hβctr hβk A₀ ν θ₀ θ₁ hθ₀ hA₀ hqθ hsmall κ' _ _ X' t a b ↦ ?_⟩
  have h2 : (0 : ℝ) ≤ 2 ^ (n + 3) := pow_nonneg zero_le_two _
  have hM₁ : (2 : ℝ) ^ (n + 3) * 1 ^ Fintype.card κ' * CC₁ * G₁ ≤ sc := by
    rw [one_pow, mul_one]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left CC₁ CC₂) h2) (le_max_left G₁ G₂)
      hG₁ (mul_nonneg h2 (le_max_of_le_left hCC₁))).trans hM
  have hM₂ : (2 : ℝ) ^ (n + 3) * 1 ^ Fintype.card κ' * CC₂ * G₂ ≤ sc := by
    rw [one_pow, mul_one]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right CC₁ CC₂) h2) (le_max_right G₁ G₂)
      hG₂ (mul_nonneg h2 (le_max_of_le_left hCC₁))).trans hM
  set D := {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ |
    ∀ l, ‖A l - A₀ l‖ ≤ θ₁} with hDdef
  set τ := nestedPhaseMap p L 1 lift with hτdef
  set δ : ℝ := |q| * ((n + 1) * (L : ℝ) ^ 1 * (θ₀ + 2 * θ₁)) with hδdef
  have hθ₁ : ∀ A ∈ D, 0 ≤ θ₁ := fun A hA ↦ (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hδ : ∀ A ∈ D, 0 ≤ δ := fun A hA ↦ by have := hθ₁ A hA; positivity
  have hsmall' : max CV₁ CV₂ * δ * max G₁ G₂ ≤ 1 / 2 := by rwa [hδdef, pow_one]
  have hs₁ : ∀ A ∈ D, CV₁ * δ * G₁ ≤ 1 / 2 := fun A hA ↦
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left CV₁ CV₂) (hδ A hA)) (le_max_left G₁ G₂)
      hG₁ (mul_nonneg (le_max_of_le_left hCV₁) (hδ A hA))).trans hsmall'
  have hs₂ : ∀ A ∈ D, CV₂ * δ * G₂ ≤ 1 / 2 := fun A hA ↦
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right CV₁ CV₂) (hδ A hA))
      (le_max_right G₁ G₂) hG₂ (mul_nonneg (le_max_of_le_left hCV₁) (hδ A hA))).trans hsmall'
  have hβctr' : ∀ x x', β x = β x' →
      blockIndex (L ^ 1) (lift x) = blockIndex (L ^ 1) (lift x') := by
    simpa only [pow_one] using hβctr
  have hβk' : ∀ z x, blockIndex (L ^ 1) z = blockIndex (L ^ 1) (lift x) → β (p z) = β x := by
    simpa only [pow_one] using hβk
  have hqθ' : 2 * |q| * ((n + 1) * (L : ℝ) ^ 1 * θ₁) ≤ 1 := by rwa [pow_one]
  have hq1 : ∀ A ∈ D, |q| * θ₁ ≤ 1 := fun A hA ↦ by
    have h0 := hθ₁ A hA
    have h1 : (1 : ℝ) ≤ (n + 1) * L := one_le_mul_of_one_le_of_one_le
      (by linarith [n.cast_nonneg (α := ℝ)]) (by exact_mod_cast hL.pos)
    have : |q| * θ₁ ≤ |q| * ((n + 1) * L * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h0 h1) (abs_nonneg q)
    linarith
  have hIm : ∀ A ∈ D, ∀ l, ‖q * (A l).im‖ ≤ |q| * θ₁ := fun A hA l ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
    have h := Complex.abs_im_le_norm (A l - A₀ l)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact h.trans (hA l)
  have hD := fun (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (hA : A ∈ D) ↦
    norm_sub_le_of_expLinkC_levelZeroData p hL 1 hlift hβctr' hβk' sc q A₀ ν hA₀ hA hqθ'
  have hR := fun (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (hA : A ∈ D) ↦
    H₁ Γ hΓ hΓΓ hanti N p hp β hβ m hm sc K hNK hdvd hodd hN3 hsc κ' X' (Fintype.card κ')
      (fun _ ↦ card_le_univ _) 1 le_rfl hM₁ (expLinkC q A) (expPhaseC q τ A)
      (fun k y ↦ Circle.exp (q * ν k y)) δ (hδ A hA) (hD A hA).1 (hD A hA).2.1 (hD A hA).2.2.1
      (fun v v' _ ↦ (hD A hA).2.2.2 v v') (hs₁ A hA) 0
  have hΓΓ' : Γᵀ * Γᵀ = 1 := by rw [← transpose_mul, hΓΓ, transpose_one]
  have hanti' : ∀ μ, Γᵀ * -(γ μ)ᵀ * Γᵀ = -(-(γ μ)ᵀ) := fun μ ↦ by
    rw [mul_neg, neg_mul, ← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, hanti μ,
      transpose_neg]
  have hLs := fun (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (hA : A ∈ D) ↦
    have hI := levelZeroData_inv p β sc (hD A hA).1 (hD A hA).2.1
      (fun v v' _ ↦ (hD A hA).2.2.2 v v')
    H₂ Γᵀ hΓ.transpose hΓΓ' hanti' N p hp β hβ m hm sc K hNK hdvd hodd hN3 hsc κ' X'
      (Fintype.card κ') (fun _ ↦ card_le_univ _) 1 le_rfl hM₂ (expLinkC q A)⁻¹
      (fun v ↦ (expPhaseC q τ A v)⁻¹) (fun k x ↦ (Circle.exp (q * ν k x))⁻¹) δ (hδ A hA) hI.1
      hI.2.1 (fun x ↦ (norm_bondPhaseC_inv_expLinkC_le p q A
        (mul_nonneg (abs_nonneg q) (hθ₁ A hA)) (hIm A hA) x _).trans
          (Real.exp_le_exp.2 (hq1 A hA))) hI.2.2 (hs₂ A hA) 0
  have hω1 : ∀ α > 0, ∀ i j, 1 ≤ expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) i j := fun α hα _ _ ↦
    one_le_expWeight hα.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hωm : ∀ α > 0, ∀ i j k, expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) i k ≤
      expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) i j * expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) j k := fun α hα ↦
    expWeight_le_mul hα.le fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hRa : ∀ Z : Finset κ', AnalyticOnNhd ℂ (fun A ↦ levelZeroPolymerKernel γ w ρ p β L
      (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A) (expPhaseC q τ A) X' Z 0 a b)
      (interior D) := fun Z ↦
    analyticOnNhd_interior_levelZeroPolymerKernel_apply γ w ρ p β L _ Γ bL sc
      (u := expLinkC q) (φL := expPhaseC q τ)
      (fun A V l ↦ by simpa only [add_comm A] using differentiable_expLinkC_affine q V A l)
      (fun A l ↦ expLinkC_ne_zero q A l)
      (fun A V v ↦ by simpa only [add_comm A] using differentiable_coe_expPhaseC_affine q τ V A v)
      0 (fun A hA ↦ (hR A hA).2.2.2.2.1) (hω1 α₁ hα₁) (hωm α₁ hα₁)
      (C := (2 ^ (n + 2) * G₁ * (1 + |(0 : ℝ)|)⁻¹).toNNReal) (qd := 1 / 2)
      (fun A hA ↦ (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hR A hA).2.2.2.2.2.1)
      (fun A hA ↦ by exact_mod_cast (hR A hA).2.2.2.2.2.2) (by norm_num) X' Z
      (fun A hA ↦ (hR A hA).2.2.1 Z) a b
  have hLa : ∀ Z : Finset κ', AnalyticOnNhd ℂ (fun A ↦ levelZeroPolymerKernel
      (fun μ ↦ -(γ μ)ᵀ) w ρ p β L (m + ρ / 2 * ∑ i, w i) Γᵀ bL sc (expLinkC q A)⁻¹
      (fun v ↦ (expPhaseC q τ A v)⁻¹) X' Z 0 b a) (interior D) := fun Z ↦
    analyticOnNhd_interior_levelZeroPolymerKernel_apply (fun μ ↦ -(γ μ)ᵀ) w ρ p β L _ Γᵀ bL sc
      (u := fun A ↦ (expLinkC q A)⁻¹) (φL := fun A v ↦ (expPhaseC q τ A v)⁻¹)
      (fun A V l ↦ by
        have h : Differentiable ℂ fun t : ℂ ↦ expLinkC q (A + t • V) l := by
          simpa only [add_comm A] using differentiable_expLinkC_affine q V A l
        exact h.inv fun t ↦ expLinkC_ne_zero q _ l)
      (fun A l ↦ inv_ne_zero (expLinkC_ne_zero q A l))
      (fun A V v ↦ by
        have h : Differentiable ℂ fun t : ℂ ↦ (expPhaseC q τ (A + t • V) v : ℂ) := by
          simpa only [add_comm A] using differentiable_coe_expPhaseC_affine q τ V A v
        simp only [Units.val_inv_eq_inv_val]
        exact h.inv fun t ↦ Units.ne_zero _)
      0 (fun A hA ↦ (hLs A hA).2.2.2.2.1) (hω1 α₂ hα₂) (hωm α₂ hα₂)
      (C := (2 ^ (n + 2) * G₂ * (1 + |(0 : ℝ)|)⁻¹).toNNReal) (qd := 1 / 2)
      (fun A hA ↦ (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hLs A hA).2.2.2.2.2.1)
      (fun A hA ↦ by exact_mod_cast (hLs A hA).2.2.2.2.2.2) (by norm_num) X' Z
      (fun A hA ↦ (hLs A hA).2.2.1 Z) b a
  have hfun : (fun A ↦ levelZeroCovariance γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc
      (expLinkC q A) (expPhaseC q τ A) X' t a b) = fun A ↦ ∑ Z : Finset κ', (∏ c ∈ Z, t c) *
        ((1 / 2 : ℂ) * (levelZeroPolymerKernel γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc
          (expLinkC q A) (expPhaseC q τ A) X' Z 0 a b + levelZeroPolymerKernel
            (fun μ ↦ -(γ μ)ᵀ) w ρ p β L (m + ρ / 2 * ∑ i, w i) Γᵀ bL sc (expLinkC q A)⁻¹
            (fun v ↦ (expPhaseC q τ A v)⁻¹) X' Z 0 b a)) := by
    funext A
    simp only [levelZeroCovariance, weakenedSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      levelZeroPolymerKernelSym, Matrix.add_apply, levelZeroPolymerKernelLeft_eq_transpose,
      transpose_apply]
  rw [hfun]
  exact Finset.analyticOnNhd_fun_sum _ fun Z _ ↦ analyticOnNhd_const.mul
    (analyticOnNhd_const.mul ((hRa Z).add (hLa Z)))

/-- **`Γ_0(1, A) = F_0(A)⁻¹` near local pure gauges** (FBM1 §4.3 at `k = 0`, QED3.tex 31a47c5
eq:local-level-zero-families l.7764–7767 with l.7768, "At `s = 1` these are the exact
operators"; reduction to the local gauges, the reference form of
`exists_levelZero_localDeterminantZero_of_gauge`): at the constants of
`exists_levelZeroCovariance_one_eq_inv` at `c = e` (uniform in `γ₅`), at FBM1's level-zero objects —
the link field `z = e^{i q A}` and the phases `e^{i q τ₁ A}` of `P_L` — for a real connection `A₀`
within `θ₀` of local pure gauges `dν_k` on the `L`-blocks meeting the enlarged cubes, under
`2 |q| (n + 1) L θ₁ ≤ 1`, `C_V |q| (n + 1) L (θ₀ + 2 θ₁) G₀ ≤ 1/2` and `2^(n+3) C_C G₀ ≤ s_c`,
every `A` with `‖A - A₀‖ ≤ θ₁` has `Γ_0(1, A) = F_0(A)⁻¹`, `F_0(A) = D_z + b_L Π_L(e^{i q τ₁ A})`.
No hypothesis is placed on the reversed bonds: at `z = e^{i q A}` the bond phases of `z` and of
`z⁻¹ = e^{-i q A}` both have modulus at most `e^{|q| θ₁} ≤ e`
(`norm_sub_le_of_expLinkC_levelZeroData`, `norm_bondPhaseC_inv_expLinkC_le`);
`exists_levelZeroCovariance_one_eq_inv` is the generalisation to arbitrary complex data with both
bounds. -/
theorem exists_levelZeroCovariance_one_eq_inv_of_gauge (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks L β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L ∣ sc → Odd (sc / L) → 3 * sc + L ≤ N →
      4 * L < sc → (2 : ℝ) ^ (n + 3) * CC * G₀ ≤ sc →
      ∀ (q : ℝ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ), (∀ x, p (lift x) = x) →
      (∀ x x', β x = β x' → blockIndex L (lift x) = blockIndex L (lift x')) →
      (∀ z x, blockIndex L z = blockIndex L (lift x) → β (p z) = β x) →
      ∀ (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      2 * |q| * ((n + 1) * L * θ₁) ≤ 1 →
      CV * (|q| * ((n + 1) * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ), (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      levelZeroCovariance γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
          (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' 1 =
        (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) Γ
          (blockMeanUnits (fun v ↦ β v.1) (expPhaseC q (nestedPhaseMap p L 1 lift) A)) bL 0)⁻¹ := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_levelZeroCovariance_one_eq_inv γ w ρ hn hγ hγγ hρ hw0 L hbL (Real.exp_pos 1).le
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβ m hm sc K _ hNK hdvd
    hodd hN3 hsc hM q lift hlift hβctr hβk A₀ ν θ₀ θ₁ hθ₀ hA₀ hqθ hsmall κ' _ _ X' A hA ↦ ?_⟩
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hβctr' : ∀ x x', β x = β x' →
      blockIndex (L ^ 1) (lift x) = blockIndex (L ^ 1) (lift x') := by
    simpa only [pow_one] using hβctr
  have hβk' : ∀ z x, blockIndex (L ^ 1) z = blockIndex (L ^ 1) (lift x) → β (p z) = β x := by
    simpa only [pow_one] using hβk
  have hqθ' : 2 * |q| * ((n + 1) * (L : ℝ) ^ 1 * θ₁) ≤ 1 := by rwa [pow_one]
  have hsmall' : CV * (|q| * ((n + 1) * (L : ℝ) ^ 1 * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 := by
    rwa [pow_one]
  have hq1 : |q| * θ₁ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (n + 1) * L := one_le_mul_of_one_le_of_one_le
      (by linarith [n.cast_nonneg (α := ℝ)]) (by exact_mod_cast hL.pos)
    have : |q| * θ₁ ≤ |q| * ((n + 1) * L * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ h1) (abs_nonneg q)
    linarith
  have hIm : ∀ l, ‖q * (A l).im‖ ≤ |q| * θ₁ := fun l ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
    have h := Complex.abs_im_le_norm (A l - A₀ l)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact h.trans (hA l)
  have hD := norm_sub_le_of_expLinkC_levelZeroData p hL 1 hlift hβctr' hβk' sc q A₀ ν hA₀ hA hqθ'
  exact H Γ hΓ hΓΓ hanti N p hp β hβ m hm sc K hNK hdvd hodd hN3 hsc κ' X' (Fintype.card κ')
    (fun _ ↦ card_le_univ _) 1 le_rfl (by rwa [one_pow, mul_one]) (expLinkC q A)
    (expPhaseC q (nestedPhaseMap p L 1 lift) A) (fun k y ↦ Circle.exp (q * ν k y)) _
    (by positivity) hD.1 hD.2.1 hD.2.2.1
    (fun x ↦ (norm_bondPhaseC_inv_expLinkC_le p q A (mul_nonneg (abs_nonneg q) hθ₁) hIm x _).trans
      (Real.exp_le_exp.2 hq1)) (fun v v' _ ↦ hD.2.2.2 v v') hsmall'

end Covariance

end AffineSignedPerm
