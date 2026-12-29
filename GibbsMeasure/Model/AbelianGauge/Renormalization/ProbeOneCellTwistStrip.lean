/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseSeamInsertion

/-!
# The one-cell coarse logarithm at a complex twist

The bound of `g_D^θ` on the complex strip in the proof of prop:interacting-one-cell (QED3.tex
31a47c5 l.18353–18368), at the twisted coarse operator `D(c_θ)` of `twistCoarseOperatorC`, with
the constant the proof gives. THE CONSTANT, said first: l.18368 claims on the strip
`|Im θ_μ| ≤ τ_s` the bound of real twists, `B_1 = 16 g_1 C_K' p_β e_*^{2ε}` (l.18180), where
`C_K' = 1328 𝒮²` (l.17678) carries the enlarged inverse `2𝒮` of eq:interacting-enlarged-inverse
(l.17687–17696) once. Here the terminal input is at the real twists; the strip enlarges the fine
inverse to `2𝒮` (`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`) and the
insertion enlarges it again (`insertionBounds_coarseOperatorC_of_terminalInput`), so the
coefficient is `1328 (2𝒮)² = 4 C_K'` and the bound is `16 g_1 (1328 (2𝒮)²) p x`. The print's
`𝒮` bounds the fine inverse on `𝒲`, a domain with the complex external connection
(l.17416–17421); at that input the coefficient is `C_K'`: the print's constant on the strip is
the same `C_K'`, the factor `2` inside its three coefficients (l.17703–17710), and at the inverse
bound `2𝒮` on the insertion curve the carrier gives that constant
(`insertionBounds_coarseOperatorC_of_enlargedInverse`).

* `AffineSignedPerm.norm_tsum_trace_log_twistCoarseOperatorC_le_of_terminalInput`: the bound with
  `1328 (2𝒮)²`, a reduction on the terminal input at the real twists and on the covariance at
  the twist.
* `AffineSignedPerm.insertionBounds_coarseOperatorC_of_enlargedInverse`: the insertion bounds at
  the inverse bound `2𝒮` on the curve, with `C_K'`.
* `AffineSignedPerm.norm_tsum_trace_log_twistCoarseOperatorC_le_of_enlargedInverse`: the bound
  `16 g_1 C_K' p x` at the twisted operator, the print's constant, a reduction on the enlarged
  inverse on the insertion curve.

## References

* QED3.tex 31a47c5: l.17409–17421, l.17676–17714, l.17807–17824, l.18169–18193, l.18220–18235,
  l.18353–18392.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

section Curve

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)

open scoped Matrix.Norms.L2Operator in
/-- **The two insertion bounds at the physical coarse operator at the inverse bound `2𝒮` on the
curve: a REDUCTION on the enlarged inverse** (QED3.tex 31a47c5 l.18222–18227 and l.18354–18368;
eq:interacting-enlarged-derivative l.17703–17717 integrated along a segment l.17712–17726;
eq:interacting-matrix-norms l.17374–17378). `𝒮` IS A PARAMETER: the statement holds for every `𝒮 ≥
1` such that the fine inverse is bounded by `2𝒮` on the curve, and its constant `1328 𝒮²` is the
print's `C_K'` (l.17678) exactly when the premise is supplied at the `𝒮` of the terminal input
(l.17440); supplied with `2𝒮` in place of `𝒮` it is the bound with `1328 (2𝒮)²`. The premise is the
print's eq:interacting-enlarged-inverse (l.17687–17696) at the points of the curve; the print has it
on `𝒲⁺` (l.17679) from its bound `𝒮` on `𝒲`, the real fields plus the complex external connections
of `𝔛_*` (l.17416–17421, l.17685). PREMISES, named first: the enlarged inverse at every point of the
curve `u ↦ (z e^{u c}, ψ e^{u d})`, `F` invertible with `‖F⁻¹‖_ω ≤ 2𝒮`
(eq:interacting-enlarged-inverse l.17687–17696: the points lie in `𝒲⁺`), and the covariance `‖D_k(z,
ψ)⁻¹‖ ≤ g_1` at the base. The base may be complex: the inverse bound is ASKED on the curve, where
`insertionBounds_coarseOperatorC_of_terminalInput` produces it from the base (whose proof after that
step this is). With the curve data of that theorem: for `T ∈ [0, 1]`, `‖X(T)‖ ≤ 2 g_1 C_K' ε` and
`‖X(T)‖_{𝔖_1} ≤ 4 g_1 C_K' ε |P|`, `C_K' = 1328 𝒮²`, the three coefficients `(9/4)(2𝒮)(3/2)`,
`(3/2)(2𝒮)146(2𝒮)(3/2)`, `(3/2)(2𝒮)(9/4)` of l.17703–17710 summing to `(27/2)𝒮 + 1314𝒮² ≤ C_K'`. NOT
the source statement (both inputs are premises). -/
theorem insertionBounds_coarseOperatorC_of_enlargedInverse
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {η b μ : ℝ} (hη : 0 < η) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    (hs : Fintype.card s ≤ 4) {c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B}
    {ε θ h 𝔦 : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β x.1 ∈ P ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η * ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ} (d : X → ℂ) (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if β x ∈ P then 1 else 0))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x
        (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l))
          (ψ * U t)).det ∧
      (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
        (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t))⁻¹ :
          ℝ) ≤ 2 * 𝒮) {g₁ : ℝ}
    (hD : ‖(coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹‖ ≤ g₁) {T : ℝ}
    (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    ‖(coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) -
          coarseOperatorC p γ w ρ β η b μ z ψ)‖ ≤ 2 * g₁ * (1328 * 𝒮 ^ 2) * ε ∧
      traceNorm ((coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) -
          coarseOperatorC p γ w ρ β η b μ z ψ)) ≤ 4 * g₁ * (1328 * 𝒮 ^ 2) * ε * #P := by
  have hηne : η ≠ 0 := hη.ne'
  have hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun u : ℂ ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (u * c l)))
      (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c) (t : ℂ) := fun t _ ↦ by
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_chamberDiracC_mul_exp p γ w ρ _ z c t).const_smul ((η : ℂ)⁻¹)
  have hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun u : ℂ ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) (t : ℂ) := fun t _ ↦
    hasDerivAt_blockAverageUnits_mul_exp (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)
      (fun v ↦ d v.1) (u := fun r v ↦ U r v.1) (fun r v ↦ hU r v.1) t
  have hQ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun u : ℂ ↦ blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1))
      (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))) (t : ℂ) := fun t _ ↦
    hasDerivAt_blockLiftUnits_mul_exp (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)
      (fun v ↦ d v.1) (u := fun r v ↦ U r v.1) (fun r v ↦ hU r v.1) t
  have hF' : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (terminalFineMaps
      (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)) b).det := fun t ht ↦ by
    have h := (hseg t ht).1
    rw [blockedOperatorC_eq_terminalFineMaps p γ w ρ β η b μ hw hηne] at h
    exact h
  have hS' : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (terminalPropagatorMaps
        (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)) b) : ℝ) ≤ 2 * 𝒮 := fun t ht ↦ by
    have h := (hseg t (Set.Ico_subset_Icc_self ht)).2
    rw [blockedOperatorC_eq_terminalFineMaps p γ w ρ β η b μ hw hηne] at h
    exact h
  have hpt : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ y y' : B, blockMajorant
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (terminalFineMapsDeriv b
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)))) y y' ≤
      ε * ((if y = y' then 15 else 0) + (if nbr y y' then 8 else 0)) *
        (if y ∈ P ∧ y' ∈ P then 1 else 0) := fun t ht y y' ↦
    blockMajorant_terminalFineMapsDeriv_coarseCurve_le p γ w ρ β hη hb0 hb1 hnbr hε hθ hh hθh h𝔦
      hcP hcε hhop (hz t (Set.Ico_subset_Icc_self ht)) (ψ * U t)
      (hψ t (Set.Ico_subset_Icc_self ht)) (hψ' t (Set.Ico_subset_Icc_self ht)) d hd y y'
  have hFB : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (terminalFineMapsDeriv b
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)))) : ℝ) ≤ 146 * ε := fun t ht ↦
    ChamberDirac.blockMajorantNorm_le_of_local
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) hnbr6 hnbr6' hwd hwn hε
      fun y y' ↦ (hpt t ht y y').trans
        (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
  have hFBs : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ y, ∑ y', blockMajorant
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (terminalFineMapsDeriv b
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)))) y y' ≤ 146 * ε * #P := fun t ht ↦
    ChamberDirac.sum_sum_blockMajorant_le_of_local
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) hnbr6 hε (hpt t ht)
  have h32 := ChamberDirac.exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ v : X × SignedPerm (Fin (n + 1)), ‖((ψ * U t) v.1 : ℂ)‖
      ≤ 3 / 2 :=
    fun t ht v ↦ (hψ t (Set.Ico_subset_Icc_self ht) v.1).trans h32
  have hψ32' : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ v : X × SignedPerm (Fin (n + 1)),
      ‖((((ψ * U t) v.1)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 :=
    fun t ht v ↦ (hψ' t (Set.Ico_subset_Icc_self ht) v.1).trans h32
  have hdP : ∀ v : X × SignedPerm (Fin (n + 1)),
      ‖d v.1‖ ≤ 3 / 2 * ε * (if β v.1 ∈ P then 1 else 0) := fun v ↦ hd v.1
  have hπ' : ∀ y : B, #{a : B × s | a.1 = y} ≤ 4 := fun y ↦ by
    refine (card_le_card_of_injOn Prod.snd (by intro a _; simp) ?_).trans
      ((card_univ (α := s)).trans_le hs)
    intro a ha a' ha' h
    exact Prod.ext ((mem_filter.1 (mem_coe.1 ha)).2.trans (mem_filter.1 (mem_coe.1 ha')).2.symm) h
  have h0 : (fun l ↦ z l * Complex.exp (0 * c l)) = z := funext fun l ↦ by simp
  have hU0 : ψ * U 0 = ψ := funext fun x ↦ Units.ext (by simp [hU])
  have hD0 : terminalCoarseMaps
      (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (0 * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U 0) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U 0) v.1)) b = coarseOperatorC p γ w ρ β η b μ z ψ := by
    rw [h0, hU0, coarseOperatorC_eq_terminalCoarseMaps p γ w ρ β η b μ hw hηne z ψ]
  have hDT : terminalCoarseMaps
      (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp ((T : ℂ) * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (T : ℂ)) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (T : ℂ)) v.1)) b =
        coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) :=
    (coarseOperatorC_eq_terminalCoarseMaps p γ w ρ β η b μ hw hηne _ _).symm
  have hD' : ‖(terminalCoarseMaps
      (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (0 * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U 0) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U 0) v.1)) b)⁻¹‖ ≤ g₁ := by
    rw [hD0]
    exact hD
  have key := AbelianGauge.insertionBounds_terminalCoarseMaps_of_segment
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
    (Prod.fst : B × s → B) hw1 hwm
    (R := fun u : ℂ ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (u * c l)))
    (Q := fun u : ℂ ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1))
    (Q' := fun u : ℂ ↦ blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1))
    (R₁ := fun t : ℝ ↦ ((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c)
    (Q₁ := fun t : ℝ ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
    (Q'₁ := fun t : ℝ ↦ -((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)))
    (b := b) hR hQ hQ' hb0 hb1 h𝒮 hε (P := P) hF' hS' hFB hFBs
    (fun t ht ↦ blockMajorantNorm_blockAverageUnits_le (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) hwd
      (fun v ↦ (ψ * U t) v.1) (by norm_num) (hψ32 t ht))
    (fun t ht ↦ blockMajorantNorm_blockLiftUnits_le (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) hwd
      (fun v ↦ (ψ * U t) v.1) (by norm_num) (hψ32' t ht))
    (fun t ht ↦
        (blockMajorantNorm_blockAverageUnits_mul_diagonal_le (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) hwd
      (fun v ↦ (ψ * U t) v.1) (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε)
      (hψ32 t ht) hdP).trans_eq (by ring))
    (fun t ht ↦
        (blockMajorantNorm_neg_diagonal_mul_blockLiftUnits_le (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) hwd
      (fun v ↦ (ψ * U t) v.1) (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε)
      (hψ32' t ht) hdP).trans_eq (by ring))
    (fun t ht ↦ ChamberDirac.sum_sum_blockMajorant_le_of_diag fun y y' ↦
      (blockMajorant_blockAverageUnits_mul_diagonal_le
          (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U t) v.1)
        (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) (hψ32 t ht) hdP y y'
          (s := s)).trans_eq (by ring))
    (fun t ht ↦ ChamberDirac.sum_sum_blockMajorant_le_of_diag fun y' y ↦ by
      rw [blockMajorant_neg]
      exact (blockMajorant_diagonal_mul_blockLiftUnits_le
          (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U t) v.1)
        (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) (hψ32' t ht) hdP y' y
          (s := s)).trans_eq (by ring))
    hπ' hD' hT
  rw [← hD0, ← hDT]
  exact key

end Curve

open CubicalCell LatticeGauge AbelianGauge

section TwistStrip

variable {L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ b μ : ℝ)

open scoped Matrix.Norms.L2Operator in
/-- **`|g_D^θ| ≤ 4 B_1` at a complex twist: a REDUCTION on the terminal input at the real twists and
on the coarse covariance at the twist** (QED3.tex 31a47c5 prop:interacting-one-cell, proof
l.18353–18368, with eq:interacting-free-coarse-log l.18169–18172 and l.18220–18235). THE CONSTANT,
first: l.18368 claims on the strip the bound of real twists `B_1` (l.18180) with `C_K' = 1328 𝒮²`
(l.17678); the bound here has `1328 (2𝒮)² = 4 C_K'` in its place: the fine inverse at the complex
twist is `2𝒮` (eq:interacting-enlarged-inverse l.17687–17696 on the strip,
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`) and the insertion of the curve
enlarges it once more (`insertionBounds_coarseOperatorC_of_terminalInput`). THE SMALLNESS
CONDITIONS, beside the print's: `2 g_1 (1328 (2𝒮)²) x ≤ 1/2` is four times the condition `2 g_1 C_K'
e_*^{2ε} ≤ 1/2` of l.18190, and `146 ε (2𝒮) ≤ 1/2` (the second enlargement) is not a condition of
the print; both hold for small `x` and `ε`. The print reaches `C_K'` on the strip with one
enlargement because its bound `𝒮` holds on `𝒲`, which contains the complex points of the probe
(l.17416–17421, l.18355–18357); here the bound `𝒮` is asked at the real pure twists only.
Downstream, eq:interacting-twist-suppression (l.18375–18392) keeps its exponent `τ_s` and its
prefactor becomes `4 · 52 B_1`. PREMISES, named first: the terminal input at EVERY REAL twist
(`F(c_θ)` invertible, `‖F(c_θ)⁻¹‖_ω ≤ 𝒮`; eq:interacting-terminal-input l.17409–17413); the coarse
covariance at the complex twist, `D(c_θ)` invertible with `‖D(c_θ)⁻¹‖ ≤ g_1`
(eq:interacting-complex-covariance l.17807–17824; at the twisted operator the carrier's
`isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le` gives it from a closeness hypothesis, not
composed here). WEAKER than the print, besides: the base is the pure twist `c_θ` (no seam), and the
insertion is a general curve `T ↦ (c_θ e^{T c}, ψ_θ e^{T d})` with the data of
`insertionBounds_coarseOperatorC_of_terminalInput` (charges `η ε` on the blocks of `P`, phase
direction `3ε/2`, bond phases `≤ θ_ph` with `θ_ph h ≤ 8`, block phases `e^{±3𝔦/2}`, `𝔦 ≤ 1/4`, `146
ε (2𝒮) ≤ 1/2`), not the chamber probe `t ĉ_c`; one `θ` (holomorphy in `θ` and the periodicity
l.18369–18373 are not stated). On the strip `|Im θ_μ| ≤ c_τ J` with the geometry and the smallness
of `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`, `|P| ≤ p`, `ε ≤ x` and `2 g_1
(1328 (2𝒮)²) x ≤ 1/2`: the trace of the logarithmic series of `X(T) = D(c_θ)⁻¹ (D(c_θ e^{T c}, ψ_θ
e^{T d}) - D(c_θ))` has modulus at most `16 g_1 (1328 (2𝒮)²) p x` and exponential `det D(c_θ e^{T
c}, ψ_θ e^{T d}) / det D(c_θ)`. -/
theorem norm_tsum_trace_log_twistCoarseOperatorC_le_of_terminalInput
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hL : Odd L)
    {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3),
      torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex (L ^ k) J x.1 ∨
        nbr (torusBlockIndex (L ^ k) J x.1)
          (torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1) (hs : Fintype.card s ≤ 4)
    {h cτ 𝒮 : ℝ} (hh : 0 ≤ h)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (hcτ : 0 < cτ) (hcτ4 : cτ ≤ 1 / 4) (hθh : Real.exp cτ * h ≤ 8) (h𝒮 : 1 ≤ 𝒮)
    (hsmall : 146 * cτ * 𝒮 ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    {θ : Fin 3 → ℂ} (hθ : ∀ μ, |(θ μ).im| ≤ cτ * J) {g₁ : ℝ}
    (hDu : IsUnit (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det)
    (hD : ‖(twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹‖ ≤ g₁)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    {ε θph 𝔦 : ℝ} (hε : 0 ≤ ε) (hθph : 0 ≤ θph) (hθphh : θph * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
        Complex.exp (t * c l)) x (Fin.last 3)‖ ≤ θph)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((twistBlockPhase L k J θ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((twistBlockPhase L k J θ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hsmall' : 146 * ε * (2 * 𝒮) ≤ 1 / 2) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {p₀ x : ℝ}
    (hP : (#P : ℝ) ≤ p₀) (hεx : ε ≤ x)
    (hcond : 2 * g₁ * (1328 * (2 * 𝒮) ^ 2) * x ≤ 1 / 2) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) * (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
          twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i‖ ≤
        16 * g₁ * (1328 * (2 * 𝒮) ^ 2) * p₀ * x ∧
      Complex.exp
          (∑' i : ℕ, (-1) ^ (i + 1) *
            (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
              (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
                twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i) =
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T)).det /
          (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk
  obtain ⟨hF, hS⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le p γ w ρ b μ
    hw hb0 hb1 hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hh hhop hcτ hcτ4 hθh (by linarith) hsmall
    hF₀ hS₀ hθ
  have h𝒮2 : 1 ≤ 2 * 𝒮 := by linarith
  unfold twistCoarseOperatorC at hDu hD ⊢
  obtain ⟨hop, htr⟩ := insertionBounds_coarseOperatorC_of_terminalInput p γ w ρ
    (torusBlockIndex (L ^ k) J) hw hη hb0 hb1 hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hε hθph hh
    hθphh h𝔦 hcP hcε hhop (twistBlockPhase L k J θ) d hU hd hz hψ hψ' h𝒮2 hF hS hsmall' hD hT
  have hg₁ : 0 ≤ g₁ := (norm_nonneg _).trans hD
  have hx0 : 0 ≤ x := hε.trans hεx
  have hp0 : 0 ≤ p₀ := (Nat.cast_nonneg _).trans hP
  have hC : 0 ≤ 1328 * (2 * 𝒮) ^ 2 := by positivity
  have hop' := hop.trans
    (mul_le_mul_of_nonneg_left hεx (mul_nonneg (mul_nonneg zero_le_two hg₁) hC))
  have htr' := htr.trans (show 4 * g₁ * (1328 * (2 * 𝒮) ^ 2) * ε * #P ≤
      4 * g₁ * (1328 * (2 * 𝒮) ^ 2) * p₀ * x by
    calc 4 * g₁ * (1328 * (2 * 𝒮) ^ 2) * ε * #P =
          4 * g₁ * (1328 * (2 * 𝒮) ^ 2) * (ε * #P) := by ring
      _ ≤ 4 * g₁ * (1328 * (2 * 𝒮) ^ 2) * (x * p₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hεx hP (Nat.cast_nonneg _) hx0)
            (mul_nonneg (mul_nonneg (by norm_num) hg₁) hC)
      _ = 4 * g₁ * (1328 * (2 * 𝒮) ^ 2) * p₀ * x := by ring)
  have hlog := AbelianGauge.norm_tsum_trace_log_inv_mul_le_coarseLogConst hop' htr' hDu hg₁ hC
    le_rfl hp0 hx0 hcond
  refine ⟨hlog.1, hlog.2.trans ?_⟩
  rw [add_sub_cancel]

open scoped Matrix.Norms.L2Operator in
/-- **`|g_D^θ| ≤ B_1` at a twist, the print's constant: a REDUCTION on the enlarged inverse on the
insertion curve and on the coarse covariance at the twist** (QED3.tex 31a47c5
prop:interacting-one-cell, proof l.18353–18368, with eq:interacting-free-coarse-log l.18169–18172,
`B_1` l.18180 and l.18220–18235). THE CONSTANT, first: the print's `B_1` form `16 g_1 C_K' p x`,
`C_K' = 1328 𝒮²` (l.17678), the same on the strip as at the real twists (l.18368). PREMISES, named
first: the enlarged inverse `‖F⁻¹‖_ω ≤ 2𝒮` with `F` invertible at every point of the insertion curve
from the twisted base (l.18355–18357: the connections `c_θ + s t ĉ_c` lie in `𝒲⁺`;
eq:interacting-enlarged-inverse l.17687–17696). `𝒮` IS A PARAMETER of this statement: nothing here
ties it to the bound at the real twists. The constant is the print's `C_K' = 1328 𝒮²` (l.17678,
l.18180) when the premise `hseg` is supplied at the `𝒮` of the terminal input (l.17440); with `2𝒮`
in place of `𝒮` this statement is the bound of
`norm_tsum_trace_log_twistCoarseOperatorC_le_of_terminalInput`, with `1328 (2𝒮)²`. The twist `θ` is
any point of `ℂ³`: the strip `|Im θ_μ| ≤ τ_s` (l.18355) enters only through the two premises. The
print takes the first premise from eq:interacting-enlarged-inverse on `𝒲⁺` (l.17679, l.17687–17696),
its bound `𝒮` being on `𝒲`, which contains the complex external connection of the probe
(l.17416–17421), and the second from eq:interacting-complex-covariance (l.17807–17824), under
`e_*|A_1|_∞ ≤ μ_*/24` and the invertibility of `F_*`. The second premise: the coarse covariance at
the twist, `D(c_θ)` invertible with `‖D(c_θ)⁻¹‖ ≤ g_1` (eq:interacting-complex-covariance
l.17807–17824). NOT DISCHARGED here: the first premise at a complex `θ` with the insertion (the
carrier's terminal input is at real fields;
`norm_tsum_trace_log_twistCoarseOperatorC_le_of_terminalInput` discharges it by two enlargements,
with `1328 (2𝒮)²`). WEAKER than the print, besides: the base is the pure twist `c_θ` (no seam), the
insertion a general curve with the data of `insertionBounds_coarseOperatorC_of_enlargedInverse`, one
`θ` (holomorphy in `θ` and the periodicity l.18369–18373 are not stated). Then with `|P| ≤ p`, `ε ≤
x` and `2 g_1 C_K' x ≤ 1/2` (l.18190): the trace of the logarithmic series of `X(T) = D(c_θ)⁻¹
(D(c_θ e^{T c}, ψ_θ e^{T d}) - D(c_θ))` has modulus at most `16 g_1 C_K' p x` and exponential `det
D(c_θ e^{T c}, ψ_θ e^{T d}) / det D(c_θ)`. -/
theorem norm_tsum_trace_log_twistCoarseOperatorC_le_of_enlargedInverse
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3),
      torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex (L ^ k) J x.1 ∨
        nbr (torusBlockIndex (L ^ k) J x.1)
          (torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1) (hs : Fintype.card s ≤ 4) {h : ℝ}
    (hh : 0 ≤ h)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (θ : Fin 3 → ℂ) {g₁ : ℝ}
    (hDu : IsUnit (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det)
    (hD : ‖(twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹‖ ≤ g₁)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    {ε θph 𝔦 : ℝ} (hε : 0 ≤ ε) (hθph : 0 ≤ θph) (hθphh : θph * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
        Complex.exp (t * c l)) x (Fin.last 3)‖ ≤ θph)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((twistBlockPhase L k J θ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((twistBlockPhase L k J θ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J θ * U t)).det ∧
      (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J θ * U t))⁻¹ : ℝ) ≤ 2 * 𝒮)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {p₀ x : ℝ} (hP : (#P : ℝ) ≤ p₀) (hεx : ε ≤ x)
    (hcond : 2 * g₁ * (1328 * 𝒮 ^ 2) * x ≤ 1 / 2) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) * (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
          twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i‖ ≤
        16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x ∧
      Complex.exp
          (∑' i : ℕ, (-1) ^ (i + 1) *
            (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
              (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
                twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i) =
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T)).det /
          (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk
  unfold twistCoarseOperatorC at hDu hD ⊢
  obtain ⟨hop, htr⟩ := insertionBounds_coarseOperatorC_of_enlargedInverse p γ w ρ
    (torusBlockIndex (L ^ k) J) hw hη hb0 hb1 hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hε hθph hh
    hθphh h𝔦 hcP hcε hhop (twistBlockPhase L k J θ) d hU hd hz hψ hψ' h𝒮 hseg hD hT
  have hg₁ : 0 ≤ g₁ := (norm_nonneg _).trans hD
  have hx0 : 0 ≤ x := hε.trans hεx
  have hp0 : 0 ≤ p₀ := (Nat.cast_nonneg _).trans hP
  have hC : 0 ≤ 1328 * 𝒮 ^ 2 := by positivity
  have hop' := hop.trans
    (mul_le_mul_of_nonneg_left hεx (mul_nonneg (mul_nonneg zero_le_two hg₁) hC))
  have htr' := htr.trans (show 4 * g₁ * (1328 * 𝒮 ^ 2) * ε * #P ≤
      4 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x by
    calc 4 * g₁ * (1328 * 𝒮 ^ 2) * ε * #P = 4 * g₁ * (1328 * 𝒮 ^ 2) * (ε * #P) := by ring
      _ ≤ 4 * g₁ * (1328 * 𝒮 ^ 2) * (x * p₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hεx hP (Nat.cast_nonneg _) hx0)
            (mul_nonneg (mul_nonneg (by norm_num) hg₁) hC)
      _ = 4 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x := by ring)
  have hlog := AbelianGauge.norm_tsum_trace_log_inv_mul_le_coarseLogConst hop' htr' hDu hg₁ hC
    le_rfl hp0 hx0 hcond
  refine ⟨hlog.1, hlog.2.trans ?_⟩
  rw [add_sub_cancel]

end TwistStrip

end AffineSignedPerm
