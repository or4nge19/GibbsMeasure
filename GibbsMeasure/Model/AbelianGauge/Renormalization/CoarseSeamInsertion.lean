/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseInsertionBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCovariance

/-!
# The insertion bounds of the coarse logarithm along a chamber curve

The proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18220–18235): "the real covariance and
the integrated insertion bounds give" `‖X‖_op ≤ 2 g_1 C_K e_*^{2ε}` and
`‖X‖_{𝔖_1} ≤ 4 g_1 C_K p_β e_*^{2ε}` for `X = D_*(c_θ)⁻¹ (D_*(c_θ + t ĉ_c) - D_*(c_θ))`, hence
`|g_D^0| ≤ B_1`. Here the segment hypotheses of the carrier's enlarged bounds
(`ChamberDirac.blockMajorantNorm_terminalCoarseMaps_sub_le_of_segment`,
`ChamberDirac.sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment`, through
`AbelianGauge.insertionBounds_terminalCoarseMaps_of_segment`) are discharged at the PHYSICAL coarse
operator `D_k = coarseOperatorC` along a chamber curve `u ↦ (z e^{u c}, ψ e^{u d})` whose photon
charges `c` and phase direction `d` live on the blocks of a set `P` (the support of the probe), and
the covariance at the base is discharged at a `U(1)` connection.

WEAKER than the print, first: these are REDUCTIONS on ONE premise, the terminal input at the base
connection, `F(A)` invertible with `‖F(A)⁻¹‖_ω ≤ 𝒮` (eq:interacting-terminal-input l.17409–17413,
eq:global-propagator-bounds at `y = ∞`; Divergences QED3-ORDERED-CALIBRATION), as in the carrier's
twist analog `abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput`; and the constant is
`C_K' = 1328 𝒮²` where the proof writes `C_K = 226 𝒮²` (`B_1` and l.18190 carry `C_K'`).

* `blockMajorant_terminalFineMapsDeriv_coarseCurve_le`: the local insertion of the physical fine
  operator on `P × P` (TPM1 Proposition 7.1, eq:interacting-local-insertions l.17466).
* `insertionBounds_coarseOperatorC_of_terminalInput`: the two insertion bounds along the segment
  `[0, 1]` of the curve with `C_K' = 1328 𝒮²`, from the terminal input at `u = 0`, the
  smallness `146 ε 𝒮 ≤ 1/2` (eq:interacting-enlarged-inverse l.17687–17696) and `‖D_k(A)⁻¹‖ ≤ g_1`.
* `norm_inv_coarseOperatorC_le_of_circle`: eq:interacting-complex-covariance (l.17818–17824) at a
  `U(1)` connection with unimodular block phases: `‖D_k⁻¹‖ ≤ b⁻¹ + 2/μ ≤ b₋⁻¹ + 4/μ₋ = g_1`
  (l.17784), from `AffineSignedPerm.inv_coarseOperatorC_and_l2_opNorm_le`.
* `norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput`: `|g_D^0| ≤ B_1 = 16 g_1 C_K' p x`
  and `exp g_D^0 = det D_k(T) / det D_k(0)` at the physical coarse operator, the covariance
  discharged: a REDUCTION on the terminal input only.

## References

* QED3.tex 31a47c5: l.17409–17413, l.17466, l.17473–17478, l.17687–17726, l.17784,
  l.17818–17824, l.18169–18190, l.18220–18235.
* TPM1: *Terminal measure and pressure*, §7.1–§7.2.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

section Curve

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)

/-- **The local insertion of the physical fine operator along a chamber curve, on the blocks of a
direction** (TPM1, proof of Proposition 7.1; QED3.tex 31a47c5 l.17466 and
eq:interacting-coarse-first l.17473–17478): at a point `z_t = z e^{t c}` of a chamber curve whose
photon charges have `|c| ≤ η ε` and vanish unless both blocks of the bond lie in `P`, whose phase
direction has
`|d| ≤ (3/2) ε` on the blocks of `P` and vanishes elsewhere, with charged bond phases `|z_t| ≤ θ`,
photon hop rows at most `h`, `θ h ≤ 8`, phases `|ψ|^{±1} ≤ e^{3𝔦/2}`, `𝔦 ≤ 1/4` and `0 ≤ b ≤ 1`,
the derivative `F_B = η⁻¹ ∂𝒟 + b (Q'_B Q + Q' Q_B)` of the physical fine operator has
`|F_B|(y, y') ≤ ε (15 [y = y'] + 8 [y ~ y'])` on `P × P` and vanishes off `P × P`. -/
theorem blockMajorant_terminalFineMapsDeriv_coarseCurve_le {η b : ℝ} (hη : 0 < η)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    {zt c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B} {ε θ h 𝔦 : ℝ} (hε : 0 ≤ ε)
    (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β x.1 ∈ P ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η * ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p zt x (Fin.last (n + 1))‖ ≤ θ)
    (ψ : X → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) (d : X → ℂ)
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if β x ∈ P then 1 else 0)) (y y' : B) :
    blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (terminalFineMapsDeriv b
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          fun v ↦ ψ v.1)
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          fun v ↦ ψ v.1)
        (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ zt c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            fun v ↦ ψ v.1))) y y' ≤
      ε * ((if y = y' then 15 else 0) + (if nbr y y' then 8 else 0)) *
        (if y ∈ P ∧ y' ∈ P then 1 else 0) := by
  have h32 := ChamberDirac.exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ v : X × SignedPerm (Fin (n + 1)), ‖(ψ v.1 : ℂ)‖ ≤ 3 / 2 :=
    fun v ↦ (hψ v.1).trans h32
  have hψ32' : ∀ v : X × SignedPerm (Fin (n + 1)), ‖(((ψ v.1)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 :=
    fun v ↦ (hψ' v.1).trans h32
  have hdP : ∀ v : X × SignedPerm (Fin (n + 1)),
      ‖d v.1‖ ≤ 3 / 2 * ε * (if β v.1 ∈ P then 1 else 0) := fun v ↦ hd v.1
  have hηinv : ‖((η : ℂ)⁻¹)‖ = η⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hcε' : ∀ x, ‖bondChargeC p (((η : ℂ)⁻¹) • c) x (Fin.last (n + 1))‖ ≤ ε := fun x ↦ by
    rw [bondChargeC_smul, norm_mul, hηinv]
    calc η⁻¹ * ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η⁻¹ * (η * ε) :=
          mul_le_mul_of_nonneg_left (hcε x) (inv_nonneg.2 hη.le)
      _ = ε := by field_simp
  have hne : ∀ x, bondChargeC p (((η : ℂ)⁻¹) • c) x (Fin.last (n + 1)) ≠ 0 →
      bondChargeC p c x (Fin.last (n + 1)) ≠ 0 :=
    fun x hx h0 ↦ hx (by rw [bondChargeC_smul, h0, mul_zero])
  refine ChamberDirac.blockMajorant_terminalFineMapsDeriv_le
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) Prod.fst hb0 hb1 hε
    (nbr := nbr) (P := P) (fun z' z'' ↦ ?_) (fun y z' ↦ ?_) (fun z' y ↦ ?_) (fun y z' ↦ ?_)
    (fun z' y ↦ ?_) y y'
  · rw [← chamberDiracDerivC_smul]
    refine (blockMajorant_chamberDiracDerivC_le p γ w ρ β hnbr hε hθ hh
      (fun x hx ↦ hcP x (hne x hx)) hcε' (fun x hx ↦ hz x (hne x hx)) hhop z' z'').trans ?_
    have hind : (0 : ℝ) ≤ if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ P ∧ z'' ∈ P then 1 else 0 := by
      split_ifs <;> norm_num
    calc θ * ε * h * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ P ∧ z'' ∈ P then 1 else 0)
        = θ * h * (ε * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ P ∧ z'' ∈ P then 1 else 0)) := by
          ring
      _ ≤ 8 * (ε * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ P ∧ z'' ∈ P then 1 else 0)) :=
          mul_le_mul_of_nonneg_right hθh (mul_nonneg hε hind)
      _ = _ := by ring
  · exact blockMajorant_blockAverageUnits_le (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1) (by norm_num) hψ32 y z'
  · exact blockMajorant_blockLiftUnits_le (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1) (by norm_num) hψ32' z' y
  · have h' := blockMajorant_blockAverageUnits_mul_diagonal_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ d v.1)
      (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hdP y z' (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if y = z' ∧ y ∈ P then 1 else 0) := h'
      _ = _ := by ring
  · rw [blockMajorant_neg]
    have h' := blockMajorant_diagonal_mul_blockLiftUnits_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ d v.1)
      (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hdP z' y (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if z' = y ∧ z' ∈ P then 1 else 0) := h'
      _ = _ := by
          by_cases hzy : z' = y
          · subst hzy
            ring
          · simp [hzy]

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of the two insertion bounds at the physical coarse operator to the terminal input**
(QED3.tex 31a47c5 l.18222–18227; eq:interacting-enlarged-inverse l.17687–17696,
eq:interacting-enlarged-derivative integrated along a segment l.17712–17726,
eq:interacting-matrix-norms l.17374–17378). PREMISES, named first: the terminal input at the base
connection, `F(z, ψ)` invertible with `‖F(z, ψ)⁻¹‖_ω ≤ 𝒮` (eq:interacting-terminal-input
l.17409–17413; Divergences QED3-ORDERED-CALIBRATION), and the covariance `‖D_k(z, ψ)⁻¹‖ ≤ g_1`
(discharged at a `U(1)` connection by `norm_inv_coarseOperatorC_le_of_circle`). Along the segment
`u ∈ [0, 1]` of the curve `u ↦ (z e^{u c}, ψ e^{u d})`, with the local data of
`blockMajorant_terminalFineMapsDeriv_coarseCurve_le` on the segment, weights `ω ≥ 1`, at most one on
the diagonal, submultiplicative and at most `e` across a neighbour, at most six neighbours, at
most four spin components, `0 ≤ b ≤ 1`, `𝒮 ≥ 1` and `146 ε 𝒮 ≤ 1/2`: for `T ∈ [0, 1]` the
insertion `X(T) = D_k(z, ψ)⁻¹ (D_k(z e^{T c}, ψ e^{T d}) - D_k(z, ψ))` has
`‖X(T)‖ ≤ 2 g_1 C_K' ε` and `‖X(T)‖_{𝔖_1} ≤ 4 g_1 C_K' ε |P|`, `C_K' = 1328 𝒮²`. WEAKER than the
print: `C_K'` for the proof's `C_K = 226 𝒮²`. NOT the source statement. -/
theorem insertionBounds_coarseOperatorC_of_terminalInput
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
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮) (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hS : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ε * 𝒮 ≤ 1 / 2) {g₁ : ℝ}
    (hD : ‖(coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹‖ ≤ g₁) {T : ℝ}
    (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    ‖(coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) -
          coarseOperatorC p γ w ρ β η b μ z ψ)‖ ≤ 2 * g₁ * (1328 * 𝒮 ^ 2) * ε ∧
      traceNorm ((coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) -
          coarseOperatorC p γ w ρ β η b μ z ψ)) ≤ 4 * g₁ * (1328 * 𝒮 ^ 2) * ε * #P := by
  have hηne : η ≠ 0 := hη.ne'
  have hd1 : ∀ x, ‖d x‖ ≤ 3 / 2 * ε := fun x ↦ (hd x).trans
    (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
  have hdη : ∀ x, η * ‖d x‖ ≤ 3 / 2 * (η * ε) := fun x ↦
    calc η * ‖d x‖ ≤ η * (3 / 2 * ε) := mul_le_mul_of_nonneg_left (hd1 x) hη.le
      _ = 3 / 2 * (η * ε) := by ring
  have hsm : 146 * (η * ε) * 𝒮 ≤ η / 2 :=
    calc 146 * (η * ε) * 𝒮 = η * (146 * ε * 𝒮) := by ring
      _ ≤ η * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hη.le
      _ = η / 2 := by ring
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l))
          (ψ * U t)).det ∧
      (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
        (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t))⁻¹ :
          ℝ) ≤ 2 * 𝒮 := fun t ht ↦
    isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment p γ w ρ β η b μ hw hη
      hb0 hb1 hnbr hnbr6 hnbr6' hw1 hwd hwm hwn (εc := η * ε) (mul_nonneg hη.le hε) hθ hh hθh
      h𝔦 hcε hhop ψ d hU hdη hz hψ hψ' (by linarith) hF hS hsm ht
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

open scoped Matrix.Norms.L2Operator in
/-- **eq:interacting-complex-covariance at a `U(1)` connection** (QED3.tex 31a47c5 l.17818–17824;
`g_1 = b₋⁻¹ + 4/μ₋`, l.17784): at a link field of unit modulus with block phases of unit modulus,
equal blocks, `ρ ≥ 0`, Hermitian spins, nonnegative balanced weights and an invertible fine block
operator, the physical coarse operator is invertible and `‖D_k⁻¹‖ ≤ b⁻¹ + 2/μ ≤ b₋⁻¹ + 4/μ₋` for
`0 < b₋ ≤ b`, `0 < μ₋ ≤ μ` (`inv_coarseOperatorC_and_l2_opNorm_le` at `z = u`, `c₀ = c₁ = 1`; the
print's `g_1` carries the complex phases `c₀ = c₁ = √2`, so the bound holds with room). -/
theorem norm_inv_coarseOperatorC_le_of_circle (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {η b μ : ℝ} (hη : 0 < η)
    (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{x | β x = e} = N)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det) {bm μm : ℝ}
    (hbm0 : 0 < bm) (hbm : bm ≤ b) (hμm0 : 0 < μm) (hμm : μm ≤ μ) :
    IsUnit (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det ∧
      ‖(coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹‖ ≤ bm⁻¹ + 4 / μm := by
  have hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Units.val_inv_eq_inv_val, norm_inv, hψ x, inv_one]
  obtain ⟨h1, -, h3⟩ := inv_coarseOperatorC_and_l2_opNorm_le p γ w ρ β η b μ hγ hρ hw0 hw hη
    hb hμ hN0 hN (fun l ↦ (u l : ℂ)) ψ zero_le_one zero_le_one (fun x ↦ (hψ x).le) hψ' hF u
    (by rw [sub_self, norm_zero]; positivity)
  refine ⟨h1, h3.trans ?_⟩
  have h1' : b⁻¹ ≤ bm⁻¹ := inv_anti₀ hbm0 hbm
  have h2 : 2 * 1 * 1 / μ ≤ 4 / μm := by
    rw [div_le_div_iff₀ hμ hμm0]
    nlinarith
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of `|g_D^0| ≤ B_1` at the physical coarse operator to the terminal input**
(QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18169–18172, `B_1` l.18180, condition
l.18190, proof l.18220–18235). PREMISE, named first: the terminal input at the base `U(1)`
connection `u` with unimodular block phases `ψ`: `F(u, ψ)` invertible with `‖F(u, ψ)⁻¹‖_ω ≤ 𝒮`
(eq:interacting-terminal-input l.17409–17413; Divergences QED3-ORDERED-CALIBRATION). The
covariance is discharged (`norm_inv_coarseOperatorC_le_of_circle`, `g_1 = b₋⁻¹ + 4/μ₋`), and the
insertion bounds by `insertionBounds_coarseOperatorC_of_terminalInput`. With the curve data of
that theorem, `0 < b ≤ 1`, `0 < b₋ ≤ b`, `0 < μ₋ ≤ μ`, equal blocks, `ε ≤ x`, `|P| ≤ p` and
`2 g_1 C_K' x ≤ 1/2`, `C_K' = 1328 𝒮²`: for `T ∈ [0, 1]` the trace of the logarithmic series of
`X(T) = D_k(u, ψ)⁻¹ (D_k(u e^{T c}, ψ e^{T d}) - D_k(u, ψ))` has modulus at most
`16 g_1 C_K' p x` (`B_1` at `x = e_*^{2ε}`, `p = p_β`) and exponential
`det D_k(u e^{T c}, ψ e^{T d}) / det D_k(u, ψ)`. WEAKER than the print: `C_K'` for the proof's
`C_K`; the terminal input is a premise. NOT the source statement. -/
theorem norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {η b μ : ℝ} (hη : 0 < η) (hb : 0 < b)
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
    (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{x | β x = e} = N)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (hψu : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ (u l : ℂ) * Complex.exp (t * c l)) x
        (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮) (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det)
    (hS : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ε * 𝒮 ≤ 1 / 2) {bm μm : ℝ} (hbm0 : 0 < bm) (hbm : bm ≤ b)
    (hμm0 : 0 < μm) (hμm : μm ≤ μ) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {p₀ x : ℝ}
    (hP : (#P : ℝ) ≤ p₀) (hεx : ε ≤ x)
    (hcond : 2 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * x ≤ 1 / 2) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ) * Complex.exp (T * c l)) (ψ * U T) -
          coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)) ^ i).trace / i‖ ≤
        16 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * p₀ * x ∧
      Complex.exp
          (∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ) * Complex.exp (T * c l)) (ψ * U T) -
          coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)) ^ i).trace / i) =
        (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ) * Complex.exp (T * c l))
            (ψ * U T)).det /
          (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det := by
  obtain ⟨hDu, hD⟩ := norm_inv_coarseOperatorC_le_of_circle p γ w ρ β hγ hρ hw0 hw hη hb hμ hN0
    hN u ψ hψu hF hbm0 hbm hμm0 hμm
  obtain ⟨hop, htr⟩ := insertionBounds_coarseOperatorC_of_terminalInput p γ w ρ β hw hη hb.le
    hb1 hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hε hθ hh hθh h𝔦 hcP hcε hhop ψ d hU hd hz hψ hψ'
    h𝒮 hF hS hsmall hD hT
  have hg₁ : 0 ≤ bm⁻¹ + 4 / μm := by positivity
  have hx0 : 0 ≤ x := hε.trans hεx
  have hp0 : 0 ≤ p₀ := (Nat.cast_nonneg _).trans hP
  have hC : 0 ≤ 1328 * 𝒮 ^ 2 := by positivity
  have hop' := hop.trans
    (mul_le_mul_of_nonneg_left hεx (mul_nonneg (mul_nonneg zero_le_two hg₁) hC))
  have htr' := htr.trans (show 4 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * ε * #P ≤
      4 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * p₀ * x by
    calc 4 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * ε * #P =
          4 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * (ε * #P) := by ring
      _ ≤ 4 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * (x * p₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hεx hP (Nat.cast_nonneg _) hx0)
            (mul_nonneg (mul_nonneg (by norm_num) hg₁) hC)
      _ = 4 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * p₀ * x := by ring)
  have h := AbelianGauge.norm_tsum_trace_log_inv_mul_le_coarseLogConst hop' htr' hDu hg₁ hC le_rfl
    hp0 hx0 hcond
  refine ⟨h.1, h.2.trans ?_⟩
  rw [add_sub_cancel]

end Curve

end AffineSignedPerm
