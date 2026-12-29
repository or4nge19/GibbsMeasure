/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreePressureError
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartition

/-!
# The free twist-averaged partition of a cubic torus

QED3.tex 31a47c5 prop:term-free-pressure (l.14537–14565): on the unit torus of side `N`, the free
chamber determinant averaged over the harmonic twist,

  `z^free = ∫_{[-π, π]^{n+1}} det(D^ch[q H_θ] + m) dθ / (2π)^{n+1}`,  `q H_{θ, μ} = θ_μ / N`

(l.14546–14556), is positive, and `|log z^free - N^{n+1} p⁰(m)| ≤ ε₅(m N)`
(eq:term-free-average-error, l.14560–14564).

* `freeMatterPartition N γ w ρ M τ`: the twist average of the real part of the free chamber
  determinant at the link field `τ · e^{i θ / N}` (`constantLink`), with the diagonal `M` of
  `chamberDirac` (`M = m + ρ/2 ∑ w` at the lattice mass `m`, the convention of `matterPartition`
  and `fineWeight`) and a background link field `τ`: `τ = 1` is the convention of `fineWeight`;
  the print's antiperiodic `D^ch` (momenta `P_{n,0} = (2πj + π𝟙)/n`, l.14568–14570) is
  `τ = constantLink (π/N)`.
* The units (l.14548, l.14582): the twist connection of the lattice side
  (`twistConnection`, `H_θ = θ r/(2π N)` at `r = 2π/q`) and the connection `θ/(qN)` of the
  renormalisation side (`linkPhaseC`) both have the link phases `e^{iθ_μ/N}` of
  `constantLink (θ/N)`: `circleExp_twistConnection_eq_constantLink`,
  `linkPhaseC_twist_eq_constantLink`. The determinant does not depend on `q`.
* `exists_abs_log_freeMatterPartition_sub_le`: **prop:term-free-pressure for `z^free`**
  (`z^free > 0` and eq:term-free-average-error) at every background `τ = constantLink φ`, from
  the pointwise error `exists_abs_log_det_chamberDirac_sub_le` (eq:term-free-pressure-error) and
  the average over the twist box (`freeMatterPartition_bounds`).
* `exists_matterDefect_matterPartition_le_of_partitionFreeBound`: thm:term-common-partition in
  the shape of `hmat` as a **REDUCTION, NOT the source statement**, at `z^free` this definition:
  the premise eq:term-free-average-error of `matterDefect_matterPartition_le_of_partitionFreeBound`
  is discharged; eq:term-partition-free-bound, the terminal vacuum bound and the stop condition
  at both stops remain premises.

Weaker than the print: the constants `κ`, `C` of `ε₅` are those of
`exists_abs_log_det_chamberDirac_sub_le` (they depend on the spins, the weights and `ρ`; the
print's `C₆` depends on `ρ` only, `κ_(0) = κ_strip`).

## References

* QED3.tex 31a47c5 §subsec:term-free-determinants l.14514–14565, thm:term-common-partition
  l.15103–15149.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCell

namespace AffineSignedPerm

variable {n : ℕ}

/-- Constant link fields multiply by adding their phases. -/
theorem constantLink_mul_constantLink {X : Type*} (φ ψ : Fin (n + 1) → ℝ) :
    (constantLink φ * constantLink ψ : CubicalCell X (Fin (n + 1)) 1 → Circle) =
      constantLink fun μ ↦ φ μ + ψ μ := by
  funext b
  simp only [Pi.mul_apply, constantLink, Circle.exp_add]

/-- **The units of the twist on the renormalisation side** (QED3.tex 31a47c5 l.14548, l.14582):
the connection `H_{θ,μ} = θ_μ/(qN)` has the link phases `e^{iqH} = e^{iθ_μ/N}` of
`constantLink (θ/N)`, for every charge `q ≠ 0`. -/
theorem linkPhaseC_twist_eq_constantLink {X : Type*} {q : ℝ} (hq : q ≠ 0) (N : ℕ) [NeZero N]
    (θ : Fin (n + 1) → ℝ) :
    linkPhaseC (X := X) q (fun l ↦ ((θ l.dir / (q * N) : ℝ) : ℂ)) =
      fun b ↦ ((constantLink (fun μ ↦ θ μ / N) b : Circle) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  funext b
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective b
  rw [linkPhaseC_linkEquiv, constantLink_linkEquiv, Circle.coe_exp]
  congr 1
  push_cast
  field_simp

end AffineSignedPerm

namespace AbelianGauge

open AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The units of the twist on the lattice side** (QED3.tex 31a47c5 l.14548, l.14582): at
`r = 2π/q`, `q ≠ 0`, the link phases `e^{2πi H_θ/r}` of the twist connection
`H_θ = θ r/(2π N)` are those of `constantLink (θ/N)`. -/
theorem circleExp_twistConnection_eq_constantLink {N : ℕ} [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (θ : Fin (n + 1) → ℝ) :
    (fun b ↦ Circle.exp (2 * Real.pi / (2 * Real.pi / q) *
        twistConnection (fun _ : Fin (n + 1) ↦ N) (2 * Real.pi / q) θ b)) =
      (constantLink fun μ ↦ θ μ / N :
        CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  funext b
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective b
  rw [twistConnection_linkEquiv, constantLink_linkEquiv]
  congr 1
  field_simp

/-- Label RV118-e (review RV118, ruling 39): "AS PRINTED at the antiperiodic background;
GENERALISATION in the background, the spins and the dimension; the mass in the carrier's
parametrisation. QED3.tex 31a47c5 l.14552–14558: z^free_{r,n} = ∫_{[−π,π]³} det(D^ch[qH_θ] + m̄η)
dθ/(2π)³, qH_{θ,μ} = θ_μ/n (l.14551, l.14578–14579). freeMatterPartition N γ w ρ M τ is the average
over the twist box of Re det 𝒟[τ·e^{iθ/N}], 𝒟 the chamber Dirac matrix with total diagonal M. The
print's object is the instance γ = diag(σ, −σ) (the determinant is positive there, so the real
part is the determinant), M = m̄η + (ρ/2)Σw, τ antiperiodic (READING of l.14568–14571:
τ = constantLink (π/N), gauge equivalent to cubicBackground; not compiled here). It is free only at
a flat τ; at a general link field it is the twist average of the determinant in that field. For
other spins the real part is a convention and no claim is made." (The gauge equivalence is
compiled in `TerminalFreeBackground`, `freeMatterPartition_cubicBackground`.)

**The free twist-averaged partition** `z^free` of the cubic torus `(ℤ/N)^{n+1}` (QED3.tex
31a47c5 l.14552–14558): `∫_{[-π, π]^{n+1}} Re det 𝒟[τ · e^{iθ/N}] dθ / (2π)^{n+1}`, `𝒟` the
chamber Dirac matrix with spins `γ`, weights `w`, Wilson parameter `ρ`, diagonal `M` and the link
field `τ · constantLink (θ/N)`, `e^{iθ_μ/N} = e^{iqH_{θ,μ}}`. For the doubled spins the
determinant is positive (`det_chamberDirac_fromBlocks_neg_pos`), so the real part is the
determinant; the print's antiperiodic `D^ch` is `τ = constantLink (π/N)`. -/
def freeMatterPartition (N : ℕ) [NeZero N] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) : ℝ :=
  ∫ θ in Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (-Real.pi) Real.pi,
    ((2 * Real.pi) ^ (n + 1))⁻¹ *
      (det (chamberDirac (ZMod.torusCast N) γ w ρ M (τ * constantLink fun μ ↦ θ μ / N))).re

/-- The free chamber determinant is continuous in the twist. -/
theorem continuous_det_chamberDirac_mul_constantLink (N : ℕ) [NeZero N]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) :
    Continuous fun θ : Fin (n + 1) → ℝ ↦
      det (chamberDirac (ZMod.torusCast N) γ w ρ M (τ * constantLink fun μ ↦ θ μ / N)) := by
  refine ((continuous_chamberDirac (ZMod.torusCast N) γ w ρ M).comp ?_).matrix_det
  refine continuous_const.mul (continuous_pi fun b ↦ ?_)
  simp only [constantLink]
  exact (map_continuous Circle.exp).comp ((continuous_apply _).div_const _)

/-- The twist box `[-π, π]^{n+1}` has volume `(2π)^{n+1}`. -/
theorem measureReal_twistBox :
    volume.real (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (-Real.pi) Real.pi) =
      (2 * Real.pi) ^ (n + 1) := by
  have h : (0 : ℝ) ≤ Real.pi - -Real.pi := by linarith [Real.pi_pos]
  rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  simp only [Real.volume_Icc, ENNReal.toReal_ofReal h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- **`z^free` is an average**: pointwise bounds `a ≤ Re det 𝒟[τ · e^{iθ/N}] ≤ b` in the twist
give `a ≤ z^free ≤ b`. -/
theorem freeMatterPartition_bounds (N : ℕ) [NeZero N] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) {a b : ℝ}
    (h : ∀ θ : Fin (n + 1) → ℝ,
      a ≤ (det (chamberDirac (ZMod.torusCast N) γ w ρ M (τ * constantLink fun μ ↦ θ μ / N))).re ∧
        (det (chamberDirac (ZMod.torusCast N) γ w ρ M
          (τ * constantLink fun μ ↦ θ μ / N))).re ≤ b) :
    a ≤ freeMatterPartition N γ w ρ M τ ∧ freeMatterPartition N γ w ρ M τ ≤ b := by
  set S := Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (-Real.pi) Real.pi with hS
  set f : (Fin (n + 1) → ℝ) → ℝ := fun θ ↦
    (det (chamberDirac (ZMod.torusCast N) γ w ρ M (τ * constantLink fun μ ↦ θ μ / N))).re
    with hf
  have hfc : Continuous f :=
    Complex.continuous_re.comp (continuous_det_chamberDirac_mul_constantLink N γ w ρ M τ)
  have hSc : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hint : IntegrableOn f S := hfc.continuousOn.integrableOn_compact hSc
  have hca : IntegrableOn (fun _ : Fin (n + 1) → ℝ ↦ a) S :=
    continuous_const.continuousOn.integrableOn_compact hSc
  have hcb : IntegrableOn (fun _ : Fin (n + 1) → ℝ ↦ b) S :=
    continuous_const.continuousOn.integrableOn_compact hSc
  have hc : 0 < (2 * Real.pi) ^ (n + 1) := pow_pos (by positivity) _
  have hz : freeMatterPartition N γ w ρ M τ = ((2 * Real.pi) ^ (n + 1))⁻¹ * ∫ θ in S, f θ := by
    rw [freeMatterPartition, integral_const_mul]
  have hlo : ∫ _ in S, a ≤ ∫ θ in S, f θ := setIntegral_mono_on hca hint hSm fun θ _ ↦ (h θ).1
  have hhi : ∫ θ in S, f θ ≤ ∫ _ in S, b := setIntegral_mono_on hint hcb hSm fun θ _ ↦ (h θ).2
  rw [setIntegral_const, measureReal_twistBox, smul_eq_mul] at hlo hhi
  rw [hz]
  exact ⟨(le_inv_mul_iff₀ hc).2 hlo, (inv_mul_le_iff₀ hc).2 hhi⟩

/-- Label RV118-f (review RV118, ruling 39): "WEAKER THAN THE PRINT in the constants: κ > 0 and
C ≥ 0 are existential and depend on the spins, the weights, ρ and the dimension (the print:
C₆ = C₆(ρ), κ_(0) = κ_strip, l.14537–14543). Otherwise as printed (z^free > 0 and
eq:term-free-average-error, l.14559–14564, x = mN = m̄R). GENERALISATION: every constant
background, every dimension n + 1 ≥ 2."

**prop:term-free-pressure for `z^free`** (QED3.tex 31a47c5 l.14537–14565: `z^free > 0` and
eq:term-free-average-error): for the doubled spins `diag(σ_μ, -σ_μ)` of Hermitian `σ` with the
Clifford relations, balanced positive weights and `ρ > 0`, there are `κ > 0` and `C ≥ 0` such
that at every lattice mass `0 < m ≤ 1`, every side `N` and every constant background
`τ = constantLink φ` (in particular the print's antiperiodic `φ = π/N`),
`z^free > 0` and `|log z^free - N^{n+1} p⁰(m)| ≤ ε₅(m N) = C (-log (1 - e^{-κ m N}))`.
The constants are those of `exists_abs_log_det_chamberDirac_sub_le` (they depend on `σ`, `w`,
`ρ`; the print's `C₆` depends on `ρ` only). -/
theorem exists_abs_log_freeMatterPartition_sub_le {σ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hn : 1 ≤ n) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ (N : ℕ) [NeZero N]
      (φ : Fin (n + 1) → ℝ),
      0 < freeMatterPartition N (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
          (m + ρ / 2 * ∑ i, w i) (constantLink φ) ∧
        |Real.log (freeMatterPartition N (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
            (m + ρ / 2 * ∑ i, w i) (constantLink φ)) -
          (N : ℝ) ^ (n + 1) * freeChamberPressure (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m| ≤
          C * -Real.log (1 - Real.exp (-(κ * m * N))) := by
  obtain ⟨κ, hκ, C, hC, hb⟩ := exists_abs_log_det_chamberDirac_sub_le hn hσ hσσ hw hρ hw0
  refine ⟨κ, hκ, C, hC, fun m hm hm1 N _ φ ↦ ?_⟩
  set P := (N : ℝ) ^ (n + 1) * freeChamberPressure (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m
    with hPdef
  set e := C * -Real.log (1 - Real.exp (-(κ * m * N))) with hedef
  have hD : ∀ θ : Fin (n + 1) → ℝ,
      Real.exp (P - e) ≤ (det (chamberDirac (ZMod.torusCast N)
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
          (constantLink φ * constantLink fun μ ↦ θ μ / N))).re ∧
        (det (chamberDirac (ZMod.torusCast N) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
          (m + ρ / 2 * ∑ i, w i) (constantLink φ * constantLink fun μ ↦ θ μ / N))).re ≤
          Real.exp (P + e) := by
    intro θ
    rw [constantLink_mul_constantLink]
    have hpos := (Complex.pos_iff.mp (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast N) w ρ
      (m + ρ / 2 * ∑ i, w i) hσ hρ.le (fun i ↦ (hw0 i).le) (by simpa using hm)
      (constantLink fun μ ↦ φ μ + θ μ / N))).1
    have h := hb m hm hm1 N (ZMod.torusCast N) (fun μ ↦ ZMod.torusCast_single N μ)
      (fun μ ↦ φ μ + θ μ / N)
    obtain ⟨h1, h2⟩ := abs_le.1 h
    constructor
    · rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 (by linarith)
    · rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨hlo, hhi⟩ := freeMatterPartition_bounds N _ w ρ _ (constantLink φ) hD
  have hz := (Real.exp_pos _).trans_le hlo
  refine ⟨hz, abs_le.2 ⟨?_, ?_⟩⟩
  · have h := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at h
    linarith
  · have h := Real.log_le_log hz hhi
    rw [Real.log_exp] at h
    linarith

/-- **Witness of `exists_abs_log_freeMatterPartition_sub_le`**: its hypotheses hold for the Pauli
matrices, the standard weights `(6, 6√2, 6√2, 6)` and `ρ = 1`, so `z^free > 0` at lattice mass
`1` on every cubic torus and at every constant background. -/
theorem freeMatterPartition_pauli_pos (N : ℕ) [NeZero N] (φ : Fin 3 → ℝ) :
    0 < freeMatterPartition N (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      ![6, 6 * √2, 6 * √2, 6] 1
      (1 + 1 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (constantLink φ) := by
  obtain ⟨κ, -, C, -, h⟩ := exists_abs_log_freeMatterPartition_sub_le (n := 2) (by norm_num)
    isHermitian_pauli pauli_mul_add_pauli_mul sum_smul_bondDirection_standard one_pos
    standardWeights_pos
  exact (h 1 one_pos le_rfl N φ).1

/-- **thm:term-common-partition in the shape of `hmat` at the carrier's `z^free`** (QED3.tex
31a47c5 l.15103–15149): REDUCTION, NOT the source statement. For the doubled spins of Hermitian
`σ` with the Clifford relations, balanced positive weights and `ρ > 0`, there are `κ > 0`,
`C ≥ 0` such that, at `z_{r,n} = matterPartition n`, `z_{r,Ln} = matterPartition (L n)` and
`z^free = freeMatterPartition` at the free lattice mass `0 < m ≤ 1` (any constant backgrounds),
the premises, first, eq:term-partition-free-bound at both stops (l.15031–15037), the terminal
vacuum `|V_k| ≤ e_*^α` at both (l.15119–15124) and the stop condition `e_*^α ≤ 1/8` at both
(l.14837), with `m n = μ̂_s L^{T+s}` (`= m̄ R_*`, l.13471), give
`|D_mat| ≤ C_mat = (L³ + 1)(ε₅(1/L) + 1)` and `hmat` at `C_mat`. The premise
eq:term-free-average-error of `matterDefect_matterPartition_le_of_partitionFreeBound` is
discharged by `exists_abs_log_freeMatterPartition_sub_le`, and `m̄ R_* > 1/L` (l.15147) by
`inv_lt_depthMass_mul_pow`. -/
theorem exists_matterDefect_matterPartition_le_of_partitionFreeBound
    {σ : Fin 3 → Matrix s s ℂ} {wt : Fin 4 → ℝ} {ρ : ℝ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, wt i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < wt i) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∀ {L : ℕ} (n : ℕ) [NeZero L] [NeZero n] (q M : ℝ)
      (φ₁ φ₂ : Fin 3 → ℝ) {m mbar v V₁ V₂ e₁ e₂ α : ℝ} (T d : ℕ),
      |Real.log (matterPartition n q σ wt ρ M) -
          Real.log (freeMatterPartition n (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) wt ρ
            (m + ρ / 2 * ∑ i, wt i) (constantLink φ₁)) - v * (n : ℝ) ^ 3 + V₁| ≤
        2 * e₁ ^ α →
      |Real.log (matterPartition (L * n) q σ wt ρ M) -
          Real.log (freeMatterPartition (L * n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) wt ρ
            (m + ρ / 2 * ∑ i, wt i) (constantLink φ₂)) - v * ((L * n : ℕ) : ℝ) ^ 3 + V₂| ≤
        2 * e₂ ^ α →
      |V₁| ≤ e₁ ^ α → |V₂| ≤ e₂ ^ α → e₁ ^ α ≤ 1 / 8 → e₂ ^ α ≤ 1 / 8 →
      1 < L → 0 < m → m ≤ 1 → 0 < mbar → m * n = depthMass L mbar d * (L : ℝ) ^ (T + d) →
      |matterDefect L (matterPartition n q σ wt ρ M) (matterPartition (L * n) q σ wt ρ M)| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition n q σ wt ρ M) (matterPartition (L * n) q σ wt ρ M) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, hfree⟩ :=
    exists_abs_log_freeMatterPartition_sub_le (n := 2) (by norm_num) hσ hσσ hw hρ hw0
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L n _ _ q M φ₁ φ₂ m mbar v V₁ V₂ e₁ e₂ α T d hPF₁ hPF₂ hV₁ hV₂ he₁ he₂ hL hm hm1 hmbar
    hmn
  have hE₁ := (hfree m hm hm1 n φ₁).2
  have hE₂ := (hfree m hm hm1 (L * n) φ₂).2
  have hLn : ((L * n : ℕ) : ℝ) = (L : ℝ) * n := Nat.cast_mul L n
  rw [show κ * m * (n : ℝ) = κ * (depthMass L mbar d * (L : ℝ) ^ (T + d)) by
    rw [← hmn]; ring] at hE₁
  rw [show κ * m * ((L * n : ℕ) : ℝ) =
      κ * ((L : ℝ) * (depthMass L mbar d * (L : ℝ) ^ (T + d))) by
    rw [← hmn, hLn]; ring] at hE₂
  exact matterDefect_matterPartition_le_of_partitionFreeBound hL n q σ wt ρ M T d hPF₁ hPF₂
    hV₁ hV₂ hE₁ hE₂ he₁ he₂ hC hκ hmbar

end AbelianGauge
