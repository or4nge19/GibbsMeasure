/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistStrip
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistBase
public import GibbsMeasure.Model.ChamberDirac.ComplexLinkField
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity

/-!
# The periodicity of the one-cell coarse logarithm in the complex twist

QED3.tex 31a47c5, proof of prop:interacting-one-cell (l.18354–18374): `g_D^θ` "is holomorphic
there and `2π`-periodic in each twist variable" on the complex strip, a hypothesis of the twist
suppression eq:interacting-twist-suppression (l.18376–18394). At the twisted coarse operator
`D(c_θ) = twistCoarseOperatorC` (the base of the complex-twist statements of the carrier), with the
link field of the insertion `c_θ · Z` and the block phases `ψ_θ · V` for ANY link multiplier `Z`
and ANY site multiplier `V` (the insertion curve `Z = e^{T c}`, `V = U_T` of
`norm_tsum_trace_log_twistCoarseOperatorC_le_of_terminalInput` is one instance): the trace of the
logarithmic series of `X(θ) = D(c_θ)⁻¹ (D(c_θ Z, ψ_θ V) - D(c_θ))` is unchanged by
`θ ↦ θ + 2π e_ν` for every complex `θ`. The shift conjugates both operators by one diagonal gauge
(`coarseOperatorC_gauge`, the factors of `det_twistCoarseOperatorC_add_two_pi`, l.14770–14776),
and a similarity preserves the trace powers of the insertion
(`Matrix.trace_pow_conj_inv_mul_sub`).

* `AffineSignedPerm.tsum_trace_log_twistCoarseOperatorC_add_two_pi`: the periodicity.
* `AffineSignedPerm.tsum_trace_log_twistCoarseOperatorC_add_two_pi_witness`: its hypotheses and its
  conclusion at the chamber data (the torus projection, the standard weights of l.731–735).

## References

* QED3.tex 31a47c5: l.731–735, l.946–949, l.14770–14776, l.18169–18172, l.18354–18394.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac LatticeGauge Complex Real AbelianGauge CubicalCell

namespace AffineSignedPerm

section Periodic

variable {n L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ η b μ : ℝ)

/-- **The one-cell coarse logarithm is `2π`-periodic in each complex twist** (QED3.tex 31a47c5
proof of prop:interacting-one-cell l.18369–18374, "`2π`-periodic in each twist variable", the
periodicity premise of eq:interacting-twist-suppression l.18376–18394). WEAKER than the print's
sentence, said first: periodicity only (the holomorphy in `θ` and the bound on the strip are not
stated here); the base is the pure twist `c_θ` of `twistCoarseOperatorC` (no seam).
GENERALISATION: every complex twist `θ`, every direction `ν₀`, every link multiplier `Z` and every
site multiplier `V` of the inserted operator. For balanced weights, `η ≠ 0` and `p` sending unit
vectors to unit vectors:
`∑_i (-1)^{i+1} tr(X(θ + 2π e_{ν₀})^i)/i = ∑_i (-1)^{i+1} tr(X(θ)^i)/i`,
`X(θ) = D(c_θ)⁻¹ (D(c_θ Z, ψ_θ V) - D(c_θ))`. Proof: with `c(x) = e^{2πi x_{ν₀}/(L^k J)}` on the
fine sites and `κ(y) = e^{2πi centre_{ν₀}(y)/(L^k J)}` on the coarse sites, the shifted link field
has the bond phases of the old one conjugated by `c` (`bondPhaseC_twist_add_two_pi`, times the
bond phases of `Z`, `bondPhaseC_mul`) and the shifted block phases are `ψ_θ c κ⁻¹`
(`twistBlockPhase_add_two_pi`); so both operators are `diag(κ)⁻¹ (·) diag(κ)` of the old ones
(`coarseOperatorC_gauge`) and the trace powers agree (`Matrix.trace_pow_conj_inv_mul_sub`). -/
theorem tsum_trace_log_twistCoarseOperatorC_add_two_pi
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : η ≠ 0)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) (θ : Fin (n + 1) → ℂ) (ν₀ : Fin (n + 1))
    (Z : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1 → ℂ)
    (V : (Fin (n + 1) → ZMod (L ^ k * J)) → ℂˣ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ η b μ (θ + Pi.single ν₀ (2 * π : ℂ)))⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
            (fun l ↦ constantLinkC (fun ν ↦ (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) ν /
              ((L ^ k * J : ℕ) : ℂ)) l * Z l)
            (twistBlockPhase L k J (θ + Pi.single ν₀ (2 * π : ℂ)) * V) -
          twistCoarseOperatorC p γ w ρ η b μ (θ + Pi.single ν₀ (2 * π : ℂ)))) ^ i).trace / i =
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Z l)
            (twistBlockPhase L k J θ * V) -
          twistCoarseOperatorC p γ w ρ η b μ θ)) ^ i).trace / i := by
  set c : (Fin (n + 1) → ZMod (L ^ k * J)) → ℂˣ :=
    fun x ↦ Circle.toUnits (ZMod.toCircle (x ν₀))
  set κ : (Fin (n + 1) → ZMod J) → ℂˣ :=
    fun y ↦ Circle.toUnits (ZMod.toCircle (torusBlockCenter (L ^ k) J y ν₀))
  have hψ : twistBlockPhase L k J (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) =
      fun x ↦ twistBlockPhase L k J θ x * c x * (κ (torusBlockIndex (L ^ k) J x))⁻¹ :=
    funext fun x ↦ twistBlockPhase_add_two_pi θ ν₀ x
  have hψV : twistBlockPhase L k J (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) * V =
      fun x ↦ (twistBlockPhase L k J θ * V) x * c x * (κ (torusBlockIndex (L ^ k) J x))⁻¹ := by
    rw [hψ]
    funext x
    simp only [Pi.mul_apply]
    simp only [mul_assoc, mul_comm]
  have hg := coarseOperatorC_gauge p γ w ρ (torusBlockIndex (L ^ k) J) η b μ hw
    (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ))
    (constantLinkC fun ν ↦ (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) ν /
      ((L ^ k * J : ℕ) : ℂ))
    (twistBlockPhase L k J θ) c κ hη (fun x i ↦ bondPhaseC_twist_add_two_pi p hp θ ν₀ x i)
  have hg₁ := coarseOperatorC_gauge p γ w ρ (torusBlockIndex (L ^ k) J) η b μ hw
    (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Z l)
    (fun l ↦ constantLinkC (fun ν ↦ (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) ν /
      ((L ^ k * J : ℕ) : ℂ)) l * Z l)
    (twistBlockPhase L k J θ * V) c κ hη (fun x i ↦ by
      change bondPhaseC p ((constantLinkC fun ν ↦ (θ + Pi.single ν₀ (2 * π : ℂ) :
          Fin (n + 1) → ℂ) ν / ((L ^ k * J : ℕ) : ℂ)) * Z) x i =
        (((c x.1)⁻¹ : ℂˣ) : ℂ) *
          bondPhaseC p ((constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) * Z) x i *
          (c (chamberNeighbor p x i).1 : ℂ)
      rw [bondPhaseC_mul, bondPhaseC_mul, bondPhaseC_twist_add_two_pi p hp θ ν₀ x i]
      ring)
  have hκκ : diagonal (fun a : (Fin (n + 1) → ZMod J) × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
      diagonal (fun a : (Fin (n + 1) → ZMod J) × s ↦ (κ a.1 : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  unfold twistCoarseOperatorC
  rw [hψV, hψ, hg, hg₁]
  exact tsum_congr fun i ↦ by rw [Matrix.trace_pow_conj_inv_mul_sub hκκ]

end Periodic

section Witness

/-- **The periodicity of the one-cell coarse logarithm at the chamber data** (witness of
`tsum_trace_log_twistCoarseOperatorC_add_two_pi`). NOT shown, said first: the value of the series
(it is not shown non-zero), its holomorphy in `θ` and its bound on the strip. Shown, on the
three-dimensional torus of side `L^k J` with the projection
`p = (Int.castAddHom (ZMod (L^k J))).compLeft (Fin 3)`, the standard chamber weights
`w = (6, 6√2, 6√2, 6)` (eq:reg-standard-weights l.731–735), the coefficient `η = L^{-k}`, the
twist `θ = (π, π, π)` (where the antiperiodic base of l.946–949 is read; a reading, not compiled)
and the direction `ν₀ = 0`: each hypothesis holds (`p` sends unit vectors to unit vectors, the
weights balance the bond directions, `η ≠ 0`), and the trace of the logarithmic series of `X(θ)`
is unchanged by `θ ↦ θ + 2π e_0`, for all spin matrices `γ`, all `ρ`, `b`, `μ`, every link
multiplier `Z` and every site multiplier `V`. -/
theorem tsum_trace_log_twistCoarseOperatorC_add_two_pi_witness (L k J : ℕ) [NeZero L]
    [NeZero J] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
    (ρ b μ : ℝ) (Z : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * J)) (Fin (2 + 1)) 1 → ℂ)
    (V : (Fin (2 + 1) → ZMod (L ^ k * J)) → ℂˣ) :
    let p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * J)) :=
      (Int.castAddHom (ZMod (L ^ k * J))).compLeft (Fin (2 + 1))
    let w : Fin (2 + 2) → ℝ := ![6, 6 * √2, 6 * √2, 6]
    let η : ℝ := ((L ^ k : ℕ) : ℝ)⁻¹
    let θ : Fin (2 + 1) → ℂ := fun _ ↦ (π : ℂ)
    (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) ∧ (∀ r, ∑ i, w i • bondDirection r i = 0) ∧
      η ≠ 0 ∧
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC p γ w ρ η b μ (θ + Pi.single (0 : Fin (2 + 1)) (2 * π : ℂ)))⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
              (fun l ↦ constantLinkC (fun ν ↦ (θ + Pi.single (0 : Fin (2 + 1)) (2 * π : ℂ) :
                Fin (2 + 1) → ℂ) ν / ((L ^ k * J : ℕ) : ℂ)) l * Z l)
              (twistBlockPhase L k J (θ + Pi.single (0 : Fin (2 + 1)) (2 * π : ℂ)) * V) -
            twistCoarseOperatorC p γ w ρ η b μ
              (θ + Pi.single (0 : Fin (2 + 1)) (2 * π : ℂ)))) ^ i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Z l)
              (twistBlockPhase L k J θ * V) -
            twistCoarseOperatorC p γ w ρ η b μ θ)) ^ i).trace / i := by
  have hp : ∀ ν, (Int.castAddHom (ZMod (L ^ k * J))).compLeft (Fin (2 + 1)) (Pi.single ν 1) =
      Pi.single ν 1 := fun ν ↦ by
    funext ν'
    by_cases hν : ν' = ν
    · subst hν
      simp
    · simp [Pi.single_eq_of_ne hν]
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero k (NeZero.ne L)))
  have H := tsum_trace_log_twistCoarseOperatorC_add_two_pi
    ((Int.castAddHom (ZMod (L ^ k * J))).compLeft (Fin (2 + 1))) γ ![6, 6 * √2, 6 * √2, 6] ρ
    ((L ^ k : ℕ) : ℝ)⁻¹ b μ sum_smul_bondDirection_standard hη hp (fun _ ↦ (π : ℂ))
    (0 : Fin (2 + 1)) Z V
  exact ⟨hp, sum_smul_bondDirection_standard, hη, H⟩

end Witness

end AffineSignedPerm
