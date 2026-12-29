/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SampledContact
public import GibbsMeasure.Model.ChamberDirac.FreeResponsePlacement

/-!
# The fixed-`R` limit of the free quartic chamber response

[QED3], proof of `prop:response-fourth` (L16043–16069). In the antiperiodic chamber at spacing
`η = R/N`, with the positive free mass `m = m̄η` (chamber mass `M = m̄η + (ρ/2)∑ᵢ wᵢ`) and the
probe connection `B = ηA`:

* `quarticChamberResponse_translate`: `b_ch` is unchanged by a lattice translation of the probe
  for a translation invariant background (L15917–15925);
* `constantLink_translate`: the constant background `τ` is translation invariant;
* `tendsto_quarticChamberResponse`: reduction of the first line of eq:response-fourth-errors
  (`b_ch(η, R) → b_R(f)`) to the uniform approximation of L16010–16012: for a link field `A_N`
  with `|A_N| ≤ C` whose values `A_N(x, ν)`, `A_N(x - e_ν, ν)` are uniformly within `ε_N → 0` of
  `a_ν(ηx)`, `b_ch → -6 tr (S^R_{m̄/κ} iγ·a^R)⁴` (`κ = lightCoeff w`). The proof is the trace
  expansion eq:response-fourth-identity (`quarticChamberResponse_eq_trace`), the four vanishing
  contact traces (`tendsto_trace_contact`) and the `𝔖₄` limit of `-6 tr Y₁⁴`
  (`tendsto_trace_pow_four_inv_chamberDirac_mul_probeVertex`). Its instance at the sampled
  periodic probe of [QED3] eq:response-periodic-probe proves the fixed-`R` clause only
  (`tendsto_quarticChamberResponse_sampledProbe`); the whole proposition is
  `tendsto_quarticChamberResponse_twoForm` (host form
  `tendsto_quarticChamberResponse_sampledProbe_doubledPauli`).

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), §`subsec:response-conventions` and proof of
  `prop:response-fourth` (L15866–16069).
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap MeasureTheory MeasureTheory.Lp SchwartzMap
open CubicalCell (linkEquiv)
open scoped Topology

noncomputable section

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **Translation placement of `b_ch`** ([QED3] L15917–15925): for a translation invariant
background, translating the real probe cochain leaves `b_ch = (log N₀)⁽⁴⁾(0)` unchanged. -/
theorem quarticChamberResponse_translate (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (a : X)
    (hτ : (fun c : CubicalCell X (Fin (n + 1)) 1 ↦ τ ⟨c.site + a, c.dirs⟩) = τ)
    (B : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    quarticChamberResponse p γ w ρ M τ (fun c ↦ B ⟨c.site + a, c.dirs⟩) =
      quarticChamberResponse p γ w ρ M τ B := by
  rw [quarticChamberResponse, quarticChamberResponse,
    chamberFreeRatio_translate p γ w ρ M τ a hτ B]

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
/-- The constant background is translation invariant. -/
theorem constantLink_translate [Add X] (φ : Fin (n + 1) → ℝ) (a : X) :
    (fun c : CubicalCell X (Fin (n + 1)) 1 ↦ constantLink φ ⟨c.site + a, c.dirs⟩) =
      constantLink φ :=
  rfl

/-- **The fixed-`R` limit of the quartic chamber response at a general link field**: reduction
of the first line of [QED3] eq:response-fourth-errors (`b_ch(η, R) → b_R(f)`) to the uniform
approximation of L16010–16012. In the antiperiodic background at `η = R/N`, with chamber mass
`m̄η + (ρ/2)∑ᵢ wᵢ` and probe connection `B = ηA_N`, for a link field with `|A_N| ≤ C` whose values
`A_N(x, ν)`, `A_N(x - e_ν, ν)` are uniformly within `ε_N → 0` of `a_ν((R/N) x)`,
`b_ch → -6 tr (S^R_{m̄/κ} iγ·a^R)⁴` (`κ = lightCoeff w`; at the standard weights `κ = 1`). -/
theorem tendsto_quarticChamberResponse
    {p : ∀ N : ℕ+, (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (2 + 1) → Matrix s s ℂ}
    {w : Fin (2 + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R)
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    {A : ∀ N : ℕ+, CubicalCell (Fin (2 + 1) → ZMod (N : ℕ)) (Fin (2 + 1)) 1 → ℝ} {C : ℝ}
    (hC : ∀ N b, |A N b| ≤ C) {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hA : ∀ N x ν, |A N (linkEquiv (x, ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N)
    (hA' : ∀ N x ν, |A N (linkEquiv (x - p N (Pi.single ν 1), ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N) :
    Tendsto (fun N : ℕ+ ↦ quarticChamberResponse (p N) γ w ρ
        (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ Real.pi / (N : ℕ))
        (fun b ↦ R / (N : ℕ) * A N b)) atTop
      (𝓝 (-6 * ((diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ)
          (div_pos hmbar (lightCoeff_pos hw0)) R ∘L
        diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν)))
          a).toBoundedContinuousFunction) ^ 4).trace)) := by
  have hT := tendsto_trace_pow_four_inv_chamberDirac_mul_probeVertex hp hγ hγγ hw hρ hw0 hmbar
    hR (fun N : ℕ+ ↦ mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i) a hC hε hA hA'
  obtain ⟨h4, h13, h22, h112⟩ := tendsto_trace_contact hp hγ hγγ hw hρ hw0 hmbar hR
    (fun N : ℕ+ ↦ mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i) hC
  have key := (((h4.sub (h13.const_mul 4)).sub (h22.const_mul 3)).add
    (h112.const_mul 12)).sub (hT.const_mul 6)
  have key' := key.congr fun N ↦ by
    have hm : 0 < mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i - ρ / 2 * ∑ i, w i := by
      rw [add_sub_cancel_right]
      exact mul_pos hmbar (div_pos hR (Nat.cast_pos.2 N.pos))
    exact (quarticChamberResponse_eq_trace (p N) w ρ _ (constantLink fun _ ↦ Real.pi / (N : ℕ))
      (fun b ↦ R / (N : ℕ) * A N b) hγ hρ.le (fun i ↦ (hw0 i).le) hm).symm
  simpa only [mul_zero, sub_zero, zero_sub, add_zero, neg_mul] using key'

end AffineSignedPerm
