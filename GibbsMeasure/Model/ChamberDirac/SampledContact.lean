/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SampledResponseTrace
public import GibbsMeasure.Model.ChamberDirac.FreeContactBound
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.TraceHolder
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The Schatten norms of `R_η` and the vanishing contact traces

[QED3], proof of `prop:response-fourth`, *Contact terms* (L16043–16065). In the antiperiodic chamber
at spacing `η = R/N` the physical inverse is `R_η = η (D^ch[0] + m̄η)⁻¹`.

* `chamberDirac_blochMomentum_antiperiodic_eq_chamberSymbol`: the Bloch block of the antiperiodic
  chamber operator at `P` is the chamber symbol at `η P_{k(P)}`;
* `tsum_ofReal_norm_ite_smul_ringInverse_chamberSymbol_pow`: the fibres of `ι R_η ι*` are the
  Bloch blocks `η r(P)` of `R_η`, `r(P) = ‖𝒟(π/N + 2πP/N)⁻¹‖` (`inverseSymbolNorm`);
* `eSchattenNorm_toEuclideanCLM_smul_ringInverse_chamberDirac_pow_le`:
  `‖R_η‖_l^l ≤ |V| ∑_P (η r(P))^l` for every `l ≥ 1`;
* `exists_eSchattenNorm_smul_ringInverse_chamberDirac_le` ([QED3] L16053–16058, "by counting
  frequency shells"): `‖R_η‖_{𝔖₁} = O_R(η⁻²)`, `‖R_η‖²_{𝔖₂} = O_R(η⁻¹)` and
  `‖R_η‖³_{𝔖₃} = O_R(1 + |log η|)`, from the momentum sums `exists_sum_inverseSymbolNorm_pow_le`;
* `exists_norm_trace_contact_le` ([QED3] L16059–16061): with `Yⱼ = G_η Dⱼ = η^{j-1} R_η V_{j,η}`,
  the contact traces `Tr Y₄`, `Tr Y₁Y₃`, `Tr Y₂²`, `Tr Y₁²Y₂` of eq:response-fourth-identity are
  `O(η)`, `O(η)`, `O(η)`, `O(η(1 + |log η|))` (trace Hölder, `TraceHolder`);
* `tendsto_trace_contact` ([QED3] L16061, "They vanish"): the four contact traces tend to `0`.

The Schatten norms are those of the lattice operator; `ι R_η ι*` (the source's `R_η`, extended by
zero) has the same ones (`ContinuousLinearMap.eSchattenNorm_comp_comp_adjoint_eq`).

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L16043–16065.
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

omit [Fintype s] in
/-- The Bloch block at `P` of the antiperiodic chamber operator at lattice mass `m` is the chamber
symbol at the momentum `η P_{k(P)}`, `η = R/N`. -/
theorem chamberDirac_blochMomentum_antiperiodic_eq_chamberSymbol {N : ℕ} [NeZero N]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ m : ℝ) {R : ℝ} (hR : R ≠ 0)
    (P : Fin (n + 1) → ZMod N) :
    chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ (m + ρ / 2 * ∑ i, w i)
        (constantLink (blochMomentum (fun _ ↦ Real.pi / N) P)) =
      chamberSymbol γ w ρ m fun μ ↦ R / N *
        EuclideanSpace.shiftedLatticePoint (Real.pi / R) (fun μ ↦ antiperiodicRep N (P μ)) μ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have e : (fun μ ↦ R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R)
      (fun μ ↦ antiperiodicRep N (P μ)) μ) = antiperiodicMomentum N P := by
    funext μ
    simp only [antiperiodicMomentum, EuclideanSpace.shiftedLatticePoint, PiLp.toLp_apply]
    field_simp
  rw [e, chamberSymbol, momentumLink, constantLink_blochMomentum_antiperiodic]

/-- **The fibres of `ι R_η ι*` are the Bloch blocks of `R_η`**: summing the `l`-th powers of the
fibre norms of `1_{𝓑_η}(P_k) η 𝒟_{m̄η}(ηP_k)⁻¹` over `k ∈ ℤ^(n+1)` is summing `(η r(P))^l`
over the torus momenta, `r(P) = ‖𝒟(π/N + 2πP/N)⁻¹‖`. -/
theorem tsum_ofReal_norm_ite_smul_ringInverse_chamberSymbol_pow {N : ℕ} [NeZero N]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ mbar : ℝ) {R : ℝ} (hR : 0 < R)
    {l : ℕ} (hl : l ≠ 0) :
    ∑' k : Fin (n + 1) → ℤ, ENNReal.ofReal ‖toEuclideanCLM (𝕜 := ℂ)
      (if ∀ μ, -Real.pi < R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
          R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi then
        Complex.ofReal (R / N) • Ring.inverse (chamberSymbol γ w ρ (mbar * (R / N))
          fun μ ↦ R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ) else 0)‖ ^ l =
    ∑ P : Fin (n + 1) → ZMod N, ENNReal.ofReal (R / N *
      inverseSymbolNorm γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i) (fun _ ↦ Real.pi / N) P) ^ l := by
  have hη : 0 < R / N := div_pos hR (Nat.cast_pos.2 (NeZero.pos N))
  have hg : Function.Injective fun (P : Fin (n + 1) → ZMod N) μ ↦ antiperiodicRep N (P μ) :=
    fun P Q h ↦ funext fun μ ↦ by
      rw [← antiperiodicRep_cast (P μ), ← antiperiodicRep_cast (Q μ)]
      exact congrArg (fun k : Fin (n + 1) → ℤ ↦ ((k μ : ℤ) : ZMod N)) h
  refine (hg.tsum_eq ?_).symm.trans ?_
  · intro k hk
    by_contra hnot
    refine hk ?_
    dsimp only
    rw [ite_eq_right_iff.2 fun h ↦ absurd ((forall_neg_pi_lt_and_le_pi_iff_exists hR.ne' k).1 h)
      hnot, map_zero, _root_.norm_zero, ENNReal.ofReal_zero, zero_pow hl]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [ite_eq_left ((forall_neg_pi_lt_and_le_pi_iff_exists hR.ne' _).2 ⟨P, rfl⟩),
      ← chamberDirac_blochMomentum_antiperiodic_eq_chamberSymbol γ w ρ _ hR.ne' P,
      Matrix.l2_opNorm_toEuclideanCLM, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hη.le, ← Matrix.nonsing_inv_eq_ringInverse]
    rfl

/-- **The Schatten powers of `R_η` are dominated by its momentum sums**: for the antiperiodic
chamber operator at lattice mass `m̄η`, `η = R/N`, and every `l ≥ 1`,
`‖R_η‖_l^l ≤ |V| ∑_P (η r(P))^l`, `R_η = η (D^ch[0] + m̄η)⁻¹`, `r(P) = ‖𝒟(π/N + 2πP/N)⁻¹‖`
(`lp.eSchattenNorm_diagonal_pow_le` for the multiplier `ι R_η ι*`). -/
theorem eSchattenNorm_toEuclideanCLM_smul_ringInverse_chamberDirac_pow_le {N : ℕ} [NeZero N]
    {pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) {mbar R : ℝ} (hmbar : 0 < mbar) (hR : 0 < R) {l : ℕ} (hl : l ≠ 0) :
    (toEuclideanCLM (𝕜 := ℂ) (Complex.ofReal (R / N) •
        Ring.inverse (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N)))).eSchattenNorm l ^ l ≤
      Fintype.card ((Unit × SignedPerm (Fin (n + 1))) × s) *
        ∑ P : Fin (n + 1) → ZMod N, ENNReal.ofReal (R / N *
          inverseSymbolNorm γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
            (fun _ ↦ Real.pi / N) P) ^ l := by
  have hη : 0 < R / N := div_pos hR (Nat.cast_pos.2 (NeZero.pos N))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hfib : ∀ k : Fin (n + 1) → ℤ, ‖toEuclideanCLM (𝕜 := ℂ)
      (if ∀ μ, -Real.pi < R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
          R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi then
        Complex.ofReal (R / N) • Ring.inverse (chamberSymbol γ w ρ (mbar * (R / N))
          fun μ ↦ R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ) else 0)‖ ≤
        mbar⁻¹ := fun k ↦ by
    split_ifs
    · rw [Matrix.l2_opNorm_toEuclideanCLM, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hη.le]
      calc R / N * ‖Ring.inverse (chamberSymbol γ w ρ (mbar * (R / N))
            fun μ ↦ R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ)‖
          ≤ R / N * (mbar * (R / N))⁻¹ := mul_le_mul_of_nonneg_left
            (isUnit_and_l2_opNorm_ringInverse_chamberSymbol_le_inv hγ hρ hw0
              (mul_pos hmbar hη) _).2 hη.le
        _ = mbar⁻¹ := by field_simp
    · rw [map_zero, _root_.norm_zero]
      exact (inv_pos.2 hmbar).le
  rw [← eSchattenNorm_comp_comp_adjoint_eq adjoint_fourierEmbedding_comp_fourierEmbedding
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)),
    fourierEmbedding_comp_smul_ringInverse_comp_adjoint hp hγ hρ hw0 hmbar hR hfib]
  refine (lp.eSchattenNorm_diagonal_pow_le _ hfib hl).trans_eq ?_
  rw [tsum_ofReal_norm_ite_smul_ringInverse_chamberSymbol_pow γ w ρ mbar hR hl,
    finrank_euclideanSpace]

/-- `1 + log (1 + 5/(m̄η)) ≤ (1 + |log (6/m̄)|) (1 + |log η|)` for `0 < m̄η ≤ 1`. -/
theorem one_add_log_one_add_div_le {mbar η : ℝ} (hmbar : 0 < mbar) (hη : 0 < η)
    (h1 : mbar * η ≤ 1) :
    1 + Real.log (1 + 5 / (mbar * η)) ≤ (1 + |Real.log (6 / mbar)|) * (1 + |Real.log η|) := by
  have hm : 0 < mbar * η := mul_pos hmbar hη
  have hle : 1 + 5 / (mbar * η) ≤ 6 / mbar / η := by
    rw [div_div, le_div_iff₀ hm, add_mul, one_mul, div_mul_cancel₀ _ hm.ne']
    linarith
  have hlog : Real.log (1 + 5 / (mbar * η)) ≤ Real.log (6 / mbar) - Real.log η := by
    rw [← Real.log_div (by positivity) hη.ne']
    exact Real.log_le_log (by positivity) hle
  have ha := le_abs_self (Real.log (6 / mbar))
  have hb := neg_abs_le (Real.log η)
  have hab := mul_nonneg (abs_nonneg (Real.log (6 / mbar))) (abs_nonneg (Real.log η))
  nlinarith

/-- **The Schatten norms of `R_η`** ([QED3], proof of `prop:response-fourth`, L16053–16058: "by
counting frequency shells in the fixed lattice `𝒫_R`, eq:short-response-inverse-bound gives
`‖R_η‖_{𝔖₁} = O_R(η⁻²)`, `‖R_η‖²_{𝔖₂} = O_R(η⁻¹)`, `‖R_η‖³_{𝔖₃} = O_R(1 + |log η|)`"): for the
antiperiodic chamber operator in `d = 3` at lattice mass `m̄η`, `η = R/N`, there is `C` with
these three bounds for every `N` with `m̄η ≤ 1`. -/
theorem exists_eSchattenNorm_smul_ringInverse_chamberDirac_le {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (pN : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → mbar * (R / N) ≤ 1 →
      (toEuclideanCLM (𝕜 := ℂ) (Complex.ofReal (R / N) •
          Ring.inverse (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
            (constantLink fun _ ↦ Real.pi / N)))).eSchattenNorm 1 ≤
          ENNReal.ofReal (C / (R / N) ^ 2) ∧
        (toEuclideanCLM (𝕜 := ℂ) (Complex.ofReal (R / N) •
          Ring.inverse (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
            (constantLink fun _ ↦ Real.pi / N)))).eSchattenNorm 2 ^ 2 ≤
          ENNReal.ofReal (C / (R / N)) ∧
        (toEuclideanCLM (𝕜 := ℂ) (Complex.ofReal (R / N) •
          Ring.inverse (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
            (constantLink fun _ ↦ Real.pi / N)))).eSchattenNorm 3 ^ 3 ≤
          ENNReal.ofReal (C * (1 + |Real.log (R / N)|)) := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_inverseSymbolNorm_pow_le hγ hγγ hw hρ hw0
  set V : ℝ := (Fintype.card ((Unit × SignedPerm (Fin 3)) × s) : ℝ)
  set L : ℝ := 1 + |Real.log (6 / mbar)|
  have hV : 0 ≤ V := Nat.cast_nonneg _
  have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨V * C * R ^ 3 * L, by positivity, fun N _ pN hp h1 ↦ ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hη : 0 < R / N := div_pos hR hN
  have hNη : (N : ℝ) = R / (R / N) := by field_simp
  obtain ⟨h1s, h2s, h3s⟩ := hC N (mbar * (R / N)) (mul_pos hmbar hη) h1
  have key : ∀ l : ℕ, l ≠ 0 → (toEuclideanCLM (𝕜 := ℂ) (Complex.ofReal (R / N) •
      Ring.inverse (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
        (constantLink fun _ ↦ Real.pi / N)))).eSchattenNorm l ^ l ≤
      ENNReal.ofReal (V * ((R / N) ^ l * ∑ P : Fin 3 → ZMod N, inverseSymbolNorm γ w ρ
        (mbar * (R / N) + ρ / 2 * ∑ i, w i) (fun _ ↦ Real.pi / N) P ^ l)) := fun l hl ↦ by
    refine (eSchattenNorm_toEuclideanCLM_smul_ringInverse_chamberDirac_pow_le (n := 2) hp hγ
      hρ.le (fun i ↦ (hw0 i).le) hmbar hR hl).trans_eq ?_
    have hr : ∀ P : Fin 3 → ZMod N, 0 ≤ R / N * inverseSymbolNorm γ w ρ
        (mbar * (R / N) + ρ / 2 * ∑ i, w i) (fun _ ↦ Real.pi / N) P :=
      fun P ↦ mul_nonneg hη.le (norm_nonneg _)
    simp_rw [← ENNReal.ofReal_pow (hr _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun P _ ↦ pow_nonneg (hr P) l, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp_rw [mul_pow, ← Finset.mul_sum]
    rfl
  have k1 := key 1 one_ne_zero
  have k2 := key 2 two_ne_zero
  have k3 := key 3 three_ne_zero
  rw [Nat.cast_one, pow_one] at k1
  rw [Nat.cast_ofNat] at k2 k3
  have hS : ∀ {l : ℕ} {S : ℝ}, S ≤ C * N ^ 3 → V * ((R / N) ^ l * S) ≤
      V * C * R ^ 3 * L * (R / N) ^ l / (R / N) ^ 3 := fun {l S} h ↦ by
    calc V * ((R / N) ^ l * S) ≤ V * ((R / N) ^ l * (C * N ^ 3)) := by gcongr
      _ = V * C * R ^ 3 * (R / N) ^ l / (R / N) ^ 3 := by rw [hNη]; field_simp
      _ ≤ V * C * R ^ 3 * L * (R / N) ^ l / (R / N) ^ 3 :=
          (le_mul_of_one_le_left (by positivity) hL).trans_eq (by ring)
  refine ⟨k1.trans (ENNReal.ofReal_le_ofReal ?_), k2.trans (ENNReal.ofReal_le_ofReal ?_),
    k3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine le_trans (le_of_eq (by simp only [pow_one])) ((hS (l := 1) h1s).trans_eq ?_)
    field_simp
  · refine (hS (l := 2) h2s).trans_eq ?_
    field_simp
  · have hlog := one_add_log_one_add_div_le hmbar hη h1
    calc V * ((R / N) ^ 3 * ∑ P : Fin 3 → ZMod N, inverseSymbolNorm γ w ρ
          (mbar * (R / N) + ρ / 2 * ∑ i, w i) (fun _ ↦ Real.pi / N) P ^ 3)
        ≤ V * ((R / N) ^ 3 * (C * N ^ 3 * (1 + Real.log (1 + 5 / (mbar * (R / N)))))) := by
          gcongr
      _ = V * C * R ^ 3 * (1 + Real.log (1 + 5 / (mbar * (R / N)))) := by
          rw [hNη]; field_simp
      _ ≤ V * C * R ^ 3 * (L * (1 + |Real.log (R / N)|)) := by gcongr
      _ = V * C * R ^ 3 * L * (1 + |Real.log (R / N)|) := by ring

/-- **The contact traces are `O(η)`** ([QED3], proof of `prop:response-fourth`, L16059–16061:
"Schatten Hölder therefore bounds the four contact traces, in their displayed order, by `O_R(η)`,
`O_R(η)`, `O_R(η)` and `O_R(η(1 + |log η|))`"): with `G_η = (D^ch[0] + m)⁻¹` the antiperiodic
chamber propagator in `d = 3` at lattice mass `m̄η`, `η = R/N`, and `Dⱼ` the probe vertices along
`B = ηA`, `|A| ≤ C_A` (at any vertex mass, `probeVertex_mass_eq`), the traces `Tr Y₄`, `Tr Y₁Y₃`,
`Tr Y₂²` and `Tr Y₁²Y₂` of eq:response-fourth-identity (`Yⱼ = G_η Dⱼ`,
`quarticChamberResponse_eq_trace`) are at most `Cη`, `Cη`, `Cη` and `Cη(1 + |log η|)` whenever
`m̄η ≤ 1`. -/
theorem exists_norm_trace_contact_le {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R) (CA : ℝ) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (pN : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → mbar * (R / N) ≤ 1 →
      ∀ (M : ℝ) (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ), (∀ b, |A b| ≤ CA) →
      ‖trace ((chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ *
        probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b) 4)‖ ≤
          C * (R / N) ∧
      ‖trace ((chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ *
        probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b) 1 *
        (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ *
        probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b) 3)‖ ≤
          C * (R / N) ∧
      ‖trace ((chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ *
        probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b) 2 *
        (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ *
        probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b) 2)‖ ≤
          C * (R / N) ∧
      ‖trace ((chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ *
        probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b) 1 *
        (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ *
        probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b) 1 *
        (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ *
        probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b) 2)‖ ≤
        C * (R / N * (1 + |Real.log (R / N)|)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_eSchattenNorm_smul_ringInverse_chamberDirac_le hγ hγγ hw hρ hw0 hmbar hR
  have hκ : 0 ≤ externalHopBound (n := 2) γ w ρ := externalHopBound_nonneg γ w ρ
  refine ⟨C * (CA ^ 4 * (externalHopBound (n := 2) γ w ρ + externalHopBound (n := 2) γ w ρ ^ 2 +
    externalHopBound (n := 2) γ w ρ ^ 3)), fun N _ pN hp h1 M A hA ↦ ?_⟩
  have hCA : 0 ≤ CA := (abs_nonneg _).trans (hA (CubicalCell.linkEquiv (0, 0)))
  have hη : 0 < R / N := div_pos hR (Nat.cast_pos.2 (NeZero.pos N))
  have hc : Complex.ofReal (R / N) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  obtain ⟨hS1, hS2, hS3⟩ := hC N pN hp h1
  set κ := externalHopBound (n := 2) γ w ρ with hκdef
  set Rm := Complex.ofReal (R / N) • Ring.inverse (chamberDirac pN γ w ρ
    (mbar * (R / N) + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ Real.pi / N)) with hRm
  set G := (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))⁻¹ with hG
  set D := probeVertex pN γ w ρ M (constantLink fun _ ↦ Real.pi / N) (fun b ↦ R / N * A b)
    with hD
  have hcG : Complex.ofReal (R / N) • G = Rm := by rw [hG, hRm, Matrix.nonsing_inv_eq_ringInverse]
  have hY : ∀ {j k : ℕ}, j = k + 1 →
      G * D j = Complex.ofReal (R / N) ^ k • (Rm * ((Complex.ofReal (R / N) ^ j)⁻¹ • D j)) := by
    intro j k hjk
    subst hjk
    rw [← hcG, smul_mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ,
      mul_inv_cancel₀ (pow_ne_zero _ hc), one_smul]
  have hV : ∀ {j : ℕ}, j ≠ 0 →
      ‖toEuclideanCLM (𝕜 := ℂ) ((Complex.ofReal (R / N) ^ j)⁻¹ • D j)‖ ≤ CA ^ j * κ :=
    fun {j} hj ↦ (Matrix.l2_opNorm_toEuclideanCLM _).trans_le
      (l2_opNorm_inv_pow_smul_probeVertex_le pN γ w ρ M _ hη hA hj)
  have hnc : ∀ k : ℕ, ‖Complex.ofReal (R / N) ^ k‖ = (R / N) ^ k := fun k ↦ by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have toR : ∀ (t : ℂ) {x : ℝ}, 0 ≤ x → ‖t‖ₑ ≤ ENNReal.ofReal x → ‖t‖ ≤ x :=
    fun t {x} hx h ↦ (ENNReal.ofReal_le_ofReal_iff hx).1 (by rwa [ofReal_norm])
  have hκ2 := pow_nonneg hκ 2
  have hκ3 := pow_nonneg hκ 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hY (j := 4) (k := 3) rfl, Matrix.trace_smul, smul_eq_mul, ← Matrix.trace_toEuclideanCLM,
      map_mul, norm_mul, hnc]
    have b := toR _ (by positivity) ((enorm_trace_mul_le_eSchattenNorm_one_mul_norm _ _).trans
      ((mul_le_mul' hS1 (ENNReal.ofReal_le_ofReal (hV (j := 4) (by norm_num)))).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm))
    calc (R / N) ^ 3 * ‖_‖ ≤ (R / N) ^ 3 * (C / (R / N) ^ 2 * (CA ^ 4 * κ)) := by gcongr
      _ = C * (CA ^ 4 * κ) * (R / N) := by field_simp
      _ ≤ C * (CA ^ 4 * (κ + κ ^ 2 + κ ^ 3)) * (R / N) := by gcongr; linarith
  · rw [Matrix.mul_assoc (G * D 1), hY (j := 1) (k := 0) rfl, hY (j := 3) (k := 2) rfl,
      smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, ← Matrix.trace_toEuclideanCLM,
      map_mul, map_mul, map_mul, norm_mul, norm_mul, hnc, hnc]
    have b := toR _ (x := C / (R / N) * (CA ^ 1 * κ) * (CA ^ 3 * κ)) (by positivity)
      ((enorm_trace_mul_mul_le_eSchattenNorm_two_sq _ _ _).trans
      ((mul_le_mul' (mul_le_mul' hS2 (ENNReal.ofReal_le_ofReal (hV (j := 1) one_ne_zero)))
        (ENNReal.ofReal_le_ofReal (hV (j := 3) (by norm_num)))).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)])))
    calc (R / N) ^ 0 * (R / N) ^ 2 * ‖_‖
        ≤ (R / N) ^ 0 * (R / N) ^ 2 * (C / (R / N) * (CA ^ 1 * κ) * (CA ^ 3 * κ)) := by gcongr
      _ = C * (CA ^ 4 * κ ^ 2) * (R / N) := by field_simp
      _ ≤ C * (CA ^ 4 * (κ + κ ^ 2 + κ ^ 3)) * (R / N) := by gcongr; linarith
  · rw [Matrix.mul_assoc (G * D 2), hY (j := 2) (k := 1) rfl, smul_mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul, ← Matrix.trace_toEuclideanCLM]
    simp only [map_mul]
    rw [norm_mul, norm_mul, hnc]
    have b := toR _ (x := C / (R / N) * (CA ^ 2 * κ) * (CA ^ 2 * κ)) (by positivity)
      ((enorm_trace_mul_mul_le_eSchattenNorm_two_sq _ _ _).trans
      ((mul_le_mul' (mul_le_mul' hS2 (ENNReal.ofReal_le_ofReal (hV (j := 2) two_ne_zero)))
        (ENNReal.ofReal_le_ofReal (hV (j := 2) two_ne_zero))).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)])))
    calc (R / N) ^ 1 * (R / N) ^ 1 * ‖_‖
        ≤ (R / N) ^ 1 * (R / N) ^ 1 * (C / (R / N) * (CA ^ 2 * κ) * (CA ^ 2 * κ)) := by gcongr
      _ = C * (CA ^ 4 * κ ^ 2) * (R / N) := by field_simp
      _ ≤ C * (CA ^ 4 * (κ + κ ^ 2 + κ ^ 3)) * (R / N) := by gcongr; linarith
  · have e : G * D 1 * G * D 1 * G * D 2 = G * D 1 * (G * D 1) * (G * D 2) := by
      simp only [Matrix.mul_assoc]
    rw [e, hY (j := 1) (k := 0) rfl, hY (j := 2) (k := 1) rfl, smul_mul_smul_comm,
      smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, ← Matrix.trace_toEuclideanCLM]
    simp only [map_mul]
    rw [norm_mul, norm_mul, norm_mul, hnc, hnc]
    have b := toR _ (x := C * (1 + |Real.log (R / N)|) * (CA ^ 1 * κ) * (CA ^ 1 * κ) *
        (CA ^ 2 * κ)) (by positivity)
      ((enorm_trace_mul_mul_mul_le_eSchattenNorm_three_pow _ _ _ _).trans
      ((mul_le_mul' (mul_le_mul' (mul_le_mul' hS3
        (ENNReal.ofReal_le_ofReal (hV (j := 1) one_ne_zero)))
        (ENNReal.ofReal_le_ofReal (hV (j := 1) one_ne_zero)))
        (ENNReal.ofReal_le_ofReal (hV (j := 2) two_ne_zero))).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)])))
    calc (R / N) ^ 0 * (R / N) ^ 0 * (R / N) ^ 1 * ‖_‖
        ≤ (R / N) ^ 0 * (R / N) ^ 0 * (R / N) ^ 1 * (C * (1 + abs (Real.log (R / N))) *
            (CA ^ 1 * κ) * (CA ^ 1 * κ) * (CA ^ 2 * κ)) := by gcongr
      _ = C * (CA ^ 4 * κ ^ 3) * (R / N * (1 + abs (Real.log (R / N)))) := by ring
      _ ≤ C * (CA ^ 4 * (κ + κ ^ 2 + κ ^ 3)) * (R / N * (1 + abs (Real.log (R / N)))) := by
          gcongr; linarith

/-- `η (1 + |log η|) → 0` as `η ↓ 0`. -/
theorem tendsto_mul_one_add_abs_log_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * (1 + abs (Real.log x))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ abs (x * Real.log x)) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.abs).tendsto 0
  have hg : Tendsto (fun x : ℝ ↦ x + abs (x * Real.log x)) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_id.add h1
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [abs_mul, abs_of_pos (Set.mem_Ioi.1 hx)]
  ring

/-- **The contact traces vanish** ([QED3], proof of `prop:response-fourth`, L16061, "They
vanish"): along `η = R/N`, `N → ∞`, for probe fields `|A_N| ≤ C_A` and any vertex masses, the four
contact traces `Tr Y₄`, `Tr Y₁Y₃`, `Tr Y₂²`, `Tr Y₁²Y₂` of eq:response-fourth-identity tend to `0`
(`exists_norm_trace_contact_le`). -/
theorem tendsto_trace_contact {p : ∀ N : ℕ+, (Fin 3 → ℤ) →+ (Fin 3 → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R) (M : ℕ+ → ℝ)
    {A : ∀ N : ℕ+, CubicalCell (Fin 3 → ZMod (N : ℕ)) (Fin 3) 1 → ℝ} {CA : ℝ}
    (hA : ∀ N b, |A N b| ≤ CA) :
    Tendsto (fun N : ℕ+ ↦ trace ((chamberDirac (p N) γ w ρ (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
        probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * A N b) 4)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ+ ↦ trace ((chamberDirac (p N) γ w ρ
          (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
        probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * A N b) 1 *
        (chamberDirac (p N) γ w ρ (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
        probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * A N b) 3)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ+ ↦ trace ((chamberDirac (p N) γ w ρ
          (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
        probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * A N b) 2 *
        (chamberDirac (p N) γ w ρ (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
        probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * A N b) 2)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ+ ↦ trace ((chamberDirac (p N) γ w ρ
          (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
        probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * A N b) 1 *
        (chamberDirac (p N) γ w ρ (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
        probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * A N b) 1 *
        (chamberDirac (p N) γ w ρ (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
        probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * A N b) 2)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_norm_trace_contact_le hγ hγγ hw hρ hw0 hmbar hR CA
  have hη : Tendsto (fun N : ℕ+ ↦ R / ((N : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat R).comp tendsto_PNat_val_atTop_atTop
  have hη' : Tendsto (fun N : ℕ+ ↦ R / ((N : ℕ) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hη, Eventually.of_forall fun N ↦ div_pos hR (by positivity)⟩
  have hsmall : ∀ᶠ N : ℕ+ in atTop, mbar * (R / ((N : ℕ) : ℝ)) ≤ 1 :=
    (hη.eventually (eventually_le_nhds (inv_pos.2 hmbar))).mono fun N hN ↦ by
      rwa [← le_div_iff₀' hmbar, one_div]
  have hB : ∀ᶠ N : ℕ+ in atTop, _ := hsmall.mono fun N hN ↦
    hC (N : ℕ) (p N) (hp N) hN (M N) (A N) (hA N)
  have hlin : Tendsto (fun N : ℕ+ ↦ C * (R / ((N : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using hη.const_mul C
  have hlog : Tendsto (fun N : ℕ+ ↦ C * (R / ((N : ℕ) : ℝ) *
      (1 + abs (Real.log (R / ((N : ℕ) : ℝ)))))) atTop (𝓝 0) := by
    simpa using (tendsto_mul_one_add_abs_log_nhdsGT_zero.comp hη').const_mul C
  exact ⟨squeeze_zero_norm' (hB.mono fun N h ↦ h.1) hlin,
    squeeze_zero_norm' (hB.mono fun N h ↦ h.2.1) hlin,
    squeeze_zero_norm' (hB.mono fun N h ↦ h.2.2.1) hlin,
    squeeze_zero_norm' (hB.mono fun N h ↦ h.2.2.2) hlog⟩

end AffineSignedPerm
