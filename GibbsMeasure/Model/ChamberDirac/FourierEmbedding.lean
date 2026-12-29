/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LightResolvent
public import GibbsMeasure.Model.ChamberDirac.CellSchatten
public import GibbsMeasure.Model.ChamberDirac.FreeTorusSchatten
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Diagonal

/-!
# The torus in the common Fourier space and `R_η → R_0` in `𝔖₄`

[QED3], proof of `prop:response-fourth`: the discrete spaces are embedded isometrically into the
common Fourier space `ℋ_R = ℓ²(𝒫_R; V)`, `𝒫_R = (2π/R)(ℤ + ½)³`, the discrete subspace being the
momenta of `𝓑_η = {P : ηP ∈ (-π, π]³}`, and there the physical inverse
`R_η = η (D^ch[0] + m̄η)⁻¹`, extended by zero, is the multiplier `1_{𝓑_η}(P) η 𝒟_{m̄η}(ηP)⁻¹`.

* `fourierEmbedding`: on the torus `(ℤ/N)^(n+1)` with fibre `(g, α)`,
  `ι f = ∑_P δ_{k(P)} ⊗ (V f)(·, P)`, `V` the normalized Bloch matrix (`cellBlochMatrix`) and
  `k(P)_μ = antiperiodicRep N (P μ)`: at spacing `η = R/N` the momentum
  `P_{k(P)} = (2π/R)(k(P) + ½)` is the antiperiodic Bloch momentum, `ηP_{k(P)} ≡ π/N + 2πP/N`
  (`constantLink_blochMomentum_antiperiodic`);
* `adjoint_fourierEmbedding_comp_fourierEmbedding`: `ι* ι = 1` (Parseval);
* `cellBlochMatrix_mul_ringInverse_chamberDirac_mul_conjTranspose`: `V 𝒟⁻¹ V* = ⊕_P 𝒟(φ + 2πP/N)⁻¹`
  for a constant link field `e^{iφ}` with invertible Bloch blocks;
* `forall_neg_pi_lt_and_le_pi_iff_exists`: `ηP_k ∈ (-π, π]^(n+1)` iff `k = k(P)` for some `P`, so
  the range of `ι` is the momenta of `𝓑_η`;
* `fourierEmbedding_comp_smul_ringInverse_comp_adjoint`:
  `ι R_η ι* = diag_k (1_{𝓑_η}(P_k) η 𝒟_{m̄η}(ηP_k)⁻¹)` for the antiperiodic chamber operator
  (constant link `e^{iπ/N}`, lattice mass `m̄η`);
* `tendsto_eSchattenNorm_four_fourierEmbedding_sub` ([QED3] eq:short-response-S4): along
  `η = R/N`, `N → ∞`, `‖ι R_η ι* - κ⁻¹ J S^R_{m̄/κ} J*‖_{𝔖₄} → 0`, `κ = lightCoeff w`; at the
  standard weights `κ = 1` the limit is the printed `R_0 = J S^R J*`
  (`lp_diagonal_toEuclideanCLM_lightLift_ringInverse_lightDiracSymbol`).

[QED3] uses the site measure `η³` and the label measure `1/48`, for which `R^{-3/2} e^{iP·ηc}` is
orthonormal. Here sites and labels carry the counting measure and `V` carries `N^{-3/2}`. The two
pictures differ by positive scalar multiples of the identity on each space, which commute with
every operator here and change neither `ι R_η ι*`, `J S^R J*` nor their singular values.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L15946–15993.
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The torus in the common Fourier space** ([QED3], proof of `prop:response-fourth`):
`ι f = ∑_P δ_{k(P)} ⊗ (V f)(·, P)` on `ℓ²(ℤ^(n+1); V)`, `V` the normalized Bloch matrix and
`k(P)_μ = antiperiodicRep N (P μ)`. -/
def fourierEmbedding (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →L[ℂ]
      lp (fun _ : Fin (n + 1) → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s)) 2 :=
  ∑ P : Fin (n + 1) → ZMod N,
    lp.singleContinuousLinearMap ℂ
        (fun _ : Fin (n + 1) → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s)) 2
        (fun μ ↦ antiperiodicRep N (P μ)) ∘L
      LinearMap.toContinuousLinearMap
        (toEuclideanLin ((cellBlochMatrix (n := n) (s := s) N).submatrix (·, P) id))

theorem fourierEmbedding_apply_antiperiodicRep {N : ℕ} [NeZero N]
    (f : EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
    (P : Fin (n + 1) → ZMod N) :
    fourierEmbedding N f (fun μ ↦ antiperiodicRep N (P μ)) =
      WithLp.toLp 2 fun a ↦ (cellBlochMatrix N *ᵥ f.ofLp) (a, P) := by
  rw [fourierEmbedding, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply,
    Finset.sum_eq_single P (fun P' _ hP' ↦ ?_) (fun h ↦ absurd (mem_univ P) h)]
  · rw [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, lp.single_apply_self]
    rfl
  · rw [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
    exact lp.single_apply_ne 2 _ _ fun h ↦
      hP' (funext fun μ ↦ antiperiodicRep_injective (congrFun h μ)).symm

theorem fourierEmbedding_apply_eq_zero {N : ℕ} [NeZero N]
    (f : EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
    {k : Fin (n + 1) → ℤ}
    (hk : ∀ P : Fin (n + 1) → ZMod N, (fun μ ↦ antiperiodicRep N (P μ)) ≠ k) :
    fourierEmbedding N f k = 0 := by
  rw [fourierEmbedding, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  exact lp.single_apply_ne 2 _ _ (hk P).symm

/-- `ι* a = V* (a(k(P))(o))_{(o, P)}`. -/
theorem ofLp_adjoint_fourierEmbedding_apply {N : ℕ} [NeZero N]
    (a : lp (fun _ : Fin (n + 1) → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s))
      2) :
    (adjoint (fourierEmbedding (n := n) (s := s) N) a).ofLp =
      (cellBlochMatrix N)ᴴ *ᵥ fun r ↦ (a fun μ ↦ antiperiodicRep N (r.2 μ)).ofLp r.1 := by
  rw [fourierEmbedding, map_sum, _root_.sum_apply, WithLp.ofLp_sum]
  simp only [adjoint_comp, ContinuousLinearMap.comp_apply,
    lp.adjoint_singleContinuousLinearMap_apply, ← LinearMap.adjoint_toContinuousLinearMap,
    ← toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.coe_toContinuousLinearMap', ofLp_toLpLin,
    toLin'_apply]
  funext c
  simp only [Finset.sum_apply, mulVec, dotProduct, conjTranspose_apply, submatrix_apply]
  conv_rhs => rw [Fintype.sum_prod_type_right]
  rfl

/-- **`ι` is an isometry**: `ι* ι = 1`. -/
theorem adjoint_fourierEmbedding_comp_fourierEmbedding {N : ℕ} [NeZero N] :
    adjoint (fourierEmbedding (n := n) (s := s) N) ∘L fourierEmbedding N = .id ℂ _ := by
  refine ContinuousLinearMap.ext fun f ↦ WithLp.ofLp_injective 2 ?_
  rw [ContinuousLinearMap.comp_apply, ofLp_adjoint_fourierEmbedding_apply]
  simp only [fourierEmbedding_apply_antiperiodicRep, WithLp.ofLp_toLp, Prod.mk.eta]
  rw [mulVec_mulVec, conjTranspose_cellBlochMatrix_mul_self, one_mulVec, id_apply]

/-- **The Bloch conjugate of the inverse chamber operator**: for a constant link field `e^{iφ}`
whose Bloch blocks `𝒟(φ + 2πP/N)` are invertible, `V 𝒟⁻¹ V* = ⊕_P 𝒟(φ + 2πP/N)⁻¹`. -/
theorem cellBlochMatrix_mul_ringInverse_chamberDirac_mul_conjTranspose {N : ℕ} [NeZero N]
    {pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M' : ℝ) (φ : Fin (n + 1) → ℝ)
    (hD : ∀ P : Fin (n + 1) → ZMod N, IsUnit (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w
      ρ M' (constantLink (blochMomentum φ P)))) :
    cellBlochMatrix N * Ring.inverse (chamberDirac pN γ w ρ M' (constantLink φ)) *
        (cellBlochMatrix N)ᴴ =
      blockDiagonal fun P ↦ Ring.inverse (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ M'
        (constantLink (blochMomentum φ P))) := by
  set V := cellBlochMatrix (n := n) (s := s) N
  set B := blockDiagonal fun P : Fin (n + 1) → ZMod N ↦
    chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ M' (constantLink (blochMomentum φ P))
  set B' := blockDiagonal fun P : Fin (n + 1) → ZMod N ↦ Ring.inverse
    (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ M' (constantLink (blochMomentum φ P)))
  have hVD : V * chamberDirac pN γ w ρ M' (constantLink φ) = B * V :=
    cellBlochMatrix_mul_chamberDirac hp γ w ρ M' φ
  have hB : B' * B = 1 := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg blockDiagonal (funext fun P ↦ Ring.inverse_mul_cancel _ (hD P))
  have hVV : V * Vᴴ = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _
      (by simp only [Fintype.card_prod, Fintype.card_unit]; ring)).1
      conjTranspose_cellBlochMatrix_mul_self
  have hinv : Ring.inverse (chamberDirac pN γ w ρ M' (constantLink φ)) = Vᴴ * B' * V := by
    rw [← nonsing_inv_eq_ringInverse]
    refine inv_eq_left_inv ?_
    rw [Matrix.mul_assoc, hVD, show Vᴴ * B' * (B * V) = Vᴴ * (B' * B) * V by
      simp only [Matrix.mul_assoc], hB, Matrix.mul_one, conjTranspose_cellBlochMatrix_mul_self]
  rw [hinv, show V * (Vᴴ * B' * V) * Vᴴ = V * Vᴴ * B' * (V * Vᴴ) by simp only [Matrix.mul_assoc],
    hVV, Matrix.one_mul, Matrix.mul_one]

/-- The antiperiodic representatives fill the window: `-N < 2 k + 1 ≤ N`. -/
theorem neg_lt_two_mul_antiperiodicRep_add_one {N : ℕ} [NeZero N] (a : ZMod N) :
    -(N : ℤ) < 2 * antiperiodicRep N a + 1 ∧ 2 * antiperiodicRep N a + 1 ≤ N := by
  have := ZMod.val_lt a
  unfold antiperiodicRep
  split_ifs with h <;> omega

/-- `(2π/N)(z + ½) ∈ (-π, π]` iff `z` is the antiperiodic representative of its class. -/
theorem neg_pi_lt_and_le_pi_iff_antiperiodicRep_intCast {N : ℕ} [NeZero N] (z : ℤ) :
    (-Real.pi < 2 * (Real.pi / N) * (z + 1 / 2) ∧ 2 * (Real.pi / N) * (z + 1 / 2) ≤ Real.pi) ↔
      antiperiodicRep N (z : ZMod N) = z := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hπ := Real.pi_pos
  have e : 2 * (Real.pi / N) * (z + 1 / 2) = Real.pi * (2 * z + 1) / N := by
    field_simp
  have key : (-Real.pi < 2 * (Real.pi / N) * (z + 1 / 2) ∧
      2 * (Real.pi / N) * (z + 1 / 2) ≤ Real.pi) ↔ (-(N : ℤ) < 2 * z + 1 ∧ 2 * z + 1 ≤ N) := by
    rw [e, lt_div_iff₀ hN, div_le_iff₀ hN]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : -(N : ℝ) < 2 * z + 1 := by nlinarith
      have h2' : (2 * z + 1 : ℝ) ≤ N := by nlinarith
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    · rintro ⟨h1, h2⟩
      have h1' : -(N : ℝ) < 2 * z + 1 := by exact_mod_cast h1
      have h2' : (2 * z + 1 : ℝ) ≤ N := by exact_mod_cast h2
      constructor <;> nlinarith
  rw [key]
  have hw := neg_lt_two_mul_antiperiodicRep_add_one (z : ZMod N)
  constructor
  · rintro ⟨h1, h2⟩
    have hd : (N : ℤ) ∣ antiperiodicRep N (z : ZMod N) - z :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub z (antiperiodicRep N z) N).1
        (antiperiodicRep_cast _).symm
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro h
    rw [← h]
    exact hw

/-- **The discrete momenta**: at spacing `η = R/N`, `ηP_k ∈ (-π, π]^(n+1)` iff `k = k(P)` for a
torus momentum `P`. -/
theorem forall_neg_pi_lt_and_le_pi_iff_exists {N : ℕ} [NeZero N] {R : ℝ} (hR : R ≠ 0)
    (k : Fin (n + 1) → ℤ) :
    (∀ μ, -Real.pi < R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
        R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi) ↔
      ∃ P : Fin (n + 1) → ZMod N, (fun μ ↦ antiperiodicRep N (P μ)) = k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have e : ∀ μ, R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ =
      2 * (Real.pi / N) * (k μ + 1 / 2) := fun μ ↦ by
    simp only [EuclideanSpace.shiftedLatticePoint, PiLp.toLp_apply]
    field_simp
  simp only [e, neg_pi_lt_and_le_pi_iff_antiperiodicRep_intCast]
  constructor
  · intro h
    exact ⟨fun μ ↦ (k μ : ZMod N), funext h⟩
  · rintro ⟨P, rfl⟩ μ
    exact congrArg (antiperiodicRep N) (antiperiodicRep_cast (P μ))

/-- **`R_η` in the common Fourier space** ([QED3], proof of `prop:response-fourth`, "the physical
inverse is the multiplier `η 𝒟_{m̄η}(ηP)⁻¹` on `𝓑_η`"): for the antiperiodic chamber operator
(constant link `e^{iπ/N}`) at lattice mass `m̄η`, `η = R/N`,
`ι η (D^ch[0] + m̄η)⁻¹ ι* = diag_k (1_{𝓑_η}(P_k) η 𝒟_{m̄η}(ηP_k)⁻¹)`, `P_k = (2π/R)(k + ½)`. -/
theorem fourierEmbedding_comp_smul_ringInverse_comp_adjoint {N : ℕ} [NeZero N]
    {pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) {mbar R : ℝ} (hmbar : 0 < mbar) (hR : 0 < R) {C : ℝ}
    (hC : ∀ k : Fin (n + 1) → ℤ, ‖toEuclideanCLM (𝕜 := ℂ)
      (if ∀ μ, -Real.pi < R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
          R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi then
        Complex.ofReal (R / N) • Ring.inverse (chamberSymbol γ w ρ (mbar * (R / N))
          fun μ ↦ R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ) else 0)‖ ≤ C) :
    fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ) (Complex.ofReal (R / N) •
        Ring.inverse (chamberDirac pN γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N))) ∘L adjoint (fourierEmbedding N) =
      lp.diagonal (fun k ↦ toEuclideanCLM (𝕜 := ℂ)
        (if ∀ μ, -Real.pi < R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
            R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi then
          Complex.ofReal (R / N) • Ring.inverse (chamberSymbol γ w ρ (mbar * (R / N))
            fun μ ↦ R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ) else 0)) hC := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hη : 0 < R / N := div_pos hR (Nat.cast_pos.2 (NeZero.pos N))
  have hblock : ∀ P : Fin (n + 1) → ZMod N,
      chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ (mbar * (R / N) + ρ / 2 * ∑ i, w i)
        (constantLink (blochMomentum (fun _ ↦ Real.pi / N) P)) =
      chamberSymbol γ w ρ (mbar * (R / N)) fun μ ↦ R / N *
        EuclideanSpace.shiftedLatticePoint (Real.pi / R) (fun μ ↦ antiperiodicRep N (P μ)) μ :=
    fun P ↦ by
      have e : (fun μ ↦ R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R)
          (fun μ ↦ antiperiodicRep N (P μ)) μ) = antiperiodicMomentum N P := by
        funext μ
        simp only [antiperiodicMomentum, EuclideanSpace.shiftedLatticePoint, PiLp.toLp_apply]
        field_simp
      rw [e, chamberSymbol, momentumLink, constantLink_blochMomentum_antiperiodic]
  have hunit : ∀ P : Fin (n + 1) → ZMod N,
      IsUnit (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ
        (mbar * (R / N) + ρ / 2 * ∑ i, w i)
        (constantLink (blochMomentum (fun _ ↦ Real.pi / N) P))) := fun P ↦ by
    rw [hblock P]
    exact (isUnit_and_l2_opNorm_ringInverse_chamberSymbol_le_inv hγ hρ hw0 (mul_pos hmbar hη)
      _).1
  have hM := cellBlochMatrix_mul_ringInverse_chamberDirac_mul_conjTranspose (s := s) hp γ w ρ
    (mbar * (R / N) + ρ / 2 * ∑ i, w i) (fun _ ↦ Real.pi / N) hunit
  refine ContinuousLinearMap.ext fun a ↦ lp.ext (funext fun k ↦ ?_)
  rw [lp.diagonal_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  by_cases hk : ∃ P : Fin (n + 1) → ZMod N, (fun μ ↦ antiperiodicRep N (P μ)) = k
  · obtain ⟨P, rfl⟩ := hk
    rw [fourierEmbedding_apply_antiperiodicRep,
      ite_eq_left ((forall_neg_pi_lt_and_le_pi_iff_exists hR.ne' _).2 ⟨P, rfl⟩), ← hblock P]
    refine WithLp.ofLp_injective 2 (funext fun o ↦ ?_)
    rw [WithLp.ofLp_toLp, ofLp_toEuclideanCLM, ofLp_toEuclideanCLM,
      ofLp_adjoint_fourierEmbedding_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_smul,
      Matrix.smul_mul, hM, smul_mulVec, smul_mulVec,
      Pi.smul_apply, Pi.smul_apply, blockDiagonal_mulVec_apply]
  · rw [fourierEmbedding_apply_eq_zero _ fun P h ↦ hk ⟨P, h⟩,
      ite_eq_right fun h ↦ hk ((forall_neg_pi_lt_and_le_pi_iff_exists hR.ne' _).1 h), map_zero,
      _root_.zero_apply]

open MeasureTheory.Lp in
/-- **eq:short-response-S4** ([QED3], proof of `prop:response-fourth`, L15990–15993): along the
spacings `η = R/N`, `N ∈ ℕ₊` (`R/η ∈ ℕ`), the physical inverse `R_η = η (D^ch[0] + m̄η)⁻¹` of the
antiperiodic chamber operator, placed in the common Fourier space by `ι`, converges in `𝔖₄` to
`κ⁻¹ J S^R_{m̄/κ} J*`, `κ = lightCoeff w`: `‖ι R_η ι* - κ⁻¹ J S^R_{m̄/κ} J*‖_{𝔖₄} → 0`. At the
standard weights (`κ = 1`) the limit is the printed `R_0 = J S^R J*`. -/
theorem tendsto_eSchattenNorm_four_fourierEmbedding_sub
    {p : ∀ N : ℕ+, (Fin 3 → ℤ) →+ (Fin 3 → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun N : ℕ+ ↦ (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
        toEuclideanCLM (𝕜 := ℂ) (Complex.ofReal (R / (N : ℕ)) • Ring.inverse
          (chamberDirac (p N) γ w ρ (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
            (constantLink fun _ ↦ Real.pi / (N : ℕ)))) ∘L
          adjoint (fourierEmbedding (N : ℕ)) -
        (((lightCoeff w)⁻¹ : ℝ) : ℂ) •
          (lp.diagonal (fun _ ↦ clusterInjection (n := 2) (s := s) Unit) (fun _ ↦ le_rfl) ∘L
            diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ)
              (div_pos hmbar (lightCoeff_pos hw0)) R ∘L
            lp.diagonal (fun _ ↦ adjoint (clusterInjection (n := 2) (s := s) Unit))
              (fun _ ↦ le_rfl))).eSchattenNorm 4) atTop (𝓝 0) := by
  have hκ := lightCoeff_pos hw0
  obtain ⟨B, hB⟩ :=
    exists_l2_opNorm_ite_smul_ringInverse_chamberSymbol_sub_le hγ hγγ hw hρ hw0 hmbar
  obtain ⟨C1, hC1⟩ :=
    exists_isUnit_and_l2_opNorm_smul_ringInverse_chamberSymbol_le hγ hγγ hw hρ hw0 hmbar
  have hfib : ∀ η : ℝ, 0 < η → ∀ k : Fin 3 → ℤ, ‖toEuclideanCLM (𝕜 := ℂ)
      (if ∀ μ, -Real.pi < η * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
          η * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi then
        Complex.ofReal η • Ring.inverse (chamberSymbol γ w ρ (mbar * η)
          fun μ ↦ η * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ) else 0)‖ ≤
        max C1 0 := fun η hη k ↦ by
    split_ifs with hc
    · have h := (hC1 η hη _ fun μ ↦ abs_le.2 ⟨(hc μ).1.le, (hc μ).2⟩).2
      calc _ ≤ C1 / (1 + ‖EuclideanSpace.shiftedLatticePoint (Real.pi / R) k‖) := h
        _ ≤ max C1 0 / (1 + ‖EuclideanSpace.shiftedLatticePoint (Real.pi / R) k‖) := by
            gcongr
            exact le_max_left _ _
        _ ≤ max C1 0 := div_le_self (le_max_right _ _) (le_add_of_nonneg_right (norm_nonneg _))
    · rw [map_zero, _root_.norm_zero]
      exact le_max_right _ _
  have hR0 : ∀ k : Fin 3 → ℤ, ‖toEuclideanCLM (𝕜 := ℂ) (lightLift (n := 2) (Ring.inverse
      (lightDiracSymbol γ (lightCoeff w) mbar fun μ ↦
        EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ)))‖ ≤ mbar⁻¹ := fun k ↦ by
    calc _ ≤ (√(mbar ^ 2 + lightCoeff w ^ 2 *
          ∑ μ, EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ^ 2))⁻¹ :=
          (l2_opNorm_lightLift_apply_le _).trans
            (isUnit_and_l2_opNorm_ringInverse_lightDiracSymbol_le hγ hγγ _ hmbar _).2
      _ ≤ (√(mbar ^ 2))⁻¹ :=
          inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
      _ = mbar⁻¹ := by rw [Real.sqrt_sq hmbar.le]
  have hη : Tendsto (fun N : ℕ+ ↦ R / ((N : ℕ) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_div_atTop_nhds_zero_nat R).comp
      tendsto_PNat_val_atTop_atTop, Eventually.of_forall fun N ↦ div_pos hR (by positivity)⟩
  have hS := (tendsto_tsum_l2_opNorm_ite_smul_ringInverse_chamberSymbol_sub_pow_four
    hγ hγγ hw hρ hw0 hmbar hR).comp hη
  have hup := ((ENNReal.continuous_rpow_const (y := (4 : ℝ)⁻¹)).tendsto _).comp
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hS)
      (a := (Module.finrank ℂ (EuclideanSpace ℂ ((Unit × SignedPerm (Fin 3)) × s)) : ENNReal))
      (Or.inr (ENNReal.natCast_ne_top _)))
  rw [ENNReal.ofReal_zero, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ zero_le)
    fun N ↦ ?_
  have hηN : 0 < R / ((N : ℕ) : ℝ) := div_pos hR (by positivity)
  simp only [Function.comp_apply]
  rw [ENNReal.le_rpow_inv_iff (by norm_num),
    fourierEmbedding_comp_smul_ringInverse_comp_adjoint (hp N) hγ hρ.le (fun i ↦ (hw0 i).le)
      hmbar hR (hfib _ hηN),
    ← lp_diagonal_toEuclideanCLM_lightLift_ringInverse_lightDiracSymbol hγ hγγ hκ hmbar R hR0,
    lp.diagonal_sub]
  have hd := lp.eSchattenNorm_diagonal_rpow_le _
    (fun k ↦ (norm_sub_le _ _).trans (add_le_add (hfib _ hηN k) (hR0 k))) (N := 2) two_ne_zero
  rw [show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num, show (((2 * 2 : ℕ)) : ℝ) = 4 by norm_num] at hd
  refine hd.trans ?_
  gcongr
  have hsum : Summable fun k : Fin 3 → ℤ ↦
      ‖(if ∀ μ, -Real.pi < R / ((N : ℕ) : ℝ) *
            EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
            R / ((N : ℕ) : ℝ) * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤
              Real.pi then
          Complex.ofReal (R / ((N : ℕ) : ℝ)) • Ring.inverse (chamberSymbol γ w ρ
            (mbar * (R / ((N : ℕ) : ℝ))) fun μ ↦ R / ((N : ℕ) : ℝ) *
              EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ) else 0) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) mbar
          fun μ ↦ EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ))‖ ^ 4 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ (pow_le_pow_left₀ (norm_nonneg _) (hB _ hηN _) 4).trans_eq
        (by rw [div_pow, div_eq_mul_inv]))
      ((EuclideanSpace.summable_inv_one_add_norm_shiftedLatticePoint_pow_four hR).mul_left
        (B ^ 4))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  refine ENNReal.tsum_le_tsum fun k ↦ le_of_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ← map_sub,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rfl

end AffineSignedPerm
