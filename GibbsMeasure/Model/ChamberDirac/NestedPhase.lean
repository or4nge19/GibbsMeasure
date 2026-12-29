/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.ExtendFunctional
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSum
public import GibbsMeasure.Model.ChamberDirac.ConnectionMap

/-!
# FBM1's averaging phases and transports at complex connections

FBM1 §1 and §4.2 define the averaging phase of a chamber site `c` in the unit block of `z` as
`φ_A(z, c) = exp(i e_k η_k (τ_k A)(z, c))`, `τ_k A` the sum, along the centres of the nested blocks,
of the averages `τ A` of the oriented bond sums over the six coordinate-order paths; the Hölder
transports are `U_B(x, x') = exp(i e_k η_k τ B(c, c'))`. On real link fields these averages are
`LatticeGauge.Abelian.contourSumₗ` and `LatticeGauge.Abelian.nestedContourSumₗ`
(`Model/LatticeGauge/Abelian/ContourSum`). At a complex connection they are the complex-linear
extensions (`LinearMap.complexExtend`).

## Main results

* `nestedPhaseMap`: the phase map `A ↦ (v ↦ (τ_k A)(lift v))` of the chamber sites, complex-linear
  in the cubical link field `A`; `expPhaseC q (nestedPhaseMap p L k lift) A` are FBM1's averaging
  phases `ψ_A = e^{i q τ_k A}` at the complex connection `A`. It is real
  (`nestedPhaseMap_star`) and restricts to `nestedContourSumₗ` on real connections
  (`nestedPhaseMap_ofReal`).
* `coarseDetC`: FBM1's `δZ_k(A) = det (b + b_L P₀ - a b² 𝒬(A) F_∞(A)⁻¹ 𝒬♯(A))` at FBM1's phases
  `ψ_A = e^{i q τ_k A}` (`𝒬(A) = Q(ψ_A)`, `𝒬♯(A) = Q♯(ψ_A)`); `coarseDetC_neg`
  (`δZ(-A) = δZ(A)`) and `conj_coarseDetC_star` (`conj δZ(Ā) = δZ(A)`), from `det_coarse_inv_eq`
  and `conj_det_coarse_eq`; `coarseDetC_div_eq_exp` (**FBM1 (local-determinant-quotient), the
  signed quotient, on the chamber operator**): for local terms with
  `δZ(A) = det (b + b_L P₀) exp (∑_X Ẽ(X, A))` on a star-shaped set closed under `A ↦ -A`,
  `A ↦ Ā`, `δZ(A) / δZ(0) = exp (∑_X (E^d(X, A) - E^d(X, 0)))`.
* `norm_expPhaseC_nestedPhaseMap_le` (FBM1 eq:coarse-phase-bounds): for odd `L`, if
  `|q Im A| ≤ 𝔦 / L^k` on every link, then `|ψ_A^{±1}| ≤ e^{(n+1) 𝔦 / 2}`; in three dimensions,
  with `q = e_k η_k` and `𝔦 = e_k ‖Im A‖_∞`, this is FBM1's `e^{3 𝔦(A)/2}`.
* `norm_exp_contourSum_le`: the transport `e^{i q τ B}` along a contour family of offset `m` has
  modulus at most `e^{|q| (∑ |m_ν|) ε}` when `|Im B| ≤ ε`; this is the transport bound
  `|U_{±B}| ≤ 3` of NLM1 §5.3 on long pairs as soon as `|q| (∑ |m_ν|) ε ≤ log 3`.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the averaging phases), §4.2
  (eq:coarse-phase-bounds), §6.
* NLM1: *The exact nonlinear renormalization step*, §2.1 (the transports `U_B`), §5.3.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- The lattice link field of a cubical link field. -/
def latticeLinkField (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    LatticeLink X (Fin (n + 1)) → ℂ :=
  fun l ↦ A (CubicalCell.linkEquiv (l.site, l.dir))

variable (p : (Fin (n + 1) → ℤ) →+ X) (L k : ℕ) (lift : X → (Fin (n + 1) → ℤ))

/-- **FBM1's phase map** `A ↦ τ_k A` on the chamber sites: the complex-linear extension of the
nested contour sum from the block centres to the lift of the photon site. -/
def nestedPhaseMap :
    (CubicalCell X (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ] (X × SignedPerm (Fin (n + 1)) → ℂ) :=
  LinearMap.pi fun v ↦ (nestedContourSumₗ p L k (lift v.1)).complexExtend.comp
    (LinearMap.funLeft ℂ ℂ fun l : LatticeLink X (Fin (n + 1)) ↦
      CubicalCell.linkEquiv (l.site, l.dir))

theorem nestedPhaseMap_apply (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (v : X × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap p L k lift A v =
      (nestedContourSumₗ p L k (lift v.1)).complexExtend (latticeLinkField A) :=
  rfl

/-- **The phase map is real**: `τ_k Ā = conj (τ_k A)`. -/
theorem nestedPhaseMap_star (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    nestedPhaseMap p L k lift (star A) = star (nestedPhaseMap p L k lift A) := by
  funext v
  exact LinearMap.complexExtend_star _ (latticeLinkField A)

/-- **On real connections** the phase map is the nested contour sum. -/
theorem nestedPhaseMap_ofReal (A : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (v : X × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap p L k lift (fun l ↦ (A l : ℂ)) v =
      nestedContourSumₗ p L k (lift v.1) fun l ↦ A (CubicalCell.linkEquiv (l.site, l.dir)) :=
  LinearMap.complexExtend_ofReal _ _

/-- **FBM1 (coarse-phase-bounds)**: for odd `L`, if `|q Im A| ≤ 𝔦 / L^k` on every link, the
averaging phases `ψ_A = e^{i q τ_k A}` and their inverses have modulus at most
`e^{(n + 1) 𝔦 / 2}`. -/
theorem norm_expPhaseC_nestedPhaseMap_le (hL : Odd L) {q 𝔦 : ℝ} (h𝔦 : 0 ≤ 𝔦)
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (hA : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k) (v : X × SignedPerm (Fin (n + 1))) :
    ‖(expPhaseC q (nestedPhaseMap p L k lift) A v : ℂ)‖ ≤ Real.exp ((n + 1) / 2 * 𝔦) ∧
      ‖(((expPhaseC q (nestedPhaseMap p L k lift) A v)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp ((n + 1) / 2 * 𝔦) := by
  set T := nestedContourSumₗ p L k (lift v.1)
  have hT : ‖T (fun l ↦ q * (latticeLinkField A l).im)‖ ≤ (n + 1) / 2 * 𝔦 := by
    have h := norm_nestedContourSumₗ_le_of_le_div_pow p hL k (lift v.1) h𝔦
      (A := fun l ↦ q * (latticeLinkField A l).im) fun l ↦ hA _
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h
  have hlin : T (fun l ↦ q * (latticeLinkField A l).im) =
      q * T fun l ↦ (latticeLinkField A l).im := by
    rw [← smul_eq_mul, ← map_smul]
    rfl
  have hnorm : ‖(expPhaseC q (nestedPhaseMap p L k lift) A v : ℂ)‖ =
      Real.exp (-(q * T fun l ↦ (latticeLinkField A l).im)) := by
    rw [coe_expPhaseC, nestedPhaseMap_apply, LinearMap.norm_exp_I_mul_complexExtend]
  constructor
  · rw [hnorm, Real.exp_le_exp]
    rw [hlin] at hT
    exact (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hT)
  · rw [Units.val_inv_eq_inv_val, norm_inv, hnorm, ← Real.exp_neg, neg_neg, Real.exp_le_exp]
    rw [hlin] at hT
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hT)

end AffineSignedPerm

namespace AffineSignedPerm

/-! ### The coarse determinant at FBM1's phases -/

section CoarseDet

open Matrix Complex
open scoped Kronecker

variable {n : ℕ} {X B s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype B]
  [DecidableEq B] [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (β : X → B) (Γ : Matrix s s ℂ)
  (P₀ : Matrix (B × s) (B × s) ℂ) (b c a q : ℝ) (L k : ℕ) (lift : X → Fin (n + 1) → ℤ)

/-- **FBM1's `δZ_k(A)`** at a complex connection `A`: the determinant of the coarse operator
`b + b_L P₀ - a b² 𝒬(A) F_∞(A)⁻¹ 𝒬♯(A)`, `F_∞(A)` the blocked operator of the link field
`e^{i q A}` with the means of the block maps `𝒬(A) = Q(ψ_A)`, `𝒬♯(A) = Q♯(ψ_A)`,
`ψ_A = e^{i q τ_k A}` FBM1's averaging phases (`nestedPhaseMap`) at depth `k`.

As for `localDeterminantC`, the depth `k` is that of the blocks of `P₀`: FBM1's `δZ_{k₀}(A)` is
this determinant at depth `k₀` with the transported `P₀ = P_L(A)` (FBM1.tex l.1488–1500). On
the torus it is also the determinant at depth `k₀ + 1` with the untransported block mean `Π`,
since `e^{i q τ_{k₀+1} A}(c) = φ_A(z, c) U_A(z', z)` (`coarseDetC_succ_torusLift_eq` in
`Model/ChamberDirac/CoarseTransport`). -/
def coarseDetC (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) : ℂ :=
  ((b : ℂ) • 1 + (c : ℂ) • P₀ -
    blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (expPhaseC q (nestedPhaseMap p L k lift) A) *
      (blockedChamberDiracC γ w ρ p M (expLinkC q A) (1 ⊗ₖ Γ)
        (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) *
          blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
              (expPhaseC q (nestedPhaseMap p L k lift) A))
        (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) * P₀ *
          blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
              (expPhaseC q (nestedPhaseMap p L k lift) A))
        (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ *
      (((a * b ^ 2 : ℝ) : ℂ) •
        blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))).det

/-- **FBM1 `δZ(-A) = δZ(A)`** for the coarse determinant at a complex connection: with a charge
conjugation matrix `V` (`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ`), FBM1's phases
`ψ_A = e^{i q τ_k A}`, blocks of `N` sites and a symmetric projection `P₀` commuting with the
coarse spin matrices `1 ⊗ Γ`, `1 ⊗ V`. -/
theorem coarseDetC_neg (hb : 0 < b) (hc : 0 ≤ c)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ)
    {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N)
    (hPP : P₀ * P₀ = P₀) (hPt : P₀ᵀ = P₀)
    (hPΓ : ((1 : Matrix B B ℂ) ⊗ₖ Γ) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ Γ))
    (hPV : ((1 : Matrix B B ℂ) ⊗ₖ V) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ V))
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (hF : IsUnit (blockedChamberDiracC γ w ρ p M (expLinkC q A) (1 ⊗ₖ Γ)
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (expPhaseC q (nestedPhaseMap p L k lift) A) *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (expPhaseC q (nestedPhaseMap p L k lift) A) * P₀ *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    coarseDetC γ w ρ p M β Γ P₀ b c a q L k lift (-A) =
      coarseDetC γ w ρ p M β Γ P₀ b c a q L k lift A := by
  set ψ := expPhaseC q (nestedPhaseMap p L k lift) A with hψ
  have hψn : expPhaseC q (nestedPhaseMap p L k lift) (-A) = fun v ↦ (ψ v)⁻¹ := expPhaseC_neg q _ A
  unfold coarseDetC
  rw [expLinkC_neg, hψn]
  refine det_coarse_inv_eq γ w ρ p M hb hc a (expLinkC q A) hV hγV hΓV
    (kronecker_one_mul_blockLiftUnits _ _ Γ) (kronecker_one_mul_blockLiftUnits _ _ Γ) hPP hPP ?_
    ?_ ?_ ?_ ?_ ?_ rfl hF
  · rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits,
      transpose_blockMeanUnits]
  · exact (transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt).symm
  · rw [blockLiftUnits_mul_blockAverageUnits]
    exact kronecker_one_mul_blockMeanUnits _ ψ Γ
  · exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) ψ hPΓ
  · rw [blockLiftUnits_mul_blockAverageUnits, transpose_blockMeanUnits]
    exact kronecker_one_mul_blockMeanUnits _ _ V
  · rw [transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt]
    exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) _ hPV

/-- **FBM1 `conj δZ(Ā) = δZ(A)`** for the coarse determinant at a complex connection: with the
charge conjugation `V` of `coarseDetC_neg` and FBM1's `ϰ = W` (`W W' = 1`,
`W conj(γ_μ) W' = γ_μ`, `W conj(Γ) W' = ±Γ`), FBM1's phases `ψ_A = e^{i q τ_k A}` (real:
`nestedPhaseMap_star`), and a real symmetric projection `P₀` commuting with the coarse spin
matrices `1 ⊗ Γ`, `1 ⊗ V`, `1 ⊗ W`. -/
theorem conj_coarseDetC_star (hb : 0 < b) (hc : 0 ≤ c)
    {V V' W W' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) (hW : W * W' = 1)
    (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓW : W * Γ.map (starRingEnd ℂ) * W' = Γ ∨ W * Γ.map (starRingEnd ℂ) * W' = -Γ)
    {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N)
    (hPP : P₀ * P₀ = P₀) (hPt : P₀ᵀ = P₀) (hPc : P₀.map (starRingEnd ℂ) = P₀)
    (hPΓ : ((1 : Matrix B B ℂ) ⊗ₖ Γ) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ Γ))
    (hPV : ((1 : Matrix B B ℂ) ⊗ₖ V) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ V))
    (hPW : ((1 : Matrix B B ℂ) ⊗ₖ W) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ W))
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (hF : IsUnit (blockedChamberDiracC γ w ρ p M (expLinkC q A) (1 ⊗ₖ Γ)
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (expPhaseC q (nestedPhaseMap p L k lift) A) *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (expPhaseC q (nestedPhaseMap p L k lift) A) * P₀ *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    starRingEnd ℂ (coarseDetC γ w ρ p M β Γ P₀ b c a q L k lift (star A)) =
      coarseDetC γ w ρ p M β Γ P₀ b c a q L k lift A := by
  set ψ := expPhaseC q (nestedPhaseMap p L k lift) A with hψ
  set ψ₃ := expPhaseC q (nestedPhaseMap p L k lift) (star A) with hψ₃
  have h₃ : ∀ v, (ψ₃ v : ℂ) = starRingEnd ℂ (((ψ v)⁻¹ : ℂˣ) : ℂ) := fun v ↦ by
    rw [hψ₃, coe_expPhaseC_star q _ (nestedPhaseMap_star p L k lift) A v,
      Units.val_inv_eq_inv_val, map_inv₀]
  have hQ' := map_conj_blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) h₃
  have hQ := map_conj_blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    h₃
  unfold coarseDetC
  rw [expLinkC_star]
  refine conj_det_coarse_eq γ w ρ p M hb hc a (expLinkC q A) hV hγV hΓV hW hγW hΓW
    (kronecker_one_mul_blockLiftUnits _ _ Γ) (kronecker_one_mul_blockLiftUnits _ _ Γ) hPP hPP ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hF
  · have h1 : (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ)ᵀ =
        blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ v)⁻¹) *
          blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ (ψ v)⁻¹) := by
      rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits,
        transpose_blockMeanUnits]
    rw [h1, Matrix.map_mul, hQ', hQ]
  · rw [transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt, Matrix.map_mul,
      Matrix.map_mul, hQ', hQ, hPc]
  · rw [blockLiftUnits_mul_blockAverageUnits]
    exact kronecker_one_mul_blockMeanUnits _ ψ Γ
  · exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) ψ hPΓ
  · rw [blockLiftUnits_mul_blockAverageUnits, transpose_blockMeanUnits]
    exact kronecker_one_mul_blockMeanUnits _ _ V
  · rw [transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt]
    exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) _ hPV
  · rw [blockLiftUnits_mul_blockAverageUnits, transpose_blockMeanUnits]
    exact kronecker_one_mul_blockMeanUnits _ _ W
  · rw [transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt]
    exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) _ hPW
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_conj_smul_one_add_smul hPc]

/-- **FBM1 (local-determinant-quotient), the signed quotient, on the chamber operator**: for
the coarse determinant `δZ(A)` at complex connections (`coarseDetC`) with the hypotheses of
`coarseDetC_neg` and `conj_coarseDetC_star` on a star-shaped set `S` closed under `A ↦ -A`,
`A ↦ Ā` where the fine operators `F_∞(A)` are invertible, and local terms `Ẽ(X, ·)` with
`δZ(A) = det (b + b_L P₀) exp (∑_X Ẽ(X, A))` on `S`, continuous along the rays `t ↦ Ẽ(X, t A)`:
`δZ(A) / δZ(0) = exp (∑_X (E^d(X, A) - E^d(X, 0)))`, `E^d` the symmetrized terms. -/
theorem coarseDetC_div_eq_exp (hb : 0 < b) (hc : 0 ≤ c)
    {V V' W W' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) (hW : W * W' = 1)
    (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓW : W * Γ.map (starRingEnd ℂ) * W' = Γ ∨ W * Γ.map (starRingEnd ℂ) * W' = -Γ)
    {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N)
    (hPP : P₀ * P₀ = P₀) (hPt : P₀ᵀ = P₀) (hPc : P₀.map (starRingEnd ℂ) = P₀)
    (hPΓ : ((1 : Matrix B B ℂ) ⊗ₖ Γ) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ Γ))
    (hPV : ((1 : Matrix B B ℂ) ⊗ₖ V) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ V))
    (hPW : ((1 : Matrix B B ℂ) ⊗ₖ W) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ W))
    {S : Set (CubicalCell X (Fin (n + 1)) 1 → ℂ)}
    (hSseg : ∀ A ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • A ∈ S) (hSneg : ∀ A ∈ S, -A ∈ S)
    (hSstar : ∀ A ∈ S, star A ∈ S)
    (hF : ∀ A ∈ S, IsUnit (blockedChamberDiracC γ w ρ p M (expLinkC q A) (1 ⊗ₖ Γ)
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (expPhaseC q (nestedPhaseMap p L k lift) A) *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (expPhaseC q (nestedPhaseMap p L k lift) A) * P₀ *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det)
    {ι : Type*} (Zs : Finset ι) {e : ι → (CubicalCell X (Fin (n + 1)) 1 → ℂ) → ℂ}
    (he : ∀ X ∈ Zs, ∀ A ∈ S, ContinuousOn (fun t : ℝ ↦ e X (t • A)) (Set.Icc 0 1))
    (hδZ : ∀ A ∈ S, coarseDetC γ w ρ p M β Γ P₀ b c a q L k lift A =
      ((b : ℂ) • 1 + (c : ℂ) • P₀).det * Complex.exp (∑ X ∈ Zs, e X A))
    {A : CubicalCell X (Fin (n + 1)) 1 → ℂ} (hA : A ∈ S) :
    coarseDetC γ w ρ p M β Γ P₀ b c a q L k lift A /
        coarseDetC γ w ρ p M β Γ P₀ b c a q L k lift 0 =
      Complex.exp (∑ X ∈ Zs, (symmetrizedTerm (e X) A - symmetrizedTerm (e X) 0)) := by
  have hc₀ : ((b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) + (c : ℂ) • P₀).det ≠ 0 :=
    (isUnit_det_of_right_inverse (mul_coarsePenaltyInverse_zero hPP hb hc 1)).ne_zero
  have hc₀r : starRingEnd ℂ ((b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) + (c : ℂ) • P₀).det =
      ((b : ℂ) • 1 + (c : ℂ) • P₀).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_conj_smul_one_add_smul hPc]
  exact div_eq_exp_sum_symmetrizedTerm_sub_of_segment hSseg hSneg hSstar Zs he hc₀ hc₀r hδZ
    (fun A hA ↦ coarseDetC_neg γ w ρ p M β Γ P₀ b c a q L k lift hb hc hV hγV hΓV hN0 hN hPP hPt
      hPΓ hPV A (hF A hA))
    (fun A hA ↦ conj_coarseDetC_star γ w ρ p M β Γ P₀ b c a q L k lift hb hc hV hγV hΓV hW hγW
      hΓW hN0 hN hPP hPt hPc hPΓ hPV hPW A (hF A hA)) hA

end CoarseDet

end AffineSignedPerm

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]

/-- **The transport along a contour family** at a complex connection: if `|Im B| ≤ ε` on every
link, `|e^{i q τ B}| ≤ e^{|q| (∑ |m_ν|) ε}`, `τ` the complex-linear contour average of
offset `m`. -/
theorem norm_exp_contourSum_le (e : ι → X) (x : X) (m : ι → ℤ) (q : ℝ)
    (B : LatticeLink X ι → ℂ) {ε : ℝ} (hB : ∀ l, |(B l).im| ≤ ε) :
    ‖Complex.exp (Complex.I * q * (contourSumₗ e x m).complexExtend B)‖ ≤
      Real.exp (|q| * ((∑ ν, (m ν).natAbs : ℕ) * ε)) := by
  rw [LinearMap.norm_exp_I_mul_complexExtend, Real.exp_le_exp]
  have h := norm_contourSumₗ_le e x m (A := fun l ↦ (B l).im) (ε := ε) fun l ↦ by
    simpa only [Real.norm_eq_abs] using hB l
  rw [Real.norm_eq_abs] at h
  calc -(q * contourSumₗ e x m fun l ↦ (B l).im)
      ≤ |q * contourSumₗ e x m fun l ↦ (B l).im| := neg_le_abs _
    _ = |q| * |contourSumₗ e x m fun l ↦ (B l).im| := abs_mul _ _
    _ ≤ |q| * ((∑ ν, (m ν).natAbs : ℕ) * ε) := mul_le_mul_of_nonneg_left h (abs_nonneg _)

end LatticeGauge.Abelian
