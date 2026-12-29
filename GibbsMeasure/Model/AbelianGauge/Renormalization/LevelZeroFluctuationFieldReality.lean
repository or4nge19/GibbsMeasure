/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationField

/-!
# The reality of the level-zero covariance and of the level-zero fluctuation field

NLM1, proof of prop:rgnl-symmetries, the reality part (QED3.tex 31a47c5 l.12356–12377), at the
first level `k = 0`: "Transform `s ↦ s̄`, `t ↦ t̄`, `ζ ↦ -ζ` and `(A, 𝒞) ↦ (-Ā, -𝒞̄)`. The fermion
identities are `conj H_k(s̄'', -B̄) = ϰ⁻¹ H_k(s'', B) ϰ`, `conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`.
For the barred field use `ϰ𝖢 = -𝖢ϰ`. The transport relation `conj U_{-B̄}(x, x') = U_B(x, x')`
then gives the same identities for the Hölder rows", with RN1's `ϰ = γ₅ 𝖢` (l.8530–8537). At
`k = 0` the families are those of eq:local-level-zero-families (l.7757–7767): `H_0(s)` is the
diagonal `levelZeroDiagonal` (real, scalar in the spin, independent of the connection) and
`Γ_0(s, B)` the level-zero covariance `levelZeroCovariance` at the link field `e^{iqB}` and the
phases `e^{iqτB}`; the fluctuation field is `W_0^# = (H_0 Γ_0, δ_{α,B} H_0 Γ_0)`,
`W̄_0^# = (H_0, δ_{α,-B} H_0)` on the activity legs (`levelZeroFluctuationField`,
`barLevelZeroFluctuationField`, l.11389–11393 at `k = 0`).

## Main results

* `AffineSignedPerm.map_conj_levelZeroDiagonal`: `conj H_0(s) = H_0(s̄)`.
* `map_conj_levelZeroCovariance_neg_star`: for a reality matrix `ϰ = W` (`W W' = 1`,
  `W γ̄_μ W' = γ_μ`, `W Γ̄ W' = -Γ`) and a real linear phase map `τ`,
  `conj Γ_0(s̄'', -B̄) = (1 ⊗ W') Γ_0(s'', B) (1 ⊗ W)` (r163's reduction
  `spinConj_map_conj_levelZeroCovariance` at the data of `-B̄`: `expLinkC_neg_star`,
  `coe_expPhaseC_neg_star`).
* `map_conj_levelZeroCovariance_chamber_neg_star` (**[NL1, l.12371–12372] at `k = 0`**): the
  printed identity `conj Γ_0(s̄'', -B̄) = ϰ⁻¹ Γ_0(s'', B) ϰ` at the chamber spin matrices
  `γ_μ`, `Γ = γ₅`, RN1's `ϰ = γ₅ (i γ₂)` and the source's phase map `τ = nestedPhaseMap …`
  (any lattice embedding, block side, level and lift; the step data are one instance), every
  block map, every pair range, every `s''`, every complex connection `B` — no hypothesis.
* `Extraction.submatrix_activityLegChart_one_kronecker`: `1 ⊗ C` on the activity legs is block
  diagonal.
* `map_conj_levelZeroFluctuationField_neg_star`, `map_conj_barLevelZeroFluctuationField_neg_star`:
  `conj W_0^#(-B̄, s̄'') = (1 ⊗ W)ᵀ W_0^#(B, s'') ((1 ⊗ W')ᵀ` on the activity legs`)` and the same
  for `W̄_0^#` (the barred field needs only `W W' = 1`: `H̄_0 = H_0` is spin-scalar and real, so the
  `ϰ𝖢 = -𝖢ϰ` step of the source is not needed at `k = 0`).
* `star_pairMap_pairMap_levelZeroFluctuationField_neg_star`: the shift identity of the reality map
  on the generators — with `U = 1 ⊗ W̄'` on the fluctuation generators (`P = Uᵀ` on both bars) and
  `S = legSpinSubst activityLegChart 1 ![W̄', W̄']` on the activity legs,
  `star (P (W_0^#(-B̄, s̄'') ψ)) = W_0^#(B, s'') (star (S ψ))` on both bars (NLM1 l.12293–12299:
  "Wick pairings are … invariant under `W ↦ UW`, `W̄ ↦ (U⁻¹)ᵀ W̄`").
* `star_pairMap_pairMap_levelZeroFluctuationField_chamber_neg_star`: its chamber instance at RN1's
  `ϰ` (`S = chamberReality ϰ`) and the source's phase map — no hypothesis.

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries, proof
  (l.12279–12386); l.11376–11393 (the fluctuation field).
* FBM1 eq:local-level-zero-families (l.7757–7767).
* [RN1] *Renormalization step*, §2.1–2.2 (QED3.tex l.8526–8644).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AffineSignedPerm

/-- **The conjugate of the level-zero diagonal family** is the family of the conjugate parameters:
`conj H_0(s) = H_0(s̄)` (the entries are products of the parameters). -/
theorem map_conj_levelZeroDiagonal {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s]
    (sc K L : ℕ) (t : (Fin (n + 1) → ZMod K) → ℂ) :
    (levelZeroDiagonal (N := N) (s := s) sc K L t).map (starRingEnd ℂ) =
      levelZeroDiagonal sc K L fun a ↦ starRingEnd ℂ (t a) := by
  ext x y
  simp only [levelZeroDiagonal, map_apply, diagonal_apply]
  split_ifs <;> simp [map_prod]

end AffineSignedPerm

namespace AbelianGauge.Extraction

/-- **`1 ⊗ C` on the activity legs is block diagonal**: read through `activityLegChart`, it is
`1 ⊗ C` on the ordinary and on the Hölder legs (the level-zero form of
`submatrix_firstLegChart_one_kronecker`, without unit legs). -/
theorem submatrix_activityLegChart_one_kronecker {N sc : ℕ} {s : Type*} (C : Matrix s s ℂ) :
    ((1 : Matrix (ChamberSite N ⊕ HolderPair N sc) (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ
        C).submatrix activityLegChart activityLegChart =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ C) 0 0
        ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ C) := by
  ext (⟨c, σ⟩ | ⟨r, σ⟩) (⟨c', σ'⟩ | ⟨r', σ'⟩) <;>
    simp [activityLegChart, kroneckerMap_apply, Matrix.one_apply]

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction

section Covariance

variable {N K : ℕ} [NeZero N] [NeZero K] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B₀ : Type*} [DecidableEq B₀] (β : (Fin 3 → ZMod N) → B₀) (ℓ : ℕ) [NeZero ℓ] (M : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ) (sc : ℕ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ)) (q : ℝ)
  {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
  {W W' : Matrix s s ℂ}

/-- **The reality identity of `Γ_0` at the data of `-B̄`** (the `k = 0` form of
`map_conj_weakenedCovariance_neg_star`; NLM1's `conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`, QED3.tex
31a47c5 l.12371–12372, at `k = 0` for a reality matrix `ϰ = W`; chamber instance
`map_conj_levelZeroCovariance_chamber_neg_star`): for `W W' = 1`, `W γ̄_μ W' = γ_μ`,
`W Γ̄ W' = -Γ` and a real linear phase map `τ`, the level-zero covariance at the link field and
the phases of `-B̄` and the parameters `s̄''` is `conj ((1 ⊗ W') Γ_0(s'', B) (1 ⊗ W))`: the data
of `-B̄` are the conjugate data of `B` (`expLinkC_neg_star`, `coe_expPhaseC_neg_star`), so r163's
`spinConj_map_conj_levelZeroCovariance` applies with the conjugate data of `-B̄` read back. -/
theorem map_conj_levelZeroCovariance_neg_star (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : κ' → ℂ) :
    (levelZeroCovariance γ w ρ p β ℓ M Γ bL sc
        (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) X'
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W') *
        levelZeroCovariance γ w ρ p β ℓ M Γ bL sc
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) X' s'' *
        ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W) := by
  have hB : (fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) =
      -star fun c ↦ B (LatticeLink.equivCubicalCell.symm c) := rfl
  have hz : ∀ l, expLinkC q (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) l =
      starRingEnd ℂ (expLinkC q (fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) l) :=
    fun l ↦ by rw [hB, expLinkC_neg_star, Complex.conj_conj]
  have hψ : ∀ v, (expPhaseC q τ (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) v : ℂ) =
      starRingEnd ℂ (expPhaseC q τ (fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        v) :=
    fun v ↦ by rw [hB, coe_expPhaseC_neg_star q τ hτ, Complex.conj_conj]
  exact eq_one_kronecker_mul_mul_of_mul_eq hW (spinConj_map_conj_levelZeroCovariance γ w ρ p β ℓ
    M Γ bL sc (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
    (expPhaseC q τ fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) X' hW hγ hΓ hz hψ
    (fun c ↦ starRingEnd ℂ (s'' c)) (t₂ := s'') fun c ↦ (Complex.conj_conj _).symm)

/-- **[NL1, proof of prop:rgnl-symmetries, `conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`] at `k = 0`**
(QED3.tex 31a47c5 l.12371–12372, with `Γ_0` of eq:local-level-zero-families, l.7764): at the
chamber spin matrices `γ_μ`, `Γ = γ₅`, RN1's `ϰ = γ₅ (i γ₂)` (l.8530–8537) and the source's
phase map `τ = nestedPhaseMap p' L' k lift` (real linear, `nestedPhaseMap_star`; the step's
`τ` is the instance `p' = torusCast`, `L' = L`, `k = 1`, `lift = torusLift`), for every lattice
embedding `p`, block map `β`, block side `ℓ`, mass, `b_L`, pair range `s_c`, cover `X'`,
parameters `s''` and complex connection `B`, the level-zero covariance satisfies
`conj Γ_0(s̄'', -B̄) = ϰ⁻¹ Γ_0(s'', B) ϰ` (`1 ⊗ ϰ` on the chamber spinors). No hypothesis. -/
theorem map_conj_levelZeroCovariance_chamber_neg_star (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (β : (Fin 3 → ZMod N) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (M bL : ℝ) (sc : ℕ) (p' : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (L' k : ℕ)
    (lift : (Fin 3 → ZMod N) → Fin 3 → ℤ) (q : ℝ) (X' : (Fin 3 → ZMod K) → Finset κ')
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : κ' → ℂ) :
    (levelZeroCovariance chamberGamma w ρ p β ℓ M chamberGammaFive bL sc
        (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap p' L' k lift) fun c ↦
          (-star B) (LatticeLink.equivCubicalCell.symm c)) X'
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ
          (chamberGammaFive * (Complex.I • chamberGamma 1))⁻¹) *
        levelZeroCovariance chamberGamma w ρ p β ℓ M chamberGammaFive bL sc
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap p' L' k lift) fun c ↦
            B (LatticeLink.equivCubicalCell.symm c)) X' s'' *
        ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ
          (chamberGammaFive * (Complex.I • chamberGamma 1))) := by
  obtain ⟨h1, hμ, hΓ, -, -⟩ := chamberReality_spec
  rw [Matrix.inv_eq_left_inv h1]
  exact map_conj_levelZeroCovariance_neg_star chamberGamma w ρ p β ℓ M chamberGammaFive bL sc
    (nestedPhaseMap p' L' k lift) q X' h1 hμ hΓ (nestedPhaseMap_star p' L' k lift) B s''

end Covariance

section FluctuationField

variable {N K sc : ℕ} [NeZero N] [NeZero K] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B₀ : Type*} [DecidableEq B₀] (β : (Fin 3 → ZMod N) → B₀) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ) {W W' : Matrix s s ℂ}

omit [NeZero K] in
/-- `conj H_0(s̄'') = (1 ⊗ W') H_0(s'') (1 ⊗ W)` for `W W' = 1`: `H_0` is real on real parameters
and scalar in the spin (`map_conj_levelZeroDiagonal`,
`one_kronecker_mul_levelZeroDiagonal_mul_one_kronecker`). -/
theorem map_conj_levelZeroDiagonal_star (hW : W * W' = 1)
    (s'' : (Fin 3 → ZMod K) → ℂ) :
    (levelZeroDiagonal (n := 2) (N := N) (s := s) sc K L fun c ↦ starRingEnd ℂ (s'' c)).map
        (starRingEnd ℂ) =
      ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W') *
        levelZeroDiagonal (n := 2) (N := N) (s := s) sc K L s'' *
        ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W) := by
  have hs : (fun c ↦ starRingEnd ℂ (starRingEnd ℂ (s'' c))) = s'' :=
    funext fun c ↦ Complex.conj_conj _
  rw [map_conj_levelZeroDiagonal, hs]
  exact (one_kronecker_mul_levelZeroDiagonal_mul_one_kronecker sc K L s''
    (mul_eq_one_comm.1 hW)).symm

omit [NeZero N] [NeZero K] [Fintype s] in
/-- **The transport relation on the Hölder rows**: the Hölder quotient with the transports of
`-B̄` is the conjugate of the quotient with the transports of `B` (`conj U_{-B̄} = U_B`, QED3.tex
31a47c5 l.12376; the weights `d_X^α` are real). -/
theorem map_conj_holderQuotient_pairTransport_neg_star
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
      (fun x ↦ pairTransport q (-star B) x.1.1.1 x.1.2.1)).map (starRingEnd ℂ) =
      holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
        (fun x ↦ pairTransport q B x.1.1.1 x.1.2.1) := by
  have hU : ∀ c c' : Fin 3 → ZMod N,
      starRingEnd ℂ (pairTransport q (-star B) c c') = pairTransport q B c c' := fun c c' ↦ by
    simp only [pairTransport, ← Complex.exp_conj, map_neg, LinearMap.complexExtend_star,
      map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj]
    ring_nf
  rw [map_conj_holderQuotient]
  simp only [hU]

/-- **The reality identity of the level-zero fluctuation field `W_0^# = H_0^# Γ_0`** (the `k = 0`
form of `map_conj_weakenedFluctuationField_neg_star`; NLM1's identities for `H_k`, `Γ_k` and the
Hölder rows, QED3.tex 31a47c5 l.12366–12377, at `k = 0` for a reality matrix `ϰ = W`): for
`W W' = 1`, `W γ̄_μ W' = γ_μ`, `W Γ̄ W' = -Γ` and a real linear phase map `τ`,
`conj W_0^#(-B̄, s̄'') = (1 ⊗ W)ᵀ W_0^#(B, s'') ((1 ⊗ W')ᵀ` on the activity legs`)`. -/
theorem map_conj_levelZeroFluctuationField_neg_star (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L (-star B)
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W)ᵀ *
        levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L B s'' *
        (((1 : Matrix (ChamberSite N ⊕ HolderPair N sc) (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ
          W').submatrix activityLegChart activityLegChart)ᵀ := by
  rw [levelZeroFluctuationField, levelZeroFluctuationField, map_conj_evalMatrix, Matrix.map_mul,
    map_conj_holderQuotient_pairTransport_neg_star, map_conj_levelZeroDiagonal_star (sc := sc) L hW,
    map_conj_levelZeroCovariance_neg_star γ w ρ p β ℓ _ Γ bL sc τ q cubeNeighbours hW hγ hΓ hτ B
      s'',
    one_kronecker_conj_mul_conj hW,
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ W'),
    submatrix_activityLegChart_one_kronecker, fromBlocks_transpose]
  simp only [transpose_zero]

omit [NeZero K] in
/-- **The reality identity of the barred level-zero fluctuation field `W̄_0^# = H̄_0^#`** (the
`k = 0` form of `map_conj_barWeakenedFluctuationField_neg_star`; NLM1's barred and Hölder-row
reality identities, QED3.tex 31a47c5 l.12373–12377, at `k = 0`): for `W W' = 1`,
`conj W̄_0^#(-B̄, s̄'') = (1 ⊗ W)ᵀ W̄_0^#(B, s'') ((1 ⊗ W')ᵀ` on the activity legs`)`. At `k = 0`
`H̄_0 = H_0` is real and spin-scalar, so the source's `ϰ𝖢 = -𝖢ϰ` (l.12373–12374) is not used. -/
theorem map_conj_barLevelZeroFluctuationField_neg_star (hW : W * W' = 1)
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (-star B)
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W)ᵀ *
        barLevelZeroFluctuationField (s := s) (sc := sc) q α L B s'' *
        (((1 : Matrix (ChamberSite N ⊕ HolderPair N sc) (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ
          W').submatrix activityLegChart activityLegChart)ᵀ := by
  have hB : -(-star B) = -star (-B) := by rw [star_neg]
  rw [barLevelZeroFluctuationField, barLevelZeroFluctuationField, map_conj_evalMatrix, hB,
    map_conj_holderQuotient_pairTransport_neg_star, map_conj_levelZeroDiagonal_star (sc := sc) L hW,
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ W'),
    submatrix_activityLegChart_one_kronecker, fromBlocks_transpose]
  simp only [transpose_zero]

/-- **The reality map on the level-zero fluctuation shift** (the `k = 0` form of
`star_pairMap_pairMap_weakenedFluctuationField_neg_star`; NLM1 eq:rgnl-GW under the reality map,
the identities for `W_k^#`, `W̄_k^#`, QED3.tex 31a47c5 l.12366–12377 with "Wick pairings are …
invariant under `W ↦ UW`, `W̄ ↦ (U⁻¹)ᵀ W̄`", l.12293–12299, at `k = 0` for a reality matrix
`ϰ = W`): under the hypotheses of `map_conj_levelZeroFluctuationField_neg_star`, with
`U = 1 ⊗ W̄'` on the fluctuation generators (`P = Uᵀ` on both bars) and
`S = legSpinSubst activityLegChart 1 ![W̄', W̄']` on the activity legs,
`star (P (W_0^#(-B̄, s̄'') ψ)) = W_0^#(B, s'') (star (S ψ))` on both bars. -/
theorem star_pairMap_pairMap_levelZeroFluctuationField_neg_star (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (ψ : ActivityLeg N sc s ×ₗ Fin 2 → ℂ) :
    star (pairMap ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W'.map (starRingEnd ℂ))ᵀ
        ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W'.map (starRingEnd ℂ))ᵀ
        (pairMap (levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L (-star B)
            fun c ↦ starRingEnd ℂ (s'' c))
          (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (-star B)
            fun c ↦ starRingEnd ℂ (s'' c)) ψ)) =
      pairMap (levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L B s'')
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L B s'')
        (star (legSpinSubst activityLegChart 1 ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)]
          ψ)) := by
  have h2 : (W'.map (starRingEnd ℂ)).map (starRingEnd ℂ) = W' := by
    ext i j
    simp
  have hU : (((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W'.map (starRingEnd ℂ))ᵀ).map
      (starRingEnd ℂ) * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W)ᵀ = 1 := by
    rw [transpose_map, map_conj_one_kronecker_of, ← transpose_mul, ← mul_kronecker_mul,
      Matrix.one_mul, h2, hW, one_kronecker_one, transpose_one]
  have key : ∀ X Y : Matrix (ChamberSite N × s) (ActivityLeg N sc s) ℂ,
      X.map (starRingEnd ℂ) = ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W)ᵀ * Y *
        (((1 : Matrix (ChamberSite N ⊕ HolderPair N sc) (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ
          W').submatrix activityLegChart activityLegChart)ᵀ →
      (((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ W'.map (starRingEnd ℂ))ᵀ * X).map
          (starRingEnd ℂ) =
        Y * ((((1 : Matrix (ChamberSite N ⊕ HolderPair N sc)
          (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ
            ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)] 0).submatrix activityLegChart
            activityLegChart)ᵀ).map (starRingEnd ℂ) := fun X Y hXY ↦ by
    rw [Matrix.map_mul, hXY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.cons_val_zero, transpose_map, ← Matrix.submatrix_map, map_conj_one_kronecker_of, h2]
  rw [pairMap_pairMap_apply, star_pairMap, legSpinSubst_eq_pairMap, star_pairMap,
    pairMap_pairMap_apply,
    key _ _ (map_conj_levelZeroFluctuationField_neg_star γ w ρ p β ℓ m Γ bL τ q α L hW hγ hΓ hτ B
      s''),
    key _ _ (map_conj_barLevelZeroFluctuationField_neg_star q α L hW B s'')]
  rfl

/-- **The reality map on the level-zero fluctuation shift at the chamber data** (the
`star_pairMap_pairMap_levelZeroFluctuationField_neg_star` at the chamber data, QED3.tex 31a47c5
l.12366–12377 and l.12293–12299 at `k = 0`): at the chamber spin matrices, `Γ = γ₅`, RN1's
`ϰ = γ₅ (i γ₂)` and the source's phase map `τ = nestedPhaseMap p' L' k lift`, with `U = 1 ⊗ ϰ̄`
on the fluctuation generators and the reality map `chamberReality ϰ` of the activity legs,
`star (Uᵀ W_0^#(-B̄, s̄'') ψ) = W_0^#(B, s'') (star (chamberReality ϰ ψ))` on both bars, for every
datum. No hypothesis (`chamberReality_spec`, `nestedPhaseMap_star`). -/
theorem star_pairMap_pairMap_levelZeroFluctuationField_chamber_neg_star (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (β : (Fin 3 → ZMod N) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (m bL : ℝ) (p' : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (L' k : ℕ)
    (lift : (Fin 3 → ZMod N) → Fin 3 → ℤ) (q α : ℝ) (L : ℕ)
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (ψ : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :
    star (pairMap ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
        ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
        (pairMap (levelZeroFluctuationField (sc := sc) chamberGamma w ρ p β ℓ m chamberGammaFive
            bL (nestedPhaseMap p' L' k lift) q α L (-star B) fun c ↦ starRingEnd ℂ (s'' c))
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L (-star B)
            fun c ↦ starRingEnd ℂ (s'' c)) ψ)) =
      pairMap (levelZeroFluctuationField (sc := sc) chamberGamma w ρ p β ℓ m chamberGammaFive bL
          (nestedPhaseMap p' L' k lift) q α L B s'')
        (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L B s'')
        (star (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)) ψ)) := by
  obtain ⟨h1, hμ, hΓ, -, -⟩ := chamberReality_spec
  exact star_pairMap_pairMap_levelZeroFluctuationField_neg_star chamberGamma w ρ p β ℓ m
    chamberGammaFive bL (nestedPhaseMap p' L' k lift) q α L h1 hμ hΓ
    (nestedPhaseMap_star p' L' k lift) B s'' ψ

end FluctuationField

end AbelianGauge
