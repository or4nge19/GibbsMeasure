/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroCovariance
public import GibbsMeasure.Model.ChamberDirac.DeterminantQuotient

/-!
# FBM1 Proposition 6.1 at every level, assembled

The conjuncts of FBM1 Proposition 6.1 (QED3.tex 31a47c5 `prop:local-determinant-expansion`
l.8280–8296) at level zero and at the positive levels, at FBM1's data and running coefficients,
with one charge ceiling and one threshold.

## Main results

* `smul_mem_cubeNeighbours`, `cubeNeighbours_smul`: an affine signed permutation carries the
  neighbours of a cube to the neighbours of its image.
* `det_chamberDiracC_inv_add_smul_blockMeanUnits_inv`,
  `conj_det_chamberDiracC_add_smul_blockMeanUnits`: FBM1's `δZ₀(-A) = δZ₀(A) = conj δZ₀(Ā)` for
  the level-zero operator `F₀ = 𝒟 + b_L P_L`.
* `exists_chargeCeiling_levelZero_det_div_eq_exp_sum_symmetrizedTerm`: the second identity of
  eq:local-determinant-quotient at `k = 0` on `G̃₀` (reduction).
* `blockedPropagatorC_eq_zero_of_not_connected`, `localDeterminantC_eq_zero_of_not_connected`,
  `localDeterminantC_coarseTransportMap_eq_zero_of_not_connected`,
  `levelZeroPolymerKernel_eq_zero_of_not_connected`,
  `localDeterminantZero_levelZeroPolymerKernel_eq_zero_of_not_connected`: the polymer propagators
  and the local determinant terms vanish off FBM1's connected polymers `𝒫_k` (l.7460–7461).
* `exists_chargeCeiling_localDeterminantExpansion_levelZero`,
  `exists_chargeCeiling_localDeterminantExpansion_pos_level`,
  `exists_chargeCeiling_localDeterminantExpansion_forall_level`: **reductions of FBM1
  Proposition 6.1** at `k = 0`, at every `k ≥ 1`, and at every `k ≥ 0` with one tuple — absolute
  convergence of the defining integrals, both identities of eq:local-determinant-quotient (sums
  over `𝒫_k`), the
  activity bounds, analyticity and locality of
  `Ẽ_k`, `E^d_k`, evenness, analytic reality, gauge invariance and lattice step covariance of
  `E^d_k` (and invertibility of `F_∞` at `k ≥ 1`); periodic boundary, carrier threshold, NOT the
  source statement: see the docstrings.

Also here (homes of inputs): `det_chamberDiracC_expLinkC_neg_add_smul_blockMeanUnits`,
`conj_det_chamberDiracC_expLinkC_star_add_smul_blockMeanUnits` (charge conjugation and reality of
the level-zero determinant at `-A`, `Ā`).

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1; QED3.tex 31a47c5
  `prop:local-determinant-expansion`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell EuclideanSpace LatticeGauge LatticeGauge.Abelian
open ZMod Complex SimpleGraph CubicalCochain
open scoped Kronecker

namespace AffineSignedPerm

section Neighbours

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-- **An affine signed permutation carries neighbouring cubes to neighbouring cubes**:
`x ∈ N(c) → g x ∈ N(g c)`, `N(c) = c + {-1, 0, 1}^ι` (`cubeNeighbours`). -/
theorem smul_mem_cubeNeighbours (g : AffineSignedPerm ι) {c x : ι → ZMod K}
    (hx : x ∈ cubeNeighbours c) : g • x ∈ cubeNeighbours (g • c) := by
  simp only [cubeNeighbours, Fintype.mem_piFinset, Finset.mem_insert,
    Finset.mem_singleton] at hx ⊢
  intro i
  rw [smul_apply, smul_apply, SignedPerm.smul_apply, SignedPerm.smul_apply]
  rcases Int.units_eq_one_or (g.right.left i) with hu | hu <;>
    rcases hx (g.right.right⁻¹ i) with h | h | h <;> rw [hu, h] <;>
    simp only [one_smul, Units.neg_smul] <;>
    first | exact Or.inr (Or.inl trivial) | (left; ring1) | (right; right; ring1)

/-- **The neighbours of the image cube are the image of the neighbours**:
`N(g c) = g N(c)` for every affine signed permutation `g`. -/
theorem cubeNeighbours_smul (g : AffineSignedPerm ι) (c : ι → ZMod K) :
    cubeNeighbours (g • c) = (cubeNeighbours c).image (MulAction.toPerm g) := by
  ext y
  simp only [Finset.mem_image, MulAction.toPerm_apply]
  refine ⟨fun hy ↦ ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩, ?_⟩
  · simpa only [inv_smul_smul] using smul_mem_cubeNeighbours g⁻¹ hy
  · rintro ⟨x, hx, rfl⟩
    exact smul_mem_cubeNeighbours g hx

end Neighbours

/-! ### FBM1's level-zero determinant: charge and complex conjugation -/

section LevelZeroDet

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s B : Type*}
  [DecidableEq s] [Fintype s] [DecidableEq B] (p : (Fin (n + 1) → ℤ) →+ X)
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (β : X × SignedPerm (Fin (n + 1)) → B)

/-- **Charge conjugation of FBM1's level-zero operator** (QED3.tex 31a47c5 l.8384–8385 at
`k = 0`, `F₀` of eq:level-zero-covariance l.7730–7732): for a charge conjugation `V`
(`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`), every coefficient `c` and phases `ψ`,
`det (𝒟(z⁻¹) + c P(ψ⁻¹)) = det (𝒟(z) + c P(ψ))`: the transpose of `𝒟(z) + c P(ψ)` is
`𝒟_{-γᵀ}(z⁻¹) + c P(ψ⁻¹)` (`transpose_chamberDiracC`, `transpose_blockMeanUnits`), and `1 ⊗ V`
conjugates it to `𝒟(z⁻¹) + c P(ψ⁻¹)` (`hoppingMatrix_id_mul_chamberDiracC_mul`,
`kronecker_one_mul_blockMeanUnits`, `det_one_kronecker_mul_mul`). -/
theorem det_chamberDiracC_inv_add_smul_blockMeanUnits_inv {V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (c : ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) :
    (chamberDiracC p γ w ρ M z⁻¹ + c • blockMeanUnits (s := s) β (fun v ↦ (ψ v)⁻¹)).det =
      (chamberDiracC p γ w ρ M z + c • blockMeanUnits (s := s) β ψ).det := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  rw [← det_transpose (chamberDiracC p γ w ρ M z + c • blockMeanUnits (s := s) β ψ),
    ← det_one_kronecker_mul_mul hV (chamberDiracC p γ w ρ M z + c • blockMeanUnits (s := s) β ψ)ᵀ]
  congr 1
  rw [transpose_add, transpose_smul, transpose_chamberDiracC, transpose_blockMeanUnits,
    Matrix.mul_add, Matrix.add_mul, ← hoppingMatrix_id_const_eq_kronecker,
    ← hoppingMatrix_id_const_eq_kronecker, hoppingMatrix_id_mul_chamberDiracC_mul w ρ p M _ _ hV,
    funext hγV, hoppingMatrix_id_const_eq_kronecker, hoppingMatrix_id_const_eq_kronecker,
    Matrix.mul_smul, Matrix.smul_mul, kronecker_one_mul_blockMeanUnits, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one, Matrix.mul_one]

/-- **Complex conjugation of FBM1's level-zero operator** (QED3.tex 31a47c5 l.8384–8387 at
`k = 0`): for `W W' = 1`, `W conj(γ_μ) W' = γ_μ`, a real coefficient `c` and phases
`ψ₂ = conj ψ`, `conj det (𝒟(z) + c P(ψ)) = det (𝒟(conj z) + c P(ψ₂))` (`map_conj_chamberDiracC`
and conjugation by `1 ⊗ W`). -/
theorem conj_det_chamberDiracC_add_smul_blockMeanUnits {W W' : Matrix s s ℂ}
    (hW : W * W' = 1) (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ) (c : ℝ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ ψ₂ : X × SignedPerm (Fin (n + 1)) → ℂˣ)
    (hψ₂ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v)) :
    starRingEnd ℂ (chamberDiracC p γ w ρ M z + (c : ℂ) • blockMeanUnits (s := s) β ψ).det =
      (chamberDiracC p γ w ρ M (fun l ↦ starRingEnd ℂ (z l)) +
        (c : ℂ) • blockMeanUnits (s := s) β ψ₂).det := by
  have hP : (blockMeanUnits (s := s) β ψ).map (starRingEnd ℂ) = blockMeanUnits β ψ₂ := by
    ext a b
    simp only [map_apply, blockMeanUnits_apply]
    split_ifs
    · rw [map_mul, map_mul, map_inv₀, map_natCast, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, map_inv₀, hψ₂, hψ₂]
    · exact map_zero _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _),
    Matrix.map_smul' _ _ _ (map_mul _), Complex.conj_ofReal, map_conj_chamberDiracC, hP,
    ← det_one_kronecker_mul_mul hW]
  congr 1
  rw [Matrix.mul_add, Matrix.add_mul, ← hoppingMatrix_id_const_eq_kronecker,
    ← hoppingMatrix_id_const_eq_kronecker, hoppingMatrix_id_mul_chamberDiracC_mul w ρ p M _ _ hW,
    funext hγW, hoppingMatrix_id_const_eq_kronecker, hoppingMatrix_id_const_eq_kronecker,
    Matrix.mul_smul, Matrix.smul_mul, kronecker_one_mul_blockMeanUnits, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, hW, one_kronecker_one, Matrix.mul_one]

end LevelZeroDet

section LevelZeroDetComposite

variable {n : ℕ}

/-- **Charge conjugation of the level-zero operator at `-A`** (the form of
`det_chamberDiracC_inv_add_smul_blockMeanUnits_inv` at a link field `e^{i q A}` and phases
`e^{i q τ A}` of an odd phase map `τ`): `det (𝒟(e^{-i q A}) + c P(e^{-i q τ A})) =
det (𝒟(e^{i q A}) + c P(e^{i q τ A}))` (`expLinkC_neg`). -/
theorem det_chamberDiracC_expLinkC_neg_add_smul_blockMeanUnits {X : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] {s B : Type*} [DecidableEq s] [Fintype s] [DecidableEq B]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (β : X × SignedPerm (Fin (n + 1)) → B) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (c : ℂ) (q : ℝ)
    (τ : (CubicalCell X (Fin (n + 1)) 1 → ℂ) → X × SignedPerm (Fin (n + 1)) → ℂ)
    (hτ : ∀ A, τ (-A) = -τ A) (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    (chamberDiracC p γ w ρ M (expLinkC q (-A)) +
        c • blockMeanUnits (s := s) β (expPhaseC q τ (-A))).det =
      (chamberDiracC p γ w ρ M (expLinkC q A) +
        c • blockMeanUnits (s := s) β (expPhaseC q τ A)).det := by
  have hψ : expPhaseC q τ (-A) = fun v ↦ (expPhaseC q τ A v)⁻¹ := by
    funext v
    ext
    simp only [coe_expPhaseC, hτ, Pi.neg_apply, Units.val_inv_eq_inv_val, ← Complex.exp_neg]
    ring_nf
  rw [expLinkC_neg, hψ]
  exact det_chamberDiracC_inv_add_smul_blockMeanUnits_inv p γ w ρ M β hV hγV c _ _

/-- **Reality of the level-zero determinant at `Ā`** (the composite of
`conj_det_chamberDiracC_add_smul_blockMeanUnits` and
`det_chamberDiracC_inv_add_smul_blockMeanUnits_inv`, `ϰ = γ₅ 𝖢`): for a real phase map `τ`
(`τ Ā = conj (τ A)`) and a real coefficient `c`,
`conj det (𝒟(e^{i q Ā}) + c P(e^{i q τ Ā})) = det (𝒟(e^{i q A}) + c P(e^{i q τ A}))`
(`expLinkC_star`, `coe_expPhaseC_star`). -/
theorem conj_det_chamberDiracC_expLinkC_star_add_smul_blockMeanUnits {X : Type*}
    [AddCommGroup X] [DecidableEq X] [Fintype X] {s B : Type*} [DecidableEq s] [Fintype s]
    [DecidableEq B] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (β : X × SignedPerm (Fin (n + 1)) → B)
    {V V' W W' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hW : W * W' = 1) (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ) (c q : ℝ)
    (τ : (CubicalCell X (Fin (n + 1)) 1 → ℂ) → X × SignedPerm (Fin (n + 1)) → ℂ)
    (hτ : ∀ A, τ (star A) = star (τ A)) (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    starRingEnd ℂ (chamberDiracC p γ w ρ M (expLinkC q (star A)) +
        (c : ℂ) • blockMeanUnits (s := s) β (expPhaseC q τ (star A))).det =
      (chamberDiracC p γ w ρ M (expLinkC q A) +
        (c : ℂ) • blockMeanUnits (s := s) β (expPhaseC q τ A)).det := by
  rw [conj_det_chamberDiracC_add_smul_blockMeanUnits p γ w ρ M β hW hγW c _ _
      (fun v ↦ (expPhaseC q τ A v)⁻¹) (fun v ↦ by
        rw [coe_expPhaseC_star q τ hτ, map_inv₀, Complex.conj_conj, Units.val_inv_eq_inv_val]),
    expLinkC_star]
  simp only [map_inv₀, Complex.conj_conj]
  exact det_chamberDiracC_inv_add_smul_blockMeanUnits_inv p γ w ρ M β hV hγV _ _ _

end LevelZeroDetComposite

/-! ### The second identity at level zero -/

section LevelZeroQuotient

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Input of `exists_chargeCeiling_localDeterminantExpansion_levelZero`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1, the second identity of
eq:local-determinant-quotient, at `k = 0` on `G̃₀` (periodic boundary, carrier threshold — NOT the
source statement; QED3.tex
31a47c5 l.8290–8292, proof l.8380–8398; `δZ₀(A) = det F₀` eq:level-zero-covariance l.7730–7732,
`c_0^d = 0` l.8157): with a charge conjugation `V` and a complex conjugation `W` of the spin
matrices (at FBM1's matrices `exists_chargeConjugation_fromBlocks_pauli`) there are constants
`G₀`, `C_C` and a charge ceiling `ē₀ > 0`, uniform in `γ₅`, such that for four-component spinors,
every `γ₅ = Γ` (Hermitian, `Γ² = 1`, anticommuting with the `γ_μ`) with `det Γ = 1`, every cube
side `sc` with `2^{n+3} C_C G₀ ≤ sc`, every charge `0 < e ≤ ē₀` and every connection `A` of `G̃₀`
with bound `e^{-1+ε}`: `det F₀(A) / det F₀(0) = exp (∑_Z (E^d₀(Z, A) - E^d₀(Z, 0)))`. Proof: the
first identity `exists_chargeCeiling_levelZero_localDeterminantZero` (at `r = 1`), continuity of
`t ↦ Ẽ₀(Z, t A)` from its analyticity on the star-shaped `G̃₀` (`IsLocallyGaugeBounded.smul`),
`δZ₀(-A) = δZ₀(A) = conj δZ₀(Ā)` (`det_chamberDiracC_inv_add_smul_blockMeanUnits_inv`,
`conj_det_chamberDiracC_add_smul_blockMeanUnits` with `expLinkC_neg`, `expPhaseC_neg`,
`expLinkC_star`, `coe_expPhaseC_star`) and `div_eq_exp_sum_symmetrizedTerm_sub_of_segment` with
`c₀ = 1`. -/
theorem exists_chargeCeiling_levelZero_det_div_eq_exp_sum_symmetrizedTerm (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL)
    {ε : ℝ} (hε : 0 < ε) {V V' W W' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hW : W * W' = 1)
    (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CC, 0 ≤ CC ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ),
      Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) → Fintype.card s = 4 →
      Γ.det = 1 → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) →
      (2 : ℝ) ^ (n + 3) * CC * G₀ ≤ sc →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e A) +
          (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)).det /
        (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e 0) +
          (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) 0)).det =
        Complex.exp (∑ Z : Finset κ',
          (symmetrizedTerm (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e B) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC e B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) X' Z)) A -
          symmetrizedTerm (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e B) +
              (bL : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ w ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC e B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) X' Z)) 0)) := by
  obtain ⟨G₀, hG₀, _α, -, CC, hCC, ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_levelZero_localDeterminantZero γ w ρ hn hγ hγγ hρ hw0 L hL hbL hε
  refine ⟨G₀, hG₀, CC, hCC, ē₀, hē₀, fun N' _ Γ hΓ hΓΓ hanti hs hdet m hm sc K _ hNK hdvd hodd hN3
    hsc κ' _ _ X' Kc hX' hM e he he₀ A hA ↦ ?_⟩
  have hH := fun (B : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ)
      (hB : IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ B (LatticeLink.equivCubicalCell l))) ↦
    H N' Γ hΓ hΓΓ hanti m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' 1 le_rfl
      (by rwa [one_pow, mul_one]) e he he₀ B hB
  have hneg : ∀ B : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ,
      (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e (-B)) +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) (-B))).det =
      (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e B) +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)).det := fun B ↦ by
    rw [expLinkC_neg, expPhaseC_neg]
    exact det_chamberDiracC_inv_add_smul_blockMeanUnits_inv _ γ w ρ _ _ hV hγV _ _ _
  refine div_eq_exp_sum_symmetrizedTerm_sub_of_segment
    (V := {B | IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
      (fun l ↦ B (LatticeLink.equivCubicalCell l))})
    (fun B hB t ht ↦ IsLocallyGaugeBounded.smul hB ht.1 ht.2)
    (fun B hB ↦ IsLocallyGaugeBounded.neg hB) (fun B hB ↦ IsLocallyGaugeBounded.star hB) univ
    (δZ := fun B ↦ (chamberDiracC (torusCast _) γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC e B) +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)).det)
    ?_ one_ne_zero (map_one _) (fun B hB ↦ (((hH B hB).1.1 hs hdet).symm.trans (one_mul _).symm))
    (fun B _ ↦ hneg B) ?_ hA
  · intro Z _ B hB t ht
    exact (((hH (t • B) (IsLocallyGaugeBounded.smul hB ht.1 ht.2)).2 Z).continuousAt.comp
      (f := fun t : ℝ ↦ t • B)
      (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
  · intro B _
    rw [conj_det_chamberDiracC_add_smul_blockMeanUnits _ γ w ρ _ _ hW hγW _ _ _
      (fun v ↦ (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B v)⁻¹) (fun v ↦ by
        rw [coe_expPhaseC_star _ _ (nestedPhaseMap_star _ L 1 torusLift), map_inv₀,
          Complex.conj_conj, Units.val_inv_eq_inv_val]), expLinkC_star]
    simp only [map_inv₀, Complex.conj_conj]
    exact det_chamberDiracC_inv_add_smul_blockMeanUnits_inv _ γ w ρ _ _ hV hγV _ _ _

end LevelZeroQuotient

/-! ### The polymer terms vanish off the connected polymers `𝒫_k` -/

section Support

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1's polymer propagator vanishes off the connected polymers** (QED3.tex 31a47c5
l.7460–7461: `𝒫_k` is the set of nonempty unions of `M`-cubes connected through faces; l.7541,
`S_y(A) = ∑_{X ∈ 𝒫_k} S^#_y(X, A)`): with the parameter cubes `X'_k = □_k^{~1}`, `n = s K` and
penalty pieces of `𝒬♯ 𝒬`, `𝒬♯ P 𝒬` of sup range `L ℓ₁`, `2 L ℓ₁ ≤ s`, `S_y(Z) = 0` unless `Z`
is connected in the cube-wall graph (`preconnected_of_polymerKernel_apply_ne_zero`; nonempty since
every walk support contains `□_{ω₀}^{~1}`). -/
theorem blockedPropagatorC_eq_zero_of_not_connected {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B₁ : Type*} [Fintype B₁] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) {sc : ℕ}
    (hNK : sc * K = N) (hsc : 2 * (L * ℓ₁) ≤ sc) (Γ : Matrix s s ℂ) (a b bL : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (Q : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (Q' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
    (P : Matrix (B₁ × s) (B₁ × s) ℂ)
    (hR : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    {Z : Finset (Fin (n + 1) → ZMod K)}
    (hZ : ¬ ((cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Connected) (y : ℝ) :
    blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL z Q Q' P (fun k ↦ cubeNeighbours k) Z y = 0 := by
  refine Matrix.ext fun d e ↦ ?_
  by_contra h
  rw [Matrix.zero_apply] at h
  rw [blockedPropagatorC, perturbedPolymerKernel] at h
  have hsc0 : 0 < sc :=
    (Nat.mul_pos two_pos (Nat.mul_pos (NeZero.pos L) (NeZero.pos ℓ₁))).trans_le hsc
  obtain ⟨ω, hω, -⟩ := exists_apply_ne_zero_of_polymerKernel_apply_ne_zero h
  have hk : ω.2 0 ∈ Z := hω ▸ mem_union_left _ (self_mem_cubeNeighbours _)
  exact hZ ((SimpleGraph.connected_iff _).2 ⟨preconnected_of_polymerKernel_apply_ne_zero hNK hsc0
    (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁)
      (3 * (sc / (L * ℓ₁)) / 2) sc k)
      (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M (3 * (sc / (L * ℓ₁)) / 2) sc k z Γ
          (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs a b bL y))
        (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q)
          (blockPenaltyCoeffs a b bL y)) k))
    (fun x x' hxx' ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M hp
      (Nat.pos_of_ne_zero (NeZero.ne _)) hR hxx') hsc Z h, ⟨⟨_, hk⟩⟩⟩)

/-- **FBM1's local determinant term vanishes off the connected polymers** (QED3.tex 31a47c5
l.7460–7461, eq:local-determinant-definition l.8257–8261: `Ẽ_k(X, A)` is defined for
`X ∈ 𝒫_k`): at `X'_k = □_k^{~1}` and penalty pieces of sup range `L ℓ₁` (the hypothesis `hR` of
`localDeterminantC_gauge_of_near`), `Ẽ(Z, A) = 0` unless `Z` is connected
(`blockedPropagatorC_eq_zero_of_not_connected`: the integrand vanishes). -/
theorem localDeterminantC_eq_zero_of_not_connected {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B₁ : Type*} [DecidableEq B₁] [Fintype B₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (L ℓ₁ : ℕ)
    [NeZero L] [NeZero ℓ₁] (M : ℝ) {sc : ℕ} (hNK : sc * K = N) (hsc : 2 * (L * ℓ₁) ≤ sc)
    (Γ : Matrix s s ℂ) (b bL q : ℝ) (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
    (Su P : Matrix (B₁ × s) (B₁ × s) ℂ)
    (hR : ∀ (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) e x x',
      penaltyPiece (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
            β₁ v.1) ψ) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    {Z : Finset (Fin (n + 1) → ZMod K)}
    (hZ : ¬ ((cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Connected)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P (fun k ↦ cubeNeighbours k) Z A =
      0 := by
  have h0 : ∀ y, localDeterminantIntegrandC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P
      (fun k ↦ cubeNeighbours k) Z A y = 0 := fun y ↦ by
    rw [localDeterminantIntegrandC, blockedPropagatorC_eq_zero_of_not_connected γ w ρ hp L ℓ₁ M
      hNK hsc Γ _ b bL _ _ _ P (hR _) hZ y]
    simp
  rw [localDeterminantC_eq_integral]
  simp [h0]

/-- **FBM1's `Ẽ_{k₀}(Z, ·)` at the transported coarse mean vanishes off the connected polymers**
(QED3.tex 31a47c5 l.7460–7461, l.8257–8261): on the torus `(ℤ/L^{k₀} L N')^{n+1}` with
`X'_k = □_k^{~1}`, `n = s K` and `2 L^{k₀+1} ≤ s`, FBM1's term with `P_L(A)` is `0` unless `Z` is
connected. Proof: at depth `k₀ + 1` with the untransported mean `Π`
(`localDeterminantC_succ_torusLift_eq`), `localDeterminantC_eq_zero_of_not_connected` with the sup
range of the penalty pieces (`torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero`). -/
theorem localDeterminantC_coarseTransportMap_eq_zero_of_not_connected {L N' k₀ : ℕ} [NeZero L]
    [NeZero N'] {sc K : ℕ} [NeZero K] (hNK : sc * K = L ^ k₀ * (L * N'))
    (hsc : 2 * (L * L ^ k₀) ≤ sc) (M : ℝ) (Γ : Matrix s s ℂ) (b bL q : ℝ)
    {Z : Finset (Fin (n + 1) → ZMod K)}
    (hZ : ¬ ((cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Connected)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L
        (L ^ k₀) M sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
        (fun k ↦ cubeNeighbours k) Z A = 0 := by
  have hN : ∀ e, #{v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k₀) (L * N') v.1 = e} =
        (L ^ k₀) ^ Fintype.card (Fin (n + 1)) * Fintype.card (SignedPerm (Fin (n + 1))) :=
    fun e ↦ by
      rw [← card_filter_torusCoarse_eq (ι := Fin (n + 1)) (L := L ^ k₀) (N' := L * N') e]
      exact card_filter_fst_eq_mul (C := SignedPerm (Fin (n + 1)))
        fun x : Fin (n + 1) → ZMod (L ^ k₀ * (L * N')) ↦ torusCoarse (L ^ k₀) (L * N') x = e
  have hβt := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin (n + 1)) (L ^ k₀) L N'
  have hβ₁t := isTorusBlocks_torusCoarse (ι := Fin (n + 1)) (L ^ k₀) (L * N')
  have hp : ∀ μ : Fin (n + 1), torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1) = Pi.single μ 1 :=
    fun μ ↦ torusCast_single _ μ
  rw [← localDeterminantC_succ_torusLift_eq γ w ρ k₀ (torusCast _) (L ^ k₀) M sc Γ b bL q _ Z A]
  refine localDeterminantC_eq_zero_of_not_connected γ w ρ hp _ L (L ^ k₀) M hNK hsc Γ b bL q
    (k₀ + 1) torusLift _ _ (fun ψ a x e hne ↦ ?_) hZ A
  rw [blockMean_one] at hne
  exact torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp
    (fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * L ^ k₀))) hp x)
    (fun _ _ h ↦ hβt.nest hβ₁t h) Γ (torusCoarse L N')
    (fun ψ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _ hN _ ψ) ψ a x e hne

/-- **FBM1's level-zero polymer propagator vanishes off the connected polymers** (QED3.tex
31a47c5 l.7460–7461, l.7541 at `k = 0`): at `X'_k = □_k^{~1}`, `n = s K`, `2 ℓ ≤ s` and blocks
`β` of side `ℓ`, `S_{0,y}(Z) = 0` unless `Z` is connected
(`preconnected_of_polymerKernel_apply_ne_zero` at the sup range `ℓ` of `F_y`,
`torusSupDist_le_of_levelZeroDiracAt_ne_zero`). -/
theorem levelZeroPolymerKernel_eq_zero_of_not_connected {N K : ℕ} [NeZero N] [NeZero K]
    {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B} {ℓ : ℕ} [NeZero ℓ]
    (hβ : IsTorusBlocks ℓ β) (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {sc : ℕ} (hNK : sc * K = N)
    (hsc : 2 * ℓ ≤ sc) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {Z : Finset (Fin (n + 1) → ZMod K)}
    (hZ : ¬ ((cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Connected) (y : ℝ) :
    levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL
      (fun k ↦ cubeNeighbours k) Z y = 0 := by
  refine Matrix.ext fun d e ↦ ?_
  by_contra h
  rw [Matrix.zero_apply, levelZeroPolymerKernel] at h
  have hsc0 : 0 < sc := (Nat.mul_pos two_pos (NeZero.pos ℓ)).trans_le hsc
  have hβ' := fun x ↦ hβ.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single N) x
  obtain ⟨ω, hω, -⟩ := exists_apply_ne_zero_of_polymerKernel_apply_ne_zero h
  have hk : ω.2 0 ∈ Z := hω ▸ mem_union_left _ (self_mem_cubeNeighbours _)
  exact hZ ((SimpleGraph.connected_iff _).2 ⟨preconnected_of_polymerKernel_apply_ne_zero hNK hsc0
    (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
      (levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y
        k))
    (fun x x' hxx' ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single N) γ w ρ
      M u Γ NeZero.one_le hβ' φL bL y hxx') hsc Z h, ⟨⟨_, hk⟩⟩⟩)

/-- **FBM1's level-zero term `Ẽ₀(Z, ·)` vanishes off the connected polymers** (QED3.tex 31a47c5
l.7460–7461, l.8264–8266): both integrands vanish
(`levelZeroPolymerKernel_eq_zero_of_not_connected`). -/
theorem localDeterminantZero_levelZeroPolymerKernel_eq_zero_of_not_connected {N K : ℕ}
    [NeZero N] [NeZero K] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B} {ℓ : ℕ}
    [NeZero ℓ] (hβ : IsTorusBlocks ℓ β) (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {sc : ℕ}
    (hNK : sc * K = N) (hsc : 2 * ℓ ≤ sc)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {Z : Finset (Fin (n + 1) → ZMod K)}
    (hZ : ¬ ((cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Connected)
    (F₀ S : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    localDeterminantZero F₀ S (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL
      (fun k ↦ cubeNeighbours k) Z) = 0 := by
  rw [funext (levelZeroPolymerKernel_eq_zero_of_not_connected γ w ρ hβ M Γ bL hNK hsc u φL hZ)]
  simp [localDeterminantZero]

end Support

/-! ### FBM1 Proposition 6.1 at the positive levels -/

section AllLevels

variable (ρ : ℝ)

/-- **Input of `exists_chargeCeiling_localDeterminantExpansion_forall_level`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1 at every level `k ≥ 1`, assembled (periodic
boundary,
carrier threshold — NOT the source statement; QED3.tex 31a47c5 `prop:local-determinant-expansion`
l.8280–8296). At FBM1's data — dimension three, `γ_μ = diag(σ_μ, -σ_μ)` and
`γ₅ = (0 1; 1 0)` (l.742–745, l.6477–6479), weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`, odd
`L > 1` — and FBM1's coefficients (l.6892–6894: `b = 1`, `b_L = b / L`, at depth `k₀ ≥ 1` the
running `b_{k₀} = (1 - L⁻¹)/(1 - L^{-k₀})`, `blockPenaltyCoeff`), for every `κ ≥ 0` there are one
charge ceiling `ē₀ > 0`, with one threshold constant `M₀` fixed before `κ`, such that for
every depth `k₀ ≥ 1`, FBM1's windows, every cube side `M = sc / L^{k₀} ≥ M₀ e^{27 κ_w}`, every
charge `0 < e ≤ ē₀` and every
connection `A` of `G̃_k` with bound `e^{-1+ε}` (`IsLocallyGaugeBounded`, l.7205–7218), with
`Ẽ_{k₀}(Z, ·)` FBM1's local determinant terms at the transported coarse mean `P_L(A)`
(`localDeterminantC`, eq:local-determinant-definition l.8259–8263, polymer supports
`cubeNeighbours`) and `δZ_{k₀}` FBM1's block determinant (`coarseDetC`):
* every integral `Ẽ_{k₀}(Z, A)` converges absolutely (l.8281–8282; `localDeterminantIntegrandC`);
* `F_∞(A)` is invertible;
* `δZ_{k₀}(A) = exp (c_k^d n_k + ∑_{Z ∈ 𝒫_k} Ẽ_{k₀}(Z, A))` with
  `c_k^d = 4 ((1 - L⁻³) log b_k + L⁻³ log (b_k + b_L))`, `n_k = (L N')³` (l.8154–8157, l.8290);
* `δZ_{k₀}(A) / δZ_{k₀}(0) = exp (∑_{Z ∈ 𝒫_k} (E^d_{k₀}(Z, A) - E^d_{k₀}(Z, 0)))`
  (l.8291–8292), the sums over FBM1's polymers `𝒫_k` (`Pk`: the nonempty unions of cubes connected
  through faces, l.7460–7461), off which `Ẽ_{k₀}` vanishes
  (`localDeterminantC_coarseTransportMap_eq_zero_of_not_connected`);
* for every connected polymer `X`, `Ẽ_{k₀}(X, ·)` and `E^d_{k₀}(X, ·)` are analytic at `A` and
  bounded by `C_d M³ e^{-(κ+1) d_M(X)}` with FBM1's `C_d` at `b = 1` and the calibrated
  `C_w = 64 K_pol max{C^F, 116 C_P^ph M^{402 α₀}, 4 e^{2γ_w} M^{27 α₀}}` (l.8274–8277,
  l.12901–12905) for every `C_P^ph`, `γ_w ≥ 0` and every `C^F ≥ 32 a' e^{27 κ_w}` (l.8284–8287;
  FBM1's formula for `C^F`, eq:constants-fermion-calibration l.20974–20982, at this `a'` is one:
  `mul_exp_le_fermionCalibrationConstant`);
* FBM1's polymer-propagator bound (eq:polymer-propagator-bound l.7531–7534, at `κ' = κ_w`) with
  one rate `γd > 0` and one constant `a' ≥ 0` for all `κ`, `κ_w`: for `0 ≤ γ_w ≤ γd`,
  `ℓ₁⁻¹ ∑_{x' ∈ Δ_{z'}} |S_{k₀,y}(X, A)(x, x')| ≤ 32 a' e^{27 κ_w} e^{-γ_w d(z, z') - κ_w d_M(X)}`
  (`ℓ₁ = L^{k₀}`, `blockedPropagatorAtC`); `C_w ≥ C^F ≥ 32 a' e^{27 κ_w}`, so `C_w` witnesses
  FBM1's component bound of the propagators (l.8241–8256) at `κ_w ≥ κ + 2` (FBM1's
  `κ_w = κ + κ₀ + 3`, l.8242);
* locality (l.8283, "depending only on bonds meeting `X`"): `Ẽ_{k₀}(Z, ·)` and `E^d_{k₀}(Z, ·)`
  depend only on the links based in the cubes of `Z` (at the transported `P_L(·)`;
  `localDeterminantC_coarseTransportMap_gauge_of_near` at `λ = 0`, `cubeIndex_eq_of_block_eq`);
* `E^d_{k₀}` is even, `conj E^d_{k₀}(Z, B̄) = E^d_{k₀}(Z, B)`, gauge invariant and covariant under
  the lattice step group `blockSymm s r t` (l.8294–8296), at every connection `B`.
NOT the source statement: the boundary is periodic (Divergences DEF-W111-CHAR), the threshold
`M ≥ M₀ e^{27 κ_w}` has the `κ`-dependence of FBM1's fermion threshold `108 π C_V a' e^{27 κ'}`
of `M_F` (eq:constants-M l.20907–20918) but its constant `M₀` is the carrier's (not yet compared
with `108 π C_V a'`, Divergences DEF-W111-SCALE), `γd`, `a'` are the carrier's rate and constant of
eq:polymer-propagator-bound — FBM1's `γ`, `a'` (l.7152–7153) are built from proof-internal
constants and have no printed value (Divergences 'carrier FBM1 Prop 6.1 conjuncts').
Proof: `exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC` (absolute convergence,
invertibility, first identity),
`exists_chargeCeiling_coarseDetC_div_eq_exp_sum_symmetrizedTerm` (witnesses
`exists_chargeConjugation_fromBlocks_pauli`),
`exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level`, uniform in
`b ∈ [1 - L⁻¹, 1]` at `b = b_{k₀}`; `symmetrizedTerm_neg`, `conj_symmetrizedTerm_star`,
`symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge` and
`symmetrizedTerm_localDeterminantC_coarseTransportMap_pullback_blockSymm` (`cubeNeighbours_smul`).
-/
theorem exists_chargeCeiling_localDeterminantExpansion_pos_level (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * κw) ≤ CF →
      ∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * κw) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
        (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      let Et : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
        localDeterminantC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
          (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
          (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) Z B
      let δZ : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
        coarseDetC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
            Fin 4 → ℝ) i) (torusCoarse (L ^ k₀) (L * N')) (fromBlocks 0 1 1 0)
          (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ ((L ^ k₀ : ℕ) : ℝ)⁻¹ e L k₀ torusLift B
      let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
      (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn
        (localDeterminantIntegrandC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
          (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
          (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
          (fun k ↦ cubeNeighbours k) Z A) (Set.Ioi 0)) ∧
      IsUnit (blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e A) (1 ⊗ₖ fromBlocks 0 1 1 0)
          (blockLiftUnits (fun v : _ × SignedPerm (Fin 3) ↦ torusCoarse (L ^ k₀) (L * N') v.1)
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin 3) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
          (blockLiftUnits (fun v : _ × SignedPerm (Fin 3) ↦ torusCoarse (L ^ k₀) (L * N') v.1)
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
              blockMeanUnits (torusCoarse L N') (expPhaseC e
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin 3) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
          (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ))).det ∧
      δZ A = Complex.exp (((4 * ((1 - ((L : ℝ) ^ 3)⁻¹) * Real.log (blockPenaltyCoeff L k₀) +
          ((L : ℝ) ^ 3)⁻¹ * Real.log (blockPenaltyCoeff L k₀ + (L : ℝ)⁻¹)) *
            ((L * N' : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) + ∑ Z ∈ Pk, Et Z A) ∧
      δZ A / δZ 0 =
        Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) A - symmetrizedTerm (Et Z) 0)) ∧
      (∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖Et X A‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        ‖symmetrizedTerm (Et X) A‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        AnalyticAt ℂ (Et X) A ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) A ∧
        (γw ≤ γd → ∀ (y : ℝ)
          (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (z' : Fin 3 → ZMod (L * N')),
          ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
              (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ torusCoarse (L ^ k₀) (L * N') x'.1.1 = z'),
            ‖blockedPropagatorAtC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
              (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
              (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift
              (blockMeanUnits (torusCoarse L N') (expPhaseC e
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
              (fun k ↦ cubeNeighbours k) X A y x x'‖ ≤
            32 * a' * Real.exp (27 * κw) *
            Real.exp (-(γw * ZMod.torusSupDist (torusCoarse (L ^ k₀) (L * N') x.1.1) z') -
              κw * AbelianGauge.Polymer.size K X))) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (B B' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ x μ, cubeIndex sc K x ∈ Z → B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ))) →
        Et Z B' = Et Z B ∧ symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z) (-B) = symmetrizedTerm (Et Z) B ∧
          starRingEnd ℂ (symmetrizedTerm (Et Z) (star B)) = symmetrizedTerm (Et Z) B) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ)
        (B B' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ l, B' l = B l - ((lam ((linkEquiv.symm l).1 +
          torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
            lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
        symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
      ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
        (B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z)
          (pullback ((blockSymm sc r t).toLatticeIsometry
              (torusCast_single (L ^ k₀ * (L * N')))).toFun
            ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k₀ * (L * N')))).dirs
            ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k₀ * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 B) =
          symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) B := by
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hLi : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hb₀ : (0 : ℝ) < 1 - (L : ℝ)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hL1']
  have hγ : ∀ μ, (fromBlocks (pauli μ) 0 0 (-pauli μ)).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  have hγγ := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hs : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
  have h4 : ((Fintype.card (Fin 2 ⊕ Fin 2) : ℕ) : ℝ) = 4 := by rw [hs]; norm_num
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero
  have hΓΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks 0 1 1 0 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  obtain ⟨V, V', W, W', hV, hγV, hΓV, hW, hγW, hΓW⟩ := exists_chargeConjugation_fromBlocks_pauli
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ := exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC _
    ![6, 6 * √2, 6 * √2, 6] ρ (by norm_num) hγ hγγ sum_smul_bondDirection_standard hρ
    standardWeights_pos L hL hb₀ (sub_le_self _ hLi.le) hLi hε (s := Fin 2 ⊕ Fin 2)
  obtain ⟨ē₂, hē₂, M₂, H₂⟩ := exists_chargeCeiling_coarseDetC_div_eq_exp_sum_symmetrizedTerm _
    ![6, 6 * √2, 6 * √2, 6] ρ (by norm_num) hγ hγγ sum_smul_bondDirection_standard hρ
    standardWeights_pos L hL hb₀ (sub_le_self _ hLi.le) hLi hε hV hγV hW hγW
    (3 ^ Fintype.card (Fin 3))
  obtain ⟨γd₃, hγd₃, a'₃, ha'₃, M₃, H₃⟩ :=
    exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level _ ρ
    hs hγ hγγ hρ hρ1 L hL hL1 hε
  refine ⟨γd₃, hγd₃, a'₃, ha'₃, max M₁ (max M₂ M₃), fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₃, hē₃, H₃⟩ := H₃ κ hκ κw hκw
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃),
    fun CF CPph γw hγw hCF N' k₀ _ hk₀ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ A
      hA ↦ ?_⟩
  intro Et δZ Pk
  have hEt : ∀ Z : Finset (Fin 3 → ZMod K),
      ¬ ((cubeWallGraph (Fin 3) (ZMod K)).induce (Z : Set (Fin 3 → ZMod K))).Connected →
        ∀ B, Et Z B = 0 := fun Z hZ B ↦
    localDeterminantC_coarseTransportMap_eq_zero_of_not_connected _ _ ρ hNK
      ((Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 4)).trans_lt hsc).le _ _ _ _ e hZ B
  have hsum : ∀ g : Finset (Fin 3 → ZMod K) → ℂ, (∀ Z : Finset (Fin 3 → ZMod K),
      ¬ ((cubeWallGraph (Fin 3) (ZMod K)).induce (Z : Set (Fin 3 → ZMod K))).Connected →
        g Z = 0) → ∑ Z ∈ Pk, g Z = ∑ Z, g Z := fun g hg ↦
    sum_filter_of_ne fun Z _ h ↦ by_contra fun hZ ↦ h (hg Z hZ)
  have hsym : ∀ Z : Finset (Fin 3 → ZMod K),
      ¬ ((cubeWallGraph (Fin 3) (ZMod K)).induce (Z : Set (Fin 3 → ZMod K))).Connected →
        ∀ B, symmetrizedTerm (Et Z) B = 0 := fun Z hZ B ↦ by
    simp only [symmetrizedTerm, fourTermMean, hEt Z hZ, map_zero, add_zero, zero_div]
  have hnear : ∀ Z : Finset (Fin 3 → ZMod K), ∀ k, cubeNeighbours k ⊆ Z → ∀ x μ,
      (∃ x', torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x') =
        torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
      linkEquiv (x, μ) ∈ linkEquiv '' {xμ : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × Fin 3 |
        cubeIndex sc K xμ.1 ∈ Z} := fun Z k hk x μ ⟨x', hb, hx'⟩ ↦ ⟨(x, μ),
      hk (by rw [← cubeIndex_eq_of_block_eq hdvd
        (isTorusBlocks_torusCoarse_torusCoarse (L ^ k₀) L N') hb]; exact hx'), rfl⟩
  have hbk := sub_le_blockPenaltyCoeff hL1' hk₀
  have hbk1 := blockPenaltyCoeff_le_one hL1' hk₀
  have hM' := le_of_mul_exp_le (by linarith only [hκ, hκw]) (Nat.cast_nonneg _) hM
  have hM₁ := (le_max_left _ _).trans hM'
  have hM₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM'
  have hM₃ := mul_exp_le_of_max_mul_exp_le_right (mul_exp_le_of_max_mul_exp_le_right hM)
  have he₁ := he₀.trans (min_le_left _ _)
  have he₂ := he₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ := he₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hU, hδ, hint⟩ := H₁ _ hbk hbk1 N' k₀ _ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM₁ _
    (fun k ↦ cubeNeighbours k) e he he₁ A hA
  rw [h4] at hδ
  refine ⟨hint, hU, by rw [hsum (fun Z ↦ Et Z A) fun Z hZ ↦ hEt Z hZ A]; exact hδ,
    by rw [hsum (fun Z ↦ symmetrizedTerm (Et Z) A - symmetrizedTerm (Et Z) 0)
          fun Z hZ ↦ by rw [hsym Z hZ A, hsym Z hZ 0, sub_zero]]
       exact H₂ _ hbk hbk1 N' k₀ _ hΓ hΓΓ (Or.inl hΓV) (Or.inl hΓW) m hm0 hm1 sc K hNK
        hdvd hodd hN3 hsc hM₂ _ _ (fun k ↦ card_cubeNeighbours_le k) e he he₂ A hA,
    fun X hX ↦ (H₃ CF CPph γw hγw hCF).2 N' k₀ hk₀ _ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3
      hsc
      hM₃ e he he₃ A hA X hX,
    fun Z B B' hB ↦ ⟨localDeterminantC_coarseTransportMap_gauge_of_near _ _ ρ hL hNK hdvd hodd
      hN3 hsc _ _ _ _ e _ Z _ (hnear Z) (fun _ ↦ 0)
      (fun l hl ↦ by obtain ⟨⟨x, μ⟩, hx, rfl⟩ := hl; rw [hB x μ hx]; simp),
      symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near _ _ ρ hL hNK hdvd hodd
        hN3 hsc _ _ _ _ e _ Z _ (hnear Z) (fun _ ↦ 0)
        (fun l hl ↦ by obtain ⟨⟨x, μ⟩, hx, rfl⟩ := hl; rw [hB x μ hx]; simp)⟩,
    fun Z B ↦ ⟨symmetrizedTerm_neg _ B, conj_symmetrizedTerm_star _ B⟩,
    fun Z lam B B' hB ↦ symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge _ _ ρ L N' k₀
      _ sc _ _ _ e _ Z lam hB, fun r t Z B ↦ ?_⟩
  exact symmetrizedTerm_localDeterminantC_coarseTransportMap_pullback_blockSymm
    pauli_mul_add_pauli_mul _ ρ k₀ hL hNK (hL.mul (hL.pow)) hdvd hodd
    (by rw [pow_succ']; exact hdvd)
    ((chartWidth_three_mul_div_two hdvd hodd).trans_le ((Nat.le_add_right _ _).trans hN3))
    _ _ _ e r t _ (MulAction.toPerm (blockSymm 1 r t)) (fun c ↦ cubeNeighbours_smul _ c) Z B

/-- **Input of `exists_chargeCeiling_localDeterminantExpansion_forall_level`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1 at `k = 0`, assembled (periodic boundary, carrier
threshold — NOT the source statement; QED3.tex 31a47c5 `prop:local-determinant-expansion`
l.8280–8296). At FBM1's data — dimension three, `γ_μ = diag(σ_μ, -σ_μ)` and
`γ₅ = (0 1; 1 0)` (l.742–745, l.6477–6479), weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`, odd
`L > 1`, `b = 1`, `b_L = b / L` (l.6892–6894) — for every `κ ≥ 0` there are a charge ceiling
`ē₀ > 0`, with one threshold constant `M₀` fixed before `κ`, such that for FBM1's windows,
every cube side `M = sc ≥ M₀ e^{27 κ_w}`, every charge `0 < e ≤ ē₀` and every connection `A` of
`G̃₀` with bound `e^{-1+ε}`
(`IsLocallyGaugeBounded`, l.7205–7218), with `Ẽ₀(Z, ·)` FBM1's level-zero terms
(`localDeterminantZero`, eq:local-determinant-definition l.8264–8266, polymer supports
`cubeNeighbours`) and `δZ₀ = det F₀` (eq:level-zero-covariance l.7730–7732):
* both integrals defining `Ẽ₀(Z, A)` converge absolutely (l.8281–8282): `y⁻¹ Tr [F₀ S_{0,y}]` is
  integrable on `(1, ∞)` and `Tr [γ₅ S_{0,y}]` on `(0, 1]`;
* `δZ₀(A) = exp (c_0^d n_0 + ∑_{Z ∈ 𝒫_0} Ẽ₀(Z, A))` with `c_0^d = 0` (l.8157, l.8290);
* `δZ₀(A) / δZ₀(0) = exp (∑_{Z ∈ 𝒫_0} (E^d₀(Z, A) - E^d₀(Z, 0)))` (l.8291–8292), the sums over
  FBM1's polymers `𝒫_0` (`Pk`, l.7460–7461), off which `Ẽ₀` vanishes
  (`localDeterminantZero_levelZeroPolymerKernel_eq_zero_of_not_connected`);
* for every connected polymer `X`, `Ẽ₀(X, ·)` and `E^d₀(X, ·)` are analytic at `A` and bounded
  by `C_d M³ e^{-(κ+1) d_M(X)}` with FBM1's `C_d` at `b = 1` and the calibrated
  `C_w = 64 K_pol max{C^F, 116 C_P^ph M^{402 α₀}, 4 e^{2γ_w} M^{27 α₀}}` (l.8274–8277,
  l.12901–12905) for every `C_P^ph`, `γ_w ≥ 0` and every `C^F ≥ 32 a' e^{27 κ_w}` (l.8284–8287;
  FBM1's formula for `C^F`, eq:constants-fermion-calibration l.20974–20982, at this `a'` is one:
  `mul_exp_le_fermionCalibrationConstant`);
* FBM1's polymer-propagator bound (eq:polymer-propagator-bound l.7531–7534, at `κ' = κ_w`) with
  one rate `γd > 0` and one constant `a' ≥ 0` for all `κ`, `κ_w`: for `0 ≤ γ_w ≤ γd`,
  `∑_j |S_{0,y}(X, A)(v, (v', j))| ≤ 32 a' e^{27 κ_w} (1 + |y|)⁻¹ e^{-γ_w d(c, c') - κ_w d_M(X)}`
  for every row `v` and chamber point `v' = (c', g')` (the rows of the spinor block, whose
  maximum is `|·|_c`); `C_w ≥ C^F ≥ 32 a' e^{27 κ_w}`, so `C_w` witnesses FBM1's component bound
  of the propagators (l.8241–8256) at `κ_w ≥ κ + 2` (FBM1's `κ_w = κ + κ₀ + 3`, l.8242);
* locality (l.8283): `Ẽ₀(Z, ·)` and `E^d₀(Z, ·)` depend only on the links based in the cubes of
  `Z` (`localDeterminantZero_levelZero_gauge_of_near` at `λ = 0`, `cubeIndex_eq_of_block_eq`);
* `E^d₀` is even, `conj E^d₀(Z, B̄) = E^d₀(Z, B)`, gauge invariant and covariant under the lattice
  step group `blockSymm s r t` (l.8294–8296), at every connection `B`.
NOT the source statement: the boundary is periodic (Divergences DEF-W111-CHAR), the threshold
`M ≥ M₀ e^{27 κ_w}` has the `κ`-dependence of FBM1's fermion threshold `108 π C_V a' e^{27 κ'}`
of `M_F` (eq:constants-M l.20907–20918) but its constant `M₀` is the carrier's (not yet compared
with `108 π C_V a'`, Divergences DEF-W111-SCALE), `γd`, `a'` are the carrier's rate and constant of
eq:polymer-propagator-bound — FBM1's `γ`, `a'` (l.7152–7153) are built from proof-internal
constants and have no printed value (Divergences 'carrier FBM1 Prop 6.1 conjuncts').
Proof: `exists_chargeCeiling_levelZero_localDeterminantZero` (absolute convergence, first identity
at `det γ₅ = 1`),
`exists_chargeCeiling_levelZero_det_div_eq_exp_sum_symmetrizedTerm` (second identity),
`exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level` (bounds, analyticity),
`symmetrizedTerm_neg`, `conj_symmetrizedTerm_star`,
`symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near` (all links) and
`symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm_fromBlocks`
(`cubeNeighbours_smul`). -/
theorem exists_chargeCeiling_localDeterminantExpansion_levelZero (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * κw) ≤ CF →
      ∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * κw) ≤ (sc : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      let Et : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
        localDeterminantZero (chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B))
          (1 ⊗ₖ fromBlocks 0 1 1 0)
          (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
            (L : ℝ)⁻¹ sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)
            (fun k ↦ cubeNeighbours k) Z)
      let δZ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)).det
      let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
      (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
          ((chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e A) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) *
          levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
            (L : ℝ)⁻¹ sc (expLinkC e A) (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)
            (fun k ↦ cubeNeighbours k) Z y).trace) (Set.Ioi 1) ∧
        IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
            ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
            ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
              (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) *
          levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
            (L : ℝ)⁻¹ sc (expLinkC e A) (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)
            (fun k ↦ cubeNeighbours k) Z y).trace) MeasureTheory.volume 0 1) ∧
      δZ A = Complex.exp (∑ Z ∈ Pk, Et Z A) ∧
      δZ A / δZ 0 =
        Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) A - symmetrizedTerm (Et Z) 0)) ∧
      (∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖Et X A‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        ‖symmetrizedTerm (Et X) A‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        AnalyticAt ℂ (Et X) A ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) A ∧
        (γw ≤ γd → ∀ (y : ℝ)
          (v : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)),
          ∑ j : Fin 2 ⊕ Fin 2, ‖levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)
              (fun k ↦ cubeNeighbours k) X y v (v', j)‖ ≤
            32 * a' * Real.exp (27 * κw) * (1 + |y|)⁻¹ *
            Real.exp (-(γw * ZMod.torusSupDist v.1.1 v'.1) -
              κw * AbelianGauge.Polymer.size K X))) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (B B' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ x μ, cubeIndex sc K x ∈ Z → B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ))) →
        Et Z B' = Et Z B ∧ symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z) (-B) = symmetrizedTerm (Et Z) B ∧
          starRingEnd ℂ (symmetrizedTerm (Et Z) (star B)) = symmetrizedTerm (Et Z) B) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
        (B B' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ l, B' l = B l - ((lam ((linkEquiv.symm l).1 +
          torusCast (L ^ 0 * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
            lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
        symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
      ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
        (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z)
          (pullback ((blockSymm sc r t).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).toFun
            ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).dirs
            ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 B) =
          symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) B := by
  have hγ : ∀ μ, (fromBlocks (pauli μ) 0 0 (-pauli μ)).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  have hγγ := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hs : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero
  have hΓΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks 0 1 1 0 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  have hanti : ∀ μ, (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (pauli μ) 0 0 (-pauli μ) * fromBlocks 0 1 1 0 =
        -fromBlocks (pauli μ) 0 0 (-pauli μ) := fun μ ↦ by
    simp [fromBlocks_multiply, fromBlocks_neg]
  have hdet : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).det = 1 := by
    have h := congrArg det (show (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        fromBlocks 1 0 1 1 = fromBlocks 1 1 1 0 by simp [fromBlocks_multiply])
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_one₁₁, zero_sub, Matrix.mul_one,
      det_neg] at h
    simpa using h
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hLi : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨V, V', W, W', hV, hγV, -, hW, hγW, -⟩ := exists_chargeConjugation_fromBlocks_pauli
  obtain ⟨G₁, hG₁, _α₁, -, CC₁, hCC₁, ē₁, hē₁, H₁⟩ :=
    exists_chargeCeiling_levelZero_localDeterminantZero (n := 2) _ ![6, 6 * √2, 6 * √2, 6] ρ
      (by norm_num) hγ hγγ hρ standardWeights_pos L hL hLi hε
  obtain ⟨G₂, hG₂, CC₂, hCC₂, ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_levelZero_det_div_eq_exp_sum_symmetrizedTerm (n := 2) _
      ![6, 6 * √2, 6 * √2, 6] ρ (by norm_num) hγ hγγ hρ standardWeights_pos L hL hLi hε hV hγV hW
      hγW
  obtain ⟨γd₃, hγd₃, a'₃, ha'₃, M₃, H₃⟩ :=
    exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level _ ρ
    hs hγ hγγ hρ hρ1 L hL hL1 hε
  refine ⟨γd₃, hγd₃, a'₃, ha'₃, max (2 ^ (2 + 3) * CC₁ * G₁) (max (2 ^ (2 + 3) * CC₂ * G₂) M₃),
    fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₃, hē₃, H₃⟩ := H₃ κ hκ κw hκw
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃),
    fun CF CPph γw hγw hCF N' _ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ A hA ↦
      ?_⟩
  intro Et δZ Pk
  have hEt : ∀ Z : Finset (Fin 3 → ZMod K),
      ¬ ((cubeWallGraph (Fin 3) (ZMod K)).induce (Z : Set (Fin 3 → ZMod K))).Connected →
        ∀ B, Et Z B = 0 := fun Z hZ B ↦
    localDeterminantZero_levelZeroPolymerKernel_eq_zero_of_not_connected _ _ ρ
      isTorusBlocks_levelZero _ _ _ hNK
      ((Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 4)).trans_lt hsc).le _ _ hZ _ _
  have hsum : ∀ g : Finset (Fin 3 → ZMod K) → ℂ, (∀ Z : Finset (Fin 3 → ZMod K),
      ¬ ((cubeWallGraph (Fin 3) (ZMod K)).induce (Z : Set (Fin 3 → ZMod K))).Connected →
        g Z = 0) → ∑ Z ∈ Pk, g Z = ∑ Z, g Z := fun g hg ↦
    sum_filter_of_ne fun Z _ h ↦ by_contra fun hZ ↦ h (hg Z hZ)
  have hsym : ∀ Z : Finset (Fin 3 → ZMod K),
      ¬ ((cubeWallGraph (Fin 3) (ZMod K)).induce (Z : Set (Fin 3 → ZMod K))).Connected →
        ∀ B, symmetrizedTerm (Et Z) B = 0 := fun Z hZ B ↦ by
    simp only [symmetrizedTerm, fourTermMean, hEt Z hZ, map_zero, add_zero, zero_div]
  have hnear : ∀ Z : Finset (Fin 3 → ZMod K), ∀ k, cubeNeighbours k ⊆ Z → ∀ x μ,
      (∃ x', torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x') =
        torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
      linkEquiv (x, μ) ∈ linkEquiv '' {xμ : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × Fin 3 |
        cubeIndex sc K xμ.1 ∈ Z} := fun Z k hk x μ ⟨x', hb, hx'⟩ ↦ ⟨(x, μ),
      hk (by rw [← cubeIndex_eq_of_block_eq hdvd isTorusBlocks_levelZero hb]; exact hx'), rfl⟩
  have hM' := le_of_mul_exp_le (by linarith only [hκ, hκw]) (Nat.cast_nonneg _) hM
  have hM₁ := (le_max_left _ _).trans hM'
  have hM₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM'
  have hM₃ := mul_exp_le_of_max_mul_exp_le_right (mul_exp_le_of_max_mul_exp_le_right hM)
  have he₁ := he₀.trans (min_le_left _ _)
  have he₂ := he₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ := he₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hD₁ := (H₁ N' _ hΓ hΓΓ hanti m hm0 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K)
      (fun k ↦ cubeNeighbours k) 27 (fun k ↦ by simpa using card_cubeNeighbours_le k) 1 le_rfl
      (by rwa [one_pow, mul_one]) e he he₁ A hA).1
  refine ⟨hD₁.2.2.1, by
      rw [hsum (fun Z ↦ Et Z A) fun Z hZ ↦ hEt Z hZ A]; exact (hD₁.1 hs hdet).symm,
    by rw [hsum (fun Z ↦ symmetrizedTerm (Et Z) A - symmetrizedTerm (Et Z) 0)
          fun Z hZ ↦ by rw [hsym Z hZ A, hsym Z hZ 0, sub_zero]]
       exact H₂ N' _ hΓ hΓΓ hanti hs hdet m hm0 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K)
        (fun k ↦ cubeNeighbours k) 27 (fun k ↦ by simpa using card_cubeNeighbours_le k) hM₂ e he
        he₂ A hA,
    fun X hX ↦ (H₃ CF CPph γw hγw hCF).1 N' _ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3
      hsc
      hM₃ e he he₃ A hA X hX,
    fun Z B B' hB ↦ ⟨localDeterminantZero_levelZero_gauge_of_near _ _ ρ _ _ _ hNK hdvd hodd hN3
      hsc isTorusBlocks_levelZero hL (torusCast_torusLift _)
      (fun x x' h ↦ blockIndex_torusLift_eq_of_levelZero h)
      (fun z x h ↦ levelZero_torusCast_eq_of_blockIndex_eq h) e (fun k ↦ cubeNeighbours k) Z _
      (hnear Z) (fun _ ↦ 0) (fun l hl ↦ by obtain ⟨⟨x, μ⟩, hx, rfl⟩ := hl; rw [hB x μ hx]; simp),
      symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near _ _ ρ _ _ _ hNK hdvd hodd hN3
        hsc isTorusBlocks_levelZero hL (torusCast_torusLift _)
        (fun x x' h ↦ blockIndex_torusLift_eq_of_levelZero h)
        (fun z x h ↦ levelZero_torusCast_eq_of_blockIndex_eq h) e (fun k ↦ cubeNeighbours k) Z _
        (hnear Z) (fun _ ↦ 0) (fun l hl ↦ by obtain ⟨⟨x, μ⟩, hx, rfl⟩ := hl; rw [hB x μ hx]; simp)⟩,
    fun Z B ↦ ⟨symmetrizedTerm_neg _ B, conj_symmetrizedTerm_star _ B⟩,
    fun Z lam B B' hB ↦ symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near _ _ ρ _ _ _
      hNK hdvd hodd hN3 hsc isTorusBlocks_levelZero hL (torusCast_torusLift _)
      (fun x x' h ↦ blockIndex_torusLift_eq_of_levelZero h)
      (fun z x h ↦ levelZero_torusCast_eq_of_blockIndex_eq h) e (fun k ↦ cubeNeighbours k) Z
      Set.univ (fun _ _ _ _ _ ↦ Set.mem_univ _) lam (fun l _ ↦ hB l),
    fun r t Z B ↦ ?_⟩
  exact symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm_fromBlocks
    pauli_mul_add_pauli_mul _ ρ hL hNK hdvd hodd hN3 _ _ e r t _
    (MulAction.toPerm (blockSymm 1 r t)) (fun c ↦ cubeNeighbours_smul _ c) Z B

/-- **Input of `exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level`, hence of the
corrected finals**: the reduction of FBM1 Proposition 6.1 at every level `k ≥ 0`, assembled, with
one tuple
(periodic boundary, carrier threshold — NOT the source statement; QED3.tex 31a47c5
`prop:local-determinant-expansion` l.8280–8296): there are one rate `γd > 0` and one constant
`a' ≥ 0` (FBM1's polymer-propagator bound, eq:polymer-propagator-bound l.7531–7534) such that for
every `κ ≥ 0` and `κ_w ≥ κ + 2` one charge ceiling `ē₀ > 0` and the threshold `M₀ e^{27 κ_w}`
(one constant `M₀` fixed before `κ`) serve the
level-zero conjuncts of
`exists_chargeCeiling_localDeterminantExpansion_levelZero` (`M = sc`) and the conjuncts at every
depth `k₀ ≥ 1` of `exists_chargeCeiling_localDeterminantExpansion_pos_level` (`M = sc / L^{k₀}`,
running `b_{k₀}`), at FBM1's data, coefficients and calibrated `C_w` for every `C_P^ph`,
`γ_w ≥ 0` and every `C^F ≥ 32 a' e^{27 κ_w}` (`a'` the larger of the two levels' constants).
NOT the source statement for the reasons listed there (Divergences DEF-W111-CHAR,
DEF-W111-SCALE, 'carrier FBM1 Prop 6.1 conjuncts'). -/
theorem exists_chargeCeiling_localDeterminantExpansion_forall_level (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * κw) ≤ CF →
      (∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
        3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * κw) ≤ (sc : ℝ) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ →
        ∀ A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
        IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
          (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
          localDeterminantZero (chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B))
            (1 ⊗ₖ fromBlocks 0 1 1 0)
            (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)
              (fun k ↦ cubeNeighbours k) Z)
        let δZ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
          (chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)).det
        let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
        (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
            ((chamberDiracC (torusCast (L ^ 0 * (L * N')))
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (expLinkC e A) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) *
            levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)
              (fun k ↦ cubeNeighbours k) Z y).trace) (Set.Ioi 1) ∧
          IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
              ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
              ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
                (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) *
            levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)
              (fun k ↦ cubeNeighbours k) Z y).trace) MeasureTheory.volume 0 1) ∧
        δZ A = Complex.exp (∑ Z ∈ Pk, Et Z A) ∧
        δZ A / δZ 0 =
          Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) A - symmetrizedTerm (Et Z) 0)) ∧
        (∀ X : Finset (Fin 3 → ZMod K),
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
          ‖Et X A‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          ‖symmetrizedTerm (Et X) A‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          AnalyticAt ℂ (Et X) A ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) A ∧
          (γw ≤ γd → ∀ (y : ℝ)
            (v : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)),
            ∑ j : Fin 2 ⊕ Fin 2, ‖levelZeroPolymerKernel
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
                (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
                (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
                (L : ℝ)⁻¹ sc (expLinkC e A)
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)
                (fun k ↦ cubeNeighbours k) X y v (v', j)‖ ≤
              32 * a' * Real.exp (27 * κw) * (1 + |y|)⁻¹ *
              Real.exp (-(γw * ZMod.torusSupDist v.1.1 v'.1) -
                κw * AbelianGauge.Polymer.size K X))) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ x μ, cubeIndex sc K x ∈ Z → B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ))) →
          Et Z B' = Et Z B ∧ symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z) (-B) = symmetrizedTerm (Et Z) B ∧
            starRingEnd ℂ (symmetrizedTerm (Et Z) (star B)) = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ l, B' l = B l - ((lam ((linkEquiv.symm l).1 +
            torusCast (L ^ 0 * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
              lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
          symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z)
            (pullback ((blockSymm sc r t).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 B) =
            symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) B) ∧
      (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
        Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
        4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * κw) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ →
        ∀ A : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
        IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
          (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
          localDeterminantC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) Z B
        let δZ : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
          coarseDetC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
              Fin 4 → ℝ) i) (torusCoarse (L ^ k₀) (L * N')) (fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ ((L ^ k₀ : ℕ) : ℝ)⁻¹ e L k₀ torusLift B
        let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
        (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn
          (localDeterminantIntegrandC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
            (fun k ↦ cubeNeighbours k) Z A) (Set.Ioi 0)) ∧
        IsUnit (blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e A) (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockLiftUnits (fun v : _ × SignedPerm (Fin 3) ↦ torusCoarse (L ^ k₀) (L * N') v.1)
              (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
            (blockLiftUnits (fun v : _ × SignedPerm (Fin 3) ↦ torusCoarse (L ^ k₀) (L * N') v.1)
              (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
                blockMeanUnits (torusCoarse L N') (expPhaseC e
                  (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
            (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ))).det ∧
        δZ A = Complex.exp (((4 * ((1 - ((L : ℝ) ^ 3)⁻¹) * Real.log (blockPenaltyCoeff L k₀) +
            ((L : ℝ) ^ 3)⁻¹ * Real.log (blockPenaltyCoeff L k₀ + (L : ℝ)⁻¹)) *
              ((L * N' : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) + ∑ Z ∈ Pk, Et Z A) ∧
        δZ A / δZ 0 =
          Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) A - symmetrizedTerm (Et Z) 0)) ∧
        (∀ X : Finset (Fin 3 → ZMod K),
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
          ‖Et X A‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          ‖symmetrizedTerm (Et X) A‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          AnalyticAt ℂ (Et X) A ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) A ∧
          (γw ≤ γd → ∀ (y : ℝ)
            (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (z' : Fin 3 → ZMod (L * N')),
            ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
                (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                  (Fin 2 ⊕ Fin 2) ↦ torusCoarse (L ^ k₀) (L * N') x'.1.1 = z'),
              ‖blockedPropagatorAtC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
                (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
                (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
                (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift
                (blockMeanUnits (torusCoarse L N') (expPhaseC e
                  (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
                (fun k ↦ cubeNeighbours k) X A y x x'‖ ≤
              32 * a' * Real.exp (27 * κw) *
              Real.exp (-(γw * ZMod.torusSupDist (torusCoarse (L ^ k₀) (L * N') x.1.1) z') -
                κw * AbelianGauge.Polymer.size K X))) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ x μ, cubeIndex sc K x ∈ Z → B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ))) →
          Et Z B' = Et Z B ∧ symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z) (-B) = symmetrizedTerm (Et Z) B ∧
            starRingEnd ℂ (symmetrizedTerm (Et Z) (star B)) = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ)
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ l, B' l = B l - ((lam ((linkEquiv.symm l).1 +
            torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
              lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
          symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z)
            (pullback ((blockSymm sc r t).toLatticeIsometry
                (torusCast_single (L ^ k₀ * (L * N')))).toFun
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k₀ * (L * N')))).dirs
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k₀ * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 B) =
            symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) B) := by
  obtain ⟨γ₁, hγ₁, a₁, ha₁, M₁, H₁⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_levelZero ρ hρ hρ1 L hL hL1 hε
  obtain ⟨γ₂, hγ₂, a₂, ha₂, M₂, H₂⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_pos_level ρ hρ hρ1 L hL hL1 hε
  have hAa : ∀ κw : ℝ, 32 * a₁ * Real.exp (27 * κw) ≤ 32 * max a₁ a₂ * Real.exp (27 * κw) ∧
      32 * a₂ * Real.exp (27 * κw) ≤ 32 * max a₁ a₂ * Real.exp (27 * κw) := fun κw ↦
    ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
        (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        (Real.exp_pos _).le⟩
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, max a₁ a₂, le_max_of_le_left ha₁, max M₁ M₂,
    fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ κ hκ κw hκw
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂ κ hκ κw hκw
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun CF CPph γw hγw hCF ↦
    ⟨fun N' _ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ A hA ↦ ?_,
    fun N' k₀ _ hk₀ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ A hA ↦ ?_⟩⟩
  · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := H₁ CF CPph γw hγw ((hAa κw).1.trans hCF) N' m hm0
      hm1 sc K hNK hdvd hodd hN3 hsc (mul_exp_le_of_max_mul_exp_le_left hM)
      e he (he₀.trans (min_le_left _ _))
      A hA
    intro Et δZ Pk
    exact ⟨c₁, c₂, c₃, fun X hX ↦ (c₄ X hX).imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right
      fun h ↦ h.imp_right fun W hγ y v v' ↦ (W (hγ.trans (min_le_left _ _)) y v v').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAa κw).1 (by positivity))
          (Real.exp_pos _).le), c₅, c₆, c₇, c₈⟩
  · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := H₂ CF CPph γw hγw ((hAa κw).2.trans hCF) N' k₀
      hk₀ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (mul_exp_le_of_max_mul_exp_le_right hM) e he
      (he₀.trans (min_le_right _ _)) A hA
    intro Et δZ Pk
    exact ⟨c₁, c₂, c₃, c₄, fun X hX ↦ (c₅ X hX).imp_right fun h ↦ h.imp_right fun h ↦
      h.imp_right fun h ↦ h.imp_right fun W hγ y x z' ↦
        (W (hγ.trans (min_le_right _ _)) y x z').trans
          (mul_le_mul_of_nonneg_right (hAa κw).2 (Real.exp_pos _).le), c₆, c₇, c₈, c₉⟩

end AllLevels

end AffineSignedPerm
