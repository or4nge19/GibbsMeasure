/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ConnectionMap
public import GibbsMeasure.Model.ChamberDirac.Isometry
public import GibbsMeasure.Model.AbelianGauge.ChamberLawIsometry
public import GibbsMeasure.Model.ChamberDirac.NestedPhase
public import GibbsMeasure.Model.LatticeGauge.Abelian.NestedContourSymmetry
public import GibbsMeasure.Model.ChamberDirac.TorusChart
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.IsometryInverse

/-!
# Lattice covariance of the chamber operator at complex connections

FBM1 Proposition 6.1 states the local determinant terms covariant under the lattice step group.
This file proves the first step, the covariance of the complex chamber Dirac matrix
`𝒟(z) = M - ∑ᵢ w(x, x^{(i)}) z(x, x^{(i)})` (`chamberDiracC`) under a lattice map.

* `submatrix_chamberDiracC`, `submatrix_chamberDiracC_chamberEquiv`,
  `submatrix_chamberDiracC_chamberEquiv_eq_mul_mul`: the blocks of `𝒟(z)`, and at the chamber lift
  `(k, r) ↦ (φ k, R r)` (`chamberEquiv`) of a bijection with linear part `R` whose bond phases
  correspond, with an even spin intertwiner `S S' = 1`, `w(R r, i) = S w(r, i) S'`;
* `submatrix_prodCongr_chamberDiracC_eq_mul_mul`: the matrix form
  `𝒟_{p'}(z')(Φ ·, Φ ·) = (1 ⊗ S) 𝒟_p(z) (1 ⊗ S')`; `exists_bondHopping_intertwiner`: every
  signed permutation has an even or an odd hopping intertwiner;
* `submatrix_chamberDiracC_chamberEquiv_eq_mul_conjTranspose_mul`,
  `submatrix_prodCongr_chamberDiracC_eq_mul_conjTranspose_mul`: for an odd intertwiner
  `w(R r, i) = S w(r sᵢ, i)ᴴ S'`, `𝒟_{p'}(z')(Φ ·, Φ ·) = (1 ⊗ S) 𝒟_p(z̄⁻¹)ᴴ (1 ⊗ S')` — the
  conjugate transpose reverses the bonds and conjugates the phases (`bondPhaseC_star`), so at
  `z = e^{i q A}` the odd maps read `Ā` (the reason for the conjugate symmetrization of `E^d`);
* `submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul`: the same for the blocked operator
  `𝒟(z) + ∑ c_a Q_a(Su, P₁, P_L)`, with the involution and the means transported
  (`map_penaltyPiece`: algebra maps carry penalty pieces to penalty pieces);
* `bondPhaseC_chamberMap_of_linkEquiv`: link fields `z'`, `z` related link by link by a lattice
  isometry `φ` (`z'` reads `z` on the image link, inverted when `φ` reverses it) have the same bond
  phases at `x` and at the lifted site;
* `expLinkC_pullback_linkEquiv`, `bondPhaseC_expLinkC_pullback`: for a lattice isometry `φ`
  (`CubicalCochain.LatticeIsometry`), the link field `e^{i q φ* A}` of the pulled-back complex
  connection (the oriented cochain pullback `CubicalCochain.pullback`) has at `x` the bond phases
  of `e^{i q A}` at the lifted site;
* `submatrix_prodCongr_chamberDiracC_expLinkC_pullback`: hence
  `𝒟_{p'}(e^{i q A})(Φ ·, Φ ·) = (1 ⊗ S) 𝒟_p(e^{i q φ* A}) (1 ⊗ S')`, `Φ` the chamber lift of `φ`;
* `toLatticeIsometry`: an affine signed permutation `g : x ↦ r x + k` of `ι → R` (the block
  symmetries `LatticeGauge.blockSymm s r a` of the torus) is a lattice isometry along the unit
  steps, with linear part `r` (`signedPerm_toLatticeIsometry`);
* `nestedPhaseMap_pullback_blockSymm`: FBM1's phase map `τ_k = nestedPhaseMap` (the averaging
  phases `ψ_A = e^{i q τ_k A}`) on a torus `(ℤ/M)^{n+1}`, `L^k ∣ M`, is covariant under the
  block symmetries `g = blockSymm (L^k) r a`, `τ_k(φ_g* A)(x, r') = τ_k(A)(g x, r')` (from
  `LatticeGauge.Abelian.nestedContourSumₗ_blockSymm_smul_fieldAct`, `latticeLinkField_pullback`,
  `fieldAct_latticeLinkField_pullback` and the periodicity `nestedContourSumₗ_add_pow_smul`);
* `submatrix_blockAverageUnits`, `submatrix_blockLiftUnits`: the block maps under relabellings
  `Φ` of the sites and `g_B` of the blocks with `β ∘ Φ = g_B ∘ β`;
  `blockAverageUnits_blockLiftUnits_nestedPhaseMap_pullback_blockSymm`: FBM1's block maps
  `𝒬(A)`, `𝒬♯(A)` of `φ_g* A` are those of `A` at `(g_B ·, Φ ·)`, resp. `(Φ ·, g_B ·)`,
  `g_B = blockSymm 1 r a` on the blocks `torusCoarse (L^k) N'` (`torusCoarse_blockSymm_smul`),
  `Φ` the chamber lift of `g`;
* `chartFold_blockSymm_smul`, `chartSite_blockSymm_smul_of_lt`,
  `chartSite_chartFold_blockSymm_smul`: the fold chart — for FBM1's aligned windows (`a ∣ s`,
  `a` and `s / a` odd, `s K = N`) the chamber symmetry `h = blockSymm w r 0` of the auxiliary
  torus (`w = chartWidth a J`) commutes with the fold (`ZMod.reflectFold_sub_sub`), and
  `chartSite (g_K k) (fold (h y)) = g (chartSite k (fold y))`, `g = blockSymm s r b`,
  `g_K = blockSymm 1 r b` on the cubes;
* `chartFoldLinkField_linkEquiv_blockSymm_smul`, `chartBlockLabel_blockSymm_smul_iff`,
  `submatrix_blockPullback`: the fold carries a link field pulled back by `g` to the folded link
  field pulled back by `h`, and `h` permutes the blocks of side `L ℓ₁` of the auxiliary torus;
  `submatrix_prodCongr_chartBlockedChamberDiracC_expLinkC_pullback`: hence the local operator
  `F_y(A^W)` (`chartBlockedChamberDiracC`) of the cube `g_K k` at `e^{i q A}`, at the chamber lifts
  of `h`, is `(1 ⊗ S) F (1 ⊗ S')` for the local operator `F` of `k` at `e^{i q φ_g* A}` with the
  transported involution and means.

The walk kernel and the local determinant terms `Ẽ(Z, g* A) = Ẽ(g Z, A)` are owed (Divergences
row 455 (ii)).

Also here (homes of inputs): the translation pullback `pullback_blockSymm_one_one_linkEquiv`,
`pullbackEquiv_symm_blockSymm_one_one_linkEquiv`, `pullback_blockSymm_one_one_add`, `_const`,
`_neg_const`, `star_pullback_blockSymm_one_one_ofReal`, `pullback_blockSymm_one_one_seam_neg`;
`toLatticeIsometry_mul`, `pullbackEquiv_symm_toLatticeIsometry_of_mul_eq`;
`card_filter_eq_of_comp_equiv_of_comp`, `submatrix_blockAverageUnits_of_comp`,
`submatrix_blockLiftUnits_of_comp`.

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Matrix CubicalCochain CubicalCell
open scoped Kronecker

namespace AffineSignedPerm

/-! ### The complex chamber Dirac matrix at lifted sites -/

section Lift

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y} {s : Type*} [DecidableEq s]

/-- **The blocks of the complex chamber Dirac matrix**: the `(x, y)` block is `M δₓᵧ` minus the
hopping blocks of the bonds from `x` to `y`, with the complex bond phases. -/
theorem submatrix_chamberDiracC (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (x y : X × SignedPerm (Fin (n + 1))) :
    (chamberDiracC p γ w ρ M z).submatrix (Prod.mk x) (Prod.mk y) =
      (if x = y then (M : ℂ) • 1 else 0) - ∑ i, if chamberNeighbor p x i = y then
        bondPhaseC p z x i • bondHopping γ w ρ x.2 i else 0 := by
  ext α β
  simp only [submatrix_apply, chamberDiracC_apply, Matrix.sub_apply, Matrix.sum_apply,
    Prod.mk.injEq]
  congr 1
  · by_cases hxy : x = y
    · subst hxy
      simp [Matrix.one_apply]
    · simp [hxy]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- **The blocks of the complex chamber Dirac matrix at lifted sites**: if the bond phases of `z'`
at the lifted sites `chamberMap φ R x` are those of `z` at `x`, the `(Φ a, Φ b)` block,
`Φ = chamberEquiv φ R`, is `M δ_{ab}` minus the hopping blocks `w(R a.2, i)` of the bonds from `a`
to `b`, with the bond phases of `z`. -/
theorem submatrix_chamberDiracC_chamberEquiv (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {φ : X ≃ Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p' z' (chamberMap φ R x) i = bondPhaseC p z x i)
    (a b : X × SignedPerm (Fin (n + 1))) :
    (chamberDiracC p' γ w ρ M z').submatrix (Prod.mk (chamberEquiv φ R a))
        (Prod.mk (chamberEquiv φ R b)) =
      (if a = b then (M : ℂ) • 1 else 0) - ∑ i, if chamberNeighbor p a i = b then
        bondPhaseC p z a i • bondHopping γ w ρ (R * a.2) i else 0 := by
  rw [submatrix_chamberDiracC]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hN : chamberNeighbor p' (chamberEquiv φ R a) i = chamberEquiv φ R b ↔
      chamberNeighbor p a i = b := by
    rw [chamberEquiv_apply, chamberNeighbor_chamberMap hφ, ← chamberEquiv_apply,
      (chamberEquiv φ R).injective.eq_iff]
  simp only [hN]
  rw [chamberEquiv_apply, hz]
  rfl

variable [Fintype s]

/-- **Lifted blocks for an even intertwiner**: if `S S' = 1` and `w(R r, i) = S w(r, i) S'`, the
`(Φ a, Φ b)` block of `𝒟_{p'}(z')` is `S 𝒟_p(z)_{(a, b)} S'`. -/
theorem submatrix_chamberDiracC_chamberEquiv_eq_mul_mul {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p' z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S')
    (a b : X × SignedPerm (Fin (n + 1))) :
    (chamberDiracC p' γ w ρ M z').submatrix (Prod.mk (chamberEquiv φ R a))
        (Prod.mk (chamberEquiv φ R b)) =
      S * (chamberDiracC p γ w ρ M z).submatrix (Prod.mk a) (Prod.mk b) * S' := by
  rw [submatrix_chamberDiracC_chamberEquiv γ w ρ M hφ hz, submatrix_chamberDiracC,
    Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · split_ifs
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS]
    · rw [Matrix.mul_zero, Matrix.zero_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [hB, Matrix.mul_smul, Matrix.smul_mul]
    · rw [Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq X] [Fintype s] in
/-- Conjugating the complex link field conjugates every bond phase. -/
theorem bondPhaseC_star (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (star z) x i = star (bondPhaseC p z x i) := by
  unfold bondPhaseC
  split_ifs <;> simp

/-- **Lifted blocks for an odd intertwiner at complex link fields**: if `S S' = 1`,
`w(R r, i) = S w(r sᵢ, i)ᴴ S'` and the bond phases of `z'` at the lifted sites are those of `z`,
the `(Φ a, Φ b)` block of `𝒟_{p'}(z')` is `S (𝒟_p(z̄⁻¹)_{(b, a)})ᴴ S'`: the conjugate transpose
reverses each bond and conjugates its phase, so the link field becomes `star z⁻¹`. -/
theorem submatrix_chamberDiracC_chamberEquiv_eq_mul_conjTranspose_mul
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y}
    {R : SignedPerm (Fin (n + 1))} (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p' z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i =
      S * (bondHopping γ w ρ (r * (wallReflection i).right) i)ᴴ * S')
    (a b : X × SignedPerm (Fin (n + 1))) :
    (chamberDiracC p' γ w ρ M z').submatrix (Prod.mk (chamberEquiv φ R a))
        (Prod.mk (chamberEquiv φ R b)) =
      S * ((chamberDiracC p γ w ρ M (star z⁻¹)).submatrix (Prod.mk b) (Prod.mk a))ᴴ * S' := by
  rw [submatrix_chamberDiracC_chamberEquiv γ w ρ M hφ hz, submatrix_chamberDiracC,
    conjTranspose_sub, conjTranspose_sum, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · by_cases hab : a = b
    · rw [ite_eq_left hab, ite_eq_left hab.symm, conjTranspose_smul, conjTranspose_one,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS, Complex.star_def,
        Complex.conj_ofReal]
    · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab), conjTranspose_zero, Matrix.mul_zero,
        Matrix.zero_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : chamberNeighbor p a i = b
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (chamberNeighbor_chamberNeighbor p a i),
        conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, bondPhaseC_chamberNeighbor,
        bondPhaseC_star, bondPhaseC_inv, chamberNeighbor_snd, ← hB]
      simp
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (by rw [← h', chamberNeighbor_chamberNeighbor])),
        conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- **The hopping intertwiners of a signed permutation** (the hypothesis `hB` of the lifted-block
lemmas): for a Hermitian Clifford family and every `R` there are `S S' = 1` with either
`w(R r, i) = S w(r, i) S'` for all `r, i` (an even intertwiner) or
`w(R r, i) = S w(r sᵢ, i)ᴴ S'` (an odd one), from the spin intertwiner `S γ_v S' = ε γ_{R v}`
(`exists_spinIntertwiner`, `ε = 1` resp. `ε = -1`). -/
theorem exists_bondHopping_intertwiner {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (R : SignedPerm (Fin (n + 1))) :
    ∃ S S' : Matrix s s ℂ, S * S' = 1 ∧
      ((∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S') ∨
        ∀ r i, bondHopping γ w ρ (R * r) i =
          S * (bondHopping γ w ρ (r * (wallReflection i).right) i)ᴴ * S') := by
  obtain ⟨S, S', hSS', ε, hε⟩ := exists_spinIntertwiner hγγ R
  have hSB : ∀ r i, S * bondHopping γ w ρ r i * S' = ((w i / 2 : ℝ) : ℂ) •
      ((ρ : ℂ) • 1 - ((ε : ℤ) : ℂ) • spinMatrix γ (bondDirection (R * r) i)) := fun r i ↦ by
    rw [bondHopping_eq_spinMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS', hε,
      bondDirection_mul]
  refine ⟨S, S', hSS', ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine Or.inl fun r i ↦ ?_
    rw [hSB, bondHopping_eq_spinMatrix]
    simp
  · refine Or.inr fun r i ↦ ?_
    rw [conjTranspose_bondHopping_self hγ, hSB, bondHopping_eq_spinMatrix,
      bondDirection_mul R r i, bondDirection_mul R (r * (wallReflection i).right) i,
      bondDirection_mul_wallReflection_right r i, smul_neg, spinMatrix_neg]
    simp

variable [Fintype X]

/-- **Covariance of the complex chamber Dirac matrix under a lattice map with an even spin
intertwiner**: with `Φ = chamberEquiv φ R` on the chamber sites,
`𝒟_{p'}(z')(Φ ·, Φ ·) = (1 ⊗ S) 𝒟_p(z) (1 ⊗ S')`. -/
theorem submatrix_prodCongr_chamberDiracC_eq_mul_mul {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p' z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S') :
    (chamberDiracC p' γ w ρ M z').submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        chamberDiracC p γ w ρ M z *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  ext a b
  rw [one_kronecker_mul_mul_one_kronecker_apply,
    ← submatrix_chamberDiracC_chamberEquiv_eq_mul_mul M hφ hz hS hB]
  rfl

/-- **Covariance of the complex chamber Dirac matrix under a lattice map with an odd spin
intertwiner**: with `Φ = chamberEquiv φ R`, `𝒟_{p'}(z')(Φ ·, Φ ·) = (1 ⊗ S) 𝒟_p(z̄⁻¹)ᴴ (1 ⊗ S')`.
At `z = e^{i q A}`, `z̄⁻¹ = e^{i q Ā}` (`expLinkC_star`). -/
theorem submatrix_prodCongr_chamberDiracC_eq_mul_conjTranspose_mul
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y}
    {R : SignedPerm (Fin (n + 1))} (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p' z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i =
      S * (bondHopping γ w ρ (r * (wallReflection i).right) i)ᴴ * S') :
    (chamberDiracC p' γ w ρ M z').submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        (chamberDiracC p γ w ρ M (star z⁻¹))ᴴ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  ext a b
  rw [one_kronecker_mul_mul_one_kronecker_apply, ← conjTranspose_submatrix,
    ← submatrix_chamberDiracC_chamberEquiv_eq_mul_conjTranspose_mul M hφ hz hS hB]
  rfl

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq Y] [DecidableEq s] in
/-- **Algebra maps carry penalty pieces to penalty pieces**: `f Q_a(S, P₁, P_L) =
Q_a(f S, f P₁, f P_L)` (the pieces are polynomials in the involution and the means). -/
theorem map_penaltyPiece {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) (S P₁ P_L : Matrix ι ι ℂ) (a : Bool × Bool) :
    f (penaltyPiece S P₁ P_L a) = penaltyPiece (f S) (f P₁) (f P_L) a := by
  unfold penaltyPiece
  split_ifs <;> simp [map_mul, map_smul, map_add, map_one, map_sub]

variable [Fintype Y]

/-- **Covariance of the blocked operator at complex connections**: with `Φ`, `S`, `S'` as in
`submatrix_prodCongr_chamberDiracC_eq_mul_mul`, `K = 1 ⊗ S`, `K' = 1 ⊗ S'`, the blocked operator
`F = 𝒟(z) + ∑ c_a Q_a(Su, P₁, P_L)` of `z'` at the lifted sites is `K F K'` for the blocked
operator of `z` with the transported involution and means `K' X(Φ ·, Φ ·) K`. -/
theorem submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p' z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S')
    (Su P₁ P_L :
      Matrix ((Y × SignedPerm (Fin (n + 1))) × s) ((Y × SignedPerm (Fin (n + 1))) × s) ℂ)
    (c : Bool × Bool → ℂ) :
    (blockedChamberDiracC γ w ρ p' M z' Su P₁ P_L c).submatrix
        ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        blockedChamberDiracC γ w ρ p M z
          (((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
            Su.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
              ((chamberEquiv φ R).prodCongr (Equiv.refl s)) *
            ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S))
          (((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
            P₁.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
              ((chamberEquiv φ R).prodCongr (Equiv.refl s)) *
            ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S))
          (((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
            P_L.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
              ((chamberEquiv φ R).prodCongr (Equiv.refl s)) *
            ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S))
          c *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  generalize he : (chamberEquiv φ R).prodCongr (Equiv.refl s) = e
  generalize hK : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
    S) = K
  generalize hK' : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
    S') = K'
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hKK : K * K' = 1 := by
    rw [← hK, ← hK', ← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  have hKK' : K' * K = 1 := by
    rw [← hK, ← hK', ← mul_kronecker_mul, Matrix.one_mul, hS', one_kronecker_one]
  have hconj : ∀ A : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ, K * (K' * A * K) * K' = A := fun A ↦ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hKK, Matrix.one_mul, Matrix.mul_assoc, hKK,
      Matrix.mul_one]
  have hsub : ∀ a, (penaltyPiece Su P₁ P_L a).submatrix e e =
      penaltyPiece (Su.submatrix e e) (P₁.submatrix e e) (P_L.submatrix e e) a := fun a ↦ by
    exact map_penaltyPiece (reindexAlgEquiv ℂ ℂ e.symm).toAlgHom Su P₁ P_L a
  have hmat := submatrix_prodCongr_chamberDiracC_eq_mul_mul (s := s) M hφ hz hS hB
  rw [he, hK, hK'] at hmat
  rw [blockedChamberDiracC, blockedChamberDiracC,
    show ∀ A B : Matrix ((Y × SignedPerm (Fin (n + 1))) × s) ((Y × SignedPerm (Fin (n + 1))) × s) ℂ,
      (A + B).submatrix e e = A.submatrix e e + B.submatrix e e from fun _ _ ↦ rfl,
    hmat, Matrix.mul_add, Matrix.add_mul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  ext i j
  simp only [submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← penaltyPiece_conj_of_mul_eq_one hKK hKK', hconj,
    hconj, hconj, ← hsub]
  rfl

end Lift

/-! ### The pulled-back complex connection -/

section Pullback

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1))) (q : ℝ)

/-- **The link field of the pulled-back connection** on the link `k → k + e ν` is the link field
of `A` on the image link, inverted when `φ` reverses `ν`. -/
theorem expLinkC_pullback_linkEquiv (A : CubicalCell Y (Fin (n + 1)) 1 → ℂ) (k : X)
    (ν : Fin (n + 1)) :
    expLinkC q (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) 1 A)
        (linkEquiv (k, ν)) =
      expLinkC q A (linkEquiv (φ.toFun k -
        (if φ.sign ν = -1 then p' (Pi.single (φ.dirs ν) 1) else 0), φ.dirs ν)) ^
          ((φ.sign ν : ℤˣ) : ℤ) := by
  have ho : orientation (R := ℂ) φ.dirs φ.sign
      ((linkEquiv (k, ν)).dirs : Finset (Fin (n + 1))) = ((φ.sign ν : ℤ) : ℂ) := by
    simp [orientation]
  rw [expLinkC, expLinkC, φ.pullback_eq, φ.cellMap_linkEquiv, ho]
  rcases Int.units_eq_one_or (φ.sign ν) with h | h <;> rw [h]
  · simp
  · simp [mul_neg, Complex.exp_neg]

/-- **The bond phases of link fields related by a lattice isometry**: if the link field `z'` on
`X` reads, on every link `k → k + e ν`, the link field `z` on the image link (inverted when `φ`
reverses `ν`), then the bond phases of `z` at the lifted chamber site `chamberMap φ R x`, `R` the
linear part of `φ`, are those of `z'` at `x`. -/
theorem bondPhaseC_chamberMap_of_linkEquiv {z : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    {z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ k ν, z' (linkEquiv (k, ν)) = z (linkEquiv (φ.toFun k -
      (if φ.sign ν = -1 then p' (Pi.single (φ.dirs ν) 1) else 0), φ.dirs ν)) ^
        ((φ.sign ν : ℤˣ) : ℤ))
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p' z (chamberMap φ.toFun φ.signedPerm x) i = bondPhaseC p z' x i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    obtain ⟨k, r⟩ := x
    set ν := r.right 0 with hν
    have hR : (φ.signedPerm * r).right 0 = φ.dirs ν := rfl
    have hL : (φ.signedPerm * r).left (φ.dirs ν) = φ.sign ν * r.left ν := by
      rw [SignedPerm.mul_left_apply]
      change φ.sign (φ.dirs.symm (φ.dirs ν)) * r.left (φ.dirs⁻¹ (φ.dirs ν)) = _
      rw [Equiv.symm_apply_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hsub := φ.toFun_sub_single k ν
    rw [bondPhaseC, bondPhaseC, ite_eq_left rfl, ite_eq_left rfl]
    change (if (φ.signedPerm * r).left ((φ.signedPerm * r).right 0) = 1 then
        z (linkEquiv (φ.toFun k, (φ.signedPerm * r).right 0)) else
        (z (linkEquiv (φ.toFun k - p' (Pi.single ((φ.signedPerm * r).right 0) 1),
          (φ.signedPerm * r).right 0)))⁻¹) = _
    rw [hR, hL]
    simp only [← hν]
    have hone' : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or (φ.sign ν) with hs | hs <;>
      rcases Int.units_eq_one_or (r.left ν) with hε | hε
    · rw [ite_eq_left (by rw [hs, hε]; rfl), ite_eq_left hε, hz, hs]
      simp [hone']
    · rw [ite_eq_right (by rw [hs, hε]; decide),
        ite_eq_right (by rw [hε]; decide), hz, hs, hsub, hs]
      simp [hone']
    · rw [ite_eq_right (by rw [hs, hε]; decide), ite_eq_left hε, hz, hs]
      simp
    · rw [ite_eq_left (by rw [hs, hε]; rfl),
        ite_eq_right (by rw [hε]; decide), hz, hs, hsub, hs]
      simp
  · simp [bondPhaseC, hi]

/-- **The bond phases of the pulled-back complex connection** are those of the connection at the
lifted chamber sites: `e^{i q A}` at `chamberMap φ R x`, `R` the linear part of `φ`, against
`e^{i q φ* A}` at `x` (`bondPhaseC_chamberMap_of_linkEquiv`). -/
theorem bondPhaseC_expLinkC_pullback (A : CubicalCell Y (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p' (expLinkC q A) (chamberMap φ.toFun φ.signedPerm x) i =
      bondPhaseC p (expLinkC q (pullback φ.toFun φ.dirs φ.sign
        (fun μ ↦ p' (Pi.single μ 1)) 1 A)) x i :=
  bondPhaseC_chamberMap_of_linkEquiv φ (expLinkC_pullback_linkEquiv φ q A) x i

variable [DecidableEq X] [DecidableEq Y] [Fintype X] {s : Type*} [Fintype s] [DecidableEq s]

/-- **Covariance of the complex chamber Dirac matrix under a lattice isometry**: for an even spin
intertwiner `S S' = 1`, `w(R r, i) = S w(r, i) S'` of the linear part `R` of `φ`, and `Φ` the
chamber lift of `φ`, `𝒟_{p'}(e^{i q A})(Φ ·, Φ ·) = (1 ⊗ S) 𝒟_p(e^{i q φ* A}) (1 ⊗ S')`. -/
theorem submatrix_prodCongr_chamberDiracC_expLinkC_pullback {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (φ.signedPerm * r) i = S * bondHopping γ w ρ r i * S')
    (A : CubicalCell Y (Fin (n + 1)) 1 → ℂ) :
    (chamberDiracC p' γ w ρ M (expLinkC q A)).submatrix
        ((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s))
        ((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        chamberDiracC p γ w ρ M
          (expLinkC q (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) 1 A)) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') :=
  submatrix_prodCongr_chamberDiracC_eq_mul_mul M φ.toFun_add
    (fun x i ↦ bondPhaseC_expLinkC_pullback φ q A x i) hS hB

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y] [Fintype X] in
/-- `z̄⁻¹` for the link field `z = e^{i q A}` is the link field of `Ā`. -/
theorem star_inv_expLinkC {E : Type*} (A : E → ℂ) :
    star (expLinkC q A)⁻¹ = expLinkC q (star A) := by
  rw [expLinkC_star]
  funext l
  simp

/-- **Covariance of the complex chamber Dirac matrix under a lattice isometry with an odd spin
intertwiner** `w(R r, i) = S w(r sᵢ, i)ᴴ S'`:
`𝒟_{p'}(e^{i q A})(Φ ·, Φ ·) = (1 ⊗ S) 𝒟_p(e^{i q (φ* A)‾})ᴴ (1 ⊗ S')`. -/
theorem submatrix_prodCongr_chamberDiracC_expLinkC_pullback_conjTranspose
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (φ.signedPerm * r) i =
      S * (bondHopping γ w ρ (r * (wallReflection i).right) i)ᴴ * S')
    (A : CubicalCell Y (Fin (n + 1)) 1 → ℂ) :
    (chamberDiracC p' γ w ρ M (expLinkC q A)).submatrix
        ((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s))
        ((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        (chamberDiracC p γ w ρ M
          (expLinkC q (star (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) 1 A))))ᴴ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  rw [← star_inv_expLinkC]
  exact submatrix_prodCongr_chamberDiracC_eq_mul_conjTranspose_mul M φ.toFun_add
    (fun x i ↦ bondPhaseC_expLinkC_pullback φ q A x i) hS hB

end Pullback

/-! ### Affine signed permutations as lattice isometries -/

section Affine

variable {ι R : Type*} [DecidableEq ι] [Ring R]

/-- **The lattice isometry of an affine signed permutation** `g : x ↦ r x + k` of `ι → R` (`R = ℤ`,
or `R = ZMod N` for the torus) along the unit steps `e i = Pi.single i 1`: directions `r.right`,
signs `s i = r.left (r.right i)` (`smul_add_single`). The block symmetries
`LatticeGauge.blockSymm s r a` are the instances of FBM1's lattice step group. -/
def toLatticeIsometry (g : AffineSignedPerm ι) {e : ι → ι → R} (he : ∀ i, e i = Pi.single i 1) :
    LatticeIsometry e e where
  toEquiv := MulAction.toPerm g
  dirs := g.right.right
  sign i := g.right.left (g.right.right i)
  map_add_step x i := by
    simp only [he]
    exact smul_add_single g x i

theorem toLatticeIsometry_toFun (g : AffineSignedPerm ι) {e : ι → ι → R}
    (he : ∀ i, e i = Pi.single i 1) (x : ι → R) : (g.toLatticeIsometry he).toFun x = g • x :=
  rfl

/-- **The linear part of the lattice isometry of `g`** is the signed permutation of `g`. -/
theorem signedPerm_toLatticeIsometry {n : ℕ} {R : Type*} [Ring R]
    (g : AffineSignedPerm (Fin (n + 1)))
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → R)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) :
    (g.toLatticeIsometry (e := fun μ ↦ p (Pi.single μ 1)) hp).signedPerm = g.right := by
  refine SemidirectProduct.ext (funext fun j ↦ ?_) rfl
  change g.right.left (g.right.right (g.right.right.symm j)) = g.right.left j
  rw [Equiv.apply_symm_apply]

end Affine

/-! ### FBM1's phase map under the block symmetries -/

section NestedPhaseCovariance

open LatticeGauge LatticeGauge.Abelian ZMod

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p (Pi.single μ 1)))

/-- **The lattice link field of the pulled-back connection** on `⟨x, ν⟩` is `s_ν` times the link
field on the image link `linkMap φ ⟨x, ν⟩`. -/
theorem latticeLinkField_pullback (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (l : LatticeLink X (Fin (n + 1))) :
    latticeLinkField (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p (Pi.single μ 1)) 1 A) l =
      ((φ.sign l.dir : ℤ) : ℂ) * latticeLinkField A
        (linkMap (fun μ ↦ p (Pi.single μ 1)) φ.toEquiv φ.dirs φ.sign l) := by
  have ho : orientation (R := ℂ) φ.dirs φ.sign
      ((linkEquiv (l.site, l.dir)).dirs : Finset (Fin (n + 1))) = ((φ.sign l.dir : ℤ) : ℂ) := by
    simp [orientation]
  simp only [latticeLinkField]
  rw [φ.pullback_eq, φ.cellMap_linkEquiv, ho, linkMap_apply, edgeLink]
  rcases Int.units_eq_one_or (φ.sign l.dir) with h | h
  · simp [h]
  · simp [h]

/-- **The moved field of the pulled-back connection is the connection**: for a real-linear `f`,
`fieldAct φ (f ∘ φ* A) = f ∘ A` on the lattice links. -/
theorem fieldAct_latticeLinkField_pullback (f : ℂ →ₗ[ℝ] ℝ)
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    fieldAct (fun μ ↦ p (Pi.single μ 1)) φ.toEquiv φ.dirs φ.sign (fun l ↦
        f (latticeLinkField (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p (Pi.single μ 1)) 1 A) l)) =
      fun l ↦ f (latticeLinkField A l) := by
  funext l
  simp only [fieldAct]
  rw [latticeLinkField_pullback, Equiv.apply_symm_apply, dir_linkMap_symm]
  rcases Int.units_eq_one_or (φ.sign (φ.dirs.symm l.dir)) with h | h
  · simp [h]
  · simp [h]

/-- **FBM1's phase map is covariant under the block symmetries** (Proposition 6.1, the phases):
for odd `L`, `g = blockSymm (L^k) r a` acting on a torus `(ℤ/M)^{n+1}` with `L^k ∣ M` and its
lattice isometry `φ_g`, `τ_k(φ_g* A)(x, r') = τ_k(A)(g x, r')`. -/
theorem nestedPhaseMap_pullback_blockSymm {L k M : ℕ} [NeZero M] (hL : Odd L) (hM : L ^ k ∣ M)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    (A : CubicalCell (Fin (n + 1) → ZMod M) (Fin (n + 1)) 1 → ℂ)
    (v : (Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap (torusCast M) L k torusLift
        (pullback ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single M)).toFun
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single M)).dirs
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single M)).sign
          (fun μ ↦ torusCast M (Pi.single μ 1)) 1 A) v =
      nestedPhaseMap (torusCast M) L k torusLift A (blockSymm (L ^ k) r a • v.1, v.2) := by
  obtain ⟨N', rfl⟩ := hM
  set g := blockSymm (L ^ k) r a with hg
  set ψ := g.toLatticeIsometry (torusCast_single (L ^ k * N')) with hψ
  have hφ : ∀ x i, ψ.toEquiv (x + torusCast (L ^ k * N') (Pi.single i 1)) =
      ψ.toEquiv x + ((r.left (r.right i) : ℤˣ) : ℤ) •
        torusCast (L ^ k * N') (Pi.single (r.right i) 1) := fun x i ↦ ψ.map_add_step x i
  have hcast : ∀ y, torusCast (L ^ k * N') (g • y) = g • torusCast (L ^ k * N') y := fun y ↦
    (smul_intCast (R := ZMod (L ^ k * N')) g y).symm
  have hp : ∀ y, ψ.toEquiv (torusCast (L ^ k * N') y) = torusCast (L ^ k * N') (g • y) :=
    fun y ↦ (hcast y).symm
  have hlift : nestedContourSumₗ (torusCast (L ^ k * N')) L k (torusLift (g • v.1)) =
      nestedContourSumₗ (torusCast (L ^ k * N')) L k (g • torusLift v.1) := by
    have h := eq_torusLift_torusCast_add_smul (L ^ k * N') (g • torusLift v.1)
    rw [hcast, torusCast_torusLift] at h
    conv_rhs => rw [h, Nat.cast_mul, mul_smul]
    refine (nestedContourSumₗ_add_pow_smul _ hL.pos _ _ ?_).symm
    rw [← mul_smul, ← Nat.cast_mul, torusCast_smul_self]
  have hmain : ∀ f : ℂ →ₗ[ℝ] ℝ,
      nestedContourSumₗ (torusCast (L ^ k * N')) L k (torusLift v.1) (fun l ↦ f (latticeLinkField
        (pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A) l)) =
      nestedContourSumₗ (torusCast (L ^ k * N')) L k (torusLift (g • v.1))
        (fun l ↦ f (latticeLinkField A l)) := fun f ↦ by
    rw [hlift, ← fieldAct_latticeLinkField_pullback ψ f A]
    exact (nestedContourSumₗ_blockSymm_smul_fieldAct _ hL r a hφ hp _ _).symm
  apply Complex.ext
  · rw [nestedPhaseMap_apply, nestedPhaseMap_apply, LinearMap.re_complexExtend,
      LinearMap.re_complexExtend]
    exact hmain Complex.reLm
  · rw [nestedPhaseMap_apply, nestedPhaseMap_apply, LinearMap.im_complexExtend,
      LinearMap.im_complexExtend]
    exact hmain Complex.imLm

end NestedPhaseCovariance

/-! ### The block means under relabellings of the sites and the blocks -/

section BlockMeans

variable {V B s : Type*} [Fintype V] [DecidableEq B] [DecidableEq s]

/-- Relabelling the sites by `Φ` and the blocks by `g_B` with `β ∘ Φ = g_B ∘ β` preserves the
block sizes. -/
theorem card_filter_eq_of_comp_equiv (Φ : V ≃ V) (gB : B ≃ B) {β : V → B}
    (hβ : ∀ v, β (Φ v) = gB (β v)) (e : B) : #{v | β v = gB e} = #{v | β v = e} := by
  refine Finset.card_equiv Φ.symm fun v ↦ ?_
  have h := hβ (Φ.symm v)
  rw [Equiv.apply_symm_apply] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, gB.injective.eq_iff]

/-- **The block average with complex phases under relabellings**: with `β ∘ Φ = g_B ∘ β`,
`𝒬_ψ(g_B ·, Φ ·) = 𝒬_{ψ ∘ Φ}`. -/
theorem submatrix_blockAverageUnits (Φ : V ≃ V) (gB : B ≃ B) {β : V → B}
    (hβ : ∀ v, β (Φ v) = gB (β v)) (ψ : V → ℂˣ) :
    (blockAverageUnits (s := s) β ψ).submatrix (gB.prodCongr (Equiv.refl s))
        (Φ.prodCongr (Equiv.refl s)) = blockAverageUnits β (ψ ∘ Φ) := by
  ext a b
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    blockAverageUnits_apply, Function.comp_apply, hβ, gB.injective.eq_iff,
    card_filter_eq_of_comp_equiv Φ gB hβ]

omit [Fintype V] in
/-- **The reverse block average under relabellings**: with `β ∘ Φ = g_B ∘ β`,
`𝒬♯_ψ(Φ ·, g_B ·) = 𝒬♯_{ψ ∘ Φ}`. -/
theorem submatrix_blockLiftUnits (Φ : V ≃ V) (gB : B ≃ B) {β : V → B}
    (hβ : ∀ v, β (Φ v) = gB (β v)) (ψ : V → ℂˣ) :
    (blockLiftUnits (s := s) β ψ).submatrix (Φ.prodCongr (Equiv.refl s))
        (gB.prodCongr (Equiv.refl s)) = blockLiftUnits β (ψ ∘ Φ) := by
  ext a b
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    blockLiftUnits_apply, Function.comp_apply, hβ, gB.injective.eq_iff]

end BlockMeans

/-! ### FBM1's block maps under the block symmetries -/

section BlockMapCovariance

open LatticeGauge LatticeGauge.Abelian ZMod EuclideanSpace

variable {n : ℕ} {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s]

/-- **FBM1's averaging phases under the block symmetries**: for odd `L` and
`g = blockSymm (L^k) r a` on the torus `(ℤ/L^k N')^{n+1}`, the phases `ψ_A = e^{i q τ_k A}` of the
pulled-back connection are those of `A` at the lifted chamber sites `(g x, r r')`. -/
theorem expPhaseC_nestedPhaseMap_pullback_blockSymm (hL : Odd L) (q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    expPhaseC q (nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift)
        (pullback ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
          (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A) =
      expPhaseC q (nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift) A ∘
        chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r := by
  funext v
  ext
  rw [coe_expPhaseC, Function.comp_apply, coe_expPhaseC,
    nestedPhaseMap_pullback_blockSymm hL (dvd_mul_right (L ^ k) N')]
  rfl

/-- **FBM1's block maps `𝒬(A)`, `𝒬♯(A)` under the block symmetries**: for odd `L`,
`g = blockSymm (L^k) r a` on the fine torus `(ℤ/L^k N')^{n+1}`, `g_B = blockSymm 1 r a` on the
blocks `(ℤ/N')^{n+1}` (`torusCoarse_blockSymm_smul`) and the chamber lift `Φ` of `g`, the block
maps of the phases of `φ_g* A` are those of `A` at `(g_B ·, Φ ·)`, resp. `(Φ ·, g_B ·)`. -/
theorem blockAverageUnits_blockLiftUnits_nestedPhaseMap_pullback_blockSymm (hL : Odd L) (q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse (L ^ k) N' v.1)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift)
          (pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
              (torusCast_single (L ^ k * N'))).toFun
            ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
            ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
            (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A)) =
        (blockAverageUnits
          (fun v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k) N' v.1)
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift) A)).submatrix
          ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r).prodCongr
            (Equiv.refl s)) ∧
      blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse (L ^ k) N' v.1)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift)
          (pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
              (torusCast_single (L ^ k * N'))).toFun
            ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
            ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
            (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A)) =
        (blockLiftUnits
          (fun v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k) N' v.1)
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift) A)).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r).prodCongr
            (Equiv.refl s))
          ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s)) := by
  have hβ : ∀ v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)),
      torusCoarse (L ^ k) N' (chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r v).1 =
        MulAction.toPerm (blockSymm 1 r a) (torusCoarse (L ^ k) N' v.1) := fun v ↦
    torusCoarse_blockSymm_smul (L := L ^ k) hL.pow r a v.1
  rw [submatrix_blockAverageUnits _ _ hβ, submatrix_blockLiftUnits _ _ hβ,
    expPhaseC_nestedPhaseMap_pullback_blockSymm hL]
  exact ⟨rfl, rfl⟩

end BlockMapCovariance

/-! ### The fold chart under the block symmetries -/

section ChartCovariance

/-- **The fold commutes with the reflection of the chamber**: on `ZMod (2 H)`,
`fold (H - 1 - z) = H - 1 - fold z`. -/
theorem _root_.ZMod.reflectFold_sub_sub {m H : ℕ} [NeZero m] (hm : m = 2 * H) (z : ZMod m) :
    ZMod.reflectFold H ((H : ZMod m) - 1 - z) = (H : ZMod m) - 1 - ZMod.reflectFold H z := by
  subst hm
  have hH : 0 < H := by have := NeZero.pos (2 * H); omega
  have hz := z.val_lt
  have h2H : 2 * (H : ZMod (2 * H)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * H)
  have hzc : ((z.val : ℕ) : ZMod (2 * H)) = z := ZMod.natCast_zmod_val z
  unfold ZMod.reflectFold
  by_cases hlt : z.val < H
  · have he : (H : ZMod (2 * H)) - 1 - z = ((H - 1 - z.val : ℕ) : ZMod (2 * H)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hzc, Nat.cast_one]
    have hv : ((H : ZMod (2 * H)) - 1 - z).val = H - 1 - z.val := by
      rw [he, ZMod.val_cast_of_lt (by omega)]
    rw [ite_eq_left (by rw [hv]; omega), ite_eq_left hlt]
  · have he : (H : ZMod (2 * H)) - 1 - z = ((3 * H - 1 - z.val : ℕ) : ZMod (2 * H)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hzc]
      push_cast
      linear_combination (-1 : ZMod (2 * H)) * h2H
    have hv : ((H : ZMod (2 * H)) - 1 - z).val = 3 * H - 1 - z.val := by
      rw [he, ZMod.val_cast_of_lt (by omega)]
    rw [ite_eq_right (by rw [hv]; omega), ite_eq_right hlt]
    linear_combination (-1 : ZMod (2 * H)) * h2H

/-- **The reflection of the chamber moved one step**: on `ZMod (2 w)`, the value of `w - 2 - t` is
`w - 2 - t` on the chamber links (`t + 1 < w`) and `3 w - 2 - t` otherwise. -/
theorem _root_.ZMod.val_sub_two_sub {m w : ℕ} [NeZero m] (hm : m = 2 * w) (t : ZMod m) :
    ((w : ZMod m) - 2 - t).val =
      if t.val + 1 < w then w - 2 - t.val else 3 * w - 2 - t.val := by
  subst hm
  have hw : 0 < w := by have := NeZero.pos (2 * w); omega
  have ht := t.val_lt
  have h2w : 2 * (w : ZMod (2 * w)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * w)
  have htc : ((t.val : ℕ) : ZMod (2 * w)) = t := ZMod.natCast_zmod_val t
  split_ifs with h
  · have he : (w : ZMod (2 * w)) - 2 - t = ((w - 2 - t.val : ℕ) : ZMod (2 * w)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), htc]
      push_cast
      ring
    rw [he, ZMod.val_cast_of_lt (by omega)]
  · have he : (w : ZMod (2 * w)) - 2 - t = ((3 * w - 2 - t.val : ℕ) : ZMod (2 * w)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), htc]
      push_cast
      linear_combination (-1 : ZMod (2 * w)) * h2w
    rw [he, ZMod.val_cast_of_lt (by omega)]

variable {n : ℕ}

theorem two_mul_chartWidth_div_two {a J : ℕ} (ha : Odd a) :
    2 * (chartWidth a J / 2) + 1 = chartWidth a J :=
  Nat.two_mul_div_two_add_one_of_odd (ha.mul (by rw [Nat.odd_iff]; omega))

/-- **The fold commutes with the chamber symmetries**: for odd `a`, the block symmetry
`h = blockSymm w r 0` of the chamber `[0, w)^{n+1}`, `w = chartWidth a J`, acting on the auxiliary
torus `(ℤ/2w)^{n+1}`, commutes with the fold `chartFold a J`. -/
theorem chartFold_blockSymm_smul {a J : ℕ} (ha : Odd a) (r : SignedPerm (Fin (n + 1)))
    (y : Fin (n + 1) → ZMod (chartSide a J)) :
    chartFold a J (blockSymm (chartWidth a J) r 0 • y) =
      blockSymm (chartWidth a J) r 0 • chartFold a J y := by
  have : NeZero a := ⟨ha.pos.ne'⟩
  have h2 : (2 : ZMod (chartSide a J)) * ((chartWidth a J / 2 : ℕ) : ZMod (chartSide a J)) =
      (chartWidth a J : ZMod (chartSide a J)) - 1 := by
    have h := congrArg (fun t : ℕ ↦ (t : ZMod (chartSide a J))) (two_mul_chartWidth_div_two
      (J := J) ha)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    linear_combination h
  funext ν
  simp only [chartFold, blockSymm_smul_apply, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
  generalize y (r.right⁻¹ ν) = t
  generalize ((chartWidth a J / 2 : ℕ) : ZMod (chartSide a J)) = c at h2 ⊢
  rcases Int.units_eq_one_or (r.left ν) with h | h <;> rw [h]
  · simp
  · have e1 : (((-1 : ℤˣ) : ℤ) : ZMod (chartSide a J)) * (t - c) + c =
        (chartWidth a J : ZMod (chartSide a J)) - 1 - t := by
      push_cast
      linear_combination h2
    have e2 : (((-1 : ℤˣ) : ℤ) : ZMod (chartSide a J)) *
        (ZMod.reflectFold (chartWidth a J) t - c) + c =
        (chartWidth a J : ZMod (chartSide a J)) - 1 - ZMod.reflectFold (chartWidth a J) t := by
      push_cast
      linear_combination h2
    rw [e1, e2]
    exact ZMod.reflectFold_sub_sub rfl t

/-- **The chamber symmetries on the chamber**: for odd `a` and a chamber site `y` (`y_ν < w`,
`w = chartWidth a J`), the coordinates of `h y`, `h = blockSymm w r 0`, are
`ε (y_{σ⁻¹ ν} - ⌊w/2⌋) + ⌊w/2⌋` as integers. -/
theorem val_blockSymm_chartWidth_smul {a J : ℕ} (ha : Odd a) (r : SignedPerm (Fin (n + 1)))
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : ∀ ν, (y ν).val < chartWidth a J)
    (ν : Fin (n + 1)) :
    (((blockSymm (chartWidth a J) r 0 • y) ν).val : ℤ) =
      (r.left ν : ℤ) * (((y (r.right⁻¹ ν)).val : ℤ) - ((chartWidth a J / 2 : ℕ) : ℤ)) +
        ((chartWidth a J / 2 : ℕ) : ℤ) := by
  have : NeZero a := ⟨ha.pos.ne'⟩
  have hw := two_mul_chartWidth_div_two (J := J) ha
  have hS : chartSide a J = 2 * chartWidth a J := rfl
  have ht := hy (r.right⁻¹ ν)
  rw [blockSymm_smul_apply]
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
  generalize y (r.right⁻¹ ν) = t at ht
  have htc : ((t.val : ℕ) : ZMod (chartSide a J)) = t := ZMod.natCast_zmod_val t
  rcases Int.units_eq_one_or (r.left ν) with h | h <;> rw [h]
  · simp
  · have he : (((-1 : ℤˣ) : ℤ) : ZMod (chartSide a J)) *
        (t - ((chartWidth a J / 2 : ℕ) : ZMod (chartSide a J))) +
          ((chartWidth a J / 2 : ℕ) : ZMod (chartSide a J)) =
        ((chartWidth a J - 1 - t.val : ℕ) : ZMod (chartSide a J)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), htc]
      have h' := congrArg (fun u : ℕ ↦ (u : ZMod (chartSide a J))) hw
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h'
      push_cast
      linear_combination h'
    rw [he, ZMod.val_cast_of_lt (by omega)]
    push_cast
    omega

/-- **The chart of the auxiliary torus is covariant on the chamber**: for FBM1's aligned windows
(`a ∣ s` with `a`, `s / a` odd, `s K = N`) and a chamber site `y`, the chart of the cube
`g_K k`, `g_K = blockSymm 1 r b`, at `h y`, `h = blockSymm w r 0`, is `g` of the chart of `k`
at `y`, `g = blockSymm s r b`. -/
theorem chartSite_blockSymm_smul_of_lt {N K a J sc : ℕ} [NeZero K] (hNK : sc * K = N)
    (ha : Odd a) (hdvd : a ∣ sc) (hodd : Odd (sc / a))
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (r : SignedPerm (Fin (n + 1)))
    (b : Fin (n + 1) → ℤ) (k : Fin (n + 1) → ZMod K) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, (y ν).val < chartWidth a J) :
    chartSite p a J sc (blockSymm 1 r b • k) (blockSymm (chartWidth a J) r 0 • y) =
      blockSymm sc r b • chartSite p a J sc k y := by
  subst hNK
  obtain ⟨m, rfl⟩ := hdvd
  have hm : Odd m := by rwa [Nat.mul_div_cancel_left m ha.pos] at hodd
  have hres : ∀ c : ℕ, (a * m * c + a * m / 2) % a = a / 2 := fun c ↦ by
    obtain ⟨u, rfl⟩ := hm
    obtain ⟨v, rfl⟩ := ha
    have h3 : (2 * v + 1) * (2 * u + 1) / 2 = (2 * v + 1) * u + v := by
      rw [show (2 * v + 1) * (2 * u + 1) = 2 * ((2 * v + 1) * u + v) + 1 by ring]
      omega
    rw [h3, show (2 * v + 1) * (2 * u + 1) * c + ((2 * v + 1) * u + v) =
      v + (2 * v + 1) * ((2 * u + 1) * c + u) by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hc : chartWidth a J / 2 = a * J + a / 2 := by
    rw [chartWidth, show a * (2 * J + 1) = a + 2 * (a * J) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    ring
  have key : ∀ X : ℤ, ((a * m * ((X : ZMod K)).val : ℕ) : ZMod (a * m * K)) =
      (((a * m : ℕ) : ℤ) * X : ℤ) := fun X ↦ by
    have h : ((((a * m : ℕ) : ℤ) * (((X : ZMod K).val : ℤ)) : ℤ) : ZMod (a * m * K)) =
        ((((a * m : ℕ) : ℤ) * X : ℤ) : ZMod (a * m * K)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.val_intCast]
      refine ⟨X / K, ?_⟩
      push_cast
      linear_combination ((a : ℤ) * m) * (Int.emod_add_mul_ediv X K).symm
    rw [← h]
    push_cast
    ring
  funext ν
  rw [chartSite, chartSite, apply_eq_intCast_of_single hp, apply_eq_intCast_of_single hp,
    blockSymm_smul_apply]
  simp only [chartOffset, hres, val_blockSymm_chartWidth_smul ha r hy ν, hc]
  have hk : (blockSymm 1 r b • k) ν =
      ((((r.left ν : ℤ) * ((k (r.right⁻¹ ν)).val : ℤ) + b ν : ℤ)) : ZMod K) := by
    rw [blockSymm_one_smul_apply]
    push_cast [ZMod.natCast_zmod_val]
    rfl
  rw [hk]
  have hk' := key ((r.left ν : ℤ) * ((k (r.right⁻¹ ν)).val : ℤ) + b ν)
  generalize a * m / 2 = h₁ at hk' ⊢
  generalize a / 2 = h₂
  push_cast at hk' ⊢
  rw [hk']
  ring

/-- **The folded chart is covariant** on the whole auxiliary torus: with `g`, `g_K`, `h` as in
`chartSite_blockSymm_smul_of_lt`, `chartSite (g_K k) (fold (h y)) = g (chartSite k (fold y))`
(`chartFold_blockSymm_smul`; the fold lands in the chamber). -/
theorem chartSite_chartFold_blockSymm_smul {N K a J sc : ℕ} [NeZero K] (hNK : sc * K = N)
    (ha : Odd a) (hdvd : a ∣ sc) (hodd : Odd (sc / a))
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (r : SignedPerm (Fin (n + 1)))
    (b : Fin (n + 1) → ℤ) (k : Fin (n + 1) → ZMod K) (y : Fin (n + 1) → ZMod (chartSide a J)) :
    chartSite p a J sc (blockSymm 1 r b • k)
        (chartFold a J (blockSymm (chartWidth a J) r 0 • y)) =
      blockSymm sc r b • chartSite p a J sc k (chartFold a J y) := by
  have : NeZero a := ⟨ha.pos.ne'⟩
  rw [chartFold_blockSymm_smul ha]
  exact chartSite_blockSymm_smul_of_lt hNK ha hdvd hodd hp r b k
    fun ν ↦ ZMod.val_reflectFold_lt rfl _

/-- **The fold carries pulled-back link fields to pulled-back link fields**: with `g`, `g_K`, `h`
as in `chartSite_chartFold_blockSymm_smul`, if `u'` reads `u` on the `g`-image of every link
(inverted when `g` reverses it), then the fold of `u'` at `k` reads the fold of `u` at `g_K k` on
the `h`-image of every link of the auxiliary torus, inverted when `h` reverses it. The chamber
links, the reflected links and the collapsed links of the fold are permuted among themselves
(`chartSite_chartFold_add_single`, `ZMod.val_sub_two_sub`). -/
theorem chartFoldLinkField_linkEquiv_blockSymm_smul {G : Type*} [DivisionMonoid G]
    {N K a J sc : ℕ} [NeZero N] [NeZero K] (hNK : sc * K = N) (ha : Odd a) (hdvd : a ∣ sc)
    (hodd : Odd (sc / a)) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    (k : Fin (n + 1) → ZMod K) {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → G}
    (hu : ∀ x ν, u' (linkEquiv (x, ν)) = u (linkEquiv (blockSymm sc r b • x -
        (if r.left (r.right ν) = -1 then ZMod.torusCast N (Pi.single (r.right ν) 1) else 0),
        r.right ν)) ^ ((r.left (r.right ν) : ℤˣ) : ℤ))
    (y : Fin (n + 1) → ZMod (chartSide a J)) (ν : Fin (n + 1)) :
    chartFoldLinkField (ZMod.torusCast N) a J sc k u' (linkEquiv (y, ν)) =
      chartFoldLinkField (ZMod.torusCast N) a J sc (blockSymm 1 r b • k) u
        (linkEquiv (blockSymm (chartWidth a J) r 0 • y -
          (if r.left (r.right ν) = -1 then ZMod.torusCast _ (Pi.single (r.right ν) 1) else 0),
          r.right ν)) ^ ((r.left (r.right ν) : ℤˣ) : ℤ) := by
  have : NeZero a := ⟨ha.pos.ne'⟩
  have hT := chartSide_eq a J
  have hlt := (y ν).val_lt
  have hF := chartSite_chartFold_blockSymm_smul (J := J) hNK ha hdvd hodd
    (ZMod.torusCast_single N) r b k
  have hstep := chartSite_chartFold_add_single (s := sc) (k := k) (ZMod.torusCast N) y ν
  have hg : ∀ x μ, blockSymm sc r b • (x + ZMod.torusCast N (Pi.single μ 1)) =
      blockSymm sc r b • x + ((r.left (r.right μ) : ℤˣ) : ℤ) •
        ZMod.torusCast N (Pi.single (r.right μ) 1) := fun x μ ↦ by
    rw [ZMod.torusCast_single, ZMod.torusCast_single]
    exact smul_add_single _ x μ
  have hh : blockSymm (chartWidth a J) r 0 • (y + ZMod.torusCast _ (Pi.single ν 1)) =
      blockSymm (chartWidth a J) r 0 • y + ((r.left (r.right ν) : ℤˣ) : ℤ) •
        ZMod.torusCast (chartSide a J) (Pi.single (r.right ν) 1) := by
    rw [ZMod.torusCast_single, ZMod.torusCast_single]
    exact smul_add_single _ y ν
  rcases Int.units_eq_one_or (r.left (r.right ν)) with hs | hs
  · have hc : (blockSymm (chartWidth a J) r 0 • y) (r.right ν) = y ν := by
      rw [blockSymm_smul_apply, hs]
      simp
    rw [hs, Units.val_one, one_smul] at hh
    simp only [hs, show (1 : ℤˣ) ≠ -1 by decide, ite_false, sub_zero, Units.val_one, zpow_one]
    rw [chartFoldLinkField_linkEquiv, chartFoldLinkField_linkEquiv, hc]
    split_ifs with h1 h2
    · rw [hu, hs, hF]
      simp
    · rw [hu, hs, ← hh, hF]
      simp
    · rfl
  · have hw2 : (2 : ZMod (chartSide a J)) * ((chartWidth a J / 2 : ℕ) : ZMod (chartSide a J)) =
        (chartWidth a J : ZMod (chartSide a J)) - 1 := by
      have h := congrArg (fun t : ℕ ↦ (t : ZMod (chartSide a J)))
        (two_mul_chartWidth_div_two (J := J) ha)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
      linear_combination h
    have hy' : blockSymm (chartWidth a J) r 0 • y -
        ZMod.torusCast (chartSide a J) (Pi.single (r.right ν) 1) =
        blockSymm (chartWidth a J) r 0 • (y + ZMod.torusCast _ (Pi.single ν 1)) := by
      rw [hh, hs, Units.val_neg, Units.val_one, neg_one_zsmul, sub_eq_add_neg]
    have hc : (blockSymm (chartWidth a J) r 0 • (y + ZMod.torusCast _ (Pi.single ν 1)) :
        Fin (n + 1) → ZMod (chartSide a J)) (r.right ν) =
        (chartWidth a J : ZMod (chartSide a J)) - 2 - y ν := by
      rw [blockSymm_smul_apply, hs, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
        add_torusCast_single_apply, ite_eq_left rfl]
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
      push_cast
      linear_combination hw2
    rw [hs, ite_eq_left rfl, hy', Units.val_neg, Units.val_one, _root_.zpow_neg_one,
      chartFoldLinkField_linkEquiv, chartFoldLinkField_linkEquiv, hc]
    have hv := ZMod.val_sub_two_sub hT (y ν)
    generalize ((chartWidth a J : ZMod (chartSide a J)) - 2 - y ν).val = v at hv ⊢
    split_ifs with h1
    all_goals first | (exfalso; split_ifs at hv; omega) | skip
    · rw [hu, hs, ite_eq_left rfl, Units.val_neg, Units.val_one, _root_.zpow_neg_one, hF,
        hstep.1 (by omega), hg, hs, Units.val_neg, Units.val_one, neg_one_zsmul, ← sub_eq_add_neg]
    · rw [hu, hs, ite_eq_left rfl, Units.val_neg, Units.val_one, _root_.zpow_neg_one, ← hy',
        sub_add_cancel, hF, hstep.2.1 (by omega) (by omega), hg, hs, Units.val_neg, Units.val_one,
        neg_one_zsmul, ← sub_eq_add_neg]
    · rw [inv_one]

/-- **The chamber symmetries permute the blocks of the auxiliary torus**: for odd `a`, the block
labels `⌊y_ν / a⌋` of `h y`, `h = blockSymm w r 0`, `w = chartWidth a J`, agree iff those of `y`
do (`h` is a symmetry of the blocks of side `a`, `blockSymm_mul_eq`, `cubeIndex_blockSymm_smul`). -/
theorem chartBlockLabel_blockSymm_smul_iff {a J : ℕ} (ha : Odd a) (r : SignedPerm (Fin (n + 1)))
    (y y' : Fin (n + 1) → ZMod (chartSide a J)) :
    ((fun ν ↦ ((blockSymm (chartWidth a J) r 0 • y) ν).val / a) =
        fun ν ↦ ((blockSymm (chartWidth a J) r 0 • y') ν).val / a) ↔
      ((fun ν ↦ (y ν).val / a) = fun ν ↦ (y' ν).val / a) := by
  have : NeZero a := ⟨ha.pos.ne'⟩
  have : NeZero (2 * (2 * J + 1)) := ⟨by omega⟩
  have hT : a * (2 * (2 * J + 1)) = chartSide a J := by rw [chartSide, chartWidth]; ring
  have hc : ∀ x x' : Fin (n + 1) → ZMod (chartSide a J),
      ((fun ν ↦ (x ν).val / a) = fun ν ↦ (x' ν).val / a) ↔
        LatticeGauge.cubeIndex a (2 * (2 * J + 1)) x =
          LatticeGauge.cubeIndex a (2 * (2 * J + 1)) x' := fun x x' ↦ by
    have hb : ∀ v : ZMod (chartSide a J), v.val / a < 2 * (2 * J + 1) := fun v ↦
      Nat.div_lt_of_lt_mul (by have := v.val_lt; omega)
    simp only [funext_iff, LatticeGauge.cubeIndex]
    refine forall_congr' fun ν ↦ ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (hb _), ZMod.val_cast_of_lt (hb _)] at h'
  obtain ⟨b', hb'⟩ : ∃ b', blockSymm (chartWidth a J) r 0 = blockSymm a r b' :=
    ⟨_, by rw [chartWidth, Nat.mul_comm a]; exact blockSymm_mul_eq ha (odd_two_mul_add_one J) r 0⟩
  rw [hc, hc, hb', cubeIndex_blockSymm_smul ha hT, cubeIndex_blockSymm_smul ha hT,
    smul_left_cancel_iff]

/-- **Block pullbacks at relabelled sites**: if the site maps intertwine, `e' ∘ φ_Y = φ_X ∘ e`, and
`φ_Y` permutes the blocks of `β`, the block pullback along `e'` at the chamber lifts of `φ_Y` is
the block pullback along `e` of the matrix at the chamber lifts of `φ_X`. -/
theorem submatrix_blockPullback {X Y s B : Type*} [DecidableEq B] (φY : Y ≃ Y) (φX : X ≃ X)
    (R : SignedPerm (Fin (n + 1)))
    {e e' : Y → X} (he : ∀ y, e' (φY y) = φX (e y)) {β : Y → B}
    (hβ : ∀ y y', β (φY y) = β (φY y') ↔ β y = β y')
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    (blockPullback e' β P).submatrix ((chamberEquiv φY R).prodCongr (Equiv.refl s))
        ((chamberEquiv φY R).prodCongr (Equiv.refl s)) =
      blockPullback e β (P.submatrix ((chamberEquiv φX R).prodCongr (Equiv.refl s))
        ((chamberEquiv φX R).prodCongr (Equiv.refl s))) := by
  ext i j
  simp only [submatrix_apply, blockPullback_apply, Equiv.prodCongr_apply, Prod.map,
    chamberEquiv_apply, chamberMap, Equiv.refl_apply, hβ, chartIndex, he]

/-- **Covariance of the local operators `F_y(A^W)` under the block symmetries** (FBM1 §6,
Proposition 6.1, the charts): for FBM1's aligned windows (`L ℓ₁ ∣ s`, `L ℓ₁` and `s / (L ℓ₁)`
odd, `s K = N`), `g = blockSymm s r b` on the torus, `g_K = blockSymm 1 r b` on the cubes,
`h = blockSymm w r 0` on the auxiliary torus (`w = chartWidth (L ℓ₁) J`) and an even spin
intertwiner `S S' = 1` of `r`, the local operator of the cube `g_K k` at `e^{i q A}`, at the chamber
lifts of `h`, is `(1 ⊗ S) F (1 ⊗ S')` for the local operator `F` of `k` at `e^{i q φ_g* A}` with
the involution `S' Γ S` and the means `(1 ⊗ S') P(Φ ·, Φ ·) (1 ⊗ S)`, `Φ` the chamber lift of
`g`. -/
theorem submatrix_prodCongr_chartBlockedChamberDiracC_expLinkC_pullback {s : Type*} [DecidableEq s]
    [Fintype s] {N K L ℓ₁ J sc : ℕ}
    [NeZero N] [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ) (r : SignedPerm (Fin (n + 1)))
    (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (k : Fin (n + 1) → ZMod K) (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (Γ : Matrix s s ℂ)
    (P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (c : Bool × Bool → ℂ) :
    (chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc (blockSymm 1 r b • k) (expLinkC q A) Γ P₁ P_L
        c).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S) *
        chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) (S' * Γ * S)
          (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') *
            P₁.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
              (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
              (Equiv.refl s)) *
            ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S))
          (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') *
            P_L.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
              (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
              (Equiv.refl s)) *
            ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S)) c *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S') := by
  have hp := ZMod.torusCast_single (ι := Fin (n + 1)) (chartSide (L * ℓ₁) J)
  have hR := signedPerm_toLatticeIsometry (blockSymm (chartWidth (L * ℓ₁) J) r 0) hp
  have hφ : ∀ x v, MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)
      (x + ZMod.torusCast (chartSide (L * ℓ₁) J) v) =
      MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0) x +
        ZMod.torusCast (chartSide (L * ℓ₁) J) (r • v) := fun x v ↦ by
    have h := ((blockSymm (chartWidth (L * ℓ₁) J) r 0).toLatticeIsometry hp).toFun_add x v
    rw [hR] at h
    exact h
  have hz : ∀ x i, bondPhaseC (ZMod.torusCast (chartSide (L * ℓ₁) J))
      (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc (blockSymm 1 r b • k) (expLinkC q A))
      (chamberMap (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r x) i =
      bondPhaseC (ZMod.torusCast (chartSide (L * ℓ₁) J))
        (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry
              (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))) x i := fun x i ↦ by
    have h := bondPhaseC_chamberMap_of_linkEquiv
      ((blockSymm (chartWidth (L * ℓ₁) J) r 0).toLatticeIsometry hp)
      (chartFoldLinkField_linkEquiv_blockSymm_smul hNK ha hdvd hodd r b k
        (fun x ν ↦ expLinkC_pullback_linkEquiv
          ((blockSymm sc r b).toLatticeIsometry (ZMod.torusCast_single N)) q A x ν)) x i
    rw [hR] at h
    exact h
  have he := chartSite_chartFold_blockSymm_smul (J := J) hNK ha hdvd hodd
    (ZMod.torusCast_single N) r b k
  have hSu : ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
      SignedPerm (Fin (n + 1))) ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
      SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          Γ).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) *
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      (1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          (S' * Γ * S) := by
    rw [show ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
        (Equiv.refl s) : _ → _) =
        Prod.map (chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r) id
          from rfl, ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  simp only [chartBlockedChamberDiracC]
  rw [submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul M hφ hz hS hB, hSu,
    submatrix_blockPullback _ (MulAction.toPerm (blockSymm sc r b)) r he
      (chartBlockLabel_blockSymm_smul_iff ha r),
    submatrix_blockPullback _ (MulAction.toPerm (blockSymm sc r b)) r he
      (chartBlockLabel_blockSymm_smul_iff ha r),
    ← blockPullback_kronecker_one_mul, ← blockPullback_mul_kronecker_one,
    ← blockPullback_kronecker_one_mul, ← blockPullback_mul_kronecker_one]
  rfl

/-- **The chart hypotheses at FBM1's block sides** (`ℓ₁ = L^k`, `s = L^j ℓ₁`, `N = t L s`): the
odd chart scale `a = L ℓ₁` of `chartSite_chartFold_blockSymm_smul` (FBM1's `L` is odd) together
with the window hypotheses `window_hypotheses_of_pow`. -/
theorem odd_and_window_hypotheses_of_pow {L j k t : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (hj : 2 ≤ j)
    (ht : 13 ≤ t) :
    Odd (L * L ^ k) ∧ L * L ^ k ∣ L ^ j * L ^ k ∧ Odd (L ^ j * L ^ k / (L * L ^ k)) ∧
      4 * (L * L ^ k) < L ^ j * L ^ k ∧
      3 * (L ^ j * L ^ k) + L * L ^ k ≤ t * (L * (L ^ j * L ^ k)) :=
  ⟨hL.mul (hL.pow), window_hypotheses_of_pow hL hL5 hj ht (pow_pos hL.pos k)⟩

end ChartCovariance

section Translation

open LatticeGauge LatticeGauge.Abelian ZMod EuclideanSpace

variable {n : ℕ}

/-- **The pullback by a translation reads the translated link**: for `g = blockSymm 1 1 a`
(`x ↦ x + a`), `(g* A)(x, μ) = A(x + a, μ)`. -/
theorem pullback_blockSymm_one_one_linkEquiv {N : ℕ} (a : Fin (n + 1) → ℤ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (x : Fin (n + 1) → ZMod N)
    (μ : Fin (n + 1)) :
    pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A (linkEquiv (x, μ)) =
      A (linkEquiv (x + fun i ↦ (a i : ZMod N), μ)) := by
  have h := latticeLinkField_pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N))
    A ⟨x, μ⟩
  simp only [latticeLinkField] at h
  have hsg : ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign μ = 1 := rfl
  have hσ : ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs μ = μ := rfl
  have hφ : ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toEquiv x =
      x + fun i ↦ (a i : ZMod N) := blockSymm_one_one_smul a x
  rw [h, linkMap_apply, edgeLink, hsg, hσ, hφ]
  simp

/-- **The inverse pullback by a translation reads the link translated back**: for
`g = blockSymm 1 1 a`, `((g*)⁻¹ B)(x, μ) = B(x - a, μ)`. -/
theorem pullbackEquiv_symm_blockSymm_one_one_linkEquiv {N : ℕ} (a : Fin (n + 1) → ℤ)
    (B : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (x : Fin (n + 1) → ZMod N)
    (μ : Fin (n + 1)) :
    (((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).pullbackEquiv ℂ 1).symm B
        (linkEquiv (x, μ)) = B (linkEquiv (x - fun i ↦ (a i : ZMod N), μ)) := by
  have h := pullback_blockSymm_one_one_linkEquiv a
    ((((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).pullbackEquiv ℂ 1).symm B)
    (x - fun i ↦ (a i : ZMod N)) μ
  rw [sub_add_cancel] at h
  rw [← h]
  exact congrFun ((((blockSymm 1 1 a).toLatticeIsometry
    (torusCast_single N)).pullbackEquiv ℂ 1).apply_symm_apply B) _

/-- **The pullback by a translation is additive**: for `g = blockSymm 1 1 a`,
`g* (A + C) = g* A + g* C` (`pullback_blockSymm_one_one_linkEquiv`). -/
theorem pullback_blockSymm_one_one_add {N : ℕ} (a : Fin (n + 1) → ℤ)
    (A C : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1 (A + C) =
      pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A +
      pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1 C := by
  funext b
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective b
  rw [Pi.add_apply, pullback_blockSymm_one_one_linkEquiv, pullback_blockSymm_one_one_linkEquiv,
    pullback_blockSymm_one_one_linkEquiv, Pi.add_apply]

/-- **A constant directional field is translation invariant**: for `g = blockSymm 1 1 a`, the
field `z` on every link along `0` satisfies `g* A = A` (`pullback_blockSymm_one_one_linkEquiv`). -/
theorem pullback_blockSymm_one_one_const {N : ℕ} (a : Fin (n + 1) → ℤ) (z : ℂ) :
    pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1
        (fun b : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 ↦
          if (linkEquiv.symm b).2 = 0 then z else 0) =
      fun b ↦ if (linkEquiv.symm b).2 = 0 then z else 0 := by
  funext b
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective b
  rw [pullback_blockSymm_one_one_linkEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **The negative of a constant directional field is translation invariant**. -/
theorem pullback_blockSymm_one_one_neg_const {N : ℕ} (a : Fin (n + 1) → ℤ) (z : ℂ) :
    pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1
        (-fun b : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 ↦
          if (linkEquiv.symm b).2 = 0 then z else 0) =
      -fun b ↦ if (linkEquiv.symm b).2 = 0 then z else 0 := by
  funext b
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective b
  rw [pullback_blockSymm_one_one_linkEquiv, Pi.neg_apply, Pi.neg_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- **The translation pullback of a real field is real**: for `g = blockSymm 1 1 a`,
`conj (g* f) = g* f` for real `f` (`pullback_blockSymm_one_one_linkEquiv`). -/
theorem star_pullback_blockSymm_one_one_ofReal {N : ℕ} (a : Fin (n + 1) → ℤ)
    (f : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) :
    star (pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1 fun b ↦ (f b : ℂ)) =
      pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1 fun b ↦ (f b : ℂ) := by
  funext b
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective b
  rw [Pi.star_apply, pullback_blockSymm_one_one_linkEquiv]
  exact Complex.conj_ofReal _

/-- **The centred seam of the inverse character is the negative seam**: `g* (seam (-α)) =
-g* (seam α)` (`seam` and the pullback are linear). -/
theorem pullback_blockSymm_one_one_seam_neg {N : ℕ} (a : Fin (n + 1) → ℤ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) :
    pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ N) (-α) b : ℝ) : ℂ)) =
      -pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ)) := by
  have h : (fun b ↦ ((seam (n := fun _ ↦ N) (-α) b : ℝ) : ℂ)) =
      -fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ) := by
    funext b
    rw [map_neg, Pi.neg_apply, Pi.neg_apply, Complex.ofReal_neg]
  rw [h]
  exact map_neg (((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).pullbackEquiv ℂ 1) _

end Translation

section Composite

open LatticeGauge LatticeGauge.Abelian ZMod EuclideanSpace

variable {ι R : Type*} [DecidableEq ι] [Ring R]

/-- **The lattice isometry of a product is the composite**: `x ↦ g (h x)`, along the directions
`r_g ∘ r_h` and the product signs. -/
theorem toLatticeIsometry_mul (g h : AffineSignedPerm ι) {e : ι → ι → R}
    (he : ∀ i, e i = Pi.single i 1) :
    (g * h).toLatticeIsometry he = (h.toLatticeIsometry he).trans (g.toLatticeIsometry he) := by
  refine LatticeIsometry.ext (Equiv.ext fun x ↦ mul_smul g h x) rfl (funext fun i ↦ ?_)
  change (g.right * h.right).left (g.right.right (h.right.right i)) =
    h.right.left (h.right.right i) * g.right.left (g.right.right (h.right.right i))
  rw [SignedPerm.mul_left_apply, mul_comm]
  exact congrArg (h.right.left · * _) (Equiv.symm_apply_apply _ _)

/-- **Conjugated pullbacks**: if `h g = g h'` then `(g*)⁻¹ (h'* v) = h* ((g*)⁻¹ v)`. -/
theorem pullbackEquiv_symm_toLatticeIsometry_of_mul_eq [LinearOrder ι] {e : ι → ι → R}
    (he : ∀ i, e i = Pi.single i 1) {g h h' : AffineSignedPerm ι} (hc : h * g = g * h')
    {S : Type*} [CommRing S] {k : ℕ} (v : CubicalCell (ι → R) ι k → S) :
    ((g.toLatticeIsometry he).pullbackEquiv S k).symm
        (pullback (h'.toLatticeIsometry he).toFun (h'.toLatticeIsometry he).dirs
          (h'.toLatticeIsometry he).sign e k v) =
      pullback (h.toLatticeIsometry he).toFun (h.toLatticeIsometry he).dirs
        (h.toLatticeIsometry he).sign e k
          (((g.toLatticeIsometry he).pullbackEquiv S k).symm v) := by
  have H := congrArg (fun g' : AffineSignedPerm ι ↦
    (g'.toLatticeIsometry he).pullbackEquiv S k) hc
  simp only [toLatticeIsometry_mul, LatticeIsometry.pullbackEquiv_trans] at H
  apply ((g.toLatticeIsometry he).pullbackEquiv S k).injective
  rw [LinearEquiv.apply_symm_apply]
  have h₁ := LinearEquiv.congr_fun H (((g.toLatticeIsometry he).pullbackEquiv S k).symm v)
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h₁
  exact h₁.symm

end Composite

section BlockMapsComp

open LatticeGauge LatticeGauge.Abelian ZMod EuclideanSpace

variable {n : ℕ} {s : Type*} [DecidableEq s]

/-- Relabelling the sites by `Φ` and the blocks by `g_B` with `β ∘ Φ = g_B ∘ β'` carries the
blocks of `β'` to those of `β`. -/
theorem card_filter_eq_of_comp_equiv_of_comp {V B : Type*} [Fintype V] [DecidableEq B]
    (Φ : V ≃ V) (gB : B ≃ B) {β β' : V → B} (hβ : ∀ v, β (Φ v) = gB (β' v)) (e : B) :
    #{v | β v = gB e} = #{v | β' v = e} := by
  refine Finset.card_equiv Φ.symm fun v ↦ ?_
  have h := hβ (Φ.symm v)
  rw [Equiv.apply_symm_apply] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, gB.injective.eq_iff]

/-- **The block average under a relabelling that changes the block map**: with
`β ∘ Φ = g_B ∘ β'`, `𝒬_{β, ψ}(g_B ·, Φ ·) = 𝒬_{β', ψ ∘ Φ}` (`submatrix_blockAverageUnits` is the
case `β' = β`). -/
theorem submatrix_blockAverageUnits_of_comp {V B : Type*} [Fintype V] [DecidableEq B]
    (Φ : V ≃ V) (gB : B ≃ B) {β β' : V → B} (hβ : ∀ v, β (Φ v) = gB (β' v)) (ψ : V → ℂˣ) :
    (blockAverageUnits (s := s) β ψ).submatrix (gB.prodCongr (Equiv.refl s))
        (Φ.prodCongr (Equiv.refl s)) = blockAverageUnits β' (ψ ∘ Φ) := by
  ext a b
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    blockAverageUnits_apply, Function.comp_apply, hβ, gB.injective.eq_iff,
    card_filter_eq_of_comp_equiv_of_comp Φ gB hβ]

/-- **The block lift under a relabelling that changes the block map**: with
`β ∘ Φ = g_B ∘ β'`, `𝒬♯_{β, ψ}(Φ ·, g_B ·) = 𝒬♯_{β', ψ ∘ Φ}` (`submatrix_blockLiftUnits` is the
case `β' = β`). -/
theorem submatrix_blockLiftUnits_of_comp {V B : Type*} [DecidableEq B]
    (Φ : V ≃ V) (gB : B ≃ B) {β β' : V → B} (hβ : ∀ v, β (Φ v) = gB (β' v)) (ψ : V → ℂˣ) :
    (blockLiftUnits (s := s) β ψ).submatrix (Φ.prodCongr (Equiv.refl s))
        (gB.prodCongr (Equiv.refl s)) = blockLiftUnits β' (ψ ∘ Φ) := by
  ext a b
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    blockLiftUnits_apply, Function.comp_apply, hβ, gB.injective.eq_iff]

end BlockMapsComp

end AffineSignedPerm
