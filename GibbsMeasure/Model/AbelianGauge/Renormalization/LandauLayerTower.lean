/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LandauCubeEnergy
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCompose

/-!
# The physical Landau layers are the layers of the photon tower

QED3_supplement.tex, proof of Theorem 5.16, Step 13 (l.4651–4660): `A_0 = Ω_0 + Ã - dλ` with
`Ã = ∑_{j<k} (H_j Sq_j ζ_j)_{L^j}`, and the statement of Proposition 6.2, where
`ã_j(b) = L^{-j/2} (𝒦_j ζ_j)(L^{-j} b)` and `Ã = ∑_j ã_j`. This file identifies, up to a
gradient, the fine field of the native tower `towerField` with the sum of the physical Landau
layers `towerLandauLayer` on which the good event of Proposition 6.2 and the Wilson bound of
Step 5 are stated.

* `LatticeGauge.Abelian.exists_towerField_zero_single_eq`: one fluctuation level `i` of a
  tower of `k = i + 1 + j` steps propagates to the fine torus as `H_j (Sq_j ξ)` up to a
  gradient;
* `LatticeGauge.Abelian.exists_towerBasisLayer_eq_towerLandauLayer_add_gradient`: each native
  tower layer is the physical Landau layer of the same scale up to a gradient;
* `LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_sum_towerLandauLayer`: the fine
  field above a twisted terminal field `A + c` is `L^{-k} c + H_k A + ∑_j ã_j + ∇χ`, the
  layers evaluated at the basis coordinates of the actual fluctuations.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- Inserting a field at the top step of a tower. -/
theorem towerField_zero_single_zero (k N : ℕ) [NeZero N]
    (ξ : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    towerField ι L (k + 1) N 0 (Pi.single 0 ξ) = linkTransport (towerSize_succ' k).symm
      (towerField ι L k (L * N) (sliceSqrt ι L N k *ᵥ ξ) 0) := by
  let F := fun j : Fin (k + 1) ↦ LatticeLink (ι → ZMod (towerSize L N ((j : ℕ) + 1))) ι → ℝ
  rw [towerField_succ]
  have ht : TowerFluct.tail (Pi.single (0 : Fin (k + 1)) ξ : TowerFluct ι L N (k + 1)) = 0 := by
    funext i
    simp only [TowerFluct.tail, Pi.zero_apply]
    exact (congrArg (linkTransport (towerSize_succ' ((i : ℕ) + 1)))
      (Pi.single_eq_of_ne (M := F) (Fin.succ_ne_zero i) ξ)).trans (map_zero _)
  simp only [TowerFluct.head, ht, LinearMap.map_zero, zero_add]
  exact congrArg (fun y ↦ linkTransport (towerSize_succ' k).symm
    (towerField ι L k (L * N) (sliceSqrt ι L N k *ᵥ y) 0)) (Pi.single_eq_same (M := F) 0 ξ)

/-- Inserting a field below the top step of a tower. -/
theorem towerField_zero_single_succ (k N : ℕ) [NeZero N] (i : Fin k)
    (ξ : LatticeLink (ι → ZMod (L * towerSize L N ((i : ℕ) + 1))) ι → ℝ) :
    towerField ι L (k + 1) N 0 (Pi.single i.succ ξ) = linkTransport (towerSize_succ' k).symm
      (towerField ι L k (L * N) 0
        (Pi.single i (linkTransport (congrArg (L * ·) (towerSize_succ' (i : ℕ))) ξ))) := by
  let F := fun j : Fin (k + 1) ↦ LatticeLink (ι → ZMod (towerSize L N ((j : ℕ) + 1))) ι → ℝ
  let F' := fun j : Fin k ↦ LatticeLink (ι → ZMod (towerSize L (L * N) ((j : ℕ) + 1))) ι → ℝ
  rw [towerField_succ]
  have hh : TowerFluct.head (Pi.single i.succ ξ : TowerFluct ι L N (k + 1)) = 0 :=
    Pi.single_eq_of_ne (M := F) (Fin.succ_ne_zero i).symm ξ
  have ht : TowerFluct.tail (Pi.single i.succ ξ : TowerFluct ι L N (k + 1)) =
      Pi.single i (linkTransport (congrArg (L * ·) (towerSize_succ' (i : ℕ))) ξ) := by
    funext i'
    by_cases h : i' = i
    · subst h
      simp only [TowerFluct.tail]
      exact (congrArg (linkTransport (towerSize_succ' ((i' : ℕ) + 1)))
        (Pi.single_eq_same (M := F) i'.succ ξ)).trans (Pi.single_eq_same (M := F') i' _).symm
    · have h' : i'.succ ≠ i.succ := fun e ↦ h (Fin.succ_injective _ e)
      simp only [TowerFluct.tail]
      exact (congrArg (linkTransport (towerSize_succ' ((i' : ℕ) + 1)))
        (Pi.single_eq_of_ne (M := F) h' ξ)).trans
          ((map_zero _).trans (Pi.single_eq_of_ne (M := F') h _).symm)
  rw [hh, ht, LinearMap.map_zero, Matrix.mulVec_zero, add_zero]

omit [NeZero L] in
/-- The size identity behind a single tower level. -/
theorem towerSize_single_eq {N i j k : ℕ} (hij : i + 1 + j = k) :
    towerSize L (L * towerSize L N i) j = towerSize L N k := by
  subst hij
  rw [towerSize_eq, towerSize_eq, towerSize_eq]
  ring

/-- `H_j ∘ Sq_j` commutes with relabelling the base torus. -/
theorem lineLandauMinimizer_sliceSqrt_linkTransport {M M' : ℕ} [NeZero M] [NeZero M']
    (h : M = M') (j : ℕ) (ξ : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    lineLandauMinimizer L (L * M') j
        (sliceSqrt ι L M' j *ᵥ linkTransport (congrArg (L * ·) h) ξ) =
      linkTransport (congrArg (fun x ↦ towerSize L (L * x) j) h)
        (lineLandauMinimizer L (L * M) j (sliceSqrt ι L M j *ᵥ ξ)) := by
  subst h
  rfl

/-- **One level of the tower on the fine torus** (QED3_supplement.tex l.4651–4656): for odd
`L`, a fluctuation `ξ` at the tower step `i` of a tower of `k = i + 1 + j` steps with zero
terminal field gives the fine field `H_j (Sq_j ξ)` up to a gradient. -/
theorem exists_towerField_zero_single_eq (hL : Odd L) : ∀ (k N : ℕ) [NeZero N] (i : Fin k)
    (j : ℕ) (hij : (i : ℕ) + 1 + j = k) (ξ : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → ℝ),
    ∃ χ : (ι → ZMod (towerSize L N k)) → ℝ,
      towerField ι L k N 0 (Pi.single i ξ) =
        linkTransport (towerSize_single_eq hij) (lineLandauMinimizer L (L * towerSize L N i) j
          (sliceSqrt ι L (towerSize L N i) j *ᵥ ξ)) + gradient (Pi.single · 1) χ
  | 0, _, _, i, _, _, _ => i.elim0
  | k + 1, N, _, i, j, hij, ξ => by
    cases i using Fin.cases with
    | zero =>
      have hj : j = k := by
        simp only [Fin.val_zero] at hij
        omega
      subst hj
      obtain ⟨χ, hχ⟩ := exists_towerField_zero_eq_lineLandauMinimizer_add_gradient (ι := ι) hL j
        (L * N) (sliceSqrt ι L N j *ᵥ ξ)
      refine ⟨siteTransport (towerSize_succ' j).symm χ, ?_⟩
      rw [show towerField ι L (j + 1) N 0 (Pi.single 0 ξ) = _ from
        towerField_zero_single_zero j N ξ, hχ, map_add, ← gradient_siteTransport]
      rfl
    | succ i' =>
      have hij' : (i' : ℕ) + 1 + j = k := by
        simp only [Fin.val_succ] at hij
        omega
      obtain ⟨χ, hχ⟩ := exists_towerField_zero_single_eq hL k (L * N) i' j hij'
        (linkTransport (congrArg (L * ·) (towerSize_succ' (i' : ℕ))) ξ)
      refine ⟨siteTransport (towerSize_succ' k).symm χ, ?_⟩
      rw [show towerField ι L (k + 1) N 0 (Pi.single i'.succ ξ) = _ from
        towerField_zero_single_succ k N i' ξ, hχ, map_add, ← gradient_siteTransport,
        lineLandauMinimizer_sliceSqrt_linkTransport (towerSize_succ' (i' : ℕ)),
        linkTransport_linkTransport, linkTransport_linkTransport]
      rfl

/-- The square-root normalization of a Landau layer: `Sq_j` carries `√(L^j)`, the physical
kernel carries `(√n)⁻¹ n` with `n = L^j`. -/
theorem lineLandauMinimizer_sliceSqrt_eq_landauFluctuationKernel {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (m j : ℕ) [NeZero m]
    (a : (Fin 3 → ZMod m) × κ ⊕ NoncentralFace (Fin 3) L m → ℝ) :
    lineLandauMinimizer (L ^ j) (L * m) 1 (sliceSqrt (Fin 3) L m j *ᵥ (sliceBasis m b *ᵥ a)) =
      fun x ↦ (Real.sqrt ((L ^ j : ℕ) : ℝ))⁻¹ *
        (landauFluctuationKernel (L ^ j) L m j b *ᵥ a) x := by
  funext x
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have ht : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 j
  have hs : √(((L : ℝ) ^ j) ^ 4 / ((L : ℝ) ^ j) ^ Fintype.card (Fin 3)) =
      (Real.sqrt ((L ^ j : ℕ) : ℝ))⁻¹ * ((L ^ j : ℕ) : ℝ) := by
    rw [Fintype.card_fin, Nat.cast_pow,
      show ((L : ℝ) ^ j) ^ 4 / ((L : ℝ) ^ j) ^ 3 = (L : ℝ) ^ j by field_simp]
    have hsq := Real.mul_self_sqrt ht.le
    have hpos := Real.sqrt_pos.2 ht
    field_simp
    linarith [hsq]
  have e : landauFluctuationKernel (L ^ j) L m j b *ᵥ a =
      (((L ^ j : ℕ) : ℝ) • (lineLandauMinimizer (L ^ j) (L * m) 1).toMatrix') *ᵥ
        ((sliceCoordinate (Fin 3) L m * sliceCovarianceRoot (Fin 3) L m j) *ᵥ
          (sliceBasis m b *ᵥ a)) := by
    rw [landauFluctuationKernel, mulVec_mulVec, mulVec_mulVec]
    rfl
  rw [e, smul_mulVec, LinearMap.toMatrix'_mulVec, sliceSqrt, smul_mulVec, map_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hs, mul_assoc]

/-- **The native tower layer is the physical Landau layer up to a gradient**: for odd `L`,
at every scale `j`, depth, terminal side and basis coordinates. -/
theorem exists_towerBasisLayer_eq_towerLandauLayer_add_gradient (hL : Odd L) {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (j : Fin k) (z : TowerBasisIndex (Fin 3) L κ N k → ℝ) :
    ∃ χ : (Fin 3 → ZMod (towerSize L N k)) → ℝ,
      ∀ l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3),
        towerBasisLayer L b k N j z l =
          towerLandauLayer L b k N j z (l.site, l.dir) + gradient (Pi.single · 1) χ l := by
  have hij : ((j.rev : Fin k) : ℕ) + 1 + j = k := by
    rw [Fin.val_rev]
    omega
  obtain ⟨χ, hχ⟩ := exists_towerField_zero_single_eq (ι := Fin 3) hL k N j.rev j hij
    (sliceBasis (towerSize L N j.rev) b *ᵥ fun c ↦ z ⟨j.rev, c⟩)
  refine ⟨χ, fun l ↦ ?_⟩
  rw [show towerBasisLayer L b k N j z = _ from hχ, Pi.add_apply,
    lineLandauMinimizer_eq_linkTransport, linkTransport_linkTransport,
    lineLandauMinimizer_sliceSqrt_eq_landauFluctuationKernel]
  rfl

/-- The fine field of the fluctuations alone is the sum of the physical Landau layers up to a
gradient (QED3_supplement.tex l.4655, `Ã = ∑_j (H_j Sq_j ζ_j)_{L^j}`). -/
theorem exists_towerFieldOfBasis_zero_eq_sum_towerLandauLayer (hL : Odd L)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (k N : ℕ) [NeZero N] (z : TowerBasisIndex (Fin 3) L κ N k → ℝ) :
    ∃ χ : (Fin 3 → ZMod (towerSize L N k)) → ℝ,
      ∀ l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3),
        towerFieldOfBasis (Fin 3) L b k N 0 z l =
          ∑ j, towerLandauLayer L b k N j z (l.site, l.dir) + gradient (Pi.single · 1) χ l := by
  choose χ hχ using fun j ↦ exists_towerBasisLayer_eq_towerLandauLayer_add_gradient hL b k N j z
  refine ⟨∑ j, χ j, fun l ↦ ?_⟩
  have hsum := towerField_zero_eq_sum_single_rev L k N
    (fun i l ↦ towerFluctOfBasis (Fin 3) L b k N z ⟨i, l⟩)
  have e1 : towerFieldOfBasis (Fin 3) L b k N 0 z = ∑ j, towerBasisLayer L b k N j z := hsum
  rw [e1, Finset.sum_apply, map_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hχ j l

/-- **The fine field of the tower at a twisted terminal field in physical layers**
(QED3_supplement.tex l.4651–4656 and the statement of Proposition 6.2, Step 1 (iv)): for odd
`L`, `A_0(A + c, ζ) = L^{-k} c + H_k A + ∑_j ã_j + ∇χ`, the physical layers `ã_j` evaluated at
the basis coordinates of the actual fluctuations. -/
theorem exists_towerField_add_dirConst_eq_add_sum_towerLandauLayer (hL : Odd L) {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (c : Fin 3 → ℝ)
    (ζ : TowerFluct (Fin 3) L N k) :
    ∃ χ : (Fin 3 → ZMod (towerSize L N k)) → ℝ,
      ∀ l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3),
        towerField (Fin 3) L k N (A + fun l ↦ c l.dir) ζ l =
          ((L : ℝ) ^ k)⁻¹ * c l.dir + lineLandauMinimizer L N k A l +
            ∑ j, towerLandauLayer L b k N j
              (towerBasisCoord (Fin 3) L b k N fun c ↦ ζ c.1 c.2) (l.site, l.dir) +
            gradient (Pi.single · 1) χ l := by
  obtain ⟨χ₁, h₁⟩ := exists_towerField_add_dirConst_eq_add_lineLandauMinimizer hL k N A c ζ
  obtain ⟨χ₂, h₂⟩ := exists_towerFieldOfBasis_zero_eq_sum_towerLandauLayer hL b k N
    (towerBasisCoord (Fin 3) L b k N fun c ↦ ζ c.1 c.2)
  have h₃ : towerField (Fin 3) L k N 0 ζ = towerFieldOfBasis (Fin 3) L b k N 0
      (towerBasisCoord (Fin 3) L b k N fun c ↦ ζ c.1 c.2) :=
    (towerFieldOfBasis_towerBasisCoord b hL k N 0 fun c ↦ ζ c.1 c.2).symm
  refine ⟨χ₁ + χ₂, fun l ↦ ?_⟩
  rw [h₁, Pi.add_apply, Pi.add_apply, Pi.add_apply, h₃, h₂ l, map_add, Pi.add_apply]
  ring

end LatticeGauge.Abelian

/-! ### Witness -/

/-- The identity at `L = 3`, one step above a one-site torus, a non-constant terminal field,
a nonzero twist and arbitrary fluctuations; the oddness premise is discharged. -/
example {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (LatticeGauge.Abelian.blockAxialKernel (Fin 3) 3))
    (ζ : LatticeGauge.Abelian.TowerFluct (Fin 3) 3 1 1) :
    ∃ χ : (Fin 3 → ZMod (LatticeGauge.towerSize 3 1 1)) → ℝ,
      ∀ l : LatticeGauge.LatticeLink (Fin 3 → ZMod (LatticeGauge.towerSize 3 1 1)) (Fin 3),
        LatticeGauge.Abelian.towerField (Fin 3) 3 1 1
            ((fun l : LatticeGauge.LatticeLink (Fin 3 → ZMod 1) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) +
              fun l ↦ (![1, 0, 0] : Fin 3 → ℝ) l.dir) ζ l =
          ((3 : ℝ) ^ 1)⁻¹ * (![1, 0, 0] : Fin 3 → ℝ) l.dir +
            LatticeGauge.Abelian.lineLandauMinimizer 3 1 1
              (fun l : LatticeGauge.LatticeLink (Fin 3 → ZMod 1) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) l +
            ∑ j, LatticeGauge.Abelian.towerLandauLayer 3 b 1 1 j
              (LatticeGauge.Abelian.towerBasisCoord (Fin 3) 3 b 1 1 fun c ↦ ζ c.1 c.2)
              (l.site, l.dir) +
            LatticeGauge.Abelian.gradient (Pi.single · 1) χ l := by
  have h := LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_sum_towerLandauLayer
    (by decide : Odd 3) b 1 1
    (fun l : LatticeGauge.LatticeLink (Fin 3 → ZMod 1) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) ![1, 0, 0] ζ
  simpa using h

/-! ### Axiom guards -/

/-- info: 'LatticeGauge.Abelian.towerField_zero_single_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerField_zero_single_zero

/-- info: 'LatticeGauge.Abelian.towerField_zero_single_succ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerField_zero_single_succ

/-- info: 'LatticeGauge.Abelian.towerSize_single_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerSize_single_eq

/-- info: 'LatticeGauge.Abelian.lineLandauMinimizer_sliceSqrt_linkTransport'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.lineLandauMinimizer_sliceSqrt_linkTransport

/-- info: 'LatticeGauge.Abelian.exists_towerField_zero_single_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_towerField_zero_single_eq

/-- info: 'LatticeGauge.Abelian.lineLandauMinimizer_sliceSqrt_eq_landauFluctuationKernel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.lineLandauMinimizer_sliceSqrt_eq_landauFluctuationKernel

/-- info: 'LatticeGauge.Abelian.exists_towerBasisLayer_eq_towerLandauLayer_add_gradient'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_towerBasisLayer_eq_towerLandauLayer_add_gradient

/-- info:
'LatticeGauge.Abelian.exists_towerFieldOfBasis_zero_eq_sum_towerLandauLayer'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_towerFieldOfBasis_zero_eq_sum_towerLandauLayer

/-- info: 'LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_sum_towerLandauLayer'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_sum_towerLandauLayer
