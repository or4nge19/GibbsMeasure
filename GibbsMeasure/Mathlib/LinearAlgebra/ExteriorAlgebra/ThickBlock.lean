/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# Thick blocks of a block-cyclic Berezin integral

A cycle of `N + 1 = (K + 1)(H + 1)` blocks is grouped into `K + 1` **thick blocks** of `H + 1`
consecutive blocks (`thickCut`, `thickEquiv`). After the relabeling to thick blocks the Gaussian
form of a block-cyclic matrix with diagonal crossings is the sum of the forms of the **chain
matrices** of the thick blocks (`chainMatrix`: their blocks and the crossings at their inner
cuts) and of the crossing pairs at the cuts between thick blocks
(`map_relabel_thickEquiv_symm_gaussianForm`). The transfer-matrix form of the Berezin integral on
the cycle of thick blocks (`ExteriorAlgebra.berezin_exp_add_mul_cycle`) then gives the trace
formula with **arbitrary even insertions in the thick blocks**
(`berezin_exp_blockMatrix_add_crossMatrix_mul_thick_eq_trace`, [LP] `eq:slab-trace`):

`∫ e^{G(M)} X₀ ⋯ X_{K+1} = tr ∏_J (𝔗[e^{G(C_J)} X_J] c_J P_J)`,

with the **thick slab fermion matrices** `𝔗[x]_{I I'} = ∫ β_I x ᵗα_{I'}` (`thickSlabMatrix`,
[LP] `eq:slab-fermion-matrix` for a slab of `H + 1` blocks): `β` the upper generators of the first
block and `α` the lower generators of the last block of the thick block. An insertion of a thick
block need not be a product of insertions of its blocks; a polynomial in the fields of a slab of
several steps is such an insertion.

The thick slab fermion matrices of even elements conserve the parity of the crossing modes
(`thickSlabMatrix_eq_zero_of_odd`, `commute_fockParity_thickSlabMatrix`), and the reflection
`Θ x = reverse (pairConj x)` with the blocks in the reverse order (`thickReflect`)
conjugate-transposes them (`thickSlabMatrix_thickReflect`, [LP] `eq:slab-matrix-adjoint`).
The reflection of a chain matrix is the chain matrix of the adjoint blocks in the reverse order
with the conjugate crossings at the mirrored cuts (`reindex_blockRev_chainMatrix_conjTranspose`),
so `𝔗[e^{G(C')} Θ x] = 𝔗[e^{G(C)} x]ᴴ`
(`thickSlabMatrix_exp_gaussianForm_chainMatrix_reflect`).
An antiperiodic seam at the last inner cut of a thick block is the substitution `ψ ↦ -ψ` on its
last block (`lastSign`): `𝔗[e^{G(C_seam)} x] = 𝔗[e^{G(C)} σ x] P` with the closing parity `P`
(`thickSlabMatrix_exp_gaussianForm_seam`), so the seam joins the closing parity when the
insertion does not involve the last block.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-fermion-matrix`, `eq:slab-matrix-adjoint`, `eq:slab-trace`.
-/

@[expose] public section

open Module Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [LinearOrder κ] {N K H : ℕ}

/-- **The block `b` of the thick block `J`** among `N + 1 = (K + 1)(H + 1)` blocks:
`(H + 1) J + b`. -/
def thickCut (h : N + 1 = (K + 1) * (H + 1)) (J : Fin (K + 1)) (b : Fin (H + 1)) : Fin (N + 1) :=
  Fin.cast h.symm (finProdFinEquiv (J, b))

theorem val_thickCut (h : N + 1 = (K + 1) * (H + 1)) (J : Fin (K + 1)) (b : Fin (H + 1)) :
    (thickCut h J b : ℕ) = b + (H + 1) * J :=
  rfl

theorem thickCut_injective (h : N + 1 = (K + 1) * (H + 1)) {J J' : Fin (K + 1)}
    {b b' : Fin (H + 1)} (he : thickCut h J b = thickCut h J' b') : J = J' ∧ b = b' := by
  have := (finProdFinEquiv.injective (Fin.cast_injective h.symm he))
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The cuts of the cycle: inside a thick block the next block, after its last block the first
block of the next thick block. -/
theorem finRotate_thickCut (h : N + 1 = (K + 1) * (H + 1)) (J : Fin (K + 1)) (b : Fin (H + 1)) :
    finRotate (N + 1) (thickCut h J b) =
      if b = Fin.last H then thickCut h (finRotate (K + 1) J) 0
      else thickCut h J (finRotate (H + 1) b) := by
  have hb := b.isLt
  have hJ := J.isLt
  have hN : N = H + (H + 1) * K := by
    have := h; rw [Nat.add_mul, one_mul, Nat.mul_comm] at this; omega
  have hlast : thickCut h J b = Fin.last N ↔ b = Fin.last H ∧ J = Fin.last K := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, val_thickCut, Fin.val_last, Fin.val_last,
      Fin.val_last, hN]
    constructor
    · intro h1
      have : (J : ℕ) = K := by
        by_contra hne
        have : (J : ℕ) + 1 ≤ K := by omega
        nlinarith
      refine ⟨?_, this⟩
      rw [this] at h1
      omega
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  simp only [finRotate_apply]
  split_ifs with hl
  · subst hl
    apply Fin.ext
    rw [Fin.val_add_one, val_thickCut, val_thickCut, Fin.val_add_one]
    by_cases hJl : J = Fin.last K
    · rw [ite_eq_left (hlast.2 ⟨rfl, hJl⟩), ite_eq_left hJl]
      simp
    · rw [ite_eq_right (fun h' ↦ hJl (hlast.1 h').2), ite_eq_right hJl]
      simp only [Fin.val_last, Fin.val_zero]
      ring
  · apply Fin.ext
    rw [Fin.val_add_one, val_thickCut, val_thickCut, Fin.val_add_one,
      ite_eq_right (fun h' ↦ hl (hlast.1 h').1), ite_eq_right hl]
    ring

theorem sum_thickCut {M : Type*} [AddCommMonoid M] (h : N + 1 = (K + 1) * (H + 1))
    (f : Fin (N + 1) → M) : ∑ j, f j = ∑ J, ∑ b, f (thickCut h J b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (finProdFinEquiv.trans (finCongr h.symm)) _ _ fun _ ↦ rfl).symm

variable (κ) in
/-- **The blocks grouped into thick blocks**: `(J, (b, a)) ↦ ((H + 1) J + b, a)`. -/
def thickEquiv (h : N + 1 = (K + 1) * (H + 1)) :
    Fin (K + 1) ×ₗ (Fin (H + 1) ×ₗ κ) ≃ Fin (N + 1) ×ₗ κ :=
  ofLex.trans (((Equiv.refl _).prodCongr ofLex).trans ((Equiv.prodAssoc _ _ _).symm.trans
    (((finProdFinEquiv.trans (finCongr h.symm)).prodCongr (Equiv.refl κ)).trans toLex)))

omit [Fintype κ] [LinearOrder κ] in
@[simp]
theorem thickEquiv_apply (h : N + 1 = (K + 1) * (H + 1)) (J : Fin (K + 1)) (b : Fin (H + 1))
    (a : κ) : thickEquiv κ h (toLex (J, toLex (b, a))) = toLex (thickCut h J b, a) :=
  rfl

omit [Fintype κ] [LinearOrder κ] in
@[simp]
theorem thickEquiv_symm_apply (h : N + 1 = (K + 1) * (H + 1)) (J : Fin (K + 1))
    (b : Fin (H + 1)) (a : κ) :
    (thickEquiv κ h).symm (toLex (thickCut h J b, a)) = toLex (J, toLex (b, a)) := by
  rw [Equiv.symm_apply_eq, thickEquiv_apply]

omit [Fintype κ] in
/-- **The relabeling to thick blocks** carries the block `(H + 1) J + b` to the block `b` of the
thick block `J`. -/
theorem relabel_thickEquiv_symm_comp_blockEmb [Finite κ] (h : N + 1 = (K + 1) * (H + 1))
    (J : Fin (K + 1)) (b : Fin (H + 1)) :
    (relabel (R := R) (thickEquiv κ h).symm).toLinearMap ∘ₗ blockEmb (thickCut h J b) =
      blockEmb J ∘ₗ blockEmb b := by
  have : Finite (κ ×ₗ Fin 2) := inferInstanceAs (Finite (κ × Fin 2))
  refine LinearMap.pi_ext fun q r ↦ ?_
  obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective q
  simp [blockEmb_single, relabel_single]

omit [Fintype κ] in
theorem relabel_thickEquiv_symm_blockEmb [Finite κ] (h : N + 1 = (K + 1) * (H + 1))
    (J : Fin (K + 1)) (b : Fin (H + 1)) (v : κ ×ₗ Fin 2 → R) :
    relabel (R := R) (thickEquiv κ h).symm (blockEmb (thickCut h J b) v) =
      blockEmb J (blockEmb b v) :=
  LinearMap.congr_fun (relabel_thickEquiv_symm_comp_blockEmb h J b) v

omit [Fintype κ] in
theorem map_relabel_thickEquiv_symm_map_blockEmb [Finite κ] (h : N + 1 = (K + 1) * (H + 1))
    (J : Fin (K + 1)) (b : Fin (H + 1)) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    map (relabel (R := R) (thickEquiv κ h).symm).toLinearMap (map (blockEmb (thickCut h J b)) x) =
      map (blockEmb J) (map (blockEmb b) x) := by
  rw [← AlgHom.comp_apply, map_comp_map, relabel_thickEquiv_symm_comp_blockEmb, ← map_comp_map,
    AlgHom.comp_apply]

/-- **The chain matrix of a thick block**: its blocks and the crossings at its inner cuts. -/
noncomputable def chainMatrix (A : Fin (H + 1) → Matrix κ κ R) (c : Fin (H + 1) → κ ×ₗ Fin 2 → R) :
    Matrix (Fin (H + 1) ×ₗ κ) (Fin (H + 1) ×ₗ κ) R :=
  blockMatrix A + ∑ b, crossMatrix b (fun m ↦ if b = Fin.last H then 0 else c b m)

/-- **The block-cyclic Gaussian form in thick blocks**: the forms of the chain matrices of the
thick blocks and the crossing pairs at the cuts between thick blocks. -/
theorem map_relabel_thickEquiv_symm_gaussianForm (h : N + 1 = (K + 1) * (H + 1))
    (A : Fin (N + 1) → Matrix κ κ R) (c : Fin (N + 1) → κ ×ₗ Fin 2 → R) :
    map (relabel (R := R) (thickEquiv κ h).symm).toLinearMap
        (gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j))) =
      ∑ J, map (blockEmb J) (gaussianForm (chainMatrix (fun b ↦ A (thickCut h J b))
        (fun b ↦ c (thickCut h J b)))) +
      ∑ J, ∑ m, c (thickCut h J (Fin.last H)) m •
        (ι R (blockEmb J (blockEmb (Fin.last H) (loGenerator m))) *
          ι R (blockEmb (finRotate (K + 1) J) (blockEmb 0 (upGenerator m)))) := by
  rw [gaussianForm_blockMatrix_add_crossMatrix]
  simp only [chainMatrix, gaussianForm_blockMatrix_add_crossMatrix, map_add, map_sum, map_smul,
    map_mul, map_apply_ι, LinearEquiv.coe_coe]
  rw [sum_thickCut h, sum_thickCut h (fun j ↦ ∑ m, c j m • _)]
  simp only [map_relabel_thickEquiv_symm_map_blockEmb, relabel_thickEquiv_symm_blockEmb,
    finRotate_thickCut]
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hb (b : Fin (H + 1)) : ∑ m, c (thickCut h J b) m •
      (ι R (blockEmb J (blockEmb b (loGenerator (R := R) m))) *
        ι R (relabel (R := R) (thickEquiv κ h).symm
          (blockEmb (if b = Fin.last H then thickCut h (finRotate (K + 1) J) 0
            else thickCut h J (finRotate (H + 1) b)) (upGenerator (R := R) m)))) =
      ∑ m, (if b = Fin.last H then 0 else c (thickCut h J b) m) •
        (ι R (blockEmb J (blockEmb b (loGenerator m))) *
          ι R (blockEmb J (blockEmb (finRotate (H + 1) b) (upGenerator m)))) +
      if b = Fin.last H then ∑ m, c (thickCut h J (Fin.last H)) m •
        (ι R (blockEmb J (blockEmb (Fin.last H) (loGenerator m))) *
          ι R (blockEmb (finRotate (K + 1) J) (blockEmb 0 (upGenerator m)))) else 0 := by
    split_ifs with hl
    · subst hl
      simp [relabel_thickEquiv_symm_blockEmb]
    · simp [relabel_thickEquiv_symm_blockEmb]
  simp only [hb, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The slab fermion matrix of a thick block** ([LP] `eq:slab-fermion-matrix` for a slab of
`H + 1` blocks): `𝔗[x]_{I I'} = ∫ β_I x ᵗα_{I'}`, with the upper generators `β` of its first block
and the lower generators `α` of its last block. -/
noncomputable def thickSlabMatrix (x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)) :
    Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R :=
  Matrix.of fun I I' ↦ berezin (Pi.basisFun R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2))
    ((I.sort.map fun m ↦ ι R (blockEmb 0 (upGenerator m))).prod * x *
      CliffordAlgebra.reverse
        ((I'.sort.map fun m ↦ ι R (blockEmb (Fin.last H) (loGenerator m))).prod))

theorem thickSlabMatrix_apply (x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R))
    (I I' : Finset (κ ×ₗ Fin 2)) :
    thickSlabMatrix x I I' = berezin (Pi.basisFun R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2))
      ((I.sort.map fun m ↦ ι R (blockEmb 0 (upGenerator m))).prod * x *
        CliffordAlgebra.reverse
          ((I'.sort.map fun m ↦ ι R (blockEmb (Fin.last H) (loGenerator m))).prod)) :=
  rfl

/-! ### The antiperiodic seam inside a thick block -/

section Seam

variable (R) in
/-- The sign of the block `i` of `H + 2` blocks: `-1` on the last block. -/
def blockSgn (i : Fin (H + 1 + 1)) : R := if i = Fin.last (H + 1) then -1 else 1

theorem blockSgn_mul_self (i : Fin (H + 1 + 1)) : blockSgn R i * blockSgn R i = 1 := by
  rw [blockSgn]
  split_ifs <;> simp

variable (R κ H) in
/-- **The sign of the generators of the last block** of a thick block of `H + 2` blocks. -/
noncomputable def lastSign : Matrix (Fin (H + 1 + 1) ×ₗ κ) (Fin (H + 1 + 1) ×ₗ κ) R :=
  diagonal fun x ↦ blockSgn R (ofLex x).1

theorem lastSign_mul_self : lastSign R κ H * lastSign R κ H = 1 := by
  rw [lastSign, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun x ↦ blockSgn_mul_self _)

theorem det_lastSign_mul_det_lastSign :
    (lastSign R κ H).det * (lastSign R κ H).det = 1 := by
  rw [← det_mul, lastSign_mul_self, det_one]

omit [Fintype κ] in
theorem lastSign_transpose : (lastSign R κ H)ᵀ = lastSign R κ H :=
  diagonal_transpose _

omit [Fintype κ] in
theorem diagonal_mul_single_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → R)
    (i j : ι) (x : R) : diagonal d * single i j x * diagonal d = single i j (d i * x * d j) := by
  ext p q
  simp only [mul_diagonal, diagonal_mul, single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    ring
  · simp

/-- **The sign of the last block scales the crossings at a cut** by the product of the signs of
the two blocks of the cut. -/
theorem lastSign_mul_crossMatrix_mul (j : Fin (H + 1 + 1)) (c : κ ×ₗ Fin 2 → R) :
    lastSign R κ H * crossMatrix j c * (lastSign R κ H)ᵀ =
      crossMatrix j (fun m ↦ blockSgn R j * blockSgn R (finRotate (H + 1 + 1) j) * c m) := by
  rw [lastSign_transpose, lastSign]
  simp only [crossMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, diagonal_mul_single_mul_diagonal, ofLex_toLex]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_single]
  congr 2 <;> ring

theorem lastSign_mul_blockMatrix_mul (A : Fin (H + 1 + 1) → Matrix κ κ R) :
    lastSign R κ H * blockMatrix A * (lastSign R κ H)ᵀ = blockMatrix A := by
  rw [lastSign_transpose, lastSign]
  simp only [blockMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    diagonal_mul_single_mul_diagonal, ofLex_toLex, mul_one, blockSgn_mul_self]

/-- **The antiperiodic seam at the last inner cut of a chain**: conjugating by the sign of the
last block negates the crossings at the cut before it. -/
theorem lastSign_mul_chainMatrix_mul (A : Fin (H + 1 + 1) → Matrix κ κ R)
    (c : Fin (H + 1 + 1) → κ ×ₗ Fin 2 → R) :
    lastSign R κ H * chainMatrix A c * (lastSign R κ H)ᵀ =
      chainMatrix A (Function.update c (Fin.last H).castSucc (-c (Fin.last H).castSucc)) := by
  have hlast (i : Fin (H + 1 + 1)) : finRotate (H + 1 + 1) i = Fin.last (H + 1) ↔
      i = (Fin.last H).castSucc := by
    rw [finRotate_apply, Fin.ext_iff, Fin.ext_iff, Fin.val_add_one]
    split_ifs with hi
    · simp only [Fin.val_last, Fin.val_castSucc]
      rw [Fin.ext_iff, Fin.val_last] at hi
      omega
    · simp only [Fin.val_last, Fin.val_castSucc]
      omega
  rw [chainMatrix, chainMatrix, Matrix.mul_add, Matrix.add_mul, lastSign_mul_blockMatrix_mul,
    Finset.mul_sum, Finset.sum_mul]
  simp only [lastSign_mul_crossMatrix_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ congrArg _ (funext fun m ↦ ?_)
  by_cases hb : b = Fin.last (H + 1)
  · simp [hb]
  · by_cases hc : b = (Fin.last H).castSucc
    · subst hc
      simp [blockSgn, hb, (hlast _).2 rfl]
    · have h' := (hlast b).not.2 hc
      rw [finRotate_apply] at h'
      simp [blockSgn, hb, h', Function.update_of_ne hc]

theorem pairMap_lastSign_blockEmb (b : Fin (H + 1 + 1)) (v : κ ×ₗ Fin 2 → R) :
    pairMap (lastSign R κ H) (lastSign R κ H) (blockEmb b v) = blockSgn R b • blockEmb b v := by
  have : Finite (κ ×ₗ Fin 2) := inferInstanceAs (Finite (κ × Fin 2))
  have h : pairMap (lastSign R κ H) (lastSign R κ H) ∘ₗ blockEmb b =
      blockSgn R b • blockEmb (R := R) (κ := κ) b := by
    refine LinearMap.pi_ext fun q r ↦ ?_
    obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective q
    have hs : (Pi.single (toLex (toLex (b, a), ε)) r : (Fin (H + 1 + 1) ×ₗ κ) ×ₗ Fin 2 → R) =
        r • Pi.single (toLex (toLex (b, a), ε)) 1 := by
      ext p
      simp [Pi.single_apply]
    simp only [LinearMap.comp_apply, blockEmb_single, ofLex_toLex, LinearMap.smul_apply, hs,
      map_smul]
    fin_cases ε
    · simp [pairMap_single_zero, lastSign, diagonal_apply, smul_smul, mul_comm]
    · simp [pairMap_single_one, lastSign, diagonal_apply, smul_smul, mul_comm]
  exact LinearMap.congr_fun h v

variable [Algebra ℚ R] in
/-- **The antiperiodic seam inside a thick block**: negating the crossings at the cut before the
last block of the chain is the substitution `ψ ↦ -ψ` on the last block, which leaves the upper
boundary modes and negates the lower boundary modes: `𝔗[e^{G(C_seam)} x] = 𝔗[e^{G(C)} σ x] P`. -/
theorem thickSlabMatrix_exp_gaussianForm_seam (A : Fin (H + 1 + 1) → Matrix κ κ R)
    (c : Fin (H + 1 + 1) → κ ×ₗ Fin 2 → R)
    (x : ExteriorAlgebra R ((Fin (H + 1 + 1) ×ₗ κ) ×ₗ Fin 2 → R)) :
    thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix A
        (Function.update c (Fin.last H).castSucc (-c (Fin.last H).castSucc)))) * x) =
      thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix A c)) *
        map (pairMap (lastSign R κ H) (lastSign R κ H)) x) * fockParity := by
  set φ := pairMap (lastSign R κ H) (lastSign R κ H)
  have hφφ (y : ExteriorAlgebra R ((Fin (H + 1 + 1) ×ₗ κ) ×ₗ Fin 2 → R)) :
      map φ (map φ y) = y := by
    rw [← AlgHom.comp_apply, map_comp_map, pairMap_comp_pairMap, lastSign_mul_self,
      pairMap_one_one, map_id, AlgHom.id_apply]
  have hnil : IsNilpotent (gaussianForm (chainMatrix A c)) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  have hG : gaussianForm (chainMatrix A
      (Function.update c (Fin.last H).castSucc (-c (Fin.last H).castSucc))) =
        map φ (gaussianForm (chainMatrix A c)) := by
    rw [map_pairMap_gaussianForm, lastSign_mul_chainMatrix_mul]
  have h0 : blockSgn R (0 : Fin (H + 1 + 1)) = 1 := by
    rw [blockSgn, ite_eq_right (Fin.ext_iff.not.2 (by simp))]
  have hL : blockSgn R (Fin.last (H + 1)) = -1 := by rw [blockSgn, ite_eq_left rfl]
  have hφb (b : Fin (H + 1 + 1)) (v : κ ×ₗ Fin 2 → R) :
      φ (blockEmb b v) = blockSgn R b • blockEmb b v := pairMap_lastSign_blockEmb b v
  have hu (I : Finset (κ ×ₗ Fin 2)) : map φ ((I.sort.map fun m ↦
      ι R (blockEmb (N := H + 1) (κ := κ) 0 (upGenerator (R := R) m))).prod) =
        (I.sort.map fun m ↦ ι R (blockEmb (N := H + 1) (κ := κ) 0 (upGenerator m))).prod := by
    simp only [map_list_prod, List.map_map, Function.comp_def, map_apply_ι, hφb, h0, one_smul]
  have hl (I : Finset (κ ×ₗ Fin 2)) : map φ ((I.sort.map fun m ↦
      ι R (blockEmb (N := H + 1) (κ := κ) (Fin.last (H + 1)) (loGenerator (R := R) m))).prod) =
        (-1 : R) ^ I.card • (I.sort.map fun m ↦
          ι R (blockEmb (N := H + 1) (κ := κ) (Fin.last (H + 1)) (loGenerator m))).prod := by
    simp only [map_list_prod, List.map_map, Function.comp_def, map_apply_ι, hφb, hL,
      neg_one_smul, map_neg]
    rw [← Finset.length_sort (· ≤ ·)]
    generalize I.sort (· ≤ ·) = l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
        mul_smul_comm, neg_mul, smul_neg, ← neg_smul, pow_succ, mul_neg_one]
  ext I I'
  rw [Matrix.mul_apply]
  simp only [fockParity, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [thickSlabMatrix_apply, thickSlabMatrix_apply, hG, ← IsNilpotent.map_exp hnil]
  set u := (I.sort.map fun m ↦
    ι R (blockEmb (N := H + 1) (κ := κ) 0 (upGenerator (R := R) m))).prod
  set v := (I'.sort.map fun m ↦
    ι R (blockEmb (N := H + 1) (κ := κ) (Fin.last (H + 1)) (loGenerator (R := R) m))).prod
  set E := IsNilpotent.exp (gaussianForm (chainMatrix A c))
  have key : map φ (u * (E * map φ x) * CliffordAlgebra.reverse v) =
      (-1 : R) ^ I'.card • (u * (map φ E * x) * CliffordAlgebra.reverse v) := by
    rw [map_mul, map_mul, map_mul, hu, hφφ, map_reverse, hl, map_smul, mul_smul_comm]
  have hpow : ((-1 : R) ^ I'.card) * (-1) ^ I'.card = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h2 : u * (map φ E * x) * CliffordAlgebra.reverse v =
      (-1 : R) ^ I'.card • map φ (u * (E * map φ x) * CliffordAlgebra.reverse v) := by
    rw [key, smul_smul, hpow, one_smul]
  rw [h2, map_smul, berezin_map_pairMap, det_lastSign_mul_det_lastSign, one_mul, smul_eq_mul,
    mul_comm]

end Seam

variable [Algebra ℚ R]

/-- **The transfer-matrix form of a block-cyclic Berezin integral with insertions in thick
blocks** ([LP] `eq:slab-trace`, `eq:slab-fermion-matrix` for slabs of `H + 1` blocks): grouping
`N + 1 = (K + 1)(H + 1)` blocks into `K + 1` thick blocks, the Gaussian of the block-cyclic
matrix times even insertions `X_J` of the thick blocks integrates to
`∑_I (∏_J c_{J, I_J}) (-1)^{|I_last|} ∏_J 𝔗[e^{G(C_J)} X_J]_{I_{J-1}, I_J}`, the sum over the
crossing modes at the cuts between thick blocks, `C_J` the chain matrix of the thick block `J`. -/
theorem berezin_exp_blockMatrix_add_crossMatrix_mul_thick (h : N + 1 = (K + 1) * (H + 1))
    (A : Fin (N + 1) → Matrix κ κ R) (c : Fin (N + 1) → κ ×ₗ Fin 2 → R)
    (X : Fin (K + 1) → ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R))
    (hX : ∀ J, X J ∈ CliffordAlgebra.even (0 : QuadraticForm R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R))) :
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j))) *
          map (relabel (thickEquiv κ h)).toLinearMap
            (List.ofFn fun J ↦ map (blockEmb J) (X J)).prod) =
      ∑ I : Fin (K + 1) → Finset (κ ×ₗ Fin 2), (∏ J, ∏ m ∈ I J, c (thickCut h J (Fin.last H)) m) *
        (-1) ^ (I (Fin.last K)).card *
          ∏ J, thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
            (fun b ↦ A (thickCut h J b)) (fun b ↦ c (thickCut h J b)))) * X J)
            (I ((finRotate (K + 1)).symm J)) (I J) := by
  have hnil : IsNilpotent (gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j))) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  have hid : ∀ y : ExteriorAlgebra R ((Fin (K + 1) ×ₗ (Fin (H + 1) ×ₗ κ)) ×ₗ Fin 2 → R),
      map (relabel (R := R) (thickEquiv κ h).symm).toLinearMap
        (map (relabel (thickEquiv κ h)).toLinearMap y) = y := fun y ↦ by
    rw [← AlgHom.comp_apply, map_comp_map]
    have : (relabel (R := R) (thickEquiv κ h).symm).toLinearMap ∘ₗ
        (relabel (thickEquiv κ h)).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ relabel_symm_apply_relabel (R := R) (thickEquiv κ h) v
    rw [this, map_id, AlgHom.id_apply]
  have key := berezin_map_relabel (R := R) (thickEquiv κ h).symm
    (IsNilpotent.exp (gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j))) *
      map (relabel (thickEquiv κ h)).toLinearMap (List.ofFn fun J ↦ map (blockEmb J) (X J)).prod)
  rw [← key, map_mul, IsNilpotent.map_exp hnil, map_relabel_thickEquiv_symm_gaussianForm, hid]
  exact berezin_exp_add_mul_cycle (fun J ↦ gaussianForm (chainMatrix (fun b ↦ A (thickCut h J b))
    (fun b ↦ c (thickCut h J b)))) (fun J ↦ gaussianForm_mem_exteriorPower _) X hX
    (fun J m ↦ c (thickCut h J (Fin.last H)) m) (fun _ m ↦ blockEmb (Fin.last H) (loGenerator m))
    (fun _ m ↦ blockEmb 0 (upGenerator m))

/-- **The trace formula with insertions in thick blocks** ([LP] `eq:slab-trace` for slabs of
`H + 1` blocks): `∫ e^{G(M)} X₀ ⋯ X_K = tr ∏_J (𝔗[e^{G(C_J)} X_J] c_J P_J)`, the thick slab
fermion matrices, the diagonal weights of the crossings between thick blocks, and the closing
parity at the last cut. -/
theorem berezin_exp_blockMatrix_add_crossMatrix_mul_thick_eq_trace
    (h : N + 1 = (K + 2) * (H + 1)) (A : Fin (N + 1) → Matrix κ κ R)
    (c : Fin (N + 1) → κ ×ₗ Fin 2 → R)
    (X : Fin (K + 2) → ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R))
    (hX : ∀ J, X J ∈ CliffordAlgebra.even (0 : QuadraticForm R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R))) :
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j))) *
          map (relabel (thickEquiv κ h)).toLinearMap
            (List.ofFn fun J ↦ map (blockEmb J) (X J)).prod) =
      trace (List.ofFn fun J ↦ thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
          (fun b ↦ A (thickCut h J b)) (fun b ↦ c (thickCut h J b)))) * X J) *
        fockWeight (c (thickCut h J (Fin.last H))) *
        (if J = Fin.last (K + 1) then fockParity else 1)).prod := by
  rw [berezin_exp_blockMatrix_add_crossMatrix_mul_thick (K := K + 1) h A c X hX,
    trace_list_ofFn_prod,
    ← (Equiv.arrowCongr (finRotate (K + 2)).symm (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply,
    id_eq, Equiv.apply_symm_apply]
  have hM (J : Fin (K + 2)) (I I' : Finset (κ ×ₗ Fin 2)) :
      (thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
          (fun b ↦ A (thickCut h J b)) (fun b ↦ c (thickCut h J b)))) * X J) *
        fockWeight (c (thickCut h J (Fin.last H))) *
        (if J = Fin.last (K + 1) then fockParity else 1) :
        Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R) I I' =
      thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
          (fun b ↦ A (thickCut h J b)) (fun b ↦ c (thickCut h J b)))) * X J) I I' *
        (∏ m ∈ I', c (thickCut h J (Fin.last H)) m) *
        (if J = Fin.last (K + 1) then (-1) ^ I'.card else 1) := by
    split_ifs <;> simp [fockWeight, fockParity, mul_diagonal]
  simp only [hM, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' Finset.univ (Fin.last (K + 1))]
  simp only [Finset.mem_univ, ite_true]
  ring

/-! ### Parity -/

omit [Algebra ℚ R] in
theorem involute_list_prod_map_ι {M : Type*} [AddCommGroup M] [Module R M] (l : List M) :
    CliffordAlgebra.involute ((l.map fun v ↦ ι R v).prod : ExteriorAlgebra R M) =
      (-1 : R) ^ l.length • (l.map fun v ↦ ι R v).prod := by
  exact CliffordAlgebra.involute_prod_map_ι (Q := (0 : QuadraticForm R M)) l

/-- **Parity of the thick slab fermion matrix** of an even element: `𝔗[x]_{I I'} = 0` when
`|I| + |I'|` is odd. -/
theorem thickSlabMatrix_eq_zero_of_odd {x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)))
    {I I' : Finset (κ ×ₗ Fin 2)} (h : Odd (I.card + I'.card)) : thickSlabMatrix x I I' = 0 := by
  have hE : CliffordAlgebra.involute x = x := by
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
    exact CliffordAlgebra.involute_eq_of_mem_even hx
  set u := (I.sort.map fun m ↦ ι R (blockEmb (N := H) (κ := κ) 0 (upGenerator (R := R) m))).prod
  set v := (I'.sort.map fun m ↦
    ι R (blockEmb (N := H) (κ := κ) (Fin.last H) (loGenerator (R := R) m))).prod
  have hu : CliffordAlgebra.involute u = (-1 : R) ^ I.card • u := by
    have := involute_list_prod_map_ι (R := R)
      (I.sort.map fun m ↦ blockEmb (N := H) (κ := κ) 0 (upGenerator (R := R) m))
    simpa only [List.map_map, Function.comp_def, List.length_map, Finset.length_sort] using this
  have hv : CliffordAlgebra.involute v = (-1 : R) ^ I'.card • v := by
    have := involute_list_prod_map_ι (R := R)
      (I'.sort.map fun m ↦ blockEmb (N := H) (κ := κ) (Fin.last H) (loGenerator (R := R) m))
    simpa only [List.map_map, Function.comp_def, List.length_map, Finset.length_sort] using this
  set y := u * x * CliffordAlgebra.reverse v
  have hy : CliffordAlgebra.involute y = (-1 : R) ^ (I.card + I'.card) • y := by
    simp only [y, map_mul, hE, hu, ← CliffordAlgebra.reverse_involute, hv, map_smul, pow_add,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]
  have hc : (-1 : R) ^ Fintype.card ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2) = 1 := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
    exact Even.neg_one_pow ⟨Fintype.card (Fin (H + 1) ×ₗ κ), by ring⟩
  have hb := berezin_involute (Pi.basisFun R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2)) y
  rw [hy, map_smul, h.neg_one_pow, hc, neg_one_smul, one_mul, neg_eq_iff_add_eq_zero,
    ← two_mul] at hb
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  change berezin (Pi.basisFun R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2)) y = 0
  rw [← one_mul (berezin _ y), ← h2, mul_assoc, hb, mul_zero]

/-- **The parity of the crossing modes is conserved** by the thick slab fermion matrices of even
elements. -/
theorem commute_fockParity_thickSlabMatrix
    {x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R))) :
    Commute (fockParity : Matrix (Finset (κ ×ₗ Fin 2)) _ R) (thickSlabMatrix x) := by
  ext I I'
  simp only [fockParity, diagonal_mul, mul_diagonal]
  by_cases h : Odd (I.card + I'.card)
  · rw [thickSlabMatrix_eq_zero_of_odd hx h, mul_zero, zero_mul]
  · rw [Nat.not_odd_iff_even, Nat.even_add] at h
    rcases Nat.even_or_odd I.card with h1 | h1
    · rw [h1.neg_one_pow, (h.1 h1).neg_one_pow, one_mul, mul_one]
    · rw [h1.neg_one_pow, (Nat.not_even_iff_odd.1 fun h2 ↦ (Nat.not_even_iff_odd.2 h1)
        (h.2 h2)).neg_one_pow, neg_one_mul, mul_neg_one]

/-! ### The reflection of a thick block -/

section Star

variable [StarRing R]

variable (κ H) in
/-- **The reversal of the blocks of a thick block**: `(b, a) ↦ (H - b, a)`. -/
def blockRev : Fin (H + 1) ×ₗ κ ≃ Fin (H + 1) ×ₗ κ :=
  ofLex.trans ((Fin.revPerm.prodCongr (Equiv.refl κ)).trans toLex)

omit [Fintype κ] [LinearOrder κ] in
@[simp]
theorem blockRev_apply (b : Fin (H + 1)) (a : κ) :
    blockRev κ H (toLex (b, a)) = toLex (b.rev, a) :=
  rfl

omit [Fintype κ] [Algebra ℚ R] [StarRing R] in
theorem relabel_blockRev_blockEmb [Finite κ] (b : Fin (H + 1)) (v : κ ×ₗ Fin 2 → R) :
    relabel (blockRev κ H) (blockEmb b v) = blockEmb b.rev v := by
  have : Finite (κ ×ₗ Fin 2) := inferInstanceAs (Finite (κ × Fin 2))
  have : (relabel (R := R) (blockRev κ H)).toLinearMap ∘ₗ blockEmb b = blockEmb b.rev :=
    LinearMap.pi_ext fun q r ↦ by
      obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective q
      simp [blockEmb_single, relabel_single]
  exact LinearMap.congr_fun this v

omit [Fintype κ] [LinearOrder κ] [Algebra ℚ R] in
theorem pairConj_blockEmb (b : Fin (H + 1)) (v : κ ×ₗ Fin 2 → R) :
    pairConj (blockEmb b v) = blockEmb b (pairConj v) := by
  ext p
  simp only [pairConj, blockEmb, LinearMap.coe_mk, AddHom.coe_mk, ofLex_toLex]
  by_cases hb : (ofLex (ofLex p).1).1 = b <;> simp [hb]

/-- **The reflection of a thick block**: `Θ x = reverse (pairConj x)`, with the blocks in the
reverse order. -/
noncomputable def thickReflect (x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)) :
    ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R) :=
  map (relabel (blockRev κ H)).toLinearMap (CliffordAlgebra.reverse (mapSemilinear pairConj x))

omit [Algebra ℚ R] in
/-- **[LP] `eq:slab-matrix-adjoint` for a thick block**: the reflection conjugate-transposes the
thick slab fermion matrix, `𝔗[Θ x] = 𝔗[x]ᴴ`. -/
theorem thickSlabMatrix_thickReflect (x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)) :
    thickSlabMatrix (thickReflect x) = (thickSlabMatrix x)ᴴ := by
  ext I I'
  rw [conjTranspose_apply, thickSlabMatrix_apply, thickSlabMatrix_apply]
  set u := fun I : Finset (κ ×ₗ Fin 2) ↦ (I.sort.map fun m ↦
    ι R (blockEmb (N := H) (κ := κ) 0 (upGenerator (R := R) m))).prod
  set v := fun I : Finset (κ ×ₗ Fin 2) ↦ (I.sort.map fun m ↦
    ι R (blockEmb (N := H) (κ := κ) (Fin.last H) (loGenerator (R := R) m))).prod
  set ρ := (relabel (R := R) (blockRev κ H)).toLinearMap
  have hv (I : Finset (κ ×ₗ Fin 2)) : map ρ (mapSemilinear pairConj (v I)) = u I := by
    simp only [v, u, ρ, map_list_prod, List.map_map, Function.comp_def, mapSemilinear_ι,
      map_apply_ι, pairConj_blockEmb, pairConj_loGenerator, LinearEquiv.coe_coe,
      relabel_blockRev_blockEmb, Fin.rev_last]
  have hu (I : Finset (κ ×ₗ Fin 2)) : map ρ (mapSemilinear pairConj (u I)) = v I := by
    simp only [v, u, ρ, map_list_prod, List.map_map, Function.comp_def, mapSemilinear_ι,
      map_apply_ι, pairConj_blockEmb, pairConj_upGenerator, LinearEquiv.coe_coe,
      relabel_blockRev_blockEmb, Fin.rev_zero]
  have hΦ : map ρ (CliffordAlgebra.reverse (mapSemilinear pairConj
      (u I' * x * CliffordAlgebra.reverse (v I)))) =
        u I * thickReflect x * CliffordAlgebra.reverse (v I') := by
    have hm : mapSemilinear pairConj (u I' * x * CliffordAlgebra.reverse (v I)) =
        mapSemilinear pairConj (u I') * mapSemilinear pairConj x *
          mapSemilinear pairConj (CliffordAlgebra.reverse (v I)) := by
      simp only [map_mul]
    rw [hm, mapSemilinear_reverse, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse_reverse, map_mul, map_mul, hv,
      map_reverse ρ (mapSemilinear pairConj (u I')), hu, thickReflect, mul_assoc]
  rw [← hΦ, berezin_map_relabel, berezin_reverse_mapSemilinear_pairConj]

omit [Fintype κ] [LinearOrder κ] [Algebra ℚ R] [StarRing R] in
theorem finRotate_rev_finRotate_rev (j : Fin (H + 1)) :
    finRotate (H + 1) (finRotate (H + 1) j).rev = j.rev := by
  have hj := j.isLt
  ext
  rw [finRotate_apply, finRotate_apply, Fin.val_add_one, Fin.val_rev]
  by_cases h1 : j = Fin.last H
  · subst h1
    have h2 : (Fin.last H + 1 : Fin (H + 1)).rev = Fin.last H := by
      ext
      rw [Fin.val_rev, Fin.val_add_one, ite_eq_left rfl, Fin.val_last]
      omega
    rw [h2, ite_eq_left rfl, Fin.val_rev, Fin.val_last]
    omega
  · have h3 : (j + 1 : Fin (H + 1)).rev ≠ Fin.last H := by
      rw [Ne, Fin.ext_iff, Fin.val_rev, Fin.val_add_one, ite_eq_right h1, Fin.val_last]
      omega
    rw [ite_eq_right h3, Fin.val_rev, Fin.val_add_one, ite_eq_right h1]
    rw [Fin.ext_iff, Fin.val_last] at h1
    omega

omit [Algebra ℚ R] in
/-- The reflection of the crossings at a cut: the cut `j` goes to the mirrored cut. -/
theorem reindex_blockRev_crossMatrix_conjTranspose (j : Fin (H + 1)) (c : κ ×ₗ Fin 2 → R) :
    reindex (blockRev κ H) (blockRev κ H) (crossMatrix j c)ᴴ =
      crossMatrix (finRotate (H + 1) j).rev (fun m ↦ star (c m)) := by
  rw [← coe_reindexLinearEquiv R R]
  simp only [crossMatrix, conjTranspose_sum, conjTranspose_add, conjTranspose_smul,
    conjTranspose_single, star_one, map_sum, map_add, map_smul, coe_reindexLinearEquiv,
    reindex_apply, submatrix_single_equiv, Equiv.symm_symm, blockRev_apply,
    finRotate_rev_finRotate_rev, star_neg]

omit [Algebra ℚ R] in
theorem reindex_blockRev_blockMatrix_conjTranspose (A : Fin (H + 1) → Matrix κ κ R) :
    reindex (blockRev κ H) (blockRev κ H) (blockMatrix A)ᴴ =
      blockMatrix (fun b ↦ (A b.rev)ᴴ) := by
  ext x y
  obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨j', b⟩, rfl⟩ := toLex.surjective y
  have hs (i : Fin (H + 1)) (c : κ) : (blockRev κ H).symm (toLex (i, c)) = toLex (i.rev, c) := by
    rw [Equiv.symm_apply_eq, blockRev_apply, Fin.rev_rev]
  rw [reindex_apply, submatrix_apply, hs, hs, conjTranspose_apply, blockMatrix_apply,
    blockMatrix_apply]
  by_cases h : j = j'
  · subst h
    simp [conjTranspose_apply]
  · simp [h, Ne.symm h]

omit [Algebra ℚ R] in
/-- **The reflection of a chain matrix**: conjugate transposing and reversing the blocks gives the
chain matrix of the adjoint blocks in the reverse order, with the conjugate crossings at the
mirrored cuts. -/
theorem reindex_blockRev_chainMatrix_conjTranspose (A : Fin (H + 1) → Matrix κ κ R)
    (c : Fin (H + 1) → κ ×ₗ Fin 2 → R) :
    reindex (blockRev κ H) (blockRev κ H) (chainMatrix A c)ᴴ =
      chainMatrix (fun b ↦ (A b.rev)ᴴ) (fun b m ↦ star (c (finRotate (H + 1) b).rev m)) := by
  rw [chainMatrix, chainMatrix, conjTranspose_add, conjTranspose_sum, ← coe_reindexLinearEquiv R R,
    map_add, map_sum, coe_reindexLinearEquiv, reindex_blockRev_blockMatrix_conjTranspose]
  simp only [reindex_blockRev_crossMatrix_conjTranspose]
  congr 1
  rw [← Fintype.sum_equiv ((finRotate (H + 1)).trans Fin.revPerm)
    (fun j ↦ crossMatrix (finRotate (H + 1) j).rev
      (fun m ↦ star (if j = Fin.last H then 0 else c j m)))
    (fun b ↦ crossMatrix b (fun m ↦ if b = Fin.last H then 0 else
      star (c (finRotate (H + 1) b).rev m))) fun j ↦ ?_]
  have hl : (finRotate (H + 1) j).rev = Fin.last H ↔ j = Fin.last H := by
    rw [Fin.rev_eq_iff, Fin.rev_last, ← finRotate_last, (finRotate (H + 1)).apply_eq_iff_eq]
  simp only [Equiv.trans_apply, Fin.revPerm_apply, finRotate_rev_finRotate_rev, Fin.rev_rev, hl]
  split_ifs <;> simp

/-- **The reflection of a thick block with its Gaussian**: `Θ (e^{G(C)} x) = e^{G(C')} Θ x`,
with `C'` the conjugate transpose of `C` with the blocks in the reverse order. -/
theorem thickReflect_exp_gaussianForm_mul (C : Matrix (Fin (H + 1) ×ₗ κ) (Fin (H + 1) ×ₗ κ) R)
    (x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)) :
    thickReflect (IsNilpotent.exp (gaussianForm C) * x) =
      IsNilpotent.exp (gaussianForm (reindex (blockRev κ H) (blockRev κ H) Cᴴ)) *
        thickReflect x := by
  have hnil : IsNilpotent (gaussianForm Cᴴ) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  have hc := mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower (R := R) Cᴴ)
  rw [thickReflect, map_mul, CliffordAlgebra.reverse.map_mul,
    reverse_mapSemilinear_exp_gaussianForm,
    (IsNilpotent.commute_exp_left ((Subalgebra.mem_center_iff.1 hc _).symm)).eq.symm, map_mul,
    IsNilpotent.map_exp hnil, map_relabel_gaussianForm, thickReflect]

/-- **[LP] `eq:slab-matrix-adjoint` for a thick block with its chain matrix**: the thick slab
fermion matrix of the reflected chain with the reflected insertion is the conjugate transpose,
`𝔗[e^{G(C')} Θ x] = 𝔗[e^{G(C)} x]ᴴ`. -/
theorem thickSlabMatrix_exp_gaussianForm_chainMatrix_reflect (A : Fin (H + 1) → Matrix κ κ R)
    (c : Fin (H + 1) → κ ×ₗ Fin 2 → R) (x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)) :
    thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix (fun b ↦ (A b.rev)ᴴ)
        (fun b m ↦ star (c (finRotate (H + 1) b).rev m)))) * thickReflect x) =
      (thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix A c)) * x))ᴴ := by
  rw [← reindex_blockRev_chainMatrix_conjTranspose, ← thickReflect_exp_gaussianForm_mul,
    thickSlabMatrix_thickReflect]

end Star


end ExteriorAlgebra
