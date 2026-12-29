/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSymmetry
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandauSymmetry
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceBasis
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCovariance
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# The reflection eigenbasis of the block kernel

MBM1.tex:678–680: "The three coordinate reflections preserve `ker τ_0` and act as commuting
orthogonal involutions. Choose an orthonormal basis `e_i^0` of simultaneous eigenvectors and
translate it to `e_i^y`."

* `blockSignChange ι L ε`: the sign change `x ↦ ε x` of an `L`-block acting on its bond functions
  (the lattice action `fieldAct` restricted to the interior bonds); for odd `L` it permutes the
  bonds (`linkMap_units_mem_blockBonds`), composes as the group (`blockSignChange_mul`), is
  symmetric (`blockSignChange_isSymmetric`) and preserves `ker τ_0`
  (`blockSignChange_mem_blockAxialKernel`): the coordinate reflections `ε = Pi.mulSingle ν (-1)`
  are commuting orthogonal involutions of `ker τ_0`.
* `dotProduct_lineCoarseForm_fieldAct_blockSymm`: the coarse form `Δ_k` is invariant under the
  lattice symmetries `x ↦ r x + a` (odd `L`), from the covariance of `H_k` and of the curl form.
* `IsReflectionEigenbasis b`: MBM1's choice, an orthonormal basis of `ker τ_0` of simultaneous
  eigenvectors of the coordinate reflections; it exists (`exists_isReflectionEigenbasis`, indexed
  by `Fin (finrank ℝ (ker τ_0))`). With `rank τ_0 = L³ - 1` and `dim ker τ_0 = 2L³ - 3L² + 1`
  (`finrank_range_blockAxialAverage`, `finrank_blockAxialKernel_fin_three`) this is
  `axial_coordinate_rank` (QED3 `31a47c5`, Proposition `lem:axial-coordinate-rank`, L5394–5405).
* **The covariance root commutes with the block symmetries** (MBM1.tex:1322–1331, "the exact
  kernels commute with these transformations"): the action `fieldAct` of a cubical bijection is
  that of a signed permutation of the links (`linkSignedPerm`, `fieldAct_eq_linkSignedPerm_smul`).
  For `G = blockSymm L r a` (`L` odd, every signed permutation `r`, every block translation `a`)
  the central links move to central links (`centralLink_linkMap`), so `Π_c` and the central lift
  are covariant; `Q` is (`torusLineAverage_fieldAct`), hence the slice coordinate `C`
  (`sliceCoordinate_mulVec_fieldAct`); the averaged axial gauge `τ` is
  (`torusAxialAverage_fieldAct`: the order `π` goes to `σ π`), so `G` preserves
  `W = {Π_c w = 0, τ w = 0}` and the orthogonal projection `P` onto it commutes with `G`
  (`sliceProjection_mulVec_fieldAct`, `SignedPerm.commute_toMatrix_of_mulVec_eq_self_iff`). With
  `Δ_k` (`lineCoarseForm_mulVec_fieldAct_blockSymm`) the form `Δ̃_k = Cᵀ Δ_k C`
  (`commute_sliceForm_blockSymm`), then `T = P Δ̃_k P + (1 - P)`, its functional calculus
  `T^{-1/2}` (`Commute.cfc_real`) and `C_k^{1/2} = T^{-1/2} P` commute with the signed permutation
  matrix of `G` (`commute_sliceCovarianceRoot_blockSymm`).
* **The basis transforms by a signed permutation** (MBM1.tex:1327): for a sign change `r` (no
  permutation of the axes) the interior bonds of the block `y` go to those of `g y`
  (`linkMap_blockLink`), face links to face links (`isFaceLink_linkMap_blockSymm_iff`), so the
  noncentral faces are permuted; with the signs `t_i` of `b i` under the sign change of the block
  (`blockSignChange ι L r.left (b i) = t_i b i`), `O_G E = E Π`, `Π = sliceBasisSignedPerm`
  (`toMatrix_mul_sliceBasis_blockSymm`), and `Π` commutes with `Eᵀ C_k^{1/2} E`
  (`commute_sliceBasisSignedPerm_sliceCovarianceRoot`): its entries transform with the signs
  (`SignedPerm.apply_right_right_of_commute_toMatrix`). For MBM1's basis the signs exist
  (`IsReflectionEigenbasis.exists_signs`).

## References

* MBM1 (*Maxwell block analysis*), §3.2 (subsec:photon-fluctuation-root).
-/

@[expose] public section

open Finset Function

namespace Matrix

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

omit [DecidableEq n] in
/-- **An orthogonal projection is determined by its range**: two symmetric idempotent matrices
with the same fixed vectors are equal. -/
theorem eq_of_mulVec_eq_self_iff {P Q : Matrix n n R} (hPt : Pᵀ = P) (hP : P * P = P)
    (hQt : Qᵀ = Q) (hQ : Q * Q = Q) (h : ∀ v, P *ᵥ v = v ↔ Q *ᵥ v = v) : P = Q := by
  classical
  have hQP : Q * P = P := toLin'.injective (LinearMap.ext fun v ↦ by
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec]
    exact (h _).1 (by rw [mulVec_mulVec, hP]))
  have hPQ : P * Q = Q := toLin'.injective (LinearMap.ext fun v ↦ by
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec]
    exact (h _).2 (by rw [mulVec_mulVec, hQ]))
  calc P = (Q * P)ᵀ := by rw [hQP, hPt]
    _ = P * Q := by rw [transpose_mul, hPt, hQt]
    _ = Q := hPQ

end Matrix

namespace SignedPerm

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **A matrix commutes with a signed permutation matrix** iff it commutes with its action. -/
theorem commute_toMatrix_iff (r : SignedPerm n) (A : Matrix n n R) :
    Commute (toMatrix R r) A ↔ ∀ v, A *ᵥ (r • v) = r • (A *ᵥ v) := by
  refine ⟨fun h v ↦ ?_, fun h ↦ toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  · rw [← toMatrix_mulVec, ← toMatrix_mulVec, mulVec_mulVec, mulVec_mulVec, h.eq]
  · rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, toMatrix_mulVec,
      toMatrix_mulVec, h]

/-- **A matrix commuting with a signed permutation matrix commutes with its transpose.** -/
theorem commute_toMatrix_transpose {r : SignedPerm n} {A : Matrix n n R}
    (h : Commute (toMatrix R r) A) : Commute (toMatrix R r) Aᵀ := by
  have h1 : toMatrix R r * (toMatrix R r)ᵀ = 1 := by
    rw [SignedPerm.transpose_toMatrix, ← map_mul, mul_inv_cancel, map_one]
  have h2 : (toMatrix R r)ᵀ * toMatrix R r = 1 := by
    rw [SignedPerm.transpose_toMatrix, ← map_mul, inv_mul_cancel, map_one]
  have h3 : (toMatrix R r)ᵀ * A = A * (toMatrix R r)ᵀ := by
    calc (toMatrix R r)ᵀ * A = (toMatrix R r)ᵀ * (A * (toMatrix R r * (toMatrix R r)ᵀ)) := by
          rw [h1, Matrix.mul_one]
      _ = (toMatrix R r)ᵀ * (toMatrix R r * A) * (toMatrix R r)ᵀ := by
          rw [h.eq]; simp only [Matrix.mul_assoc]
      _ = A * (toMatrix R r)ᵀ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have := congrArg transpose h3
  rw [transpose_mul, transpose_mul, transpose_transpose] at this
  exact this.symm

/-- **A matrix commutes with a signed permutation matrix if it preserves the bilinear form**. -/
theorem commute_toMatrix_of_dotProduct {r : SignedPerm n} {A : Matrix n n R}
    (h : ∀ u v, (r • u) ⬝ᵥ (A *ᵥ (r • v)) = u ⬝ᵥ (A *ᵥ v)) : Commute (toMatrix R r) A := by
  refine (commute_toMatrix_iff r A).2 fun v ↦ funext fun i ↦ ?_
  have key := h (r⁻¹ • Pi.single i 1) v
  rw [smul_inv_smul, ← dotProduct_smul_smul r (r⁻¹ • Pi.single i 1) (A *ᵥ v), smul_inv_smul,
    single_dotProduct, single_dotProduct, one_mul, one_mul] at key
  exact key

/-- **An orthogonal projection commutes with a signed permutation matrix preserving its range.** -/
theorem commute_toMatrix_of_mulVec_eq_self_iff {r : SignedPerm n} {P : Matrix n n R}
    (hPt : Pᵀ = P) (hP : P * P = P) (h : ∀ v, P *ᵥ (r • v) = r • v ↔ P *ᵥ v = v) :
    Commute (toMatrix R r) P := by
  set O := toMatrix R r
  have h1 : O * Oᵀ = 1 := by
    rw [SignedPerm.transpose_toMatrix, ← map_mul, mul_inv_cancel, map_one]
  have h2 : Oᵀ * O = 1 := by
    rw [SignedPerm.transpose_toMatrix, ← map_mul, inv_mul_cancel, map_one]
  have hQ : Oᵀ * P * O = P := by
    refine Matrix.eq_of_mulVec_eq_self_iff ?_ ?_ hPt hP fun v ↦ ?_
    · rw [transpose_mul, transpose_mul, transpose_transpose, hPt, Matrix.mul_assoc]
    · calc Oᵀ * P * O * (Oᵀ * P * O) = Oᵀ * (P * (O * Oᵀ) * P) * O := by
            simp only [Matrix.mul_assoc]
        _ = Oᵀ * P * O := by rw [h1, Matrix.mul_one, hP]
    · rw [← h v, ← toMatrix_mulVec]
      constructor
      · intro hv
        have := congrArg (O *ᵥ ·) hv
        simp only [mulVec_mulVec, ← Matrix.mul_assoc, h1, Matrix.one_mul] at this
        rw [mulVec_mulVec, this]
      · intro hv
        change P *ᵥ O *ᵥ v = O *ᵥ v at hv
        rw [← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_mulVec, h2, one_mulVec]
  calc O * P = O * (Oᵀ * P * O) := by rw [hQ]
    _ = P * O := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **The entries of a matrix commuting with a signed permutation matrix** transform with the
signs: `A (σ i) (σ j) = t (σ i) t (σ j) A i j`. -/
theorem apply_right_right_of_commute_toMatrix {r : SignedPerm n} {A : Matrix n n R}
    (h : Commute (toMatrix R r) A) (i j : n) :
    A (r.right i) (r.right j) =
      ((r.left (r.right i) : ℤ) : R) * ((r.left (r.right j) : ℤ) : R) * A i j := by
  have h1 := congrFun (congrFun h.eq (r.right i)) j
  simp only [Matrix.mul_apply, toMatrix_apply, r.right.injective.eq_iff, ite_mul, zero_mul, mul_ite,
    mul_zero, sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte] at h1
  have hu : ((r.left (r.right j) : ℤ) : R) * ((r.left (r.right j) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  calc A (r.right i) (r.right j)
      = A (r.right i) (r.right j) * ((r.left (r.right j) : ℤ) : R) *
          ((r.left (r.right j) : ℤ) : R) := by rw [mul_assoc, hu, mul_one]
    _ = _ := by rw [← h1]; ring

end SignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ}

section SignChange

omit [Fintype ι] in
/-- The sign change `x ↦ ε x` of `ℤ^ι` is cubical with the identity permutation and signs `ε`
(`IsCubical`). -/
theorem toPerm_units_add_single (ε : ι → ℤˣ) (x : ι → ℤ) (i : ι) :
    MulAction.toPerm ε (x + Pi.single i 1) =
      MulAction.toPerm ε x + ((ε i : ℤˣ) : ℤ) • Pi.single ((1 : Equiv.Perm ι) i) 1 := by
  funext j
  rcases eq_or_ne j i with rfl | h <;> simp [Units.smul_def, *]

omit [Fintype ι] [LinearOrder ι] in
theorem units_smul_units_smul (ε : ι → ℤˣ) (m : ι → ℤ) : ε • ε • m = m := by
  funext j
  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [Units.smul_def, h]

omit [Fintype ι] in
theorem linkMap_units_apply (ε : ι → ℤˣ) (m : ι → ℤ) (μ : ι) :
    linkMap (Pi.single · 1) (MulAction.toPerm ε) 1 ε ⟨m, μ⟩ =
      ⟨ε • m - if ε μ = 1 then 0 else Pi.single μ 1, μ⟩ := by
  rw [linkMap_apply, edgeLink]
  split_ifs <;> simp

omit [Fintype ι] in
/-- The sign changes act on the links of `ℤ^ι` as the group `ι → ℤˣ`. -/
theorem linkMap_units_linkMap_units (ε ε' : ι → ℤˣ) (l : LatticeLink (ι → ℤ) ι) :
    linkMap (Pi.single · 1) (MulAction.toPerm ε) 1 ε
        (linkMap (Pi.single · 1) (MulAction.toPerm ε') 1 ε' l) =
      linkMap (Pi.single · 1) (MulAction.toPerm (ε * ε')) 1 (ε * ε') l := by
  obtain ⟨m, μ⟩ := l
  have hs : ∀ (u : ι → ℤˣ), u • (Pi.single μ 1 : ι → ℤ) = ((u μ : ℤ)) • Pi.single μ 1 :=
    fun u ↦ by
      funext j
      rcases eq_or_ne j μ with rfl | h <;> simp [Units.smul_def, *]
  rw [linkMap_units_apply, linkMap_units_apply, linkMap_units_apply]
  simp only [LatticeLink.mk.injEq, and_true, Pi.mul_apply, smul_sub, mul_smul]
  rcases Int.units_eq_one_or (ε μ) with h | h <;>
    rcases Int.units_eq_one_or (ε' μ) with h' | h' <;> simp [h, h', hs]

omit [Fintype ι] in
theorem linkMap_units_involutive (ε : ι → ℤˣ) :
    Involutive (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε) :=
    fun l ↦ by
    rw [linkMap_units_linkMap_units]
    have h1 : ε * ε = 1 := funext fun j ↦ Int.units_mul_self (ε j)
    obtain ⟨m, μ⟩ := l
    rw [h1, linkMap_units_apply]
    simp

/-- **The sign changes permute the bonds of a block of odd side.** -/
theorem linkMap_units_mem_blockBonds (hL : Odd L) (ε : ι → ℤˣ) {p : (ι → ℤ) × ι}
    (hp : p ∈ blockBonds ι L) :
    ((linkMap (Pi.single · 1) (MulAction.toPerm ε) 1 ε ⟨p.1, p.2⟩).site,
      (linkMap (Pi.single · 1) (MulAction.toPerm ε) 1 ε ⟨p.1, p.2⟩).dir) ∈ blockBonds ι L := by
  obtain ⟨m, μ⟩ := p
  rw [linkMap_units_apply]
  rw [mem_blockBonds, mem_blockOffsets_iff_of_odd hL] at hp ⊢
  obtain ⟨hm, hb⟩ := hp
  simp only at hm hb
  have hc : ∀ ν, ((ε • m - if ε μ = 1 then 0 else Pi.single μ 1 : ι → ℤ)) ν =
      (ε ν : ℤ) * m ν - if ε μ = 1 then 0 else if ν = μ then 1 else 0 := fun ν ↦ by
    split_ifs <;> simp [Units.smul_def, *]
  refine ⟨fun ν ↦ ?_, ?_⟩ <;> dsimp only <;> rw [hc]
  · have h1 := hm ν
    rcases eq_or_ne ν μ with rfl | hνμ
    · rcases Int.units_eq_one_or (ε ν) with h | h <;> simp [h] <;> omega
    · rcases Int.units_eq_one_or (ε ν) with h | h <;> simp [h, hνμ] <;> omega
  · have h1 := hm μ
    rcases Int.units_eq_one_or (ε μ) with h | h <;> simp [h] <;> omega

end SignChange

section Block

variable (ι L) in
/-- **The sign changes of a block** (MBM1.tex:678, the coordinate reflections and their
products): `x ↦ ε x` acting on the bond functions of an `L`-block by the lattice action
`fieldAct`, `(ε f)(b) = ± f(ε b)`, the sign of the direction of `b`. -/
noncomputable def blockSignChange (ε : ι → ℤˣ) :
    Module.End ℝ (EuclideanSpace ℝ (BlockBond ι L)) where
  toFun f := WithLp.toLp 2 fun p ↦ fieldAct (fun i ↦ (Pi.single i 1 : ι → ℤ))
    (MulAction.toPerm ε) 1 ε (blockExtend ι (WithLp.ofLp f)) ⟨p.1.1, p.1.2⟩
  map_add' f g := by
    ext p
    simp [fieldAct, blockExtend_add, mul_add]
  map_smul' c f := by
    ext p
    simp [fieldAct, blockExtend_smul, mul_left_comm]

theorem blockSignChange_apply (ε : ι → ℤˣ) (f : EuclideanSpace ℝ (BlockBond ι L))
    (p : BlockBond ι L) :
    WithLp.ofLp (blockSignChange ι L ε f) p = ((ε p.1.2 : ℤ) : ℝ) *
      blockExtend ι (WithLp.ofLp f)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε ⟨p.1.1, p.1.2⟩) := by
  have hs : (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε).symm =
      linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε :=
    Equiv.ext fun l ↦ (Equiv.symm_apply_eq _).2 (linkMap_units_involutive ε l).symm
  have h1 : (1 : Equiv.Perm ι).symm = 1 := rfl
  simp [blockSignChange, fieldAct, hs, h1]

/-- **The bond permutation of a sign change**, for odd `L`. -/
theorem blockExtend_linkMap_units (hL : Odd L) (ε : ι → ℤˣ) (f : BlockBond ι L → ℝ)
    (p : BlockBond ι L) :
    blockExtend ι f
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε ⟨p.1.1, p.1.2⟩) =
      f ⟨_, linkMap_units_mem_blockBonds hL ε p.2⟩ := by
  simp [blockExtend, linkMap_units_mem_blockBonds hL ε p.2]

/-- **The sign changes of a block act as the group** `ι → ℤˣ`, for odd `L`. -/
theorem blockSignChange_mul (hL : Odd L) (ε ε' : ι → ℤˣ) :
    blockSignChange ι L ε * blockSignChange ι L ε' = blockSignChange ι L (ε * ε') := by
  ext f p
  obtain ⟨⟨m, μ⟩, hp⟩ := p
  have hd : (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε ⟨m, μ⟩).dir =
      μ := by
    rw [linkMap_units_apply]
  have heta : ∀ l : LatticeLink (ι → ℤ) ι, (⟨l.site, l.dir⟩ : LatticeLink (ι → ℤ) ι) = l :=
    fun _ ↦ rfl
  rw [Module.End.mul_apply, blockSignChange_apply, blockSignChange_apply,
    blockExtend_linkMap_units hL, blockSignChange_apply]
  dsimp only
  rw [heta, linkMap_units_linkMap_units, mul_comm ε' ε, hd]
  simp only [Pi.mul_apply, Units.val_mul, Int.cast_mul]
  ring

/-- **The sign changes of a block are symmetric**, for odd `L`: they permute the bonds, with the
sign of the direction. -/
theorem blockSignChange_isSymmetric (hL : Odd L) (ε : ι → ℤˣ) :
    (blockSignChange ι L ε).IsSymmetric := by
  intro f g
  obtain ⟨β, hβ⟩ : ∃ β : BlockBond ι L → BlockBond ι L, ∀ p, (β p).1 =
      ((linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε ⟨p.1.1, p.1.2⟩).site,
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε ⟨p.1.1, p.1.2⟩).dir) :=
    ⟨fun p ↦ ⟨_, linkMap_units_mem_blockBonds hL ε p.2⟩, fun _ ↦ rfl⟩
  have hT : ∀ (h : EuclideanSpace ℝ (BlockBond ι L)) p,
      WithLp.ofLp (blockSignChange ι L ε h) p = ((ε p.1.2 : ℤ) : ℝ) * WithLp.ofLp h (β p) :=
    fun h p ↦ by
      rw [blockSignChange_apply, blockExtend_linkMap_units hL]
      exact congrArg (fun q ↦ ((ε p.1.2 : ℤ) : ℝ) * WithLp.ofLp h q)
        (Subtype.ext (by rw [hβ p]))
  have hdir : ∀ p, (β p).1.2 = p.1.2 := fun p ↦ by
    rw [hβ]
    obtain ⟨⟨m, μ⟩, _⟩ := p
    simp [linkMap_units_apply]
  have hinv : Involutive β := fun p ↦ Subtype.ext (by
    rw [hβ, hβ]
    obtain ⟨⟨m, μ⟩, _⟩ := p
    have heta : ∀ l : LatticeLink (ι → ℤ) ι, (⟨l.site, l.dir⟩ : LatticeLink (ι → ℤ) ι) = l :=
      fun _ ↦ rfl
    simp only [heta, linkMap_units_involutive ε ⟨m, μ⟩])
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv hinv.toPerm _ _ fun p ↦ ?_
  rw [Involutive.coe_toPerm, hT, hT, hinv p, hdir p]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **The sign changes of a block preserve `ker τ_0`**, for odd `L` (MBM1.tex:678): the axial
paths from the centre to `n` go to those to `ε n` (`map_axialWord`, `pathSum_fieldAct_map`). -/
theorem blockSignChange_mem_blockAxialKernel (hL : Odd L) (ε : ι → ℤˣ)
    {f : EuclideanSpace ℝ (BlockBond ι L)} (hf : f ∈ blockAxialKernel ι L) :
    blockSignChange ι L ε f ∈ blockAxialKernel ι L := by
  rw [mem_blockAxialKernel] at hf ⊢
  funext n
  have hn : ε • (n : ι → ℤ) ∈ blockOffsets L := by
    have h := (mem_blockOffsets_iff_of_odd hL).1 n.2
    refine (mem_blockOffsets_iff_of_odd hL).2 fun ν ↦ ?_
    have h' := h ν
    rcases Int.units_eq_one_or (ε ν) with h1 | h1 <;> simp [Units.smul_def, h1] <;> omega
  have h0 := congrFun hf ⟨_, hn⟩
  simp only [blockAxialAverage, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0 ⊢
  rw [← h0]
  refine sum_congr rfl fun π _ ↦ ?_
  congr 1
  have hagree : ∀ l ∈ pathLinks (fun i ↦ (Pi.single i 1 : ι → ℤ)) 0
      (axialWord ((univ : Finset ι).toList.map π) n),
      blockExtend ι (WithLp.ofLp (blockSignChange ι L ε f)) l = fieldAct
        (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm ε) 1 ε (blockExtend ι (WithLp.ofLp f))
          l := fun l hl ↦ by
    have hb := mem_blockBonds_of_mem_pathLinks hL π n.2 hl
    simp only [blockExtend, hb, ↓reduceDIte]
    rfl
  have hw : axialWord ((univ : Finset ι).toList.map π) n =
      (axialWord ((univ : Finset ι).toList.map π) (ε • (n : ι → ℤ))).map (stepMap 1 ε) := by
    rw [map_axialWord]
    congr 1
    · simp
    · have h1s : (1 : Equiv.Perm ι).symm = 1 := rfl
      funext ν
      rcases Int.units_eq_one_or (ε ν) with h1 | h1 <;> simp [Units.smul_def, h1, h1s]
  have key := pathSum_fieldAct_map (toPerm_units_add_single ε) (blockExtend ι (WithLp.ofLp f)) 0
    (axialWord ((univ : Finset ι).toList.map π) (ε • (n : ι → ℤ)))
  rw [MulAction.toPerm_apply, smul_zero] at key
  rw [pathSum_congr hagree, hw, key]

/-- **MBM1's basis of `ker τ_0`** (MBM1.tex:678–680: "The three coordinate reflections preserve
`ker τ_0` and act as commuting orthogonal involutions. Choose an orthonormal basis `e_i^0` of
simultaneous eigenvectors"): every coordinate reflection `x_ν ↦ -x_ν` of the block
(`blockSignChange` of `Pi.mulSingle ν (-1)`) maps every `b i` to a multiple of itself. -/
def IsReflectionEigenbasis {L : ℕ} {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) : Prop :=
  ∀ ν i, ∃ c : ℝ, blockSignChange ι L (Pi.mulSingle ν (-1)) (b i) =
    c • (b i : EuclideanSpace ℝ (BlockBond ι L))

/-- **MBM1's basis exists** for odd `L`: the coordinate reflections are commuting symmetric
operators of `ker τ_0` (`blockSignChange_isSymmetric`, `blockSignChange_mul`,
`blockSignChange_mem_blockAxialKernel`), so they have a common orthonormal eigenbasis
(`LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute`). -/
theorem exists_isReflectionEigenbasis (hL : Odd L) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel ι L))) ℝ
      (blockAxialKernel ι L), IsReflectionEigenbasis b := by
  let T : ι → Module.End ℝ (blockAxialKernel ι L) := fun ν ↦
    (blockSignChange ι L (Pi.mulSingle ν (-1))).restrict
      fun _ hf ↦ blockSignChange_mem_blockAxialKernel hL _ hf
  have hcomm : ∀ ε ε' : ι → ℤˣ,
      blockSignChange ι L ε * blockSignChange ι L ε' =
        blockSignChange ι L ε' * blockSignChange ι L ε := fun ε ε' ↦ by
    rw [blockSignChange_mul hL, blockSignChange_mul hL, mul_comm]
  obtain ⟨b, hb⟩ := LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    (T := T) (fun ν ↦ (blockSignChange_isSymmetric hL _).restrict_invariant _)
    fun ν ν' _ ↦ LinearMap.ext fun f ↦ Subtype.ext
      (congrFun (congrArg DFunLike.coe (hcomm (Pi.mulSingle ν (-1)) (Pi.mulSingle ν' (-1))))
        (f : EuclideanSpace ℝ (BlockBond ι L)))
  refine ⟨b, fun ν i ↦ ?_⟩
  obtain ⟨c, hc⟩ := hb ν i
  exact ⟨c, congrArg Subtype.val hc⟩

/-- **Coordinates in a block** (QED3 `31a47c5`, Proposition `lem:axial-coordinate-rank`,
L5394–5405), `d = 3`, odd `L`: the axial gauge `τ_y` of the block `B(y)` has `rank τ_y = L³ - 1`,
`dim ker τ_y = 2L³ - 3L² + 1`, and `ker τ_y` has an orthonormal basis of simultaneous eigenvectors
of the three coordinate reflections through the centre (`IsReflectionEigenbasis`), for the inner
product of `EuclideanSpace ℝ (BlockBond (Fin 3) L)`: the sum of products on the positively
oriented interior bonds. `τ_y` is `τ_0 = blockAxialAverage` read through the bonds `blockLink y`
of `B(y)` (`torusAxialAverage_apply_eq_blockAxialAverage`), for every `y`. The dimension is
stated in `ℤ`; the source's `L ≥ 5` is not needed. -/
theorem axial_coordinate_rank (hL : Odd L) :
    Module.finrank ℝ (LinearMap.range (blockAxialAverage (Fin 3) L)) = L ^ 3 - 1 ∧
      (Module.finrank ℝ (blockAxialKernel (Fin 3) L) : ℤ) = 2 * L ^ 3 - 3 * L ^ 2 + 1 ∧
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
        (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis b := by
  refine ⟨by simpa using finrank_range_blockAxialAverage (ι := Fin 3) hL, ?_,
    exists_isReflectionEigenbasis hL⟩
  have h : ((Module.finrank ℝ (blockAxialKernel (Fin 3) L) : ℕ) : ℤ) + 3 * (L : ℤ) ^ 2 =
      2 * (L : ℤ) ^ 3 + 1 := by exact_mod_cast finrank_blockAxialKernel_fin_three hL
  linarith

/-- The identity sign change acts as the identity. -/
theorem blockSignChange_one : blockSignChange ι L 1 = 1 := by
  ext f p
  rw [blockSignChange_apply, linkMap_units_apply]
  simp [blockExtend, p.2]

/-- **The signs of MBM1's basis** (witness of the sign hypothesis of
`toMatrix_mul_sliceBasis_blockSymm`): for a basis of simultaneous eigenvectors of the coordinate
reflections, every sign change `ε` maps `b i` to `± b i`. -/
theorem IsReflectionEigenbasis.exists_signs {κ : Type*} [Fintype κ] (hL : Odd L)
    {b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)} (hb : IsReflectionEigenbasis b)
    (ε : ι → ℤˣ) : ∃ t : κ → ℤˣ, ∀ i, blockSignChange ι L ε (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L)) := by
  classical
  have hrefl : ∀ ν i, ∃ u : ℤˣ, blockSignChange ι L (Pi.mulSingle ν (-1)) (b i) =
      ((u : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L)) := by
    intro ν i
    obtain ⟨c, hc⟩ := hb ν i
    have hsq : blockSignChange ι L (Pi.mulSingle ν (-1))
        (blockSignChange ι L (Pi.mulSingle ν (-1)) (b i)) =
          (b i : EuclideanSpace ℝ (BlockBond ι L)) := by
      rw [← Module.End.mul_apply, blockSignChange_mul hL, ← Pi.mulSingle_mul, neg_one_mul,
        neg_neg, Pi.mulSingle_one, blockSignChange_one, Module.End.one_apply]
    rw [hc, map_smul, hc, smul_smul] at hsq
    have hne : (b i : EuclideanSpace ℝ (BlockBond ι L)) ≠ 0 :=
      (Submodule.coe_eq_zero).not.2 (b.orthonormal.ne_zero i)
    have hc2 : c * c = 1 := by
      have h0 : (c * c - 1) • (b i : EuclideanSpace ℝ (BlockBond ι L)) = 0 := by
        rw [sub_smul, one_smul, hsq, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hne)
    rcases mul_self_eq_one_iff.1 hc2 with h | h
    · exact ⟨1, by rw [hc, h]; simp⟩
    · exact ⟨-1, by rw [hc, h]; simp⟩
  choose u hu using hrefl
  refine ⟨fun i ↦ ∏ ν, if ε ν = 1 then 1 else u ν i, fun i ↦ ?_⟩
  have key : ∀ S : Finset ι, blockSignChange ι L (∏ ν ∈ S, Pi.mulSingle ν (ε ν)) (b i) =
      (((∏ ν ∈ S, if ε ν = 1 then 1 else u ν i : ℤˣ) : ℤ) : ℝ) •
        (b i : EuclideanSpace ℝ (BlockBond ι L)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [blockSignChange_one]
    | insert ν S hν ih =>
      rw [prod_insert hν, prod_insert hν, ← blockSignChange_mul hL, Module.End.mul_apply, ih,
        map_smul]
      rcases Int.units_eq_one_or (ε ν) with h | h
      · simp [h, blockSignChange_one]
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        rw [h, hu]
        simp only [smul_smul, hne, ↓reduceIte, Units.val_mul, Int.cast_mul]
        ring_nf
  have := key univ
  rwa [Finset.univ_prod_mulSingle] at this


end Block

section CoarseForm

open AffineSignedPerm
open scoped Matrix

variable {N : ℕ} [NeZero L] [NeZero N]

/-- **The coarse form is invariant** under the lattice symmetries `g = x ↦ r x + a` of the coarse
torus, `L` odd: `⟨g B, Δ_k g B'⟩ = ⟨B, Δ_k B'⟩` (`H_k (g B) = g_k (H_k B)`,
`lineLandauMinimizer_fieldAct_blockSymm`, and `sum_curl_fieldAct_mul`). -/
theorem dotProduct_lineCoarseForm_fieldAct_blockSymm (hL : Odd L) (r : SignedPerm ι)
    (a : ι → ℤ) (k : ℕ) (B B' : LatticeLink (ι → ZMod N) ι → ℝ) :
    fieldAct (Pi.single · 1) (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N))
        r.right (fun i ↦ r.left (r.right i)) B ⬝ᵥ (lineCoarseForm L N k *ᵥ
          fieldAct (Pi.single · 1) (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N))
            r.right (fun i ↦ r.left (r.right i)) B') =
      B ⬝ᵥ (lineCoarseForm L N k *ᵥ B') := by
  rw [dotProduct_lineCoarseForm_mulVec, dotProduct_lineCoarseForm_mulVec,
    lineLandauMinimizer_fieldAct_blockSymm hL, lineLandauMinimizer_fieldAct_blockSymm hL,
    sum_curl_fieldAct_mul (isCubical_toPerm_blockSymm _ r a)]

end CoarseForm

section LinkSignedPerm

variable {X : Type*} [AddCommGroup X]

omit [Fintype ι] [LinearOrder ι] in
variable (e : ι → X) in
/-- **The signed permutation of the links** induced by a cubical bijection `φ` with directions
`σ` and signs `s`: the links move by `linkMap`, and the link `l` carries the sign of the
orientation of its preimage. Its action on link fields is `fieldAct`
(`fieldAct_eq_linkSignedPerm_smul`). -/
def linkSignedPerm (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) :
    SignedPerm (LatticeLink X ι) :=
  ⟨fun l ↦ s (σ.symm l.dir), linkMap e φ σ s⟩

omit [Fintype ι] [LinearOrder ι] in
theorem fieldAct_eq_linkSignedPerm_smul (e : ι → X) (φ : X ≃ X) (σ : Equiv.Perm ι)
    (s : ι → ℤˣ) (A : LatticeLink X ι → ℝ) :
    fieldAct e φ σ s A = linkSignedPerm e φ σ s • A := by
  funext l
  simp only [fieldAct, SignedPerm.smul_apply, linkSignedPerm, Units.smul_def, zsmul_eq_mul]
  rfl

end LinkSignedPerm

section Central

open Matrix

variable {N : ℕ} [NeZero L] [NeZero N]
  {φf : (ι → ZMod (L * N)) ≃ (ι → ZMod (L * N))} {φc : (ι → ZMod N) ≃ (ι → ZMod N)}
  {σ : Equiv.Perm ι} {s : ι → ℤˣ}

omit [Fintype ι] in
/-- **The central links move to the central links** under a cubical bijection of the fine torus
mapping the block centres to the block centres, `L` odd. -/
theorem centralLink_linkMap (hL : Odd L) (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (c : LatticeLink (ι → ZMod N) ι) :
    centralLink L N (linkMap (Pi.single · 1) φc σ s c) =
      linkMap (Pi.single · 1) φf σ s (centralLink L N c) := by
  obtain ⟨z, μ⟩ := c
  have hsite : ∀ ν : ι, (fun x ↦ ((Pi.single ν ((L / 2 : ℕ) : ℤ) : ι → ℤ) x : ZMod (L * N))) =
      ((L / 2 : ℕ) : ℤ) • (Pi.single ν 1 : ι → ZMod (L * N)) := fun ν ↦ by
    funext x
    by_cases h : x = ν
    · subst h; simp
    · simp [h]
  have hφ := cubical_add_zsmul_int hφf (torusBlockCenter L N z) μ ((L / 2 : ℕ) : ℤ)
  rw [hcen] at hφ
  have hL2 : 2 * (L / 2) + 1 = L := Nat.two_mul_div_two_add_one_of_odd hL
  rcases Int.units_eq_one_or (s μ) with hs | hs
  · simp only [centralLink, linkMap_apply, edgeLink, hs, ↓reduceIte, hsite, hφ]
    simp
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have hc := torusBlockCenter_add_single (L := L) (φc z - Pi.single (σ μ) 1) (σ μ)
    rw [sub_add_cancel] at hc
    simp only [centralLink, linkMap_apply, edgeLink, hs, hne, ↓reduceIte, hsite, hφ]
    refine LatticeLink.ext ?_ rfl
    simp only
    rw [eq_sub_of_add_eq hc.symm]
    funext x
    by_cases h : x = σ μ
    · subst h
      have hLc : ((2 * (L / 2) + 1 : ℕ) : ZMod (L * N)) = (L : ZMod (L * N)) := by rw [hL2]
      push_cast at hLc
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same]
      simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, Units.val_neg, Units.val_one, Int.cast_mul,
        Int.cast_neg, Int.cast_one, Int.cast_natCast]
      linear_combination hLc
    · simp [h]

/-- **A link is central iff its image is.** -/
theorem linkMap_mem_centralLinks_iff (hL : Odd L) (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    linkMap (Pi.single · 1) φf σ s l ∈ centralLinks ι L N ↔ l ∈ centralLinks ι L N := by
  simp only [centralLinks, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := (linkMap (Pi.single · 1) φc σ s).surjective c
    exact ⟨c, (linkMap (Pi.single · 1) φf σ s).injective
      (by rw [← centralLink_linkMap hL hφf hcen, hc])⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, centralLink_linkMap hL hφf hcen c⟩

/-- **`Π_c` is covariant.** -/
theorem centralProjection_mulVec_fieldAct (hL : Odd L) (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    centralProjection ι L N *ᵥ fieldAct (Pi.single · 1) φf σ s w =
      fieldAct (Pi.single · 1) φf σ s (centralProjection ι L N *ᵥ w) := by
  funext l
  obtain ⟨l, rfl⟩ := (linkMap (Pi.single · 1) φf σ s).surjective l
  simp only [centralProjection, mulVec_diagonal, fieldAct_linkMap,
    linkMap_mem_centralLinks_iff (φc := φc) hL hφf hcen]
  ring

/-- **The central lift is covariant**: `L_c (g B) = G (L_c B)`. -/
theorem centralLift_mulVec_fieldAct (hL : Odd L) (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    centralLift ι L N *ᵥ fieldAct (Pi.single · 1) φc σ s B =
      fieldAct (Pi.single · 1) φf σ s (centralLift ι L N *ᵥ B) := by
  funext l
  obtain ⟨l, rfl⟩ := (linkMap (Pi.single · 1) φf σ s).surjective l
  rw [fieldAct_linkMap]
  simp only [mulVec, dotProduct, centralLift]
  rw [← Equiv.sum_comp (linkMap (Pi.single · 1) φc σ s), mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [fieldAct_linkMap, centralLink_linkMap hL hφf hcen]
  simp only [(linkMap (Pi.single · 1) φf σ s).injective.eq_iff]
  split_ifs with h
  · subst h
    simp [centralLink]
  · simp

omit [NeZero L] [NeZero N] in
/-- **The averaged axial gauge is covariant**: `τ (G A)(g z, n') = τ A (z, n)`,
`n' = cubicalOffset σ s n`: the axial paths in the order `π` go to those in the order `σ π`. -/
theorem torusAxialAverage_fieldAct (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) (z : ι → ZMod N)
    (n : (blockOffsets L : Finset (ι → ℤ))) :
    torusAxialAverage L N (fieldAct (Pi.single · 1) φf σ s A)
        (φc z, ⟨cubicalOffset σ s n, hoff n n.2⟩) = torusAxialAverage L N A (z, n) := by
  simp only [torusAxialAverage, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hcen]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine sum_congr rfl fun π _ ↦ ?_
  congr 1
  have hmap : (univ : Finset ι).toList.map ⇑(Equiv.mulLeft σ π) =
      ((univ : Finset ι).toList.map π).map σ := by
    rw [List.map_map]
    rfl
  rw [hmap, show cubicalOffset σ s n = fun ν ↦ (s (σ.symm ν) : ℤ) * (n : ι → ℤ) (σ.symm ν) from rfl,
    ← map_axialWord, pathSum_fieldAct_map hφf]

omit [NeZero L] [NeZero N] in
theorem torusAxialAverage_fieldAct_eq_zero_iff (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusAxialAverage L N (fieldAct (Pi.single · 1) φf σ s A) = 0 ↔
      torusAxialAverage L N A = 0 := by
  constructor
  · intro h
    funext ⟨z, n⟩
    rw [← torusAxialAverage_fieldAct hφf hcen hoff A z n, h]
    rfl
  · intro h
    funext ⟨z', n'⟩
    obtain ⟨z, rfl⟩ := φc.surjective z'
    obtain ⟨n, hn, hnn⟩ : ∃ n ∈ blockOffsets L, cubicalOffset σ s n = n' := by
      have : (n' : ι → ℤ) ∈ (blockOffsets L).map
          ⟨cubicalOffset σ s, cubicalOffset_injective σ s⟩ := by
        rw [map_cubicalOffset_blockOffsets hoff]
        exact n'.2
      simpa using this
    have hn' : n' = ⟨cubicalOffset σ s n, hoff n hn⟩ := Subtype.ext hnn.symm
    rw [hn', torusAxialAverage_fieldAct hφf hcen hoff A z ⟨n, hn⟩, h]
    rfl

/-- **The slice coordinate is covariant**: `C (G w) = G (C w)`. -/
theorem sliceCoordinate_mulVec_fieldAct (hL : Odd L) (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L)
    (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceCoordinate ι L N *ᵥ fieldAct (Pi.single · 1) φf σ s w =
      fieldAct (Pi.single · 1) φf σ s (sliceCoordinate ι L N *ᵥ w) := by
  rw [sliceCoordinate_mulVec hL, sliceCoordinate_mulVec hL,
    torusLineAverage_fieldAct (φc := φc) hφf hcen hoff, centralLift_mulVec_fieldAct hL hφf hcen]
  simp only [fieldAct_eq_linkSignedPerm_smul]
  rw [smul_sub, smul_comm (linkSignedPerm (Pi.single · 1) φf σ s)]

/-- **The orthogonal projection onto the slice is covariant**: `P (G w) = G (P w)`, `G`
preserving `W = {Π_c w = 0, τ w = 0}`. -/
theorem sliceProjection_mulVec_fieldAct (hL : Odd L) (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L)
    (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceProjection ι L N *ᵥ fieldAct (Pi.single · 1) φf σ s w =
      fieldAct (Pi.single · 1) φf σ s (sliceProjection ι L N *ᵥ w) := by
  have h := SignedPerm.commute_toMatrix_of_mulVec_eq_self_iff (R := ℝ)
    (r := linkSignedPerm (Pi.single · 1) φf σ s) transpose_sliceProjection
    (sliceProjection_mul_self hL) fun v ↦ by
      rw [← fieldAct_eq_linkSignedPerm_smul, sliceProjection_mulVec_eq_self_iff hL,
        sliceProjection_mulVec_eq_self_iff hL, centralProjection_mulVec_fieldAct hL hφf hcen,
        torusAxialAverage_fieldAct_eq_zero_iff hφf hcen hoff,
        (fieldAct_injective (e := (Pi.single · 1)) (φ := φf) (σ := σ) (s := s)).eq_iff'
          fieldAct_zero]
  rw [fieldAct_eq_linkSignedPerm_smul, fieldAct_eq_linkSignedPerm_smul]
  exact (SignedPerm.commute_toMatrix_iff _ _).1 h w

end Central

section CoarseFormMatrix

open AffineSignedPerm Matrix

variable {N : ℕ} [NeZero L] [NeZero N]

/-- **The coarse form commutes with the lattice symmetries** `x ↦ r x + a`, `L` odd. -/
theorem lineCoarseForm_mulVec_fieldAct_blockSymm (hL : Odd L) (r : SignedPerm ι) (a : ι → ℤ)
    (k : ℕ) (w : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineCoarseForm L N k *ᵥ fieldAct (Pi.single · 1)
        (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)) r.right
        (fun i ↦ r.left (r.right i)) w =
      fieldAct (Pi.single · 1) (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N))
        r.right (fun i ↦ r.left (r.right i)) (lineCoarseForm L N k *ᵥ w) := by
  simp only [fieldAct_eq_linkSignedPerm_smul]
  refine (SignedPerm.commute_toMatrix_iff _ _).1
    (SignedPerm.commute_toMatrix_of_dotProduct fun u v ↦ ?_) w
  simpa only [fieldAct_eq_linkSignedPerm_smul] using
    dotProduct_lineCoarseForm_fieldAct_blockSymm hL r a k u v

end CoarseFormMatrix

section RootSymmetry

open AffineSignedPerm Matrix

variable {N : ℕ} [NeZero L] [NeZero N]

/-- **The fluctuation form `Δ̃_k` commutes with the block symmetries** `G = blockSymm L r a` of
the fine torus (`L` odd, every signed permutation `r`, every block translation `a`):
`C`, `Cᵀ` and `Δ_k` do. -/
theorem commute_sliceForm_blockSymm (hL : Odd L) (r : SignedPerm ι) (a : ι → ℤ) (k : ℕ) :
    Commute (SignedPerm.toMatrix ℝ (linkSignedPerm (Pi.single · 1)
      (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
        fun i ↦ r.left (r.right i))) (sliceForm ι L N k) := by
  have hφf := isCubical_toPerm_blockSymm (M := L * N) L r a
  have hcen : ∀ z, (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N)))
      (torusBlockCenter L N z) = torusBlockCenter L N
        ((MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)) z) :=
    fun z ↦ blockSymm_smul_torusBlockCenter r a z
  have hoff := fun n (hn : n ∈ blockOffsets L) ↦ cubicalOffset_mem_blockOffsets r (.inl hL) hn
  have hC := (SignedPerm.commute_toMatrix_iff _ (sliceCoordinate ι L N)).2 fun v ↦ by
    simpa only [fieldAct_eq_linkSignedPerm_smul] using
      sliceCoordinate_mulVec_fieldAct hL hφf hcen hoff v
  have hG : blockSymm L r a = blockSymm 1 r ((L : ℤ) • a + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • fun _ ↦ ((L / 2 : ℕ) : ℤ)) := by
    have := blockSymm_mul_eq (s := 1) odd_one hL r a
    rwa [mul_one] at this
  have hΔ : Commute (SignedPerm.toMatrix ℝ (linkSignedPerm (Pi.single · 1)
      (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
        fun i ↦ r.left (r.right i))) (lineCoarseForm L (L * N) k) := by
    rw [hG]
    exact (SignedPerm.commute_toMatrix_iff _ _).2 fun v ↦ by
      simpa only [fieldAct_eq_linkSignedPerm_smul] using
        lineCoarseForm_mulVec_fieldAct_blockSymm hL r _ k v
  exact ((SignedPerm.commute_toMatrix_transpose hC).mul_right (hΔ.smul_right _)).mul_right hC

/-- **The covariance root commutes with the block symmetries** (MBM1.tex:1322–1331, "the exact
kernels commute with these transformations [...] uniqueness identifies the transformed
minimizers and covariance"): `C_k^{1/2} = T^{-1/2} P` commutes with the signed permutation
matrix of `G = blockSymm L r a` (`L` odd, every signed permutation `r` and block translation `a`),
since `P`, `Δ̃_k`, hence `T = P Δ̃_k P + (1 - P)` and its functional calculus, do. -/
theorem commute_sliceCovarianceRoot_blockSymm (hL : Odd L) (r : SignedPerm ι) (a : ι → ℤ)
    (k : ℕ) :
    Commute (SignedPerm.toMatrix ℝ (linkSignedPerm (Pi.single · 1)
      (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
        fun i ↦ r.left (r.right i))) (sliceCovarianceRoot ι L N k) := by
  have hφf := isCubical_toPerm_blockSymm (M := L * N) L r a
  have hcen : ∀ z, (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N)))
      (torusBlockCenter L N z) = torusBlockCenter L N
        ((MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)) z) :=
    fun z ↦ blockSymm_smul_torusBlockCenter r a z
  have hoff := fun n (hn : n ∈ blockOffsets L) ↦ cubicalOffset_mem_blockOffsets r (.inl hL) hn
  have hP := (SignedPerm.commute_toMatrix_iff _ (sliceProjection ι L N)).2 fun v ↦ by
    simpa only [fieldAct_eq_linkSignedPerm_smul] using
      sliceProjection_mulVec_fieldAct hL hφf hcen hoff v
  have hA := commute_sliceForm_blockSymm (N := N) hL r a k
  have hT := ((hP.mul_right hA).mul_right hP).add_right ((Commute.one_right _).sub_right hP)
  exact (hT.symm.cfc_real _).symm.mul_right hP

end RootSymmetry

section BasisSymmetry

open AffineSignedPerm Matrix

variable {N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **A block symmetry without permutation of the axes moves the offsets by its signs**:
`G (x + m) = G x + ε m`. -/
theorem blockSymm_smul_add_intCast {T : ℕ} (t : ℕ) {r : SignedPerm ι} (hr : r.right = 1)
    (a : ι → ℤ) (x : ι → ZMod T) (m : ι → ℤ) :
    blockSymm t r a • (x + fun ν ↦ (m ν : ZMod T)) =
      blockSymm t r a • x + fun ν ↦ ((r.left • m) ν : ZMod T) := by
  funext i
  have hm : ((r.left • m) i : ℤ) = (r.left i : ℤ) * m i := by simp [Units.smul_def]
  rw [Pi.add_apply, blockSymm_smul_apply, blockSymm_smul_apply, hr, Pi.add_apply, hm]
  simp only [inv_one, Equiv.Perm.coe_one, id_eq, Int.cast_mul]
  ring

omit [NeZero L] in
/-- **The interior bonds move to interior bonds**: for a sign change `r` (`L` odd),
`G (blockLink y p) = blockLink (g y) (ε p)`. -/
theorem linkMap_blockLink (hL : Odd L) {r : SignedPerm ι} (hr : r.right = 1) (a : ι → ℤ)
    (y : ι → ZMod N) (p : BlockBond ι L) :
    linkMap (Pi.single · 1) (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N)))
        r.right (fun i ↦ r.left (r.right i)) (blockLink L N y p) =
      blockLink L N (blockSymm 1 r a • y) ⟨_, linkMap_units_mem_blockBonds hL r.left p.2⟩ := by
  obtain ⟨⟨m, μ⟩, hp⟩ := p
  simp only [blockLink, linkMap_apply, MulAction.toPerm_apply, hr, Equiv.Perm.coe_one, id_eq]
  rw [blockSymm_smul_add_intCast L hr, blockSymm_smul_torusBlockCenter]
  rcases Int.units_eq_one_or (r.left μ) with h | h
  · simp [edgeLink, h]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [edgeLink, h, hne, ↓reduceIte]
    refine LatticeLink.ext ?_ rfl
    funext ν
    by_cases hν : ν = μ
    · subst hν; simp [add_sub_assoc]
    · simp [hν]

omit [Fintype ι] in
/-- **A link is a face link iff its image is**, for a sign change (`L` odd). -/
theorem isFaceLink_linkMap_blockSymm_iff [Finite ι] (hL : Odd L) {r : SignedPerm ι}
    (hr : r.right = 1) (a : ι → ℤ) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    IsFaceLink L N (linkMap (Pi.single · 1)
        (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N)))
        r.right (fun i ↦ r.left (r.right i)) l) ↔ IsFaceLink L N l := by
  have := Fintype.ofFinite ι
  have key : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      ¬ IsFaceLink L N l ↔ ∃ (y : ι → ZMod N) (p : BlockBond ι L), blockLink L N y p = l := fun l ↦
    ⟨fun h ↦ (exists_blockLink_eq_or_isFaceLink hL l).resolve_right h,
      by rintro ⟨y, p, rfl⟩; exact not_isFaceLink_blockLink y p⟩
  rw [← not_iff_not, key, key]
  constructor
  · rintro ⟨y, p, h⟩
    obtain ⟨y₀, rfl⟩ := (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)).surjective y
    refine ⟨y₀, ⟨_, linkMap_units_mem_blockBonds hL r.left p.2⟩,
      (linkMap (Pi.single · 1) (MulAction.toPerm (blockSymm L r a) :
        Equiv.Perm (ι → ZMod (L * N))) r.right (fun i ↦ r.left (r.right i))).injective ?_⟩
    rw [linkMap_blockLink hL hr, ← h]
    congr 1
    obtain ⟨⟨m, μ⟩, hp⟩ := p
    have hinv := linkMap_units_involutive r.left ⟨m, μ⟩
    exact Subtype.ext (Prod.ext (by simp only [hinv]) (by simp only [hinv]))
  · rintro ⟨y, p, rfl⟩
    exact ⟨_, _, (linkMap_blockLink hL hr a y p).symm⟩

/-- **The noncentral face links are permuted** by a sign change (`L` odd). -/
theorem linkMap_mem_noncentralFace_iff (hL : Odd L) {r : SignedPerm ι} (hr : r.right = 1)
    (a : ι → ℤ) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    (IsFaceLink L N (linkMap (Pi.single · 1)
        (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N)))
        r.right (fun i ↦ r.left (r.right i)) l) ∧ linkMap (Pi.single · 1)
        (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N)))
        r.right (fun i ↦ r.left (r.right i)) l ∉ centralLinks ι L N) ↔
      (IsFaceLink L N l ∧ l ∉ centralLinks ι L N) :=
  and_congr (isFaceLink_linkMap_blockSymm_iff hL hr a l) (not_congr
    (linkMap_mem_centralLinks_iff (φc := MulAction.toPerm (blockSymm 1 r a)) hL
      (isCubical_toPerm_blockSymm L r a)
      (fun z ↦ blockSymm_smul_torusBlockCenter (s := L) (K := N) r a z) l))

variable (N) in
/-- **The signed permutation of the basis** `{e_i^y} ∪ {δ_b}` (MBM1.tex:1327, "the basis
transforms by a signed permutation") under a sign change `r` (`L` odd) with the block translation
`a`: `e_i^y ↦ t_i e_i^{g y}`, `g = blockSymm 1 r a`, `t_i` the sign of `b i` under the sign change
of the block, and `δ_b ↦ ε(b) δ_{G b}`, `G = blockSymm L r a`, `ε(b)` the orientation sign. -/
def sliceBasisSignedPerm {κ : Type*} (hL : Odd L) {r : SignedPerm ι} (hr : r.right = 1)
    (a : ι → ℤ) (t : κ → ℤˣ) : SignedPerm ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :=
  ⟨Sum.elim (fun c ↦ t c.2) (fun f ↦ r.left f.1.dir),
    Equiv.sumCongr (Equiv.prodCongr (MulAction.toPerm (blockSymm 1 r a)) (Equiv.refl κ))
      (Equiv.Perm.subtypePerm (linkMap (Pi.single · 1)
        (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
          fun i ↦ r.left (r.right i)) (linkMap_mem_noncentralFace_iff hL hr a))⟩

/-- **The basis transforms by a signed permutation** (MBM1.tex:1327): for a sign change `r` (`L`
odd) and signs `t` of the basis of `ker τ_0` under it, `O_G E = E Π`. -/
theorem toMatrix_mul_sliceBasis_blockSymm {κ : Type*} [Fintype κ] [DecidableEq κ] (hL : Odd L)
    {r : SignedPerm ι} (hr : r.right = 1) (a : ι → ℤ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (t : κ → ℤˣ)
    (ht : ∀ i, blockSignChange ι L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L))) :
    SignedPerm.toMatrix ℝ (linkSignedPerm (Pi.single · 1)
        (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
          fun i ↦ r.left (r.right i)) * sliceBasis N b =
      sliceBasis N b * SignedPerm.toMatrix ℝ (sliceBasisSignedPerm N hL hr a t) := by
  set Lf := linkMap (Pi.single · 1)
    (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
      fun i ↦ r.left (r.right i)
  have hs : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, r.left (r.right l.dir) = r.left l.dir :=
    fun l ↦ by rw [hr]; rfl
  refine ext_of_mulVec_single fun Υ ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, SignedPerm.toMatrix_mulVec, SignedPerm.toMatrix_mulVec,
    SignedPerm.smul_single, ← fieldAct_eq_linkSignedPerm_smul]
  funext l
  obtain ⟨l, rfl⟩ := Lf.surjective l
  rw [fieldAct_linkMap, mulVec_single, mulVec_single, hs]
  simp only [mul_one, Units.smul_def, zsmul_eq_mul]
  rcases Υ with ⟨y, i⟩ | f
  · have hb : ∀ p : BlockBond ι L, (b i : EuclideanSpace ℝ (BlockBond ι L))
        ⟨_, linkMap_units_mem_blockBonds hL r.left p.2⟩ =
          ((r.left p.1.2 : ℤ) : ℝ) * ((t i : ℤ) : ℝ) * (b i : EuclideanSpace ℝ (BlockBond ι L)) p :=
      fun p ↦ by
        have h := congrArg (fun f : EuclideanSpace ℝ (BlockBond ι L) ↦ WithLp.ofLp f p) (ht i)
        simp only [blockSignChange_apply, blockExtend_linkMap_units hL, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul] at h
        have hu : ((r.left p.1.2 : ℤ) : ℝ) * ((r.left p.1.2 : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (r.left p.1.2) with h | h <;> simp [h]
        rw [mul_assoc, ← h, ← mul_assoc, hu, one_mul]
    simp only [sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Pi.smul_apply, col_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
    have ht2 : ((t i : ℤ) : ℝ) * ((t i : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (t i) with h | h <;> simp [h]
    rcases exists_blockLink_eq_or_isFaceLink hL l with ⟨y', p, rfl⟩ | hl
    · rw [linkMap_blockLink hL hr, sliceBasis_apply_inl, sliceBasis_apply_inl,
        blockLinkMatrix_mulVec_blockLink, blockLinkMatrix_mulVec_blockLink]
      simp only [blockBasisMatrix, blockLink, MulAction.toPerm_apply,
        (MulAction.injective (blockSymm 1 r a)).eq_iff]
      split_ifs
      · rw [hb p]
        linear_combination (-((r.left p.1.2 : ℤ) : ℝ) *
          (b i : EuclideanSpace ℝ (BlockBond ι L)) p) * ht2
      · simp
    · have hl' := (isFaceLink_linkMap_blockSymm_iff hL hr a l).2 hl
      rw [sliceBasis_apply_inl, sliceBasis_apply_inl, blockLinkMatrix_mulVec_of_isFaceLink _ hl,
        blockLinkMatrix_mulVec_of_isFaceLink _ hl', mul_zero, zero_mul]
  · simp only [sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr,
      Equiv.Perm.subtypePerm_apply, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_one]
    rw [sliceBasis_apply_inr, sliceBasis_apply_inr]
    simp only [Lf, (linkMap (Pi.single · 1)
      (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
        fun i ↦ r.left (r.right i)).injective.eq_iff]
    simp only [dir_linkMap, hr, Equiv.Perm.coe_one, id_eq]
    split_ifs with h
    · subst h; simp
    · simp

/-- **The covariance root in the basis commutes with the signed permutation of the basis**
(MBM1.tex:1322–1331): `Π (Eᵀ C_k^{1/2} E) = (Eᵀ C_k^{1/2} E) Π`, from `O_G E = E Π`
(`toMatrix_mul_sliceBasis_blockSymm`) and `O_G C_k^{1/2} = C_k^{1/2} O_G`
(`commute_sliceCovarianceRoot_blockSymm`). -/
theorem commute_sliceBasisSignedPerm_sliceCovarianceRoot {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hL : Odd L) {r : SignedPerm ι} (hr : r.right = 1) (a : ι → ℤ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (t : κ → ℤˣ)
    (ht : ∀ i, blockSignChange ι L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L))) (k : ℕ) :
    Commute (SignedPerm.toMatrix ℝ (sliceBasisSignedPerm N hL hr a t))
      ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) := by
  set O := SignedPerm.toMatrix ℝ (linkSignedPerm (Pi.single · 1)
    (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
      fun i ↦ r.left (r.right i))
  set Q := SignedPerm.toMatrix ℝ (sliceBasisSignedPerm N hL hr a t)
  set E := sliceBasis N b
  set R := sliceCovarianceRoot ι L N k
  have hE : O * E = E * Q := toMatrix_mul_sliceBasis_blockSymm hL hr a b t ht
  have hR : O * R = R * O := (commute_sliceCovarianceRoot_blockSymm hL r a k).eq
  have hOO : Oᵀ * O = 1 := by
    rw [SignedPerm.transpose_toMatrix, ← map_mul, inv_mul_cancel, map_one]
  have hQQ : Q * Qᵀ = 1 := by
    rw [SignedPerm.transpose_toMatrix, ← map_mul, mul_inv_cancel, map_one]
  have hE' : E * Qᵀ = Oᵀ * E := by
    calc E * Qᵀ = Oᵀ * (O * E) * Qᵀ := by rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
      _ = Oᵀ * E := by rw [hE]; simp only [Matrix.mul_assoc, hQQ, Matrix.mul_one]
  have hQE : Q * Eᵀ = Eᵀ * O := by
    have := congrArg transpose hE'
    rwa [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose] at this
  change Q * (Eᵀ * R * E) = Eᵀ * R * E * Q
  calc Q * (Eᵀ * R * E) = Q * Eᵀ * R * E := by simp only [Matrix.mul_assoc]
    _ = Eᵀ * (O * R) * E := by rw [hQE]; simp only [Matrix.mul_assoc]
    _ = Eᵀ * R * (O * E) := by rw [hR]; simp only [Matrix.mul_assoc]
    _ = Eᵀ * R * E * Q := by rw [hE]; simp only [Matrix.mul_assoc]

end BasisSymmetry

end LatticeGauge.Abelian
