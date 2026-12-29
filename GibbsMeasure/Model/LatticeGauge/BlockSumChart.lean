/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Model.LatticeGauge.FlatHessian
public import GibbsMeasure.Model.LatticeGauge.OneFormSliceDescent
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# The level bonds of the tower as corner bonds, and the block-sum average at `U = 1`

The tower of tori labels the sites of level `i` by the coarse torus `(ℤ/L^i N)^ι`, with blocks
read from their centres (CMP 109 (1987), 249, (0.1)–(0.3)); the multiscale objects of CMP 99
(1985), 389, label them by the corners of the blocks of level `K - i` of the finest torus
(CMP 95 (1984), (1.6); CMP 98 (1985), 17, (2)). The two are one set of sites:

* `levelSiteChart`: the sites of level `i ≤ K` are the corners `c = towerCorner i s` of the
  blocks of level `K - i` (`blockCorner L (K - i) c = c`), inverse `towerIndex`;
  `levelBondChart`: the links of level `i` are the corner bonds `(c, μ)`;
* the centre of a block is joined to its corner by the axial transport of the block
  (`blockTransport_levelEmbedN`): the change of base point is that transport, not a new object.

**(L4)** At the trivial field, for the contour family of CMP 109 (0.4) (the pairing of the
block-sum average with its root average), the block-sum average is the straight-line average
(`map_stepBlockSumAverage_one`, from `torusBlockAverage_eq_torusLineAverage_sub_gradient`) and,
along the tower, the line sum of the block (`map_towerBlockSumAverage_one`):

  `φ (Q^B_i(1) Y (c)) = L^{-d (K - i)} ∑_{x ∈ B_{K-i}(c)} ∑_{t < L^{K-i}} φ (Y(x + t e_μ, μ))`,

in every real coordinate `φ`, `c` read as its corner bond (`blockLineSum`, which is
`levelLineSum o L (K - i) 1`, `levelLineSum_one_eq_blockLineSum`). This is CMP 95 (1.11) iterated,
i.e. CMP 99 (3.15) at `U = 1`, in the carrier's normalisation (Bałaban's has a further
`L^{-(K-i)}`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}

/-! ### The corner chart of the levels -/

section Chart

variable [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- The corner of the block of level `K - i` of a fine site is the corner of its site of level
`i`. -/
theorem blockCorner_eq_towerCorner_towerIndex {i : ℕ} (hi : i ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    Multiscale.blockCorner L (K - i) x = towerCorner L N K i (towerIndex L N K i x) := by
  funext ν
  refine ZMod.val_injective _ ?_
  rw [Multiscale.val_blockCorner, val_towerCorner hi, val_towerIndex hi]

omit [Fintype ι] [LinearOrder ι] in
theorem blockCorner_towerCorner {i : ℕ} (hi : i ≤ K) (s : ι → ZMod (towerSize L N i)) :
    Multiscale.blockCorner L (K - i) (towerCorner L N K i s) = towerCorner L N K i s := by
  rw [blockCorner_eq_towerCorner_towerIndex hi, towerIndex_towerCorner hi]

omit [Fintype ι] [LinearOrder ι] in
theorem towerCorner_towerIndex_of_blockCorner {i : ℕ} (hi : i ≤ K)
    {c : ι → ZMod (towerSize L N K)} (hc : Multiscale.blockCorner L (K - i) c = c) :
    towerCorner L N K i (towerIndex L N K i c) = c := by
  rw [← blockCorner_eq_towerCorner_towerIndex hi, hc]

omit [Fintype ι] [LinearOrder ι] in
theorem towerCorner_injective {i : ℕ} (hi : i ≤ K) :
    Function.Injective (towerCorner (ι := ι) L N K i) :=
  Function.LeftInverse.injective (towerIndex_towerCorner hi)

omit [Fintype ι] [LinearOrder ι] in
/-- The corner of the finest level is the site. -/
theorem towerCorner_self (s : ι → ZMod (towerSize L N K)) : towerCorner L N K K s = s := by
  funext ν
  simp [towerCorner]

variable (ι L N) in
/-- **The sites of level `i` are the corners of the blocks of level `K - i`** of the finest torus:
`s ↦ towerCorner i s`, inverse `towerIndex`. -/
def levelSiteChart {i : ℕ} (hi : i ≤ K) :
    (ι → ZMod (towerSize L N i)) ≃
      {c : ι → ZMod (towerSize L N K) // Multiscale.blockCorner L (K - i) c = c} where
  toFun s := ⟨towerCorner L N K i s, blockCorner_towerCorner hi s⟩
  invFun c := towerIndex L N K i c
  left_inv := towerIndex_towerCorner hi
  right_inv c := Subtype.ext (towerCorner_towerIndex_of_blockCorner hi c.2)

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem coe_levelSiteChart_apply {i : ℕ} (hi : i ≤ K) (s : ι → ZMod (towerSize L N i)) :
    (levelSiteChart ι L N hi s : ι → ZMod (towerSize L N K)) = towerCorner L N K i s :=
  rfl

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem levelSiteChart_symm_apply {i : ℕ} (hi : i ≤ K)
    (c : {c : ι → ZMod (towerSize L N K) // Multiscale.blockCorner L (K - i) c = c}) :
    (levelSiteChart ι L N hi).symm c = towerIndex L N K i c :=
  rfl

variable (ι L N) in
/-- **The links of level `i` are the corner bonds of level `K - i`**: `(s, μ) ↦ (towerCorner i s,
μ)`, inverse `(c, μ) ↦ (towerIndex i c, μ)`. -/
def levelBondChart {i : ℕ} (hi : i ≤ K) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι ≃
      {r : (ι → ZMod (towerSize L N K)) × ι // Multiscale.blockCorner L (K - i) r.1 = r.1} where
  toFun l := ⟨(towerCorner L N K i l.site, l.dir), blockCorner_towerCorner hi l.site⟩
  invFun r := ⟨towerIndex L N K i r.1.1, r.1.2⟩
  left_inv l := by
    obtain ⟨s, μ⟩ := l
    simp only [towerIndex_towerCorner hi]
  right_inv r := Subtype.ext (Prod.ext (towerCorner_towerIndex_of_blockCorner hi r.2) rfl)

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem coe_levelBondChart_apply {i : ℕ} (hi : i ≤ K)
    (l : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (levelBondChart ι L N hi l : (ι → ZMod (towerSize L N K)) × ι) =
      (towerCorner L N K i l.site, l.dir) :=
  rfl

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem levelBondChart_symm_apply {i : ℕ} (hi : i ≤ K)
    (r : {r : (ι → ZMod (towerSize L N K)) × ι // Multiscale.blockCorner L (K - i) r.1 = r.1}) :
    (levelBondChart ι L N hi).symm r = ⟨towerIndex L N K i r.1.1, r.1.2⟩ :=
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- The centre of a block of level `K - i` lies in that block. -/
theorem blockCorner_levelEmbedN {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    Multiscale.blockCorner L (K - i) (levelEmbedN L N K i z) = towerCorner L N K i z := by
  rw [blockCorner_eq_towerCorner_towerIndex hi, towerIndex_levelEmbedN hi]

omit [Fintype ι] in
/-- **The change of base point from the corner to the centre** of a block of level `K - i` is the
axial transport of the block at its centre (`blockTransport`, CMP 99 (3.19)): the transport from
the corner `towerCorner i z` along the axial word of the order `o` to the centre
`levelEmbedN i z`. -/
theorem blockTransport_levelEmbedN {G : Type*} [Group G] (o : List ι) {i : ℕ} (hi : i ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (z : ι → ZMod (towerSize L N i)) :
    Multiscale.blockTransport o L (K - i) U (levelEmbedN L N K i z) =
      pathHolonomy (Pi.single · 1) U (towerCorner L N K i z)
        (axialWord o fun μ ↦
          (((levelEmbedN L N K i z μ - towerCorner L N K i z μ).val : ℕ) : ℤ)) := by
  rw [Multiscale.blockTransport, blockCorner_levelEmbedN hi]

end Chart

/-! ### The block-sum average at the trivial field -/

section Flat

variable (φ : A →ₗ[ℝ] ℝ)

/-- **One step of the block-sum average at the trivial field is the straight-line average**
(CMP 95 (1.11); CMP 98 (125) at `V₀ = 1`), for the contour family of CMP 109 (0.4): in every real
coordinate `φ`, `φ (Q^B(1) Y) = torusLineAverage (φ ∘ Y)`. The root average is the line average
minus the gradient of the contour potential, which `Q^B` adds back. -/
theorem map_stepBlockSumAverage_one {M : ℕ} [NeZero L] [NeZero M]
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} (hV : V = 1)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    φ (stepBlockSumAverage contourFamily V Y c : A) =
      Abelian.torusLineAverage L M (fun l ↦ φ (Y l : A)) c := by
  subst hV
  have hq : φ (stepAverageDeriv L M 1 Y c : A) =
      Abelian.torusBlockAverage L M (fun l ↦ φ (Y l : A)) c := by
    rw [coe_stepAverageDeriv_one, ← linearisedBlockAverage_one_eq_linearAverageC,
      map_linearisedBlockAverage_one, Abelian.torusBlockAverage_apply]
  have hΛ : (fun z ↦ φ (stepContourPotential contourFamily L M 1 Y z : A)) =
      Abelian.contourPotential L M (fun l ↦ φ (Y l : A)) := by
    funext z
    simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk, contourAverage, map_sum,
      map_smul, smul_eq_mul, map_pathHolonomyDeriv_one, Abelian.contourPotential]
  have hD (ω : (ι → ZMod M) → selfAdjoint A) :
      φ (gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod M) ι → unitary A) ω c : A) =
        -Abelian.gradient (Pi.single · 1) (fun z ↦ φ (ω z : A)) c := by
    rw [coe_gaugeDirection_apply]
    simp [Abelian.gradient_apply, LatticeLink.target]
  rw [stepBlockSumAverage_apply, Pi.sub_apply, AddSubgroupClass.coe_sub, map_sub, hq,
    torusBlockAverageMap_one,
    hD, hΛ, Abelian.torusBlockAverage_eq_torusLineAverage_sub_gradient, Pi.sub_apply]
  ring

end Flat

/-! ### The block-sum average at the trivial field along the tower -/

section TowerFlat

variable [NeZero L] [NeZero N]

/-- `((x mod M) P) ≡ x P` modulo `M P`. -/
theorem natCast_val_natCast_mul {M P Q : ℕ} [NeZero M] (hQ : Q = M * P) (x : ℕ) :
    ((((x : ZMod M)).val * P : ℕ) : ZMod Q) = ((x * P : ℕ) : ZMod Q) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', hQ, Nat.mul_mod_mul_right,
    Nat.mul_mod_mul_right, Nat.mod_mod]

omit [Fintype ι] in
/-- **The fine corners shift with the coarse sites**: a step `t e_μ` at level `i` is a step
`t L^{K-i} e_μ` of the corners. -/
theorem towerCorner_add_nsmul_single {i : ℕ} (hi : i ≤ K) (s : ι → ZMod (towerSize L N i))
    (μ : ι) (t : ℕ) :
    towerCorner L N K i (s + t • Pi.single μ 1) =
      towerCorner L N K i s + (t * L ^ (K - i)) • Pi.single μ 1 := by
  have hQ : towerSize L N K = towerSize L N i * L ^ (K - i) := by
    rw [towerSize_eq, towerSize_eq, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hi]
  funext ν
  simp only [towerCorner, Pi.add_apply, Pi.smul_apply]
  by_cases h : ν = μ
  · subst h
    simp only [Pi.single_eq_same, nsmul_eq_mul, mul_one]
    have e : s ν + (t : ZMod (towerSize L N i)) = (((s ν).val + t : ℕ) : ZMod _) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, natCast_val_natCast_mul hQ]
    push_cast
    ring
  · simp [Pi.single_eq_of_ne h]

omit [Fintype ι] [LinearOrder ι] in
/-- The site of level `i` of the corner of a site of level `i + 1` is its block. -/
theorem towerIndex_towerCorner_succ {i : ℕ} (hi : i < K)
    (w : ι → ZMod (towerSize L N (i + 1))) :
    towerIndex L N K i (towerCorner L N K (i + 1) w) = torusBlockIndex L (towerSize L N i) w := by
  rw [← LargeField.towerIndex_towerIndex (Nat.le_succ i) hi, towerIndex_towerCorner hi,
    towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]

/-- **The corners of the sub-blocks of a block are the corners of the sites of the next level in
it**: summing over the corners `y` of level `K - (i + 1)` inside the block of the corner of `z` is
summing over the sites `torusBlockSite z p` of level `i + 1` of the block `z`. -/
theorem sum_filter_blockCorner_succ_eq_sum_torusBlockSite {E : Type*} [AddCommMonoid E] {i : ℕ}
    (hi : i < K) (z : ι → ZMod (towerSize L N i)) (f : (ι → ZMod (towerSize L N K)) → E) :
    ∑ y ∈ univ.filter (fun y : ι → ZMod (towerSize L N K) ↦
        Multiscale.blockCorner L (K - (i + 1)) y = y ∧
          Multiscale.blockCorner L (K - (i + 1) + 1) y = towerCorner L N K i z), f y =
      ∑ p : ι → Fin L, f (towerCorner L N K (i + 1) (torusBlockSite L (towerSize L N i) z p)) := by
  have hj : K - (i + 1) + 1 = K - i := by omega
  have hidx : ∀ y : ι → ZMod (towerSize L N K),
      Multiscale.blockCorner L (K - (i + 1) + 1) y = towerCorner L N K i z ↔
        torusBlockIndex L (towerSize L N i) (towerIndex L N K (i + 1) y) = z := by
    intro y
    rw [hj, blockCorner_eq_towerCorner_towerIndex hi.le, (towerCorner_injective hi.le).eq_iff,
      ← LargeField.towerIndex_towerIndex (Nat.le_succ i) hi y,
      towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
  symm
  refine Finset.sum_nbij'
    (fun p ↦ towerCorner L N K (i + 1) (torusBlockSite L (towerSize L N i) z p))
    (fun y ↦ torusBlockPos L (towerSize L N i) (towerIndex L N K (i + 1) y)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    rw [mem_filter, hidx]
    exact ⟨mem_univ _, blockCorner_towerCorner hi _,
      (congrArg (torusBlockIndex L (towerSize L N i)) (towerIndex_towerCorner hi _)).trans
        (torusBlockIndex_torusBlockSite _ _)⟩
  · intro _ _
    exact mem_univ _
  · intro p _
    exact (congrArg (torusBlockPos L (towerSize L N i)) (towerIndex_towerCorner hi _)).trans
      (torusBlockPos_torusBlockSite _ _)
  · intro y hy
    rw [mem_filter, hidx] at hy
    have h1 : torusBlockSite L (towerSize L N i) z
        (torusBlockPos L (towerSize L N i) (towerIndex L N K (i + 1) y)) =
          towerIndex L N K (i + 1) y := by
      rw [← hy.2.2]
      exact torusBlockSite_torusBlockIndex_torusBlockPos _
    exact (congrArg (towerCorner L N K (i + 1)) h1).trans
      (towerCorner_towerIndex_of_blockCorner hi hy.2.1)
  · intro _ _
    rfl

variable (φ : A →ₗ[ℝ] ℝ)

/-- **(L4) The block-sum average at the trivial field is the line sum of the block**, for the
contour family of CMP 109 (0.4) (CMP 95 (1.11) iterated, CMP 99 (3.15) at `U = 1`): in every
real coordinate `φ`, on the link `c` of level `i ≤ K`, read as the corner bond of level `K - i`
(`levelBondChart`),
`φ (Q^B_i(1) Y c) = L^{-d (K - i)} ∑_{x ∈ B_{K-i}(towerCorner c)} ∑_{t < L^{K-i}} φ (Y(x + t e_μ))`
(`blockLineSum`; `= levelLineSum o (K - i) 1` on colour fields, `levelLineSum_one_eq_blockLineSum`).
-/
theorem map_towerBlockSumAverage_one {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    φ (towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A) =
      ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        Multiscale.blockLineSum L (K - i) (fun μ x ↦ φ (Y ⟨x, μ⟩ : A)) c.dir
          (towerCorner L N K i c.site) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have h0 : ∀ x : ι → ZMod (towerSize L N K), Multiscale.blockCorner L 0 x = x := fun x ↦
      funext fun μ ↦ by simp [Multiscale.blockCorner]
    rw [towerBlockSumAverage_self, LinearMap.id_apply, Nat.sub_self, mul_zero, pow_zero, inv_one,
      one_mul, towerCorner_self, Multiscale.blockLineSum]
    simp only [h0, pow_zero, range_one, sum_singleton, zero_smul, add_zero, filter_eq',
      mem_univ, ite_true]
  | of_succ i hi ih =>
    set d := Fintype.card ι
    have hterm (p : ι → Fin L) (t : ℕ) :
        φ (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1) Y
            ⟨torusBlockSite L (towerSize L N i) c.site p + t • Pi.single c.dir 1, c.dir⟩ : A) =
          ((L : ℝ) ^ (d * (K - (i + 1))))⁻¹ *
            Multiscale.blockLineSum L (K - (i + 1)) (fun μ x ↦ φ (Y ⟨x, μ⟩ : A)) c.dir
              (towerCorner L N K (i + 1) (torusBlockSite L (towerSize L N i) c.site p) +
                (t * L ^ (K - (i + 1))) • Pi.single c.dir 1) := by
      have e := towerCorner_add_nsmul_single (L := L) (N := N) (K := K) (Nat.succ_le_of_lt hi)
        (torusBlockSite L (towerSize L N i) c.site p) c.dir t
      rw [← e]
      exact ih _
    have hstep := map_stepBlockSumAverage_one φ (M := towerSize L N i)
      (V := levelFieldN A L N K 1 (i + 1)) (levelFieldN_one (i + 1))
      (towerBlockSumAverage contourFamily 1 (i + 1) Y) c
    rw [towerBlockSumAverage_apply_of_lt _ _ hi]
    refine hstep.trans ?_
    rw [Abelian.torusLineAverage_apply]
    refine (Abelian.sum_blockOffsets_torusBlockCenter_add c.site (fun x ↦
      ((L : ℝ) ^ d)⁻¹ * Abelian.pathSum (Pi.single · 1)
        (fun l ↦ φ (towerBlockSumAverage contourFamily 1 (i + 1) Y l : A)) x
          (List.replicate L (c.dir, true)))).trans ?_
    refine (Finset.sum_congr rfl fun p _ ↦ congrArg (((L : ℝ) ^ d)⁻¹ * ·)
      ((Abelian.pathSum_replicate _ _ _ _).trans
        (Finset.sum_congr rfl fun t _ ↦ hterm p t))).trans ?_
    have hdvd : L ^ (K - (i + 1) + 1) ∣ towerSize L N K := by
      rw [towerSize_eq]
      exact Dvd.dvd.mul_right (pow_dvd_pow L (by omega)) N
    rw [show K - i = K - (i + 1) + 1 by omega, Multiscale.blockLineSum_succ_eq (NeZero.pos L) hdvd]
    simp only [sum_filter_blockCorner_succ_eq_sum_torusBlockSite hi, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_assoc, ← mul_inv, ← pow_add]
    ring_nf

/-- **(L4) in Bałaban's normalisation** (CMP 95 (1.11) iterated, the normalisation of
CMP 99 (3.14)): `φ (Q_j(1) Y c) = L^{-(d+1) j} ∑_{x ∈ B_j} ∑_{t < L^j} φ (Y(x + t e_μ))`,
`j = K - i`. -/
theorem map_towerBlockSumAverageNormalized_one {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    φ (towerBlockSumAverageNormalized contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A) =
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
        Multiscale.blockLineSum L (K - i) (fun μ x ↦ φ (Y ⟨x, μ⟩ : A)) c.dir
          (towerCorner L N K i c.site) := by
  rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply, Pi.smul_apply,
    selfAdjoint.val_smul, map_smul, smul_eq_mul, map_towerBlockSumAverage_one φ hi, ← mul_assoc,
    ← mul_inv, ← pow_add]
  ring_nf

end TowerFlat

end LatticeGauge
