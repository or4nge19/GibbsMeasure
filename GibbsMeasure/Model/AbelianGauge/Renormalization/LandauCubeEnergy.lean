/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LandauDeviation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCubeFluctuation

/-! # Energy of the sum of Landau layers on good photon cubes -/

@[expose] public section

noncomputable section

open Finset Function Matrix AffineSignedPerm LatticeGauge

namespace LatticeGauge.Abelian

/-- All physical Landau layers resolve bonds of the same fine torus. -/
theorem pow_mul_towerSize_rev (L N k : ℕ) (j : Fin k) :
    L ^ (j : ℕ) * (L * towerSize L N j.rev) = towerSize L N k := by
  have h : (j : ℕ) + (1 + (j.rev : ℕ)) = k := by simp [Fin.rev]; omega
  calc
    _ = L ^ ((j : ℕ) + (1 + (j.rev : ℕ))) * N := by simp [towerSize_eq, pow_add, mul_assoc]
    _ = _ := by rw [h, towerSize_eq]

/-- One physical Landau photon layer, on bonds of the common fine torus. -/
def towerLandauLayer {κ : Type*} [Fintype κ] (L : ℕ) [NeZero L]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (j : Fin k) (z : TowerBasisIndex (Fin 3) L κ N k → ℝ)
    (l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3) : ℝ :=
  let m := towerSize L N j.rev
  let n := L ^ (j : ℕ)
  linkTransport (pow_mul_towerSize_rev L N k j) (fun x ↦
    (Real.sqrt n)⁻¹ * (landauFluctuationKernel n L m j b *ᵥ fun u ↦ z ⟨j.rev, u⟩) x) ⟨l.1, l.2⟩

/-- On the native coordinate box the physical field of each Landau layer is bounded by
its unscaled Schur row constant times the box radius and the square root of the mesh. -/
theorem abs_towerLandauLayer_le_of_mem_towerBox {κ : Type*} [Fintype κ] (L : ℕ) [NeZero L]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (j : Fin k) (qb : Fin k → ℝ) {z : TowerBasisIndex (Fin 3) L κ N k → ℝ}
    (hz : z ∈ towerBox (Fin 3) L k N qb) {R V : ℝ} (hV : 0 ≤ V) (hq : qb j.rev ≤ V)
    (hK : ∀ x, ∑ u, |landauFluctuationKernel (L ^ (j : ℕ)) L (towerSize L N j.rev) j b x u| ≤ R)
    (l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3) :
    |towerLandauLayer L b k N j z l| ≤ R * V * (Real.sqrt L)⁻¹ ^ (j : ℕ) := by
  let n := L ^ (j : ℕ)
  let m := towerSize L N j.rev
  let K := landauFluctuationKernel n L m j b
  let a := fun u ↦ z ⟨j.rev, u⟩
  let x : Fin 3 → ZMod (n * (L * m)) := fun i ↦
    ZMod.ringEquivCongr (pow_mul_towerSize_rev L N k j).symm (l.1 i)
  have hz' (u) : |a u| ≤ V := (abs_le.2 (hz ⟨j.rev, u⟩ (Set.mem_univ _))).trans hq
  have hsum : |(K *ᵥ a) ⟨x, l.2⟩| ≤ R * V := by
    calc
      _ ≤ ∑ u, |K ⟨x, l.2⟩ u * a u| := abs_sum_le_sum_abs ..
      _ ≤ ∑ u, |K ⟨x, l.2⟩ u| * V :=
        sum_le_sum fun u _ ↦ (abs_mul ..).le.trans
          (mul_le_mul_of_nonneg_left (hz' u) (abs_nonneg _))
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hK _) hV
  rw [towerLandauLayer, linkTransport_apply]
  change |(Real.sqrt n)⁻¹ * (K *ᵥ a) ⟨x, l.2⟩| ≤ _
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  apply (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Real.sqrt_nonneg _))).trans_eq
  have hs : Real.sqrt ((L : ℝ) ^ (j : ℕ)) = Real.sqrt (L : ℝ) ^ (j : ℕ) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [← pow_mul, mul_comm (j : ℕ), pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (n : ℝ) = (L : ℝ) ^ (j : ℕ) by simp [n], hs, inv_pow, mul_comm]

/-- The definition of the good event controls a Landau layer on each translate, after
identifying its physical bonds with the common fine torus. -/
theorem sum_sq_towerLandauLayer_le_of_mem_good {κ : Type*} [Fintype κ] (L : ℕ) [NeZero L]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (J ℓ : ℕ) (hJ : J ≤ k) (R : ℝ) {z : TowerBasisIndex (Fin 3) L κ N k → ℝ}
    (hz : z ∈ towerLandauGood L b k N J ℓ hJ R) (j : Fin k) (hj : (j : ℕ) < J)
    (x : Fin 3 → ZMod (towerSize L N k)) :
    let p := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let E := photonCube p x ℓ
    let B := univ.filter fun l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 ↦
      l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E
    ∑ l ∈ B, (towerLandauLayer L b k N j z l) ^ 2 ≤
      16 * (L : ℝ)⁻¹ ^ (j : ℕ) * R ^ 2 * (ℓ : ℝ) ^ 3 := by
  have trans {m n : ℕ} [NeZero m] [NeZero n] (e : m = n)
      (f : (Fin 3 → ZMod m) × Fin 3 → ℝ) (c : ℝ) :
      (∀ x, ∑ l ∈ univ.filter (fun l : (Fin 3 → ZMod m) × Fin 3 ↦
        l.1 ∈ photonCube (ZMod.torusCast _) x ℓ ∨ l.1 + ZMod.torusCast _ (Pi.single l.2 1) ∈
          photonCube (ZMod.torusCast _) x ℓ), f l ^ 2 ≤ c) →
      ∀ x, ∑ l ∈ univ.filter (fun l : (Fin 3 → ZMod n) × Fin 3 ↦
        l.1 ∈ photonCube (ZMod.torusCast _) x ℓ ∨ l.1 + ZMod.torusCast _ (Pi.single l.2 1) ∈
          photonCube (ZMod.torusCast _) x ℓ),
            (f (fun i ↦ ZMod.ringEquivCongr e.symm (l.1 i), l.2)) ^ 2 ≤ c := by
    subst n; simp only [ZMod.ringEquivCongr_refl_apply]; exact id
  have hg := hz ⟨j, hj⟩
  have h := trans (pow_mul_towerSize_rev L N k j) _ _ hg x
  simp only [towerLandauLayer, linkTransport_apply]
  apply h.trans_eq
  push_cast
  rw [inv_pow]; ring

/-- On every native box with radii at most `v₀^p₀`, the good event controls the
sum of the physical Landau layers with a side- and depth-independent constant. The
chamber sum uses all signed labels and both endpoints of each photon bond. -/
theorem sum_sq_towerLandau_and_phase_le_of_good {κ : Type*} [Fintype κ]
    (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L) (h4 : 4 ≤ L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t)
    (qb : Fin k → ℝ) {z : TowerBasisIndex (Fin 3) L κ N k → ℝ}
    (hz : z ∈ towerBox (Fin 3) L k N qb) {v p : ℝ} (hv : 0 < v) (hq : ∀ i, qb i ≤ v ^ p)
    (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k) (q : ℝ)
    (x : Fin 3 → ZMod (towerSize L N k)) :
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let J := ⌈2 * p * Real.logb L v⌉₊
    let ℓ := L ^ (2 * J)
    let proj := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let E := photonCube proj x ℓ
    let B := univ.filter fun l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 ↦
      l.1 ∈ E ∨ l.1 + proj (Pi.single l.2 1) ∈ E
    let S := E ×ˢ (univ : Finset (SignedPerm (Fin 3)))
    let A := fun l ↦ ∑ j, towerLandauLayer L b k N j z l
    let τ := fun y ↦ ‖Complex.exp (Complex.I * ((q * A (bondLinkCoord proj y) : ℝ) : ℂ)) - 1‖ ^ 2
    z ∈ towerLandauGood L b k N J ℓ (by omega) R →
      (∑ l ∈ B, A l ^ 2) ≤ 200 * R ^ 2 * E.card ∧
      (∑ y ∈ S, τ y) ≤ 67 * R ^ 2 * q ^ 2 * S.card := by
  intro R J ℓ proj E B S A τ hgood
  let sides := {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = M * t}
  let N₀ : ℕ+ := ⟨N, NeZero.pos _⟩
  have hS : N₀ ∈ sides := hN
  obtain ⟨t, ht, h13, he⟩ := hN
  have h2 : 2 ≤ N := by
    rw [he]; exact (by omega : 2 ≤ t).trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  obtain ⟨hrow, -, hR, -⟩ := isLUB_landauSchurSums_pos L hL (by omega) b hS h2
  have eR : sSup (landauRowSums L b sides) = R :=
    (lineFluctuationRowSup_toReal_eq_sSup hL (by omega) M b).symm
  rw [eR] at hrow hR
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast h4
  have hL1 : (1 : ℝ) < L := by linarith
  have hsmall : (Real.sqrt (L : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((Real.le_sqrt (by norm_num) (by positivity)).2
      (by linarith only [hLr]))
  have hℓ : ℓ ≤ towerSize L N k :=
    (Nat.pow_le_pow_right (NeZero.pos L) hcut).trans
      (by rw [towerSize_eq]; exact Nat.le_mul_of_pos_right _ (NeZero.pos N))
  have hinj : Injective (photonCubeSite proj x ℓ) := by
    intro u v h
    have h' := add_left_cancel
      (show x + proj (fun i ↦ (u i : ℤ)) = x + proj (fun i ↦ (v i : ℤ)) from h)
    funext i
    have hv' := congrArg (fun z ↦ (z i).val) h'
    simp only [proj, ZMod.torusCast_apply, Int.cast_natCast] at hv'
    rwa [ZMod.val_natCast_of_lt ((u i).isLt.trans_le hℓ),
      ZMod.val_natCast_of_lt ((v i).isLt.trans_le hℓ), ← Fin.ext_iff] at hv'
  have hc : E.card = ℓ ^ 3 := card_photonCube proj hinj
  let lo := univ.filter fun j : Fin k ↦ (j : ℕ) < J
  have h200 : ∑ l ∈ B, A l ^ 2 ≤ 200 * R ^ 2 * E.card := by
    apply sum_sq_layers_le_of_good B E.card k (fun j ↦ towerLandauLayer L b k N j z) lo L R
      hLr hR.le (card_incident_photonLinks_le proj E)
    · intro j hj
      rw [hc, Nat.cast_pow]
      exact sum_sq_towerLandauLayer_le_of_mem_good L b k N J ℓ (by omega) R hgood j
        (mem_filter.1 hj).2 x
    · intro l _
      have hset : univ \ lo = univ.filter (fun j : Fin k ↦ J ≤ (j : ℕ)) := by ext j; simp [lo]
      rw [hset]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_abs_layers_tail_le J (inv_nonneg.2 (Real.sqrt_nonneg _)) hsmall hR.le
        (Real.mul_inv_sqrt_pow_natCeil_le_one hL1 hv)
      intro j _
      apply abs_towerLandauLayer_le_of_mem_towerBox L b k N j qb hz
        (Real.rpow_nonneg hv.le _) (hq j.rev)
      intro y
      let m : ℕ+ := ⟨towerSize L N j.rev, NeZero.pos _⟩
      have hm : m ∈ sides := by
        refine ⟨L ^ (j.rev : ℕ) * t, hL.pow.mul ht,
          h13.trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _)), ?_⟩
        change towerSize L N j.rev = _
        rw [towerSize_eq, he]; ring
      exact hrow.1 ⟨j, m, hm, y, rfl⟩
  exact ⟨h200, sum_sq_phase_sub_one_le_of_link_energy proj E A q R h200⟩

end LatticeGauge.Abelian

/-- info: 'LatticeGauge.Abelian.pow_mul_towerSize_rev'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.pow_mul_towerSize_rev

/-- info: 'LatticeGauge.Abelian.towerLandauLayer'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerLandauLayer

/-- info: 'LatticeGauge.Abelian.abs_towerLandauLayer_le_of_mem_towerBox'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.abs_towerLandauLayer_le_of_mem_towerBox

/-- info: 'LatticeGauge.Abelian.sum_sq_towerLandauLayer_le_of_mem_good'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_sq_towerLandauLayer_le_of_mem_good

/-- info: 'LatticeGauge.Abelian.sum_sq_towerLandau_and_phase_le_of_good'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_sq_towerLandau_and_phase_le_of_good
