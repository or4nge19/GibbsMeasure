/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLog
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage

/-!
# The linear part of the tower of averages is the gauge-average kernel

T. Bałaban, CMP 98 (1985), (212)–(213), CMP 99 (1985), (3.19): for Bałaban's contours
`F_n = {Γ_n}`, `Γ_n = axialWord o n` the axial word of the order `o`, the iterated linear average
of gauge transformations (`iterGaugeAverageLinear`, the linear part of the logarithm of the tower,
`hasFDerivAt_gaugeTowerLog_zero`) is

  `(Q′_k(U) μ)(z) = ∑_{x ∈ B^k(z)} L^{-k d} U(Γ^{(k)}_{z, x}) μ(x) U(Γ^{(k)}_{z, x})⋆`

(`iterGaugeAverageLinear_axialWord_apply`), `B^k(z)` the sites of the finest torus in the block of
level `0` of `z` (`towerIndex L N k 0 x = z`) and `U(Γ^{(k)}_{z, x}) = averageFrame A L N k o U k x`
the contour variable of depth `k`: the kernel of `Multiscale.gaugeAverageKernel` (which is
`averageFrame` at the depth of the layer of the cell).

The proof compares the two recursions: the tower of averages removes the finest level, the
contour variable the coarsest step. Re-rooting the tower at the averaged field
(`levelFieldN_succ_of_le`, `averageStep_succ_of_lt`, `averageStep_succ_self`) gives
`U(Γ^{(k+1)}_{z, x}) = Ū(Γ^{(k)}_{z, x'}) U(Γ_{x', x})`, `x'` the block of `x`
(`averageFrame_succ_tower`), and the sums over the offsets of the blocks recombine into the sum
over the finest sites (`Abelian.sum_sum_blockOffsets_torusBlockCenter_add`).
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ} [NeZero L]
  [NeZero N]

/-! ### Re-rooting the tower at the averaged field -/

omit [NeZero L] [NeZero N] in
/-- The averaged fields of levels `j ≤ k` of the tower of depth `k + 1` are those of the tower of
depth `k` of the averaged field. -/
theorem levelFieldN_succ_of_le (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A) {j : ℕ} (hj : j ≤ k) :
    levelFieldN A L N (k + 1) U j =
      levelFieldN A L N k (torusBlockAverageMap L (towerSize L N k) U) j := by
  rw [levelFieldN, levelFieldN, dite_eq_left (by omega), dite_eq_left (by omega)]
  exact levelField_succ_castSucc k U ⟨j, by omega⟩

variable (o : List ι)

/-- The steps of the contour variable below the finest level re-root at the averaged field. -/
theorem averageStep_succ_of_lt (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A) {i : ℕ} (hi : i + 1 ≤ k)
    (x : ι → ZMod (towerSize L N (k + 1))) :
    averageStep A L N (k + 1) o U i x =
      averageStep A L N k o (torusBlockAverageMap L (towerSize L N k) U) i
        (torusBlockIndex L (towerSize L N k) x) := by
  simp only [averageStep]
  rw [levelFieldN_succ_of_le k U hi, towerIndex_succ_eq_towerIndex_torusBlockIndex (by omega) x,
    towerIndex_succ_eq_towerIndex_torusBlockIndex hi x]

/-- The finest step of the contour variable is the axial transport by `U` from the centre of the
block of `x` to `x`. -/
theorem averageStep_succ_self (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A)
    (x : ι → ZMod (towerSize L N (k + 1))) :
    averageStep A L N (k + 1) o U k x =
      pathHolonomy (Pi.single · 1) U
        (torusBlockCenter L (towerSize L N k) (torusBlockIndex L (towerSize L N k) x))
        (axialWord o (torusBlockOffset L (towerSize L N k) x)) := by
  simp only [averageStep]
  rw [levelFieldN_self, towerIndex_self,
    towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl x, towerIndex_self]

/-- **The contour variable re-rooted**: `U(Γ^{(m+1)}_x) = Ū(Γ^{(m)}_{x'}) U(Γ_{x', x})` for
`m ≤ k`, `x'` the block of `x`. -/
theorem averageFrame_succ_tower (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A) {m : ℕ} (hm : m ≤ k)
    (x : ι → ZMod (towerSize L N (k + 1))) :
    averageFrame A L N (k + 1) o U (m + 1) x =
      averageFrame A L N k o (torusBlockAverageMap L (towerSize L N k) U) m
          (torusBlockIndex L (towerSize L N k) x) *
        averageStep A L N (k + 1) o U k x := by
  induction m with
  | zero =>
    rw [averageFrame_succ, averageFrame_zero, averageFrame_zero, mul_one, one_mul]
    congr 1
  | succ m ih =>
    rw [averageFrame_succ, ih (by omega), averageFrame_succ, ← mul_assoc]
    congr 1
    have e : k + 1 - (m + 1 + 1) = k - (m + 1) := by omega
    rw [e]
    exact congrArg (· * _) (averageStep_succ_of_lt o k U (by omega) x)

/-! ### The kernel -/

/-- One linear average with Bałaban's contours: the sum over the offsets of the block of the
transports of `μ` along the axial words. -/
theorem gaugeAverageLinear_axialWord_apply {M : ℕ} [NeZero M]
    (U : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (μ : (ι → ZMod (L * M)) → A)
    (z : ι → ZMod M) :
    gaugeAverageLinear (fun n ↦ ({axialWord o n} : Finset (List (ι × Bool)))) L M
        (Unitary.toUnits ∘ U) μ z =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        (((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (axialWord o n) :
            unitary A) : A) *
          μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) (axialWord o n)) *
          star ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (axialWord o n) :
            unitary A) : A)) := by
  rw [gaugeAverageLinear_apply, contourAverage]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_singleton, card_singleton, Nat.cast_one, inv_one, one_smul, ← map_pathHolonomy,
    ← map_inv, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv,
    Unitary.coe_star]

/-- **One linear average against a coarse kernel**: for Bałaban's contours,
`∑_{x' ∈ P} w Fr(x') (q(U) μ)(x') Fr(x')⋆ = ∑_{x : x' ∈ P} w L^{-d} (Fr(x') U(Γ_x)) μ(x) (⋯)⋆`,
`x'` the block of `x` and `Γ_x` the axial word from its centre to `x`. -/
theorem sum_gaugeAverageLinear_axialWord_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {M : ℕ} [NeZero M]
    (U : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (μ : (ι → ZMod (L * M)) → A)
    (Fr : (ι → ZMod M) → unitary A) (P : (ι → ZMod M) → Prop) [DecidablePred P] (w : ℝ) :
    ∑ x' ∈ univ.filter P, w • ((Fr x' : A) *
        gaugeAverageLinear (fun n ↦ ({axialWord o n} : Finset (List (ι × Bool)))) L M
          (Unitary.toUnits ∘ U) μ x' * star (Fr x' : A)) =
      ∑ x ∈ univ.filter (fun x ↦ P (torusBlockIndex L M x)),
        (w * ((L : ℝ) ^ Fintype.card ι)⁻¹) •
          (((Fr (torusBlockIndex L M x) * pathHolonomy (Pi.single · 1) U
              (torusBlockCenter L M (torusBlockIndex L M x))
              (axialWord o (torusBlockOffset L M x)) : unitary A) : A) * μ x *
            star ((Fr (torusBlockIndex L M x) * pathHolonomy (Pi.single · 1) U
              (torusBlockCenter L M (torusBlockIndex L M x))
              (axialWord o (torusBlockOffset L M x)) : unitary A) : A)) := by
  set G : (ι → ZMod (L * M)) → A := fun x ↦
    if P (torusBlockIndex L M x) then
      (w * ((L : ℝ) ^ Fintype.card ι)⁻¹) •
        (((Fr (torusBlockIndex L M x) * pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L M (torusBlockIndex L M x))
            (axialWord o (torusBlockOffset L M x)) : unitary A) : A) * μ x *
          star ((Fr (torusBlockIndex L M x) * pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L M (torusBlockIndex L M x))
            (axialWord o (torusBlockOffset L M x)) : unitary A) : A))
      else 0 with hG
  rw [sum_filter, sum_filter, ← Abelian.sum_sum_blockOffsets_torusBlockCenter_add]
  refine sum_congr rfl fun x' _ ↦ ?_
  rw [gaugeAverageLinear_axialWord_apply o U μ x']
  split_ifs with hx'
  · rw [mul_sum, sum_mul, smul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hbox := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) x'
      (mem_blockOffsets.1 hn)
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    change _ = G _
    rw [hG]
    simp only
    rw [hbox.1, hbox.2]
    simp only [hx', ↓reduceIte]
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, Submonoid.coe_mul, star_mul]
    congr 1
    noncomm_ring
  · refine (sum_eq_zero fun n hn ↦ ?_).symm
    have hbox := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) x'
      (mem_blockOffsets.1 hn)
    rw [sum_zsmul_single_one]
    change G _ = 0
    rw [hG]
    simp only
    rw [hbox.1]
    simp only [hx', ↓reduceIte]

open Classical in
/-- **The linear part of the tower is the gauge-average kernel** (CMP 98 (212)–(213), CMP 99
(3.19)): with Bałaban's contours `F_n = {axialWord o n}`,
`(Q′_k(U) μ)(z) = ∑_{x ∈ B^k(z)} L^{-k d} U(Γ^{(k)}_{z, x}) μ(x) U(Γ^{(k)}_{z, x})⋆`,
`U(Γ^{(k)}_{z, x}) = averageFrame A L N k o U k x`. -/
theorem iterGaugeAverageLinear_axialWord_apply (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (k : ℕ) :
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
      (μ : (ι → ZMod (towerSize L N k)) → A) (z : ι → ZMod N),
      iterGaugeAverageLinear A (fun n ↦ ({axialWord o n} : Finset (List (ι × Bool)))) L N k U
          μ z =
        ∑ x ∈ univ.filter (fun x ↦ towerIndex L N k 0 x = z),
          ((L : ℝ) ^ (Fintype.card ι * k))⁻¹ •
            ((averageFrame A L N k o U k x : A) * μ x *
              star (averageFrame A L N k o U k x : A)) := by
  induction k with
  | zero =>
    intro U μ (z : ι → ZMod (towerSize L N 0))
    change μ z = _
    rw [sum_filter, Finset.sum_eq_single_of_mem z (mem_univ _)]
    · split_ifs with h
      · simp
      · exact absurd (towerIndex_self _) h
    · intro b _ hb
      split_ifs with h
      · exact absurd ((towerIndex_self _).symm.trans h) hb
      · rfl
  | succ k ih =>
    intro U μ z
    set U' := torusBlockAverageMap L (towerSize L N k) U with hU'
    change iterGaugeAverageLinear A _ L N k U'
      (gaugeAverageLinear (fun n ↦ ({axialWord o n} : Finset (List (ι × Bool)))) L
        (towerSize L N k) (Unitary.toUnits ∘ U) μ) z = _
    rw [ih U' _ z]
    refine (sum_gaugeAverageLinear_axialWord_eq o ho ho' (M := towerSize L N k) U μ
      (averageFrame A L N k o U' k) (fun x' ↦ towerIndex L N k 0 x' = z) _).trans ?_
    have hw : ((L : ℝ) ^ (Fintype.card ι * k))⁻¹ * ((L : ℝ) ^ Fintype.card ι)⁻¹ =
        ((L : ℝ) ^ (Fintype.card ι * (k + 1)))⁻¹ := by
      rw [← mul_inv, ← pow_add, mul_add, mul_one]
    refine sum_congr (filter_congr fun x _ ↦ ?_) fun x _ ↦ ?_
    · rw [towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.zero_le k) x]
    · rw [hw, averageFrame_succ_tower o k U le_rfl x, averageStep_succ_self o k U x]
      rfl

end LatticeGauge
