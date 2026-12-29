/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineRightInverse

/-!
# The defect of the local lift of the line sums squares to zero under separation

On the torus `(ℤ/n)^ι` with nested domains `Ω` of the blocks of side `L ^ j` and the bonds of the
levels (`LevelBond univ L k Ω`, T. Bałaban, CMP 99 (1985), 389, (3.16)), the local lift
`J₀ b = ∑_c Ψ_c b_c` of colour data on the bonds (`liftMap`, the columns `liftProfile`) has the
defect `E = S⁻¹ Q J₀ - I` (`liftDefect`; `Q` the line sums at the trivial gauge field, `S` the
weights `m^{d+2}`, `m = L^j`). Under the separation `ϱ > 2 d (L + 2) + 2` of the domains:

* `blockLineSum_liftProfile_eq_zero_or_eq_zero`: **two consecutive readings are excluded**: if
  the bond `r` reads the column of a bond `c` one level below it, no bond `s` one level above `r`
  reads the column of `r`. Otherwise a site of layer `j` (a corner of `c`) and a site of layer
  `j + 2` (a corner of `s`) are within `2 d (L^j + L^{j+1} + L^{j+2})` of each other, against the
  separation at level `j + 1`;
* `liftDefect_apply_eq_sum_of_separated`: the defect at a bond `s` is `m_s^{-(d+2)}` times the
  sum, over the bonds `c` one level below `s`, of the line sum on `s` of the column of `c` times
  `b_c`;
* `liftDefect_sq_eq_zero`: **`E² = 0`**;
* `liftRaw_eq_liftMap_comp_one_sub`: the raw lift `J₀ ∑_{i ≤ k} (-E)^i` (`liftRaw`, whose line
  sums are exactly `m^{d+2} b`, `levelLineSum_one_liftRaw`) is `J₀ (1 - E)`: the column of `c` of
  the exact lift is `Ψ_c` minus the columns `Ψ_r` of the bonds `r` one level above `c`, with the
  coefficients `E_{rc}`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **Two consecutive readings are excluded, link by link** under the separation
`ϱ ≥ 2 d (L + 2)`: for bonds of the levels `c`, `r`, `s` of the levels `j`, `j + 1`, `j + 2`, a link
`x + t e` read by `r` (`x` in the block of `r`, `t < L^{j+1}`, `e` the direction of `r`) and a link
`x' + t' e'` read by `s` are not both in the supports of the columns of `c` and of `r`. -/
theorem liftProfile_eq_zero_or_liftProfile_eq_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c r s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (hcr : (c.1.1.1 : ℕ) + 1 = r.1.1.1) (hrs : (r.1.1.1 : ℕ) + 1 = s.1.1.1)
    {x x' : ι → ZMod n} {t t' : ℕ} (hx : blockCorner L r.1.1.1 x = r.1.1.2)
    (ht : t < L ^ (r.1.1.1 : ℕ)) (hx' : blockCorner L s.1.1.1 x' = s.1.1.2)
    (ht' : t' < L ^ (s.1.1.1 : ℕ)) :
    liftProfile L k Ω c r.1.2 (x + t • (Pi.single r.1.2 1 : ι → ZMod n)) = 0 ∨
      liftProfile L k Ω r s.1.2 (x' + t' • (Pi.single s.1.2 1 : ι → ZMod n)) = 0 := by
  have hL : 0 < L := hgeom.one_le
  have hks : (s.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 s.1.1.1.2
  have hLnc : L ^ (c.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L (by omega)).trans hgeom.pow_dvd
  have hLnr : L ^ (r.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L (by omega)).trans hgeom.pow_dvd
  have hLns : L ^ (s.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hks).trans hgeom.pow_dvd
  by_contra hcon
  obtain ⟨hz0, hz'0⟩ := not_or.1 hcon
  -- the link read by `r` in the column of `c`, and the link read by `s` in the column of `r`
  have hzc := blockCorner_of_liftProfile_ne_zero hgeom c hz0
  have hzr : blockCorner L r.1.1.1 (x + t • (Pi.single r.1.2 1 : ι → ZMod n)) = r.1.1.2 ∨
      blockCorner L r.1.1.1 (x + t • (Pi.single r.1.2 1 : ι → ZMod n)) =
        r.1.1.2 + (L ^ (r.1.1.1 : ℕ)) • (Pi.single r.1.2 1 : ι → ZMod n) := by
    have := blockCorner_add_nsmul_single hL hLnr x r.1.2 ht.le
    rwa [hx] at this
  have hz'r := blockCorner_of_liftProfile_ne_zero hgeom r hz'0
  have hz's : blockCorner L s.1.1.1 (x' + t' • (Pi.single s.1.2 1 : ι → ZMod n)) = s.1.1.2 ∨
      blockCorner L s.1.1.1 (x' + t' • (Pi.single s.1.2 1 : ι → ZMod n)) =
        s.1.1.2 + (L ^ (s.1.1.1 : ℕ)) • (Pi.single s.1.2 1 : ι → ZMod n) := by
    have := blockCorner_add_nsmul_single hL hLns x' s.1.2 ht'.le
    rwa [hx'] at this
  -- a corner of `c` of layer `j` and a corner of `s` of layer `j + 2`
  obtain ⟨hyc, -, -, hlayc, -⟩ := c.2
  obtain ⟨hys, -, -, hlays, -⟩ := s.2
  obtain ⟨wc, hwc, hwcl⟩ : ∃ w, (w = c.1.1.2 ∨
      w = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) ∧
      layer k Ω w = c.1.1.1 := by
    rcases hlayc with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  obtain ⟨ws, hws, hwsl⟩ : ∃ w, (w = s.1.1.2 ∨
      w = s.1.1.2 + (L ^ (s.1.1.1 : ℕ)) • (Pi.single s.1.2 1 : ι → ZMod n)) ∧
      layer k Ω w = s.1.1.1 := by
    rcases hlays with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have hwcb : blockCorner L c.1.1.1 wc = c.1.1.2 ∨
      blockCorner L c.1.1.1 wc =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := by
    rcases hwc with rfl | rfl
    · exact Or.inl hyc
    · exact Or.inr (by rw [blockCorner_add_pow_smul_single hL hLnc, hyc])
  have hwsb : blockCorner L s.1.1.1 ws = s.1.1.2 ∨
      blockCorner L s.1.1.1 ws =
        s.1.1.2 + (L ^ (s.1.1.1 : ℕ)) • (Pi.single s.1.2 1 : ι → ZMod n) := by
    rcases hws with rfl | rfl
    · exact Or.inl hys
    · exact Or.inr (by rw [blockCorner_add_pow_smul_single hL hLns, hys])
  -- the chain of distances
  have hd1 := (dist_le_mul_of_val_sub_lt (p := c.1.1.2)
    (val_sub_lt_two_mul_of_blockCorner hL hwcb) (val_sub_lt_two_mul_of_blockCorner hL hzc)).trans
    (Nat.mul_le_mul_left (Fintype.card ι) (Nat.sub_le (2 * L ^ (c.1.1.1 : ℕ)) 1))
  have hd2 := (dist_le_mul_of_val_sub_lt (p := r.1.1.2)
    (val_sub_lt_two_mul_of_blockCorner hL hzr) (val_sub_lt_two_mul_of_blockCorner hL hz'r)).trans
    (Nat.mul_le_mul_left (Fintype.card ι) (Nat.sub_le (2 * L ^ (r.1.1.1 : ℕ)) 1))
  have hd3 := (dist_le_mul_of_val_sub_lt (p := s.1.1.2)
    (val_sub_lt_two_mul_of_blockCorner hL hz's) (val_sub_lt_two_mul_of_blockCorner hL hwsb)).trans
    (Nat.mul_le_mul_left (Fintype.card ι) (Nat.sub_le (2 * L ^ (s.1.1.1 : ℕ)) 1))
  have ht1 := (torus_connected (ι := ι) (n := n)).dist_triangle (u := wc)
    (v := x + t • (Pi.single r.1.2 1 : ι → ZMod n)) (w := ws)
  have ht2 := (torus_connected (ι := ι) (n := n)).dist_triangle
    (u := x + t • (Pi.single r.1.2 1 : ι → ZMod n))
    (v := x' + t' • (Pi.single s.1.2 1 : ι → ZMod n)) (w := ws)
  have hnat := ht1.trans (add_le_add hd1 (ht2.trans (add_le_add hd2 hd3)))
  -- the separation at level `j + 1`
  set j : ℕ := (c.1.1.1 : ℕ) with hj
  have hr : (r.1.1.1 : ℕ) = j + 1 := hcr.symm
  have hs : (s.1.1.1 : ℕ) = j + 1 + 1 := by omega
  rw [hr, hs] at hnat
  have hwcΩ : wc ∉ Ω (j + 1) := not_mem_of_layer_lt (k := k) (by omega) (by omega)
  have hwsΩ : ws ∈ Ω (j + 1 + 1) := mem_of_le_layer hgeom.nested (by omega) (by omega)
  have hsepd := hsep (j + 1) (by omega) (by omega) wc hwcΩ ws hwsΩ
  have hreal : (((𝕋 : SimpleGraph (ι → ZMod n)).dist wc ws : ℕ) : ℝ) ≤
      Fintype.card ι * (2 * (L : ℝ) ^ j) +
        (Fintype.card ι * (2 * (L : ℝ) ^ (j + 1)) +
          Fintype.card ι * (2 * (L : ℝ) ^ (j + 1 + 1))) := by
    exact_mod_cast hnat
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hP : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by linarith) j
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e1 : (L : ℝ) ^ (j + 1) = L * (L : ℝ) ^ j := pow_succ' (L : ℝ) j
  have e2 : (L : ℝ) ^ (j + 1 + 1) = L * (L * (L : ℝ) ^ j) := by rw [pow_succ', e1]
  rw [e1] at hsepd hreal
  rw [e2] at hreal
  have hLP : (0 : ℝ) < L * (L : ℝ) ^ j := by positivity
  have hdP : (Fintype.card ι : ℝ) * (L : ℝ) ^ j ≤ Fintype.card ι * (L * (L : ℝ) ^ j) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP.le hL1) hd0
  have hρ : 2 * Fintype.card ι * ((L : ℝ) + 2) * (L * (L : ℝ) ^ j) ≤ ϱ * (L * (L : ℝ) ^ j) :=
    mul_le_mul_of_nonneg_right hϱ hLP.le
  linarith

/-- **Two consecutive readings are excluded** under the separation `ϱ ≥ 2 d (L + 2)`: for bonds of
the levels `c`, `r`, `s` of the levels `j`, `j + 1`, `j + 2`, either `s` does not read the column
of `r` or `r` does not read the column of `c` (the line sums of the columns vanish). -/
theorem blockLineSum_liftProfile_eq_zero_or_eq_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c r s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (hcr : (c.1.1.1 : ℕ) + 1 = r.1.1.1) (hrs : (r.1.1.1 : ℕ) + 1 = s.1.1.1) :
    blockLineSum L s.1.1.1 (liftProfile L k Ω r) s.1.2 s.1.1.2 = 0 ∨
      blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 = 0 := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  unfold blockLineSum at h1 h2
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨t, ht, hz0⟩ := exists_ne_zero_of_sum_ne_zero hx0
  obtain ⟨x', hx', hx'0⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨t', ht', hz'0⟩ := exists_ne_zero_of_sum_ne_zero hx'0
  rw [mem_filter] at hx hx'
  rcases liftProfile_eq_zero_or_liftProfile_eq_zero hgeom hϱ hsep c r s hcr hrs hx.2
    (mem_range.1 ht) hx'.2 (mem_range.1 ht') with h | h
  · exact hz0 h
  · exact hz'0 h

/-- **The defect at a bond is the reading of the columns one level below it** (under the
separation `ϱ > 2 d L + 2`): `E b (s) = m_s^{-(d+2)} ∑_{c, j_c + 1 = j_s} (Q_s Ψ_c) b_c`. -/
theorem liftDefect_apply_eq_sum_of_separated (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼)
    (s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    liftDefect univ o L k Ω b s = (((L : ℝ) ^ (s.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ •
      ∑ c, if (c.1.1.1 : ℕ) + 1 = s.1.1.1 then
        blockLineSum L s.1.1.1 (liftProfile L k Ω c) s.1.2 s.1.1.2 • b c else 0 := by
  have hL : 0 < L := hgeom.one_le
  have h := levelLineSum_sub_smul_eq_of_columns o hgeom hϱ hsep (liftProfile L k Ω)
    (fun c _ _ h ↦ blockCorner_of_liftProfile_ne_zero hgeom c h)
    (fun c c' h ↦ blockLineSum_liftProfile_of_lt hgeom c c' h)
    (fun c _ μ hy ↦ blockLineSum_liftProfile hgeom c hy μ) b _ (euclideanField_liftMap b) s
  have hm : ((L : ℝ) ^ (s.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) ≠ 0 := by positivity
  rw [liftDefect_apply, ← h, smul_sub, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- **The defect of the local lift squares to zero** under the separation `ϱ > 2 d (L + 2) + 2`:
`E (E b) = 0` for every colour datum `b` on the bonds of the levels. -/
theorem liftDefect_liftDefect_apply_eq_zero (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    liftDefect univ o L k Ω (liftDefect univ o L k Ω b) = 0 := by
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ₁ : 2 * Fintype.card ι * L + 2 < ϱ := by nlinarith
  have hϱ₂ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ := by linarith
  funext s
  rw [liftDefect_apply_eq_sum_of_separated o hgeom hϱ₁ hsep, Pi.zero_apply]
  refine (congrArg _ (sum_eq_zero fun r _ ↦ ?_)).trans (smul_zero _)
  by_cases hrs : (r.1.1.1 : ℕ) + 1 = s.1.1.1
  · rw [ite_eq_left hrs, liftDefect_apply_eq_sum_of_separated o hgeom hϱ₁ hsep]
    by_cases h0 : blockLineSum L s.1.1.1 (liftProfile L k Ω r) s.1.2 s.1.1.2 = 0
    · rw [h0, zero_smul]
    · refine (congrArg _ ((congrArg _ (sum_eq_zero fun c _ ↦ ?_)).trans (smul_zero _))).trans
        (smul_zero _)
      by_cases hcr : (c.1.1.1 : ℕ) + 1 = r.1.1.1
      · rw [ite_eq_left hcr]
        rcases blockLineSum_liftProfile_eq_zero_or_eq_zero hgeom hϱ₂ hsep c r s hcr hrs with
          h | h
        · exact absurd h h0
        · rw [h, zero_smul]
      · exact ite_eq_right hcr
  · exact ite_eq_right hrs

/-- **`E² = 0`** for the defect of the local lift, under the separation `ϱ > 2 d (L + 2) + 2`. -/
theorem liftDefect_sq_eq_zero (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) :
    liftDefect (κ := κ) univ o L k Ω ^ 2 = 0 :=
  LinearMap.ext fun b ↦ by
    rw [sq, Module.End.mul_apply, liftDefect_liftDefect_apply_eq_zero o hgeom hϱ hsep]
    rfl

/-- **The raw lift is `J₀ (1 - E)`** under the separation `ϱ > 2 d (L + 2) + 2`: the Neumann
series `∑_{i ≤ k} (-E)^i` of `liftRaw` stops at `i = 1`. -/
theorem liftRaw_eq_liftMap_comp_one_sub (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) :
    liftRaw (κ := κ) univ o L k Ω = liftMap univ L k Ω ∘ₗ (1 - liftDefect univ o L k Ω) := by
  have hE2 := liftDefect_sq_eq_zero (κ := κ) o hgeom hϱ hsep
  have hpow : ∀ i, liftDefect (κ := κ) univ o L k Ω ^ (i + 1 + 1) = 0 := fun i ↦ by
    rw [add_assoc, pow_add, hE2, mul_zero]
  rw [liftRaw]
  congr 1
  rcases k with _ | k
  · have hE : liftDefect (κ := κ) univ o L 0 Ω = 0 := by
      simpa using liftDefect_pow_eq_zero (κ := κ) (S := univ) (o := o) hgeom
    simp [hE]
  · rw [sum_range_succ', sum_range_succ']
    simp only [hpow, smul_zero, sum_const_zero, zero_add, pow_one, pow_zero, one_smul]
    module

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.liftProfile_eq_zero_or_liftProfile_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.liftProfile_eq_zero_or_liftProfile_eq_zero

/-- info:
'LatticeGauge.Multiscale.blockLineSum_liftProfile_eq_zero_or_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockLineSum_liftProfile_eq_zero_or_eq_zero

/-- info:
'LatticeGauge.Multiscale.liftDefect_apply_eq_sum_of_separated'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.liftDefect_apply_eq_sum_of_separated

/-- info:
'LatticeGauge.Multiscale.liftDefect_liftDefect_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.liftDefect_liftDefect_apply_eq_zero

/-- info:
'LatticeGauge.Multiscale.liftDefect_sq_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.liftDefect_sq_eq_zero

/-- info:
'LatticeGauge.Multiscale.liftRaw_eq_liftMap_comp_one_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.liftRaw_eq_liftMap_comp_one_sub
