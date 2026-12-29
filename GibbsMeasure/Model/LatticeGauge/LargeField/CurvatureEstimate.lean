/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.OneStepCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartComb
public import GibbsMeasure.Model.LatticeGauge.LargeField.AveragingIteration
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.BranchTest
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanGauge

/-!
# The one-step curvature estimate (Lemma I-10-97)

YM3/YM3_main.tex @5d883a6, Lemma I-10-97 (L6082–6258), for the centred scheme at the carrier's
one-step map `lieMeanExtendedBlockAverageMap (meanThreshold L)` (`stepMean`), `G = SU(2)`, three
directions, on the torus `(ℤ/LN)^ι` blocked to `(ℤ/N)^ι`, `N ≥ 3`, `L ≥ 2`. For a coarse plaquette
`p' = p_{μν}(y₁)` let `𝖸` be the union of the four blocks of its corners:

* the box of `𝖸` in `ℤ^ι` (`plaquetteBoxHigh`, from `blockBoxLow`): its points lie over `𝖸`
  (`torusBlockIndex_torusCast_mem_corners`), and every bond of the torus with both end points in
  `𝖸` lifts to a bond of the box (`exists_lift_of_mem_corners`);
* `norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le`: **Lemma I-10-97** in its
  local form: if `|∂W(p) - 1| ≤ ϖ ≤ ϖ′_L` at every fine plaquette with corners in `𝖸`, then `W`
  lies in YM3's `S_c(ω_M)` (operator norm) at the four bonds `c` of `p'` (the average is defined)
  and `|∂𝓜(W)(p') - 1| ≤ ∑_p 𝖶(p', p) |∂W(p) - 1| + C₀^SO ϖ²` (I-10-99), with the kernel of
  (I-10-95), whose entries vanish off the plaquettes with corners in `𝖸`;
  `norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_sq`: (I-10-98),
  `≤ L² ϖ + C₀^SO ϖ²`.

The proof is the source's: the comb gauge of Lemma I-10-51 on the box with `s = 2L - 1`
(`exp_argSelfAdjoint_gaugeTransform_combGauge`) gives `W^u = e^{ia}` on `𝖸`,
`sup |a| ≤ π (2L - 1) ϖ ≤ r_*/4`; the covariance (I-10-60)
(`lieMeanExtendedBlockAverageMap_gaugeTransform`) conjugates the coarse plaquette; on `S_c` the
map is the complex branch (`coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_fin_two`),
which reads only `𝖸`;
`norm_plaquetteHolonomy_complexBlockAverage_sub_one_le` finishes. The source's `ϖ` is the maximum
over the plaquettes with corners in `𝖸`; here `ϖ` is any bound of them (the maximum is one).
-/

@[expose] public section

open NormedSpace Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-! ### The box of the four blocks of a coarse plaquette -/

section Box

variable (L) in
/-- The upper corner of the box in `ℤ^ι` of the four blocks of the corners of `p'`: the box of
the block of `p'.site` extended by `L` layers along both directions of `p'`. -/
def plaquetteBoxHigh (p' : LatticePlaquette (ι → ZMod N) ι) : ι → ℤ :=
  blockBoxHigh L p'.site p'.dir1 L + Pi.single p'.dir2 (L : ℤ)

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem plaquetteBoxHigh_apply (p' : LatticePlaquette (ι → ZMod N) ι) (κ : ι) :
    plaquetteBoxHigh L p' κ = blockBoxLow L p'.site κ + ((L : ℤ) - 1) +
      (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ + (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ := by
  have : (L / 2 : ℕ) ≤ L := Nat.div_le_self L 2
  simp only [plaquetteBoxHigh, blockBoxHigh, blockBoxLow, Pi.add_apply]
  ring

/-- **The box lies over the four blocks**: a point of the box of `p'` lies, in the torus, in the
block of a corner of `p'`. -/
theorem torusBlockIndex_torusCast_mem_corners (p' : LatticePlaquette (ι → ZMod N) ι)
    {v : ι → ℤ} (hv : v ∈ integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p')) :
    torusBlockIndex L N (ZMod.torusCast (L * N) v) ∈ p'.corners (Pi.single · 1) := by
  classical
  have hμν : p'.dir1 ≠ p'.dir2 := p'.dir1_lt_dir2.ne
  have hL := NeZero.pos L
  have h2 : (L / 2 : ℕ) ≤ L := Nat.div_le_self L 2
  have hb (κ : ι) : -((L / 2 : ℕ) : ℤ) ≤ v κ - blockCentreLift L p'.site κ ∧
      v κ - blockCentreLift L p'.site κ ≤ (L : ℤ) - 1 - (L / 2 : ℕ) +
        (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ + (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ := by
    have h := hv κ
    rw [plaquetteBoxHigh_apply] at h
    have hlow : blockBoxLow L p'.site κ = blockCentreLift L p'.site κ - (L / 2 : ℕ) := rfl
    rw [hlow] at h
    constructor <;> omega
  have hs₁ : (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) p'.dir1 = L := Pi.single_eq_same _ _
  have hs₂ : (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) p'.dir2 = L := Pi.single_eq_same _ _
  have hs₁₂ : (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) p'.dir2 = 0 := Pi.single_eq_of_ne hμν.symm _
  have hs₂₁ : (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) p'.dir1 = 0 := Pi.single_eq_of_ne hμν _
  obtain ⟨i, hiL, hi₀, hi₁⟩ : ∃ i : ℕ, i ≤ L ∧
      -((L / 2 : ℕ) : ℤ) ≤ v p'.dir1 - blockCentreLift L p'.site p'.dir1 - i ∧
      v p'.dir1 - blockCentreLift L p'.site p'.dir1 - i < (L : ℤ) - (L / 2 : ℕ) := by
    have h := hb p'.dir1
    rw [hs₁, hs₂₁] at h
    by_cases hc : (L : ℤ) - (L / 2 : ℕ) ≤ v p'.dir1 - blockCentreLift L p'.site p'.dir1
    · exact ⟨L, le_rfl, by omega, by omega⟩
    · exact ⟨0, Nat.zero_le _, by omega, by omega⟩
  obtain ⟨j, hjL, hj₀, hj₁⟩ : ∃ j : ℕ, j ≤ L ∧
      -((L / 2 : ℕ) : ℤ) ≤ v p'.dir2 - blockCentreLift L p'.site p'.dir2 - j ∧
      v p'.dir2 - blockCentreLift L p'.site p'.dir2 - j < (L : ℤ) - (L / 2 : ℕ) := by
    have h := hb p'.dir2
    rw [hs₂, hs₁₂] at h
    by_cases hc : (L : ℤ) - (L / 2 : ℕ) ≤ v p'.dir2 - blockCentreLift L p'.site p'.dir2
    · exact ⟨L, le_rfl, by omega, by omega⟩
    · exact ⟨0, Nat.zero_le _, by omega, by omega⟩
  let m : ι → ℤ := fun κ ↦ v κ - blockCentreLift L p'.site κ -
    (Pi.single p'.dir1 (i : ℤ) : ι → ℤ) κ - (Pi.single p'.dir2 (j : ℤ) : ι → ℤ) κ
  have hm' : m ∈ (blockOffsets L : Finset (ι → ℤ)) := by
    refine mem_blockOffsets.2 fun κ ↦ ?_
    by_cases h1 : κ = p'.dir1
    · subst h1
      simp only [m, Pi.single_eq_same, Pi.single_eq_of_ne hμν, sub_zero]
      exact ⟨hi₀, hi₁⟩
    · by_cases h2' : κ = p'.dir2
      · subst h2'
        simp only [m, Pi.single_eq_same, Pi.single_eq_of_ne hμν.symm, sub_zero]
        exact ⟨hj₀, hj₁⟩
      · have h := hb κ
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2'] at h
        simp only [m, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2', sub_zero]
        constructor <;> omega
  have key : ZMod.torusCast (L * N) v = torusBlockCenter L N p'.site +
      ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)) + i • Pi.single p'.dir1 1 +
        j • Pi.single p'.dir2 1 := by
    rw [sum_zsmul_single_one, ← torusCast_blockCentreLift]
    funext κ
    simp only [ZMod.torusCast_apply, Pi.add_apply, Pi.smul_apply, m]
    by_cases h1 : κ = p'.dir1
    · subst h1
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hμν, smul_zero, add_zero, sub_zero,
        nsmul_eq_mul, mul_one]
      push_cast
      ring
    · by_cases h2' : κ = p'.dir2
      · subst h2'
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hμν.symm, smul_zero, add_zero,
          sub_zero, nsmul_eq_mul, mul_one]
        push_cast
        ring
      · simp only [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2', smul_zero, add_zero,
          sub_zero]
        push_cast
        ring
  rw [key]
  exact torusBlockIndex_add_nsmul_mem_corners L p' hm' hiL hjL

omit [NeZero L] [NeZero N] in
/-- A site over a corner of `p'` sits, coordinatewise, in the block of `p'.site` or the next one,
the next one only along the two directions of `p'`. -/
theorem exists_le_one_of_mem_corners {p' : LatticePlaquette (ι → ZMod N) ι}
    {x : ι → ZMod (L * N)} (hx : torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) (κ : ι) :
    ∃ j : ℕ, j ≤ 1 ∧ torusBlockIndex L N x κ = p'.site κ + j ∧
      (L : ℤ) * j ≤ (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ +
        (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ := by
  classical
  have hμν : p'.dir1 ≠ p'.dir2 := p'.dir1_lt_dir2.ne
  rw [corners_eq] at hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have h0 : (0 : ℤ) ≤ (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ := by
    by_cases h : κ = p'.dir1
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have h0' : (0 : ℤ) ≤ (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ := by
    by_cases h : κ = p'.dir2
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rcases hx with h | h | h | h <;> rw [h]
  · exact ⟨0, zero_le_one, by simp, by simpa using add_nonneg h0 h0'⟩
  · by_cases hκ : κ = p'.dir1
    · subst hκ
      exact ⟨1, le_rfl, by simp, by simp at h0' ⊢; linarith⟩
    · exact ⟨0, zero_le_one, by simp [Pi.single_eq_of_ne hκ], by
        simpa using add_nonneg h0 h0'⟩
  · by_cases hκ : κ = p'.dir2
    · subst hκ
      exact ⟨1, le_rfl, by simp, by simp at h0 ⊢; linarith⟩
    · exact ⟨0, zero_le_one, by simp [Pi.single_eq_of_ne hκ], by
        simpa using add_nonneg h0 h0'⟩
  · by_cases hκ : κ = p'.dir1
    · subst hκ
      exact ⟨1, le_rfl, by simp [Pi.single_eq_of_ne hμν], by
        simp [Pi.single_eq_of_ne hμν]⟩
    · by_cases hκ' : κ = p'.dir2
      · subst hκ'
        exact ⟨1, le_rfl, by simp [Pi.single_eq_of_ne hμν.symm], by
          simp [Pi.single_eq_of_ne hμν.symm]⟩
      · exact ⟨0, zero_le_one, by simp [Pi.single_eq_of_ne hκ, Pi.single_eq_of_ne hκ'], by
          simpa using add_nonneg h0 h0'⟩

/-- **The bonds over the four blocks lift to the box** (`N ≥ 3`, so the four blocks do not wrap):
a bond `l` of the torus with both end points over corners of `p'` is the image of a bond of
`ℤ^ι` with both end points in the box of `p'`. -/
theorem exists_lift_of_mem_corners (hN : 3 ≤ N) {p' : LatticePlaquette (ι → ZMod N) ι}
    {l : LatticeLink (ι → ZMod (L * N)) ι}
    (h₁ : torusBlockIndex L N l.site ∈ p'.corners (Pi.single · 1))
    (h₂ : torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈ p'.corners (Pi.single · 1)) :
    ∃ m : ι → ℤ, m ∈ integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') ∧
      m + Pi.single l.dir 1 ∈ integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') ∧
        ZMod.torusCast (L * N) m = l.site := by
  classical
  have hL := NeZero.pos L
  have hLN : (L : ℤ) * N ≥ 3 * L := by
    have h3 : ((L * 3 : ℕ) : ℤ) ≤ ((L * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left L hN
    push_cast at h3
    linarith
  have hlow : ∀ κ, blockBoxLow L p'.site κ = (L : ℤ) * (p'.site κ).val := fun κ ↦ by
    simp only [blockBoxLow, blockCentreLift]
    push_cast
    ring
  have hsm (κ : ι) : (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ +
      (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ ≤ L := by
    have hμν : p'.dir1 ≠ p'.dir2 := p'.dir1_lt_dir2.ne
    by_cases h : κ = p'.dir1
    · subst h; simp [Pi.single_eq_of_ne hμν]
    · by_cases h' : κ = p'.dir2
      · subst h'; simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  let D : (ι → ZMod (L * N)) → ι → ℤ := fun x κ ↦
    (((x κ).val : ℤ) - L * (p'.site κ).val) % (L * N)
  have hbox : ∀ x : ι → ZMod (L * N), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1) →
      ∀ κ, (0 : ℤ) ≤ D x κ ∧ D x κ < L + ((Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ +
        (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ) := by
    intro x hx κ
    obtain ⟨j, hj1, hjx, hjκ⟩ := exists_le_one_of_mem_corners hx κ
    have h := emod_mem_of_torusBlockIndex hN hj1 hjx
    have hj0 : (0 : ℤ) ≤ L * j := by positivity
    simp only [D]
    exact ⟨by omega, by omega⟩
  have hmem : ∀ x : ι → ZMod (L * N), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1) →
      blockBoxLow L p'.site + D x ∈ integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') := by
    intro x hx κ
    have h := hbox x hx κ
    rw [Pi.add_apply, plaquetteBoxHigh_apply]
    constructor <;> omega
  have hcast : ∀ x : ι → ZMod (L * N),
      ZMod.torusCast (L * N) (blockBoxLow L p'.site + D x) = x :=
    fun x ↦ funext fun κ ↦ by
      simp only [D]
      rw [ZMod.torusCast_apply, Pi.add_apply, hlow, Int.cast_add,
        show ((L : ℤ) * N) = ((L * N : ℕ) : ℤ) by push_cast; ring, ZMod.intCast_mod]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hD : D (l.site + Pi.single l.dir 1) = D l.site + Pi.single l.dir 1 := funext fun κ ↦ by
    set v := (l.site κ).val
    set P : ℤ := L * (p'.site κ).val
    set δ : ℤ := (Pi.single l.dir (1 : ℤ) : ι → ℤ) κ
    have hδ : δ = 0 ∨ δ = 1 := by
      by_cases hκ : κ = l.dir
      · subst hκ; simp [δ]
      · simp [δ, Pi.single_eq_of_ne hκ]
    have hval : (((l.site + Pi.single l.dir 1 : ι → ZMod (L * N)) κ).val : ℤ) =
        ((v : ℤ) + δ) % (L * N) := by
      have e : (l.site + Pi.single l.dir 1 : ι → ZMod (L * N)) κ =
          (((v : ℤ) + δ : ℤ) : ZMod (L * N)) := by
        have hδc : ((δ : ℤ) : ZMod (L * N)) =
            (Pi.single l.dir (1 : ZMod (L * N)) : ι → _) κ := by
          by_cases hκ : κ = l.dir
          · subst hκ; simp [δ]
          · simp [δ, Pi.single_eq_of_ne hκ]
        rw [Int.cast_add, hδc, Int.cast_natCast, ZMod.natCast_zmod_val, Pi.add_apply]
      rw [e, ZMod.val_intCast]
      push_cast
      rfl
    have hb := hbox l.site h₁ κ
    have hs := hsm κ
    change ((((l.site + Pi.single l.dir 1 : ι → ZMod (L * N)) κ).val : ℤ) - P) % (L * N) =
      (v - P) % (L * N) + δ
    rw [hval]
    have key : ((v + δ) % (L * N) - P) % (L * N) = ((v - P) % (L * N) + δ) % (L * N) := by
      change Int.ModEq _ _ _
      calc (v + δ) % (L * N) - P ≡ v + δ - P [ZMOD (L * N)] :=
            (Int.mod_modEq _ _).sub_right _
        _ = (v - P) + δ := by ring
        _ ≡ (v - P) % (L * N) + δ [ZMOD (L * N)] := ((Int.mod_modEq _ _).symm).add_right _
    have hb' : (0 : ℤ) ≤ (v - P) % (L * N) ∧
        (v - P) % (L * N) < L + ((Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ +
          (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ) := hb
    rw [key, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨blockBoxLow L p'.site + D l.site, hmem _ h₁, ?_, hcast _⟩
  rw [add_assoc, ← hD]
  exact hmem _ h₂

end Box

/-! ### Conjugation and the four links -/

section Links

omit [NeZero L] [NeZero N] in
/-- **The two end points of a bond of `p'` are corners of `p'`.** -/
theorem mem_corners_of_mem_links {p' : LatticePlaquette (ι → ZMod N) ι}
    {c : LatticeLink (ι → ZMod N) ι} (hc : c ∈ p'.links (Pi.single · 1)) :
    c.site ∈ p'.corners (Pi.single · 1) ∧
      c.site + Pi.single c.dir 1 ∈ p'.corners (Pi.single · 1) := by
  classical
  rw [corners_eq]
  rcases LatticePlaquette.mem_links.1 hc with rfl | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (add_right_comm _ _ _)))⟩
  · exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩

omit [NeZero L] [NeZero N] in
/-- A field of units equal, on the four links of a plaquette, to the image of an `SU(n)` field has
the same plaquette matrix. -/
theorem coe_plaquetteHolonomy_eq_of_links {M : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    {Z : LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ} {p : LatticePlaquette (ι → ZMod M) ι}
    (h : ∀ l ∈ p.links (Pi.single · 1), ((Z l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = V l) :
    ((plaquetteHolonomy (Pi.single · 1) Z p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      ((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) := by
  classical
  set φ : Matrix.specialUnitaryGroup n ℂ →* (Matrix n n ℂ)ˣ :=
    Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary
  have hφ (g : Matrix.specialUnitaryGroup n ℂ) : ((φ g : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = g :=
    by simp [φ, Unitary.val_toUnits_apply]
  have hZ : ∀ l ∈ p.links (Pi.single · 1), Z l = φ (V l) := fun l hl ↦
    Units.ext ((h l hl).trans (hφ _).symm)
  have e : plaquetteHolonomy (Pi.single · 1) Z p = φ (plaquetteHolonomy (Pi.single · 1) V p) := by
    simp only [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [hZ _ (LatticePlaquette.mem_links.2 (Or.inl rfl)),
      hZ _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inl rfl))),
      hZ _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl rfl)))),
      hZ _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl))))]
  rw [e, hφ]

omit [NeZero L] [NeZero N] in
/-- **A plaquette of `e^{ia}` against a gauge transform**: if `e^{ia(l)} = W^u(l)` on the four
links of `q`, then `|∂e^{ia}(q) - 1| = |∂W(q) - 1|` (unitary conjugation). -/
theorem norm_coe_plaquetteHolonomy_expField_sub_one_eq {M : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] {a : LatticeLink (ι → ZMod M) ι → Matrix n n ℂ}
    {u : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ}
    {W : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    {q : LatticePlaquette (ι → ZMod M) ι}
    (h : ∀ l ∈ q.links (Pi.single · 1), exp (Complex.I • a l) =
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W l :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (expField a) q : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) W q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ := by
  rw [coe_plaquetteHolonomy_eq_of_links (V := gaugeTransform LatticeLink.site
    (LatticeLink.target (Pi.single · 1)) u W) fun l hl ↦ by rw [coe_expField]; exact h l hl,
    plaquetteHolonomy_gaugeTransform, norm_coe_specialUnitary_mul_mul_inv_sub_one]

end Links

/-! ### The comb gauge on the box and the estimate -/

section Estimate

/-- **The comb gauge on the box of `p'`** (Lemma I-10-51 at `s = 2L - 1`, three directions,
`N ≥ 3`; YM3 L6114–6122): if `|∂W(p) - 1| ≤ ϖ` at every plaquette with corners over `p'` and
`2 (2L - 1) ϖ < 2`, the comb gauge `u` from the centre of the block of `p'.site` gives, on every
bond `l` with both end points over corners of `p'`, `W^u(l) = e^{i a⁰(l)}`, `a⁰ = arg W^u`, and
`|a⁰(l)| ≤ π (2L - 1) ϖ`. -/
theorem exp_argSelfAdjoint_combGauge_of_mem_corners (hd : Fintype.card ι = 3)
    (hN : 3 ≤ N) {p' : LatticePlaquette (ι → ZMod N) ι}
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ} {ϖ : ℝ}
    (hϖ0 : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ϖ)
    (h2 : 2 * ((2 * L - 1 : ℕ) : ℝ) * ϖ < 2) {l : LatticeLink (ι → ZMod (L * N)) ι}
    (h₁ : torusBlockIndex L N l.site ∈ p'.corners (Pi.single · 1))
    (h₂ : torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈ p'.corners (Pi.single · 1)) :
    exp (Complex.I • (Unitary.argSelfAdjoint
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) (toUnitaryField W))
          (toUnitaryField W) l) : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) (toUnitaryField W))
          (toUnitaryField W) l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) ∧
      ‖Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1))
          (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) (toUnitaryField W))
          (toUnitaryField W) l)‖ ≤ Real.pi * ((2 * L - 1 : ℕ) : ℝ) * ϖ := by
  classical
  obtain ⟨m, hm, hm', hml⟩ := exists_lift_of_mem_corners hN h₁ h₂
  have hl' : l = ⟨ZMod.torusCast (L * N) m, l.dir⟩ := by rw [hml]
  have hL := NeZero.pos L
  have hLN : ((L * N : ℕ) : ℤ) ≥ 3 * L := by
    have h3 : ((L * 3 : ℕ) : ℤ) ≤ ((L * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left L hN
    push_cast at h3 ⊢
    linarith
  have h2L : 2 * (L / 2 : ℕ) ≤ L := Nat.mul_div_le L 2
  have hsm (κ : ι) : 0 ≤ (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ ∧
      0 ≤ (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ ∧
      (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ + (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ ≤ L := by
    have hμν : p'.dir1 ≠ p'.dir2 := p'.dir1_lt_dir2.ne
    by_cases h : κ = p'.dir1
    · subst h; simp [Pi.single_eq_of_ne hμν]
    · by_cases h' : κ = p'.dir2
      · subst h'; simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  have hlow (κ : ι) : blockBoxLow L p'.site κ = blockCentreLift L p'.site κ - (L / 2 : ℕ) := rfl
  have hy : blockCentreLift L p'.site ∈
      integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') := fun κ ↦ by
    rw [plaquetteBoxHigh_apply, hlow]
    have := hsm κ
    constructor <;> omega
  have hK : ∀ κ, 2 * (plaquetteBoxHigh L p' κ - blockCentreLift L p'.site κ) <
      ((L * N : ℕ) : ℤ) ∧ 2 * (blockCentreLift L p'.site κ - blockBoxLow L p'.site κ) <
        ((L * N : ℕ) : ℤ) := fun κ ↦ by
    rw [plaquetteBoxHigh_apply, hlow]
    have := hsm κ
    constructor <;> omega
  have hs : ∀ κ, plaquetteBoxHigh L p' κ - blockBoxLow L p'.site κ ≤ ((2 * L - 1 : ℕ) : ℤ) :=
    fun κ ↦ by
      rw [plaquetteBoxHigh_apply]
      have := hsm κ
      omega
  have hWb : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W)
          ⟨ZMod.torusCast (L * N) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ϖ := by
    intro p hp hp'
    have hd12 : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
    have hconv : ∀ v : ι → ℤ, (∀ κ, p.site κ ≤ v κ ∧
        v κ ≤ (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 : ι → ℤ) κ) →
        v ∈ integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') := fun v hv κ ↦ by
      have := hp κ
      have := hp' κ
      have := hv κ
      constructor <;> omega
    have hsg (d κ : ι) : (0 : ℤ) ≤ (Pi.single d (1 : ℤ) : ι → ℤ) κ ∧
        (Pi.single d (1 : ℤ) : ι → ℤ) κ ≤ 1 := by
      by_cases h : κ = d
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have hc : ∀ x ∈ (⟨ZMod.torusCast (L * N) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
        LatticePlaquette (ι → ZMod (L * N)) ι).corners (Pi.single · 1),
        torusBlockIndex L N x ∈ p'.corners (Pi.single · 1) := by
      intro x hx
      rw [corners_eq] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have e₁ : ZMod.torusCast (L * N) p.site + Pi.single p.dir1 1 =
          ZMod.torusCast (L * N) (p.site + Pi.single p.dir1 1) := by
        rw [map_add, ZMod.torusCast_single]
      have e₂ : ZMod.torusCast (L * N) p.site + Pi.single p.dir2 1 =
          ZMod.torusCast (L * N) (p.site + Pi.single p.dir2 1) := by
        rw [map_add, ZMod.torusCast_single]
      have e₃ : ZMod.torusCast (L * N) p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 =
          ZMod.torusCast (L * N) (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) := by
        rw [map_add, map_add, ZMod.torusCast_single, ZMod.torusCast_single]
      rcases hx with rfl | rfl | rfl | rfl
      · exact torusBlockIndex_torusCast_mem_corners p' hp
      · rw [e₁]
        refine torusBlockIndex_torusCast_mem_corners p' (hconv _ fun κ ↦ ?_)
        have := hsg p.dir1 κ
        have := hsg p.dir2 κ
        simp only [Pi.add_apply]
        constructor <;> omega
      · rw [e₂]
        refine torusBlockIndex_torusCast_mem_corners p' (hconv _ fun κ ↦ ?_)
        have := hsg p.dir1 κ
        have := hsg p.dir2 κ
        simp only [Pi.add_apply]
        constructor <;> omega
      · rw [e₃]
        exact torusBlockIndex_torusCast_mem_corners p' hp'
    have h := hW _ hc
    simpa only [plaquetteHolonomy, squareHolonomy, toUnitaryField, ← map_inv, ← map_mul,
      Matrix.specialUnitaryGroup.coe_toUnitary] using h
  obtain ⟨hexp, hnorm⟩ := exp_argSelfAdjoint_gaugeTransform_combGauge hd
    (Finset.nodup_toList (Finset.univ : Finset ι))
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) hϖ0 hWb hs h2 hy hK hm hm'
  rw [torusCast_blockCentreLift] at hexp hnorm
  rw [hl']
  exact ⟨hexp, hnorm⟩

/-- **On `S_c` the step map is the complex branch of `e^{ia}`** where `e^{ia} = W` on the bonds of
the double block of `c` (YM3 L6128–6132;
`coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_fin_two` and locality,
`complexBlockAverage_congr`). -/
theorem coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_expField
    (hd : Fintype.card ι ≤ 3) (hL : 1 ≤ L) {c : LatticeLink (ι → ZMod N) ι}
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hS : W ∈ doubleBlockSmallSet (Fin 2) L N (meanThreshold L) c)
    {a : LatticeLink (ι → ZMod (L * N)) ι → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      (torusBlockIndex L N l.site = c.site ∨
        torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      exp (Complex.I • a l) = (W l : Matrix (Fin 2) (Fin 2) ℂ)) :
    (lieMeanExtendedBlockAverageMap (meanThreshold L) L N W c : Matrix (Fin 2) (Fin 2) ℂ) =
      (complexBlockAverage L N (expField a) c : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_fin_two hd
    (meanThreshold_pos hL) le_rfl hS]
  refine congrArg Units.val (complexBlockAverage_congr fun l h₁ h₂ ↦ Units.ext ?_)
  rw [Unitary.val_toUnits_apply, coe_expField, h l h₁ h₂]
  rfl

/-- **The coarse plaquette under a fine gauge transformation** (YM3 L6128–6132, (I-10-60)): the
coarse plaquette of `𝓜(W^u)` is that of `𝓜(W)` conjugated by `u`, at the same distance from `1`. -/
theorem norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_gaugeTransform
    (hd : Fintype.card ι ≤ 3) (hL : 1 ≤ L)
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (p' : LatticePlaquette (ι → ZMod N) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (lieMeanExtendedBlockAverageMap (meanThreshold L) L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)) p' :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1)
        (lieMeanExtendedBlockAverageMap (meanThreshold L) L N W) p' :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
  rw [lieMeanExtendedBlockAverageMap_gaugeTransform
    (isLieMeanThreshold_fin_two_of_le_meanThreshold (L := L) hd (meanThreshold_pos hL) le_rfl)
    N u W, plaquetteHolonomy_gaugeTransform]
  exact norm_coe_specialUnitary_mul_mul_inv_sub_one _ _

/-- **The core of Lemma I-10-97** (YM3 L6123–6253): if a gauge transform `W^u` equals `e^{ia}` on
the bonds over the four blocks of `p'`, with `a` self-adjoint, `sup |a| ≤ s`, `4 s ≤ r_*`, and `W`
lies in `S_c(ω_M)` (normalised Hilbert–Schmidt) at the four bonds of `p'`, then
`|∂𝓜(W)(p') - 1| ≤ ∑_p 𝖶(p', p) |∂W(p) - 1| + (35 L² + 40 r_*⁻²) s²`. -/
theorem norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_of_exp
    (hd : Fintype.card ι ≤ 3) (hL : 1 ≤ L) (p' : LatticePlaquette (ι → ZMod N) ι)
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {a : LatticeLink (ι → ZMod (L * N)) ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hsa : ∀ l, IsSelfAdjoint (a l)) {s : ℝ} (ha : ‖a‖ ≤ s)
    (hs : 4 * s ≤ averageLogRadius (Fintype.card ι) L)
    (hY : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusBlockIndex L N l.site ∈ p'.corners (Pi.single · 1) →
      torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈ p'.corners (Pi.single · 1) →
        exp (Complex.I • a l) =
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W l :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
    (hS : ∀ c ∈ p'.links (Pi.single · 1), W ∈ doubleBlockSmallSet (Fin 2) L N (meanThreshold L) c) :
    ‖((plaquetteHolonomy (Pi.single · 1)
        (lieMeanExtendedBlockAverageMap (meanThreshold L) L N W) p' :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      ∑ p, squareKernel L p' p *
          ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ +
        (35 * (L : ℝ) ^ 2 + 40 * (averageLogRadius (Fintype.card ι) L)⁻¹ ^ 2) * s ^ 2 := by
  have hYc : ∀ c ∈ p'.links (Pi.single · 1), ∀ x : ι → ZMod (L * N),
      (torusBlockIndex L N x = c.site ∨ torusBlockIndex L N x = c.site + Pi.single c.dir 1) →
        torusBlockIndex L N x ∈ p'.corners (Pi.single · 1) := fun c hc x hx ↦ by
    rcases hx with hx | hx
    · rw [hx]; exact (mem_corners_of_mem_links hc).1
    · rw [hx]; exact (mem_corners_of_mem_links hc).2
  have hM : ∀ c ∈ p'.links (Pi.single · 1),
      (lieMeanExtendedBlockAverageMap (meanThreshold L) L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) c :
          Matrix (Fin 2) (Fin 2) ℂ) =
        (complexBlockAverage L N (expField a) c : Matrix (Fin 2) (Fin 2) ℂ) := fun c hc ↦
    coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_expField hd hL
      ((gaugeTransform_mem_doubleBlockSmallSet_iff u W).2 (hS c hc))
      fun l h₁ h₂ ↦ hY l (hYc c hc _ h₁) (hYc c hc _ h₂)
  have hunit : ∀ c ∈ p'.links (Pi.single · 1),
      (complexBlockAverage L N (expField a) c : Matrix (Fin 2) (Fin 2) ℂ) ∈
        unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun c hc ↦ by
    rw [← hM c hc]
    exact Matrix.specialUnitaryGroup_le_unitaryGroup (SetLike.coe_mem _)
  have hmain := norm_plaquetteHolonomy_complexBlockAverage_sub_one_le L p' hsa ha hs hunit
  have hP1 : ((plaquetteHolonomy (Pi.single · 1) (complexBlockAverage L N (expField a)) p' :
      (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((plaquetteHolonomy (Pi.single · 1) (lieMeanExtendedBlockAverageMap (meanThreshold L) L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)) p' :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) :=
    coe_plaquetteHolonomy_eq_of_links fun c hc ↦ (hM c hc).symm
  have hfine := sum_squareKernel_mul_congr L p' (f := fun p ↦
      ‖((plaquetteHolonomy (Pi.single · 1) (expField a) p : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖) (g := fun p ↦
      ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖) fun m hm i hi j hj ↦ by
    have hq := corners_squarePlaquette_subset L p' hm hi hj
    exact norm_coe_plaquetteHolonomy_expField_sub_one_eq fun l hl ↦
      hY l (hq ⟨l, hl, Or.inl rfl⟩) (hq ⟨l, hl, Or.inr rfl⟩)
  rw [← norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_gaugeTransform hd hL u W p', ← hP1,
    ← hfine]
  exact hmain

/-- **Lemma I-10-97, the one-step curvature estimate** (YM3 L6082–6098, (I-10-99), proof
L6109–6253), for the centred scheme at the carrier's one-step map
`lieMeanExtendedBlockAverageMap (meanThreshold L)` (YM3's `𝓜` on `S_c`), `G = SU(2)`, three
directions, `L ≥ 2`, `N ≥ 3`: if `|∂W(p) - 1| ≤ ϖ ≤ ϖ′_L` at every fine plaquette with corners in
`𝖸` (the four blocks of the corners of `p'`), then the average is defined at the four bonds of
`p'` (`W ∈ S_c(ω_M)`, operator norm) and
`|∂𝓜(W)(p') - 1| ≤ ∑_p 𝖶(p', p) |∂W(p) - 1| + C₀^SO ϖ²`. -/
theorem norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le
    (hd : Fintype.card ι = 3) (hL : 2 ≤ L) (hN : 3 ≤ N) (p' : LatticePlaquette (ι → ZMod N) ι)
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ} {ϖ : ℝ}
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ϖ)
    (hϖ : ϖ ≤ oneStepCurvatureRadius (Fintype.card ι) L) :
    (∀ c ∈ p'.links (Pi.single · 1),
      W ∈ doubleBlockSmallSetOf (Fin 2) L N (‖·‖) (meanThreshold L) c) ∧
    ‖((plaquetteHolonomy (Pi.single · 1)
        (lieMeanExtendedBlockAverageMap (meanThreshold L) L N W) p' :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      ∑ p, squareKernel L p' p *
          ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ +
        oneStepCurvatureConstant (Fintype.card ι) L * ϖ ^ 2 := by
  classical
  have hL0 := NeZero.pos L
  have h00 : (0 : ι → ℤ) ∈ (blockOffsets L : Finset (ι → ℤ)) :=
    mem_blockOffsets.2 fun _ ↦ by simp only [Pi.zero_apply]; constructor <;> omega
  have hϖ0 : 0 ≤ ϖ := (norm_nonneg _).trans (hW _ fun x hx ↦
    corners_squarePlaquette_subset L p' h00 hL0 hL0 hx)
  -- the constants (YM3 L6115–6122)
  have hr := averageLogRadius_pos (Fintype.card ι) L
  have hr16 := averageLogRadius_le (Fintype.card ι) L
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hπ := Real.pi_pos
  have hπ2 := Real.two_le_pi
  have hϖ8 : ϖ ≤ averageLogRadius (Fintype.card ι) L / (8 * Real.pi * L) :=
    hϖ.trans (min_le_right _ _)
  have hϖM : ϖ < meanThreshold L :=
    hϖ.trans_lt (oneStepCurvatureRadius_lt_meanThreshold (by omega))
  have hs2 : ((2 * L - 1 : ℕ) : ℝ) = 2 * L - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hσ0 : 0 ≤ Real.pi * ((2 * L - 1 : ℕ) : ℝ) * ϖ := by positivity
  have hσL : Real.pi * ((2 * L - 1 : ℕ) : ℝ) * ϖ ≤ 2 * Real.pi * L * ϖ := by
    rw [hs2]
    nlinarith
  have hLϖ : 2 * Real.pi * L * ϖ ≤ averageLogRadius (Fintype.card ι) L / 4 := by
    have h := mul_le_mul_of_nonneg_left hϖ8 (by positivity : (0 : ℝ) ≤ 2 * Real.pi * L)
    have hL0' : (L : ℝ) ≠ 0 := by positivity
    have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have e : 2 * Real.pi * L * (averageLogRadius (Fintype.card ι) L / (8 * Real.pi * L)) =
        averageLogRadius (Fintype.card ι) L / 4 := by
      field_simp
      ring
    linarith
  have hσ4 : 4 * (Real.pi * ((2 * L - 1 : ℕ) : ℝ) * ϖ) ≤ averageLogRadius (Fintype.card ι) L := by
    linarith
  have h2 : 2 * ((2 * L - 1 : ℕ) : ℝ) * ϖ < 2 := by
    have h1 : 2 * ((2 * L - 1 : ℕ) : ℝ) * ϖ ≤ Real.pi * ((2 * L - 1 : ℕ) : ℝ) * ϖ := by
      have : (0 : ℝ) ≤ ((2 * L - 1 : ℕ) : ℝ) * ϖ := by positivity
      nlinarith
    linarith
  -- the comb gauge `u` and `W^u = e^{ia}` on `𝖸` (YM3 L6114–6132)
  have hcomb : combGauge Finset.univ.toList (torusBlockCenter L N p'.site) (toUnitaryField W) =
      Matrix.specialUnitaryGroup.toUnitary ∘
        combGauge Finset.univ.toList (torusBlockCenter L N p'.site) W :=
    funext fun x ↦ (map_pathHolonomy W Matrix.specialUnitaryGroup.toUnitary _ _).symm
  have hWU : toUnitaryField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) W) W) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) (toUnitaryField W))
        (toUnitaryField W) := by
    rw [toUnitaryField_gaugeTransform, hcomb]
  obtain ⟨a, ha⟩ : ∃ a : LatticeLink (ι → ZMod (L * N)) ι → Matrix (Fin 2) (Fin 2) ℂ,
      a = fun l ↦ if torusBlockIndex L N l.site ∈ p'.corners (Pi.single · 1) ∧
        torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈ p'.corners (Pi.single · 1) then
          (Unitary.argSelfAdjoint (toUnitaryField (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1))
              (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) W) W) l) :
                Matrix (Fin 2) (Fin 2) ℂ) else 0 := ⟨_, rfl⟩
  have hY : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusBlockIndex L N l.site ∈ p'.corners (Pi.single · 1) →
      torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈ p'.corners (Pi.single · 1) →
        exp (Complex.I • a l) =
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) W) W l :
              Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∧
          ‖a l‖ ≤ Real.pi * ((2 * L - 1 : ℕ) : ℝ) * ϖ := by
    intro l h₁ h₂
    have h := exp_argSelfAdjoint_combGauge_of_mem_corners hd hN hϖ0 hW h2 h₁ h₂
    rw [← hWU] at h
    rw [ha]
    simp only [h₁, h₂, and_self, ite_true]
    exact ⟨h.1.trans (Matrix.specialUnitaryGroup.coe_toUnitary _), h.2⟩
  have hsa : ∀ l, IsSelfAdjoint (a l) := fun l ↦ by
    rw [ha]
    dsimp only
    split_ifs
    · exact (Unitary.argSelfAdjoint _).2
    · exact IsSelfAdjoint.zero _
  have hanorm : ‖a‖ ≤ Real.pi * ((2 * L - 1 : ℕ) : ℝ) * ϖ :=
    (pi_norm_le_iff_of_nonneg hσ0).2 fun l ↦ by
      by_cases h : torusBlockIndex L N l.site ∈ p'.corners (Pi.single · 1) ∧
          torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈ p'.corners (Pi.single · 1)
      · exact (hY l h.1 h.2).2
      · rw [ha]
        simp only [h, ite_false, norm_zero]
        exact hσ0
  -- the average is defined at the four bonds (YM3 L6123–6127)
  have hS : ∀ c ∈ p'.links (Pi.single · 1),
      W ∈ doubleBlockSmallSetOf (Fin 2) L N (‖·‖) (meanThreshold L) c :=
    fun c hc p hp ↦ (hW p fun x hx ↦ by
      rcases hp hx with h | h
      · rw [h]; exact (mem_corners_of_mem_links hc).1
      · rw [h]; exact (mem_corners_of_mem_links hc).2).trans_lt hϖM
  refine ⟨hS, ?_⟩
  have hcore := norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_of_exp
    (by omega) (by omega) p' (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) W) hsa
    hanorm hσ4 (fun l h₁ h₂ ↦ (hY l h₁ h₂).1)
    fun c hc ↦ doubleBlockSmallSetOf_norm_subset _ c (hS c hc)
  refine hcore.trans (add_le_add le_rfl ?_)
  -- the constant (YM3 L6252–6253)
  have hσsq : (Real.pi * ((2 * L - 1 : ℕ) : ℝ) * ϖ) ^ 2 ≤ (2 * Real.pi * L) ^ 2 * ϖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hσ0 hσL 2
  have hC : 0 ≤ 35 * (L : ℝ) ^ 2 + 40 * (averageLogRadius (Fintype.card ι) L)⁻¹ ^ 2 := by
    positivity
  unfold oneStepCurvatureConstant
  calc _ ≤ (35 * (L : ℝ) ^ 2 + 40 * (averageLogRadius (Fintype.card ι) L)⁻¹ ^ 2) *
        ((2 * Real.pi * L) ^ 2 * ϖ ^ 2) := mul_le_mul_of_nonneg_left hσsq hC
    _ = _ := by ring

/-- **(I-10-98)** (YM3 L6102–6105, L6254–6257): under the hypotheses of Lemma I-10-97,
`|∂𝓜(W)(p') - 1| ≤ L² ϖ + C₀^SO ϖ²` (the row sum `L²` of the kernel). -/
theorem norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_sq
    (hd : Fintype.card ι = 3) (hL : 2 ≤ L) (hN : 3 ≤ N) (p' : LatticePlaquette (ι → ZMod N) ι)
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ} {ϖ : ℝ}
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ϖ)
    (hϖ : ϖ ≤ oneStepCurvatureRadius (Fintype.card ι) L) :
    ‖((plaquetteHolonomy (Pi.single · 1)
        (lieMeanExtendedBlockAverageMap (meanThreshold L) L N W) p' :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      (L : ℝ) ^ 2 * ϖ + oneStepCurvatureConstant (Fintype.card ι) L * ϖ ^ 2 := by
  have h := (norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le hd hL hN p' hW
    hϖ).2
  have hk := sum_squareKernel_mul_le L p' (f := fun p ↦
    ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖) (ϖ := ϖ) fun m hm i hi j hj ↦
    hW _ fun x hx ↦ corners_squarePlaquette_subset L p' hm hi hj hx
  linarith

end Estimate

end LatticeGauge.LargeField
