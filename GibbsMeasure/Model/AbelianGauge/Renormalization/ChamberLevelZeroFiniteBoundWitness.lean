/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroFiniteBoundStep

/-!
# A witness of the bound of `F` at level zero at a full datum

QED3.tex 31a47c5 prop:rgnl-finite-bounds (eq:rgnl-F-bound, l.11822–11824) at `k = 0`, in the
order of constants of the print (l.20847–20849, l.20912–20921, l.21145–21148): for every large
power `M` of `L`, every charge below a ceiling that depends on `M` and every volume `K'`, a fully
displayed non-degenerate datum at which every hypothesis of
`exists_pow_chargeCeiling_levelZeroFiniteActivity_bound` holds, with the bound and its right side
positive. The left side is not shown non-zero.

* `AbelianGauge.exists_pow_chargeCeiling_levelZeroFiniteActivity_bound_witness`: the witness, in the
  form that binds its own constants and displays the datum for every value of the parameters.

## References

* QED3.tex 31a47c5: l.11580–11590, l.11822–11824, l.20847–20849, l.20912–20921, l.21145–21148.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory ExteriorAlgebra Filter Topology
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer SimpleGraph CubicalCell

section LevelZeroFiniteBoundWitness

/-- **Witness of the bound of `F` at level zero at a fully displayed datum** (QED3.tex 31a47c5
prop:rgnl-finite-bounds, eq:rgnl-F-bound l.11822–11824 at `k = 0`, with the data of
prop:rgnl-finite-locality l.11580–11590; the order of constants l.20847–20849, l.20912–20921 and
l.21145–21148). WHAT IT DOES NOT SHOW, said first: the left side `‖F(z, Y)‖` is not shown non-zero
(the right side is shown positive); the datum is one field with one non-zero link value (the two
connections are the same field `δ_{l₀}`), one polymer `Y = {0}` and the corner of the box; the
weaker-than-print items of `exists_pow_chargeCeiling_levelZeroFiniteActivity_bound` apply (the
basis `bE`, `0 ≤ θ < 1` and `p` fixed first; the fermion constants existential). FORM OF THE
WITNESS: the statement binds its own rate `κ`, its own eventual set of powers `M` of `L` and its own
ceiling `ē`, and asserts for EVERY such `M`, every `0 < q ≤ ē` and every `K'` a fully displayed
datum at which every hypothesis of the theorem holds; in the proof `κ` and the eventual set are
those of the theorem (by `obtain`) and `ē = min (min ē₁ ē₂) (1/2)` with `ē₁` its ceiling at `M`.
The theorem's hypotheses contain its constants only as bounds this "for every" covers: `ē` only
through `q ≤ ē`, the eventual set only through `∀ᶠ M`; `κ` enters no hypothesis (only the bound
and the condition `c_S q^{1/4-5ε} ≤ 1`, both restated). THE DATUM, every component by an equation:
`μ = 1`, `Γ = γ₅` (`chamberGammaFive`), `α = 1`, `m = q`, the two linear orders lifted from
`Fintype.equivFin`, `𝒳` the connected polymers of `(ℤ/L K')³`, `p₀ = (-log q)^p`,
`w_l = h_0/4 = activityLegWeight (q^{-1/4}/4) (q^{-1/4+ε}/4)`, `ζ₀ = (δ_{l₀}, δ_{l₀})` with
`l₀ = ⟨0, 0⟩` and `δ_{l₀} = Pi.single l₀ 1`, `Y = {0}`, `z = (p₀, …, p₀)`. THE HYPOTHESES, each a
conjunct: `0 ≤ 1` (for `μ` and `α`); `γ₅` hermitian, `γ₅² = 1`, `γ₅ γ_i γ₅ = -γ_i`;
`‖q‖ ≤ 8 q^{3/4-8ε}`; the characterisation of `𝒳`; `ζ₀ ∈ R̃_0^- × 𝔛_0` (the real gauge part
`B₀ = δ_{l₀}` with potential `0`, the global part `0`); `Y ∈ 𝒳`; `p₀ ∈ [-p₀, p₀]`; the equations for
`p₀` and `w_l` hold by the display. NON-DEGENERATE, each a conjunct: `m ≠ 0`; `δ_{l₀}` is not
constant (`δ_{l₀} ⟨0, 0⟩ ≠ δ_{l₀} ⟨0, 1⟩`, so also `ζ₀.2 ≠ 0`). CONCLUSION at the datum: the bound
`‖F(z, Y)‖_{(h_0/4; w_W)} ≤ 36 c_X² K₀² q^{1/4-5ε} e^{-(κ-2κ₀-2) d(Y)}` and its right side is
positive. Proof: the theorem at the datum; the domain bounds `1, 2, 4` of `δ_{l₀}`
(`isLocallyRegular_of_norm_le`, `isDifferenceBounded_of_norm_le`) lie below `q^{-3/4+iε}` and
`q^{-1+2ε}, q^{-1+3ε}` for small `q` (`tendsto_rpow_neg_nhdsGT_zero`). -/
theorem exists_pow_chargeCeiling_levelZeroFiniteActivity_bound_witness {κb : Type*} [Fintype κb]
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (p : ℝ) :
    ∃ κ : ℝ, 7 * decay₀ + 7 ≤ κ ∧
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧
      ∀ q : ℝ, 0 < q → q ≤ ē → 0 < (-Real.log q) ^ p ∧ 0 ≤ q ∧
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * q ^ (1 / 4 - 5 * ε) ≤ 1 ∧
      ∀ (K' : ℕ) [NeZero K'],
      letI : LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2)) :=
        LinearOrder.lift' _ (Fintype.equivFin _).injective
      letI : LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) :=
        LinearOrder.lift' _ (Fintype.equivFin _).injective
      (0 : ℝ) ≤ 1 ∧ chamberGammaFive.IsHermitian ∧ chamberGammaFive * chamberGammaFive = 1 ∧
      (∀ i, chamberGammaFive * chamberGamma i * chamberGammaFive = -chamberGamma i) ∧
      ‖(q : ℂ)‖ ≤ 8 * q ^ (3 / 4 - 8 * ε) ∧ (q : ℂ) ≠ 0 ∧
      (∀ X, X ∈ connectedPolymers (L * K') ↔ ((SimpleGraph.cubeWallGraph (Fin 3)
        (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L * K')))).Connected) ∧
      (Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) (1 : ℂ),
          Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3))
            (1 : ℂ)) ∈
        splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - q ^ ε) * connectionThreshold q ε 1) ((1 - q ^ ε) * connectionThreshold q ε 2)
          ((1 - q ^ ε) * connectionThreshold q ε 3) (connectionThreshold q ε 1)
          (connectionThreshold q ε 2) (connectionThreshold q ε 3) ×ˢ
          differenceDomain (L ^ 0) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) ∧
      (Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) (1 : ℂ) :
          LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ⟨0, 0⟩ ≠
        (Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) (1 : ℂ) :
          LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ⟨0, 1⟩ ∧
      ({0} : Finset (Fin 3 → ZMod (L * K'))) ∈ connectedPolymers (L * K') ∧
      (-Real.log q) ^ p ∈ Set.Icc (-(-Real.log q) ^ p) ((-Real.log q) ^ p) ∧
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48)
          (fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) (ofLex j).1)
          (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L 1 chamberGammaFive
          (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q 1 L
          (q : ℂ)
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE fun _ ↦ (-Real.log q) ^ p)
          (connectedPolymers (L * K'))
          (Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3))
              (1 : ℂ),
            Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3))
              (1 : ℂ))
          {0}) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * q ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') {0}) ∧
      0 < 36 * sizeConst ^ 2 * count₀ ^ 2 * q ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') {0}) := by
  obtain ⟨κ, hκ7, HM⟩ :=
    exists_pow_chargeCeiling_levelZeroFiniteActivity_bound hρ hρ1 L hLo hL5 hε hε' bE hθ hθ1 p
  have t1 := (tendsto_rpow_neg_nhdsGT_zero (y := -3 / 4 + ((1 : ℕ) : ℝ) * ε)
    (by push_cast; linarith)).eventually_gt_atTop 1
  have t2 := (tendsto_rpow_neg_nhdsGT_zero (y := -3 / 4 + ((2 : ℕ) : ℝ) * ε)
    (by push_cast; linarith)).eventually_gt_atTop 2
  have t3 := (tendsto_rpow_neg_nhdsGT_zero (y := -3 / 4 + ((3 : ℕ) : ℝ) * ε)
    (by push_cast; linarith)).eventually_gt_atTop 4
  have t4 := (tendsto_rpow_neg_nhdsGT_zero (y := -1 + 2 * ε) (by linarith)).eventually_gt_atTop 1
  have t5 := (tendsto_rpow_neg_nhdsGT_zero (y := -1 + 3 * ε) (by linarith)).eventually_gt_atTop 2
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 < connectionThreshold x ε 1 ∧
      2 < connectionThreshold x ε 2 ∧ 4 < connectionThreshold x ε 3 ∧ 1 < x ^ (-1 + 2 * ε) ∧
      2 < x ^ (-1 + 3 * ε) :=
    t1.and (t2.and (t3.and (t4.and t5)))
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT hev
  have hsc : (0 : ℝ) < sizeConst := by unfold sizeConst; norm_num
  have hc0 : (0 : ℝ) < count₀ := by unfold count₀; exact div_pos (Real.exp_pos _) (by norm_num)
  have hanti : ∀ i, chamberGammaFive * chamberGamma i * chamberGammaFive = -chamberGamma i :=
    fun i ↦ by
      rw [chamberGammaFive_mul_chamberGamma, neg_mul, mul_assoc, chamberGammaFive_mul_self,
        mul_one]
  refine ⟨κ, hκ7, ?_⟩
  filter_upwards [HM] with M hM
  intro hM0
  obtain ⟨ē₁, hē₁, H₁⟩ := @hM hM0
  refine ⟨min (min ē₁ ē₂) (1 / 2), lt_min (lt_min hē₁ hē₂) (by norm_num), fun q hq hqē ↦ ?_⟩
  have hq₁ : q ≤ ē₁ := hqē.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq₂ : q ≤ ē₂ := hqē.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq1 : q < 1 := (hqē.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨hp, hq0, hcS, H⟩ := H₁ q hq hq₁
  obtain ⟨h1, h2, h3, h4, h5⟩ := H₂ q hq hq₂
  refine ⟨hp, hq0, hcS, fun K' _ ↦ ?_⟩
  let _ : LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' _ (Fintype.equivFin _).injective
  let _ : LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' _ (Fintype.equivFin _).injective
  have hqε : q ^ ε < 1 := Real.rpow_lt_one hq.le hq1 hε
  have hn1 : ((L ^ 0 : ℕ) : ℝ) = 1 := by simp
  have hm : ‖(q : ℂ)‖ ≤ 8 * q ^ (3 / 4 - 8 * ε) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
    have h1' : q ^ (1 : ℝ) ≤ q ^ (3 / 4 - 8 * ε) :=
      Real.rpow_le_rpow_of_exponent_ge hq hq1.le (by linarith)
    rw [Real.rpow_one] at h1'
    have h2' : 0 ≤ q ^ (3 / 4 - 8 * ε) := Real.rpow_nonneg hq.le _
    linarith
  have hnorm : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3),
      ‖(Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) (1 : ℂ) :
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) l‖ ≤ 1 := by
    intro l
    rw [Pi.single_apply]
    split_ifs <;> simp
  have him : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3),
      ((Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) (1 : ℂ) :
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) l).im = 0 := by
    intro l
    rw [Pi.single_apply]
    split_ifs <;> simp
  have hpos : ∀ i : ℕ, 0 < (1 - q ^ ε) * connectionThreshold q ε i := fun i ↦
    mul_pos (by linarith) (Real.rpow_pos_of_pos hq _)
  have hζ : (Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3))
        (1 : ℂ),
      Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3))
        (1 : ℂ)) ∈
      splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - q ^ ε) * connectionThreshold q ε 1) ((1 - q ^ ε) * connectionThreshold q ε 2)
        ((1 - q ^ ε) * connectionThreshold q ε 3) (connectionThreshold q ε 1)
        (connectionThreshold q ε 2) (connectionThreshold q ε 3) ×ˢ
        differenceDomain (L ^ 0) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) := by
    refine ⟨⟨0, hpos 1, 0, hpos 2, 0, hpos 3, ((L ^ 0 : ℕ) : ℝ) * 1, by rw [hn1, mul_one]; exact h1,
      ((L ^ 0 : ℕ) : ℝ) * (((L ^ 0 : ℕ) : ℝ) * (2 * 1)), by rw [hn1]; linarith,
      ((L ^ 0 : ℕ) : ℝ) * (((L ^ 0 : ℕ) : ℝ) * (4 * 1)) * ((L ^ 0 : ℕ) : ℝ) ^ θ,
      by rw [hn1, Real.one_rpow]; linarith,
      Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) (1 : ℂ), 0,
      (add_zero _).symm, him, isLocallyRegular_zero le_rfl le_rfl le_rfl, fun z₀ ↦ ⟨0, ?_⟩⟩,
      mem_differenceDomain_of_lt (isDifferenceBounded_of_norm_le hnorm)
        (by rw [hn1, mul_one]; exact h4) (by rw [hn1]; linarith)⟩
    refine isLocallyRegular_of_norm_le hθ zero_le_one fun l ↦ ?_
    simp only [map_zero, Pi.zero_apply, Complex.ofReal_zero, sub_zero]
    exact hnorm l
  have hne : (Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3))
      (1 : ℂ) :
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ⟨0, 0⟩ ≠
      (Pi.single (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) (1 : ℂ) :
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ⟨0, 1⟩ := by
    have h01 : (⟨0, 1⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) ≠
        ⟨0, 0⟩ := fun h ↦ absurd (LatticeLink.mk.inj h).2 (by decide)
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs with h1 <;> first | exact one_ne_zero | exact absurd rfl h1
  have hY : ({0} : Finset (Fin 3 → ZMod (L * K'))) ∈ connectedPolymers (L * K') := by
    rw [mem_connectedPolymers, Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
    have : Nonempty (({0} : Set (Fin 3 → ZMod (L * K')))) := ⟨⟨0, rfl⟩⟩
    exact SimpleGraph.connected_top
  have hz : (-Real.log q) ^ p ∈ Set.Icc (-(-Real.log q) ^ p) ((-Real.log q) ^ p) :=
    ⟨by linarith, le_rfl⟩
  refine ⟨zero_le_one, isHermitian_chamberGammaFive, chamberGammaFive_mul_self, hanti, hm,
    Complex.ofReal_ne_zero.2 hq.ne', fun X ↦ mem_connectedPolymers, hζ, hne, hY, hz,
    H K' 1 zero_le_one chamberGammaFive isHermitian_chamberGammaFive chamberGammaFive_mul_self
      hanti 1 zero_le_one (q : ℂ) hm (connectedPolymers (L * K')) (fun X ↦ mem_connectedPolymers)
      _ rfl _ (fun _ ↦ rfl) _ hζ {0} hY (fun _ ↦ ⟨(-Real.log q) ^ p, hz⟩), ?_⟩
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hsc 2)) (pow_pos hc0 2))
    (Real.rpow_pos_of_pos hq _)) (Real.exp_pos _)

end LevelZeroFiniteBoundWitness

end AbelianGauge
