/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverIntertwining
public import GibbsMeasure.Model.AbelianGauge.QuasiPeriodic

/-!
# The antiperiodic seam of the cover is the signed pullback of the seam of the smaller torus

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054). Its statements take the cover's
link field as the SIGNED PULLBACK `(z₁ ∘ p) · dσ` of a link field `z₁` of the smaller torus
(`σ = fermionSignCircle`). The chain's link fields carry the antiperiodic character as the hard
seam `chamberSeamField` of their own torus (the print's antiperiodic fermions, l.948–949, and the
step's antiperiodic character, l.12927–12929). This file proves, for an ODD number `J` of sheets
and the antiperiodic character `e^{i q α_χ{ν}} = -1`, that the two agree:

* `fermionSign_mul_fermionSign_add_single`: along a step `x → x + e_ν` of the cover the product of
  the antiperiodic signs is the product of the seam signs of the cover and of the smaller torus;
* `linkPhaseC_chamberSeamField_linkEquiv`: the seam link field is `-1` on the seam, `1` elsewhere;
* `linkPhaseC_chamberSeamField_signedPullback`: the seam link field of the cover `(ℤ/J T)³` is the
  signed pullback of the seam link field of `(ℤ/T)³`;
* `linkPhaseC_add_chamberSeamField_signedPullback`: the same for a connection `B ∘ p` of the cover
  pulled back from the smaller torus plus the cover's seam: `e^{i q (B ∘ p + A_χ)}` is the signed
  pullback of `e^{i q (B + A_χ)}`.

NOT stated here: that the chain's connection of the top torus (photon and fluctuation fields, the
connection scale) is the pullback `B ∘ p` of that of the smaller torus, and that the chain's block
phases of the cover are the signed pullback `(ψ₁ ∘ p) σ` of those of the smaller torus.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge.OddCover

variable {J T : ℕ} [NeZero J] [NeZero T]

/-- **The antiperiodic signs along a step of the cover** (odd `J`): for a site `x` of `(ℤ/J T)^ι`
and a direction `ν`, `sgn(x) sgn(x + e_ν)` is `-1` exactly once for each seam crossed: the seam
`x_ν = -1` of the cover and the seam `p(x)_ν = -1` of the smaller torus (the seams of the
smaller torus inside the cover change the deck cell; the seam of the cover changes it by `J - 1`,
which is even). -/
theorem fermionSign_mul_fermionSign_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hJ : Odd J) (x : ι → ZMod (J * T)) (ν : ι) :
    fermionSign J T x * fermionSign J T (x + Pi.single ν 1) =
      (if x ν = -1 then -1 else 1) * (if siteProj J T x ν = -1 then -1 else 1) := by
  have hT : 0 < T := NeZero.pos T
  have hJ1 : 1 ≤ J := NeZero.one_le
  have hprod : ∀ y : ι → ZMod (J * T), fermionSign J T y = ∏ μ, (-1 : ℂ) ^ ((y μ).val / T) :=
    fun y ↦ by rw [fermionSign, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hprod, ← Finset.prod_mul_distrib, Finset.prod_eq_single ν (fun μ _ hμ ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow]) (fun h ↦ absurd (Finset.mem_univ ν) h),
    Pi.add_apply, Pi.single_eq_same]
  have ha : (x ν).val < J * T := ZMod.val_lt (x ν)
  have e1 : x ν + 1 = (((x ν).val + 1 : ℕ) : ZMod (J * T)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have hneg : x ν = -1 ↔ (x ν).val + 1 = J * T := by
    rw [eq_neg_iff_add_eq_zero, e1, ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd ↦ Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega),
      fun h ↦ ⟨1, by rw [h, mul_one]⟩⟩
  have e2 : siteProj J T x ν + 1 = (((x ν).val + 1 : ℕ) : ZMod T) := by
    simp only [siteProj, ZMod.castHom_apply, ZMod.cast_eq_val, Nat.cast_add, Nat.cast_one]
  have hproj : siteProj J T x ν = -1 ↔ T ∣ (x ν).val + 1 := by
    rw [eq_neg_iff_add_eq_zero, e2, ZMod.natCast_eq_zero_iff]
  by_cases h : (x ν).val + 1 = J * T
  · have h0 : x ν + 1 = 0 := by rw [hneg.2 h, neg_add_cancel]
    have e3 : (J - 1 + 1) * T = J * T := by rw [Nat.sub_add_cancel hJ1]
    have e4 : (J - 1) * T + T = J * T := by rw [← e3, Nat.add_mul, one_mul]
    have hdiv : (x ν).val / T = J - 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [e3]; omega)
    have hev : Even (J - 1) := by
      obtain ⟨k, hk⟩ := hJ
      exact ⟨k, by omega⟩
    rw [ite_eq_left (hneg.2 h), ite_eq_left (hproj.2 ⟨J, by rw [h, mul_comm]⟩), h0, ZMod.val_zero,
      Nat.zero_div, pow_zero, mul_one, hdiv, hev.neg_one_pow]
    norm_num
  · have hlt : (x ν).val + 1 < J * T := by omega
    have hone : (1 : ZMod (J * T)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    have hval : (x ν + 1).val = (x ν).val + 1 := by
      rw [ZMod.val_add_of_lt (by rw [hone]; omega), hone]
    rw [hval, ite_eq_right (fun hx ↦ h (hneg.1 hx)), one_mul, Nat.succ_div]
    by_cases hd : T ∣ (x ν).val + 1
    · rw [ite_eq_left hd, ite_eq_left (hproj.2 hd), ← pow_add,
        show (x ν).val / T + ((x ν).val / T + 1) = 2 * ((x ν).val / T) + 1 by ring, pow_succ,
        pow_mul]
      norm_num
    · rw [ite_eq_right hd, ite_eq_right (fun h' ↦ hd (hproj.1 h')), add_zero, ← pow_add, ← two_mul,
        pow_mul]
      norm_num

omit [NeZero J] [NeZero T] in
/-- **The seam link field at the antiperiodic character** (`e^{i q α_χ{ν}} = -1`): `-1` on the
links `x → x + e_ν` with `x_ν = -1`, `1` elsewhere. -/
theorem linkPhaseC_chamberSeamField_linkEquiv {T : ℕ} (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (y : Fin 3 → ZMod T) (ν : Fin 3) :
    linkPhaseC q (chamberSeamField T αχ) (linkEquiv (y, ν)) = if y ν = -1 then -1 else 1 := by
  rw [linkPhaseC_linkEquiv,
    show chamberSeamField T αχ ⟨y, ν⟩ =
      ((CubicalCochain.seam (n := fun _ ↦ T) αχ (linkEquiv (y, ν)) : ℝ) : ℂ) from rfl,
    exp_seam_linkEquiv (fun _ ↦ T) q αχ y ν, hχ ν]

/-- **The seam of the cover is the signed pullback of the seam of the smaller torus**
(ROUTE NOTE: theorem F is not in the print; this is the identification, owed by ruling 48 item 7,
of the cover's antiperiodic character with the signed pullback that the statements of the route
take): for an odd number `J` of sheets and the antiperiodic character `e^{i q α_χ{ν}} = -1`, the
seam link field `e^{i q A_χ}` of `(ℤ/J T)³` is `(e^{i q A_χ} ∘ p) · dσ`, `A_χ` the seam of
`(ℤ/T)³`, `σ = fermionSignCircle` (the oddness enters at the seam of the cover, where the deck
cell changes by `J - 1`). -/
theorem linkPhaseC_chamberSeamField_signedPullback (hJ : Odd J) {q : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) :
    linkPhaseC q (chamberSeamField (J * T) αχ) =
      (fun c ↦ linkPhaseC q (chamberSeamField T αχ)
          (linkEquiv (siteProj J T (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * T)) (fermionSignCircle (J := J) (N := T)) l :
          ℂ) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  simp only [Pi.mul_apply, Equiv.symm_apply_apply]
  rw [linkPhaseC_chamberSeamField_linkEquiv q αχ hχ, linkPhaseC_chamberSeamField_linkEquiv q αχ hχ,
    gaugeLinkField_linkEquiv, Circle.coe_mul, Circle.coe_inv, coe_fermionSignCircle,
    coe_fermionSignCircle, ZMod.torusCast_single]
  have hinv : (fermionSign J T x)⁻¹ = fermionSign J T x :=
    inv_eq_of_mul_eq_one_right (fermionSign_mul_self x)
  rw [hinv, fermionSign_mul_fermionSign_add_single hJ x ν]
  split_ifs <;> norm_num

/-- **The chain's form of the cover's link field is a signed pullback** (ROUTE NOTE: theorem F is
not in the print): for odd `J` and the antiperiodic character, for every connection `B` of
`(ℤ/T)³` the link field `e^{i q (B ∘ p + A_χ)}` of the cover (the pulled back connection plus the
cover's own seam) is the signed pullback of `e^{i q (B + A_χ)}`: at
`z₁ = linkPhaseC q (B + chamberSeamField T α_χ)` the cover data `(z₁ ∘ p) · dσ` of
`exists_projectedSystem_fermion_penalizedOperatorC_of_base` are
`linkPhaseC q (B ∘ p + chamberSeamField (J T) α_χ)`. -/
theorem linkPhaseC_add_chamberSeamField_signedPullback (hJ : Odd J) {q : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    linkPhaseC q ((fun l ↦ B ⟨siteProj J T l.site, l.dir⟩) + chamberSeamField (J * T) αχ) =
      (fun c ↦ linkPhaseC q (B + chamberSeamField T αχ)
          (linkEquiv (siteProj J T (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * T)) (fermionSignCircle (J := J) (N := T)) l :
          ℂ) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  have h := congrFun (linkPhaseC_chamberSeamField_signedPullback hJ hχ) (linkEquiv (x, ν))
  simp only [Pi.mul_apply, Equiv.symm_apply_apply, linkPhaseC_linkEquiv, Pi.add_apply, mul_add,
    Complex.exp_add] at h ⊢
  rw [h]
  ring

end AbelianGauge.OddCover
