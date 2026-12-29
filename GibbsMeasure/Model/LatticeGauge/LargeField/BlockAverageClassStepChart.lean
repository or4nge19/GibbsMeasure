/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartOfChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassSecondOrder
public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# Toward the normalised chart of a member: transport, line sums on the box, one-link chart

T. Bałaban, CMP 98 (1985) 17, (63), (89), (105), (121)–(125). The normalised chart of a member
of `IsBlockAverage` (O1 of review RV95, Ruling 6; at the flat background (`U₀ = 1`), the §F use of
CMP 102b; the regular-background form is owed) is built from the germ of ONE torus `M₁ ≥ 3` and
carried to every torus by a linear transport of the double block. This file proves the pieces that
do not involve the member.

* `exists_transport_doubleBlockLinks` — **the transport**: for tori `M` and `M₁ ≥ 3` and a coarse
  link `c` of `M` a continuous linear map `P` from the fine fields of `M` to those of `M₁` with
  `‖P z‖ ≤ ‖z‖`, `P z = 0` off the double block of `c₁ = (0, c.dir)`, each value of `P z` on that
  double block the value of `z` at one link of the double block of `c` (same direction), and
  `P z` equal to `z` on the box of the pair of blocks, read from the two centres (the map of
  `IsBlockAverage.exists_uniform_secondOrder`, as a linear map).
* `lineSum_eq_of_box` — **the line sums have the finite pattern**: two fields that agree on the
  box of the pair, read from the centres, have the same line sums
  `∑_{x ∈ B(c₋)} ∑_{t < L} z(x + t e_μ, μ)` (CMP 98 (125)); so the line sums of `P z` on `c₁` are
  those of `z` on `c` (the last clause of `exists_transport_doubleBlockLinks`).
* `analyticAt_localLog_exp_neg_mul_exp_mul_exp` — **the normalised chart of one link**:
  `w ↦ -i log (exp (-a w) exp (i g w) exp (b w))` is analytic at a point where `a`, `g`, `b` are
  analytic and vanish (the normaliser `exp (∓ ν(c±))` of (63), (89) around the raw average).
* `torusBlockSite_eq_torusBlockCenter_add`, `sum_filter_torusBlockIndex_eq` — a site of a block is
  its centre plus the cast of its offset; a sum over a block is a sum over the positions.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-! ### Sites of a block -/

section Block

omit [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- A site of a block is the centre of the block plus the cast of its offset
`i - ⌊L / 2⌋` (`torusBlockOffset_torusBlockSite`). -/
theorem torusBlockSite_eq_torusBlockCenter_add {M : ℕ} (z : ι → ZMod M) (i : ι → Fin L) :
    torusBlockSite L M z i =
      torusBlockCenter L M z + ZMod.torusCast (L * M) (fun ν ↦ (i ν : ℤ) - (L / 2 : ℕ)) := by
  funext ν
  simp only [torusBlockSite, torusBlockCenter, Pi.add_apply, ZMod.torusCast_apply,
    Nat.cast_add, Nat.cast_mul, Int.cast_sub, Int.cast_natCast]
  ring

omit [CStarAlgebra A] in
/-- **A sum over a block is a sum over the positions in the block** (the block chart
`torusBlockChart`). -/
theorem sum_filter_torusBlockIndex_eq {E : Type*} [AddCommMonoid E] {M : ℕ} [NeZero M]
    (z : ι → ZMod M) (f : (ι → ZMod (L * M)) → E) :
    ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = z), f x =
      ∑ i : ι → Fin L, f (torusBlockSite L M z i) := by
  rw [sum_filter, sum_eq_sum_sum_torusBlockSite]
  refine (Fintype.sum_eq_single z fun z' hz' ↦ sum_eq_zero fun i _ ↦ ?_).trans
    (sum_congr rfl fun i _ ↦ ?_)
  · simp [torusBlockIndex_torusBlockSite, hz']
  · simp [torusBlockIndex_torusBlockSite]

end Block

/-! ### The line sums on the box of a pair of blocks -/

section LineSum

/-- **The line sums have the finite pattern** (CMP 98 (125)): on tori of any sides, two fields
that agree, read from the centres of the blocks of `c` and `c'` (same direction), on the links of
the box `[-⌊L/2⌋, L - ⌊L/2⌋ - 1]^ι` extended by `L` along the direction, have the same line sums
`∑_{x ∈ B(c₋)} ∑_{t < L} z(x + t e_μ, μ)` on `c` and `c'`. -/
theorem lineSum_eq_of_box {M M' : ℕ} [NeZero M] [NeZero M']
    (h : LatticeLink (ι → ZMod (L * M)) ι → A) (h' : LatticeLink (ι → ZMod (L * M')) ι → A)
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (hbox : ∀ (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      h ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ =
        h' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') v, ν⟩) :
    ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
        ∑ t ∈ range L, h ⟨x + t • Pi.single c.dir 1, c.dir⟩ =
      ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M' x = c'.site),
        ∑ t ∈ range L, h' ⟨x + t • Pi.single c'.dir 1, c'.dir⟩ := by
  rw [sum_filter_torusBlockIndex_eq, sum_filter_torusBlockIndex_eq, ← hdir]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun t ht ↦ ?_
  have ht' : t < L := mem_range.1 ht
  obtain ⟨v, hv⟩ : ∃ v : ι → ℤ,
      v = (fun ν ↦ (i ν : ℤ) - (L / 2 : ℕ)) + t • Pi.single c.dir 1 := ⟨_, rfl⟩
  have hsite : ∀ (K : ℕ) (z : ι → ZMod K),
      torusBlockSite L K z i + t • Pi.single c.dir 1 =
        torusBlockCenter L K z + ZMod.torusCast (L * K) v := by
    intro K z
    rw [torusBlockSite_eq_torusBlockCenter_add, hv, map_add, map_nsmul, ZMod.torusCast_single,
      add_assoc]
  have hvc : v c.dir = (i c.dir : ℤ) - (L / 2 : ℕ) + t := by
    rw [hv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
  have hvo : ∀ ν', ν' ≠ c.dir → v ν' = (i ν' : ℤ) - (L / 2 : ℕ) := by
    intro ν' hν
    rw [hv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hν, smul_zero, add_zero]
  have hvb : v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') := by
    intro ν'
    have hi := (i ν').isLt
    dsimp only
    by_cases hν : ν' = c.dir
    · subst hν
      rw [hvc]
      simp only [Pi.single_eq_same]
      constructor <;> omega
    · rw [hvo ν' hν]
      simp only [Pi.single_eq_of_ne hν, add_zero]
      constructor <;> omega
  have hvb' : v + Pi.single c.dir 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') := by
    intro ν'
    have hi := (i ν').isLt
    dsimp only
    rw [Pi.add_apply]
    by_cases hν : ν' = c.dir
    · subst hν
      rw [hvc]
      simp only [Pi.single_eq_same]
      constructor <;> omega
    · rw [hvo ν' hν]
      simp only [Pi.single_eq_of_ne hν, add_zero]
      constructor <;> omega
  rw [hsite M c.site, hsite M' c'.site]
  exact hbox v c.dir hvb hvb'

end LineSum

/-! ### The transport of the double block -/

section Transport

/-- **The transport of the double block to a fixed torus** (the map of
`IsBlockAverage.exists_uniform_secondOrder`, as a continuous linear map): for tori `M` and
`M₁ ≥ 3` and a coarse link `c` of `M`, there is a continuous linear map `P` from the fine fields
of `M` to those of `M₁` with `‖P z‖ ≤ ‖z‖`; `P z` vanishes off the double block of
`c₁ = (0, c.dir)`; on it each value of `P z` is the value of `z` at one link of the double block
of `c` of the same direction (so `P` reads `z` there only and keeps linkwise properties); `P z`
agrees with `z` on the box of the pair of blocks, read from the centres of `c₁` and `c`; so the
line sums of `P z` on `c₁` are those of `z` on `c` (`lineSum_eq_of_box`). -/
theorem exists_transport_doubleBlockLinks {M M₁ : ℕ} [NeZero M] [NeZero M₁] (h3 : 3 ≤ M₁)
    (c : LatticeLink (ι → ZMod M) ι) :
    ∃ P : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
        (LatticeLink (ι → ZMod (L * M₁)) ι → A),
      (∀ z, ‖P z‖ ≤ ‖z‖) ∧
      (∀ z l, l ∉ LargeField.doubleBlockLinks L M₁ ⟨0, c.dir⟩ → P z l = 0) ∧
      (∀ l ∈ LargeField.doubleBlockLinks L M₁ ⟨0, c.dir⟩,
        ∃ l' ∈ LargeField.doubleBlockLinks L M c, l'.dir = l.dir ∧ ∀ z, P z l = z l') ∧
      (∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (v : ι → ℤ) (ν : ι),
        v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
          (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
        v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
          (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
        P z ⟨torusBlockCenter L M₁ 0 + ZMod.torusCast (L * M₁) v, ν⟩ =
          z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩) ∧
      ∀ z : LatticeLink (ι → ZMod (L * M)) ι → A,
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M₁ x = 0),
            ∑ t ∈ range L, P z ⟨x + t • Pi.single c.dir 1, c.dir⟩ =
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩ := by
  classical
  set c₁ : LatticeLink (ι → ZMod M₁) ι := ⟨0, c.dir⟩ with hc₁
  -- the link of the double block of `c` read at `l`
  have hrd : ∀ l (hl : l ∈ LargeField.doubleBlockLinks L M₁ c₁),
      (⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M)
        ((LargeField.exists_lift_of_mem_doubleBlockLinks h3 hl).choose -
          blockCentreLift L c₁.site), l.dir⟩ : LatticeLink (ι → ZMod (L * M)) ι) ∈
        LargeField.doubleBlockLinks L M c := fun l hl ↦ by
    have hs := (LargeField.exists_lift_of_mem_doubleBlockLinks h3 hl).choose_spec
    have hv := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hs.1
    have hv' := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hs.2.1
    rw [add_sub_right_comm] at hv'
    exact mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M) c.site c.dir
      hv hv'
  let P : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M₁)) ι → A) :=
    ContinuousLinearMap.pi fun l ↦ if hl : l ∈ LargeField.doubleBlockLinks L M₁ c₁ then
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod (L * M)) ι ↦ A)
        ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M)
          ((LargeField.exists_lift_of_mem_doubleBlockLinks h3 hl).choose -
            blockCentreLift L c₁.site), l.dir⟩
    else 0
  have hP : ∀ z l, P z l = if hl : l ∈ LargeField.doubleBlockLinks L M₁ c₁ then
      z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M)
        ((LargeField.exists_lift_of_mem_doubleBlockLinks h3 hl).choose -
          blockCentreLift L c₁.site), l.dir⟩ else 0 := by
    intro z l
    simp only [P, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  have hbox : ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      P z ⟨torusBlockCenter L M₁ c₁.site + ZMod.torusCast (L * M₁) v, ν⟩ =
        z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ := by
    intro z v ν hv hv'
    have hl : (⟨torusBlockCenter L M₁ c₁.site + ZMod.torusCast (L * M₁) v, ν⟩ :
        LatticeLink (ι → ZMod (L * M₁)) ι) ∈ LargeField.doubleBlockLinks L M₁ c₁ :=
      mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M₁) c₁.site c₁.dir
        hv hv'
    have hs := (LargeField.exists_lift_of_mem_doubleBlockLinks h3 hl).choose_spec
    have hmem : blockCentreLift L c₁.site + v ∈
        integerBox (blockBoxLow L c₁.site)
          (blockBoxHigh L c₁.site c₁.dir L) := fun ν' ↦ by
      have := hv ν'
      simp only [blockBoxLow, blockBoxHigh, Pi.add_apply]
      constructor <;> linarith [this.1, this.2]
    have heq := eq_of_torusCast_eq_of_mem_integerBox h3 c₁.site c₁.dir hs.1 hmem (by
      rw [hs.2.2, map_add, torusCast_blockCentreLift])
    rw [hP, dite_eq_left hl]
    simp only [heq, add_sub_cancel_left]
  refine ⟨P, fun z ↦ ?_, fun z l hl ↦ ?_, fun l hl ↦ ⟨_, hrd l hl, rfl, fun z ↦ ?_⟩, hbox,
    fun z ↦ lineSum_eq_of_box (P z) z c₁ c rfl (hbox z)⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun l ↦ ?_
    rw [hP]
    split_ifs
    · exact norm_le_pi_norm z _
    · simp
  · rw [hP, dite_eq_right hl]
  · rw [hP, dite_eq_left hl]

end Transport

/-! ### The normalised chart of one link -/

section OneLink

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- **The normalised chart of one link is analytic** (CMP 98 (63), (89): the normaliser
`exp (∓ ν(c±))` around the raw average `exp (i g)`): if `a`, `g`, `b` are analytic at `x` and
vanish there, `w ↦ -i log (exp (-a w) exp (i g w) exp (b w))` is analytic at `x` and vanishes
there (`log` analytic at `1`, `localLog_spec`). -/
theorem analyticAt_localLog_exp_neg_mul_exp_mul_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a g b : E → A} {x : E} (ha : AnalyticAt ℂ a x) (hg : AnalyticAt ℂ g x)
    (hb : AnalyticAt ℂ b x) (ha0 : a x = 0) (hg0 : g x = 0) (hb0 : b x = 0) :
    AnalyticAt ℂ (fun w ↦ -(I • localLog ℂ A
      (NormedSpace.exp (-a w) * NormedSpace.exp (I • g w) * NormedSpace.exp (b w)))) x ∧
      -(I • localLog ℂ A
        (NormedSpace.exp (-a x) * NormedSpace.exp (I • g x) * NormedSpace.exp (b x))) = 0 := by
  have h1 : NormedSpace.exp (-a x) * NormedSpace.exp (I • g x) * NormedSpace.exp (b x) = 1 := by
    rw [ha0, hg0, hb0, neg_zero, smul_zero, NormedSpace.exp_zero, mul_one, mul_one]
  have hin : AnalyticAt ℂ
      (fun w ↦ NormedSpace.exp (-a w) * NormedSpace.exp (I • g w) * NormedSpace.exp (b w)) x :=
    (((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq ha.fun_neg rfl).fun_mul
      ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq (hg.fun_const_smul (c := I)) rfl)).fun_mul
      ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq hb rfl)
  refine ⟨(((localLog_spec ℂ A).1.comp_of_eq hin h1).fun_const_smul (c := I)).fun_neg, ?_⟩
  rw [h1, (localLog_spec ℂ A).2.1, smul_zero, neg_zero]

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- **Witness** (nonzero data): `w ↦ -i log (exp (-w) exp (i w) exp w)` on `A` is analytic
at `0`. -/
theorem analyticAt_localLog_exp_neg_mul_exp_mul_exp_self :
    AnalyticAt ℂ (fun w : A ↦ -(I • localLog ℂ A
      (NormedSpace.exp (-w) * NormedSpace.exp (I • w) * NormedSpace.exp w))) 0 :=
  (analyticAt_localLog_exp_neg_mul_exp_mul_exp analyticAt_id analyticAt_id analyticAt_id rfl rfl
    rfl).1

end OneLink

end LatticeGauge
