/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Chessboard
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Model.LatticeGauge.TorusMirror
public import GibbsMeasure.Mathlib.Topology.Algebra.InfiniteSum.Periodise
public import GibbsMeasure.Model.LatticeGauge.WilsonMeasure

/-!
# The smeared action density of the Wilson torus and its reflection positivity

On the cubic torus `(ℤ/2N)^{d+1}` of spacing `ε` (sites at `ε (x + ½)`), a plaquette `p` has the
variable `a_p(U) = n - Re tr ρ(U_p) ∈ [0, 2n]` (`plaquetteCost`) and the barycentre `x(p)`
(`rectBarycentre`). A function `F` on `ℝ^{d+1}` is read on the torus through its periodisation over
`2Nε ℤ^{d+1}`, and the **smeared action density** is `𝒪(F)(U) = ∑_p F(x(p)) a_p(U)`
(`smearedAction`, [Y] §4.1). The **Wilson measure** of the torus is the probability
`Z⁻¹ e^{β ∑_p Re tr ρ(U_p)}` against the product of a probability `ν` on the links
(`wilsonTorusMeasure`).

* `smearedAction_gaugeReflAt` ([Y] Lemmas 4.1, 4.3): `𝒪(F)(Θ U) = 𝒪(F ∘ θ_k)(U)` for the link
  reflection `Θ = gaugeReflAt N k` across `x_k = -1/2` and the reflection `θ_k` of `ℝ^{d+1}` in
  `x_k = 0`: `a_p(Θ U) = a_{θp}(U)` and `x(θ p) ≡ θ_k x(p)` modulo `2Nε` (`exists_rectBarycentre_
  plaquetteReflAt`).
* `dependsOn_smearedAction` ([Y] Lemma 4.3): if `F` vanishes off `0 < x_k < ε (N - 1)`, then
  `𝒪(F)` depends only on the links of the half `0 ≤ x_k ≤ N - 1`.
* `integral_comp_gaugeReflAt_wilsonTorusMeasure` ([Y] Lemma 4.1): for an inversion-invariant `ν`,
  the Wilson measure is invariant under `Θ`.
* `integral_conj_comp_gaugeReflAt_mul_nonneg_wilsonTorusMeasure` ([Y] Lemma 4.4,
  Osterwalder–Seiler): `0 ≤ 𝔼[conj (F (Θ U)) F U]` for every bounded measurable `F` of the links of
  the half, for a left-invariant `ν` and `β ≥ 0`.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §4.1, (4.1), Lemmas 4.1, 4.3, 4.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix MeasureTheory.GibbsMeasure
open scoped ComplexOrder ComplexConjugate ENNReal

namespace LatticeGauge

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n'] {d N : ℕ}

/-! ### The reflection of `ℝ^{d+1}` and of the barycentres -/

/-- The reflection `θ_k` of `ℝ^{d+1}` in the hyperplane `x_k = 0`. -/
def coordReflect (k : Fin (d + 1)) (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Function.update x k (-x k)

theorem coordReflect_apply_self (k : Fin (d + 1)) (x : Fin (d + 1) → ℝ) :
    coordReflect k x k = -x k := by
  simp [coordReflect]

theorem coordReflect_apply_of_ne {k ν : Fin (d + 1)} (h : ν ≠ k) (x : Fin (d + 1) → ℝ) :
    coordReflect k x ν = x ν := by
  simp [coordReflect, h]

/-- **The barycentres reflect**: `x(θ p) = θ_k x(p) + 2Nε m e_k` for an integer `m`. -/
theorem exists_rectBarycentre_plaquetteReflAt [NeZero N] (ε : ℝ) (k : Fin (d + 1))
    (p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))) :
    ∃ m : Fin (d + 1) → ℤ, rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε (plaquetteReflAt N k p) =
      fun ν ↦ coordReflect k (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p) ν +
        ε * (2 * N) * m ν := by
  obtain ⟨x, μ, ν, h⟩ := p
  rw [plaquetteReflAt_apply k x h]
  have hμν : μ ≠ ν := h.ne
  by_cases hk : μ = k ∨ ν = k
  · simp only [ite_eq_left hk]
    have hs : ((torusReflAt N k x - Pi.single k 1 : Fin (d + 1) → ZMod (2 * N)) k) =
        ((-2 : ℤ) : ZMod (2 * N)) - x k := by
      simp only [Pi.sub_apply, torusReflAt_apply_self, Pi.single_eq_same]
      push_cast
      ring
    obtain ⟨m, hm⟩ := ZMod.exists_val_eq_intCast_sub (R := ℝ) hs
    refine ⟨Pi.single k m, funext fun ι ↦ ?_⟩
    by_cases hι : ι = k
    · subst hι
      simp only [rectBarycentre, coordReflect_apply_self, Pi.single_eq_same]
      rw [hm]
      rcases hk with rfl | rfl
      · simp only [ite_true, hμν, ite_false]
        push_cast
        ring
      · simp only [ite_true, Ne.symm hμν, ite_false]
        push_cast
        ring
    · simp only [rectBarycentre, coordReflect_apply_of_ne hι, Pi.single_eq_of_ne hι,
        Pi.sub_apply, torusReflAt_apply_of_ne hι, sub_zero, Int.cast_zero, mul_zero, add_zero]
  · simp only [ite_eq_right hk]
    push Not at hk
    have hs : ((torusReflAt N k x) k : ZMod (2 * N)) = ((-1 : ℤ) : ZMod (2 * N)) - x k := by
      simp
    obtain ⟨m, hm⟩ := ZMod.exists_val_eq_intCast_sub (R := ℝ) hs
    refine ⟨Pi.single k m, funext fun ι ↦ ?_⟩
    by_cases hι : ι = k
    · subst hι
      simp only [rectBarycentre, coordReflect_apply_self, Pi.single_eq_same,
        Ne.symm hk.1, Ne.symm hk.2, ite_false]
      rw [hm]
      push_cast
      ring
    · simp only [rectBarycentre, coordReflect_apply_of_ne hι, Pi.single_eq_of_ne hι,
        torusReflAt_apply_of_ne hι, Int.cast_zero, mul_zero, add_zero]

/-! ### The plaquette variables and the smeared action density -/

variable (ρ : G →* unitaryGroup n' ℂ)

/-- The plaquette variable `a_p(U) = n - Re tr ρ(U_p)`. -/
def plaquetteCost (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G)
    (p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))) : ℝ :=
  Fintype.card n' - RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n' n' ℂ))

theorem plaquetteCost_nonneg (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G)
    (p) : 0 ≤ plaquetteCost ρ U p := by
  have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ (plaquetteHolonomy (Pi.single · 1) U p)))
  rw [plaquetteCost]
  linarith [h.2]

theorem plaquetteCost_le (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G)
    (p) : plaquetteCost ρ U p ≤ 2 * Fintype.card n' := by
  have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ (plaquetteHolonomy (Pi.single · 1) U p)))
  rw [plaquetteCost]
  linarith [h.1]

/-- `a_p(Θ U) = a_{θ p}(U)`. -/
theorem plaquetteCost_gaugeReflAt (k : Fin (d + 1))
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) (p) :
    plaquetteCost ρ (gaugeReflAt N k U) p = plaquetteCost ρ U (plaquetteReflAt N k p) := by
  obtain ⟨x, μ, ν, h⟩ := p
  rw [plaquetteCost, plaquetteCost, plaquetteReflAt_apply k x h]
  exact congrArg _ (re_trace_squareHolonomy_gaugeReflAt ρ k U x h.ne)

theorem plaquetteReflAt_plaquetteReflAt (k : Fin (d + 1))
    (p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))) :
    plaquetteReflAt N k (plaquetteReflAt N k p) = p :=
  (plaquetteReflAt N k).apply_symm_apply p

/-- **The smeared action density** `𝒪(F)(U) = ∑_p F^{per}(x(p)) a_p(U)` ([Y] §4.1), `F^{per}` the
periodisation of `F` over the torus `2Nε ℤ^{d+1}`. -/
def smearedAction (ε : ℝ) (N : ℕ) [NeZero N] (F : (Fin (d + 1) → ℝ) → ℝ)
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) : ℝ :=
  ∑ p, periodise (ε * (2 * N)) F (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p) * plaquetteCost ρ U p

/-- **The reflection of the smeared action density** ([Y] Lemmas 4.1, 4.3):
`𝒪(F)(Θ U) = 𝒪(F ∘ θ_k)(U)`. -/
theorem smearedAction_gaugeReflAt [NeZero N] (ε : ℝ) (k : Fin (d + 1))
    (F : (Fin (d + 1) → ℝ) → ℝ) (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    smearedAction ρ ε N F (gaugeReflAt N k U) = smearedAction ρ ε N (F ∘ coordReflect k) U := by
  unfold smearedAction
  simp only [plaquetteCost_gaugeReflAt]
  refine Fintype.sum_equiv (plaquetteReflAt N k) _ _ fun p ↦ ?_
  congr 1
  obtain ⟨m, hm⟩ := exists_rectBarycentre_plaquetteReflAt ε k (plaquetteReflAt N k p)
  rw [plaquetteReflAt_plaquetteReflAt] at hm
  rw [hm, periodise_add]
  exact (periodise_comp_update_neg _ F k _).symm

/-- **Linearity in the test function** ([Y] Lemma 4.6): `𝒪(F + G) = 𝒪(F) + 𝒪(G)` for compactly
supported `F`, `G`. -/
theorem smearedAction_add [NeZero N] {ε : ℝ} (hε : 0 < ε) {F F' : (Fin (d + 1) → ℝ) → ℝ}
    (hF : HasCompactSupport F) (hF' : HasCompactSupport F')
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    smearedAction ρ ε N (F + F') U = smearedAction ρ ε N F U + smearedAction ρ ε N F' U := by
  have hP : 0 < ε * (2 * N) := mul_pos hε (by have := NeZero.pos N; positivity)
  simp only [smearedAction, periodise_add_of_hasCompactSupport hP hF hF', Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- `𝒪(c F) = c 𝒪(F)`. -/
theorem smearedAction_smul [NeZero N] (ε c : ℝ) (F : (Fin (d + 1) → ℝ) → ℝ)
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    smearedAction ρ ε N (c • F) U = c * smearedAction ρ ε N F U := by
  simp only [smearedAction, periodise_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_plaquetteCost (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    (p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))) :
    Measurable fun U ↦ plaquetteCost ρ U p :=
  measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ ↦
    (hρ i i).comp (measurable_plaquetteHolonomy _ p)))

theorem measurable_smearedAction [NeZero N]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    (ε : ℝ) (F : (Fin (d + 1) → ℝ) → ℝ) :
    Measurable (smearedAction (d := d) ρ ε N F) := by
  unfold smearedAction
  exact Finset.measurable_sum _ fun p _ ↦ measurable_const.mul (measurable_plaquetteCost ρ hρ p)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The smeared action density is bounded. -/
theorem abs_smearedAction_le [NeZero N] (ε : ℝ) (F : (Fin (d + 1) → ℝ) → ℝ)
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    |smearedAction ρ ε N F U| ≤ ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)),
      |periodise (ε * (2 * N)) F (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p)| *
        (2 * Fintype.card n') := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (plaquetteCost_nonneg ρ U p)]
  exact mul_le_mul_of_nonneg_left (plaquetteCost_le ρ U p) (abs_nonneg _)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **Locality** ([Y] Lemma 4.3): if `F` vanishes off `0 < x_k < ε (N - 1)`, then `𝒪(F)` depends
only on the links of the closed half `0 ≤ x_k ≤ N - 1`. -/
theorem dependsOn_smearedAction [NeZero N] {ε : ℝ} (hε : 0 < ε) (k : Fin (d + 1))
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF : ∀ x, F x ≠ 0 → 0 < x k ∧ x k < ε * (N - 1)) :
    DependsOn (smearedAction (G := G) ρ ε N F)
      {l | (l.site k).val < N ∧ ((l.site + Pi.single l.dir 1 : Fin (d + 1) → ZMod (2 * N)) k).val
        < N} := by
  intro U U' hUU'
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : periodise (ε * (2 * N)) F (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p) = 0
  · rw [hp, zero_mul, zero_mul]
  congr 1
  -- the barycentre lies in the half
  obtain ⟨m, hm⟩ : ∃ m : Fin (d + 1) → ℤ, F (fun μ ↦ rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p μ +
      ε * (2 * N) * m μ) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp (by simp [periodise, hc])
  obtain ⟨h0, h1⟩ := hF _ hm
  obtain ⟨x, μ, ν, h⟩ := p
  set v := (x k).val with hv
  have hvlt : v < 2 * N := ZMod.val_lt (x k)
  set δ : ℝ := (if k = μ then 1 / 2 else 0) + (if k = ν then 1 / 2 else 0) with hδdef
  have hδ : 0 ≤ δ := by
    rw [hδdef]
    split_ifs <;> norm_num
  have hδ' : δ ≤ 1 / 2 := by
    rw [hδdef]
    split_ifs with h₁ h₂ <;> first | exact absurd (h₁.symm.trans h₂) h.ne | norm_num
  have hb : rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε ⟨x, μ, ν, h⟩ k = ε * (v + 1 / 2 + δ) := rfl
  rw [hb] at h0 h1
  have hvR : (v : ℝ) + 1 ≤ 2 * N := by
    have : ((v + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hvlt
    push_cast at this
    exact this
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hv0R : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  -- the translate is the barycentre itself
  have hm0 : m k = 0 := by
    by_contra hmk
    rcases lt_or_gt_of_ne hmk with hneg | hpos
    · have hm1 : (m k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have e1 : ε * (2 * N) * m k ≤ ε * (2 * N) * (-1) :=
        mul_le_mul_of_nonneg_left hm1 (by positivity)
      have e2 : ε * (v + 1 / 2 + δ) ≤ ε * (2 * N) :=
        mul_le_mul_of_nonneg_left (by linarith) hε.le
      linarith
    · have hm1 : (1 : ℝ) ≤ m k := by exact_mod_cast hpos
      have e1 : ε * (2 * N) * 1 ≤ ε * (2 * N) * m k :=
        mul_le_mul_of_nonneg_left hm1 (by positivity)
      have e2 : 0 ≤ ε * (v + 1 / 2 + δ) := mul_nonneg hε.le (by linarith)
      have e3 : ε * (N - 1) ≤ ε * (2 * N) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      linarith
  rw [hm0, Int.cast_zero, mul_zero, add_zero] at h1
  have hvN : v + 1 < N := by
    have h2 : (v : ℝ) + 1 / 2 + δ < N - 1 := lt_of_mul_lt_mul_left h1 hε.le
    have : ((v + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    exact_mod_cast this
  -- every link of the plaquette lies in the half
  have hv0 : (x k).val < N := by rw [← hv]; omega
  have hone : (1 : ZMod (2 * N)).val = 1 := ZMod.val_one'' (by omega)
  have hv1 : (x k + 1).val < N := by
    rw [ZMod.val_add_of_lt (by rw [hone]; exact (by omega : (x k).val + 1 < 2 * N)), hone]
    omega
  have hlink : ∀ l ∈ ({⟨x, μ⟩, ⟨x + Pi.single μ 1, ν⟩, ⟨x + Pi.single ν 1, μ⟩, ⟨x, ν⟩} :
      Finset (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)))),
      (l.site k).val < N ∧
        ((l.site + Pi.single l.dir 1 : Fin (d + 1) → ZMod (2 * N)) k).val < N := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    by_cases hkμ : k = μ
    · subst hkμ
      have hkν : k ≠ ν := h.ne
      rcases hl with rfl | rfl | rfl | rfl <;>
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkν, add_zero] <;>
        exact ⟨by assumption, by assumption⟩
    · by_cases hkν : k = ν
      · subst hkν
        rcases hl with rfl | rfl | rfl | rfl <;>
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkμ, add_zero] <;>
          exact ⟨by assumption, by assumption⟩
      · rcases hl with rfl | rfl | rfl | rfl <;>
          simp only [Pi.add_apply, Pi.single_eq_of_ne hkμ, Pi.single_eq_of_ne hkν, add_zero] <;>
          exact ⟨hv0, hv0⟩
  have hmem : ∀ l ∈ ({⟨x, μ⟩, ⟨x + Pi.single μ 1, ν⟩, ⟨x + Pi.single ν 1, μ⟩, ⟨x, ν⟩} :
      Finset (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)))), U l = U' l :=
    fun l hl ↦ hUU' l (hlink l hl)
  simp only [plaquetteCost, plaquetteHolonomy, squareHolonomy]
  rw [hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)]

/-! ### The Wilson measure of the torus -/

section Measure

/-- The Wilson weight `e^{β ∑_p Re tr ρ(U_p)}` of the torus. -/
def wilsonTorusWeight [NeZero N] (β : ℝ)
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) : ℝ :=
  Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)),
    RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n' n' ℂ)))

/-- The partition function `Z = ∫ e^{β ∑_p Re tr ρ(U_p)}` of the torus. -/
def wilsonTorusPartition (ν : Measure G) (β : ℝ) (d N : ℕ) [NeZero N] : ℝ :=
  ∫ V, wilsonTorusWeight ρ β V
    ∂Measure.pi fun _ : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) ↦ ν

/-- **The Wilson measure of the torus**: the probability `Z⁻¹ e^{β ∑_p Re tr ρ(U_p)}` against the
product of `ν` on the links. -/
def wilsonTorusMeasure (ν : Measure G) (β : ℝ) (d N : ℕ) [NeZero N] :
    Measure (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :=
  (Measure.pi fun _ : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) ↦ ν).withDensity
    fun U ↦ ENNReal.ofReal (wilsonTorusWeight ρ β U / wilsonTorusPartition ρ ν β d N)

variable {ν : Measure G} {β : ℝ}

theorem measurable_wilsonTorusWeight [NeZero N]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    (β : ℝ) : Measurable (wilsonTorusWeight (d := d) (N := N) ρ β) :=
  Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
    RCLike.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      (hρ i i).comp (measurable_plaquetteHolonomy _ p))))

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem wilsonTorusWeight_pos [NeZero N] (β : ℝ)
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    0 < wilsonTorusWeight ρ β U :=
  Real.exp_pos _

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem wilsonTorusWeight_le [NeZero N] (β : ℝ)
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    wilsonTorusWeight ρ β U ≤ Real.exp (|β| *
      (Fintype.card (LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))) *
        Fintype.card n')) := by
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg β)
  calc ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)),
        |RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n' n' ℂ))|
      ≤ ∑ _p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)),
          (Fintype.card n' : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ UnitaryGroup.abs_re_trace_le_card _
    _ = _ := by simp

theorem integrable_wilsonTorusWeight [NeZero N] [IsFiniteMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) :
    Integrable (wilsonTorusWeight (d := d) (N := N) ρ β) (Measure.pi fun _ ↦ ν) :=
  Integrable.of_bound (measurable_wilsonTorusWeight ρ hρ β).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun U ↦ by
      rw [Real.norm_of_nonneg (wilsonTorusWeight_pos ρ β U).le]
      exact wilsonTorusWeight_le ρ β U)

theorem wilsonTorusPartition_pos [NeZero N] [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) :
    0 < wilsonTorusPartition ρ ν β d N :=
  integral_exp_pos (integrable_wilsonTorusWeight ρ hρ β)

theorem isProbabilityMeasure_wilsonTorusMeasure [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) (d N : ℕ) [NeZero N] :
    IsProbabilityMeasure (wilsonTorusMeasure ρ ν β d N) := by
  have hZ := wilsonTorusPartition_pos (d := d) (N := N) (ν := ν) ρ hρ β
  constructor
  rw [wilsonTorusMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_wilsonTorusWeight ρ hρ β).div_const _)
      (Filter.Eventually.of_forall fun U ↦ div_nonneg (Real.exp_pos _).le hZ.le),
    integral_div, ← wilsonTorusPartition, div_self hZ.ne', ENNReal.ofReal_one]

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The Wilson plaquette action `β (n - Re tr ρ)` is measurable. -/
theorem measurable_wilsonPlaquetteAction
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) :
    Measurable fun g : G ↦ β * (Fintype.card n' - RCLike.re (trace (ρ g : Matrix n' n' ℂ))) :=
  measurable_const.mul (measurable_const.sub (RCLike.continuous_re.measurable.comp
    (Finset.measurable_sum _ fun i _ ↦ hρ i i)))

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The Wilson plaquette action is bounded by `2 |β| n`. -/
theorem abs_wilsonPlaquetteAction_le (β : ℝ) (g : G) :
    |β * (Fintype.card n' - RCLike.re (trace (ρ g : Matrix n' n' ℂ)))| ≤
      |β| * (2 * Fintype.card n') := by
  have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg β)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The Wilson weight of the torus is the weight of the action `-β Re tr ρ` on all plaquettes. -/
theorem wilsonTorusWeight_eq_wilsonWeight [NeZero N] (β : ℝ)
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    wilsonTorusWeight ρ β U = wilsonWeight (Pi.single · 1)
      (fun g ↦ -(β * RCLike.re (trace (ρ g : Matrix n' n' ℂ)))) Finset.univ U := by
  rw [wilsonTorusWeight, wilsonWeight, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The Wilson measure of the torus is the Gibbs measure of the Wilson action**
`β (n - Re tr ρ)` on all plaquettes of `(ℤ/2N)^{d+1}` (`wilsonMeasure`); the constant `β n` drops
out of the normalised measure (`wilsonMeasure_add_const`). -/
theorem wilsonTorusMeasure_eq_wilsonMeasure (ν : Measure G) (β : ℝ) (d N : ℕ) [NeZero N] :
    wilsonTorusMeasure ρ ν β d N = wilsonMeasure ν (Pi.single · 1)
      (fun g ↦ β * (Fintype.card n' - RCLike.re (trace (ρ g : Matrix n' n' ℂ)))) Finset.univ := by
  have hφ : (fun g : G ↦ β * (Fintype.card n' - RCLike.re (trace (ρ g : Matrix n' n' ℂ)))) =
      fun g ↦ -(β * RCLike.re (trace (ρ g : Matrix n' n' ℂ))) + β * Fintype.card n' :=
    funext fun g ↦ by ring
  rw [hφ, wilsonMeasure_add_const]
  have hw : wilsonTorusWeight (d := d) (N := N) ρ β = wilsonWeight (Pi.single · 1)
      (fun g ↦ -(β * RCLike.re (trace (ρ g : Matrix n' n' ℂ)))) Finset.univ :=
    funext (wilsonTorusWeight_eq_wilsonWeight ρ β)
  rw [wilsonTorusMeasure, wilsonMeasure, wilsonTorusPartition, wilsonPartition, hw]

/-- Integrals against the Wilson measure are weighted integrals against the product measure. -/
theorem integral_wilsonTorusMeasure [NeZero N] [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) → E) :
    ∫ U, g U ∂wilsonTorusMeasure ρ ν β d N = ∫ U, (wilsonTorusWeight ρ β U /
      wilsonTorusPartition ρ ν β d N) • g U ∂Measure.pi fun _ ↦ ν := by
  have hZ := wilsonTorusPartition_pos (d := d) (N := N) (ν := ν) ρ hρ β
  rw [wilsonTorusMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun U ↦ ENNReal.ofReal (wilsonTorusWeight ρ β U / wilsonTorusPartition ρ ν β d N))
    (ENNReal.measurable_ofReal.comp ((measurable_wilsonTorusWeight ρ hρ β).div_const _))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (wilsonTorusWeight_pos ρ β U).le hZ.le)]

/-- **The Wilson measure is invariant under the link reflection** ([Y] Lemma 4.1): the action is
(`sum_re_trace_plaquetteHolonomy_gaugeReflAt`), and so is the product of an inversion-invariant
prior. -/
theorem integral_comp_gaugeReflAt_wilsonTorusMeasure [NeZero N] [IsProbabilityMeasure ν]
    [ν.IsInvInvariant] (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    (k : Fin (d + 1)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) → E}
    (hg : AEStronglyMeasurable g (Measure.pi fun _ ↦ ν)) :
    ∫ U, g (gaugeReflAt N k U) ∂wilsonTorusMeasure ρ ν β d N =
      ∫ U, g U ∂wilsonTorusMeasure ρ ν β d N := by
  have hmp : MeasurePreserving (gaugeReflAt (G := G) N k) (Measure.pi fun _ ↦ ν)
      (Measure.pi fun _ ↦ ν) := by
    have h := (gaugeReflectionAt G N k).measurePreserving_pi (ν := ν) fun l ↦ by
      simp only [gaugeReflectionAt]
      split_ifs
      exacts [Measure.measurePreserving_inv ν, MeasurePreserving.id ν]
    rwa [funext (gaugeReflectionAt_toFun k)] at h
  rw [wilsonTorusMeasure_eq_wilsonMeasure]
  refine integral_comp_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
    (abs_wilsonPlaquetteAction_le ρ β) hmp (fun U ↦ ?_) hg
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_re_trace_plaquetteHolonomy_gaugeReflAt]

/-- **Reflection positivity of the Wilson measure** ([Y] Lemma 4.4, Osterwalder–Seiler):
`0 ≤ 𝔼[conj (F (Θ U)) F U]` for every bounded measurable `F` of the links of the closed half
`0 ≤ x_k ≤ N - 1`, for a left-invariant probability `ν` and `β ≥ 0`
(`integral_conj_gaugeReflAt_mul_mul_exp_re_trace_nonneg`). -/
theorem integral_conj_comp_gaugeReflAt_mul_nonneg_wilsonTorusMeasure [NeZero N]
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (hβ : 0 ≤ β) (k : Fin (d + 1))
    {F : (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) → ℂ} (hF : Measurable F)
    (hFP : DependsOn F
      {l | (l.site k).val < N ∧ ((l.site + Pi.single l.dir 1 : Fin (d + 1) → ZMod (2 * N)) k).val
        < N})
    {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    0 ≤ ∫ U, conj (F (gaugeReflAt N k U)) * F U ∂wilsonTorusMeasure ρ ν β d N := by
  have hZ := wilsonTorusPartition_pos (d := d) (N := N) (ν := ν) ρ hρ β
  have h := integral_conj_gaugeReflAt_mul_mul_exp_re_trace_nonneg (ν := ν) k ρ hρ hβ hF hFP hC
  set Z := wilsonTorusPartition ρ ν β d N
  rw [integral_wilsonTorusMeasure ρ hρ]
  have he : (fun U ↦ (wilsonTorusWeight ρ β U / Z) • (conj (F (gaugeReflAt N k U)) * F U)) =
      fun U ↦ ((Z⁻¹ : ℝ) : ℂ) * (conj (F (gaugeReflAt N k U)) * F U *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n' n' ℂ))) : ℂ)) :=
    funext fun U ↦ by
      rw [Complex.real_smul, wilsonTorusWeight, div_eq_inv_mul]
      push_cast
      ring
  rw [he, integral_const_mul]
  exact mul_nonneg (by exact_mod_cast (inv_pos.2 hZ).le) h

end Measure

/-! ### The lattice symmetries ([Y] Lemma 4.1) -/

section Symmetry

variable {ν : Measure G} {β : ℝ}

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem re_trace_inv (g : G) :
    RCLike.re (trace (ρ g⁻¹ : Matrix n' n' ℂ)) = RCLike.re (trace (ρ g : Matrix n' n' ℂ)) := by
  rw [map_inv, UnitaryGroup.trace_inv, RCLike.star_def, RCLike.conj_re]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem re_trace_conj (c g : G) :
    RCLike.re (trace (ρ (c * g * c⁻¹) : Matrix n' n' ℂ)) =
      RCLike.re (trace (ρ g : Matrix n' n' ℂ)) := by
  have h := UnitaryGroup.trace_mul_mul_inv (ρ c) (ρ g)
  rw [map_mul, map_mul, map_inv, h]

omit [MeasurableMul₂ G] in
/-- **The smeared action density under a cubical bijection of the torus**: if the plaquette map
moves the barycentres so that `F^{per}(x(π p)) = G^{per}(x(p))`, then `𝒪(F)(T U) = 𝒪(G)(U)`. -/
theorem smearedAction_cubicalTransformation [NeZero N] {φ : (Fin (d + 1) → ZMod (2 * N)) ≃
    (Fin (d + 1) → ZMod (2 * N))} {σ : Equiv.Perm (Fin (d + 1))} {s : Fin (d + 1) → ℤˣ}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + (s i : ℤ) • Pi.single (σ i) 1) (ε : ℝ)
    {F F' : (Fin (d + 1) → ℝ) → ℝ}
    (hb : ∀ p, periodise (ε * (2 * N)) F (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε
      (plaquetteMap (Pi.single · 1) φ σ s p)) =
        periodise (ε * (2 * N)) F' (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p))
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    smearedAction ρ ε N F ((cubicalTransformation (G := G) (Pi.single · 1) φ σ s).toFun U) =
      smearedAction ρ ε N F' U := by
  unfold smearedAction
  rw [← (plaquetteMap (Pi.single · 1) φ σ s).sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hb p]
  congr 1
  simp only [plaquetteCost]
  congr 1
  exact apply_plaquetteHolonomy_plaquetteMap hφ (f := fun g ↦ RCLike.re (trace (ρ g :
    Matrix n' n' ℂ))) (re_trace_conj ρ) (re_trace_inv ρ) U p

/-- **The Wilson measure is invariant under the cubical bijections of the torus** ([Y] Lemma 4.1),
for an inversion-invariant `ν`: the product prior and the action are. -/
theorem integral_comp_cubicalTransformation_wilsonTorusMeasure [NeZero N] [IsProbabilityMeasure ν]
    [ν.IsInvInvariant] (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    {φ : (Fin (d + 1) → ZMod (2 * N)) ≃ (Fin (d + 1) → ZMod (2 * N))}
    {σ : Equiv.Perm (Fin (d + 1))} {s : Fin (d + 1) → ℤˣ}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + (s i : ℤ) • Pi.single (σ i) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) → E}
    (hg : AEStronglyMeasurable g (Measure.pi fun _ ↦ ν)) :
    ∫ U, g ((cubicalTransformation (G := G) (Pi.single · 1) φ σ s).toFun U)
        ∂wilsonTorusMeasure ρ ν β d N = ∫ U, g U ∂wilsonTorusMeasure ρ ν β d N := by
  rw [wilsonTorusMeasure_eq_wilsonMeasure]
  exact integral_comp_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
    (abs_wilsonPlaquetteAction_le ρ β) (measurePreserving_cubicalTransformation_pi _ φ σ s ν)
    (sum_apply_plaquetteHolonomy_cubicalTransformation hφ
      (f := fun g ↦ β * (Fintype.card n' - RCLike.re (trace (ρ g : Matrix n' n' ℂ))))
      (fun c g ↦ by simp only [re_trace_conj ρ]) fun g ↦ by simp only [re_trace_inv ρ]) hg

/-- The translation `x ↦ x + a` of the torus is cubical. -/
theorem cubical_addRight (a : Fin (d + 1) → ZMod (2 * N)) (x : Fin (d + 1) → ZMod (2 * N))
    (i : Fin (d + 1)) :
    Equiv.addRight a (x + Pi.single i 1) =
      Equiv.addRight a x + ((1 : ℤˣ) : ℤ) • Pi.single ((1 : Equiv.Perm (Fin (d + 1))) i) 1 := by
  simp only [Equiv.coe_addRight, Units.val_one, one_smul, Equiv.Perm.coe_one, id]
  abel

/-- **The barycentres under a translation** by `a`: `x(p + a) = x(p) + ε a` modulo `2Nε`. -/
theorem periodise_rectBarycentre_translate [NeZero N] (ε : ℝ) (a : Fin (d + 1) → ZMod (2 * N))
    (F : (Fin (d + 1) → ℝ) → ℝ) (p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))) :
    periodise (ε * (2 * N)) F (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε
      (plaquetteMap (Pi.single · 1) (Equiv.addRight a) 1 (fun _ ↦ 1) p)) =
      periodise (ε * (2 * N)) (fun y ↦ F fun μ ↦ y μ + ε * (a μ).val)
        (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p) := by
  obtain ⟨x, μ, ν, h⟩ := p
  have hmap : plaquetteMap (Pi.single · 1) (Equiv.addRight a) 1 (fun _ ↦ 1) ⟨x, μ, ν, h⟩ =
      ⟨x + a, μ, ν, h⟩ := by
    rw [plaquetteMap_apply]
    exact LatticePlaquette.ofNe_eq_of_lt _ h (by simp [loopCorner]) rfl rfl
  have hval : ∀ i, ∃ m : ℤ, (((x + a) i).val : ℝ) = (x i).val + (a i).val + (2 * N : ℕ) * m :=
    fun i ↦ by
      obtain ⟨m, hm⟩ :=
        ZMod.exists_val_eq_intCast_sub (R := ℝ) (n := 2 * N) (z := (x + a) i) (w := 0)
          (c := ((x i).val + (a i).val : ℕ)) (by simp)
      refine ⟨m, ?_⟩
      rw [hm, ZMod.val_zero]
      push_cast
      ring
  choose m hm using hval
  rw [hmap, periodise_comp_add]
  conv_lhs => rw [show rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε ⟨x + a, μ, ν, h⟩ =
      fun i ↦ (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε ⟨x, μ, ν, h⟩ i + ε * (a i).val) +
        ε * (2 * N) * m i from funext fun i ↦ by
    simp only [rectBarycentre]
    rw [hm i]
    push_cast
    ring]
  rw [periodise_add]

/-- **The barycentres under a permutation of the coordinates**: `x(π_σ p) = x(p) ∘ σ⁻¹`. -/
theorem rectBarycentre_permute [NeZero N] (ε : ℝ) (σ : Equiv.Perm (Fin (d + 1)))
    (p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))) :
    rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε (plaquetteMap (Pi.single · 1)
      (Equiv.arrowCongr σ (Equiv.refl _)) σ (fun _ ↦ 1) p) =
      rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p ∘ σ.symm := by
  obtain ⟨x, μ, ν, h⟩ := p
  rw [plaquetteMap_apply]
  funext i
  simp only [loopCorner, ite_true, sub_zero, Function.comp_apply]
  rw [rectBarycentre_ofNe]
  simp only [rectBarycentre, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  have e1 : (i = σ μ) ↔ (σ.symm i = μ) := ⟨fun hi ↦ by rw [hi, Equiv.symm_apply_apply],
    fun hi ↦ by rw [← hi, Equiv.apply_symm_apply]⟩
  have e2 : (i = σ ν) ↔ (σ.symm i = ν) := ⟨fun hi ↦ by rw [hi, Equiv.symm_apply_apply],
    fun hi ↦ by rw [← hi, Equiv.apply_symm_apply]⟩
  simp only [e1, e2]

/-- The permutation of the coordinates of the torus is cubical. -/
theorem cubical_permute (σ : Equiv.Perm (Fin (d + 1))) (x : Fin (d + 1) → ZMod (2 * N))
    (i : Fin (d + 1)) :
    Equiv.arrowCongr σ (Equiv.refl _) (x + Pi.single i 1) =
      Equiv.arrowCongr σ (Equiv.refl _) x + (((fun _ ↦ 1 : Fin (d + 1) → ℤˣ) i : ℤˣ) : ℤ) •
        Pi.single (σ i) 1 := by
  funext j
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, Pi.add_apply,
    Units.val_one, one_smul]
  congr 1
  by_cases hj : σ.symm j = i
  · subst hj
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])]

end Symmetry

end LatticeGauge
