/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.FibreCriticalRegularity

/-!
# The second-order bound needs criticality

The norm (43) of T. Bałaban, CMP 102 (1985), 277, does not control `D⋆ D y` at the scale `ℓ⁻³`: a
field on one link of the last layer has a norm (43) `ℓ² ‖y‖`, and its curl-curl has the size `‖y‖`.
So the bound of
`Multiscale.exists_norm_curlAdjointCurl_le_of_isCriticalConfiguration_subrepresentation` is false
without the criticality of the field, whatever the constants, already at the trivial background.

* `Multiscale.exists_lt_norm_curlAdjointCurl_single`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

open LargeField

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- The curl-curl of a field on one link at the trivial background, at that link: `2 (d - 1) z`. -/
theorem curlAdjointCurl_one_single_self {n : ℕ} (hn : 1 < n) (l : LatticeLink (ι → ZMod n) ι)
    (z : A) : curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (1 : LatticeLink (ι → ZMod n) ι → unitary A) 1 (Pi.single l z) l =
        ((2 * (Fintype.card ι - 1) : ℕ) : ℂ) • z := by
  have : Fact (1 < n) := ⟨hn⟩
  have h1 (ν : ι) : (Pi.single ν 1 : ι → ZMod n) ≠ 0 := by simp
  have hs (x : ι → ZMod n) (μ : ι) (h : x ≠ l.site) :
      (Pi.single l z : LatticeLink (ι → ZMod n) ι → A) ⟨x, μ⟩ = 0 :=
    Pi.single_eq_of_ne (fun hh ↦ h (congrArg LatticeLink.site hh)) _
  have hd (x : ι → ZMod n) (μ : ι) (h : μ ≠ l.dir) :
      (Pi.single l z : LatticeLink (ι → ZMod n) ι → A) ⟨x, μ⟩ = 0 :=
    Pi.single_eq_of_ne (fun hh ↦ h (congrArg LatticeLink.dir hh)) _
  have hc (ν : ι) : covariantSquareCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (1 : LatticeLink (ι → ZMod n) ι → unitary A) (Pi.single l z) l.site l.dir ν -
      covariantSquareCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary A) (Pi.single l z)
          (l.site - Pi.single ν 1) l.dir ν = if ν = l.dir then 0 else (2 : ℂ) • z := by
    split_ifs with h
    · rw [h, covariantSquareCurl_self, covariantSquareCurl_self, sub_zero]
    · have h2 : (Pi.single l z : LatticeLink (ι → ZMod n) ι → A) ⟨l.site, l.dir⟩ = z :=
        Pi.single_eq_same _ _
      simp only [covariantSquareCurl_apply, Pi.one_apply, unitaryConj_apply, OneMemClass.coe_one,
        star_one, one_mul, mul_one, sub_add_cancel]
      rw [h2, hd _ ν h, hd _ ν h, hd _ ν h, hd _ ν h, hs _ l.dir (by simp [h1]),
        hs _ l.dir (by simp [sub_eq_self, h1]), two_smul]
      abel
  rw [curlAdjointCurl_eq, one_pow, inv_one, one_smul]
  have h2 (z : A) (x : ι → ZMod n) (ν : ι) : unitaryConj
      ((1 : LatticeLink (ι → ZMod n) ι → unitary A) ⟨x, ν⟩)⁻¹ z = z := by
    rw [Pi.one_apply, inv_one, unitaryConj_apply, OneMemClass.coe_one, star_one, one_mul, mul_one]
  simp only [h2, hc]
  rw [Finset.sum_ite, sum_const_zero, zero_add, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    filter_ne', card_erase_of_mem (mem_univ _), card_univ, Nat.cast_mul, mul_comm]
  rfl

/-- **The second-order bound fails for fields which are not critical**: for a self-adjoint `u ≠ 0`
and two directions, and for every radius `r`, constant `C` and thresholds, there are a depth, a
volume and a field `y` on one link with values in `ℝ u`, of norm (43) less than `r`, at the trivial
background and with the whole torus as the only domain, with
`C (α + ‖y‖) ℓ(l)⁻³ < ‖(D⋆ D y)(l)‖`. -/
theorem exists_lt_norm_curlAdjointCurl_single {u : selfAdjoint A} (hu : u ≠ 0) {μ₀ ν₀ : ι}
    (hμν : μ₀ ≠ ν₀) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {r αs : ℝ} (hr : 0 < r) (hαs : 0 < αs)
    (C ϱs : ℝ) (νs : ℕ) :
    ∃ (N K : ℕ) (_ : NeZero N) (α t : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L N K)) := fun _ ↦ univ
      let W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A := 1
      let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      let y : FineField ι A L N K := t • Pi.single l u
      νs ≤ N ∧ IsDomainSequence L N K 1 ϱs Ω ∧ 0 < α ∧ α ≤ αs ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ ∧
      ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖ < r ∧
      C * (α + ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖) *
          levelSpacing L (linkLayer (Pi.single · 1) K Ω l) ^ 3 <
        ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (y l : A)) l‖ := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL1
  have hun : 0 < ‖(u : A)‖ := norm_pos_iff.2 fun h ↦ hu (Subtype.ext h)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (max C 1) hL1
  have hKC : C < (L : ℝ) ^ K := (le_max_left _ _).trans_lt hK
  have hPK : 0 < (L : ℝ) ^ K := pow_pos hL0 K
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min (r / 2) αs := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ lt_min (by positivity) hαs
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = q / (((L : ℝ) ^ K) ^ 2 * ‖(u : A)‖) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htq : ((L : ℝ) ^ K) ^ 2 * (t * ‖(u : A)‖) = q := by
    rw [ht]
    field_simp
  have hN0 : NeZero (νs + 2) := ⟨by omega⟩
  refine ⟨νs + 2, K, hN0, q, t, ⟨0, μ₀⟩, ?_⟩
  intro Ω W S y
  have hn : 1 < towerSize L (νs + 2) K := by
    rw [towerSize_eq]
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (νs + 2) (pow_pos (NeZero.pos L) K))
  have hlay (l : LatticeLink (ι → ZMod (towerSize L (νs + 2) K)) ι) :
      linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 2) K))) K Ω l = K := by
    rw [linkLayer, layer_univ, layer_univ, max_self]
  have hyl : (fun l ↦ (y l : A)) = Pi.single ⟨0, μ₀⟩ ((t : ℂ) • (u : A)) := funext fun l ↦ by
    change ((t • (Pi.single ⟨0, μ₀⟩ u : LatticeLink (ι → ZMod (towerSize L (νs + 2) K)) ι →
      selfAdjoint A) l : selfAdjoint A) : A) = _
    by_cases h : l = ⟨0, μ₀⟩
    · rw [h, Pi.single_eq_same, Pi.single_eq_same, selfAdjoint.val_smul, Complex.coe_smul]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, smul_zero]
      rfl
  have hyn (l : LatticeLink (ι → ZMod (towerSize L (νs + 2) K)) ι) :
      ‖(y l : A)‖ ≤ t * ‖(u : A)‖ := by
    rw [show (y l : A) = (fun l ↦ (y l : A)) l from rfl, hyl]
    by_cases h : l = ⟨0, μ₀⟩
    · rw [h, Pi.single_eq_same, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    · rw [Pi.single_eq_of_ne h, norm_zero]
      positivity
  have hjet : ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖ ≤ q := by
    refine (ScaledSup.norm_le_iff hq0.le).2 ⟨fun l ↦ ?_, fun d ↦ ?_⟩
    · change (L : ℝ) ^ linkLayer _ K Ω l * ‖(y l : A)‖ ≤ q
      rw [hlay]
      refine (mul_le_mul_of_nonneg_left (hyn l) hPK.le).trans ?_
      rw [← htq, sq, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL1.le)
    · change ((L : ℝ) ^ linkLayer _ K Ω d.1) ^ 2 * ‖unitaryConj (W ⟨d.1.site, d.2⟩)
        (y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩ : A) - (y d.1 : A)‖ ≤ q
      rw [hlay, ← htq]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h2 : unitaryConj (W ⟨d.1.site, d.2⟩)
          (y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩ : A) =
            (y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩ : A) := by
        rw [unitaryConj_apply]
        change (1 : A) * _ * star (1 : A) = _
        rw [star_one, one_mul, mul_one]
      rw [h2]
      -- the two links are different, so one of the two values is zero
      by_cases h : d.1 = ⟨0, μ₀⟩
      · have h3 : (⟨d.1.site + Pi.single d.2 1, d.1.dir⟩ :
            LatticeLink (ι → ZMod (towerSize L (νs + 2) K)) ι) ≠ ⟨0, μ₀⟩ := fun hh ↦ by
          have : Fact (1 < towerSize L (νs + 2) K) := ⟨hn⟩
          have h4 := congrArg LatticeLink.site hh
          rw [h] at h4
          simp at h4
        rw [show (y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩ : A) = 0 by
          rw [show (y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩ : A) =
            (fun l ↦ (y l : A)) ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩ from rfl, hyl,
            Pi.single_eq_of_ne h3], zero_sub, norm_neg]
        exact hyn _
      · rw [show (y d.1 : A) = 0 by
          rw [show (y d.1 : A) = (fun l ↦ (y l : A)) d.1 from rfl, hyl, Pi.single_eq_of_ne h],
          sub_zero]
        exact hyn _
  refine ⟨by omega, isDomainSequence_univ K 1 ϱs, hq0, hq ▸ min_le_right _ _,
    one_mem_domainRegularSet _ (fun l ↦ plaquetteDivergence_one _ _ l) (NeZero.pos L) Ω K _
      (fun _ _ ↦ hq0) (fun _ _ ↦ hq0),
    hjet.trans_lt ((hq ▸ min_le_left _ _).trans_lt (by linarith)), ?_⟩
  rw [hyl, curlAdjointCurl_one_single_self hn, ← hyl, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ht0.le, Complex.norm_natCast, hlay, levelSpacing]
  have hd : (2 : ℝ) ≤ ((2 * (Fintype.card ι - 1) : ℕ) : ℝ) := by
    have h := Finset.card_le_univ ({μ₀, ν₀} : Finset ι)
    rw [card_pair hμν] at h
    exact_mod_cast (by omega : 2 ≤ 2 * (Fintype.card ι - 1))
  have hP : 0 ≤ ((L : ℝ) ^ K)⁻¹ ^ 3 := by positivity
  have h1 : max C 1 * (q + q) * ((L : ℝ) ^ K)⁻¹ ^ 3 < 2 * (t * ‖(u : A)‖) := by
    rw [← htq]
    have h2 : max C 1 * (((L : ℝ) ^ K) ^ 2 * (t * ‖(u : A)‖) + ((L : ℝ) ^ K) ^ 2 *
        (t * ‖(u : A)‖)) * ((L : ℝ) ^ K)⁻¹ ^ 3 = 2 * (t * ‖(u : A)‖) *
          (max C 1 / (L : ℝ) ^ K) := by
      field_simp
      ring
    rw [h2]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hPK).2 hK)
  have h3 : C * (q + ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖) * ((L : ℝ) ^ K)⁻¹ ^ 3 ≤
      max C 1 * (q + q) * ((L : ℝ) ^ K)⁻¹ ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ hP
    exact mul_le_mul (le_max_left _ _) (add_le_add le_rfl hjet)
      (add_nonneg hq0.le (norm_nonneg _)) (zero_le_one.trans (le_max_right _ _))
  exact h3.trans_lt (h1.trans_le (mul_le_mul_of_nonneg_right hd (by positivity)))

end LatticeGauge.Multiscale
