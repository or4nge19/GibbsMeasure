/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionPairCentre
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessian

/-!
# The tower of pair gauge averages on the backward cone of a link

The normaliser quotients `towerNormalizerQuotient F U w W i` are the iterated pair gauge averages
of the fine gauge function `w` (`towerNormalizerQuotient_succ`). This file owns the inputs of
their level induction on the backward cone of a coarse link: the transport of the linear average
of a gauge function along a path of the cone, and one step of the pair average in exponential
coordinates.

## Main results

* `LatticeGauge.norm_pathHolonomyDeriv_le_of_pathLinks`: the linearised transport is bounded by
  the field on the links of the path.
* `LatticeGauge.exists_towerGaugeAverage_sub_unitaryConj_eq_pathHolonomyDeriv_of_cone`: the
  transport of `Q'_t ω` along a path of the cone is the linearised transport of `Q^B_t (D(U) ω)`.
* `LatticeGauge.exists_exp_neg_I_smul_eq_stepPairGaugeAverage`: one step of the pair average in
  exponential coordinates `h = e^{-iμ}`.
* `LatticeGauge.exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le`: the level induction of the
  normaliser quotients of `e^{-iλ}` (a reduction to the relative contour variables and the
  transport bound).

Host: `LatticeGauge.towerNormalizerQuotient`, `LatticeGauge.towerGaugeAverage`,
`LatticeGauge.towerBlockSumAverage` (carrier); no new object.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-- **The linearised transport is bounded by the field on the links of the path**: if
`‖Y l‖ ≤ η` on the links of the path, then `‖h_w(Y)‖ ≤ |w| η`. -/
theorem norm_pathHolonomyDeriv_le_of_pathLinks {X : Type*} [AddGroup X] (e : ι → X)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A) {η : ℝ} (x : X)
    (w : List (ι × Bool)) (hY : ∀ l ∈ pathLinks e x w, ‖Y l‖ ≤ η) :
    ‖pathHolonomyDeriv W e Y x w‖ ≤ w.length * η := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at hY
    have hs : ‖stepTransportDeriv W e Y x s‖ ≤ η := by
      obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTransportDeriv, Bool.false_eq_true, ↓reduceIte, norm_neg,
          norm_unitaryConj_apply]
        exact hY.1
      · simp only [stepTransportDeriv, ↓reduceIte]
        exact hY.1
    calc ‖pathHolonomyDeriv W e Y x (s :: w)‖
        ≤ ‖stepTransportDeriv W e Y x s‖ +
            ‖unitaryConj (stepTransport e W x s)
              (pathHolonomyDeriv W e Y (stepTarget e x s) w)‖ :=
          norm_add_le _ _
      _ ≤ η + w.length * η := by
          rw [norm_unitaryConj_apply]
          exact add_le_add hs (ih _ hY.2)
      _ = (s :: w).length * η := by
          simp only [List.length_cons]
          push_cast
          ring

section Cone

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The transport of the average of a gauge function along a path of the backward cone of a
link** (CMP 99 (3.114)–(3.115) along a contour, the identity (A.9d) of the tower of pair
averages): there is `r > 0` such that for a link `c₀` of level `j`, a level `t ∈ [j, K]` and a
path `w` of level `t` from `x` whose links have their end points of level `j` at the end points
of `c₀`, if the loops of the cone of `c₀` are within `r` of `1`, then
`Q'_t ω (x) - Ad(Ū^t(w)) Q'_t ω (x_w)` is the linearised transport of `Q^B_t (D(U) ω)` along
`w`. -/
theorem exists_towerGaugeAverage_sub_unitaryConj_eq_pathHolonomyDeriv_of_cone :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {j t : ℕ}, j ≤ t → t ≤ K →
    ∀ c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι,
    (∀ t', j ≤ t' → t' < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t')) ι,
      towerIndex L N t' j c'.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
      towerIndex L N t' j (c'.site + Pi.single c'.dir 1) ∈
        ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t' + 1))
        (torusBlockCenter L (towerSize L N t') c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ (x : ι → ZMod (towerSize L N t)) (w : List (ι × Bool)),
    (∀ b ∈ pathLinks (Pi.single · 1) x w,
      towerIndex L N t j b.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) ∧
      towerIndex L N t j (b.site + Pi.single b.dir 1) ∈
        ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _)) →
    ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      (towerGaugeAverage F U t ω x : A) -
          unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U t) x w)
            (towerGaugeAverage F U t ω (pathEnd (Pi.single · 1) x w)) =
        pathHolonomyDeriv (levelFieldN A L N K U t) (Pi.single · 1)
          (towerBlockSumAverage F U t (gaugeDirection (Pi.single · 1) U ω)) x w := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_gaugeDirection_apply_of_cone (ι := ι) (A := A)
    (L := L)
  refine ⟨r, hr, fun N K _ U F hF j t hjt htK c₀ hU x w hw ω ↦ ?_⟩
  have hmem (b : LatticeLink (ι → ZMod (towerSize L N t)) ι)
      (hb : b ∈ pathLinks (Pi.single · 1) x w) {t' : ℕ} (htt' : t ≤ t') (ht'K : t' ≤ K)
      (y : ι → ZMod (towerSize L N t'))
      (hy : towerIndex L N t' t y ∈ ({b.site, b.site + Pi.single b.dir 1} : Finset _)) :
      towerIndex L N t' j y ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) := by
    rw [← LargeField.towerIndex_towerIndex hjt htt' y]
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]
      exact (hw b hb).1
    · rw [Finset.mem_singleton.1 h]
      exact (hw b hb).2
  refine (pathHolonomyDeriv_gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t)
    (towerGaugeAverage F U t ω) x w).symm.trans
      (pathHolonomyDeriv_congr (Pi.single · 1) (levelFieldN A L N K U t) fun b hb ↦ ?_)
  refine (H N K U hF htK b (fun t' htt' ht'K c' h1 h2 τ hτ ↦ ?_) ω).symm
  exact hU t' (hjt.trans htt') ht'K c' (hmem b hb htt' ht'K.le _ h1) (hmem b hb htt' ht'K.le _ h2)
    τ hτ

end Cone

section Step

variable [Fintype ι] [LinearOrder ι]

/-- **Averages of conjugates differ by at most the differences of the conjugated values.** -/
theorem norm_contourAverage_unitaryConj_sub_le {F : (ι → ℤ) → Finset (List (ι × Bool))} {L : ℕ}
    [NeZero L] (hF : IsContourChoice F) (g : (ι → ℤ) → List (ι × Bool) → unitary A)
    (f₁ f₂ : (ι → ℤ) → List (ι × Bool) → A) {E : ℝ}
    (h : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q, ‖f₁ q Γ - f₂ q Γ‖ ≤ E) :
    ‖contourAverage F L (fun q Γ ↦ unitaryConj (g q Γ) (f₁ q Γ)) -
        contourAverage F L (fun q Γ ↦ unitaryConj (g q Γ) (f₂ q Γ))‖ ≤ E := by
  rw [← contourAverage_sub]
  refine norm_contourAverage_le hF fun q hq Γ hΓ ↦ ?_
  rw [← map_sub, norm_unitaryConj_apply]
  exact h q hq Γ hΓ

variable (A) [Nontrivial A] in
/-- **One step of the pair gauge average in exponential coordinates** (Bałaban, CMP 98 (1985),
pp. 31–32, (89)–(91), (105); Lemma 5.1 with `h = e^{-iμ}`): there are `r > 0` and `C ≥ 0`,
depending on `A` only, such that if the gauge function is `e^{-iμ}` at the block centre `c` and
at the ends of the contours, `‖μ(c)‖ ≤ 1/4`, the relative contour variables of `V` are `e^{t}`
with `‖t‖ ≤ σ ≤ r`, and the transports `Ad(V₀(Γ)) μ(Γ₊)` are within `ω ≤ r` of `μ(c)`, then the
pair average is `e^{-iμ'}` with `‖μ' - avg_Γ Ad(V₀(Γ)) μ(Γ₊)‖ ≤ C (σ + ω) ω`. -/
theorem exists_exp_neg_I_smul_eq_stepPairGaugeAverage : ∃ r > 0, ∃ C ≥ 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F → ∀ (L M : ℕ) [NeZero L]
      (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (h : (ι → ZMod (L * M)) → unitary A) (z : ι → ZMod M) (μ : (ι → ZMod (L * M)) → A)
      (t : (ι → ℤ) → List (ι × Bool) → A) (σ ω : ℝ),
      ‖μ (torusBlockCenter L M z)‖ ≤ 1 / 4 → σ ≤ r → ω ≤ r →
      (h (torusBlockCenter L M z) : A) = exp (-(I • μ (torusBlockCenter L M z))) →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
            exp (t q Γ) ∧ ‖t q Γ‖ ≤ σ) →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        (h (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) : A) =
          exp (-(I • μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ))) ∧
        ‖unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
          (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)) -
            μ (torusBlockCenter L M z)‖ ≤ ω) →
      ∃ μ' : A, exp (-(I • μ')) = (stepPairGaugeAverage F L M V₀ V h z : A) ∧
        ‖μ' - contourAverage F L (fun _ Γ ↦
          unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
            (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)))‖ ≤ C * (σ + ω) * ω := by
  obtain ⟨r, hr, C, hC, H⟩ := exists_exp_eq_stepPairGaugeAverage_and_norm_sub_le A
  refine ⟨r, hr, C, hC, fun F hF L M _ V₀ V h z μ t σ ω hμ hσ hω hc ht hv ↦ ?_⟩
  have hu : ‖-(I • μ (torusBlockCenter L M z))‖ ≤ 1 / 4 := by
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact hμ
  have hv' : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ *
        h (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
          exp (-(I • μ (torusBlockCenter L M z)) +
            -(I • (unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
              (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)) -
                μ (torusBlockCenter L M z)))) ∧
        ‖-(I • (unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
          (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)) -
            μ (torusBlockCenter L M z)))‖ ≤ ω := fun q hq Γ hΓ ↦ by
    refine ⟨?_, ?_⟩
    · have huv : -(I • μ (torusBlockCenter L M z)) +
          -(I • (unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
            (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)) -
              μ (torusBlockCenter L M z))) =
          unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
            (-(I • μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ))) := by
        rw [map_neg, unitaryConj_apply, unitaryConj_apply, mul_smul_comm, smul_mul_assoc]
        simp only [smul_sub]
        abel
      rw [huv, exp_unitaryConj, ← (hv q hq Γ hΓ).1]
      try rfl
    · rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
      exact (hv q hq Γ hΓ).2
  obtain ⟨u', hu', hb⟩ := H F hF L M V₀ V h z (-(I • μ (torusBlockCenter L M z))) t
    (fun _ Γ ↦ -(I • (unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
      (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)) - μ (torusBlockCenter L M z))))
    σ ω hu hσ hω hc ht hv'
  refine ⟨I • u', ?_, ?_⟩
  · rw [smul_smul, I_mul_I, neg_one_smul, neg_neg]
    exact hu'
  · have h1 := contourAverage_smul_complex (F := F) (L := L) (-I) (fun _ Γ ↦
      unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
        (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)) - μ (torusBlockCenter L M z))
    rw [contourAverage_sub (F := F) (L := L) (fun _ Γ ↦
        unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
          (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)))
        (fun _ _ ↦ μ (torusBlockCenter L M z)), contourAverage_const hF] at h1
    simp only [neg_smul] at h1
    rw [h1] at hb
    have key : I • u' - contourAverage F L (fun _ Γ ↦
        unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
          (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ))) =
        I • (u' - -(I • μ (torusBlockCenter L M z)) -
          -(I • (contourAverage F L (fun _ Γ ↦
            unitaryConj (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
              (μ (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ))) -
            μ (torusBlockCenter L M z)))) := by
      simp only [smul_sub, smul_neg, smul_smul, I_mul_I, neg_one_smul]
      abel
    rw [key, norm_smul, Complex.norm_I, one_mul]
    exact hb

end Step

section Tower

variable [Fintype ι] [LinearOrder ι]

variable (A) [Nontrivial A] in
/-- **One level of the tower of pair gauge averages** (Lemma 5.2, the step; Bałaban, CMP 98
(1985), pp. 31–32, (89)–(91), (105)): there are `r > 0` and `C ≥ 0`, depending on `A` only,
such that if the normaliser quotient of level `i + 1` is `e^{-iμ}` on the block of `z` with
`‖μ - Q'_{i+1} λ‖ ≤ E`, `‖Q'_{i+1} λ (c)‖ + E ≤ 1/4` at the centre `c`, the relative contour
variables of the new averages of `W` are `e^{t}` with `‖t‖ ≤ σ ≤ r`, and the transports of
`Q'_{i+1} λ` along the contours are within `P` of its value at `c`, `P + 2 E ≤ r`, then the
quotient of level `i` at `z` is `e^{-iμ'}` with
`‖μ' - Q'_i λ (z)‖ ≤ E + C (σ + P + 2 E) (P + 2 E)`. -/
theorem exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le_of_succ : ∃ r > 0, ∃ C ≥ 0,
    ∀ (L N K : ℕ) [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool))),
    IsContourChoice F →
    ∀ (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (w : (ι → ZMod (towerSize L N K)) → unitary A)
      (lam : (ι → ZMod (towerSize L N K)) → selfAdjoint A) {i : ℕ}, i < K →
    ∀ (z : ι → ZMod (towerSize L N i)) (μ : (ι → ZMod (towerSize L N (i + 1))) → A)
      (σ P E : ℝ), σ ≤ r → P + 2 * E ≤ r →
      ‖(towerGaugeAverage F U (i + 1) lam (torusBlockCenter L (towerSize L N i) z) : A)‖ + E ≤
        1 / 4 →
      (∀ y : ι → ZMod (towerSize L N (i + 1)), torusBlockIndex L (towerSize L N i) y = z →
        (towerNormalizerQuotient F U w W (i + 1) y : A) = exp (-(I • μ y)) ∧
        ‖μ y - (towerGaugeAverage F U (i + 1) lam y : A)‖ ≤ E) →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q, ∃ t : A,
        ((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ *
          (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : unitary A) : A) = exp t ∧
          ‖t‖ ≤ σ) →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ)
          (towerGaugeAverage F U (i + 1) lam
            (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ)) -
          (towerGaugeAverage F U (i + 1) lam (torusBlockCenter L (towerSize L N i) z) : A)‖ ≤
            P) →
      ∃ μ' : A, (towerNormalizerQuotient F U w W i z : A) = exp (-(I • μ')) ∧
        ‖μ' - (towerGaugeAverage F U i lam z : A)‖ ≤ E + C * (σ + (P + 2 * E)) * (P + 2 * E) := by
  obtain ⟨r, hr, C, hC, H⟩ := exists_exp_neg_I_smul_eq_stepPairGaugeAverage (ι := ι) A
  refine ⟨r, hr, C, hC, fun L N K _ _ F hF U W w lam i hi z μ σ P E hσ hPE hsmall hμ ht hP ↦
    ?_⟩
  have hend : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q, torusBlockIndex L (towerSize L N i)
      (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ) = z :=
    fun q hq Γ hΓ ↦ by
      obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 ((hF q).2 hΓ)
      rw [pathEnd_axialWord_of_nodup ho ho']
      exact torusBlockIndex_torusBlockCenter_add_sum z hq
  have hc := hμ _ (torusBlockIndex_torusBlockCenter z)
  have hμc : ‖μ (torusBlockCenter L (towerSize L N i) z)‖ ≤ 1 / 4 := by
    have h1 := norm_add_le (μ (torusBlockCenter L (towerSize L N i) z) -
      (towerGaugeAverage F U (i + 1) lam (torusBlockCenter L (towerSize L N i) z) : A))
      (towerGaugeAverage F U (i + 1) lam (torusBlockCenter L (towerSize L N i) z) : A)
    rw [sub_add_cancel] at h1
    linarith [hc.2]
  choose! t ht' using ht
  have hv : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      (towerNormalizerQuotient F U w W (i + 1)
          (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ) : A) =
        exp (-(I • μ (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ))) ∧
      ‖unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) z) Γ)
        (μ (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ)) -
          μ (torusBlockCenter L (towerSize L N i) z)‖ ≤ P + 2 * E := fun q hq Γ hΓ ↦ by
    have he := hμ (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ)
      (hend q hq Γ hΓ)
    refine ⟨he.1, ?_⟩
    have hsplit : unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) z) Γ)
        (μ (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ)) -
          μ (torusBlockCenter L (towerSize L N i) z) =
        unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) z) Γ)
          (μ (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ) -
            (towerGaugeAverage F U (i + 1) lam
              (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ) : A)) +
        (unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ)
          (towerGaugeAverage F U (i + 1) lam
            (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ)) -
          (towerGaugeAverage F U (i + 1) lam (torusBlockCenter L (towerSize L N i) z) : A)) -
        (μ (torusBlockCenter L (towerSize L N i) z) -
          (towerGaugeAverage F U (i + 1) lam (torusBlockCenter L (towerSize L N i) z) : A)) := by
      rw [map_sub]
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_unitaryConj_apply]
    linarith [he.2, hc.2, hP q hq Γ hΓ]
  obtain ⟨μ', hμ', hb⟩ := H F hF L (towerSize L N i) (levelFieldN A L N K U (i + 1))
    (towerNewAverage F U W (i + 1)) (towerNormalizerQuotient F U w W (i + 1)) z μ t σ (P + 2 * E)
    hμc hσ hPE hc.1 ht' hv
  refine ⟨μ', (congrArg (fun f ↦ (f z : A))
    (towerNormalizerQuotient_succ F U w W hi)).trans hμ'.symm, ?_⟩
  have hQ : (towerGaugeAverage F U i lam z : A) = contourAverage F L (fun _ Γ ↦
      unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) z) Γ)
        (towerGaugeAverage F U (i + 1) lam
          (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ) : A)) := by
    rw [towerGaugeAverage_apply_of_lt F U hi]
    rfl
  refine (norm_sub_le_norm_sub_add_norm_sub μ' _ (towerGaugeAverage F U i lam z : A)).trans
    ((add_le_add hb ?_).trans_eq (add_comm _ _))
  rw [hQ]
  exact norm_contourAverage_unitaryConj_sub_le hF _ _ _ fun q hq Γ hΓ ↦ (hμ _ (hend q hq Γ hΓ)).2

variable (A) [Nontrivial A] in
/-- **The tower of pair gauge averages of `e^{-iλ}` on a region** (Lemma 5.2 (i) as a REDUCTION
to the relative contour variables (5.4) and the transport bound of (A.9d); Bałaban, CMP 98
(1985), pp. 31–32, (89)–(91), (105)): with `r`, `C` depending on `A` only, for sites of level
`i ∈ [j, K]` above a set `S` of level `j`, if the relative contour variables of the new averages
of `W` at level `i + 1` are `e^{t}` with `‖t‖ ≤ σ_i`, the transports of `Q'_{i+1} λ` along the
contours are within `P_i` of its value at the centre, `σ_i ≤ r`, `P_i + 2 E_{i+1} ≤ r`,
`‖Q'_i λ‖ + E_i ≤ 1/4` for `i > j`, `0 ≤ E_K` and
`E_{i+1} + C (σ_i + P_i + 2 E_{i+1}) (P_i + 2 E_{i+1}) ≤ E_i`, then the normaliser quotient of
`e^{-iλ}` of level `i` is `e^{-iμ}` with `‖μ - Q'_i λ‖ ≤ E_i`. -/
theorem exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le : ∃ r > 0, ∃ C ≥ 0,
    ∀ (L N K : ℕ) [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool))),
    IsContourChoice F →
    ∀ (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (lam : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (j : ℕ)
      (S : Finset (ι → ZMod (towerSize L N j))) (σ P E : ℕ → ℝ),
      (∀ i, j ≤ i → i < K → σ i ≤ r ∧ P i + 2 * E (i + 1) ≤ r ∧
        E (i + 1) + C * (σ i + (P i + 2 * E (i + 1))) * (P i + 2 * E (i + 1)) ≤ E i) →
      0 ≤ E K →
      (∀ i, j < i → i ≤ K → ∀ y : ι → ZMod (towerSize L N i), towerIndex L N i j y ∈ S →
        ‖(towerGaugeAverage F U i lam y : A)‖ + E i ≤ 1 / 4) →
      (∀ i, j ≤ i → i < K → ∀ z : ι → ZMod (towerSize L N i), towerIndex L N i j z ∈ S →
        (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q, ∃ t : A,
          ((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (i + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ *
            (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : unitary A) : A) = exp t ∧
            ‖t‖ ≤ σ i) ∧
        ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
          ‖unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ)
            (towerGaugeAverage F U (i + 1) lam
              (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ)) -
            (towerGaugeAverage F U (i + 1) lam (torusBlockCenter L (towerSize L N i) z) : A)‖ ≤
              P i) →
      ∀ i, j ≤ i → i ≤ K → ∀ z : ι → ZMod (towerSize L N i), towerIndex L N i j z ∈ S →
        ∃ μ : A, (towerNormalizerQuotient F U (fun x ↦ selfAdjoint.expUnitary (-lam x)) W i z :
            A) = exp (-(I • μ)) ∧ ‖μ - (towerGaugeAverage F U i lam z : A)‖ ≤ E i := by
  obtain ⟨r, hr, C, hC, H⟩ :=
    exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le_of_succ (ι := ι) A
  refine ⟨r, hr, C, hC, fun L N K _ _ F hF U W lam j S σ P E hstep hEK hsmall hin i hji hiK ↦ ?_⟩
  revert hji
  induction hiK using Nat.decreasingInduction with
  | self =>
    intro _ z _
    refine ⟨(lam z : A), ?_, ?_⟩
    · rw [towerNormalizerQuotient_self]
      show (selfAdjoint.expUnitary (-lam z) : A) = _
      rw [selfAdjoint.expUnitary_coe, NegMemClass.coe_neg, smul_neg]
    · rw [towerGaugeAverage_self, LinearMap.id_apply, sub_self, norm_zero]
      exact hEK
  | of_succ i hiK ih =>
    intro hji z hz
    have hreg : ∀ y : ι → ZMod (towerSize L N (i + 1)), torusBlockIndex L (towerSize L N i) y = z →
        towerIndex L N (i + 1) j y ∈ S := fun y hy ↦ by
      rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hji y, hy]
      exact hz
    have ih' : ∀ y : ι → ZMod (towerSize L N (i + 1)), towerIndex L N (i + 1) j y ∈ S →
        ∃ μ : A, (towerNormalizerQuotient F U (fun x ↦ selfAdjoint.expUnitary (-lam x)) W (i + 1)
            y : A) = exp (-(I • μ)) ∧
          ‖μ - (towerGaugeAverage F U (i + 1) lam y : A)‖ ≤ E (i + 1) :=
      ih (by omega)
    choose! μ hμ using ih'
    have h3 := hstep i hji hiK
    have h4 := hin i hji hiK z hz
    refine (H L N K F hF U W (fun x ↦ selfAdjoint.expUnitary (-lam x)) lam hiK z μ (σ i) (P i)
      (E (i + 1)) h3.1 h3.2.1
      (hsmall (i + 1) (by omega) hiK _ (hreg _ (torusBlockIndex_torusBlockCenter z)))
      (fun y hy ↦ hμ y (hreg y hy)) h4.1 h4.2).imp fun μ' hμ' ↦ ⟨hμ'.1, hμ'.2.trans h3.2.2⟩

end Tower

section Bound

variable [Fintype ι] [LinearOrder ι]

/-- **The average of a gauge function is bounded by its supremum**: if `‖ω x‖ ≤ α` at every
fine site, then `‖Q'_i ω (y)‖ ≤ α` at every site of every level `i ≤ K`. -/
theorem norm_towerGaugeAverage_le {L N K : ℕ} [NeZero L] [NeZero N]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A} {α : ℝ} (hω : ∀ x, ‖(ω x : A)‖ ≤ α)
    {i : ℕ} (hi : i ≤ K) (y : ι → ZMod (towerSize L N i)) :
    ‖(towerGaugeAverage F U i ω y : A)‖ ≤ α := by
  revert y
  induction hi using Nat.decreasingInduction with
  | self =>
    intro y
    rw [towerGaugeAverage_self, LinearMap.id_apply]
    exact hω y
  | of_succ i hiK ih =>
    intro y
    rw [towerGaugeAverage_apply_of_lt F U hiK]
    change ‖contourAverage F L (fun _ Γ ↦
      unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) y) Γ)
        (towerGaugeAverage F U (i + 1) ω
          (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) y) Γ) : A))‖ ≤ α
    refine norm_contourAverage_le hF fun q _ Γ _ ↦ ?_
    rw [norm_unitaryConj_apply]
    exact ih _

end Bound

/-- **The level recursion of the tower of pair averages, solved geometrically**: with
`B (L² - 1) = 2 C p (q + 2 p)` and `E_n = B (L^{2n} - 1)`, if `2 B L^n ≤ p` then
`p L^n + 2 E_n ≤ 2 p L^n` and `E_n + C (q L^n + p L^n + 2 E_n) (p L^n + 2 E_n) ≤ E_{n+1}`. -/
theorem pairTower_step_arith {L C p q B : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hB0 : 0 ≤ B) (hB : B * (L ^ 2 - 1) = 2 * C * p * (q + 2 * p)) (n : ℕ)
    (hn : 2 * B * L ^ n ≤ p) :
    p * L ^ n + 2 * (B * ((L ^ n) ^ 2 - 1)) ≤ 2 * p * L ^ n ∧
    B * ((L ^ n) ^ 2 - 1) + C * (q * L ^ n + (p * L ^ n + 2 * (B * ((L ^ n) ^ 2 - 1)))) *
        (p * L ^ n + 2 * (B * ((L ^ n) ^ 2 - 1))) ≤ B * ((L ^ (n + 1)) ^ 2 - 1) := by
  have hLn : 1 ≤ L ^ n := one_le_pow₀ hL
  have hLn0 : 0 ≤ L ^ n := by linarith
  have hsq : 1 ≤ (L ^ n) ^ 2 := one_le_pow₀ hLn
  have hX0 : 0 ≤ 2 * (B * ((L ^ n) ^ 2 - 1)) := by
    have := mul_nonneg hB0 (sub_nonneg.2 hsq)
    linarith
  have hX : 2 * (B * ((L ^ n) ^ 2 - 1)) ≤ p * L ^ n := by
    have h1 : 2 * (B * ((L ^ n) ^ 2 - 1)) ≤ 2 * B * L ^ n * L ^ n := by linarith
    have h2 : 2 * B * L ^ n * L ^ n ≤ p * L ^ n := mul_le_mul_of_nonneg_right hn hLn0
    linarith
  have ha0 : 0 ≤ q * L ^ n + 2 * p * L ^ n :=
    add_nonneg (mul_nonneg hq hLn0) (mul_nonneg (mul_nonneg zero_le_two hp) hLn0)
  have hb0 : 0 ≤ p * L ^ n + 2 * (B * ((L ^ n) ^ 2 - 1)) := add_nonneg (mul_nonneg hp hLn0) hX0
  have hmono : C * (q * L ^ n + (p * L ^ n + 2 * (B * ((L ^ n) ^ 2 - 1)))) *
        (p * L ^ n + 2 * (B * ((L ^ n) ^ 2 - 1))) ≤
      C * (q * L ^ n + 2 * p * L ^ n) * (2 * p * L ^ n) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC) (by linarith) hb0
      (mul_nonneg hC ha0)
  have hid : C * (q * L ^ n + 2 * p * L ^ n) * (2 * p * L ^ n) =
      B * ((L ^ (n + 1)) ^ 2 - 1) - B * ((L ^ n) ^ 2 - 1) := by
    linear_combination (-(L ^ n) ^ 2) * hB
  exact ⟨by linarith, by linarith⟩

end LatticeGauge

/-- info:
'LatticeGauge.norm_pathHolonomyDeriv_le_of_pathLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_pathHolonomyDeriv_le_of_pathLinks

/-- info:
'LatticeGauge.exists_towerGaugeAverage_sub_unitaryConj_eq_pathHolonomyDeriv_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerGaugeAverage_sub_unitaryConj_eq_pathHolonomyDeriv_of_cone

/-- info:
'LatticeGauge.norm_contourAverage_unitaryConj_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_contourAverage_unitaryConj_sub_le

/-- info:
'LatticeGauge.exists_exp_neg_I_smul_eq_stepPairGaugeAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_exp_neg_I_smul_eq_stepPairGaugeAverage

/-- info:
'LatticeGauge.exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le_of_succ' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le_of_succ

/-- info:
'LatticeGauge.exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le

/-- info:
'LatticeGauge.norm_towerGaugeAverage_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_towerGaugeAverage_le

/-- info:
'LatticeGauge.pairTower_step_arith' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pairTower_step_arith
