/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondSmall
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRowFlat

/-!
# The rows of the straightened average against the flat ones at a small field

`eventuallyChosenAt_exists_rowDerivative_sub_flat_of_small`: at a special unitary field whose
plaquettes are within `2 ε L^{-2j}` of `1` and links within `d L^j 2 ε L^{-2j}`, the straightened
iterate from the level `K` to the level `K - j` is defined near `0` and the kernel of
`𝐐(W_{j-1}) ⋯ 𝐐(W_0) - 𝐒^j` has column norm at most `L^{-3j} (e^{C ε} - 1)` (T. Bałaban,
CMP 99 (1985), 389, (3.78)–(3.81), with the averaged contour variables of CMP 109 (1987), 249,
(0.10)–(0.12)).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- **The rows of the straightened average against the flat ones at a small field**: far enough
along the order of choice, for `L ≥ 2` there are `ε₁ > 0` and `C ≥ 0` such that on every torus
with `N ≥ 2`, for `j ≤ K` and `0 ≤ ε ≤ ε₁`, if every plaquette of the special unitary field `W` is
within `2 ε L^{-2j}` of `1` and every link within `d L^j 2 ε L^{-2j}`, the straightened iterate from
the level `K` to the level `K - j` is defined at every link for all forms near `0`, and the kernel
of its linearization minus the flat one has column norm at most `L^{-3j} (e^{C ε} - 1)`. -/
theorem eventuallyChosenAt_exists_rowDerivative_sub_flat_of_small (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ Cε : ℝ, 0 < ε₁ ∧ 0 ≤ Cε ∧ ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (W : LevelField (Fin 4) (Fin n) L N K) (j : ℕ), j ≤ K → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ 2 * ε / (L : ℝ) ^ (2 * j)) →
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((W l : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
          Fintype.card (Fin 4) * (L : ℝ) ^ j * (2 * ε / (L : ℝ) ^ (2 * j))) →
      (∀ᶠ a in 𝓝 (0 : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N (K - j + (K - (K - j)))))),
        ∀ c, straightenedIterateDefined L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)) a c) ∧
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)) -
          straightenedLinearization L N (K - j) (K - (K - j)) 1).restrictScalars ℝ)) : ℝ) ≤
        ((L : ℝ) ^ j)⁻¹ ^ 3 * (Real.exp (Cε * ε) - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine (((eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_plaquette n).and
    (eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base n)).and
      Hpos).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨c₀, c₁, hc₀, hc₁, H⟩ := @h.1.1 hinst hL
  have hεv : 0 < εᵥ := h.2
  obtain ⟨r, hr, hstep⟩ := exists_pos_straighteningStepDefined (ι := Fin 4) (n := Fin n) L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hrst : 0 < straighteningRadius (Fintype.card (Fin 4)) L := straighteningRadius_pos _ L
  have hK0 : 0 ≤ straighteningKernelConstant (Fintype.card (Fin 4)) L := by
    unfold straighteningKernelConstant
    positivity
  have hΘ0 : (0 : ℝ) ≤ Fintype.card (Fin 4) + c₁ := add_nonneg (Nat.cast_nonneg _) hc₁
  have hκ0 : 0 ≤ (L : ℝ) ^ 3 * straighteningKernelConstant (Fintype.card (Fin 4)) L :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hK0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * c₀ + 4 * ((Fintype.card (Fin 4) : ℝ) + c₁) *
      (r⁻¹ + (Fintype.card (Fin n) : ℝ) + 1 +
        2 * (straighteningRadius (Fintype.card (Fin 4)) L)⁻¹ +
        (L : ℝ) ^ 3 * straighteningKernelConstant (Fintype.card (Fin 4)) L) + 2 * εᵥ⁻¹ + 1 :=
    ⟨_, rfl⟩
  have hs0 : 0 ≤ r⁻¹ + (Fintype.card (Fin n) : ℝ) + 1 +
      2 * (straighteningRadius (Fintype.card (Fin 4)) L)⁻¹ +
      (L : ℝ) ^ 3 * straighteningKernelConstant (Fintype.card (Fin 4)) L := by
    have h1 := inv_nonneg.2 hr.le
    have h2 := inv_nonneg.2 hrst.le
    have h3 : (0 : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := Nat.cast_nonneg _
    linarith
  have hB0 : 0 < B := by
    rw [hB]
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hΘ0) hs0
    have h2 := inv_nonneg.2 hεv.le
    linarith
  refine ⟨B⁻¹, 4 * (L : ℝ) ^ 3 * straighteningKernelConstant (Fintype.card (Fin 4)) L *
    ((Fintype.card (Fin 4) : ℝ) + c₁), inv_pos.2 hB0,
    mul_nonneg (mul_nonneg (by positivity) hK0) hΘ0, ?_⟩
  intro N K _ hN W j hj ε hε0 hε hp hl
  have hεB : ε * B ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hε hB0.le
    rwa [inv_mul_cancel₀ hB0.ne'] at this
  rw [hB] at hεB
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := rowDerivative_regime hc₀ hΘ0 hr (Nat.cast_nonneg _)
    hrst hκ0 hεv hε0 hεB
  -- the levels of the extended tower
  have hLN : 3 ≤ L * N := by nlinarith
  have hpow : (0 : ℝ) < (L : ℝ) ^ (2 * j) := pow_pos hL0 _
  have ha0 : 0 ≤ 2 * ε / (L : ℝ) ^ (2 * j) := div_nonneg (by linarith) hpow.le
  have hLa : (L : ℝ) ^ (2 * j) * (2 * ε / (L : ℝ) ^ (2 * j)) = 2 * ε :=
    mul_div_cancel₀ _ hpow.ne'
  have hTb := H N K hLN W j hj _ ha0 (by rw [hLa]; exact g1) hp hl
  obtain ⟨hδle, hδsum⟩ := levelBound_le_and_sum_le hL hj (d := (Fintype.card (Fin 4) : ℝ))
    (Nat.cast_nonneg _) hc₁ (by linarith : (0 : ℝ) ≤ 2 * ε)
  -- the extended tower is the complex tower
  have hid := @h.1.2 hinst hL N K (K - j) _ hN W (fun p ↦ (hp p).trans (by
    rw [Nat.sub_sub_self hj]
    exact div_le_div_of_nonneg_right g7 hpow.le))
  -- the backgrounds
  have hWs : ∀ t < K - j + (K - (K - j)),
      (fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) =
      complexBlockAverage L (towerSize L N t) (fun b ↦ finestComplexAverage L N K (t + 1)
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) :=
    fun t ht ↦ finestComplexAverage_succ (by omega) _
  have hWt : ∀ t, K - j < t → t ≤ K →
      (fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) =
      Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
        finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L) N K W t :=
    fun t ht htK ↦ (hid t ht.le htK).symm
  -- logarithms of the backgrounds
  have hX : ∀ t, ∃ Z : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N t)), K - j < t → t ≤ K →
      (fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) =
        expField (fun l ↦ (Z l : Matrix (Fin n) (Fin n) ℂ)) ∧
      ‖Z‖ ≤ 2 * ((L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
        (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
          (2 * ε / (L : ℝ) ^ (2 * j)))) := by
    intro t
    by_cases ht : K - j < t ∧ t ≤ K
    · obtain ⟨h0, h1⟩ := hδle t ht.1 ht.2
      have hη : (L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
          (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
            (2 * ε / (L : ℝ) ^ (2 * j))) ≤ ((Fintype.card (Fin 4) : ℝ) + c₁) * (2 * ε) := h1
      obtain ⟨Z, hZ1, hZ2⟩ := exists_form_eq_expField_of_norm_sub_one_le (Y := Fin 4 → ZMod
        (towerSize L N t)) (V := finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L) N K W t)
        (hη.trans g3) ((mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)).trans g4)
        (fun l ↦ hTb t ht.1 ht.2 l)
      refine ⟨Z, fun _ _ ↦ ⟨(hWt t ht.1 ht.2).trans hZ1, ?_⟩⟩
      exact (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two h0)).2 hZ2
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ ht⟩
  choose X hXf using hX
  -- the domain near `0`
  have hkey : ∀ g : Matrix.specialUnitaryGroup (Fin n) ℂ,
      ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r →
      ‖((Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g) :
          (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r ∧
        ‖(↑(Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g))⁻¹ :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r := fun g hg ↦ by
    refine ⟨hg, ?_⟩
    rw [← map_inv Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g),
      Unitary.val_toUnits_apply, CStarRing.norm_coe_unitary_inv_sub_one]
    exact hg
  have hWr : ∀ t, K - j < t → t ≤ K - j + (K - (K - j)) →
      ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N t)) (Fin 4),
      ‖((fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) l :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r ∧
      ‖(↑((fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) l)⁻¹ :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r := by
    intro t ht htK l
    have e := congrFun (hWt t ht (by omega)) l
    simp only [Function.comp_apply] at e
    beta_reduce
    rw [e]
    exact hkey _ (((hTb t ht (by omega) l).trans (hδle t ht (by omega)).2).trans g2)
  have hdef := eventually_straightenedIterateDefined_of_sequence hr hstep
    (fun t b ↦ finestComplexAverage L N K t
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) hWs
    (m := K - j) hWr (K - (K - j)) le_rfl
  have hWK := finestComplexAverage_eq_cast (L := L) (N := N)
    (show K - j + (K - (K - j)) = K by omega)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)
  refine ⟨by rw [← hWK]; exact hdef, ?_⟩
  have hρ : (L : ℝ) * ((L : ℝ) ^ Fintype.card (Fin 4))⁻¹ = ((L : ℝ) ^ 3)⁻¹ := by
    rw [Fintype.card_fin]
    field_simp
  have hρ0 : 0 < (L : ℝ) * ((L : ℝ) ^ Fintype.card (Fin 4))⁻¹ := by positivity
  have hcol := weightedColNorm_straightenedLinearization_sub_one_le (K := K - j + (K - (K - j)))
    (m := K - j) (fun t b ↦ finestComplexAverage L N K t
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) hWs X
    (β := fun t ↦ 2 * ((L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
        (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
          (2 * ε / (L : ℝ) ^ (2 * j)))))
    (fun t ht htK ↦ ((hXf t) ht (by omega)).1)
    (fun t ht htK ↦ ⟨((hXf t) ht (by omega)).2,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hδle t ht (by omega)).2 zero_le_two) g5⟩)
    (K - (K - j)) le_rfl
  rw [hWK] at hcol
  refine hcol.trans ?_
  have hexp := prod_add_sub_pow_le_pow_mul_exp_sub_one hρ0
    (s := Ioc (K - j) (K - j + (K - (K - j))))
    (κ := fun t ↦ straighteningKernelConstant (Fintype.card (Fin 4)) L *
      (2 * ((L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
        (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
          (2 * ε / (L : ℝ) ^ (2 * j))))))
    (fun t ht ↦ mul_nonneg hK0 (mul_nonneg zero_le_two
      (hδle t (mem_Ioc.1 ht).1 (by have := (mem_Ioc.1 ht).2; omega)).1))
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hexp
  refine hexp.trans ?_
  have hIoc : Ioc (K - j) (K - j + (K - (K - j))) = Ioc (K - j) K := by
    congr 1
    omega
  rw [hIoc, Nat.sub_sub_self hj, ← mul_sum, ← mul_sum]
  rw [hρ, inv_inv, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 3 j]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1) (by positivity)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hδsum (zero_le_two (α := ℝ))) hK0)
    (pow_nonneg (Nat.cast_nonneg L) 3)
  refine hm.trans (le_of_eq ?_)
  ring

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_rowDerivative_sub_flat_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_exists_rowDerivative_sub_flat_of_small
