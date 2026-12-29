/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPairAgree

/-!
# The common partition comparison with its zero-flux data constructed

The comparison `exists_constants_matterDefect_matterPartition_le_of_commonPair_agree`
(QED3.tex 31a47c5 thm:term-common-partition l.15103–15149 at the common pair on both tori, under
agreement on flat polymers) takes at each of the two stops a linear isometry onto the
`1`-cochains orthogonal to the closed ones and a list of two directions (the data of the
zero-flux Gaussian domination behind eq:term-partition-free-bound, l.15031). Here they are
CONSTRUCTED: the inclusion of the
cocycle-orthogonal subspace and the directions `[0, 1]`
(`partitionFreeBound_hypotheses_witness`, from
`matterPartition_twistAverage_hypotheses_witness`), with their range and side conditions proved;
the top stop and its side are formed from `1 ≤ k_*(R_top)` below the scale ceiling
(`exists_chargeCeiling_scaleSmallness_of_three_le`, `stopLevel_scales_of_three_le`).

* `exists_constants_matterDefect_matterPartition_le_of_chamberFlowPairAgree`: the comparison
  whose only premise that is not a closed condition or a choice is the agreement of the produced
  activities on flat polymers below the reference stop.

## References

* QED3.tex (31a47c5): l.13403–13431, l.15103–15149.
-/

@[expose] public section

section CommonPairZeroFluxDatum

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- PREMISE BETWEEN NATIVE FLOWS, said first: the agreement premise compares the activities
produced from `P_N(e)` by the NATIVE flows of the two tori (the sides `T_r + 1` and `T_r`); by the
review RV215 (ruling 218) it is expected to have no instance when the reference stop is above level
one; the print's premise is the agreement of the top flow with the flow run at the PROJECTED photon
family (QED3.tex 31a47c5 l.13497–13500: on a smaller torus use the projection of the top system),
so this statement is not a step of the print's proof as it stands.
**thm:term-common-partition with the common pair on both tori, under agreement on flat
polymers, with the zero-flux data constructed** (QED3.tex 31a47c5 l.15103–15149). REDUCTION, NOT
the source statement. PREMISE, named first: the agreement `chamberFlowPairAgree` of the
activities produced from `P_N(e)` on the top and the reference side below the reference stop
(the premise of `exists_constants_matterDefect_matterPartition_le_of_commonPair_agree`: the
outgoing clause of thm:rgcov-step-comparison, l.13186–13188, iterated; not proved on the
carrier). The zero-flux data of that statement are constructed (the inclusion of the
`1`-cochains orthogonal to the closed ones at both stops, the directions `[0, 1]`, by
`partitionFreeBound_hypotheses_witness`), and the top stop `j₂ = k_*(R_top) - 1` and its side
are formed (`1 ≤ k_*(R_top)` by `stopLevel_scales_of_three_le` below the scale ceiling of
`exists_chargeCeiling_scaleSmallness_of_three_le`, taken into the minimum). The reference stop
`j₁` and its side `N₁` stay binders because the conclusion is stated on their torus. WEAKER THAN
THE PRINT, said first: the agreement is a hypothesis; the items of the comparison stand. -/
theorem exists_constants_matterDefect_matterPartition_le_of_chamberFlowPairAgree {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ (N : ℕ) (e : ℝ), 0 < e →
      3 ≤ N + (Int.log L mbar⁻¹).toNat →
      ∀ (vK : ℝ) (Tr K : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      Real.exp (-vK) ≤ ē →
      (∀ i, i + 1 < stopLevel L m 2 Tr K vK →
        chamberFlowPairAgree L m (Tr + 1) Tr K vK ε α κd (i + 1)
          (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
            (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1 (i + 1)).2
          (chamberFlowPairProduced ρ L m Tr K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
            (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1 (i + 1)).2) →
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
      ∀ {N₁ : ℕ} [NeZero N₁], N₁ = L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) →
      |matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, H⟩ :=
    exists_constants_matterDefect_matterPartition_le_of_commonPair_agree.{0} hρ hρ1 hα0 hα1
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL2 : 2 ≤ L := le_trans (by norm_num) hL8
  obtain ⟨ēs, hēs, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε (r := 2) le_rfl
    (le_refl (0 : ℝ)) one_pos
  refine (H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm ↦ ?_
  obtain ⟨ē, hē, A⟩ := hm
  refine ⟨min ē ēs, lt_min hē hēs, ?_⟩
  intro mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK hceil hagree j₁ hj₁ N₁ _ hN₁
  have hq : 0 < e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _)))
  have hexp : Real.exp (-vK) = e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hc : e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ēs := by
    rw [← hexp]
    exact hceil.trans (min_le_right _ _)
  obtain ⟨-, hvK15, hscale, h31, -, -, -⟩ := hsc m (Int.log L mbar⁻¹).toNat N e he hc hN3 vK
    (Tr + 1) K (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK (Or.inl hTr) hK rfl
  have hK3 : 3 ≤ K := by
    rw [hK]
    exact hN3
  have R₂ := stopLevel_scales_of_three_le (T := Tr + 1) hL1
    (le_trans (by norm_num : (1 : ℝ) ≤ 15) hvK15) hscale h31 (Or.inl hTr) hK3 hmbar
  have hj₂ : stopLevel L m 2 (Tr + 1) K vK - 1 + 1 = stopLevel L m 2 (Tr + 1) K vK :=
    Nat.sub_add_cancel R₂.2.2.1
  have h2 : ∀ (j N' : ℕ), N' ≠ 0 → 2 ≤ towerSize L N' (j + 1) := by
    intro j N' hN'
    have h3 : L ≤ L ^ (j + 1) :=
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [towerSize_eq]
    calc 2 ≤ L ^ (j + 1) := le_trans hL2 h3
      _ = L ^ (j + 1) * 1 := (mul_one _).symm
      _ ≤ L ^ (j + 1) * N' := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 hN')
  obtain ⟨⟨V₁, hV₁⟩, -, -, -, -, -, -, -, hl, hk, hside₁⟩ :=
    partitionFreeBound_hypotheses_witness (L := L) (j₁ + 1) N₁ (h2 j₁ N₁ (NeZero.ne N₁))
  obtain ⟨⟨V₂, hV₂⟩, -, -, -, -, -, -, -, -, -, hside₂⟩ :=
    partitionFreeBound_hypotheses_witness (L := L) (stopLevel L m 2 (Tr + 1) K vK - 1 + 1)
      (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (stopLevel L m 2 (Tr + 1) K vK - 1 + 1)))
      (h2 _ _ (NeZero.ne _))
  exact A mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK (hceil.trans (min_le_left _ _)) hagree
    j₁ hj₁ hN₁ (stopLevel L m 2 (Tr + 1) K vK - 1) hj₂ rfl V₁.subtypeₗᵢ V₂.subtypeₗᵢ hV₁ hV₂ hl
    hk hside₁ hside₂

end AbelianGauge

end CommonPairZeroFluxDatum
