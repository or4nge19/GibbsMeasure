/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPairZeroFluxDatum
public import GibbsMeasure.Model.AbelianGauge.ReferenceTransferPrinted

/-!
# The matter comparison at the reference tori of the transfer

The owed leaf of lgt (`Challenge/AbelianGauge/ChamberLimitInputs.lean` at lgt `a950833b`,
`exists_commonPair_referenceWick_le`, l.500–537) bounds the transferred Wick data
`u_m = referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L w ρ (m̄η + m₀ N e) (e√η) η e c_m …` of
QED3.tex 31a47c5 prop:transfer-UV-inputs (l.19860–19887); the carrier reduces them to the
matter comparison `hmat` of `referenceWickBound_le_transferCU`
(`matterDefect L (matterPartition n (e√η) pauli w ρ (μ + ρ/2 Σw)) (matterPartition (L n) …) ≤
C_mat` at `n = L ℓ L^N`, `η = L^{-N}`, `μ = m̄η + m₀ N e`, with `C_U` formed from `C_mat` after
the probe and before the charge, so `C_mat` may not depend on `e` or `N`). This file states that
comparison as a consequence of the common partition comparison.

* `matterDefect_matterPartition_congr`: the matter defect of a torus and its `L`-fold depends on
  the side only through its value;
* `exists_spacing_matterDefect_matterPartition_le_of_chamberFlowPairAgree`: at every charge
  below one ceiling there is an odd spacing `ℓ` with `L ℓ = L^{T_r} h` (the print's `ℓ = R^*/L`)
  and the leaf's spacing clause, such that for every cutoff `N` with `N + log_L h ≥ 3`, under the
  agreement of the produced activities on flat polymers below the reference stop, `hmat` holds at
  `n = L ℓ L^N`, the mass `m̄η + m_{0,N}(e)` of the common pair, the charge `e√η` and
  `C_mat = (L³ + 1)(C(-log(1 - e^{-κ/L})) + 1)`, a constant of `ρ`, `α` and `L` alone;
* an example: that bound is accepted as the premise `hmat` of `referenceWickBound_le_transferCU`.

## References

* QED3.tex (31a47c5): l.13749–13793, l.15103–15149, l.19860–19931, l.20854–21283.
-/

@[expose] public section

section MatterTransferFit

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The matter defect depends on the side only through its value**: for `n = n'` (each with
its `NeZero` instance) the defects `L³ log z_n - log z_{Ln}` and `L³ log z_{n'} - log z_{Ln'}`
are equal. -/
theorem matterDefect_matterPartition_congr {s : Type*} [Fintype s] [DecidableEq s] (L : ℕ)
    [NeZero L] {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (q : ℝ) (σ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) :
    matterDefect L (matterPartition n q σ w ρ M) (matterPartition (L * n) q σ w ρ M) =
      matterDefect L (matterPartition n' q σ w ρ M) (matterPartition (L * n') q σ w ρ M) := by
  subst h
  rfl

/-- PREMISE BETWEEN NATIVE FLOWS, said first: the agreement premise compares the activities
produced from `P_N(e)` by the NATIVE flows of the two tori (the sides `T_r + 1` and `T_r`); by the
review RV215 (ruling 218) it is expected to have no instance when the reference stop is above level
one; the print's premise is the agreement of the top flow with the flow run at the PROJECTED photon
family (QED3.tex 31a47c5 l.13497–13500: on a smaller torus use the projection of the top system),
so this statement is not a step of the print's proof as it stands.
**The matter comparison at the reference tori of the transfer** (the premise `hmat` of
`referenceWickBound_le_transferCU` at the data of lgt's leaf `exists_commonPair_referenceWick_le`;
QED3.tex 31a47c5 thm:term-common-partition l.15103–15149 with the common pair,
prop:transfer-UV-inputs l.19860–19887). REDUCTION, NOT the source statement. PREMISE, named first:
the agreement `chamberFlowPairAgree` of the activities produced from `P_N(e)` on the top and the
reference side below the reference stop (the outgoing clause of thm:rgcov-step-comparison,
l.13186–13188, iterated; not proved on the carrier), as in
`exists_constants_matterDefect_matterPartition_le_of_chamberFlowPairAgree`. Below one ceiling on
`e√h` (chosen eventually in `m`, after `L`, `κ_d`, `ε`), at `v_K = -log(e√h)` and `T_r+1 = m+i_0`:
an odd spacing `ℓ` with `Lℓ = L^{T_r+log_L h}` (the physical side `R^*` of the reference torus, `ℓ =
R^*/L`), depending on `e` and not on `N`, with `8hL^T = RLℓ`, `R ≥ L`, for `T > T_r` (the leaf's
spacing clause), such that for every cutoff `N` with `K = N+log_L h ≥ 3` the matter defect of the
torus of side `n = LℓL^N` (the reference torus `L^{T_r+K}` at its stop,
`towerSize_stopLevel_reference_top`) and of `L n` at the charge `e√η`, `η = L^{-N}`, the weights
`(6, 6√2, 6√2, 6)` and the mass `m̄η + m_{0,N}(e)` of the common pair is at most
`(L³+1)(C(-log(1-e^{-κ/L}))+1)`: the constants `κ`, `C` depend on `ρ` and `α` only, so `C_mat` does
not depend on `e`, `N`, `m̄`, the probe or the volume. WEAKER THAN THE PRINT, said first: the
agreement is a hypothesis; the items of the comparison stand. -/
theorem exists_spacing_matterDefect_matterPartition_le_of_chamberFlowPairAgree {ρ : ℝ}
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
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∃ (ℓ : ℕ) (_ : NeZero ℓ), Odd ℓ ∧ L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) ∧
        (∀ T, Tr < T → ∃ R : ℕ, L ≤ R ∧
          8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T = R * L * ℓ) ∧
        ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
        (∀ i, i + 1 < stopLevel L m 2 Tr K vK →
          chamberFlowPairAgree L m (Tr + 1) Tr K vK ε α κd (i + 1)
            (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1 (i + 1)).2
            (chamberFlowPairProduced ρ L m Tr K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1 (i + 1)).2) →
        matterDefect L (matterPartition (L * (ℓ * L ^ N)) (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * (L * (ℓ * L ^ N))) (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, H⟩ :=
    exists_constants_matterDefect_matterPartition_le_of_chamberFlowPairAgree hρ hρ1 hα0 hα1
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  obtain ⟨ēs, hēs, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε (r := 2) le_rfl
    (le_refl (0 : ℝ)) one_pos
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and (eventually_ge_atTop 2)).mono
    fun m hm ↦ ?_
  obtain ⟨⟨ē, hē, A⟩, hm2⟩ := hm
  refine ⟨min ē ēs, lt_min hē hēs, ?_⟩
  intro mbar hmbar hmbar1 e he hce vK Tr hvK hTr
  have hTr1 : 1 ≤ Tr := by omega
  have hℓ : L * L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1) =
      L ^ (Tr + (Int.log L mbar⁻¹).toNat) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1), inferInstance, hL.pow, hℓ, ?_, ?_⟩
  · intro T hT
    refine ⟨8 * L ^ (T - Tr), ?_, ?_⟩
    · calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (T - Tr) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 8 * L ^ (T - Tr) := Nat.le_mul_of_pos_left _ (by norm_num)
    · calc 8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T =
            8 * L ^ (T - Tr) * L ^ (Tr + (Int.log L mbar⁻¹).toNat) := by
            rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add,
              show T - Tr + (Tr + (Int.log L mbar⁻¹).toNat) =
                (Int.log L mbar⁻¹).toNat + T by omega]
        _ = 8 * L ^ (T - Tr) * L * L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1) := by
            rw [mul_assoc _ L, hℓ]
  · intro N K hKN hK3 hagree
    have hq : 0 < e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) :=
      mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _)))
    have hexp : Real.exp (-vK) = e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) := by
      rw [hvK, neg_neg, Real.exp_log hq]
    have hN3 : 3 ≤ N + (Int.log L mbar⁻¹).toNat := by
      rw [← hKN]
      exact hK3
    obtain ⟨-, hvK15, hscale, h31, -, -, -⟩ := hsc m (Int.log L mbar⁻¹).toNat N e he
      (hce.trans (min_le_right _ _)) hN3 vK Tr K
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK (Or.inr hTr) hKN rfl
    have hvK1 : (1 : ℝ) ≤ vK := le_trans (by norm_num : (1 : ℝ) ≤ 15) hvK15
    have R₁ := stopLevel_scales_of_three_le (T := Tr) hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
    have R₂ := stopLevel_scales_of_three_le (T := Tr + 1) hL1 hvK1 hscale h31 (Or.inl hTr) hK3
      hmbar
    have hj₁ : stopLevel L m 2 Tr K vK - 1 + 1 = stopLevel L m 2 Tr K vK :=
      Nat.sub_add_cancel R₁.2.2.1
    have hj₂ : stopLevel L m 2 (Tr + 1) K vK - 1 + 1 = stopLevel L m 2 (Tr + 1) K vK :=
      Nat.sub_add_cancel R₂.2.2.1
    have TW := towerSize_stopLevel_reference_top hL1 hvK1 hscale h31 hTr hK3 hj₁ hj₂
    have hr : L * (L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1) * L ^ N) = L ^ (Tr + K) := by
      rw [← mul_assoc, hℓ, ← pow_add, hKN]
      congr 1
      omega
    have htw : towerSize L (L * (L ^ m * chamberFlowSide L m Tr K
        (stopLevel L m 2 Tr K vK - 1 + 1))) (stopLevel L m 2 Tr K vK - 1 + 1) =
          L * (L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1) * L ^ N) := by
      rw [hr]
      exact_mod_cast TW.2
    exact (matterDefect_matterPartition_congr L htw _ _ _ _ _).symm.trans_le
      (A mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hKN
        (by rw [hexp]; exact hce.trans (min_le_left _ _)) hagree
        (stopLevel L m 2 Tr K vK - 1) hj₁ rfl).2

/-- **The fit** (lgt `Challenge/AbelianGauge/ChamberLimitInputs.lean` at `a950833b`,
`exists_commonPair_referenceWick_le`: `u_m = referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L w ρ
(m̄η + m₀ N e) (e√η) η e c_m …`): a bound of the form of the conclusion of
`exists_spacing_matterDefect_matterPartition_le_of_chamberFlowPairAgree`, at a mass shift `m₀`, is
the premise `hmat` of `referenceWickBound_le_transferCU` at `n = L ℓ L^N`, `η = L^{-N}`,
`μ = m̄η + m₀`, the charge `e√η` and the weights `(6, 6√2, 6√2, 6)`. -/
example {L ℓ N : ℕ} [NeZero L] [NeZero ℓ] {ρ mbar m₀ e s ε Cmat Cref sβ J Cfr c₂ c₄ b : ℝ}
    (hmat : matterDefect L (matterPartition (L * (ℓ * L ^ N)) (e * √((L : ℝ) ^ (-(N : ℤ))))
        pauli (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
        ((mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀) +
          ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
      (matterPartition (L * (L * (ℓ * L ^ N))) (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
        ((mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀) +
          ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)) ≤
      Cmat) :=
  referenceWickBound_le_transferCU (L := L) (n := L * (ℓ * L ^ N))
    (w := ![6, 6 * √2, 6 * √2, 6]) (ρ := ρ) (μ := mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀) (e := e)
    (η := (L : ℝ) ^ (-(N : ℤ))) (s := s) (ε := ε) (Cmat := Cmat) (Cref := Cref) (sβ := sβ)
    (J := J) (Cfr := Cfr) (c₂ := c₂) (c₄ := c₄) (b := b) (hmat := hmat)

end AbelianGauge

end MatterTransferFit
