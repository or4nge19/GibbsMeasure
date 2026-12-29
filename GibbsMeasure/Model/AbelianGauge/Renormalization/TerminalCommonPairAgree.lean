/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPairDatum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairReferenceAgree

/-!
# The common partition comparison under agreement on flat polymers

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15149) with the common pair `P_N(e)` on the
reference torus `R^*` and the top torus `R_top`, at the print's choice `r = 2`, `p₀ = 9`
(prop:ordered-constants, l.20922–20923). The comparison
`exists_constants_matterDefect_matterPartition_le_of_commonPair_stopConditions` keeps as its
premise (i) the scalar clauses of thm:rgfl-common-pair at `R = R^*` (l.13749–13760); here they
are DERIVED from the reference statement on the agreement relation
(`eventually_exists_chargeCeiling_chamberTunedPair_reference_of_agree`, proof of
thm:rgfl-common-pair l.13773–13793).

* `exists_constants_matterDefect_matterPartition_le_of_commonPair_agree`: the comparison with
  premise (i) replaced by the premise of the reference statement, the agreement on flat polymers
  of the activities produced from `P_N(e)` on the two tori below the reference stop. That
  agreement is the activity half of the print's induction (l.13779–13786: the outgoing clause of
  thm:rgcov-step-comparison, l.13186–13188, iterated) and is NOT proved on the carrier.

## References

* QED3.tex (31a47c5): l.13179–13194, l.13749–13793, l.15103–15149, l.20854–20946.
-/

@[expose] public section

universe u

section CommonPairAgree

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
polymers** (QED3.tex 31a47c5 l.15103–15149; the reference scalars by the proof of
thm:rgfl-common-pair, l.13773–13793). REDUCTION, NOT the source statement. PREMISE, named first:
the agreement `chamberFlowPairAgree` (`AgreeOnFlat` at the margin `14(2L + 1)` on the cubes of
side `L^{i+1} L^m`) of the activities produced from `P_N(e)` on the top side `T_r + 1` and on the
reference side `T_r` at every level `1 ≤ i + 1 < k_*(R^*)`. It is the activity half of the
print's inductive hypothesis (l.13779–13781: "their activity and scalar families on flat
polymers" agree), which the print closes by the clause "their outgoing activities agree on flat
polymers" of thm:rgcov-step-comparison (l.13186–13188); that clause is not proved on the
carrier. The other premises are those of
`exists_constants_matterDefect_matterPartition_le_of_commonPair_stopConditions` except its
premise (i), which is DERIVED here by
`eventually_exists_chargeCeiling_chamberTunedPair_reference_of_agree` at `n = m`, `r = 2`,
`p₀ = 9`, `e₁ = e√h` (`= exp(-v_K)`) and `e_j = exp(-v̂_{K-j})`; the two eventual statements in
`m` are combined and the ceiling is the minimum of the two ceilings and `1/3`. Kept: the
zero-flux data (`f_i`, `dl`) and the choice conditions on `L`, `κ_d`, `ε`, `α`.
WEAKER THAN THE PRINT, said first: the agreement is a hypothesis; the items of the comparison
stand (`r = 2`, `p₀ = 9`, `p = 19` fixed; existential constants; the ceiling on `e√h` chosen
eventually in `m`). -/
theorem exists_constants_matterDefect_matterPartition_le_of_commonPair_agree {ρ : ℝ}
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
      ∀ j₂ : ℕ, j₂ + 1 = stopLevel L m 2 (Tr + 1) K vK →
      ∀ {N₂ : ℕ} [NeZero N₂], N₂ = L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) →
      ∀ {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
        [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
        [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
        (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ (j₁ + 1)) i)) (Fin 3) 1))
        (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ (j₂ + 1)) i)) (Fin 3) 1))
        {dl : List (Fin 3)},
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁
            (j₁ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂
            (j₂ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ (j₁ + 1)) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ (j₂ + 1)) →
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
    exists_constants_matterDefect_matterPartition_le_of_commonPair_stopConditions.{u} hρ hρ1 hα0
      hα1
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (eventually_exists_chargeCeiling_chamberTunedPair_reference_of_agree hρ hρ1.le L hL hLfl hα0
      hα1 bE hbE κd hκd1 hκd2 ε hε hεbar hα ((9 : ℕ) : ℝ) (by norm_num) 2 le_rfl)).mono
    fun m hm ↦ ?_
  obtain ⟨⟨ē, hē, A⟩, ē', hē', B⟩ := hm
  refine ⟨min ē (min ē' (1 / 3)), lt_min hē (lt_min hē' (by norm_num)), ?_⟩
  intro mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK hceil hagree
  have hq : 0 < e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _)))
  have hexp : Real.exp (-vK) = e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hc : e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ min ē (min ē' (1 / 3)) := by
    rw [← hexp]
    exact hceil
  exact A mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK (hceil.trans (min_le_left _ _))
    (B _ hq (hc.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hc.trans ((min_le_right _ _).trans (min_le_right _ _))) mbar hmbar hmbar1 N e he le_rfl
      hN3 vK Tr K (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK hTr hK rfl hagree)

end AbelianGauge

end CommonPairAgree
