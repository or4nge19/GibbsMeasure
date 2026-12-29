/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairReference
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatAgreement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges

/-!
# The tuned pair on the reference torus under agreement on flat polymers

QED3.tex 31a47c5 thm:rgfl-common-pair (l.13749–13770) and its proof (l.13773–13793), with the
inductive hypothesis in the print's form: the activities of the two trajectories agree on flat
polymers (l.13779–13781, the relation of l.13090–13093), not only their local coefficients.

* `lt_mul_chamberFlowSide`: below the stop the level side satisfies `ℓ_j ≥ M r_j > (31 L + 16) M`
  (l.13503–13505, eq:rgfl-scale-ranges l.13413), i.e. `31 L + 16 < L K'_j`; in particular
  `L + 1 + 14 (2 L + 1) < L K'_j`, the side condition of
  `chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq`.
* `chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference_of_agree` (a
  REDUCTION) and `eventually_exists_chargeCeiling_chamberTunedPair_reference_of_agree` (a REDUCTION,
  in the frame of `eventually_exists_chargeCeiling_chamberTunedPair_controlled`): the two
  statements of `TunedPairReference.lean` with the agreement of the produced activities on flat
  polymers (`chamberFlowPairAgree`) as the premise in place of the equality of their local
  coefficients; the coefficient equalities are derived from it below the reference stop.

The agreement of the produced activities (the outgoing clause of thm:rgcov-step-comparison along
the trajectories) is the premise of both reductions and is not proved on the carrier.

## References

* QED3.tex (31a47c5): the side family (l.13380–13392), prop:rgfl-scales (l.13403–13431), the scale
  ranges (l.13495–13505), thm:rgfl-common-pair and its proof (l.13749–13804).
-/

@[expose] public section

open Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace SimpleGraph Filter
  Topology

namespace AbelianGauge

open Extraction Polymer ExteriorAlgebra

/-- **`ℓ_j > (31 L + 16) M` below the stop** (QED3.tex 31a47c5 l.13503–13505, "`ℓ_{j+1}(R) ≥
M r_{j+1} > (31L+16)M`", with eq:rgfl-scale-ranges l.13413): for odd `L ≥ 13`, `v_K > 0` with the
scale condition and `v_K^r > 31 L + 16`, at a level `j` whose depth `K - j` is at least the stop
depth, `31 L + 16 < L K'_j` (`ℓ_j = L^{T+(K-j)} = L M K'_j ≥ M r_j`, `r_j > 31 L + 16`). -/
theorem lt_mul_chamberFlowSide {L m r T K : ℕ} {vK : ℝ} (hL : 13 ≤ L) (hLo : Odd L)
    (hvK : 0 < vK) (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0) {j : ℕ}
    (hj : stopDepth L m r T vK ≤ K - j) :
    31 * L + 16 < L * chamberFlowSide L m T K j := by
  have hL1 : 1 < L := by omega
  have hU := (unitSide_eq_chamberFlowSide hL hLo hvK hscale h31 hT hj).1
  have hP : L ^ m * L ^ depthSizeExp L r vK (K - j) ≤
      L ^ m * (L * chamberFlowSide L m T K j) :=
    calc L ^ m * L ^ depthSizeExp L r vK (K - j) ≤ L ^ (T + (K - j)) :=
          pow_mul_pow_depthSizeExp_le hL1 hvK hscale hT hj
      _ = L ^ m * (L * chamberFlowSide L m T K j) := by rw [hU]; ring
  have hle := Nat.le_of_mul_le_mul_left hP (pow_pos (by omega) m)
  have hR : (31 * L + 16 : ℝ) < (L : ℝ) ^ depthSizeExp L r vK (K - j) :=
    lt_pow_depthSizeExp hL1 hvK.le h31 (K - j)
  have hR' : 31 * L + 16 < L ^ depthSizeExp L r vK (K - j) := by exact_mod_cast hR
  omega

/-- NATIVE FLOWS, said first (RV215, ruling 218): the premise `hagree` is an agreement between the
NATIVE flows of the top and the reference torus; by the review RV215 it is expected to have
no instance when the reference stop `k_*(R^*)` is above level one (it is vacuous at level
one), not proved empty. The print's premise is the agreement of the top flow with the reference
flow run at the PROJECTED photon family (QED3.tex 31a47c5 l.13497–13500): as it stands this
statement is not a step of the print's proof.
REDUCTION, NOT the source statement. PREMISE, named first: `hagree`, at every level
`1 ≤ i < k_*(R^*)` the produced activities on the top side `T_r + 1` and on the reference side
`T_r` agree on flat polymers (`chamberFlowPairAgree`; along the trajectories this is the outgoing
clause of thm:rgcov-step-comparison, QED3.tex 31a47c5 l.13186–13190, not proved on the carrier).
The hypotheses on `L`, `v_K` and the sides are closed conditions (eq:rgfl-scale-smallness,
l.13358–13380).
**On the reference torus the produced scalars agree with the top torus up to the reference stop,
under agreement on flat polymers** (QED3.tex 31a47c5, proof of thm:rgfl-common-pair
l.13775–13789): the statement of
`chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference` with its premise in
the print's form; the equality of the local mass and vacuum coefficients below the reference stop
is `chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq`, its side conditions from
`lt_mul_chamberFlowSide` on both sides. -/
theorem chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference_of_agree (ρ : ℝ)
    (L : ℕ) [NeZero L] (hL13 : 13 ≤ L) (hL : Odd L) (m r Tr K : ℕ) (vK ε α κ : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (min εin : ℝ) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hTr : Tr + 1 = m + depthSizeExp L r vK 0)
    (hK : stopDepth L m r Tr vK < K)
    (hagree : ∀ i, i + 1 < stopLevel L m r Tr K vK →
      chamberFlowPairAgree L m (Tr + 1) Tr K vK ε α κ (i + 1)
        (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κ bE mbar p0 min (i + 1)).2
        (chamberFlowPairProduced ρ L m Tr K vK ε α κ bE mbar p0 min (i + 1)).2) :
    stopLevel L m r Tr K vK ≤ stopLevel L m r (Tr + 1) K vK ∧
      ∀ j ≤ stopLevel L m r Tr K vK,
        (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κ bE mbar p0 min j).1 =
          (chamberFlowPairProduced ρ L m Tr K vK ε α κ bE mbar p0 min j).1 ∧
        chamberFlowPairVacuum ρ L m (Tr + 1) K vK ε α κ bE mbar p0 min εin j =
          chamberFlowPairVacuum ρ L m Tr K vK ε α κ bE mbar p0 min εin j := by
  have hL1 : 1 < L := by omega
  have h0r : depthSizeIndex L m r Tr vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have h0t : depthSizeIndex L m r (Tr + 1) vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have href := (stopDepth_reference hL1 hvK hscale hTr).1
  have htop := stopDepth_top (T := Tr + 1) hL1 hvK hscale hTr
  have hKt : stopDepth L m r (Tr + 1) vK < K := by omega
  have hlr := (stopLevel_eq hL1 hvK hscale h0r hK).1
  have hlt := (stopLevel_eq hL1 hvK hscale h0t hKt).1
  refine chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference ρ L hL13 hL m r
    Tr K vK ε α κ bE mbar p0 min εin hvK hscale h31 hTr hK fun i hi ↦ ?_
  have ht := lt_mul_chamberFlowSide (K := K) (j := i + 1) hL13 hL hvK hscale h31 h0t
    (by omega)
  have hrf := lt_mul_chamberFlowSide (K := K) (j := i + 1) hL13 hL hvK hscale h31 h0r
    (by omega)
  exact chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq L m (Tr + 1) Tr K vK ε α κ i _ _
    (by omega) (by omega) (hagree i hi)

/-- NATIVE FLOWS, said first (RV215, ruling 218): the premise `hagree` is an agreement between the
NATIVE flows of the top and the reference torus; by the review RV215 it is expected to have
no instance when the reference stop `k_*(R^*)` is above level one (it is vacuous at level
one), not proved empty. The print's premise is the agreement of the top flow with the reference
flow run at the PROJECTED photon family (QED3.tex 31a47c5 l.13497–13500): as it stands this
statement is not a step of the print's proof.
REDUCTION, NOT the source statement. PREMISE, named first: `hagree`, at every level
`1 ≤ i < k_*(R^*)` the activities produced from `P_N(e)` on the top side `T_r + 1` and on the
reference side `T_r` agree on flat polymers (`chamberFlowPairAgree`; along the two trajectories
this is the outgoing clause of thm:rgcov-step-comparison, QED3.tex 31a47c5 l.13186–13190, not
proved on the carrier). WEAKER THAN THE PRINT, said first: that premise; the threshold on `n` and
the ceiling `ē` are existential; of eq:rgfl-common-bounds only the scalar bounds are stated.
**`P_N(e)` on the reference torus under agreement on flat polymers** (QED3.tex 31a47c5
thm:rgfl-common-pair l.13749–13770, eq:rgfl-common-bounds l.13756–13760, proof l.13774–13793):
the statement of `eventually_exists_chargeCeiling_chamberTunedPair_reference_of_coeff_eq` with its
premise in the print's form. Proof: that of the coefficient form with
`chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference_of_agree`. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_reference_of_agree
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α)
    (p0 : ℝ) (hp0 : 1 ≤ p0) (r : ℕ) (hr : 2 ≤ r) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e₁ : ℝ, 0 < e₁ → e₁ ≤ ē → e₁ ≤ 1 / 3 →
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
      ∀ (N : ℕ) (e : ℝ), 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
      3 ≤ N + (Int.log L mbar⁻¹).toNat → ∀ (vK : ℝ) (Tr K : ℕ) (ej : ℕ → ℝ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = n + depthSizeExp L r vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      ej = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
      (∀ i, i + 1 < stopLevel L n r Tr K vK →
        chamberFlowPairAgree L n (Tr + 1) Tr K vK ε α κd (i + 1)
          (chamberFlowPairProduced ρ L n (Tr + 1) K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 (i + 1)).2
          (chamberFlowPairProduced ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 (i + 1)).2) →
      stopLevel L n r Tr K vK ≤ stopLevel L n r (Tr + 1) K vK ∧
      ∀ j ≤ stopLevel L n r Tr K vK,
        (chamberFlowPairProduced ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1 =
          (chamberFlowPairProduced ρ L n (Tr + 1) K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1 ∧
        chamberFlowPairVacuum ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).2 j =
          chamberFlowPairVacuum ρ L n (Tr + 1) K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).2 j ∧
        |(chamberFlowPairProduced ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1| ≤
          1 / 8 * ej j ^ (3 / 4 - 8 * ε) ∧
        |chamberFlowPairVacuum ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).2 j| ≤
          5 * (61 * (sizeConst * count₀)) * ej j ^ (1 / 4 - 6 * ε) := by
  have hL13 : 13 ≤ L :=
    le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := by omega
  obtain ⟨ēs, hēs, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε hr
    (le_refl (0 : ℝ)) one_pos
  refine (eventually_exists_chargeCeiling_chamberTunedPair_controlled hρ hρ1 L hL hLfl hα0 hα1 bE
    hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 r hr).mono fun n hn ↦ ?_
  obtain ⟨ē, hē, hA⟩ := hn
  refine ⟨min ē ēs, lt_min hē hēs, fun e₁ he₁ he₁ē he₁3 mbar hmbar hmbar1 N e he hceil hK ↦ ?_⟩
  intro vK Tr K ej hvK hTr hKN hej hagree
  obtain ⟨-, hvK15, hscale, h31, -, hsd, -⟩ := hsc n (Int.log L mbar⁻¹).toNat N e he
    (hceil.trans (he₁ē.trans (min_le_right _ _))) hK vK Tr K ej hvK (Or.inr hTr) hKN hej
  have href := chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference_of_agree ρ L
    hL13 hL n r Tr K vK ε α κd bE mbar p0 (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1
    (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).2 (by linarith) hscale h31 hTr hsd hagree
  obtain ⟨h0, -, -, -, -, -, h6, -, -⟩ := hA e₁ he₁ (he₁ē.trans (min_le_left _ _)) he₁3 mbar
    hmbar hmbar1 N e he hceil hK vK (Tr + 1) K ej hvK hTr hKN hej
  refine ⟨href.1, fun j hj ↦ ?_⟩
  obtain ⟨hm, hv⟩ := href.2 j hj
  obtain ⟨hμ, -, -, hvb⟩ := h6 j (hj.trans href.1)
  refine ⟨hm.symm, hv.symm, ?_, ?_⟩
  · rw [← hm, congrArg Prod.fst h0]
    exact hμ
  · rw [← hv, congrArg Prod.fst h0, congrArg Prod.snd h0]
    exact hvb

end AbelianGauge
