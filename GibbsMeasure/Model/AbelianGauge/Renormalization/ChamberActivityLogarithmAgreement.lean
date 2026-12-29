/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivityLogarithmLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLogarithmCoverRestriction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverGenMapSubset
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CommonLiftSets

/-!
# The logarithms at the activity legs of two tori agree on flat polymers, at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13283–13288 ("The lemma's logarithm
clause identifies `E_k^#` on each flat polymer") in the relation of l.13095–13100
(`Extraction.AgreeOnFlat`): at a level `k ≥ 1`, on the tori of `L K'` and `L K''` cubes per
side, `K' ∣ K''`, the logarithm at the activity legs of the top torus at its own photon family
and that of the smaller torus at the projected family agree on flat polymers, for incoming
activities that are members of the chamber activity spaces and agree on flat polymers.

The proof is the print's (l.13097–13100): for a flat polymer, a set `B` of the relation and two
connection pairs with equal lifts on the links meeting `B`, the smaller pair is compared with
its global pullback by the comparison of the local calculus at the sets of the common lift
(`exists_map_funLeft_chamberFluctuationLogarithmOf_eq_map_coverGenMap_projected` with
`exists_commonLiftSets_of_abs_sub_le`), coefficient locality changes the pullback to the given
pair of the top torus (`chamberActivityLogarithmOf_congr_of_agreeOnMeets_of_mem` with
`agreeOnMeets_comp_torusReduce_of_forall_meets`), and the covering element found over the sites
of the admissible set is an element over `B`
(`map_coverGenMap_map_extendByZero_lexMap_coverLegIncl`).

NARROWER THAN THE PRINT: the photon family only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac AffineSignedPerm MeasureTheory
  EuclideanSpace Localization SimpleGraph Metric Filter
open scoped Kronecker NNReal

namespace AbelianGauge

open Extraction OddCover Polymer

/-- HYPOTHESES, said first, each with its line of the print (QED3.tex 31a47c5): `h𝓔₁`, `h𝓔₂`,
the incoming activities are members of the chamber activity spaces of the two tori (the pair
spaces of the flow, l.12717); `hagree`, they agree on flat polymers at the margin `r ≥ 2L + 4`
(the induction hypothesis, l.13779–13781); `hmass`, the extracted masses of the two tori are
equal (l.13186–13188; a consequence of `hagree` at the flow,
`chamberMassExtraction_eq_of_massCoeff_eq`); `hZ₁`, `hZ₂`, the photon families are locally
regular at every box point with coordinates in `{0, 1}` (l.13256–13258 with l.11293–11297);
`hw`, the generator weights of the two tori agree on the reductions of the covering generators
(l.13278–13279); `hdom₁`, `hdom₂`, the connection pairs lie in `R̃_k^- × 𝔛_k` (l.13298–13300,
the scaled outgoing pairs); the charge conditions `e^{1/4} + e^ε ≤ 1`, `1 ≤ r₁(e, ε)`; the window
of the local-term comparison (`L` odd, `1 < L`, `M` and `K''` odd, `L ∣ M`, `4 L < M`,
`3 M + L ≤ L M K'`, `6 ≤ K', K''`) and of coefficient locality (`2 L L^k ≤ L^k M`,
`L L^k ∣ L^k M` with odd quotient).
**The logarithms at the activity legs of the two tori agree on flat polymers at a level
`k ≥ 1`** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13283–13288, in the relation
of l.13095–13100): the families `chamberActivityLogarithmOf` of the top torus at its own photon
family and of the smaller torus at the projected family, at ONE incoming mass `m_k`, the charge
`e`, the seam at `π / e` and the polymers `connectedPolymers`, satisfy `Extraction.AgreeOnFlat`
at the cubes of side `L^k M` and the margin `r`, in the order (top, smaller). This is the entry
(L) of `chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat` at the data of these hypotheses.
NARROWER THAN THE PRINT: the photon family only. -/
theorem agreeOnFlat_chamberActivityLogarithmOf_projected (w : Fin 4 → ℝ) (ρ : ℝ)
    {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (h : K' ∣ K'')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K''))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K''))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (hLM : L ∣ M)
    (h3 : 3 * M + L ≤ L * (M * K')) (h4 : 4 * L < M) (hK'6 : 6 ≤ K') (hK''6 : 6 ≤ K'')
    (hR : 2 * (L * L ^ k) ≤ L ^ k * M) (hkd : L * L ^ k ∣ L ^ k * M)
    (hodd : Odd (L ^ k * M / (L * L ^ k))) (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (m : ℝ) {e ε θ κ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hr₁ : 1 ≤ contourRadius₁ e ε) (ν' : ℝ) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl₁ : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl₁ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl₁
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (wl₂ : FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl₂ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl₂
      (ofLex g : (((Fin 3 → ZMod (L * (M * K''))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (hw : ∀ (Bu B : Finset (Fin 3 → ℤ))
      (hB₁ : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
      (hB₂ : Set.InjOn (latticeProj (L ^ k * (L * (M * K'')))) (B : Set (Fin 3 → ℤ)))
      (g : CoverFirstLeg Bu B (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2),
      wl₂ (lexMap (coverFirstLegProj (L * (M * K'')) hB₂) g) =
        wl₁ (lexMap (coverFirstLegProj (L * (M * K')) hB₁) g))
    (mₖ : ℂ)
    {𝓔₁ : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    {𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔₁ : 𝓔₁ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ ((L : ℝ) * M))
    (h𝓔₂ : 𝓔₂ ∈ chamberActivitySpace (L ^ k) (L * (M * K'')) M (L * K'') e ε θ κ
      ((L : ℝ) * M))
    {r : ℕ} (hr : 2 * L + 4 ≤ r) (hagree : AgreeOnFlat (L ^ k * M) r 𝓔₂ 𝓔₁)
    (hmass : chamberMassExtraction L k M K'' ν' 𝓔₂ = chamberMassExtraction L k M K' ν' 𝓔₁)
    (hZ₁ : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ),
      (∀ c, σ' c = 0 ∨ σ' c = 1) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        ((projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) fun c ↦ (z c : ℝ)) σ'))
    (hZ₂ : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
        Set.Icc (-p₀) p₀) (σ' : (Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ),
      (∀ c, σ' c = 0 ∨ σ' c = 1) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        ((weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE fun c ↦ (z c : ℝ)) σ'))
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ))}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hdom₂ : dom₂ ⊆ splitGaugeDomain (L ^ k) (L * (M * K'')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hdom₁ : dom₁ ⊆ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) :
    AgreeOnFlat (L ^ k * M) r
      (fun X (ζ : dom₂) ↦ chamberActivityLogarithmOf w ρ L α M k K''
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) m e (fun _ ↦ Real.pi / e)
        ν' (connectedPolymers (L * K'')) p₀ wW wl₂
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'')))
        (connectedPolymers (L * K'')) (connectedPolymers (L * K'')) mₖ 𝓔₂ X ζ.1)
      (fun X (ζ : dom₁) ↦ chamberActivityLogarithmOf w ρ L α M k K'
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)) m e
        (fun _ ↦ Real.pi / e) ν' (connectedPolymers (L * K')) p₀ wW wl₁
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
        (connectedPolymers (L * K')) (connectedPolymers (L * K')) mₖ 𝓔₁ X ζ.1) := by
  classical
  intro X hconn hflat B hB₂ hB₁ hBX ζt ζs hζ
  obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
  have hx₀' : x₀ ∈ X := Finset.mem_coe.1 hx₀
  have hLpos : 0 < L := NeZero.pos L
  have hP1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ hLpos
  have hLk2 : 2 ≤ L ^ k := le_trans (by omega) (Nat.le_self_pow (by omega : k ≠ 0) L)
  have hM1 : 1 ≤ M := NeZero.one_le
  have hr5 : 5 ≤ r := by omega
  -- the coordinate spans of the polymer
  have hrK : r + 1 ≤ L * K' := by
    have h1 := (hflat x₀ hx₀' x₀ hx₀' 0).2
    rw [sub_self, abs_zero, zero_add] at h1
    have h2 : r < L * K' := by exact_mod_cast h1
    omega
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hrK
  have hDZ : ((L * K' : ℕ) : ℤ) = (r : ℤ) + 1 + D := by exact_mod_cast hD
  have hspan : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| ≤ (D : ℤ) := fun x hx y hy μ ↦ by
    have h1 := (hflat x hx y hy μ).2
    linarith
  -- the sets of the common lift
  obtain ⟨Yn, R', Bu, Bs, hYn, hYspan, hR'inj, hBuinj, hBsinj, hRR', hcR', hYz, hBsY⟩ :=
    exists_commonLiftSets_of_abs_sub_le (ℓ := L ^ k) (u := M) hLk2 (NeZero.pos M)
      ⟨x₀, hx₀'⟩ hspan
  obtain ⟨B0, hB0B, hB0mem⟩ : ∃ B0 : Finset (Fin 3 → ℤ), B0 ⊆ B ∧
      ∀ z, z ∈ B0 ↔ z ∈ B ∧ latticeCoarse (L ^ k * M) z ∈ Yn :=
    ⟨B.filter fun z ↦ latticeCoarse (L ^ k * M) z ∈ Yn, Finset.filter_subset _ _,
      fun z ↦ Finset.mem_filter⟩
  have hB0₁ : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B0 : Set (Fin 3 → ℤ)) :=
    hB₁.mono (Finset.coe_subset.2 hB0B)
  have hBn : ∀ z ∈ B0, latticeCoarse (L ^ k * M) z ∈ Yn := fun z hz ↦ ((hB0mem z).1 hz).2
  have hBY : ∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1) → z ∈ B0 :=
    fun z y hy hzy ↦ (hB0mem z).2 ⟨hBX z y hy hzy, hYn _ ⟨y, hy, hzy⟩⟩
  have e1 : L ^ k * (L * (M * K')) = L ^ k * M * (r + 1 + D) := by
    rw [← hD]
    ring
  have e2 : L * (M * K') = M * (r + 1 + D) := by
    rw [← hD]
    ring
  have hPM : L ^ k ≤ L ^ k * M := Nat.le_mul_of_pos_right _ (NeZero.pos M)
  have hR'i : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (R' : Set (Fin 3 → ℤ)) :=
    hR'inj _ (by
      rw [e1]
      have hA : L ^ k * M * 5 ≤ L ^ k * M * r := Nat.mul_le_mul_left _ hr5
      linarith)
  have hBui : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ)) :=
    hBuinj _ (by
      rw [e2]
      have hA : M * 5 ≤ M * r := Nat.mul_le_mul_left _ hr5
      linarith)
  have hBsi : Set.InjOn (latticeProj (L * (M * K'))) (Bs : Set (Fin 3 → ℤ)) :=
    hBsinj _ (by
      rw [e2]
      have hA : M * 5 ≤ M * r := Nat.mul_le_mul_left _ hr5
      linarith)
  have hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ) := fun y hy y' hy' μ ↦ by
    have h1 := hYspan y hy y' hy' μ
    have h2 : ((2 * L + 1 : ℕ) : ℤ) + 3 ≤ (r : ℤ) := by
      exact_mod_cast (by omega : 2 * L + 1 + 3 ≤ r)
    linarith
  -- the pair of the smaller torus and its global pullback
  have hs := Set.mem_prod.1 (hdom₁ ζs.2)
  have ht := hdom₂ ζt.2
  have hdvd : L * (M * K') ∣ L * (M * K'') := mul_dvd_mul_left L (mul_dvd_mul_left M h)
  have hA₂ := mem_splitGaugeDomain_comp_torusReduce (ι := Fin 3) (n := L ^ k) hdvd
    ((dvd_mul_right M K').mul_left L) hs.1
  have hC₂ := mem_differenceDomain_comp_torusReduce (ι := Fin 3)
    (mul_dvd_mul_left (L ^ k) hdvd) hs.2
  have hpb : ∀ (f : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
      (l : LatticeLink (Fin 3 → ℤ) (Fin 3)),
      f (linkLatticeProj (L ^ k * (L * (M * K'))) l) =
        (fun l' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) ↦
          f ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hdvd) l'.site, l'.dir⟩)
          (linkLatticeProj (L ^ k * (L * (M * K''))) l) := fun f l ↦ by
    change f (linkLatticeProj (L ^ k * (L * (M * K'))) l) =
      f ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hdvd)
        (latticeProj (L ^ k * (L * (M * K''))) l.site), l.dir⟩
    rw [torusReduce_latticeProj]
    rfl
  -- the support of the incoming activity of the smaller torus
  have hloc := (mem_chamberActivitySpace_iff.1 h𝓔₁).1.2.1
  have h𝓔s : ∀ X ζ, extendFamily _ 𝓔₁ X ζ ∈ supportAlg ℂ
      {ξ : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) |
        IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ} := by
    intro X ζ
    by_cases hz : ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))
    · rw [extendFamily_apply_of_mem _ hz]
      exact mem_supportAlg_of_mem_adjoin_gen (hloc X ⟨ζ, hz⟩)
    · rw [extendFamily_apply_of_notMem _ hz]
      exact zero_mem _
  -- coefficient locality on the top torus, from the pullback to the given pair
  have hmeets := agreeOnMeets_comp_torusReduce_of_forall_meets (sc := L ^ k * M)
    (K := L * K'') (mul_dvd_mul_left (L ^ k) hdvd)
    (by ring : L ^ k * M * (L * K'') = L ^ k * (L * (M * K''))) hBX hζ
  have hloc₂ := chamberActivityLogarithmOf_congr_of_agreeOnMeets_of_mem w ρ L α M k K''
    (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) m (fun _ ↦ Real.pi / e) ν'
    (connectedPolymers (L * K'')) p₀ wW wl₂ (connectedPolymers (L * K''))
    (connectedPolymers (L * K'')) mₖ h𝓔₂ hL hR hkd hodd he he1 hε hsmall hr₁ hZ₂
    (X.image (latticeProj (L * K''))) (Set.mk_mem_prod hA₂ hC₂) ht hmeets
  -- the comparison of the local calculus at the smaller pair and its pullback
  refine (exists_map_funLeft_chamberFluctuationLogarithmOf_eq_map_coverGenMap_projected
    chamberGamma w ρ h hL hL1 hk hM hK'' hLM h3 h4 (torusBlockIndex L (M * K'))
    (torusBlockIndex L (M * K'')) (isTorusBlocks_torusCoarse_torusCoarse _ _ _)
    (isTorusBlocks_torusCoarse_torusCoarse _ _ _) chamberGammaFive m e he.ne'
    (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (Complex.I • chamberGamma 1)
    (-(Complex.I • chamberGamma 1)) bE p₀ ζs.1.1 ζs.1.2
    (fun l' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) ↦
      ζs.1.1 ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hdvd) l'.site, l'.dir⟩)
    (fun l' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) ↦
      ζs.1.2 ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hdvd) l'.site, l'.dir⟩)
    (L : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
    (mₖ + chamberMassExtraction L k M K' ν' 𝓔₁)
    (R := {z : Fin 3 → ℤ | latticeCoarse (L ^ k) z ∈ Bu}) hR'i (fun z hz ↦ hRR' z hz) hBui
    hB0₁ (fun z hz ↦ (hYz z (hBn z hz)).1) hcR' (fun z hz ↦ (hYz z (hBn z hz)).2.1)
    (fun z hz ↦ (hYz z (hBn z hz)).2.2.1) (fun z hz ↦ hz)
    (fun z hz ↦ (hYz z (hBn z hz)).2.2.2) hBY hBn hYn hadm hK'6 hK''6 he he1 hε hsmall hr₁
    hagree.symm
    (zero_mem_connectionDomain (L ^ k) (L * (M * K')) (connectionThreshold_pos he 1)
      (connectionThreshold_pos he 2) (connectionThreshold_pos he 3)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _))
    (zero_mem_connectionDomain (L ^ k) (L * (M * K'')) (connectionThreshold_pos he 1)
      (connectionThreshold_pos he 2) (connectionThreshold_pos he 3)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _))
    (by omega : 1 ≤ r) (fun x hx y hy μ ↦ (hflat x hx y hy μ).symm) h𝓔s hs.1 hA₂ hs.2 hC₂
    hZ₁ hZ₂ (fun l _ ↦ ⟨hpb ζs.1.1 l, hpb ζs.1.2 l⟩) wW wl₁ wl₂
    (fun g ↦ hw Bu B0 hB0₁ _ g) hBsi hBsY).elim fun x hx ↦ ⟨ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (coverLegIncl hB0B))) x, ?_, ?_⟩
  · rw [map_coverGenMap_map_extendByZero_lexMap_coverLegIncl hB0B hB₂]
    refine hloc₂.symm.trans ?_
    unfold chamberActivityLogarithmOf
    rw [hmass]
    exact hx.2
  · rw [map_coverGenMap_map_extendByZero_lexMap_coverLegIncl hB0B hB₁]
    unfold chamberActivityLogarithmOf
    exact hx.1

end AbelianGauge
