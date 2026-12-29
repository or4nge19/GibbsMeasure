/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionHolomorphy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLatticeSymmetry

/-!
# The membership of the scaled correction in `K_{k+1}^{x,ℂ}`

[NL1, prop:rgnl-scaled-correction] (QED3.tex 31a47c5 l.12525–12532): for
`(m, 𝓔) ∈ Ball_k^x(4)`, `E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}` and `‖E_k^*(m, 𝓔)‖_{k+1}^x ≤ e^{1/4-6ε}`.
The clauses of the membership are separate carrier theorems (holomorphy, legs, connection
locality, gauge, charge at the antiperiodic character, lattice, balance) and the norm is a
conjunct of the chain `…_le_chamber_transport`. This file folds them into one statement, at a
single use of the chain (one decay rate `κd` for the norm and the holomorphy), with the domain
premises of the gauge and locality clauses discharged at the chain constants.

* `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`: the requirements of
  `chamberActivitySpace` for a family on all connection pairs, read on the connection domain,
  give the membership of its restriction (generic assembly, at any level).
* `exists_chargeCeiling_domainPremises_chamberScaledCorrection`: the domain premises of the gauge
  and connection-locality clauses (`e ≤ 1`, `e^{1/4} + e^ε ≤ 1`, `r₁ ≥ 1`, the scaled-domain
  inclusion, `K_pol e^ε ≤ 1`, the photon field at the corner parameters) below a charge ceiling.
* `restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_clauses`: the leg,
  connection-locality, gauge, lattice and balance clauses of `E_k^*` assembled with its holomorphy,
  finite norm and charge clause (a reduction).
* **`exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace`**: the membership and
  norm clause of prop:rgnl-scaled-correction at the chamber objects, `k ≥ 1`, one decay rate, with
  the real-data clause (`K_{k+1}^x`, with `mk_mem_chamberRealActivitySpace`).
* Witnesses of its hypotheses: `exists_ne_zero_mem_chamberActivitySpace_activityNorm_le` (a nonzero
  member of every ball, `one_mem_chamberActivitySpace_of_mul_eq`), `exists_seamAngle_exp_eq_neg_one`
  (the antiperiodic angles `π / e`), `exists_isReflectionEigenbasis` (MBM1's basis).

The one-connection form (l.12542–12543, on the spaces `K_k^ℂ`, `K_k` of l.8673–8678, the activity
coordinates of the flow, l.13669–13673):

* `restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn`,
  `mk_mem_chamberRealSingleActivitySpace`,
  `Extraction.IsGaugeCovariantSingle.extendFamily_restrictFamily`: the generic assembly of `K_k^ℂ`
  and `K_k`;
* `chamberSingleScaledCorrection_eq_restrictFamily_connectionDomain`: the one-connection correction
  is `E_k^*` at `𝒞 = 0` of the first-connection lift on `R̃_k × 𝔛_k`;
* `restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace_of_clauses`: the
  clauses of `K_{k+1}^ℂ` assembled (a reduction to holomorphy, finite norm, charge);
* **`exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace`**: for
  `(m_k, E) ∈ Ball_k(4)`, `E_k^*(m_k, E)` restricted to `R̃_{k+1}` is in `K_{k+1}^ℂ` with
  `‖·‖_{k+1} ≤ e^{1/4-6ε}`, real for real data, from ONE instance of the chain (one `κd`);
* `exists_ne_zero_mem_chamberSingleActivitySpace_activityNorm_le`: a nonzero real member of every
  ball of `K_k` (witness).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), § RGNL scaled correction.
* [RN1] *Relevant extraction and contraction of local interactions*, § 2.2 (the activity space).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

section Assembly

open Function ExteriorAlgebra AffineSignedPerm Extraction Polymer Matrix LatticeGauge
  LatticeGauge.Abelian OddCover

variable {n M K : ℕ} [NeZero n] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **The requirements of `K_k^{x,ℂ}` assemble into the membership** ([RN1, §2.2],
RNM1.tex:470–528, the requirements of `chamberActivitySpace`): a family `E` on all connection
pairs that is analytic on the connection domain `D = R̃_k × 𝔛_k`, leg-local, reads on `D` only
the bonds meeting its polymer, has finite norm on `D`, is gauge covariant, charge conjugate and
lattice covariant on `D` and balanced, restricts to an element of `chamberActivitySpace` (odd `n`,
`M`; the domain is open, `isOpen_connectionDomain`, symmetric, `neg_mem_connectionDomain`, and
preserved by the block symmetries, `connectionPairAct_blockSymm_mem_connectionDomain`). -/
theorem restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn (hn : Odd n) (hM : Odd M)
    {e ε α κ R₀ : ℝ} (he : 0 < e) (hα : 0 ≤ α)
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (han : IsAnalyticOn (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E)
    (hloc : IsLocal (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3))
      (n * M) K) E)
    (hrd : IsReadLocal (fun X ζ ζ' ↦
      ζ ∈ connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) ∧
      ζ' ∈ connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) ∧
      AgreeOnMeets (cubeIndex (n * M) K) X ζ ζ') E)
    (hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size K) (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E < ⊤)
    (hgauge : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) K))
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E)
    (hcharge : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E)
    (hlat : ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionPairAct (blockSymm (n * M) r a))
        (chamberLatticeSubst (blockSymm (n * M) r a)
          (latticeSymmetrySign (n * (M * K)) (blockSymm (n * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) E)
    (hbal : ∀ X ζ (T : Finset (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)),
      (T.filter fun g ↦ (ofLex g).2 = 0).card ≠ (T.filter fun g ↦ (ofLex g).2 = 1).card →
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X ζ) T = 0) :
    restrictFamily (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ∈ chamberActivitySpace n (M * K) M K e ε α κ R₀ := by
  have ho := isOpen_connectionDomain (ι := Fin 3) (n := n) (N := M * K) (M := M) (R := R₀)
    (θ₁ := connectionThreshold e ε 1) (θ₂ := connectionThreshold e ε 2)
    (θ₃ := connectionThreshold e ε 3) (t₁ := e ^ (-1 + 2 * ε)) (t₂ := e ^ (-1 + 3 * ε)) hα
  have hw : ∀ g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  refine ⟨⟨han.isAnalyticOn_interior_extendFamily_restrictFamily ho, fun X ζ ↦ hloc X ζ.1,
    fun X S ↦ han.continuous_repr_restrictFamily X S, ?_,
    fun X ζ ζ' h ↦ hrd X ζ.1 ζ'.1 ⟨ζ.2, ζ'.2, h⟩⟩, hgauge.extendFamily_restrictFamily,
    hcharge.extendFamily_restrictFamily fun ζ hζ ↦ neg_mem_connectionDomain hζ,
    fun S hS r hr hSr a ↦ (hlat S hS r hr hSr a).extendFamily_restrictFamily
      fun ζ hζ ↦ connectionPairAct_blockSymm_mem_connectionDomain hn hM r a hζ,
    fun X ζ T hT ↦ hbal X ζ.1 T hT⟩
  simp only [hw, activityNorm_restrictFamily]
  exact hfin

/-- The reality requirement passes to the extension of the restriction when the domain is
invariant under `ζ ↦ -ζ̄` (home: `NormalizedCharge`, after `IsRealFamily`). -/
theorem Extraction.IsRealFamily.extendFamily_restrictFamily {C G D : Type*} [LinearOrder G]
    [AddCommGroup D] [StarAddMonoid D] {kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D}
    {F : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (h : IsRealFamily kr dom F) (hdom : ∀ ζ ∈ dom, -star ζ ∈ dom) :
    IsRealFamily kr dom (extendFamily dom (restrictFamily dom F)) := fun X ζ hζ ↦ by
  rw [extendFamily_apply_of_mem _ hζ, extendFamily_apply_of_mem _ (hdom ζ hζ)]
  exact h X ζ hζ

/-- **Membership in `K_k^x` from the requirements** (`mem_chamberRealActivitySpace`): a member of
`K_k^{x,ℂ}` whose extension is real for `𝐊 = conj ∘ map (chamberReality (γ₅ (i γ₂)))` is, as an
element of the analytic local space, a member of `K_k^x`. -/
theorem mk_mem_chamberRealActivitySpace {e ε α κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberActivitySpace n (M * K) M K e ε α κ R₀)
    (hr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) (extendFamily _ E)) :
    (⟨E, hE.1⟩ : holomorphicActivitySpace
        (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3)) (n * M) K)
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ.1 ζ'.1)) ∈
      chamberRealActivitySpace n (M * K) M K e ε α κ R₀ :=
  ⟨hr, hE⟩

/-- The one-connection gauge requirement passes to the extension of the restriction (home:
`ChamberSingleActivitySpace`, after `IsGaugeCovariantSingle`; as
`IsGaugeCovariant.extendFamily_restrictFamily`). -/
theorem Extraction.IsGaugeCovariantSingle.extendFamily_restrictFamily {ι C G T : Type*}
    [AddCommGroup T] {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T}
    {near : Finset C → Set (LatticeLink T ι)} {dom : Set (LatticeLink T ι → ℂ)}
    {F : Finset C → (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (h : IsGaugeCovariantSingle e q sgn site near dom F) :
    IsGaugeCovariantSingle e q sgn site near dom (extendFamily dom (restrictFamily dom F)) :=
  fun X lam A hA A₁ hA₁ h₁ ↦ by
    rw [extendFamily_apply_of_mem _ hA, extendFamily_apply_of_mem _ hA₁]
    exact h X lam A hA A₁ hA₁ h₁

/-- **The requirements of `K_k^ℂ` assemble into the membership** ([RN1, §2.2], QED3.tex 31a47c5
l.8673–8674, the requirements of `chamberSingleActivitySpace`; the one-connection form of
`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`): a family `E` of one connection that
is analytic on the gauge domain `D = R̃_k`, leg-local, reads on `D` only the bonds meeting its
polymer, has finite norm on `D`, is gauge covariant (`IsGaugeCovariantSingle`), charge conjugate
and lattice covariant on `D` and balanced, restricts to an element of `chamberSingleActivitySpace`
(odd `n`, `M`; `D` is open, `isOpen_splitGaugeDomain`, symmetric, `neg_mem_gaugeDomain`, and
preserved by the block symmetries, `connectionAct_blockSymm_mem_gaugeDomain`). -/
theorem restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn (hn : Odd n) (hM : Odd M)
    {e ε α κ R₀ : ℝ} (he : 0 < e) (hα : 0 ≤ α)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (han : IsAnalyticOn (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E)
    (hloc : IsLocal (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3))
      (n * M) K) E)
    (hrd : IsReadLocal (fun X A A' ↦
      A ∈ gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      A' ∈ gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      ∀ l : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A l = A' l) E)
    (hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size K) (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E < ⊤)
    (hgauge : IsGaugeCovariantSingle (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) K))
      (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E)
    (hcharge : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
      (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E)
    (hlat : ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionAct (blockSymm (n * M) r a))
        (chamberLatticeSubst (blockSymm (n * M) r a)
          (latticeSymmetrySign (n * (M * K)) (blockSymm (n * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E)
    (hbal : ∀ X A (T : Finset (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)),
      (T.filter fun g ↦ (ofLex g).2 = 0).card ≠ (T.filter fun g ↦ (ofLex g).2 = 1).card →
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X A) T = 0) :
    restrictFamily (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E ∈
      chamberSingleActivitySpace n (M * K) M K e ε α κ R₀ := by
  have ho := isOpen_splitGaugeDomain (ι := Fin 3) (n := n) (N := M * K) (M := M) (R := R₀)
    (t₁ := connectionThreshold e ε 1) (t₂ := connectionThreshold e ε 2)
    (t₃ := connectionThreshold e ε 3) (u₁ := connectionThreshold e ε 1)
    (u₂ := connectionThreshold e ε 2) (u₃ := connectionThreshold e ε 3) hα
  have hw : ∀ g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  refine ⟨⟨han.isAnalyticOn_interior_extendFamily_restrictFamily ho, fun X A ↦ hloc X A.1,
    fun X S ↦ han.continuous_repr_restrictFamily X S, ?_,
    fun X A A' h ↦ hrd X A.1 A'.1 ⟨A.2, A'.2, h⟩⟩, hgauge.extendFamily_restrictFamily,
    hcharge.extendFamily_restrictFamily fun A hA ↦ neg_mem_gaugeDomain hA,
    fun S hS r hr hSr a ↦ (hlat S hS r hr hSr a).extendFamily_restrictFamily
      fun A hA ↦ connectionAct_blockSymm_mem_gaugeDomain hn hM r a hA,
    fun X A T hT ↦ hbal X A.1 T hT⟩
  simp only [hw, activityNorm_restrictFamily]
  exact hfin

/-- **Membership in `K_k` from the requirements** (`mem_chamberRealSingleActivitySpace`; the
one-connection form of `mk_mem_chamberRealActivitySpace`): a member of `K_k^ℂ` whose extension is
real for `𝐊 = conj ∘ map (chamberReality (γ₅ (i γ₂)))` is, as an element of the analytic local
space, a member of `K_k`. -/
theorem mk_mem_chamberRealSingleActivitySpace {e ε α κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod K) →
      gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n (M * K) M K e ε α κ R₀)
    (hr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (extendFamily _ E)) :
    (⟨E, hE.1⟩ : holomorphicActivitySpace
        (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3)) (n * M) K)
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l)) ∈
      chamberRealSingleActivitySpace n (M * K) M K e ε α κ R₀ :=
  ⟨hr, hE⟩

end Assembly

section DomainPremises

open Filter Topology LatticeGauge LatticeGauge.Abelian Extraction Polymer

/-- **The domain premises of the gauge and locality clauses below a charge ceiling** (the premises
`he1`, `hcharge`, `hr₁`, `hc`, `hZbox` of
`isGaugeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace` and
`isReadLocal_chamberScaledCorrection_of_mem_chamberActivitySpace`, and the mass condition
`K_pol e^ε ≤ 1` of `isAnalyticOn_chamberScaledCorrection_of_chain_ball`): for odd `L ≥ 3`,
`0 ≤ θ < 1`, any basis `b` of `ker τ_0` and `0 < ε ≤ 1/200` there is `ē > 0` such that every
`0 < e ≤ ē` has `e ≤ 1`, `e^{1/4} + e^ε ≤ 1`, `r₁ ≥ 1` (`contourRadii_le` at `M = 1`),
`e^ε ≤ 1 - L^{-7/8+ε/2}` (eq:rg-scaled-domain-inclusion), `K_pol e^ε ≤ 1`, and, at every level
`k`, every `M ≥ 9`, every `K'` and every box cutoff `0 ≤ p₀ ≤ e^{-ε/4}`, the photon field
`Z(σ; z) = 𝒵(σ) z` at the corner parameters `σ ∈ {0, 1}` has the three norms at most
`½ e^{-ε/2}` (MBM1 prop:photon-domain-preservation,
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation` at `R = 1`, `C_w = 116 C_P`,
`γ_w = γ_P / 2`, `c_γ` the torus-uniform row sums `sum_exp_neg_mul_norm_valMinAbs_site_le`,
`sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le`). -/
theorem exists_chargeCeiling_domainPremises_chamberScaledCorrection {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL3 : 3 ≤ L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      e ≤ 1 ∧ e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 ∧ 1 ≤ contourRadius₁ e ε ∧
      e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) ∧ count₀ * e ^ ε ≤ 1 ∧
      ∀ (k M K' : ℕ) [NeZero M] [NeZero K'], 9 ≤ M → ∀ p₀ : ℝ, 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) →
      ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
          (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE (fun c ↦ (z c : ℝ)) σ) := by
  obtain ⟨CP, γP, -, hγP, -, -, -, -, -, hW⟩ :=
    exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation hθ0 hθ1 L hL bE
  have hγw : 0 < γP / 2 := half_pos hγP
  obtain ⟨cγ, hcγ⟩ : ∃ c : ℝ, ∀ (N : ℕ) [NeZero N],
      (∀ x : Fin 3 → ZMod (L * N), ∑ j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3),
        Real.exp (-(γP / 2 * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ c) ∧
      (∀ Υ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N,
        ∑ Υ' : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N,
          Real.exp (-(γP / 2) * ZMod.setTorusSupDist (sliceBasisSites L N Υ)
            (sliceBasisSites L N Υ')) ≤ c) :=
    ⟨max _ _, fun N _ ↦ ⟨fun x ↦ (sum_exp_neg_mul_norm_valMinAbs_site_le x hγw).trans
      (le_max_left _ _), fun Υ ↦ (sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le Υ hγw).trans
      (le_max_right _ _)⟩⟩
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  have hev := ((((((eventually_mul_rpow_le 1 one_pos one_pos).and
    (eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4))).and
    (eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) hε)).and
    (eventually_mul_rpow_le 88 one_pos (by linarith : (0 : ℝ) < 1 / 4 - 6 * ε))).and
    (eventually_mul_rpow_le 1 hc0 hε)).and (eventually_mul_rpow_le count₀ one_pos hε)).and
    (eventually_mul_rpow_le (2 * (116 * CP * 1 ^ 402) ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)))
      one_pos (by linarith : 0 < ε / 4))
  refine (exists_pos_forall_le_of_eventually_nhdsGT hev).elim fun ē hē ↦
    ⟨ē, hē.1, fun e he heē ↦ ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hē.2 e he heē
  rw [one_mul, Real.rpow_one] at h1
  rw [one_mul] at h2 h3 h5
  have hr := contourRadii_le he h1 hε.le hε' (le_refl (1 : ℝ)) (by rw [one_pow, mul_one]; exact h4)
  refine ⟨h1, by linarith only [h2, h3], by linarith only [hr.1, hr.2.2.1], h5, h6,
    fun k M K' _ _ hM9 p₀ hp₀0 hp₀ z σ hσ ↦ ?_⟩
  have hK2 : 2 ≤ L * K' := le_trans (by omega) (Nat.le_mul_of_pos_right L (NeZero.pos K'))
  have hlog : 2 * 402 * Real.log (1 : ℝ) ≤ γP * M := by
    rw [Real.log_one, mul_zero]
    exact mul_nonneg hγP.le (Nat.cast_nonneg _)
  exact hW (L ^ k) (M * K') M (L * K') M K' k hL.pow (by ring) hM9 hK2 rfl hM9 1 le_rfl hlog hlog
    le_rfl hγw le_rfl (hcγ (M * K')).1 (hcγ (M * K')).2 he hp₀0 hp₀ h7 (fun c ↦ (z c : ℝ))
    (fun c ↦ abs_le.2 (z c).2) σ fun j ↦ by rcases hσ j with h | h <;> simp [h]

end DomainPremises

section Fold

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The clauses of `E_k^*(m_k, 𝓔) ∈ K_{k+1}^{x,ℂ}` assembled at the source frame** (reduction of
the membership clause of [NL1, prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12526–12528, to
its holomorphy `han`, its finite norm `hfin` and its charge clause `hch` on the level-`k+1`
connection domain, and to the domain premises of the gauge and connection-locality clauses; the
source statement at the chain constants is
`exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace`). At the source frame
(`τ_k`, `τ(z', z)`), the charge `q = e`, every antiperiodic character `α_χ` and `M = L^{i+1}`,
`i ≥ 1`, for `𝓔 ∈ K_k^{x,ℂ}` the leg clause (`isLocal_…_of_mem_chamberActivitySpace`), the
connection locality (`isReadLocal_…`), the gauge clause (`isGaugeCovariant_…`; side constants
`chamberLocality_conditions`), the lattice clause (`isLatticeCovariant_…_connected`, MBM1's
reflection eigenbasis `hbE`, odd `K'`, the source's connected polymer families) and the balance
(`repr_chamberScaledCorrection_eq_zero_of_card_ne`) hold, so the restriction of `E_k^*` to the
level-`k+1` domain belongs to `K_{k+1}^{x,ℂ}`
(`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`). -/
theorem restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_clauses
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (L ^ (i + 1) * K')) (L * L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hL3 : 3 ≤ L) (hi : 1 ≤ i) (hK' : 13 ≤ K') (hK'o : Odd K') (α m : ℝ)
    {e ε θ κ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K') e ε
      θ κ ((L : ℝ) * (L ^ (i + 1) : ℕ)))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒳'c : ∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (L ^ (i + 1) * K')) × κb ⊕
        NoncentralFace (Fin 3) L (L ^ (i + 1) * K'), Set.Icc (-p₀) p₀) σ,
      (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L (L ^ (i + 1)) (L * K') (L ^ (i + 1)) K' k bE
          (fun c ↦ (z c : ℝ)) σ))
    (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    (han : IsAnalyticOn (connectionDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
      ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ 𝓔))
    (hfin : activityNorm (fun g : ActivityLeg (L * L ^ k * (L ^ (i + 1) * K'))
        (L * L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K')
      (connectionDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) < ⊤)
    (hch : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
      (connectionDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ 𝓔)) :
    restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) ∈
      chamberActivitySpace (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1)) K'
        ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ ((L : ℝ) * (L ^ (i + 1) : ℕ)) := by
  have hcond := chamberLocality_conditions hL hL3 k (i - 1) K'
  rw [show i - 1 + 2 = i + 1 by omega] at hcond
  obtain ⟨-, hR, hk, hodd⟩ := hcond
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hloc := isLocal_chamberScaledCorrection_of_mem_chamberActivitySpace w ρ L α bE
    (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ h𝓔
    (dvd_pow_self L (by omega))
  have hrd := isReadLocal_chamberScaledCorrection_of_mem_chamberActivitySpace w ρ L α bE
    (L ^ (i + 1)) k K' m αχ ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' mₖ h𝓔 hL hL3 hK' hR hk hodd he he1 hε hε1 hθ
    hcharge hr₁ hZbox hc
  have hg := isGaugeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace w ρ L α bE
    (L ^ (i + 1)) k K' m αχ ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' mₖ h𝓔 hL hL3 hK' hR hk hodd he he1 hε hε1 hθ
    hcharge hr₁ hZbox hc
  have hbal : ∀ X ζ (T : Finset (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K')))
      (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)),
      (T.filter fun g ↦ (ofLex g).2 = 0).card ≠ (T.filter fun g ↦ (ofLex g).2 = 1).card →
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (extendFamily _ 𝓔 X ζ) T = 0 := by
    obtain ⟨-, -, -, -, h5⟩ := h𝓔
    intro X ζ T hT
    simp only [extendFamily, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hζ
    · exact h5 X ⟨ζ, hζ⟩ T hT
    · rw [map_zero, Finsupp.zero_apply]
  exact restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn (hL.mul hL.pow) hL.pow he' hθ han
    hloc hrd hfin hg hch
    (fun S hS r hr hSr a ↦
      isLatticeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace_connected w ρ hL hK'
        hK'o α m e hχ ν' mₖ he h𝓔 hS hr hSr a 𝒳 hbE p₀ wW wl 𝒴 Λp h𝒳c h𝒴c hΛc 𝒳' h𝒳'c _)
    fun Y ζ S hS ↦ repr_chamberScaledCorrection_eq_zero_of_card_ne w ρ L α bE (L ^ (i + 1)) k K' m
      e αχ ν' 𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳' mₖ 𝓔 hbal Y ζ S hS

/-- **[NL1, prop:rgnl-scaled-correction], the membership and norm clause, at the chamber
objects** (QED3.tex 31a47c5 l.12525–12530: "For `(m, 𝓔) ∈ Ball_k^x(4)`,
`E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}`, `‖E_k^*(m, 𝓔)‖_{k+1}^x ≤ e^{1/4-6ε}`"), at the source's frame
`τ_k`, `τ(z', z)` (`nestedPhaseMap`, `coarseTransportMap`), charge `q = e`, antiperiodic fermions
(`e^{ieα_χ} = -1`, l.948–949), MBM1's reflection eigenbasis of `ker τ_0` and the source's polymer
families (all wall-connected polymers in both localizations, the Mayer expansion and the
reblocking): one decay rate `κd` with `7κ₀ + 7 ≤ κd ≤ L(κd - 6κ₀ - 4) - 1` serves both levels;
for every large power `M` of the odd `L ≥ 4^8`, every `0 < ε ≤ 1/200` and every charge below a
ceiling, at every level `k ≥ 1` and odd `K' ≥ 13`, for `𝓔 ∈ K_k^{x,ℂ}` with
`‖𝓔‖_k^x ≤ 4 e^{1/4-7ε}` and `|m_k| ≤ 4 e^{3/4-8ε}` (`Ball_k^x(4)`, eq:rg-windows), the
restriction of `E_k^*(m_k, 𝓔)` to the level-`k+1` connection domain (charge `L^{1/2} e`, radius
`L M`) belongs to `K_{k+1}^{x,ℂ}` and has norm at most `e^{1/4-6ε}`; "for real data its value
belongs to `K_{k+1}^x`" (l.12532): for `𝓔` real for `𝐊 = conj ∘ map (chamberReality (γ₅ (iγ₂)))`
and real `m_k` the restriction is real
(`isRealFamily_chamberScaledCorrection_seam_of_mem_chamberRealActivitySpace`), hence in `K_{k+1}^x`
by `mk_mem_chamberRealActivitySpace`. ONE instance of
`…_le_chamber_transport` gives the holomorphy (its holomorphy conjunct,
`isAnalyticOn_chamberScaledCorrection_of_chain_ball`) and the norm (its norm conjunct); the charge
clause is `eventually_isChargeConjugate_chamberScaledCorrection_seam`, the other clauses
`restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_clauses` with the domain
premises of `exists_chargeCeiling_domainPremises_chamberScaledCorrection`. The case `k = 0` is
the level-zero correction (Divergences NLM1-8.1-M'). -/
theorem exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K'] (m : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      Odd K' →
      1 ≤ k →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {CT : ℝ},
      (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ {αχ : Set.powersetCard (Fin 3) 1 → ℝ},
      (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3)
        (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
      ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
      restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) ∈
        chamberActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κd
          ((L : ℝ) * M) ∧
      activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ 𝓔)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) ∧
      (IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
            (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
        starRingEnd ℂ mₖ = mₖ →
        IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (extendFamily _ (restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M
            ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ 𝓔)))) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  have hb₀ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  obtain ⟨_ϑ, _hϑ, _C, _hC, _CV, _hCV, _CC, _hCC, _CP, _γP, _hCP, _hγP, _hγP1, κd, hκ, hLκ,
    hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber_transport
      w ρ hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hch := eventually_isChargeConjugate_chamberScaledCorrection_seam w ρ hw hρ hw0 hw3 hρ1 L hL
    hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, 1 ≤ i ∧ M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦
      ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩)
  refine ⟨κd, hκ, hLκ, ((hev.and hch).and hpow).mono fun M hM ↦ ?_⟩
  obtain ⟨⟨hM, hMc⟩, i, hi, rfl⟩ := hM
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē₁ hē₁ ↦ ?_
  refine (hMc ε hε hε').elim fun ē₂ hē₂ ↦ ?_
  refine (exists_chargeCeiling_domainPremises_chamberScaledCorrection hθ0 hθ1 L hL hL3 bE hε
    hε').elim fun ē₃ hē₃ ↦ ?_
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁.1 (lt_min hē₂.1 hē₃.1), fun e he heē ↦ ?_⟩
  have he₁ : e ≤ ē₁ := heē.trans (min_le_left _ _)
  have he₂ : e ≤ ē₂ := heē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ : e ≤ ē₃ := heē.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he1, hcharge, hr₁, hc, hK, hZ⟩ := hē₃.2 e he he₃
  intro k K' _ m _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hK'o hk 𝒴 h𝒴 hm0 hm1 CT h𝒳 hwW7 hwl hν'
    hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀ αχ hχ mₖ 𝓔 h𝓔 hn hm
  have hLk : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  have hθ₀ : e ^ (-3 / 4 + ε) / (L ^ k : ℕ) * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) :=
    div_mul_cancel₀ _ hLk
  have hθ₁ : (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) / (L ^ k : ℕ) *
      (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 :=
    div_mul_cancel₀ _ hLk
  have hX : ∀ X : Finset (Fin 3 → ZMod (L * K')), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected → X.Nonempty := fun X h ↦
    Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1 h.nonempty)
  have H := hē₁.2 e he he₁ (k := k) (K' := K') m e ν' 𝒳 p₀ wW wl hwW hK' hk (𝒴 := 𝒴)
    (fun Y hY ↦ (h𝒴 Y).1 hY) hm0 hm1 (abs_of_pos he) hθ₀ hθ₁
    (fun X hX' ↦ ⟨hX X ((h𝒳 X).1 hX'), (h𝒳 X).1 hX'⟩) hwW7 hwl hν' hν'M hCT hΛp (𝒳' := 𝒳')
    (fun X hX' ↦ (h𝒳' X).1 hX') hp₀
  have hcg := hē₂.2 e he he₂ (k := k) (K' := K') m e ν' 𝒳 p₀ wW wl hwW hK' hK'o hk h𝒴 hm0 hm1
    (abs_of_pos he) hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀ hχ mₖ 𝓔 h𝓔
  have hnorm : activityNorm (fun g : ActivityLeg (L * L ^ k * (L ^ (i + 1) * K'))
        (L * L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
      (connectionDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
    refine (H.2.2.1 αχ mₖ 𝓔 h𝓔 hn hm).elim fun m₀ hm₀ ↦ ?_
    have h0 := chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔 hm₀.1
    subst h0
    exact hm₀.2.2
  have hK3 : count₀ * e ^ ε ≤ ((L ^ (i + 1) : ℕ) : ℝ) ^ 3 :=
    hK.trans (one_le_pow₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))))
  have han := isAnalyticOn_chamberScaledCorrection_of_chain_ball w ρ L α bE (L ^ (i + 1)) k K' m e
    αχ ν' 𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳' mₖ 𝓔 H.2.1
    (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h𝓔)
    (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔)
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) hn hm hL3 (hL.pow.mul hL.pow) hK'
    he (by linarith) hθ0 hc (by linarith only [hκ, decay₀_nonneg])
    (hCT ▸ (reconstructionRowConstant_pos L hb₀).le) hν' hν'M hK3
  have hM9 : 9 ≤ L ^ (i + 1) := (Nat.pow_le_pow_left hL3 2).trans (Nat.pow_le_pow_right
    (by omega) (by omega))
  refine ⟨restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_clauses w ρ hL hL3 hi
    hK' hK'o α m he he1 hε.le (by linarith) hθ0 hχ ν' mₖ h𝓔 𝒳 hbE p₀ wW wl 𝒴 Λp 𝒳' h𝒳 h𝒴 hΛp
    h𝒳' hcharge hr₁ (hZ k (L ^ (i + 1)) K' hM9 p₀ (Fact.out : 0 < p₀).le hp₀) hc han
    (hnorm.trans_lt ENNReal.ofReal_lt_top) hcg, ?_, fun hr hmk ↦ ?_⟩
  · rw [activityNorm_restrictFamily]
    exact hnorm
  · have hK2 : 2 * (L + 2) ≤ L * K' :=
      (show 2 * (L + 2) ≤ L * 13 by omega).trans (Nat.mul_le_mul_left L hK')
    exact (isRealFamily_chamberScaledCorrection_seam_of_mem_chamberRealActivitySpace w ρ L α bE
      (L ^ (i + 1)) k K' m e hχ hL hL.pow hK'o hK2 ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' he
      (E := ⟨𝓔, h𝓔.1⟩) ⟨hr, h𝓔⟩ hmk _).extendFamily_restrictFamily
      fun ζ hζ ↦ neg_star_mem_connectionDomain hζ

end Fold

section OneConnection

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The one-connection correction is `E_k^*` at `𝒞 = 0` of the first-connection lift on the
level-`k` connection domain** (home: `ChamberScaledCorrectionMap`, after
`chamberSingleScaledCorrection`): for `e > 0` the lift `(𝒜, 𝒞) ↦ E(𝒜)` on all pairs and its
restriction to `R̃_k × 𝔛_k` agree at every `(𝒜, 0)` after extension by zero (`0 ∈ 𝔛_k`,
`zero_mem_differenceDomain_chamber`), so `chamberScaledCorrection_congr_zero` applies. -/
theorem chamberSingleScaledCorrection_eq_restrictFamily_connectionDomain (w : Fin 4 → ℝ)
    (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ) {e ε θ R₀ : ℝ} (he : 0 < e)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ E =
      fun Y A ↦ chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E X ζ.1) Y (A, 0) :=
  funext fun Y ↦ funext fun A ↦
    chamberScaledCorrection_congr_zero w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
      _ _ (fun X A ↦ by
        rw [extendFamily_apply_of_mem _ (Set.mem_univ _)]
        by_cases hA : A ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        · rw [extendFamily_apply_of_mem _ (show (A, 0) ∈ connectionDomain (ι := Fin 3) (L ^ k)
            (L * (M * K')) M R₀ θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) from
              ⟨hA, zero_mem_differenceDomain_chamber he⟩)]
          rfl
        · rw [extendFamily_apply_of_notMem _ (show (A, 0) ∉ connectionDomain (ι := Fin 3) (L ^ k)
            (L * (M * K')) M R₀ θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) from
              fun h ↦ hA h.1)]
          exact extendFamily_apply_of_notMem _ hA) Y A

/-- **The clauses of `E_k^*(m_k, E) ∈ K_{k+1}^ℂ` for one connection, assembled at the source
frame** (reduction of the one-connection reading of [NL1, prop:rgnl-scaled-correction], QED3.tex
31a47c5 l.12526–12528 with l.12542–12543 and l.8673–8674, to the holomorphy `han`, the finite
norm `hfin` and the charge clause `hch` on `R̃_{k+1}`, and to the domain premises of the gauge
and connection-locality clauses; the source statement at the chain constants is
`exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace`). At the
source frame, `q = e`, every antiperiodic `α_χ` and `M = L^{i+1}`, `i ≥ 1`, for `E ∈ K_k^ℂ` the
leg clause (`isLocal_chamberSingleScaledCorrection_…`), the connection locality
(`isReadLocal_…`), the gauge clause (`isGaugeCovariantSingle_…`; side constants
`chamberLocality_conditions`), the lattice clause (`isLatticeCovariant_…_connected`, MBM1's
reflection eigenbasis `hbE`, odd `K'`, the connected polymer families) and the balance
(`repr_chamberSingleScaledCorrection_eq_zero_of_card_ne`) hold, so the restriction to `R̃_{k+1}`
belongs to `K_{k+1}^ℂ` (`restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn`). -/
theorem restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace_of_clauses
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (L ^ (i + 1) * K')) (L * L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hL3 : 3 ≤ L) (hi : 1 ≤ i) (hK' : 13 ≤ K') (hK'o : Odd K') (α m : ℝ)
    {e ε θ κ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K')
      e ε θ κ ((L : ℝ) * (L ^ (i + 1) : ℕ)))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒳'c : ∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (L ^ (i + 1) * K')) × κb ⊕
        NoncentralFace (Fin 3) L (L ^ (i + 1) * K'), Set.Icc (-p₀) p₀) σ,
      (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L (L ^ (i + 1)) (L * K') (L ^ (i + 1)) K' k bE
          (fun c ↦ (z c : ℝ)) σ))
    (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    (han : IsAnalyticOn (gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
      ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
      (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E))
    (hfin : activityNorm (fun g : ActivityLeg (L * L ^ k * (L ^ (i + 1) * K'))
        (L * L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K')
      (gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
      (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E) < ⊤)
    (hch : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
      (gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
      (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E)) :
    restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
      (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E) ∈
      chamberSingleActivitySpace (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1)) K'
        ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ ((L : ℝ) * (L ^ (i + 1) : ℕ)) := by
  have hcond := chamberLocality_conditions hL hL3 k (i - 1) K'
  rw [show i - 1 + 2 = i + 1 by omega] at hcond
  obtain ⟨-, hR, hk, hodd⟩ := hcond
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hloc := isLocal_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace w ρ L α bE
    (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ hE
    (dvd_pow_self L (by omega))
  have hrd := isReadLocal_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace w ρ L α
    bE (L ^ (i + 1)) k K' m αχ ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' mₖ hE hL hL3 hK' hR hk hodd he he1 hε hε1
    hθ hcharge hr₁ hZbox hc
  have hg := isGaugeCovariantSingle_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace
    w ρ L α bE (L ^ (i + 1)) k K' m αχ ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' mₖ hE hL hL3 hK' hR hk hodd he he1 hε
    hε1 hθ hcharge hr₁ hZbox hc
  exact restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn (hL.mul hL.pow) hL.pow he'
    hθ han hloc hrd hfin hg hch
    (fun S hS r hr hSr a ↦
      isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace_connected
        w ρ hL hK' hK'o α m e hχ ν' mₖ hE hS hr hSr a 𝒳 hbE p₀ wW wl 𝒴 Λp h𝒳c h𝒴c hΛc 𝒳' h𝒳'c _)
    fun Y A S hS ↦ repr_chamberSingleScaledCorrection_eq_zero_of_card_ne w ρ L α bE (L ^ (i + 1)) k
      K' m e αχ ν' 𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳' mₖ hE Y A S hS

/-- **[NL1, prop:rgnl-scaled-correction] on one connection: `E_k^*(m_k, E) ∈ K_{k+1}^ℂ` with its
norm bound, real for real data, at the chamber objects** (QED3.tex 31a47c5 l.12525–12532 read on
`K_k` through l.12542–12543, "Restriction to `𝒞 = 0` gives the one-connection correction formed
from `(m, 𝓔|₀)`", on the one-connection spaces of l.8673–8678, the activity coordinates of the
flow of thm:rgfl-terminal-zero-pair, l.13669–13673), at the source frame `τ_k`, `τ(z', z)`
(`nestedPhaseMap`, `coarseTransportMap`), charge `q = e`, antiperiodic fermions
(`e^{ieα_χ} = -1`, l.948–949), MBM1's reflection eigenbasis of `ker τ_0` and the source's polymer
families: one decay rate `κd` with `7κ₀ + 7 ≤ κd ≤ L(κd - 6κ₀ - 4) - 1` serves both levels; for
every large power `M` of the odd `L ≥ 4^8`, every `0 < ε ≤ 1/200` and every charge below a
ceiling, at every level `k ≥ 1` and odd `K' ≥ 13`, for `E ∈ K_k^ℂ` (`chamberSingleActivitySpace`)
with `‖E‖_k ≤ 4 e^{1/4-7ε}` and `|m_k| ≤ 4 e^{3/4-8ε}` (`Ball_k(4)`, eq:rg-windows l.8681–8686
on one connection), the restriction of the one-connection correction to `R̃_{k+1}` (charge
`L^{1/2} e`, radius `L M`) belongs to `K_{k+1}^ℂ` and has norm at most `e^{1/4-6ε}`; for `E` real
(`𝐊 E(X; -𝒜̄) = E(X; 𝒜)`, `𝐊 = conj ∘ map (chamberReality (γ₅ (iγ₂)))`) and real `m_k` the
restriction is real, hence in `K_{k+1}` (`mk_mem_chamberRealSingleActivitySpace`). ONE instance of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic` at the
source frame (`coarseTransportMap_chamber_frame_conditions`) gives the holomorphy (its holomorphy
conjunct, `isAnalyticOn_chamberScaledCorrection_of_chain_ball` at the first-connection lift
`(𝒜, 𝒞) ↦ E(𝒜)`, read at `𝒞 = 0`) and the norm (its norm conjunct at the lift, as in
`exists_chargeCeiling_activityNorm_chamberSingleScaledCorrection_le`); the charge clause is
`eventually_isChargeConjugate_chamberSingleScaledCorrection_seam`, the other clauses
`restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace_of_clauses` with the
domain premises of `exists_chargeCeiling_domainPremises_chamberScaledCorrection`. The case
`k = 0` is the level-zero correction (Divergences NLM1-8.1-M'). -/
theorem exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K'] (m : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      Odd K' →
      1 ≤ k →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {CT : ℝ},
      (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ {αχ : Set.powersetCard (Fin 3) 1 → ℝ},
      (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (mₖ : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3)
        (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
      ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ E) ∈
        chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κd
          ((L : ℝ) * M) ∧
      activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ E)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) ∧
      (IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
          (extendFamily _ E) →
        starRingEnd ℂ mₖ = mₖ →
        IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (extendFamily _ (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M
            ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ E)))) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  have hb₀ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  obtain ⟨_ϑ, _hϑ, _C, _hC, _CV, _hCV, _CC, _hCC, _CP, _γP, _hCP, _hγP, _hγP1, κd, hκ, hLκ,
    hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic
      w ρ hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hch := eventually_isChargeConjugate_chamberSingleScaledCorrection_seam w ρ hw hρ hw0 hw3
    hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, 1 ≤ i ∧ M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦
      ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩)
  refine ⟨κd, hκ, hLκ, ((hev.and hch).and hpow).mono fun M hM ↦ ?_⟩
  obtain ⟨⟨hM, hMc⟩, i, hi, rfl⟩ := hM
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē₁ hē₁ ↦ ?_
  refine (hMc ε hε hε').elim fun ē₂ hē₂ ↦ ?_
  refine (exists_chargeCeiling_domainPremises_chamberScaledCorrection hθ0 hθ1 L hL hL3 bE hε
    hε').elim fun ē₃ hē₃ ↦ ?_
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁.1 (lt_min hē₂.1 hē₃.1), fun e he heē ↦ ?_⟩
  have he₁ : e ≤ ē₁ := heē.trans (min_le_left _ _)
  have he₂ : e ≤ ē₂ := heē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ : e ≤ ē₃ := heē.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he1, hcharge, hr₁, hc, hK, hZ⟩ := hē₃.2 e he he₃
  intro k K' _ m _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hK'o hk 𝒴 h𝒴 hm0 hm1 CT h𝒳 hwW7 hwl hν'
    hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀ αχ hχ mₖ E hE hn hm
  have hLk : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  have hθ₀ : e ^ (-3 / 4 + ε) / (L ^ k : ℕ) * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) :=
    div_mul_cancel₀ _ hLk
  have hθ₁ : (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) / (L ^ k : ℕ) *
      (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 :=
    div_mul_cancel₀ _ hLk
  have hX : ∀ X : Finset (Fin 3 → ZMod (L * K')), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected → X.Nonempty := fun X h ↦
    Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1 h.nonempty)
  have hfc := coarseTransportMap_chamber_frame_conditions hL k (L ^ (i + 1)) K'
  have H := hē₁.2 e he he₁ (k := k) (K' := K') m e ν' 𝒳 p₀ wW wl hwW hK' hk
    (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K')))
    (((2 + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ) hfc.1 hfc.2.1 hfc.2.2.1 hfc.2.2.2 (𝒴 := 𝒴)
    (fun Y hY ↦ (h𝒴 Y).1 hY) hm0 hm1 (abs_of_pos he) hθ₀ hθ₁
    (fun X hX' ↦ ⟨hX X ((h𝒳 X).1 hX'), (h𝒳 X).1 hX'⟩) hwW7 hwl hν' hν'M hCT hΛp (𝒳' := 𝒳')
    (fun X hX' ↦ (h𝒳' X).1 hX') hp₀
  have hcg := hē₂.2 e he he₂ (k := k) (K' := K') m e ν' 𝒳 p₀ wW wl hwW hK' hK'o hk h𝒴 hm0 hm1
    (abs_of_pos he) hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀ hχ mₖ E hE
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hP := restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0 hE
  have hsingle := chamberSingleScaledCorrection_eq_restrictFamily_connectionDomain w ρ L α bE
    (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ he E
  have hdom : ∀ A ∈ gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
      ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3),
      (A, (0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (L ^ (i + 1) * K'))) (Fin 3) → ℂ)) ∈
        connectionDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
          ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) :=
    fun A hA ↦ ⟨hA, zero_mem_differenceDomain_chamber he'⟩
  have hnorm : activityNorm (fun g : ActivityLeg (L * L ^ k * (L ^ (i + 1) * K'))
        (L * L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
      (gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
      (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
    refine (H.2.2.1 αχ mₖ _ hP.1 hP.2.1 hP.2.2
      ((activityNorm_restrictFamily_extendFamily_fst_le E).trans hn) hm).elim fun m₀ hm₀ ↦ ?_
    have h0 := chamberMassExtraction_eq_of_massCounterterm_eq ν' _ hm₀.1
    subst h0
    rw [hsingle]
    exact (activityNorm_apply_zero_le hdom _).trans hm₀.2.2
  have hK3 : count₀ * e ^ ε ≤ ((L ^ (i + 1) : ℕ) : ℝ) ^ 3 :=
    hK.trans (one_le_pow₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))))
  have hs := isAnalyticOn_chamberScaledCorrection_of_chain_ball w ρ L α bE (L ^ (i + 1)) k K' m e
    αχ ν' 𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳' mₖ _ H.2.1 hP.1 hP.2.1 hP.2.2
    ((activityNorm_restrictFamily_extendFamily_fst_le E).trans hn) hm hL3 (hL.pow.mul hL.pow) hK'
    he (by linarith) hθ0 hc (by linarith only [hκ, decay₀_nonneg])
    (hCT ▸ (reconstructionRowConstant_pos L hb₀).le) hν' hν'M hK3
  have han : IsAnalyticOn (gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
      ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
      (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E) := by
    rw [hsingle]
    refine IsAnalyticOn.comp_prodMk_zero fun X S ↦ (hs X S).mono ?_
    rintro _ ⟨A, hA, rfl⟩
    exact hdom A hA
  have hM9 : 9 ≤ L ^ (i + 1) := (Nat.pow_le_pow_left hL3 2).trans (Nat.pow_le_pow_right
    (by omega) (by omega))
  refine ⟨restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace_of_clauses w
    ρ hL hL3 hi hK' hK'o α m he he1 hε.le (by linarith) hθ0 hχ ν' mₖ hE 𝒳 hbE p₀ wW wl 𝒴 Λp 𝒳' h𝒳
    h𝒴 hΛp h𝒳' hcharge hr₁ (hZ k (L ^ (i + 1)) K' hM9 p₀ (Fact.out : 0 < p₀).le hp₀) hc han
    (hnorm.trans_lt ENNReal.ofReal_lt_top) hcg, ?_, fun hr hmk ↦ ?_⟩
  · rw [activityNorm_restrictFamily]
    exact hnorm
  · have hK2 : 2 * (L + 2) ≤ L * K' :=
      (show 2 * (L + 2) ≤ L * 13 by omega).trans (Nat.mul_le_mul_left L hK')
    exact (isRealFamily_chamberSingleScaledCorrection_seam_of_mem_chamberRealSingleActivitySpace w
      ρ L α bE (L ^ (i + 1)) k K' m e hχ hL hL.pow hK'o hK2 ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' he
      (E := ⟨E, hE.1⟩) ⟨hr, hE⟩ hmk _).extendFamily_restrictFamily
      fun A hA ↦ neg_star_mem_gaugeDomain hA

end OneConnection

section Witness

open ExteriorAlgebra AffineSignedPerm Extraction Polymer LatticeGauge LatticeGauge.Abelian

/-- **The vacuum family belongs to `K_k^{x,ℂ}` at every torus parametrization `N = M K`**
(`one_mem_chamberActivitySpace` read through `M * K = N`; the level-`k` torus of the chain is
`N = L (M K')`, `K = L K'`). -/
theorem one_mem_chamberActivitySpace_of_mul_eq {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M]
    [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] (hMK : M * K = N)
    (hn : Odd n) (hM : Odd M) {e ε α κ R₀ : ℝ} :
    (fun _ _ ↦ 1) ∈ chamberActivitySpace n N M K e ε α κ R₀ := by
  subst hMK
  exact one_mem_chamberActivitySpace hn hM

/-- **Every ball of `K_k^{x,ℂ}` has a nonzero member** (witness of the hypotheses
`𝓔 ∈ K_k^{x,ℂ}`, `‖𝓔‖_k^x ≤ 4 e^{1/4-7ε}` of
`exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace`): for odd `n`, `M`,
`M K = N`, `e > 0` and every radius `B > 0`, a positive multiple of the vacuum family lies in
`K_k^{x,ℂ}`, is nonzero and has norm at most `B`. -/
theorem exists_ne_zero_mem_chamberActivitySpace_activityNorm_le {n N M K : ℕ} [NeZero n]
    [NeZero N] [NeZero M] [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    (hMK : M * K = N) (hn : Odd n) (hM : Odd M) {e ε α κ R₀ B : ℝ} (he : 0 < e) (hB : 0 < B) :
    ∃ 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀, 𝓔 ≠ 0 ∧
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κ (size K) Set.univ 𝓔 ≤ ENNReal.ofReal B := by
  have h1 := one_mem_chamberActivitySpace_of_mul_eq (e := e) (ε := ε) (α := α) (κ := κ)
    (R₀ := R₀) hMK hn hM
  have hw : ∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  have hfin := h1.1.2.2.2.1
  simp only [hw] at hfin
  set A := activityNorm (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
    activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K) Set.univ
    (fun (_ : Finset (Fin 3 → ZMod K)) (_ : connectionDomain (ι := Fin 3) n N M R₀ α
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) ↦
      (1 : ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)))
    with hA
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  obtain ⟨c, hc, hcA⟩ : ∃ c : ℝ, 0 < c ∧ c * A.toReal ≤ B :=
    ⟨B / (A.toReal + 1), div_pos hB (by linarith), by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith⟩
  have h0 := zero_mem_connectionDomain (ι := Fin 3) (M := M) (R := R₀) (θ := α) n N
    (connectionThreshold_pos (ε := ε) he 1) (connectionThreshold_pos (ε := ε) he 2)
    (connectionThreshold_pos (ε := ε) he 3) (Real.rpow_pos_of_pos he (-1 + 2 * ε))
    (Real.rpow_pos_of_pos he (-1 + 3 * ε))
  refine ⟨(c : ℂ) • fun _ _ ↦ 1, Submodule.smul_mem _ _ h1, fun h ↦ ?_, ?_⟩
  · have h' := congrFun (congrFun h ∅) ⟨0, h0⟩
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_zero, one_ne_zero, or_false,
      Complex.ofReal_eq_zero] at h'
    exact hc.ne' h'
  · refine (activityNorm_smul_le (fun g ↦ activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _) _ _).trans ?_
    rw [← hA, ← ENNReal.ofReal_toReal hfin.ne, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      Complex.norm_of_nonneg hc.le]
    exact ENNReal.ofReal_le_ofReal hcA

/-- **The antiperiodic seam angles exist** (witness of the hypothesis `e^{ieα_χ{ν}} = -1` of
`exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace`; the source's
`α_χ = π / e`, QED3.tex 31a47c5 l.948–949): for `e ≠ 0`, `α_χ ≡ π / e`. -/
theorem exists_seamAngle_exp_eq_neg_one {e : ℝ} (he : e ≠ 0) :
    ∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      ∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1 := by
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  have h2 : (e : ℂ) * ((Real.pi : ℂ) / e) = Real.pi := by field_simp
  refine ⟨fun _ ↦ Real.pi / e, fun ν ↦ ?_⟩
  rw [show Complex.I * (e : ℂ) * ((Real.pi / e : ℝ) : ℂ) = Real.pi * Complex.I by
    rw [Complex.ofReal_div, mul_assoc, h2, mul_comm], Complex.exp_pi_mul_I]

/-- **Every ball of `K_k` has a nonzero real member** (witness of the hypotheses `E ∈ K_k^ℂ`,
`‖E‖_k ≤ 4 e^{1/4-7ε}` and of the real-data premise of
`exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace`): for odd
`n`, `M`, `M K = N`, `e > 0` and every radius `B > 0`, a positive multiple of the vacuum family
lies in `K_k^ℂ`, is nonzero, has norm at most `B` and is real for
`𝐊 = conj ∘ map (chamberReality (γ₅ (iγ₂)))` (`one_mem_chamberSingleActivitySpace`,
`one_mem_chamberRealSingleActivitySpace`). -/
theorem exists_ne_zero_mem_chamberSingleActivitySpace_activityNorm_le {n N M K : ℕ} [NeZero n]
    [NeZero N] [NeZero M] [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    (hMK : M * K = N) (hn : Odd n) (hM : Odd M) {e ε α κ R₀ B : ℝ} (he : 0 < e) (hB : 0 < B) :
    ∃ E ∈ chamberSingleActivitySpace n N M K e ε α κ R₀, E ≠ 0 ∧
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κ (size K) Set.univ E ≤ ENNReal.ofReal B ∧
      IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (extendFamily _ E) := by
  subst hMK
  have h1 := one_mem_chamberSingleActivitySpace (K := K) (e := e) (ε := ε) (α := α) (κ := κ)
    (R₀ := R₀) hn hM
  have h1r := (one_mem_chamberRealSingleActivitySpace (K := K) (e := e) (ε := ε) (α := α)
    (κ := κ) (R₀ := R₀) hn hM).1
  have hw : ∀ g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  have hfin := h1.1.2.2.2.1
  simp only [hw] at hfin
  set A := activityNorm (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
    activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K) Set.univ
    (fun (_ : Finset (Fin 3 → ZMod K)) (_ : gaugeDomain (ι := Fin 3) n (M * K) M R₀ α
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)) ↦
      (1 : ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)))
    with hA
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  obtain ⟨c, hc, hcA⟩ : ∃ c : ℝ, 0 < c ∧ c * A.toReal ≤ B :=
    ⟨B / (A.toReal + 1), div_pos hB (by linarith), by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith⟩
  have h0 := zero_mem_gaugeDomain_chamber (n := n) (N := M * K) (M := M) (R₀ := R₀) (θ := α)
    (ε := ε) he
  refine ⟨(c : ℂ) • fun _ _ ↦ 1, Submodule.smul_mem _ _ h1, fun h ↦ ?_, ?_, fun X A' hA' ↦ ?_⟩
  · have h' := congrFun (congrFun h ∅) ⟨0, h0⟩
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_zero, one_ne_zero, or_false,
      Complex.ofReal_eq_zero] at h'
    exact hc.ne' h'
  · refine (activityNorm_smul_le (fun g ↦ activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _) _ _).trans ?_
    rw [← hA, ← ENNReal.ofReal_toReal hfin.ne, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      Complex.norm_of_nonneg hc.le]
    exact ENNReal.ofReal_le_ofReal hcA
  · have h := h1r X A' hA'
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, map_smul, mapRingHom_smul, Complex.conj_ofReal, h]
    rfl

end Witness

end AbelianGauge
