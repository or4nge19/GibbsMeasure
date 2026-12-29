/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CurrentBound
public import GibbsMeasure.Model.LatticeGauge.RetainedRowMatrixBackground

/-!
# The second jet and the first rows of the chart of the retained rows

T. Bałaban, CMP 102 (1985), 277, (75), (79); CMP 99 (1985), 389, (3.13), (3.128)–(3.136): at a
background with the layer bound, the second derivative of the chart `Φ` of the retained rows in
Hermitian directions is the real second jet of the rows, so the current pairing
`⟨H Φ″(0)(A′, A′), J⟩` through a lift `H` is the second-jet form `⟨v, Ξ v⟩` at the multiplier
`φ_{(c, i)} = Re J (H δ_p (b i))`, of class `M s^{d-4}` when the columns of `H` paired with `J` are;
the rows of `Φ′(0)` are rows of the averages `Q` on the bonds of the levels.

* `exists_fderiv_fderiv_structureNewCoordC_apply_eq_coe_of_layer`: `Φ″(0)` in Hermitian
  directions;
* `re_apply_toFun_eq_re_star_dotProduct_secondJet_mulVec`: the current pairing of the second jet;
* `norm_le_of_norm_apply_toFun_single_le`: the class of the multiplier;
* `re_star_dotProduct_mulVec_lt_of_posDef_sub`: positivity on the kernel of the rows;
* `exists_fderiv_structureNewCoordC_eq_zero_of_mulVec_eq_zero_of_layer`: `ker Q ⊆ ker Φ′(0)`;
* `exists_clm_apply_eq_mulVec_prod_mulVec`: the rows as a continuous linear map.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **The pairing through a lift in the coordinates of the rows**: `J (H w)` is the sum over the
rows `p` and the colours `i` of the coordinate `i` of `w p` in `b.ofSelfAdjoint` times
`J (H δ_p (b i))`. -/
theorem apply_toFun_eq_sum_repr_mul_apply_toFun_single {ι A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {κ P : Type*} [Fintype κ] [Fintype P]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    J (ScaledSup.toFun (H w)) = ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ∑ i,
      b.ofSelfAdjoint.repr (w p.1 p.2) i * J (ScaledSup.toFun (H fun j c ↦
        (Pi.single p (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩)) := by
  rw [apply_toFun_eq_sum_apply_toFun_single S H J w]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hlin : ∀ v, J (ScaledSup.toFun (H v)) = (J.comp ((ScaledSup.equiv S :
      ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp H)) v :=
    fun _ ↦ rfl
  have hw : (fun j c ↦ (Pi.single p (w p.1 p.2) :
      (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) =
      ∑ i, b.ofSelfAdjoint.repr (w p.1 p.2) i • fun j c ↦ (Pi.single p (b i : A) :
        (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩ := by
    funext j c
    rw [Finset.sum_apply, Finset.sum_apply]
    by_cases h : (⟨j, c⟩ : Σ j : Fin (K + 1), retainedBonds L N K Ω j) = p
    · subst h
      simp only [Pi.single_eq_same, Pi.smul_apply]
      have e := b.ofSelfAdjoint.sum_repr (w j c)
      simp only [Module.Basis.ofSelfAdjoint_apply] at e
      exact e.symm
    · simp only [Pi.single_eq_of_ne h, Pi.smul_apply, smul_zero, Finset.sum_const_zero]
  rw [hlin, hw, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, hlin]

/-- **The real part of the pairing through a lift on Hermitian rows**: if every row of `w` is
self-adjoint, `Re J (H w) = ∑_p ∑_i b.repr (w p) i · Re J (H δ_p (b i))`. -/
theorem re_apply_toFun_eq_sum_repr_mul_re_apply_toFun_single {ι A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {κ P : Type*} [Fintype κ] [Fintype P]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (hw : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), IsSelfAdjoint (w p.1 p.2)) :
    (J (ScaledSup.toFun (H w))).re = ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ∑ i,
      b.repr (realPart (w p.1 p.2)) i * (J (ScaledSup.toFun (H fun j c ↦
        (Pi.single p (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))).re :=
    by
  rw [apply_toFun_eq_sum_repr_mul_apply_toFun_single b S H J w, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.Basis.ofSelfAdjoint_repr_apply, (hw p).imaginaryPart, map_zero, Finsupp.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.re_ofReal_mul]

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **The second derivative at `0` of the chart of the retained rows in Hermitian directions is
the second jet of the real rows** (CMP 99 (1985), 389, (3.13)): at a background with the layer
bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, on every scaled space, for Hermitian fields `u`, `δ` the row
`(j, c)` of `Φ″(0) u δ` is `D²Q_c(0) u δ` of the real row `Y ↦ Q_c(Y)` (`towerNewCoord`). -/
theorem exists_fderiv_fderiv_structureNewCoordC_apply_eq_coe_of_layer [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι + 1) * L ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
        (u δ : FineField ι A L N K) (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      fderiv ℂ (fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z))) 0
          (ScaledSup.ofFun S fun l ↦ (u l : A)) (ScaledSup.ofFun S fun l ↦ (δ l : A)) j c =
        ((fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
          towerNewCoord contourFamily W j Y c.1)) 0 u δ : selfAdjoint A) : A) := by
  obtain ⟨α₂, hα₂, _C₁, -, _C₂, -, e₀, he₀, ν₂, H2⟩ :=
    exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₃, hα₃, ν₃, H3⟩ :=
    exists_eventually_towerNewCoordC_apply_eq_coe_of_layer (ι := ι) (A := A) hL
  refine ⟨min α₂ α₃, lt_min hα₂ hα₃, max ν₂ ν₃,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S u δ j c ↦ ?_⟩
  have hnest : ∀ j, 1 ≤ j → j < K → Ω (j + 1) ⊆ Ω j := fun j _ hj ↦ hΩ.antitone j hj
  -- every retained row is holomorphic at `0` and is the real row on Hermitian fields near `0`
  have hrow : ∀ (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j'),
      AnalyticAt ℂ (fun x ↦ towerNewCoordC contourFamily W j' x c'.1) 0 ∧
      ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K),
        towerNewCoordC contourFamily W j' (fun l ↦ (Y l : A)) c'.1 =
          (towerNewCoord contourFamily W j' Y c'.1 : A) := by
    intro j' c'
    have hjK : (j' : ℕ) ≤ K := Nat.le_of_lt_succ j'.2
    obtain ⟨x₀, hx, hlay⟩ := exists_towerCorner_le_layer_of_mem_retainedBonds hΩ c'.2
    have hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist x₀ p.site ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - (j' : ℕ)) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2 := fun p _ ↦ hW p
    have hz : (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K j' l.site ∈
            ({c'.1.site, c'.1.site + Pi.single c'.1.dir 1} : Finset _) ∧
          towerIndex L N K j' (l.site + Pi.single l.dir 1) ∈
            ({c'.1.site, c'.1.site + Pi.single c'.1.dir 1} : Finset _)
        then (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l else 0) = 0 :=
      funext fun l ↦ by simp
    exact ⟨((H2 N K ((le_max_left _ _).trans hN) K Ω hnest ϱ hϱ hΩ.separated_of_one_le W α hα
      (hαα.trans (min_le_left _ _)) j' hjK c'.1 x₀ hx hlay hU).2 0
        (by rw [hz, norm_zero, mul_zero]; exact he₀)).1,
      H3 N K ((le_max_right _ _).trans hN) K Ω hnest ϱ hϱ hΩ.separated_of_one_le W α hα
        (hαα.trans (min_le_right _ _)) j' hjK c'.1 x₀ hx hlay hU⟩
  obtain ⟨ιF, hιF⟩ : ∃ ιF : FineField ι A L N K →L[ℝ]
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ∀ Y l, ιF Y l = (Y l : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((selfAdjoint.submodule ℝ A).subtypeL :
      selfAdjoint A →L[ℝ] A).comp (ContinuousLinearMap.proj l), fun _ _ ↦ rfl⟩
  have hιF' : ∀ Y, ιF Y = fun l ↦ (Y l : A) := fun Y ↦ funext (hιF Y)
  have hιF0 : ιF 0 = 0 := map_zero ιF
  obtain ⟨ιS, hιS⟩ : ∃ ιS : ScaledSup S →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      ∀ Z, ιS Z = ScaledSup.toFun Z := ⟨ScaledSup.equiv S, fun _ ↦ rfl⟩
  have hιS0 : ιS 0 = 0 := map_zero ιS
  obtain ⟨o, ho⟩ : ∃ o : ((j' : Fin (K + 1)) → retainedBonds L N K Ω j' → A) →L[ℂ] A,
      ∀ w, o w = w j c :=
    ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedBonds L N K Ω j ↦ A) c).comp
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun j' : Fin (K + 1) ↦ retainedBonds L N K Ω j' → A) j), fun _ ↦ rfl⟩
  obtain ⟨ιo, hιo⟩ : ∃ ιo : selfAdjoint A →L[ℝ] A, ∀ x, ιo x = (x : A) :=
    ⟨(selfAdjoint.submodule ℝ A).subtypeL, fun _ ↦ rfl⟩
  -- the chart is holomorphic at `0`
  have hΦ : AnalyticAt ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 := by
    refine analyticAt_pi_iff.2 fun j' ↦ analyticAt_pi_iff.2 fun c' ↦ ?_
    have h1 : AnalyticAt ℂ (fun x ↦ towerNewCoordC contourFamily W j' x c'.1) (ιS 0) := by
      rw [hιS0]
      exact (hrow j' c').1
    have e : (fun Z : ScaledSup S ↦ structureNewCoordC contourFamily W (retainedBonds L N K Ω)
        (ScaledSup.toFun Z) j' c') = (fun x ↦ towerNewCoordC contourFamily W j' x c'.1) ∘ ιS :=
      funext fun Z ↦ by rw [Function.comp_apply, hιS]; rfl
    rw [e]
    exact h1.comp (ιS.analyticAt 0)
  have hrow0 : AnalyticAt ℂ (fun x ↦ towerNewCoordC contourFamily W j x c.1) (ιF 0) := by
    rw [hιF0]
    exact (hrow j c).1
  -- the real row is analytic at `0`
  have hev : (fun Y : FineField ι A L N K ↦ ιo (towerNewCoord contourFamily W j Y c.1)) =ᶠ[𝓝 0]
      fun Y ↦ towerNewCoordC contourFamily W j (ιF Y) c.1 :=
    (hrow j c).2.mono fun Y hY ↦ by beta_reduce; rw [hιo, hιF' Y, hY]
  have hR : AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      towerNewCoord contourFamily W j Y c.1) 0 := by
    have h1 : AnalyticAt ℝ (fun Y ↦ selfAdjointPartL ℝ A
        (towerNewCoordC contourFamily W j (ιF Y) c.1)) 0 :=
      (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := A) (F := selfAdjoint A)
        (selfAdjointPartL ℝ A) _).comp (hrow0.restrictScalars.comp
          (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := FineField ι A L N K)
            (F := LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ιF 0))
    refine h1.congr ((hrow j c).2.mono fun Y hY ↦ ?_)
    beta_reduce
    rw [hιF' Y, hY, selfAdjointPartL_coe]
  -- the four identities
  have hA := ContDiffAt.fderiv_fderiv_clm_comp_comp_apply ℂ
    (ContinuousLinearMap.id ℂ (ScaledSup S)) o (x := 0) hΦ.contDiffAt
    (ScaledSup.ofFun S fun l ↦ (u l : A)) (ScaledSup.ofFun S fun l ↦ (δ l : A))
  simp only [ContinuousLinearMap.id_apply] at hA
  have hfun : (fun y : ScaledSup S ↦ o (structureNewCoordC contourFamily W
      (retainedBonds L N K Ω) (ScaledSup.toFun y))) =
      fun y ↦ towerNewCoordC contourFamily W j (ιS y) c.1 :=
    funext fun y ↦ by rw [ho, hιS]; rfl
  rw [hfun] at hA
  have hB := ContDiffAt.fderiv_fderiv_clm_comp_comp_apply ℂ ιS
    (ContinuousLinearMap.id ℂ A) (x := 0) (f := fun x ↦ towerNewCoordC contourFamily W j x c.1)
    (by rw [hιS0]; exact (hrow j c).1.contDiffAt)
    (ScaledSup.ofFun S fun l ↦ (u l : A)) (ScaledSup.ofFun S fun l ↦ (δ l : A))
  simp only [ContinuousLinearMap.id_apply] at hB
  have hC := ContDiffAt.fderiv_fderiv_clm_comp_comp_apply ℝ ιF
    (ContinuousLinearMap.id ℝ A) (x := 0) (f := fun x ↦ towerNewCoordC contourFamily W j x c.1)
    hrow0.contDiffAt u δ
  simp only [ContinuousLinearMap.id_apply] at hC
  rw [hιF0] at hC
  have hD : fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
      ιo (towerNewCoord contourFamily W j Y c.1))) 0 =
      fderiv ℝ (fderiv ℝ (fun Y ↦ towerNewCoordC contourFamily W j (ιF Y) c.1)) 0 :=
    (hev.fderiv (𝕜 := ℝ)).fderiv_eq
  have hE := ContDiffAt.fderiv_fderiv_clm_comp_comp_apply ℝ
    (ContinuousLinearMap.id ℝ (FineField ι A L N K)) ιo (x := 0)
    (f := fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W j Y c.1)
    hR.contDiffAt u δ
  simp only [ContinuousLinearMap.id_apply] at hE
  have hu : ιS (ScaledSup.ofFun S fun l ↦ (u l : A)) = ιF u := by rw [hιS, hιF']; rfl
  have hδ : ιS (ScaledSup.ofFun S fun l ↦ (δ l : A)) = ιF δ := by rw [hιS, hιF']; rfl
  refine (ho _).symm.trans ?_
  rw [← hA, hB, hιS0, hu, hδ, ← hC, ← hD, hE, hιo]

/-- A field on the links is the sum of its coordinates in a basis of the values times the
single-link fields: `u = ∑_{((x, μ), i)} b.repr (u ⟨x, μ⟩) i • δ_{⟨x, μ⟩} (b i)`. -/
theorem eq_sum_repr_smul_single {X V κ : Type*} [Fintype X] [DecidableEq X]
    [AddCommGroup V] [Module ℝ V] [Fintype κ] (b : Module.Basis κ ℝ V)
    (u : LatticeLink X ι → V) :
    u = ∑ p : (X × ι) × κ, b.repr (u ⟨p.1.1, p.1.2⟩) p.2 •
      (Pi.single (⟨p.1.1, p.1.2⟩ : LatticeLink X ι) (b p.2) : LatticeLink X ι → V) := by
  funext l
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (l.site, l.dir) fun x hx ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : l ≠ (⟨x.1, x.2⟩ : LatticeLink X ι) := fun h ↦ hx (by rw [h])
    rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]]
  simp only [Pi.smul_apply, Pi.single_eq_same]
  exact (b.sum_repr (u l)).symm

omit [Fintype ι] [LinearOrder ι] in
/-- **The second derivative of a real row on a finite sum, twice**:
`D²g(0) (∑ r_p e_p) (∑ r_q e_q) = ∑_p ∑_q r_p r_q D²g(0) e_p e_q`. -/
theorem fderiv_fderiv_apply_sum_smul_sum_smul {L N K : ℕ} {σ : Type*} [Fintype σ]
    (g : FineField ι A L N K → selfAdjoint A) (r : σ → ℝ) (e : σ → FineField ι A L N K) :
    fderiv ℝ (fderiv ℝ g) 0 (∑ p, r p • e p) (∑ q, r q • e q) =
      ∑ p, ∑ q, (r p * r q) • fderiv ℝ (fderiv ℝ g) 0 (e p) (e q) := by
  rw [map_sum (fderiv ℝ (fderiv ℝ g) 0), _root_.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, _root_.smul_apply, map_sum (fderiv ℝ (fderiv ℝ g) 0 (e p)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, smul_smul]

/-- **The row of a retained bond read at its bond of the levels** (`retainedLevelBond`): the
level `K - (K - j)` is `j` and the link `towerIndex j (towerCorner j c₋)` is `c₋`, so the second
derivative of the real row `Q_c` is the same. -/
theorem fderiv_fderiv_towerNewCoord_retainedLevelBond {L N K Mc : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (s : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (e e' : FineField ι A L N K) :
    fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord F W
        (K - ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ)) Y
        ⟨towerIndex L N K (K - ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ))
          (retainedLevelBond hΩ s.1 s.2).1.1.2, (retainedLevelBond hΩ s.1 s.2).1.2⟩)) 0 e e' =
      fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord F W s.1 Y s.2.1)) 0 e e' := by
  obtain ⟨j, c⟩ := s
  have hj : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
  let g (i : ℕ) : selfAdjoint A := fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
    towerNewCoord F W i Y ⟨towerIndex L N K i (towerCorner L N K j c.1.site), c.1.dir⟩)) 0 e e'
  have hg : g (K - (K - j)) = g j := congrArg g (Nat.sub_sub_self hj)
  simpa only [g, towerIndex_towerCorner hj, retainedLevelBond] using hg

/-- **The current pairing of the second jet through a lift is the second-jet form of the
multiplier from the current** (CMP 102 (1985), 277, (79): `⟨H C^{(2)}(A′), J⟩` as a quadratic form
of `A′`; CMP 99 (1985), 389, (3.128)–(3.136)): if the rows of `y` are the second jets
`D²Q_c(0) u u` of the real rows at a Hermitian field `u`, then `Re J (H y) = Re ⟨v, Ξ v⟩` for the
coordinates `v` of `u` and the matrix `Ξ` of the second jets at the multiplier
`φ_{(c, i)} = Re J (H δ_p (b i))` on the bond `c` of the levels of the retained row `p`, `0` on
the other bonds. -/
theorem re_apply_toFun_eq_re_star_dotProduct_secondJet_mulVec [FiniteDimensional ℂ A]
    {κ P : Type*} [Fintype κ] [Fintype P]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) (u : FineField ι A L N K)
    (y : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (hy : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j), y j c =
      ((fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W j Y c.1)) 0 u u : selfAdjoint A) : A))
    (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ)
    (hφm : ∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      if retainedLevelBond hΩ s.1 s.2 = c then (J (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩))).re else 0 : ℝ) : ℂ))
    (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hΞ : Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ))) :
    (J (ScaledSup.toFun (H y))).re =
      RCLike.re (star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
          (Ξ *ᵥ fun r ↦ ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ))) := by
  obtain ⟨vr, hvr⟩ : ∃ vr : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ,
      vr = fun r ↦ b.repr (u ⟨r.1.1, r.1.2⟩) r.2 := ⟨_, rfl⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → κ → ℝ,
      φ' = fun s i ↦ (J (ScaledSup.toFun (H fun j c' ↦ (Pi.single s (b i : A) :
        (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩))).re := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → κ →
      (((ι → ZMod (towerSize L N K)) × ι) × κ) → (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℝ,
      X = fun s i p q ↦ b.repr (fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W s.1 Y s.2.1)) 0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2))
          (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i := ⟨_, rfl⟩
  -- the left side, row by row
  have hL : (J (ScaledSup.toFun (H y))).re =
      ∑ s, ∑ i, ∑ p, ∑ q, vr p * (φ' s i * X s i p q) * vr q := by
    rw [re_apply_toFun_eq_sum_repr_mul_re_apply_toFun_single b S H J y fun s ↦ by
      rw [hy]
      exact (fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W s.1 Y s.2.1)) 0 u u).2]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : b.repr (realPart (y s.1 s.2)) i = ∑ p, ∑ q, vr p * vr q * X s i p q := by
      rw [hy, selfAdjoint.realPart_coe]
      conv_lhs => rw [eq_sum_repr_smul_single b u]
      rw [fderiv_fderiv_apply_sum_smul_sum_smul (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W s.1 Y s.2.1), map_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hX, hvr]
    rw [hrow, hφ', Finset.sum_mul]
    beta_reduce
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hφm' : ∀ c i, φm c i = ∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      if retainedLevelBond hΩ s.1 s.2 = c then ((φ' s i : ℝ) : ℂ) else 0 := by
    intro c i
    rw [hφm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · rw [hφ']
    · exact Complex.ofReal_zero
  -- the entries of `Ξ`
  have hΞpq : ∀ p q, Ξ p q = ((∑ s, ∑ i, φ' s i * X s i p q : ℝ) : ℂ) := by
    intro p q
    rw [hΞ, Matrix.of_apply]
    simp only [hφm', Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ i : κ, (∑ c, ∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        if retainedLevelBond hΩ s.1 s.2 = c then ((φ' s i : ℝ) : ℂ) *
          ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ) else 0) = ∑ s, ((φ' s i * X s i p q : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), Complex.ofReal_mul, hX]
      beta_reduce
      rw [fderiv_fderiv_towerNewCoord_retainedLevelBond hΩ]
    simp only [h1]
    push_cast
    exact Finset.sum_comm
  -- the right side
  have hv : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = fun r ↦ (vr r : ℂ) := by rw [hvr]
  have hR : star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (vr r : ℂ)) ⬝ᵥ
      (Ξ *ᵥ fun r ↦ (vr r : ℂ)) =
      ((∑ p, ∑ q, ∑ s, ∑ i, vr p * (φ' s i * X s i p q) * vr q : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, hΞpq, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hswap : ∑ p, ∑ q, ∑ s, ∑ i, vr p * (φ' s i * X s i p q) * vr q =
      ∑ s, ∑ i, ∑ p, ∑ q, vr p * (φ' s i * X s i p q) * vr q := by
    calc ∑ p, ∑ q, ∑ s, ∑ i, vr p * (φ' s i * X s i p q) * vr q =
          ∑ p, ∑ q, ∑ x : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
            vr p * (φ' x.1 x.2 * X x.1 x.2 p q) * vr q := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ p, ∑ x : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ, ∑ q,
            vr p * (φ' x.1 x.2 * X x.1 x.2 p q) * vr q :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = ∑ x : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ, ∑ p, ∑ q,
            vr p * (φ' x.1 x.2 * X x.1 x.2 p q) * vr q := Finset.sum_comm
      _ = _ := Fintype.sum_prod_type _
  rw [hv, RCLike.re_to_complex, hR, Complex.ofReal_re, hL, hswap]

/-- **The class of the multiplier from the current through a lift**: if `‖J (H δ_p w)‖` is at most
`M s_p^{d-4} ‖w‖`, `s_p = L^{K-j(p)}`, then the multiplier `φ_{(c, i)} = Re J (H δ_p (b i))` on
the bond `c` of the levels of the retained row `p` (`0` on the other bonds) is at most
`M ∑_{i′} ‖b i′‖ (L^d)^{j(c)} / (L^{j(c)})⁴`, the class bound of CMP 99 (1985), 389, (3.128). -/
theorem norm_le_of_norm_apply_toFun_single_le {κ P : Type*} [Fintype κ] [Fintype P]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K Mc : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hcol : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A),
      ‖J (ScaledSup.toFun (H fun j c ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
      M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω) (i : κ) :
    ‖((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      if retainedLevelBond hΩ s.1 s.2 = c then (J (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩))).re else 0 : ℝ) : ℂ)‖ ≤
      (M * ∑ i', ‖(b i' : A)‖) * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hX : 0 ≤ ((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 := by
    positivity
  have hb : 0 ≤ ∑ i', ‖(b i' : A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases h : ∃ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), retainedLevelBond hΩ s.1 s.2 = c
  · obtain ⟨s₀, rfl⟩ := h
    rw [Finset.sum_eq_single s₀
      (fun s _ hs ↦ ite_eq_right fun he ↦ hs (retainedLevelBond_injective hΩ he))
      (fun h ↦ absurd (Finset.mem_univ s₀) h), ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((hcol s₀ (b i)).trans ?_)
    have hc : ((retainedLevelBond hΩ s₀.1 s₀.2).1.1.1 : ℕ) = K - (s₀.1 : ℕ) := rfl
    have hs : ((L : ℝ) ^ (K - (s₀.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) =
        ((L : ℝ) ^ Fintype.card ι) ^ (K - (s₀.1 : ℕ)) / ((L : ℝ) ^ (K - (s₀.1 : ℕ))) ^ 4 := by
      rw [zpow_sub₀ (by positivity), zpow_natCast, zpow_ofNat, pow_right_comm]
    rw [hc, hs]
    have hbi : ‖(b i : A)‖ ≤ ∑ i', ‖(b i' : A)‖ :=
      Finset.single_le_sum (f := fun i' ↦ ‖(b i' : A)‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
    have hX' : 0 ≤ ((L : ℝ) ^ Fintype.card ι) ^ (K - (s₀.1 : ℕ)) /
        ((L : ℝ) ^ (K - (s₀.1 : ℕ))) ^ 4 := by positivity
    calc M * (((L : ℝ) ^ Fintype.card ι) ^ (K - (s₀.1 : ℕ)) /
          ((L : ℝ) ^ (K - (s₀.1 : ℕ))) ^ 4) * ‖(b i : A)‖
        ≤ M * (((L : ℝ) ^ Fintype.card ι) ^ (K - (s₀.1 : ℕ)) /
          ((L : ℝ) ^ (K - (s₀.1 : ℕ))) ^ 4) * ∑ i', ‖(b i' : A)‖ :=
            mul_le_mul_of_nonneg_left hbi (mul_nonneg hM hX')
      _ = _ := by ring
  · rw [Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun he ↦ h ⟨s, he⟩, Complex.ofReal_zero,
      norm_zero]
    exact mul_nonneg (mul_nonneg hM hb) hX

/-- **A positive definite form absorbs the second-jet form on the kernel of the rows**: if
`Δ + D R Dᴴ + Qᴴ W Q - Ξ` is positive definite, `v ≠ 0`, `Q v = 0`, `R Dᴴ v = 0` and the forms of
`Δ_π` and `Δ` agree at `v`, then `Re ⟨v, Ξ v⟩ < Re ⟨v, Δ_π v⟩`. -/
theorem re_star_dotProduct_mulVec_lt_of_posDef_sub {n m r : Type*} [Fintype n] [Fintype m]
    [Fintype r] {Δ Δπ Ξ : Matrix n n ℂ} {D : Matrix n m ℂ} {Rℓ : Matrix m m ℂ}
    {Qb : Matrix r n ℂ} {Wb : Matrix r r ℂ} (hT : (Δ + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb - Ξ).PosDef)
    {v : n → ℂ} (hv0 : v ≠ 0) (hQ : Qb *ᵥ v = 0) (hR : (Rℓ * Dᴴ) *ᵥ v = 0)
    (hπ : star v ⬝ᵥ (Δπ *ᵥ v) = star v ⬝ᵥ (Δ *ᵥ v)) :
    RCLike.re (star v ⬝ᵥ (Ξ *ᵥ v)) < RCLike.re (star v ⬝ᵥ (Δπ *ᵥ v)) := by
  have h := hT.dotProduct_mulVec_pos hv0
  have h1 : (D * Rℓ * Dᴴ) *ᵥ v = 0 := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, hR, mulVec_zero]
  have h2 : (Qbᴴ * Wb * Qb) *ᵥ v = 0 := by
    rw [← mulVec_mulVec, hQ, mulVec_zero]
  rw [sub_mulVec, add_mulVec, add_mulVec, h1, h2, add_zero, add_zero, dotProduct_sub] at h
  have h3 := (Complex.pos_iff.1 h).1
  rw [Complex.sub_re] at h3
  rw [hπ, RCLike.re_to_complex, RCLike.re_to_complex]
  linarith

/-- A matrix with real entries commutes with the conjugation of vectors. -/
theorem mulVec_star_of_map_starRingEnd_eq {m n : Type*} [Fintype n] {M : Matrix m n ℂ}
    (hM : M.map (starRingEnd ℂ) = M) (v : n → ℂ) : M *ᵥ star v = star (M *ᵥ v) := by
  funext i
  simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : star (M i j) = M i j := congrFun (congrFun hM i) j
  rw [h]

omit [LinearOrder ι] in
/-- **The rows as a continuous linear map** (`Module.Basis.equivFunL`): for matrices `M₁`, `M₂` on
the coordinates of the fields of a scaled space there is a continuous linear `G` with
`G x = (M₁ v(x), M₂ v(x))`, `v(x)` the coordinates of `x` in `b.ofSelfAdjoint`. -/
theorem exists_clm_apply_eq_mulVec_prod_mulVec [FiniteDimensional ℂ A] {X κ P m₁ m₂ : Type*}
    [AddCommGroup X] [Fintype X] [Fintype κ] [Fintype P]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (S : ScaledSupData ℂ (LatticeLink X ι) P A)
    (M₁ : Matrix m₁ ((X × ι) × κ) ℂ) (M₂ : Matrix m₂ ((X × ι) × κ) ℂ) :
    ∃ G : ScaledSup S →L[ℂ] (m₁ → ℂ) × (m₂ → ℂ), ∀ x, G x =
      (M₁ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2,
        M₂ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) := by
  let C : ScaledSup S →L[ℂ] (X × ι) × κ → ℂ := ContinuousLinearMap.pi fun r ↦
    (ContinuousLinearMap.proj r.2).comp ((b.ofSelfAdjoint.equivFunL : A →L[ℂ] κ → ℂ).comp
      ((ContinuousLinearMap.proj (⟨r.1.1, r.1.2⟩ : LatticeLink X ι)).comp
        (ScaledSup.equiv S : ScaledSup S →L[ℂ] LatticeLink X ι → A)))
  refine ⟨((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M₁)).comp C).prod
    ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M₂)).comp C), fun x ↦ ?_⟩
  rfl

/-- **The fibres of the averages on the bonds of the levels lie in those of `Φ′(0)`** (CMP 102
(1985), 277, (75): `Lʲ η Q_j A′ = B` on `Λ_j`; CMP 99 (1985), 389, (3.15)–(3.16)): at a background
with the layer bound, if the matrix `Q` of the line sums on the bonds of the levels kills the
coordinates of `B`, then `Φ′(0) B = 0` for the chart `Φ` of the retained rows, whose rows are rows
of `Q` up to the factors `L^{d (K - j)}` (`pow_mul_retainedRowMatrix_apply`). -/
theorem exists_fderiv_structureNewCoordC_eq_zero_of_mulVec_eq_zero_of_layer
    [FiniteDimensional ℂ A] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A) (B : ScaledSup S),
      (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun B ⟨r.1.1, r.1.2⟩) r.2) = 0 →
      fderiv ℂ (fun Z : ScaledSup S ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 B = 0 :=
    by
  obtain ⟨α₀, hα₀, ν₁, ϱ₀, HF⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, ν₁, ϱ₀, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb P _ S B hB ↦ ?_⟩
  rw [HF N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW P S B]
  funext j c
  -- the coordinates of a block-sum average of a field of level `K`
  have key : ∀ x : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A, ∀ i : κ,
      (((levelBasis b j).repr (towerBlockSumAverage contourFamily W j x) (c.1, i) : ℝ) : ℂ) =
        ∑ c' : levelCoordIndex ι κ L N K, (LinearMap.toMatrix (levelBasis b K) (levelBasis b j)
          (towerBlockSumAverage contourFamily W j) (c.1, i) c' : ℂ) *
            (b.repr (x c'.1) c'.2 : ℂ) := by
    intro x i
    rw [← LinearMap.toMatrix_mulVec_repr (levelBasis b K) (levelBasis b j)]
    simp only [mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, levelBasis_repr_apply]
  -- the row `(j, c)` of `Q B` is `L^{d (K - j)}` times that of the retained rows
  have hrow : ∀ i : κ,
      (((levelBasis b j).repr (towerBlockSumAverage contourFamily W j
          (fun l ↦ realPart (ScaledSup.toFun B l))) (c.1, i) : ℝ) : ℂ) +
        Complex.I * (((levelBasis b j).repr (towerBlockSumAverage contourFamily W j
          (fun l ↦ imaginaryPart (ScaledSup.toFun B l))) (c.1, i) : ℝ) : ℂ) = 0 := by
    intro i
    have hL0 : (L : ℂ) ^ (Fintype.card ι * (K - (j : ℕ))) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
    refine (mul_eq_zero.1 ?_).resolve_left hL0
    refine Eq.trans ?_ (congrFun hB (retainedLevelBond hΩ j c, i))
    rw [key, key, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, mulVec, dotProduct,
      ← (LatticeLink.equivProd.prodCongr (Equiv.refl κ)).sum_comp]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have h1 := pow_mul_retainedRowMatrix_apply hΩ b W Qb hQb (⟨j, c⟩, i) c'
    rw [retainedRowMatrix_apply] at h1
    dsimp only at h1
    change _ = Qb (retainedLevelBond hΩ j c, i) ((c'.1.site, c'.1.dir), c'.2) *
      b.ofSelfAdjoint.repr (ScaledSup.toFun B c'.1) c'.2
    rw [← h1, Module.Basis.ofSelfAdjoint_repr_apply]
    ring
  have hre : towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun B l)) c.1 =
      0 := by
    refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
    have h := congrArg Complex.re (hrow i)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at h
    rw [levelBasis_repr_apply] at h
    exact h.trans (by rw [map_zero, Finsupp.zero_apply])
  have him : towerBlockSumAverage contourFamily W j
      (fun l ↦ imaginaryPart (ScaledSup.toFun B l)) c.1 = 0 := by
    refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
    have h := congrArg Complex.im (hrow i)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at h
    rw [levelBasis_repr_apply] at h
    exact h.trans (by rw [map_zero, Finsupp.zero_apply])
  rw [hre, him, ZeroMemClass.coe_zero, smul_zero, add_zero, Pi.zero_apply, Pi.zero_apply]

/-- info:
'LatticeGauge.Multiscale.apply_toFun_eq_sum_repr_mul_apply_toFun_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms apply_toFun_eq_sum_repr_mul_apply_toFun_single

/-- info:
'LatticeGauge.Multiscale.re_apply_toFun_eq_sum_repr_mul_re_apply_toFun_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms re_apply_toFun_eq_sum_repr_mul_re_apply_toFun_single

/-- info:
'LatticeGauge.Multiscale.exists_fderiv_fderiv_structureNewCoordC_apply_eq_coe_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fderiv_fderiv_structureNewCoordC_apply_eq_coe_of_layer

/-- info:
'LatticeGauge.Multiscale.eq_sum_repr_smul_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_sum_repr_smul_single

/-- info:
'LatticeGauge.Multiscale.fderiv_fderiv_apply_sum_smul_sum_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_fderiv_apply_sum_smul_sum_smul

/-- info:
'LatticeGauge.Multiscale.fderiv_fderiv_towerNewCoord_retainedLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_fderiv_towerNewCoord_retainedLevelBond

/-- info:
'LatticeGauge.Multiscale.re_apply_toFun_eq_re_star_dotProduct_secondJet_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms re_apply_toFun_eq_re_star_dotProduct_secondJet_mulVec

/-- info:
'LatticeGauge.Multiscale.norm_le_of_norm_apply_toFun_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_of_norm_apply_toFun_single_le

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_mulVec_lt_of_posDef_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms re_star_dotProduct_mulVec_lt_of_posDef_sub

/-- info:
'LatticeGauge.Multiscale.mulVec_star_of_map_starRingEnd_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulVec_star_of_map_starRingEnd_eq

/-- info:
'LatticeGauge.Multiscale.exists_clm_apply_eq_mulVec_prod_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_clm_apply_eq_mulVec_prod_mulVec

/-- info:
'LatticeGauge.Multiscale.exists_fderiv_structureNewCoordC_eq_zero_of_mulVec_eq_zero_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fderiv_structureNewCoordC_eq_zero_of_mulVec_eq_zero_of_layer

end LatticeGauge.Multiscale
