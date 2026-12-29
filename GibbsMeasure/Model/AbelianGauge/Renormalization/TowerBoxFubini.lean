/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerFluctuationRecursion

/-!
# The Fubini step over the box of the photon tower

The box of the basis coordinates of a tower of `k + 1` levels above `(ℤ/N)^ι` is the product of
the box of its top level and the box of the tower of `k` levels above `(ℤ/L N)^ι`, and the
standard Gaussian of the coordinates is the product of the two standard Gaussians. The carrier
uses this inside the proof of the recursion of the iterated box density
(`AbelianGauge.towerFineDensity_succ`), for one complex integrand. This file states it for an
integrand with values in a real normed space:

* `LatticeGauge.Abelian.mem_towerBox_succ_iff`: a point is in the box of `k + 1` levels iff its
  top coordinates are in `[-q₀, q₀]` and its coordinates below are in the box of the sub-tower
  with the radii `Fin.tail q`. So the radius `q 0` of the family is the radius of the TOP step,
  the one next to the terminal field: by `head_towerFluctOfBasis_succ` its coordinates are those
  of the slice `E₀ z₀` added to `A^min(A)`
  (`LatticeGauge.Abelian.apply_inl_mem_Icc_of_mem_towerBox` is the instance that decides it);
* `LatticeGauge.Abelian.setIntegral_towerBox_succ`: for `f` integrable on the box,
  `∫_{Box_{k+1}} f = ∫_{Box_0} ∫_{Box_k'} f (z₀ ⊔ z')`, where `z₀ ⊔ z'` has the top coordinates
  `z₀` and the coordinates `z'` below, through `towerBasisIndexSuccEquiv`;
  `LatticeGauge.Abelian.setIntegral_towerBox_succ_of_continuousOn` for `f` continuous on the box;
* `LatticeGauge.Abelian.towerFieldOfBasis_sumElim`,
  `LatticeGauge.Abelian.head_towerFluctOfBasis_sumElim`,
  `LatticeGauge.Abelian.tail_towerFluctOfBasis_sumElim`: the tower field and the link
  fluctuations at `z₀ ⊔ z'`.

The recursion `towerFineDensity_succ` of the carrier is the case of the fine weight (a compiled
example at the end of the file). The integrand is not assumed bounded or continuous in the first
statement: integrability on the box is the hypothesis the proof uses.

## References

* [TP1] *Terminal measure and pressure* (`TPM1.tex` of the paper host), §3.1 and the proof of
  Theorem B (eq:term-iterated-density).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- **The box of a tower of `k + 1` levels**: `z` is in the box with the radii `q` iff its top
coordinates are in `[-q 0, q 0]` and its coordinates below the top are in the box of the tower of
`k` levels above `(ℤ/L N)^ι` with the radii `Fin.tail q`. -/
theorem mem_towerBox_succ_iff (k N : ℕ) [NeZero N] (qb : Fin (k + 1) → ℝ)
    (z : TowerBasisIndex ι L κ N (k + 1) → ℝ) :
    z ∈ towerBox ι L (κ := κ) (k + 1) N qb ↔
      (fun c ↦ z (towerBasisIndexSuccEquiv ι L κ k N (.inl c))) ∈
          Set.univ.pi (fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦
            Set.Icc (-qb 0) (qb 0)) ∧
        (fun d ↦ z (towerBasisIndexSuccEquiv ι L κ k N (.inr d))) ∈
          towerBox ι L (κ := κ) k (L * N) (Fin.tail qb) := by
  simp only [towerBox, Set.mem_univ_pi]
  constructor
  · intro h
    exact ⟨fun c ↦ h (towerBasisIndexSuccEquiv ι L κ k N (.inl c)),
      fun d ↦ h (towerBasisIndexSuccEquiv ι L κ k N (.inr d))⟩
  · rintro ⟨h₀, h₁⟩ c
    obtain ⟨d, rfl⟩ := (towerBasisIndexSuccEquiv ι L κ k N).surjective c
    rcases d with c | d
    · exact h₀ c
    · exact h₁ d

omit [Fintype κ] in
/-- **The radius `q 0` is the radius of the top step**: the top coordinates of a point of the box
of `k + 1` levels are in `[-q 0, q 0]`. -/
theorem apply_inl_mem_Icc_of_mem_towerBox (k N : ℕ) [NeZero N] (qb : Fin (k + 1) → ℝ)
    {z : TowerBasisIndex ι L κ N (k + 1) → ℝ} (hz : z ∈ towerBox ι L (κ := κ) (k + 1) N qb)
    (c : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    z (towerBasisIndexSuccEquiv ι L κ k N (.inl c)) ∈ Set.Icc (-qb 0) (qb 0) :=
  ((mem_towerBox_succ_iff k N qb z).1 hz).1 c (Set.mem_univ c)

/-- **The Fubini step over the box of the tower**: for an integrand `f` with values in a real
normed space, integrable on the box of `k + 1` levels above `(ℤ/N)^ι` for the standard Gaussian,
the integral over the box is the integral over the box of the top level (radius `q 0`) of the
integral over the box of the tower of `k` levels above `(ℤ/L N)^ι` (radii `Fin.tail q`), `f`
evaluated at the point with the top coordinates `z₀` and the coordinates `z'` below. -/
theorem setIntegral_towerBox_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k N : ℕ) [NeZero N] (qb : Fin (k + 1) → ℝ)
    {f : (TowerBasisIndex ι L κ N (k + 1) → ℝ) → E}
    (hf : IntegrableOn f (towerBox ι L (κ := κ) (k + 1) N qb)
      (Measure.pi fun _ ↦ gaussianReal 0 1)) :
    ∫ z in towerBox ι L (κ := κ) (k + 1) N qb, f z ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ z₀ in Set.univ.pi fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦
          Set.Icc (-qb 0) (qb 0),
        ∫ z' in towerBox ι L (κ := κ) k (L * N) (Fin.tail qb),
          f (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ k N).symm c))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  classical
  -- the instance of the sum from those of its summands: found at once here, while the search
  -- for the sum itself runs out of the default limits at a general `ι`
  let : Fintype (((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ⊕
      TowerBasisIndex ι L κ (L * N) k) := instFintypeSum _ _
  set e := towerBasisIndexSuccEquiv ι L κ k N
  set Φ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ((ι → ZMod N) × κ ⊕
      NoncentralFace ι L N) ⊕ TowerBasisIndex ι L κ (L * N) k ↦
        ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
  have hΦ : MeasurePreserving Φ ((Measure.pi fun _ ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ ↦ gaussianReal 0 1)) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) e).comp
      (measurePreserving_sumPiEquivProdPi (fun _ ↦ gaussianReal 0 1)).symm
  have hΦ₀ : ∀ p c, Φ p (e (.inl c)) = p.1 c := fun p c ↦
    Equiv.piCongrLeft_sumInl (fun _ ↦ ℝ) e p.1 p.2 c
  have hΦ₁ : ∀ p d, Φ p (e (.inr d)) = p.2 d := fun p d ↦
    Equiv.piCongrLeft_sumInr (fun _ ↦ ℝ) e p.1 p.2 d
  have hΦe : ∀ z₀ z', Φ (z₀, z') = fun c ↦ Sum.elim z₀ z' (e.symm c) := by
    intro z₀ z'
    funext c
    obtain ⟨d, rfl⟩ := e.surjective c
    rw [Equiv.symm_apply_apply]
    rcases d with c | d
    · exact hΦ₀ (z₀, z') c
    · exact hΦ₁ (z₀, z') d
  set box₀ : Set ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ) :=
    Set.univ.pi fun _ ↦ Set.Icc (-qb 0) (qb 0)
  have hmem : ∀ p, Φ p ∈ towerBox ι L (κ := κ) (k + 1) N qb ↔
      p.1 ∈ box₀ ∧ p.2 ∈ towerBox ι L (κ := κ) k (L * N) (Fin.tail qb) := by
    intro p
    simp only [towerBox, box₀, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun c ↦ ?_, fun d ↦ ?_⟩
      · have h' := h (e (.inl c))
        rw [hΦ₀] at h'
        exact h'
      · have h' := h (e (.inr d))
        rw [hΦ₁] at h'
        exact h'
    · rintro ⟨h₀, h₁⟩ c
      obtain ⟨d, rfl⟩ := e.surjective c
      rcases d with c | d
      · rw [hΦ₀]
        exact h₀ c
      · rw [hΦ₁]
        exact h₁ d
  have hbox : MeasurableSet (towerBox ι L (κ := κ) (k + 1) N qb) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hbox₀ : MeasurableSet box₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hint : Integrable ((towerBox ι L (κ := κ) (k + 1) N qb).indicator f)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := hf.integrable_indicator hbox
  have hint' := (hΦ.integrable_comp_emb Φ.measurableEmbedding).2 hint
  have hint'' : Integrable (fun p ↦ (towerBox ι L (κ := κ) (k + 1) N qb).indicator f
      (Φ p)) ((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) :=
    hint'
  rw [← integral_indicator hbox, ← hΦ.integral_comp', integral_prod _ hint'',
    ← integral_indicator hbox₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  by_cases hz₀ : z₀ ∈ box₀
  · have hboxk : MeasurableSet (towerBox ι L (κ := κ) k (L * N) (Fin.tail qb)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    beta_reduce
    rw [Set.indicator_of_mem hz₀, ← integral_indicator hboxk]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
    beta_reduce
    by_cases hz' : z' ∈ towerBox ι L (κ := κ) k (L * N) (Fin.tail qb)
    · rw [Set.indicator_of_mem ((hmem (z₀, z')).2 ⟨hz₀, hz'⟩), Set.indicator_of_mem hz', hΦe]
    · rw [Set.indicator_of_notMem (fun h ↦ hz' ((hmem (z₀, z')).1 h).2),
        Set.indicator_of_notMem hz']
  · beta_reduce
    rw [Set.indicator_of_notMem hz₀]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)).trans
      (integral_zero _ _)
    exact Set.indicator_of_notMem (fun h ↦ hz₀ ((hmem (z₀, z')).1 h).1) _

/-- **The Fubini step over the box of the tower, for a continuous integrand**: the conclusion
of `setIntegral_towerBox_succ` for `f` continuous on the (compact) box. -/
theorem setIntegral_towerBox_succ_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k N : ℕ) [NeZero N] (qb : Fin (k + 1) → ℝ)
    {f : (TowerBasisIndex ι L κ N (k + 1) → ℝ) → E}
    (hf : ContinuousOn f (towerBox ι L (κ := κ) (k + 1) N qb)) :
    ∫ z in towerBox ι L (κ := κ) (k + 1) N qb, f z ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ z₀ in Set.univ.pi fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦
          Set.Icc (-qb 0) (qb 0),
        ∫ z' in towerBox ι L (κ := κ) k (L * N) (Fin.tail qb),
          f (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ k N).symm c))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
  setIntegral_towerBox_succ k N qb
    (hf.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc))

variable (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))

/-- **The tower field at the point with the top coordinates `z₀` and the coordinates `z'`
below**: `A_0^↓(A, z₀ ⊔ z') = A_0^↓(A^min(A) + Sq E₀ z₀, z')`, relabelled
(`towerFieldOfBasis_succ` at the point of `setIntegral_towerBox_succ`). -/
theorem towerFieldOfBasis_sumElim (k N : ℕ) [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (z₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ)
    (z' : TowerBasisIndex ι L κ (L * N) k → ℝ) :
    towerFieldOfBasis ι L b (k + 1) N A
        (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ k N).symm c)) =
      linkTransport (towerSize_succ' k).symm (towerFieldOfBasis ι L b k (L * N)
        (blockMinimizer L N k A + sliceSqrt ι L N k *ᵥ (sliceBasis N b *ᵥ z₀)) z') :=
  towerFieldOfBasis_succ b k N A
    (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ k N).symm c)) z₀ z'
    (fun c ↦ congrArg (Sum.elim z₀ z')
      ((towerBasisIndexSuccEquiv ι L κ k N).symm_apply_apply (.inl c)))
    (fun d ↦ congrArg (Sum.elim z₀ z')
      ((towerBasisIndexSuccEquiv ι L κ k N).symm_apply_apply (.inr d)))

/-- **The top step of the link fluctuations at the point `z₀ ⊔ z'`** is the top slice
`E₀ z₀`. -/
theorem head_towerFluctOfBasis_sumElim (k N : ℕ) [NeZero N]
    (z₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ)
    (z' : TowerBasisIndex ι L κ (L * N) k → ℝ) :
    TowerFluct.head (fun i l ↦ towerFluctOfBasis ι L b (k + 1) N
        (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ k N).symm c)) ⟨i, l⟩ :
        TowerFluct ι L N (k + 1)) = sliceBasis N b *ᵥ z₀ :=
  head_towerFluctOfBasis_succ b k N
    (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ k N).symm c)) z₀
    (fun c ↦ congrArg (Sum.elim z₀ z')
      ((towerBasisIndexSuccEquiv ι L κ k N).symm_apply_apply (.inl c)))

/-- **The steps below the top of the link fluctuations at the point `z₀ ⊔ z'`** are the link
fluctuations of `z'` on the tower above `(ℤ/L N)^ι`. -/
theorem tail_towerFluctOfBasis_sumElim (k N : ℕ) [NeZero N]
    (z₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ)
    (z' : TowerBasisIndex ι L κ (L * N) k → ℝ) :
    TowerFluct.tail (fun i l ↦ towerFluctOfBasis ι L b (k + 1) N
        (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ k N).symm c)) ⟨i, l⟩ :
        TowerFluct ι L N (k + 1)) =
      fun i l ↦ towerFluctOfBasis ι L b k (L * N) z' ⟨i, l⟩ :=
  tail_towerFluctOfBasis_succ b k N
    (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv ι L κ k N).symm c)) z'
    (fun d ↦ congrArg (Sum.elim z₀ z')
      ((towerBasisIndexSuccEquiv ι L κ k N).symm_apply_apply (.inr d)))

/-- A compiled instance at an integrand that is constant neither in a top coordinate nor in a
coordinate below: for the product of one top coordinate and one coordinate below, the integral
over the box of `k + 1` levels is the iterated integral of `z₀(c₀) z'(d₀)`, the top coordinate
over `[-q 0, q 0]`. -/
example (k N : ℕ) [NeZero N] (qb : Fin (k + 1) → ℝ)
    (c₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) (d₀ : TowerBasisIndex ι L κ (L * N) k) :
    ∫ z in towerBox ι L (κ := κ) (k + 1) N qb,
        z (towerBasisIndexSuccEquiv ι L κ k N (.inl c₀)) *
          z (towerBasisIndexSuccEquiv ι L κ k N (.inr d₀))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ z₀ in Set.univ.pi fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦
          Set.Icc (-qb 0) (qb 0),
        ∫ z' in towerBox ι L (κ := κ) k (L * N) (Fin.tail qb), z₀ c₀ * z' d₀
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hc : Continuous fun z : TowerBasisIndex ι L κ N (k + 1) → ℝ ↦
      z (towerBasisIndexSuccEquiv ι L κ k N (.inl c₀)) *
        z (towerBasisIndexSuccEquiv ι L κ k N (.inr d₀)) :=
    (continuous_apply _).mul (continuous_apply _)
  have h := setIntegral_towerBox_succ_of_continuousOn k N qb hc.continuousOn
  simpa only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using h

end LatticeGauge.Abelian

namespace AbelianGauge

section Recursion

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))

/-- The recursion of the iterated box density of the carrier (`towerFineDensity_succ`, the same
statement) is the case of `setIntegral_towerBox_succ_of_continuousOn` at the fine weight of the
tower field: a complex integrand, continuous in the basis coordinates. -/
example (k N : ℕ) [NeZero N] (qb : Fin (k + 1) → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N (k + 1))) (Fin (n + 1)) → ℂ)
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) :
    towerFineDensity L γ w ρ b (k + 1) N qb εv q M m a A =
      ∫ z₀ in Set.univ.pi fun _ ↦ Set.Icc (-qb 0) (qb 0),
        towerFineDensity L γ w ρ b k (L * N) (Fin.tail qb) εv q M m (towerSize_succ' k ▸ a)
          (blockMinimizer L N k A + sliceSqrt (Fin (n + 1)) L N k *ᵥ (sliceBasis N b *ᵥ z₀))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hf : Continuous fun z : TowerBasisIndex (Fin (n + 1)) L κ N (k + 1) → ℝ ↦
      fineWeight (ZMod.torusCast (towerSize L N (k + 1))) γ w ρ εv q M m
        ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b (k + 1) N A z l : ℂ)) + a) :=
    (continuous_fineWeight _ γ w ρ εv q M m).comp ((continuous_pi fun l ↦
      Complex.continuous_ofReal.comp ((continuous_apply l).comp
        (continuous_towerFieldOfBasis b (k + 1) N A))).add continuous_const)
  have hpt : ∀ (z₀ : (Fin (n + 1) → ZMod N) × κ ⊕ NoncentralFace (Fin (n + 1)) L N → ℝ)
      (z' : TowerBasisIndex (Fin (n + 1)) L κ (L * N) k → ℝ),
      fineWeight (ZMod.torusCast (towerSize L N (k + 1))) γ w ρ εv q M m
        ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b (k + 1) N A
          (fun c ↦ Sum.elim z₀ z'
            ((towerBasisIndexSuccEquiv (Fin (n + 1)) L κ k N).symm c)) l : ℂ)) + a) =
      fineWeight (ZMod.torusCast (towerSize L (L * N) k)) γ w ρ εv q M m
        ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k (L * N) (blockMinimizer L N k A +
          sliceSqrt (Fin (n + 1)) L N k *ᵥ (sliceBasis N b *ᵥ z₀)) z' l : ℂ)) +
          towerSize_succ' k ▸ a) := by
    intro z₀ z'
    rw [towerFieldOfBasis_sumElim b k N A z₀ z']
    exact fineWeight_linkTransport γ w ρ (towerSize_succ' k) εv q M m _ a
  exact (setIntegral_towerBox_succ_of_continuousOn k N qb hf.continuousOn).trans
    (setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun z₀ _ ↦
      setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun z' _ ↦
        hpt z₀ z')

end Recursion

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Abelian.mem_towerBox_succ_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.mem_towerBox_succ_iff

/-- info:
'LatticeGauge.Abelian.setIntegral_towerBox_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.setIntegral_towerBox_succ

/-- info:
'LatticeGauge.Abelian.setIntegral_towerBox_succ_of_continuousOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.setIntegral_towerBox_succ_of_continuousOn

/-- info:
'LatticeGauge.Abelian.towerFieldOfBasis_sumElim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerFieldOfBasis_sumElim

/-- info:
'LatticeGauge.Abelian.head_towerFluctOfBasis_sumElim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.head_towerFluctOfBasis_sumElim

/-- info:
'LatticeGauge.Abelian.tail_towerFluctOfBasis_sumElim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.tail_towerFluctOfBasis_sumElim

/-- info:
'LatticeGauge.Abelian.apply_inl_mem_Icc_of_mem_towerBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.apply_inl_mem_Icc_of_mem_towerBox
