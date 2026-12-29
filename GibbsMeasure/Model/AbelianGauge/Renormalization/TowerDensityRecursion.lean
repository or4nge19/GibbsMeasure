/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservable

/-!
# The recursion of the iterated box density over the levels of the photon tower

The iterated box density of [TP1, eq:term-iterated-density],
`Y(A) = ∫ ∏_{j<k} (1_{Box_j}(ζ_j) dμ_I(ζ_j)) w_N(A_0^↓(A, ζ) + a)` (`towerFineDensity`), satisfies
the one-step recursion of the integrated block step [NL1, eq:rgnl-integrated-step]:

  `Y_{k+1, N}(A) = ∫_{Box_0} dμ_I(ζ₀) Y_{k, L N}(A^min(A) + Sq ζ₀)`

(`towerFineDensity_succ`). The ingredients:
* `towerBasisIndexSuccEquiv`: the basis coordinates of a tower of `k + 1` levels above `(ℤ/N)^ι`
  are those of its top level and those of the tower of `k` levels above `(ℤ/L N)^ι`. The latter
  are relabelled along `towerSize L N (j + 1) = towerSize L (L N) j` (`basisIndexCast`).
* `towerFieldOfBasis_succ`: the downward recursion `A_0^↓` in basis coordinates splits off its
  top step (`towerField_succ`, `linkTransport_sliceBasis_mulVec`).
* `fineWeight_linkTransport`: the fine weight does not see the relabelling of the torus side.
* Fubini over the product of the two coordinate families, whose standard Gaussian is the product
  of the two standard Gaussians (`MeasureTheory.measurePreserving_sumPiEquivProdPi`,
  `MeasureTheory.measurePreserving_piCongrLeft`). The integrand is continuous
  (`continuous_towerFieldOfBasis`) on the compact box.

So TP1's identity `Y_*^x = Y` is the induction on `k` of `towerFineDensity_succ` against the
integrated step (9) of [NL1], with `Y_{0, N}(A) = w_N(A + a)`.

## References

* [TP1] *Terminal measure and pressure* (`TPM1.tex` of the paper host), Theorem B
  (`thm:term-density`), eq:term-iterated-density and its proof.
* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), eq:rgnl-integrated-step.
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]

variable (ι L κ) in
/-- **The relabelling of the basis coordinates of one level** along `M = M'`. -/
def basisIndexCast {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M') :
    ((ι → ZMod M) × κ ⊕ NoncentralFace ι L M) ≃ ((ι → ZMod M') × κ ⊕ NoncentralFace ι L M') := by
  subst h
  exact Equiv.refl _

omit [NeZero L] [Fintype κ] in
theorem basisIndexCast_apply_basisIndexCast {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M')
    (c : (ι → ZMod M') × κ ⊕ NoncentralFace ι L M') :
    basisIndexCast ι L κ h (basisIndexCast ι L κ h.symm c) = c := by
  subst h
  rfl

omit [NeZero L] [Fintype κ] in
theorem basisIndexCast_symm_apply_basisIndexCast {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M')
    (c : (ι → ZMod M) × κ ⊕ NoncentralFace ι L M) :
    basisIndexCast ι L κ h.symm (basisIndexCast ι L κ h c) = c := by
  subst h
  rfl

/-- **Relabelling the side commutes with the basis of the fluctuation space**. -/
theorem linkTransport_sliceBasis_mulVec (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M') (h' : L * M = L * M')
    (v : (ι → ZMod M) × κ ⊕ NoncentralFace ι L M → ℝ) :
    linkTransport h' (sliceBasis M b *ᵥ v) =
      sliceBasis M' b *ᵥ (v ∘ basisIndexCast ι L κ h.symm) := by
  subst h
  rfl

variable (ι L κ) in
/-- **The basis coordinates of a tower of `k + 1` levels** above `(ℤ/N)^ι` are those of its top
level and those of the tower of `k` levels above `(ℤ/L N)^ι`. -/
def towerBasisIndexSuccEquiv (k N : ℕ) [NeZero N] :
    ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ⊕ TowerBasisIndex ι L κ (L * N) k ≃
      TowerBasisIndex ι L κ N (k + 1) where
  toFun
    | .inl c => ⟨0, c⟩
    | .inr c => ⟨c.1.succ, basisIndexCast ι L κ (towerSize_succ' c.1).symm c.2⟩
  invFun c := Fin.cases (motive := fun i : Fin (k + 1) ↦
      ((ι → ZMod (towerSize L N i)) × κ ⊕ NoncentralFace ι L (towerSize L N i)) →
        ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ⊕ TowerBasisIndex ι L κ (L * N) k)
      (fun c ↦ .inl c) (fun j c ↦ .inr ⟨j, basisIndexCast ι L κ (towerSize_succ' j) c⟩) c.1 c.2
  left_inv := by
    rintro (c | ⟨j, c⟩)
    · rfl
    · simp only [Fin.cases_succ, basisIndexCast_apply_basisIndexCast]
  right_inv := by
    rintro ⟨i, c⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp only [Fin.cases_succ, basisIndexCast_symm_apply_basisIndexCast]

variable (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))

/-- **The downward recursion splits off its top step** in basis coordinates: if `z` has the top
coordinates `z₀` and the coordinates `z'` below, then
`A_0^↓(A, z) = A_0^↓(A^min(A) + Sq E₀ z₀, z')`, relabelled. -/
theorem towerFieldOfBasis_succ (k N : ℕ) [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (z : TowerBasisIndex ι L κ N (k + 1) → ℝ) (z₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ)
    (z' : TowerBasisIndex ι L κ (L * N) k → ℝ)
    (h₀ : ∀ c, z (towerBasisIndexSuccEquiv ι L κ k N (.inl c)) = z₀ c)
    (h₁ : ∀ d, z (towerBasisIndexSuccEquiv ι L κ k N (.inr d)) = z' d) :
    towerFieldOfBasis ι L b (k + 1) N A z =
      linkTransport (towerSize_succ' k).symm (towerFieldOfBasis ι L b k (L * N)
        (blockMinimizer L N k A + sliceSqrt ι L N k *ᵥ (sliceBasis N b *ᵥ z₀)) z') := by
  rw [towerFieldOfBasis, towerFieldOfFluct, towerField_succ]
  congr 2
  · congr 2
    funext l
    simp only [TowerFluct.head, towerFluctOfBasis]
    congr 1
    funext c
    exact h₀ c
  · funext i l
    simp only [TowerFluct.tail, towerFluctOfBasis]
    have key := linkTransport_sliceBasis_mulVec b (towerSize_succ' (L := L) (N := N) i)
      (towerSize_succ' (L := L) (N := N) (i + 1)) (fun c ↦ z ⟨i.succ, c⟩)
    refine (congrFun key l).trans ?_
    congr 1
    funext c
    exact h₁ ⟨i, c⟩

end LatticeGauge.Abelian

namespace AbelianGauge

section Recursion

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The fine weight does not see the relabelling of the torus side.** -/
theorem fineWeight_linkTransport {S S' : ℕ} [NeZero S] [NeZero S'] (h : S = S') (εv q M m : ℝ)
    (F : LatticeLink (Fin (n + 1) → ZMod S') (Fin (n + 1)) → ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod S) (Fin (n + 1)) → ℂ) :
    fineWeight (ZMod.torusCast S) γ w ρ εv q M m
        ((fun l ↦ (linkTransport h.symm F l : ℂ)) + a) =
      fineWeight (ZMod.torusCast S') γ w ρ εv q M m ((fun l ↦ (F l : ℂ)) + h ▸ a) := by
  subst h
  rfl

variable {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))

/-- **The tower field is continuous in the basis coordinates** (affine in them). -/
theorem continuous_towerFieldOfBasis (k N : ℕ) [NeZero N]
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) :
    Continuous (towerFieldOfBasis (Fin (n + 1)) L b k N A) := by
  set ζ : (TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ) → TowerFluct (Fin (n + 1)) L N k :=
    fun z i l ↦ towerFluctOfBasis (Fin (n + 1)) L b k N z ⟨i, l⟩
  have hsplit : ∀ z, towerFieldOfBasis (Fin (n + 1)) L b k N A z =
      towerField (Fin (n + 1)) L k N A 0 + towerField (Fin (n + 1)) L k N 0 (ζ z) := by
    intro z
    rw [← towerField_add, add_zero, zero_add]
    rfl
  let f : (TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ) →ₗ[ℝ]
      LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℝ :=
    { toFun := fun z ↦ towerField (Fin (n + 1)) L k N 0 (ζ z)
      map_add' := fun z z' ↦ by
        rw [← towerField_add, add_zero]
        congr 1
        funext i l
        exact congrFun ((towerFluctOfBasisₗ (Fin (n + 1)) L b k N).map_add z z') ⟨i, l⟩
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, ← towerField_smul, smul_zero]
        congr 1
        funext i l
        exact congrFun ((towerFluctOfBasisₗ (Fin (n + 1)) L b k N).map_smul c z) ⟨i, l⟩ }
  have hf : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have : towerFieldOfBasis (Fin (n + 1)) L b k N A = fun z ↦
      towerField (Fin (n + 1)) L k N A 0 + f z := funext hsplit
  rw [this]
  exact continuous_const.add hf

/-- **The recursion of the iterated box density** ([TP1, proof of thm:term-density], the one-step
form of eq:term-iterated-density): the box density of `k + 1` levels above `(ℤ/N)^ι` is the box
integral over the top level of the box density of the `k` levels above `(ℤ/L N)^ι`, at the field
`A^min(A) + Sq E₀ z₀`:
`Y_{k+1, N}(A) = ∫_{Box_0} dμ_I(z₀) Y_{k, L N}(A^min(A) + Sq E₀ z₀)`. -/
theorem towerFineDensity_succ (k N : ℕ) [NeZero N] (qb : Fin (k + 1) → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N (k + 1))) (Fin (n + 1)) → ℂ)
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) :
    towerFineDensity L γ w ρ b (k + 1) N qb εv q M m a A =
      ∫ z₀ in Set.univ.pi fun _ ↦ Set.Icc (-qb 0) (qb 0),
        towerFineDensity L γ w ρ b k (L * N) (Fin.tail qb) εv q M m (towerSize_succ' k ▸ a)
          (blockMinimizer L N k A + sliceSqrt (Fin (n + 1)) L N k *ᵥ (sliceBasis N b *ᵥ z₀))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  classical
  conv_lhs => rw [towerFineDensity]
  set e := towerBasisIndexSuccEquiv (Fin (n + 1)) L κ k N
  set Φ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ((Fin (n + 1) → ZMod N) × κ ⊕
      NoncentralFace (Fin (n + 1)) L N) ⊕ TowerBasisIndex (Fin (n + 1)) L κ (L * N) k ↦
        ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
  have hΦ : MeasurePreserving Φ ((Measure.pi fun _ ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ ↦ gaussianReal 0 1)) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) e).comp
      (measurePreserving_sumPiEquivProdPi (fun _ ↦ gaussianReal 0 1)).symm
  have hΦ₀ : ∀ p c, Φ p (e (.inl c)) = p.1 c := fun p c ↦
    Equiv.piCongrLeft_sumInl (fun _ ↦ ℝ) e p.1 p.2 c
  have hΦ₁ : ∀ p d, Φ p (e (.inr d)) = p.2 d := fun p d ↦
    Equiv.piCongrLeft_sumInr (fun _ ↦ ℝ) e p.1 p.2 d
  set box₀ : Set ((Fin (n + 1) → ZMod N) × κ ⊕ NoncentralFace (Fin (n + 1)) L N → ℝ) :=
    Set.univ.pi fun _ ↦ Set.Icc (-qb 0) (qb 0)
  have hmem : ∀ p, Φ p ∈ towerBox (Fin (n + 1)) L (κ := κ) (k + 1) N qb ↔
      p.1 ∈ box₀ ∧ p.2 ∈ towerBox (Fin (n + 1)) L (κ := κ) k (L * N) (Fin.tail qb) := by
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
  set f : (TowerBasisIndex (Fin (n + 1)) L κ N (k + 1) → ℝ) → ℂ := fun z ↦
    fineWeight (ZMod.torusCast (towerSize L N (k + 1))) γ w ρ εv q M m
      ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b (k + 1) N A z l : ℂ)) + a)
  have hf : Continuous f :=
    (continuous_fineWeight _ γ w ρ εv q M m).comp ((continuous_pi fun l ↦
      Complex.continuous_ofReal.comp ((continuous_apply l).comp
        (continuous_towerFieldOfBasis b (k + 1) N A))).add continuous_const)
  have hbox : MeasurableSet (towerBox (Fin (n + 1)) L (κ := κ) (k + 1) N qb) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hbox₀ : MeasurableSet box₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hint : Integrable ((towerBox (Fin (n + 1)) L (κ := κ) (k + 1) N qb).indicator f)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (hf.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).integrable_indicator hbox
  have hint' := (hΦ.integrable_comp_emb Φ.measurableEmbedding).2 hint
  have hfΦ : ∀ p, f (Φ p) = fineWeight (ZMod.torusCast (towerSize L (L * N) k)) γ w ρ εv q M m
      ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k (L * N) (blockMinimizer L N k A +
        sliceSqrt (Fin (n + 1)) L N k *ᵥ (sliceBasis N b *ᵥ p.1)) p.2 l : ℂ)) +
        towerSize_succ' k ▸ a) := by
    intro p
    simp only [f]
    rw [towerFieldOfBasis_succ b k N A (Φ p) p.1 p.2 (hΦ₀ p) (hΦ₁ p)]
    exact fineWeight_linkTransport γ w ρ (towerSize_succ' k) εv q M m _ a
  have hint'' : Integrable (fun p ↦ (towerBox (Fin (n + 1)) L (κ := κ) (k + 1) N qb).indicator f
      (Φ p)) ((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) :=
    hint'
  rw [← integral_indicator hbox, ← hΦ.integral_comp', integral_prod _ hint'',
    ← integral_indicator hbox₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  by_cases hz₀ : z₀ ∈ box₀
  · have hboxk : MeasurableSet (towerBox (Fin (n + 1)) L (κ := κ) k (L * N) (Fin.tail qb)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    beta_reduce
    rw [Set.indicator_of_mem hz₀, towerFineDensity, ← integral_indicator hboxk]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
    beta_reduce
    by_cases hz' : z' ∈ towerBox (Fin (n + 1)) L (κ := κ) k (L * N) (Fin.tail qb)
    · rw [Set.indicator_of_mem ((hmem (z₀, z')).2 ⟨hz₀, hz'⟩), Set.indicator_of_mem hz', hfΦ]
    · rw [Set.indicator_of_notMem (fun h ↦ hz' ((hmem (z₀, z')).1 h).2),
        Set.indicator_of_notMem hz']
  · beta_reduce
    rw [Set.indicator_of_notMem hz₀]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)).trans
      (integral_zero _ _)
    exact Set.indicator_of_notMem (fun h ↦ hz₀ ((hmem (z₀, z')).1 h).1) _

end Recursion

end AbelianGauge
