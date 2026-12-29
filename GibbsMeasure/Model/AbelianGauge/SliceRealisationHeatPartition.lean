/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceComplementHeat

/-!
# The complete electric heat in local quotient realisations

The original modulated local heat factors, followed by complementary heat, equal one
all-link Gaussian. Both its diagonal parameter and its character are constructed from
the given link partition, including empty local families and empty blocks.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain

universe u

namespace AbelianGauge

open scoped Classical in
/-- Original local quotient heat and complementary heat are the actual all-link Gaussian.
Local characters are arbitrary; the partition constructs their unique full-link character. -/
theorem list_prod_sliceRealisation_conj_heat_comp_twistedOp
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder K] [Fintype K] [Fintype α] {Λ : α → Type*}
    [∀ i, LinearOrder (Λ i)] [∀ i, Fintype (Λ i)]
    [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
    {e : ι → X} {r q : ℝ} {k : ℕ} {S : α → Type u} [∀ i, Fintype (S i)]
    {S' : Type u} [Fintype S'] [DecidableEq S']
    (emb : ∀ i, Λ i ↪ K) (hr : 0 < r) (φ : (ι → ℤ) → X)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) (hrq : r * q = 2 * Real.pi)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (s' : S' → CubicalCell (ι → ℤ) ι (k + 1))
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ :
        CubicalCell X ι (k + 1))) fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (t : α → ℝ) (ht : ∀ i, 0 < t i) {t' : ℝ} (ht' : 0 < t')
    (β : ∀ i, EuclideanSpace ℝ (S i)) (β' : EuclideanSpace ℝ S') :
    let g := Equiv.ofBijective _ hg
    let b := fun c ↦ Sum.elim (fun σ : Sigma S ↦ t σ.1) (fun _ : S' ↦ t') (g.symm c)
    let ξ := WithLp.toLp 2 fun c ↦ -(2 * Real.pi)⁻¹ *
      Sum.elim (fun σ : Sigma S ↦ β σ.1 σ.2) (fun σ : S' ↦ β' σ) (g.symm c)
    (l.map fun i ↦ sliceRealisation e K hr φ (s i) (emb i) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (Λ i))) (β i) *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (Λ i)))
          (Lp.heatSymbol (V := EuclideanSpace ℝ (S i))
            (EuclideanSpace ℂ (Finset (Λ i))) (t i) (ht i).le) *
        Lp.weyl (EuclideanSpace ℂ (Finset (Λ i))) (-β i))).prod *
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
        Matrix.gaussianKernel (t' • 1) 0 (-v).ofLp)
        (sliceElectric e (Finset K) hr (linkExtension φ s')) (-(2 * Real.pi)⁻¹ • β') =
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
        Matrix.gaussianKernel (Matrix.diagonal b) 0 v.ofLp)
        (sliceElectric e (Finset K) hr
          (WithLp.linearEquiv 2 ℝ (CubicalCell X ι (k + 1) → ℝ)).toLinearMap) ξ := by
  classical
  intro g b ξ
  have hs (i : α) : Function.Injective fun σ ↦ (⟨φ (s i σ).site, (s i σ).dirs⟩ :
      CubicalCell X ι (k + 1)) := by
    intro z w hzw
    have he := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨i, z⟩)
      (a₂ := Sum.inl ⟨i, w⟩) hzw)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hξ (i : α) : linkRead (k + 1) (s i) (fun c ↦ ξ ⟨φ c.site, c.dirs⟩) =
      -(2 * Real.pi)⁻¹ • β i := by
    ext z
    change -(2 * Real.pi)⁻¹ * Sum.elim _ _
      (g.symm (g (Sum.inl ⟨i, z⟩))) = -(2 * Real.pi)⁻¹ * β i z
    rw [g.symm_apply_apply]
    rfl
  have hξ' : linkRead (k + 1) s' (fun c ↦ ξ ⟨φ c.site, c.dirs⟩) =
      -(2 * Real.pi)⁻¹ • β' := by
    ext z
    change -(2 * Real.pi)⁻¹ * Sum.elim _ _
      (g.symm (g (Sum.inr z))) = -(2 * Real.pi)⁻¹ * β' z
    rw [g.symm_apply_apply]
    rfl
  have hneg (A : Type u) [Fintype A] [DecidableEq A] (a : ℝ) :
      (fun v : EuclideanSpace ℝ A ↦ Matrix.gaussianKernel (a • 1) 0 (-v).ofLp) =
        fun v ↦ Matrix.gaussianKernel (a • 1) 0 v.ofLp := by
    funext v
    simpa only [neg_zero, WithLp.ofLp_neg] using
      Matrix.gaussianKernel_neg_neg (a • 1) (0 : A → ℂ) v.ofLp
  let H := Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K))
  let F (i : α) : H →L[ℂ] H := sliceRealisation e K hr φ (s i) (emb i) q
    (Lp.weyl (EuclideanSpace ℂ (Finset (Λ i))) (β i) *
      Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (Λ i)))
        (Lp.heatSymbol (V := EuclideanSpace ℝ (S i))
          (EuclideanSpace ℂ (Finset (Λ i))) (t i) (ht i).le) *
      Lp.weyl (EuclideanSpace ℂ (Finset (Λ i))) (-β i))
  let E (i : α) : H →L[ℂ] H := Lp.twistedOp volume
    (fun v : EuclideanSpace ℝ (S i) ↦ Matrix.gaussianKernel (t i • 1) 0 v.ofLp)
    (sliceElectric e (Finset K) hr (linkExtension φ (s i))) (-(2 * Real.pi)⁻¹ • β i)
  have hlocal (i : α) : F i = E i :=
    (sliceRealisation_conj_heat (emb i) hr hφ (hs i) hrq (ht i) (β i)).trans
      (congrArg (fun f : EuclideanSpace ℝ (S i) → ℂ ↦ Lp.twistedOp volume f
        (sliceElectric e (Finset K) hr (linkExtension φ (s i)))
        (-(2 * Real.pi)⁻¹ • β i)) (hneg (S i) (t i)))
  have hF : (l.map F).prod = (l.map E).prod :=
    congrArg List.prod (List.map_congr_left fun i _ ↦ hlocal i)
  have hc := congrArg (fun f : EuclideanSpace ℝ S' → ℂ ↦ Lp.twistedOp volume f
    (sliceElectric e (Finset K) hr (linkExtension φ s')) (-(2 * Real.pi)⁻¹ • β'))
      (hneg S' t')
  have hp := list_prod_twistedOp_linkExtension_gaussianKernel_smul_one_comp
    (e := e) (I := Finset K) hr φ s s' hg l hl t ht ht' ξ
  simp only [hξ, hξ'] at hp
  exact (congrArg₂ (fun A B : H →L[ℂ] H ↦ A * B) hF hc).trans hp

end AbelianGauge
