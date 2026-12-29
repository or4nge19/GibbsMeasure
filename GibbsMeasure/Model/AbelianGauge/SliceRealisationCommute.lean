/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryHeatSqrt

/-!
# Electric operators off a local slice support

Every local Weyl element commutes with integrable electric functions on disjoint links.
The local element and both Fourier characters are arbitrary.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain

namespace AbelianGauge

/-- An electric function whose translations vanish on the local links commutes with
the modulated realisation of every local Weyl element. -/
theorem twistedOp_sliceElectric_comp_sliceRealisation_conj
    {X ι Λ K S V : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder Λ] [Fintype Λ] [LinearOrder K] [Fintype K] [Fintype S]
    [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {e : ι → X} {r q : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
    {s : S → CubicalCell (ι → ℤ) ι (k + 1)} (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s)
    (L : V →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ)
    (hL : ∀ t, linkRead (k + 1) s (fun b ↦ L t ⟨φ b.site, b.dirs⟩) = 0)
    {ν : Measure V} {h : V → ℂ} (hh : Integrable h ν) (ξ : V)
    (β : EuclideanSpace ℝ S) :
    Commute (Lp.twistedOp ν h (sliceElectric e (Finset K) hr L) ξ)
      (sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ)) β *
        x * Lp.weyl (EuclideanSpace ℂ (Finset Λ)) (-β))) := by
  classical
  obtain ⟨n, δ, μ, f, M, hμ, hf, hδ, hx⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hx
  rw [hx, sliceRealisation_conj_eq emb hr hφ hs hrq hf hδ M β, Lp.weylFibre]
  let H := Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K))
  let G : H →L[ℂ] H := Lp.twistedOp ν h (sliceElectric e (Finset K) hr L) ξ
  have ht (u : EuclideanSpace ℝ S) :
      Commute (sliceElectric e (Finset K) hr (linkExtension φ s) u) G := by
    refine (Lp.twistedOp_comp_eq_comp_twistedOp hh (norm_sliceElectric_le hr)
      (stronglyMeasurable_inner_sliceElectric hr) (fun v ↦ ?_) ξ).symm
    change (sliceTranslation (Finset K) hr (realShift e r (k + 1) (L v))).val ∘L
      (sliceTranslation (Finset K) hr (realShift e r (k + 1) (linkExtension φ s u))).val = _
    exact (sliceTranslation_comp hr _ _).trans
      ((congrArg (fun z ↦ (sliceTranslation (Finset K) hr z).val) (add_comm _ _)).trans
        (sliceTranslation_comp hr _ _).symm)
  have hphase (j : Fin n) : Commute G (slicePhase e (Finset K) hr φ s (δ j)) :=
    twistedOp_sliceElectric_comp_slicePhase hr hφ hrq (hδ j) hL hh ξ
  have helectric (j : Fin n) : Commute G
      (Lp.twistedOp (μ j) (f j) (sliceElectric e (Finset K) hr (linkExtension φ s))
        (-(2 * Real.pi)⁻¹ • β)) :=
    (Lp.twistedOp_comp_eq_comp_twistedOp (hf j) (norm_sliceElectric_le hr)
      (stronglyMeasurable_inner_sliceElectric hr) (fun u ↦ (ht u).eq) _).symm
  have hmatrix (j : Fin n) : Commute G (Lp.fibreMatrix (fockLocalisation K emb (M j))) :=
    twistedOp_sliceElectric_comp_fibreMatrix hr hh ξ _
  exact Commute.sum_right _ _ _ fun j _ ↦ ((hphase j).mul_right (helectric j)).mul_right
    (hmatrix j)

/-- A product of the original local operators commutes with every integrable electric
function on complementary links. Disjointness discharges the vanishing-translation condition. -/
theorem list_prod_sliceRealisation_conj_comp_twistedOp_of_disjoint
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
    [MeasurableSingletonClass (Finset K)] {Λ S : α → Type*}
    [∀ i, LinearOrder (Λ i)] [∀ i, Fintype (Λ i)] [∀ i, Fintype (S i)]
    {S' : Type*} [Fintype S'] {e : ι → X} {r q : ℝ} {k : ℕ}
    (emb : ∀ i, Λ i ↪ K) (hr : 0 < r) (φ : (ι → ℤ) → X)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (hs : ∀ i, Function.Injective fun σ ↦ (⟨φ (s i σ).site, (s i σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {site : ∀ i, Λ i → CubicalCell (ι → ℤ) ι k} {c : ∀ i, Λ i → ℤ}
    {x : ∀ i, Lp (EuclideanSpace ℂ (Finset (Λ i))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (Λ i))) 2
        (volume : Measure (EuclideanSpace ℝ (S i)))}
    (hx : ∀ i, x i ∈ localWeylAlgebra k q (site i) (c i) (s i))
    (s' : S' → CubicalCell (ι → ℤ) ι (k + 1))
    (hd : ∀ i σ σ', (⟨φ (s i σ).site, (s i σ).dirs⟩ : CubicalCell X ι (k + 1)) ≠
      ⟨φ (s' σ').site, (s' σ').dirs⟩)
    {ν : Measure (EuclideanSpace ℝ S')} {h : EuclideanSpace ℝ S' → ℂ}
    (hh : Integrable h ν) (ξ : EuclideanSpace ℝ S')
    (β : ∀ i, EuclideanSpace ℝ (S i)) (l : List α) :
    Commute (l.map fun i ↦ sliceRealisation e K hr φ (s i) (emb i) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (Λ i))) (β i) * x i *
        Lp.weyl (EuclideanSpace ℂ (Finset (Λ i))) (-β i))).prod
      (Lp.twistedOp ν h (sliceElectric e (Finset K) hr (linkExtension φ s')) ξ) := by
  classical
  refine Commute.list_prod_left _ _ fun A hA ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  refine (twistedOp_sliceElectric_comp_sliceRealisation_conj (emb i) hr hφ (hs i)
    hrq (hx i) (linkExtension φ s') (fun t ↦ ?_) hh ξ (β i)).symm
  simpa only [map_zero, zero_add] using
    linkRead_linkExtension_add (hs i) (hd i) (0 : EuclideanSpace ℝ (S i)) t

end AbelianGauge
