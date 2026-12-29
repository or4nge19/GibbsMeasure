/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryElectric
public import GibbsMeasure.Model.AbelianGauge.SliceLocalNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization.Embedding
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.Intertwine

/-!
# Restricting insertions to the crossing modes

The existing signed Fock localisation restricts along an ordered inclusion of modes.
Its action preserves the vacuum on the omitted modes. This applies to the native
link-crossing subtype and the source's actual local mode embeddings.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Matrix
open scoped ENNReal

namespace AbelianGauge

section Localisation

variable {Λ J K : Type*} [LinearOrder Λ] [Fintype Λ] [LinearOrder J] [LinearOrder K]

/-- Ordered mode inclusions preserve every coefficient of signed Fock localisation. -/
theorem fockLocalisation_trans_orderEmbedding (e : Λ ↪ J) (f : J ↪o K)
    (M : Matrix (Finset Λ) (Finset Λ) ℂ) (s t : Finset J) :
    fockLocalisation K (e.trans f.toEmbedding) M
        (s.map f.toEmbedding) (t.map f.toEmbedding) = fockLocalisation J e M s t := by
  have hT : (fockMap (e.trans f.toEmbedding) M).submatrix
      (fun a ↦ a.map f.toEmbedding) (fun a ↦ a.map f.toEmbedding) = fockMap e M := by
    ext a b
    exact fockMap_trans_orderEmbedding e f M a b
  have h1 : (1 : Matrix (Finset K) (Finset K) ℂ).submatrix
      (fun a ↦ a.map f.toEmbedding) (fun a ↦ a.map f.toEmbedding) =
        (1 : Matrix (Finset J) (Finset J) ℂ) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.one_apply,
      (Finset.map_injective f.toEmbedding).eq_iff]
  unfold fockLocalisation
  rw [← Finset.map_map e f.toEmbedding, fockTensor_map_orderEmbedding, hT, h1]

/-- A localisation whose active modes lie in an included mode set cannot create
an occupation outside that set from an included occupation. -/
theorem fockLocalisation_eq_zero_outside_orderEmbedding (e : Λ ↪ J) (f : J ↪o K)
    (M : Matrix (Finset Λ) (Finset Λ) ℂ) (s : Finset K) (t : Finset J)
    (hs : s ∉ Set.range (Finset.mapEmbedding f.toEmbedding).toEmbedding) :
    fockLocalisation K (e.trans f.toEmbedding) M s (t.map f.toEmbedding) = 0 := by
  have hne : s \ Finset.univ.map (e.trans f.toEmbedding) ≠
      t.map f.toEmbedding \ Finset.univ.map (e.trans f.toEmbedding) := by
    intro heq
    have hactive : Finset.univ.map (e.trans f.toEmbedding) ⊆
        (t ∪ Finset.univ.map e).map f.toEmbedding := by
      rw [← Finset.map_map e f.toEmbedding]
      exact Finset.map_subset_map.2 Finset.subset_union_right
    have hsub : s ⊆ (t ∪ Finset.univ.map e).map f.toEmbedding := by
      intro z hz
      by_cases ha : z ∈ Finset.univ.map (e.trans f.toEmbedding)
      · exact hactive ha
      · have ht := heq ▸ Finset.mem_sdiff.2 ⟨hz, ha⟩
        exact Finset.map_subset_map.2 Finset.subset_union_left (Finset.mem_sdiff.1 ht).1
    obtain ⟨a, -, ha⟩ := Finset.subset_map_iff.1 hsub
    exact hs ⟨a, ha.symm⟩
  simp only [fockLocalisation, fockTensor, Matrix.of_apply,
    Matrix.one_apply_ne hne, mul_zero]

end Localisation

section FibreLocalisation

variable {A Λ J K : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  [LinearOrder Λ] [Fintype Λ] [LinearOrder J] [Fintype J] [LinearOrder K] [Fintype K]
  [MeasurableSpace (Finset J)] [MeasurableSingletonClass (Finset J)]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]

/-- Localisation on an included set of modes preserves the existing product L²
subspace with vacuum on the omitted modes. Its restriction is the same localisation. -/
theorem fibreMatrix_fockLocalisation_comp_fibreEmbedding (e : Λ ↪ J) (f : J ↪o K)
    (M : Matrix (Finset Λ) (Finset Λ) ℂ) :
    Lp.fibreMatrix (E := ℂ) (μ := μ) (fockLocalisation K (e.trans f.toEmbedding) M) ∘L
        Lp.fibreEmbedding (Finset.mapEmbedding f.toEmbedding).toEmbedding =
      Lp.fibreEmbedding (𝕜 := ℂ) (μ := μ)
        (Finset.mapEmbedding f.toEmbedding).toEmbedding ∘L
          Lp.fibreMatrix (E := ℂ) (μ := μ) (fockLocalisation J e M) := by
  have hmat : (fockLocalisation K (e.trans f.toEmbedding) M).submatrix
      (Finset.mapEmbedding f.toEmbedding).toEmbedding
      (Finset.mapEmbedding f.toEmbedding).toEmbedding = fockLocalisation J e M := by
    ext s t
    exact fockLocalisation_trans_orderEmbedding e f M s t
  exact (Lp.fibreMatrix_comp_fibreEmbedding
    (μ := μ) (Finset.mapEmbedding f.toEmbedding).toEmbedding _
    (fun s t hs ↦ fockLocalisation_eq_zero_outside_orderEmbedding e f M s t hs)).trans
      (congrArg (fun N ↦ Lp.fibreEmbedding (μ := μ)
    (Finset.mapEmbedding f.toEmbedding).toEmbedding ∘L
      Lp.fibreMatrix (E := ℂ) (μ := μ) N) hmat)

end FibreLocalisation

section SourceModes

variable {J Y spin : Type*} [Fintype Y] [Fintype spin] {n : ℕ}

/-- The source's link-plane local modes belong to the native link-crossing subtype. -/
theorem revLinkModeEmb_mem_link_boundary (c : J ↪ SlabLabel n Y)
    (hc : ∀ j, (c j).2.1.right⁻¹ 0 = 0) (z : J × Fin 2 × spin) :
    (slabLabel (ofLex (revLinkModeEmb c z)).1).1.2.1.right⁻¹ 0 = 0 := by
  change (slabLabel (slabLabel.symm (c z.1, z.2.2))).1.2.1.right⁻¹ 0 = 0
  rw [Equiv.apply_symm_apply]
  exact hc z.1

end SourceModes

section Phase

variable {X ι I J S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [Fintype S]
  {e : ι → X} {r : ℝ} {k : ℕ}

/-- Quotient phases restrict unchanged to every included finite family of fibres. -/
theorem slicePhase_comp_fibreEmbedding (hr : 0 < r) (emb : J ↪ I)
    (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι (k + 1))
    (δ : EuclideanSpace ℝ S) :
    slicePhase e I hr φ s δ ∘L Lp.fibreEmbedding emb =
      Lp.fibreEmbedding emb ∘L slicePhase e J hr φ s δ := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  let m := fun c : Configuration e r (k + 1) ↦ slicePhaseFun e Unit φ s δ (c, ())
  have hm : MemLp m ∞ (volume : Measure (Configuration e r (k + 1))) :=
    Lp.memLp_top_of_norm_le
      ((measurable_slicePhaseFun (I := Unit) hr.ne' φ s δ).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (fun c ↦ (norm_slicePhaseFun φ s δ (c, ())).le)
  exact Lp.mulOfMemLpTop_comp_fst_comp_fibreEmbedding emb m hm

end Phase

section Realisation

variable {X ι Λ J K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder Λ] [Fintype Λ] [LinearOrder J] [Fintype J] [LinearOrder K] [Fintype K]
  [MeasurableSpace (Finset J)] [MeasurableSingletonClass (Finset J)]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] [Fintype S]
  {e : ι → X} {r q : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

/-- Restricting to included modes commutes with the quotient realisation of every
electric modulation of a local Weyl operator. All local and quotient data agree. -/
theorem sliceRealisation_conj_comp_fibreEmbedding (emb : Λ ↪ J) (f : J ↪o K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (β : EuclideanSpace ℝ S) :
    sliceRealisation e K hr φ s (emb.trans f.toEmbedding) q
      (Lp.weyl _ β * x * Lp.weyl _ (-β)) ∘L
        Lp.fibreEmbedding (Finset.mapEmbedding f.toEmbedding).toEmbedding =
      Lp.fibreEmbedding (Finset.mapEmbedding f.toEmbedding).toEmbedding ∘L
        sliceRealisation e J hr φ s emb q (Lp.weyl _ β * x * Lp.weyl _ (-β)) := by
  obtain ⟨n, δ, ν, h, M, hν, hh, hδ, rfl⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hx
  rw [sliceRealisation_conj_eq (emb.trans f.toEmbedding) hr hφ hs hrq hh hδ M β,
    sliceRealisation_conj_eq emb hr hφ hs hrq hh hδ M β]
  ext1 g
  simp only [Lp.weylFibre, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let N := Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e r (k + 1))))
    (fockLocalisation J emb (M j))
  let G := Lp.twistedOp (ν j) (h j)
    (sliceElectric e (Finset J) hr (linkExtension φ s)) (-(2 * Real.pi)⁻¹ • β)
  have hN := DFunLike.congr_fun
    (fibreMatrix_fockLocalisation_comp_fibreEmbedding
      (μ := (volume : Measure (Configuration e r (k + 1)))) emb f (M j)) g
  have hG := DFunLike.congr_fun (twistedOp_sliceElectric_comp_fibreEmbedding hr
    (Finset.mapEmbedding f.toEmbedding).toEmbedding (linkExtension φ s) (hh j)
    (-(2 * Real.pi)⁻¹ • β)) (N g)
  have hW := DFunLike.congr_fun (slicePhase_comp_fibreEmbedding hr
    (Finset.mapEmbedding f.toEmbedding).toEmbedding φ s (δ j)) (G (N g))
  exact (congrArg (fun z ↦ slicePhase e (Finset K) hr φ s (δ j)
    (Lp.twistedOp (ν j) (h j)
      (sliceElectric e (Finset K) hr (linkExtension φ s)) (-(2 * Real.pi)⁻¹ • β) z)) hN).trans
      ((congrArg (slicePhase e (Finset K) hr φ s (δ j)) hG).trans hW)

end Realisation

section BoundaryRealisation

variable {Y J spin S : Type*} [AddCommGroup Y] [Fintype Y] [Fintype spin]
  [LinearOrder (J × Fin 2 × spin)] [Fintype J] [Fintype S] {n : ℕ}
  {e : Fin n → Y} {r q : ℝ} {φ : (Fin n → ℤ) → Y}
  {s : S → CubicalCell (Fin n → ℤ) (Fin n) (0 + 1)}
  [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
  [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
  [MeasurableSpace (Finset {z : SlabIndex spin n Y ×ₗ Fin 2 //
    (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0})]
  [MeasurableSingletonClass (Finset {z : SlabIndex spin n Y ×ₗ Fin 2 //
    (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0})]

/-- The actual link-plane local realisation restricts to the source crossing modes.
The restricted embedding is the existing codomain restriction of `revLinkModeEmb`. -/
theorem sliceRealisation_conj_revLinkModeEmb_comp_boundary (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell Y (Fin n) 1))
    (hrq : r * q = 2 * Real.pi) (cl : J ↪ SlabLabel n Y)
    (hc : ∀ j, (cl j).2.1.right⁻¹ 0 = 0)
    {site : J × Fin 2 × spin → CubicalCell (Fin n → ℤ) (Fin n) 0}
    {charge : J × Fin 2 × spin → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra 0 q site charge s) (β : EuclideanSpace ℝ S) :
    let K := SlabIndex spin n Y ×ₗ Fin 2
    let P := fun z : K ↦ (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0
    let emb := Function.Embedding.codRestrict {z | P z} (revLinkModeEmb (s := spin) cl)
      (revLinkModeEmb_mem_link_boundary (spin := spin) cl hc)
    let inc := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin (n + 1))
    sliceRealisation (k := 0) e K hr φ s (revLinkModeEmb (s := spin) cl) q
      (Lp.weyl _ β * x * Lp.weyl _ (-β)) ∘L Lp.fibreEmbedding inc =
        Lp.fibreEmbedding inc ∘L sliceRealisation (k := 0) e {z // P z} hr φ s emb q
          (Lp.weyl _ β * x * Lp.weyl _ (-β)) := by
  intro K P emb inc
  have hcomp : emb.trans (OrderEmbedding.subtype P).toEmbedding =
      revLinkModeEmb (s := spin) cl := by
    ext z
    rfl
  have key := sliceRealisation_conj_comp_fibreEmbedding (J := {z // P z}) (K := K)
    (e := e) (k := 0)
    (φ := φ) (s := s) emb (OrderEmbedding.subtype P) hr hφ hs hrq hx β
  have hinc : (Finset.mapEmbedding (OrderEmbedding.subtype P).toEmbedding).toEmbedding =
      inc := rfl
  rw [hcomp, hinc] at key
  exact key

end BoundaryRealisation

section BoundaryProduct

variable {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [Fintype spin] {n : ℕ}
  {e : Fin n → Y} {r q : ℝ} {φ : (Fin n → ℤ) → Y}
  [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
  [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
  [MeasurableSpace (Finset {z : SlabIndex spin n Y ×ₗ Fin 2 //
    (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0})]
  [MeasurableSingletonClass (Finset {z : SlabIndex spin n Y ×ₗ Fin 2 //
    (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0})]

/-- Every ordered product of the source's electrically modulated local insertions
restricts to the same ordered product on the actual link-crossing slice space. -/
theorem list_prod_sliceRealisation_conj_comp_boundary
    (J S : α → Type*) [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)] (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (s : ∀ a, S a → CubicalCell (Fin n → ℤ) (Fin n) (0 + 1))
    (hs : ∀ a, Function.Injective fun σ ↦
      (⟨φ (s a σ).site, (s a σ).dirs⟩ : CubicalCell Y (Fin n) (0 + 1)))
    (hrq : r * q = 2 * Real.pi) (cl : ∀ a, J a ↪ SlabLabel n Y)
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (site : ∀ a, J a × Fin 2 × spin → CubicalCell (Fin n → ℤ) (Fin n) 0)
    (charge : ∀ a, J a × Fin 2 × spin → ℤ)
    (x : ∀ a, Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))))
    (hx : ∀ a, x a ∈ localWeylAlgebra 0 q (site a) (charge a) (s a))
    (β : ∀ a, EuclideanSpace ℝ (S a)) (l : List α) :
    let K := SlabIndex spin n Y ×ₗ Fin 2
    let P := fun z : K ↦ (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0
    let emb := fun a ↦ Function.Embedding.codRestrict {z | P z}
      (revLinkModeEmb (s := spin) (cl a)) (revLinkModeEmb_mem_link_boundary (cl a) (hc a))
    let inc := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin (n + 1))
    let A := fun a ↦ sliceRealisation (k := 0) e K hr φ (s a)
      (revLinkModeEmb (s := spin) (cl a)) q (Lp.weyl _ (β a) * x a * Lp.weyl _ (-β a))
    let B := fun a ↦ sliceRealisation (k := 0) e {z // P z} hr φ (s a) (emb a) q
      (Lp.weyl _ (β a) * x a * Lp.weyl _ (-β a))
    (l.map A).prod ∘L Lp.fibreEmbedding inc = Lp.fibreEmbedding inc ∘L (l.map B).prod := by
  intro K P emb inc A B
  have h (a : α) : A a ∘L Lp.fibreEmbedding inc = Lp.fibreEmbedding inc ∘L B a :=
    sliceRealisation_conj_revLinkModeEmb_comp_boundary (e := e) (φ := φ)
      hr hφ (hs a) hrq (cl a) (hc a) (hx a) (β a)
  exact ContinuousLinearMap.list_prod_comp_of_intertwine A B (Lp.fibreEmbedding inc) h l

end BoundaryProduct

end AbelianGauge
