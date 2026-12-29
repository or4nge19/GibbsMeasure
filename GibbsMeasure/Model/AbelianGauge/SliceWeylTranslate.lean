/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceLocalNorm
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback.Composition
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra.GaugeGrading

/-!
# Translation of local Weyl algebras

Moving every link and charged mode by the same lattice vector preserves the local
Weyl algebra as an actual star subalgebra of its original labelled Hilbert space.
Thus one operator and one Gaussian presentation serve all translated supports: the integer charges
of its exponents persist (`hasIntegerCharge_translate`).
The result holds for every cochain degree and every lattice dimension.
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain MeasureTheory

namespace AbelianGauge

variable {ι Λ S : Type*} [LinearOrder ι] [LinearOrder Λ] [Fintype Λ]
  [Fintype S] (k : ℕ) (q : ℝ) (site : Λ → CubicalCell (ι → ℤ) ι k) (c : Λ → ℤ)
  (s : S → CubicalCell (ι → ℤ) ι (k + 1)) (v : ι → ℤ)

omit [LinearOrder ι] in
/-- Moving the charged modes pulls back the gauge parameter by the same translation. -/
theorem fockGauge_translate (a : CubicalCell (ι → ℤ) ι k → ℝ) :
    fockGauge q (fun l ↦ ⟨(site l).site + v, (site l).dirs⟩) c a =
      fockGauge q site c (fun σ ↦ a ⟨σ.site + v, σ.dirs⟩) := rfl

omit [Fintype S] in
/-- The gradient on translated links is the original gradient of the translated parameter. -/
theorem linkCoboundary_translate (a : CubicalCell (ι → ℤ) ι k → ℝ) :
    linkCoboundary k (fun σ ↦ ⟨(s σ).site + v, (s σ).dirs⟩) a =
      linkCoboundary k s (fun σ ↦ a ⟨σ.site + v, σ.dirs⟩) := by
  change linkRead (k + 1) _ (coboundary _ k a) =
    linkRead (k + 1) s (coboundary _ k (fun σ ↦ a ⟨σ.site + v, σ.dirs⟩))
  rw [coboundary_comp_map_add_step (fun x ↦ x + v)
    (fun x i ↦ add_right_comm x (Pi.single i 1) v)]
  rfl

/-- Translating links and modes preserves every homogeneous Fock subspace. -/
theorem gaugeGrading_local_translate (δ : EuclideanSpace ℝ S) :
    gaugeGrading (fockGauge q (fun l ↦ ⟨(site l).site + v, (site l).dirs⟩) c)
        (linkCoboundary k (fun σ ↦ ⟨(s σ).site + v, (s σ).dirs⟩)).toAddMonoidHom δ =
      gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom δ := by
  let f : (CubicalCell (ι → ℤ) ι k → ℝ) →+ (CubicalCell (ι → ℤ) ι k → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (fun σ ↦ ⟨σ.site + v, σ.dirs⟩)).toAddMonoidHom
  have hf : Function.Surjective f := by
    intro a
    refine ⟨fun σ ↦ a ⟨σ.site - v, σ.dirs⟩, ?_⟩
    funext σ
    change a ⟨σ.site + v - v, σ.dirs⟩ = a σ
    rw [add_sub_cancel_right]
  have hd : (linkCoboundary k (fun σ ↦ ⟨(s σ).site + v, (s σ).dirs⟩)).toAddMonoidHom =
      (linkCoboundary k s).toAddMonoidHom.comp f := by
    apply AddMonoidHom.ext
    intro a
    exact linkCoboundary_translate k s v a
  have hu : fockGauge q (fun l ↦ ⟨(site l).site + v, (site l).dirs⟩) c =
      fockGauge q site c ∘ f := rfl
  rw [hu, hd]
  exact gaugeGrading_comp_surjective (fockGauge q site c)
    (linkCoboundary k s).toAddMonoidHom f hf δ

omit [LinearOrder Λ] [Fintype Λ] in
/-- Integer charges of an exponent persist when every link moves by the same lattice vector. -/
theorem hasIntegerCharge_translate {δ : EuclideanSpace ℝ S} (hδ : HasIntegerCharge k q s δ) :
    HasIntegerCharge k q (fun σ ↦ ⟨(s σ).site + v, (s σ).dirs⟩) δ := by
  intro l
  obtain ⟨m, hm⟩ := hδ fun σ ↦ l ⟨σ.site + v, σ.dirs⟩
  refine ⟨m, ?_⟩
  rw [coboundary_comp_map_add_step (fun x ↦ x + v)
    (fun x i ↦ add_right_comm x (Pi.single i 1) v)] at hm
  exact hm

/-- A local Weyl operator belongs to exactly the same algebra after translating its supports.
The link and mode labels, and hence its Hilbert space, operator and norm, are unchanged. -/
theorem localWeylAlgebra_translate :
    localWeylAlgebra k q (fun l ↦ ⟨(site l).site + v, (site l).dirs⟩) c
        (fun σ ↦ ⟨(s σ).site + v, (s σ).dirs⟩) =
      localWeylAlgebra k q site c s := by
  have h := funext (gaugeGrading_local_translate k q site c s v)
  unfold localWeylAlgebra
  simp only [h]

end AbelianGauge
