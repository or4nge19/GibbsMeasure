/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Basic
public import GibbsMeasure.Model.LatticeGauge.FlatHessian
public import GibbsMeasure.Model.LatticeGauge.CurlNorm
public import GibbsMeasure.Model.LatticeGauge.Abelian.BoxPoincare
public import GibbsMeasure.Model.LatticeGauge.OneFormSliceLocal

/-!
# Module-valued lattice curls are cubical coboundaries

The bridges identify the self-adjoint, complex, additive-group and torus coordinate curls
with the single cubical differential through the existing cell equivalences.
-/

@[expose] public section

open CubicalCochain

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [CStarAlgebra A]

omit [Fintype ι] in
/-- The Lie-algebra-valued flat curl is the cubical differential. -/
theorem flatCurl_eq_coboundary (e : ι → X) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    flatCurl e Y p = coboundary e 1
      (Y ∘ LatticeLink.equivCubicalCell.symm) p.equivCubicalCell :=
  rfl

omit [Fintype ι] in
/-- The complex curl obtained from path generators is the cubical differential. -/
theorem curlC_eq_coboundary (e : ι → X) (Y : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    curlC e Y p = coboundary e 1
      (Y ∘ LatticeLink.equivCubicalCell.symm) p.equivCubicalCell := rfl

omit [Fintype ι] in
/-- The linear curl has the cubical differential as its underlying function. -/
theorem curlLinear_eq_coboundary (e : ι → X) (Y : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    curlLinear e Y p = coboundary e 1
      (Y ∘ LatticeLink.equivCubicalCell.symm) p.equivCubicalCell :=
  curlC_eq_coboundary e Y p

/-- The continuous curl has the cubical differential as its underlying function. -/
theorem curlCLM_eq_coboundary [Fintype X] (e : ι → X) (Y : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    curlCLM e Y p = coboundary e 1
      (Y ∘ LatticeLink.equivCubicalCell.symm) p.equivCubicalCell :=
  curlC_eq_coboundary e Y p

omit [Fintype ι] in
/-- The additive-group-valued box curl is the cubical differential over the integers. -/
theorem Abelian.linkCurl_eq_coboundary {F : Type*} [AddCommGroup F]
    (Y : LatticeLink (ι → ℤ) ι → F) (p : LatticePlaquette (ι → ℤ) ι) :
    linkCurl Y p = coboundary (Pi.single · 1) 1
      (Y ∘ LatticeLink.equivCubicalCell.symm) p.equivCubicalCell :=
  rfl

omit [Fintype ι] in
/-- The torus curl in direction coordinates is the cubical differential. -/
theorem Multiscale.torusCurl_eq_coboundary {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y : ι → (ι → ZMod n) → E) (p : LatticePlaquette (ι → ZMod n) ι) :
    torusCurl Y p.dir1 p.dir2 p.site = coboundary (Pi.single · 1) 1
      ((fun l : LatticeLink (ι → ZMod n) ι ↦ Y l.dir l.site) ∘
        LatticeLink.equivCubicalCell.symm) p.equivCubicalCell := by
  rw [coboundary_one_apply_equivCubicalCell]
  dsimp [torusCurl]
  abel

end LatticeGauge
