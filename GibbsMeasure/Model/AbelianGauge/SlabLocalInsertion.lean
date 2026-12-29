/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisSlabInsertion

/-!
# The slab insertion of a local observable of the field strength

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4462–4480): the cell observables `G_κ = e^{t O^{τ_{v(κ)}}}` are functions of the curvatures of
the cell `Q_κ`, and the product of those of the cells of one slab is the slab insertion of
`lem:one-step` (L4375–4410). In the carrier a slab insertion is a function of the variables of the
slab (`SlabCellVar`), read on the torus by `readSlab`; an observable of the torus field strength
that depends on finitely many plaquettes, all placed inside the window of one slab, is such an
insertion:

* `AbelianGauge.slabLocalIns`: the insertion `D ↦ Φ (σ ↦ F_D (ι σ))` of an observable `Φ`, `F_D`
  the field strength of the slab variables `D` (`slabField`) and `ι` a placement of the plaquettes
  of the torus in the slab;
* `AbelianGauge.slabLocalIns_readSlab`: if `Φ` depends only on the plaquettes of `U` and every
  `σ ∈ U` is placed in the window of the slab at `s` and read there as `σ`, then
  `Φ (F_p) = slabLocalIns Φ (readSlab s p)` for all torus variables `p`;
* `AbelianGauge.measurable_slabLocalIns`, `AbelianGauge.abs_slabLocalIns_le`: measurability and
  bounds pass to the insertion;
* `AbelianGauge.prod_slabLocalIns_readSlab`: a product of local observables, each placed in one
  slab of a chain, is the product over the slabs of the insertions of their partial products (the
  hypothesis `hYG` of the chain traces and of HOLDER-DUAL);
* `AbelianGauge.slabLocalIns_slabMirrorVar_readSlab`: on the reflected variables of a slab (the odd
  slabs of a fold, `slabMirrorVar`) the insertion is the observable of the reflected torus field
  strength `θ'* F` (the reflected copies of the arrays `𝔑ₐ`, L4534–4555);
* `AbelianGauge.slabLocalIns_readSlab_eval`: the instance at the evaluation at a plaquette of the
  window (the hypotheses are met by every window plaquette).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell

namespace AbelianGauge

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] [LinearOrder ι] [Fintype ι]
  {h : X →+ ℤ} (e : ι → X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) {k : ℕ} (r : ℝ)

/-- **The slab insertion of an observable of the torus field strength**: on the variables `D` of a
slab, the observable `Φ` at the field strength of `D` (`slabField`) placed by `place`. -/
noncomputable def slabLocalIns {o H : ℤ} (place : CubicalCell T ι (k + 1) → CubicalCell X ι (k + 1))
    (Φ : (CubicalCell T ι (k + 1) → ℝ) → ℝ) (D : SlabCellVar e hfin δ ℝ ℤ k o H) : ℝ :=
  Φ fun σ ↦ slabField e hfin δ r D (place σ)

/-- **A local observable read in a slab is its slab insertion** ([LP1] `prop:fold-any-side`,
L4462–4480, the cell observables as slab insertions): if `Φ` depends only on the plaquettes of `U`,
and every `σ ∈ U` is placed by `place` in the window of the slab at `s` and read there as `σ`
(`cellProj π (cellTranslate s (place σ)) = σ`), then `Φ (F_p) = slabLocalIns Φ (readSlab s p)` for
all torus variables `p` (`slabField_readSlab`). -/
theorem slabLocalIns_readSlab {π : X →+ T} {e' : ι → T} (hπe : ∀ i, π (e i) = e' i) (s : X)
    {o H : ℤ} {U : Set (CubicalCell T ι (k + 1))} {Φ : (CubicalCell T ι (k + 1) → ℝ) → ℝ}
    (hΦ : ∀ F F' : CubicalCell T ι (k + 1) → ℝ, (∀ σ ∈ U, F σ = F' σ) → Φ F = Φ F')
    {place : CubicalCell T ι (k + 1) → CubicalCell X ι (k + 1)}
    (hmem : ∀ σ ∈ U, place σ ∈ slabWindowCells e hfin δ o H (k + 1))
    (hproj : ∀ σ ∈ U, cellProj π (cellTranslate s (place σ)) = σ)
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ)) :
    Φ (torusField r e' p) =
      slabLocalIns e hfin δ r (o := o) (H := H) place Φ (readSlab π e hfin δ s o H p) :=
  hΦ _ _ fun σ hσ ↦ ((slabField_readSlab hπe s p (hmem σ hσ)).trans
    (congrArg (torusField r e' p) (hproj σ hσ))).symm

omit [AddCommGroup T] in
/-- **The slab insertion of a measurable observable is measurable** (`measurable_slabField_apply`;
the observables carry the product σ-algebra). -/
theorem measurable_slabLocalIns {o H : ℤ}
    (place : CubicalCell T ι (k + 1) → CubicalCell X ι (k + 1))
    {Φ : (CubicalCell T ι (k + 1) → ℝ) → ℝ} (hΦ : Measurable Φ) :
    Measurable (slabLocalIns e hfin δ r (o := o) (H := H) place Φ) :=
  hΦ.comp (measurable_pi_iff.2 fun σ ↦ measurable_slabField_apply e hfin δ r (place σ))

omit [AddCommGroup T] in
/-- **The slab insertion of a bounded observable is bounded** by the same constant. -/
theorem abs_slabLocalIns_le {o H : ℤ} (place : CubicalCell T ι (k + 1) → CubicalCell X ι (k + 1))
    {Φ : (CubicalCell T ι (k + 1) → ℝ) → ℝ} {C : ℝ} (hΦ : ∀ F, |Φ F| ≤ C)
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) : |slabLocalIns e hfin δ r place Φ D| ≤ C :=
  hΦ _

/-- **A product of local observables placed in the slabs of a chain is the product of the slab
insertions of their partial products** ([LP1] `prop:fold-any-side`, L4462–4480: `∏ 𝔊` is the
product over the slabs of the cell observables of each slab; the hypothesis `hYG` of the chain
traces and of HOLDER-DUAL): for slabs `l` at `s l` with windows `[o l, H l]`, observables `Φ κ`
depending on the plaquettes `U κ`, a slab `L κ` for every `κ` and placements of `U κ` in the window
of the slab `L κ`, `∏_κ Φ κ (F_p) = ∏_l slabLocalIns (∏_{L κ = l} Φ κ) (readSlab (s l) p)`, each
slab insertion reading the plaquettes of its own cells by the placement of the slab. -/
theorem prod_slabLocalIns_readSlab {π : X →+ T} {e' : ι → T} (hπe : ∀ i, π (e i) = e' i)
    {Λ K : Type*} [Fintype Λ] [Fintype K] [DecidableEq Λ] (s : Λ → X) (o H : Λ → ℤ)
    (L : K → Λ) {U : K → Set (CubicalCell T ι (k + 1))}
    {Φ : K → (CubicalCell T ι (k + 1) → ℝ) → ℝ}
    (hΦ : ∀ κ (F F' : CubicalCell T ι (k + 1) → ℝ), (∀ σ ∈ U κ, F σ = F' σ) → Φ κ F = Φ κ F')
    (place : Λ → CubicalCell T ι (k + 1) → CubicalCell X ι (k + 1))
    (hmem : ∀ κ, ∀ σ ∈ U κ, place (L κ) σ ∈ slabWindowCells e hfin δ (o (L κ)) (H (L κ)) (k + 1))
    (hproj : ∀ κ, ∀ σ ∈ U κ, cellProj π (cellTranslate (s (L κ)) (place (L κ) σ)) = σ)
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ)) :
    ∏ κ, Φ κ (torusField r e' p) =
      ∏ l, slabLocalIns e hfin δ r (o := o l) (H := H l) (place l)
        (fun F ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = l), Φ κ F)
        (readSlab π e hfin δ (s l) (o l) (H l) p) := by
  rw [← Finset.prod_fiberwise Finset.univ L fun κ ↦ Φ κ (torusField r e' p)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  change _ = ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = l),
    Φ κ fun σ ↦ slabField e hfin δ r (readSlab π e hfin δ (s l) (o l) (H l) p) (place l σ)
  refine Finset.prod_congr rfl fun κ hκ ↦ ?_
  have hl : L κ = l := (Finset.mem_filter.1 hκ).2
  subst hl
  exact slabLocalIns_readSlab e hfin δ r hπe (s (L κ)) (hΦ κ) (hmem κ) (hproj κ) p

/-- **The mirror of a local slab insertion is the reflected observable** ([LP1]
`prop:fold-any-side`, L4534–4555: the odd slabs of a fold carry `G ∘ Θ`, the reflected copy of
the cell observables): for a slab reflection `θ` (`slabMirrorVar`, window `[o, H]` onto
`[o', H']`) and a torus reflection `θ'` with its directions and signs and
`π (θ x + s') = θ' (π (x + s))`, the insertion of a local observable `Φ`, placed in the slab at
`s`, on the reflected variables of the slab at `s'` is `Φ` of
the reflected torus field strength: `slabLocalIns Φ (slabMirrorVar θ (readSlab s' p)) =
Φ (θ'* F_p)` (`slabField_slabMirrorVar`, `slabField_readSlab`,
`cellProj_cellTranslate_cellMap`). -/
theorem slabLocalIns_slabMirrorVar_readSlab {π : X →+ T} {e' : ι → T} (θ : LatticeReflection e)
    (θ' : LatticeReflection e') {s s' : X} (hπe : ∀ i, π (e i) = e' i)
    (hdirs : θ.dirs = θ'.dirs) (hsign : θ.sign = θ'.sign)
    (hss : ∀ x, π (θ.toFun x + s') = θ'.toFun (π (x + s))) {a : ℤ}
    (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) {U : Set (CubicalCell T ι (k + 1))}
    {Φ : (CubicalCell T ι (k + 1) → ℝ) → ℝ}
    (hΦ : ∀ F F' : CubicalCell T ι (k + 1) → ℝ, (∀ σ ∈ U, F σ = F' σ) → Φ F = Φ F')
    {place : CubicalCell T ι (k + 1) → CubicalCell X ι (k + 1)}
    (hmem : ∀ σ ∈ U, place σ ∈ slabWindowCells e hfin δ o H (k + 1))
    (hproj : ∀ σ ∈ U, cellProj π (cellTranslate s (place σ)) = σ)
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ)) :
    slabLocalIns e hfin δ r place Φ
        (slabMirrorVar θ r hθ hoH hHo (readSlab π e hfin δ s' o' H' p)) =
      Φ (pullback θ'.toFun θ'.dirs θ'.sign e' (k + 1) (torusField r e' p)) :=
  hΦ _ _ fun σ hσ ↦ by
    rw [slabField_slabMirrorVar θ r hθ hoH hHo _ (hmem σ hσ),
      slabField_readSlab hπe s' p (cellMap_mem_slabWindowCells θ hθ hoH hHo (hmem σ hσ)),
      cellProj_cellTranslate_cellMap θ θ' hπe hdirs hsign hss, hproj σ hσ, θ'.pullback_eq,
      ← cellSign_cellProj_cellTranslate (π := π) (s := s) θ θ' hdirs hsign (place σ),
      hproj σ hσ, cellSign, θ'.intCast_orientation]

/-- **The evaluation at a plaquette of the window is a local observable of the slab** (the
witness of `slabLocalIns_readSlab`: `U = {σ₀}` read at `s` from the window plaquette `σ'`):
`F_p (σ₀) = slabLocalIns (F ↦ F σ₀) (readSlab s p)`, `σ₀ = cellProj π (cellTranslate s σ')`. -/
theorem slabLocalIns_readSlab_eval {π : X →+ T} {e' : ι → T} (hπe : ∀ i, π (e i) = e' i)
    (s : X) {o H : ℤ} {σ' : CubicalCell X ι (k + 1)}
    (hσ' : σ' ∈ slabWindowCells e hfin δ o H (k + 1))
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ)) :
    torusField r e' p (cellProj π (cellTranslate s σ')) =
      slabLocalIns e hfin δ r (o := o) (H := H) (fun _ ↦ σ')
        (fun F ↦ F (cellProj π (cellTranslate s σ'))) (readSlab π e hfin δ s o H p) :=
  slabLocalIns_readSlab e hfin δ r hπe s (U := {cellProj π (cellTranslate s σ')})
    (fun _ _ hF ↦ hF _ rfl) (fun _ _ ↦ hσ') (fun _ hσ ↦ hσ.symm) p

end AbelianGauge
