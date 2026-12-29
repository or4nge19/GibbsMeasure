/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceSigma
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainWeight
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferReflection
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.SigmaCongr

/-!
# The reflection rule for the slab operators of a chain with several offsets

On the collar variables of all classes of offsets `Z = Σ q, CollarCellVar (ofs q)`
(`SigmaCollarVar`), a slab from the class `a` to the class `b` with the integrand `G` has the
transfer operator `𝔖[G]` of its kernel `sigmaSlabKernel v a b G` on `L²(Z ⊗ count)`. The
reflection of the slab in its upper mirror is a slab from the class `b` to the class `a`: the
offsets in reverse order. Let `Θ` carry the variables of the reflected slab to those of the slab,
reading the lower collar of the reflected slab as the upper collar of the slab through `ρ' b`,
its interior through a measure-preserving `θ`, and its upper collar as the lower collar of the
slab through `ρ a`:

`Θ (slabAssemble v' (ofs b) (ofs a) H' y w y') =
  slabAssemble v (ofs a) (ofs b) H (ρ a y') (θ w) (ρ' b y)`.

The reflected integrand is `Θ G = ((G ∘ Θ)_{π' π})ᴴ`, with the modes conjugated by the
permutations `π`, `π'`. Then (`transferOp_sigmaSlabKernel_reflect`)

`𝔖[Θ G] = V 𝔖[G]⋆ V'⁻¹`,

`V f = f ∘ (ρ × π)`, `V' f = f ∘ (ρ' × π')` the relabelings of the mirror space class by class
(`sigmaMirrorEquiv`). When the reflection fixes the mirror (`ρ' b = id`, `π' = id`; a site plane
of the cylinder) this is [LP1] `eq:slab-operator-rules`, `𝔖[Θ G] = V 𝔖[G]⋆`
(`transferOp_sigmaSlabKernel_reflect_of_fixed`).

**The reflection of the variables exists for all relabelings of the pieces.** The variables of a
slab are recovered from the assembled ones: its lower collar (`slabLower`), its interior
(`slabInterior`) and its upper collar read through the translation (`slabUpper`)
(`slabLower_slabAssemble`, `slabInterior_slabAssemble`, `slabUpper_slabAssemble`, for collars
separated by more than `2δ`). Hence for any relabelings `ρ a`, `θ`, `ρ' b` of the pieces,
`slabReflect` (read the pieces of the reflected slab, relabel, reassemble with the collars
exchanged) satisfies the hypothesis on `Θ` (`slabReflect_slabAssemble`), and the reflection rule
holds with no hypothesis on the reflection (`transferOp_sigmaSlabKernel_slabReflect`).

The integrand `G` is any measurable slab
integrand with square-integrable absolute kernel on its two collars, the hypotheses of the chain
trace formula `integral_trace_readSlab_eq_tsum_inner_sigma`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-matrix-adjoint`, `eq:slab-operator-rules`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X] {h : X →+ ℤ} {e : ι → X} [Fintype ι]
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {M₁ M₂ : Type*} [MeasurableSpace M₁]
  [MeasurableSpace M₂] {k : ℕ} {O : Type*} {ofs : O → ℤ} {J : Type*} [MeasurableSpace J]
  [Countable J] [MeasurableSingletonClass J]

/-- **The relabeling of the mirror space of all classes**: the collar variables of the class `q`
by `ρ q`, the modes by `π`. -/
def sigmaMirrorEquiv
    (ρ : ∀ q, CollarCellVar e hfin δ M₁ M₂ k (ofs q) ≃ᵐ CollarCellVar e hfin δ M₁ M₂ k (ofs q))
    (π : J ≃ J) :
    SigmaCollarVar e hfin δ M₁ M₂ k ofs × J ≃ᵐ SigmaCollarVar e hfin δ M₁ M₂ k ofs × J :=
  (MeasurableEquiv.sigmaCongrRight ρ).prodCongr (MeasurableEquiv.ofCountable π)

@[simp]
theorem sigmaMirrorEquiv_apply
    (ρ : ∀ q, CollarCellVar e hfin δ M₁ M₂ k (ofs q) ≃ᵐ CollarCellVar e hfin δ M₁ M₂ k (ofs q))
    (π : J ≃ J) (z : SigmaCollarVar e hfin δ M₁ M₂ k ofs) (I : J) :
    sigmaMirrorEquiv ρ π (z, I) = (⟨z.1, ρ z.1 z.2⟩, π I) :=
  rfl


/-! ### The pieces of the variables of a slab -/

section Pieces

variable [Zero M₁] [Zero M₂]

open Classical in
/-- **The values of slab variables on a cell**, `0` off the slab window. -/
noncomputable def slabValue {M : Type*} [Zero M] {o H : ℤ} {n : ℕ}
    (u : slabWindowCells e hfin δ o H n → M) (c : CubicalCell X ι n) : M :=
  if hc : c ∈ slabWindowCells e hfin δ o H n then u ⟨c, hc⟩ else 0

variable (e hfin δ) in
/-- **The lower collar variables of slab variables.** -/
noncomputable def slabLower {o H : ℤ} (D : SlabCellVar e hfin δ M₁ M₂ k o H) :
    CollarCellVar e hfin δ M₁ M₂ k o :=
  (fun c ↦ slabValue D.1 c.1, fun c ↦ slabValue D.2 c.1)

variable (e hfin δ) in
/-- **The interior variables of slab variables.** -/
noncomputable def slabInterior {o H : ℤ} (D : SlabCellVar e hfin δ M₁ M₂ k o H) :
    InteriorCellVar e hfin δ M₁ M₂ k o H :=
  (fun c ↦ slabValue D.1 c.1, fun c ↦ slabValue D.2 c.1)

variable (e hfin δ) in
/-- **The upper collar variables of slab variables**, the standard collar of the offset `o'` read
through the translation by `v`. -/
noncomputable def slabUpper (v : X) {o H : ℤ} (o' : ℤ) (D : SlabCellVar e hfin δ M₁ M₂ k o H) :
    CollarCellVar e hfin δ M₁ M₂ k o' :=
  (fun c ↦ slabValue D.1 (cellTranslate v c.1), fun c ↦ slabValue D.2 (cellTranslate v c.1))

omit [Zero M₁] [Zero M₂] in
theorem slabValue_assembleCells_lower {M : Type*} [Zero M] {v : X} {o o' H : ℤ} (hH : o ≤ H)
    {n : ℕ} (x : collarCells e hfin δ o n → M) (w : interiorCells e hfin δ o H n → M)
    (x' : collarCells e hfin δ o' n → M) {c : CubicalCell X ι n}
    (hc : c ∈ collarCells e hfin δ o n) :
    slabValue (assembleCells e hfin δ v o o' H x w x') c = x ⟨c, hc⟩ := by
  simp only [slabValue, mem_slabWindowCells_of_mem_collarCells hH hc, ↓reduceDIte, assembleCells,
    hc]

omit [Zero M₁] [Zero M₂] in
theorem slabValue_assembleCells_upper {M : Type*} [Zero M] {v : X} {o o' : ℤ}
    (hH : o + δ + δ < h v + o') {n : ℕ} (x : collarCells e hfin δ o n → M)
    (w : interiorCells e hfin δ o (h v + o') n → M) (x' : collarCells e hfin δ o' n → M)
    {c : CubicalCell X ι n} (hc : c ∈ collarCells e hfin δ o' n) :
    slabValue (assembleCells e hfin δ v o o' (h v + o') x w x') (cellTranslate v c) =
      x' ⟨c, hc⟩ := by
  have hc' := (mem_collarCells hfin).1 hc
  have hH0 : o ≤ h v + o' := by
    have := CubicalCell.heightMin_le_heightMax h e c
    have := hc'.1
    have := hc'.2
    omega
  have h1 := (cellTranslate_mem_collar_iff (h := h) (e := e) (a := o') (δ := δ) v c).2 hc'
  have hnot : cellTranslate v c ∉ collarCells e hfin δ o n := fun h' ↦
    Set.disjoint_left.1 (disjoint_collar_collar (h := h) (e := e) (k := n)
      (a := o) (a' := o' + h v) (δ := δ) (by omega)) ((mem_collarCells hfin).1 h') h1
  simp only [slabValue, cellTranslate_mem_slabWindowCells hH0 (add_comm _ _) hc, ↓reduceDIte,
    assembleCells, hnot, cellTranslate_neg_cellTranslate, hc]

omit [Zero M₁] [Zero M₂] in
theorem slabValue_assembleCells_interior {M : Type*} [Zero M] (hδ0 : 0 ≤ δ) {v : X} {o o' : ℤ}
    {n : ℕ} (x : collarCells e hfin δ o n → M) (w : interiorCells e hfin δ o (h v + o') n → M)
    (x' : collarCells e hfin δ o' n → M) {c : CubicalCell X ι n}
    (hc : c ∈ interiorCells e hfin δ o (h v + o') n) :
    slabValue (assembleCells e hfin δ v o o' (h v + o') x w x') c = w ⟨c, hc⟩ := by
  have hw := (mem_interiorCells hfin).1 hc
  have h0 : c ∉ collarCells e hfin δ o n := fun h' ↦
    hw.2 (Or.inl ((mem_collarCells hfin).1 h'))
  have h1 : cellTranslate (-v) c ∉ collarCells e hfin δ o' n := fun h' ↦ by
    have := (cellTranslate_mem_collar_iff (h := h) (e := e) (a := o') (δ := δ) v
      (cellTranslate (-v) c)).2 ((mem_collarCells hfin).1 h')
    rw [cellTranslate_cellTranslate_neg, add_comm] at this
    exact hw.2 (Or.inr this)
  simp only [slabValue, mem_slabWindowCells_of_mem_interiorCells hδ0 hc, ↓reduceDIte,
    assembleCells, h0, h1, hc]

omit [MeasurableSpace M₁] [MeasurableSpace M₂] in
/-- **The lower collar of assembled variables is the lower collar.** -/
theorem slabLower_slabAssemble {v : X} {o o' H : ℤ} (hH : o ≤ H)
    (x : CollarCellVar e hfin δ M₁ M₂ k o) (w : InteriorCellVar e hfin δ M₁ M₂ k o H)
    (x' : CollarCellVar e hfin δ M₁ M₂ k o') :
    slabLower e hfin δ (slabAssemble e hfin δ v o o' H x w x') = x :=
  Prod.ext (funext fun c ↦ slabValue_assembleCells_lower hH x.1 w.1 x'.1 c.2)
    (funext fun c ↦ slabValue_assembleCells_lower hH x.2 w.2 x'.2 c.2)

omit [MeasurableSpace M₁] [MeasurableSpace M₂] in
/-- **The upper collar of assembled variables is the upper collar**, for collars separated by more
than `2δ`. -/
theorem slabUpper_slabAssemble {v : X} {o o' : ℤ} (hH : o + δ + δ < h v + o')
    (x : CollarCellVar e hfin δ M₁ M₂ k o) (w : InteriorCellVar e hfin δ M₁ M₂ k o (h v + o'))
    (x' : CollarCellVar e hfin δ M₁ M₂ k o') :
    slabUpper e hfin δ v o' (slabAssemble e hfin δ v o o' (h v + o') x w x') = x' :=
  Prod.ext (funext fun c ↦ slabValue_assembleCells_upper hH x.1 w.1 x'.1 c.2)
    (funext fun c ↦ slabValue_assembleCells_upper hH x.2 w.2 x'.2 c.2)

omit [MeasurableSpace M₁] [MeasurableSpace M₂] in
/-- **The interior of assembled variables is the interior.** -/
theorem slabInterior_slabAssemble (hδ0 : 0 ≤ δ) {v : X} {o o' : ℤ}
    (x : CollarCellVar e hfin δ M₁ M₂ k o) (w : InteriorCellVar e hfin δ M₁ M₂ k o (h v + o'))
    (x' : CollarCellVar e hfin δ M₁ M₂ k o') :
    slabInterior e hfin δ (slabAssemble e hfin δ v o o' (h v + o') x w x') = w :=
  Prod.ext (funext fun c ↦ slabValue_assembleCells_interior hδ0 x.1 w.1 x'.1 c.2)
    (funext fun c ↦ slabValue_assembleCells_interior hδ0 x.2 w.2 x'.2 c.2)

variable (e hfin δ) in
/-- **The reflection of slab variables with given relabelings of the pieces**: the variables of
the slab from `o'` to `h v' + o` (upper collar of the offset `o` through `v'`) carried to those of
the slab from `o` to `H` (upper collar of the offset `o'` through `v`), the collars exchanged:
the lower collar becomes the upper one through `ρl`, the upper collar the lower one through `ρu`,
the interior through `θ`. -/
noncomputable def slabReflect (v v' : X) {o o' H : ℤ}
    (ρu : CollarCellVar e hfin δ M₁ M₂ k o → CollarCellVar e hfin δ M₁ M₂ k o)
    (θ : InteriorCellVar e hfin δ M₁ M₂ k o' (h v' + o) → InteriorCellVar e hfin δ M₁ M₂ k o H)
    (ρl : CollarCellVar e hfin δ M₁ M₂ k o' → CollarCellVar e hfin δ M₁ M₂ k o')
    (D : SlabCellVar e hfin δ M₁ M₂ k o' (h v' + o)) : SlabCellVar e hfin δ M₁ M₂ k o H :=
  slabAssemble e hfin δ v o o' H (ρu (slabUpper e hfin δ v' o D)) (θ (slabInterior e hfin δ D))
    (ρl (slabLower e hfin δ D))

omit [MeasurableSpace M₁] [MeasurableSpace M₂] in
/-- **The reflection of slab variables reads the pieces**: on assembled variables it reassembles
the relabeled pieces with the collars exchanged. -/
theorem slabReflect_slabAssemble (hδ0 : 0 ≤ δ) {v v' : X} {o o' H : ℤ}
    (hH' : o' + δ + δ < h v' + o)
    (ρu : CollarCellVar e hfin δ M₁ M₂ k o → CollarCellVar e hfin δ M₁ M₂ k o)
    (θ : InteriorCellVar e hfin δ M₁ M₂ k o' (h v' + o) → InteriorCellVar e hfin δ M₁ M₂ k o H)
    (ρl : CollarCellVar e hfin δ M₁ M₂ k o' → CollarCellVar e hfin δ M₁ M₂ k o')
    (y : CollarCellVar e hfin δ M₁ M₂ k o') (w : InteriorCellVar e hfin δ M₁ M₂ k o' (h v' + o))
    (y' : CollarCellVar e hfin δ M₁ M₂ k o) :
    slabReflect e hfin δ v v' ρu θ ρl (slabAssemble e hfin δ v' o' o (h v' + o) y w y') =
      slabAssemble e hfin δ v o o' H (ρu y') (θ w) (ρl y) := by
  have hH0 : o' ≤ h v' + o := by omega
  rw [slabReflect, slabUpper_slabAssemble hH', slabInterior_slabAssemble hδ0,
    slabLower_slabAssemble hH0]

end Pieces

variable (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- **The relabeling of the mirror space preserves its measure** if each collar relabeling
preserves the collar measure. -/
theorem measurePreserving_sigmaMirrorEquiv [Finite O]
    {ρ : ∀ q, CollarCellVar e hfin δ M₁ M₂ k (ofs q) ≃ᵐ CollarCellVar e hfin δ M₁ M₂ k (ofs q)}
    (hρ : ∀ q, MeasurePreserving (ρ q) (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))
      (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))) (π : J ≃ J) :
    MeasurePreserving (sigmaMirrorEquiv ρ π)
      ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod (Measure.count : Measure J))
      ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod (Measure.count : Measure J)) := by
  have h : MeasurePreserving (MeasurableEquiv.sigmaCongrRight ρ)
      (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) :=
    MeasurePreserving.sigmaCongrRight ρ hρ
  exact h.prod (MeasurableEquiv.measurePreserving_count (MeasurableEquiv.ofCountable π))

variable [Zero M₁] [Zero M₂] [Finite O] [DecidableEq O]

/-- **The reflection rule for the slab operators of a chain with several offsets** ([LP1]
`eq:slab-operator-rules`, `eq:slab-matrix-adjoint`): for a slab from the class `a` to the class `b`
with the measurable integrand `G` of square-integrable absolute kernel, and a reflection `Θ` of
the variables onto the slab from `b` to `a` (offsets in reverse order) reading the reflected lower
collar through `ρ' b`, the interior through the measure-preserving `θ` and the reflected upper
collar through `ρ a`, the reflected integrand `((G ∘ Θ)_{π' π})ᴴ` has the slab operator
`𝔖[Θ G] = V 𝔖[G]⋆ V'⁻¹`, `V = (ρ × π)^*`, `V' = (ρ' × π')^*`. -/
theorem transferOp_sigmaSlabKernel_reflect {v v' : X} {a b : O} {H H' : ℤ}
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ)
    (Θ : SlabCellVar e hfin δ M₁ M₂ k (ofs b) H' → SlabCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (θ : InteriorCellVar e hfin δ M₁ M₂ k (ofs b) H' ≃ᵐ
      InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (hθ : MeasurePreserving θ (interiorMeasure e hfin δ k μ₁ μ₂ (ofs b) H')
      (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H))
    {ρ ρ' : ∀ q, CollarCellVar e hfin δ M₁ M₂ k (ofs q) ≃ᵐ CollarCellVar e hfin δ M₁ M₂ k (ofs q)}
    (hρ : ∀ q, MeasurePreserving (ρ q) (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))
      (collarMeasure e hfin δ k μ₁ μ₂ (ofs q)))
    (hρ' : ∀ q, MeasurePreserving (ρ' q) (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))
      (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))) (π π' : J ≃ J)
    (hΘ : ∀ y w y', Θ (slabAssemble e hfin δ v' (ofs b) (ofs a) H' y w y') =
      slabAssemble e hfin δ v (ofs a) (ofs b) H (ρ a y') (θ w) (ρ' b y))
    (hG : ∀ I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k (ofs a) ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × CollarCellVar e hfin δ M₁ M₂ k (ofs b) ↦
      G (slabAssemble e hfin δ v (ofs a) (ofs b) H q.1.1 q.1.2 q.2) I I')
    (h2 : ∫⁻ p, (∫⁻ w, ‖G (slabAssemble e hfin δ v (ofs a) (ofs b) H p.2.1 w p.1.1)
          p.1.2 p.2.2‖ₑ ∂(interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)) ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ (ofs b)).prod (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs a)).prod Measure.count)) ≠ ⊤) :
    transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs b) H')
        (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂)
        (sigmaSlabKernel e hfin δ v' b a fun D ↦ ((G (Θ D)).submatrix π' π).conjTranspose) =
      (Lp.compMeasurePreservingₗᵢ ℂ (sigmaMirrorEquiv ρ π)
          (measurePreserving_sigmaMirrorEquiv μ₁ μ₂ hρ π)).toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)
          (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) (sigmaSlabKernel e hfin δ v a b G)) ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ (sigmaMirrorEquiv ρ' π').symm
          (measurePreserving_sigmaMirrorEquiv μ₁ μ₂ hρ' π').symm).toContinuousLinearMap := by
  refine transferOp_eq_comp_adjoint_comp θ hθ (sigmaMirrorEquiv ρ π) (sigmaMirrorEquiv ρ' π')
    (measurePreserving_sigmaMirrorEquiv μ₁ μ₂ hρ π)
    (measurePreserving_sigmaMirrorEquiv μ₁ μ₂ hρ' π') ?_
    (fun I I' ↦ measurable_sigmaSlabKernel v a b hG I I')
    ((lintegral_transferAbsKernel_sigmaSlabKernel_sq (J := J) (μ₁ := μ₁) (μ₂ := μ₂) v a b
      (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H) G).trans_ne h2)
  rintro ⟨q, x⟩ w ⟨q', x'⟩ I' I
  by_cases hq : q = b ∧ q' = a
  · obtain ⟨rfl, rfl⟩ := hq
    change sigmaSlabKernel e hfin δ v' q q' _ ⟨q, x⟩ w ⟨q', x'⟩ I' I =
      conj (sigmaSlabKernel e hfin δ v q' q G ⟨q', ρ q' x'⟩ (θ w) ⟨q, ρ' q x⟩ (π' I) (π I'))
    rw [sigmaSlabKernel_mk, sigmaSlabKernel_mk, hΘ, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply]
    rfl
  · change sigmaSlabKernel e hfin δ v' b a _ ⟨q, x⟩ w ⟨q', x'⟩ I' I =
      conj (sigmaSlabKernel e hfin δ v a b G ⟨q', ρ q' x'⟩ (θ w) ⟨q, ρ' q x⟩ (π' I) (π I'))
    rw [sigmaSlabKernel_of_not v' b a _ hq w,
      sigmaSlabKernel_of_not v a b G (z := ⟨q', ρ q' x'⟩) (z' := ⟨q, ρ' q x⟩)
        (fun h' ↦ hq ⟨h'.2, h'.1⟩) (θ w)]
    simp

/-- **The reflection rule at a fixed mirror** ([LP1] `eq:slab-operator-rules`,
`𝔖[Θ_{c'} G] = V 𝔖[G]⋆`): if the reflection reads the reflected lower collar as the upper collar
of the slab unchanged (the mirror fixed, a site plane), then `𝔖[Θ G] = V 𝔖[G]⋆`,
`V = (ρ × π)^*`. -/
theorem transferOp_sigmaSlabKernel_reflect_of_fixed {v v' : X} {a b : O} {H H' : ℤ}
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ)
    (Θ : SlabCellVar e hfin δ M₁ M₂ k (ofs b) H' → SlabCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (θ : InteriorCellVar e hfin δ M₁ M₂ k (ofs b) H' ≃ᵐ
      InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (hθ : MeasurePreserving θ (interiorMeasure e hfin δ k μ₁ μ₂ (ofs b) H')
      (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H))
    {ρ : ∀ q, CollarCellVar e hfin δ M₁ M₂ k (ofs q) ≃ᵐ CollarCellVar e hfin δ M₁ M₂ k (ofs q)}
    (hρ : ∀ q, MeasurePreserving (ρ q) (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))
      (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))) (π : J ≃ J)
    (hΘ : ∀ y w y', Θ (slabAssemble e hfin δ v' (ofs b) (ofs a) H' y w y') =
      slabAssemble e hfin δ v (ofs a) (ofs b) H (ρ a y') (θ w) y)
    (hG : ∀ I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k (ofs a) ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × CollarCellVar e hfin δ M₁ M₂ k (ofs b) ↦
      G (slabAssemble e hfin δ v (ofs a) (ofs b) H q.1.1 q.1.2 q.2) I I')
    (h2 : ∫⁻ p, (∫⁻ w, ‖G (slabAssemble e hfin δ v (ofs a) (ofs b) H p.2.1 w p.1.1)
          p.1.2 p.2.2‖ₑ ∂(interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)) ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ (ofs b)).prod (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs a)).prod Measure.count)) ≠ ⊤) :
    transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs b) H')
        (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂)
        (sigmaSlabKernel e hfin δ v' b a fun D ↦ ((G (Θ D)).submatrix id π).conjTranspose) =
      (Lp.compMeasurePreservingₗᵢ ℂ (sigmaMirrorEquiv ρ π)
          (measurePreserving_sigmaMirrorEquiv μ₁ μ₂ hρ π)).toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)
          (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) (sigmaSlabKernel e hfin δ v a b G)) := by
  refine (transferOp_sigmaSlabKernel_reflect μ₁ μ₂ G Θ θ hθ (ρ' := fun _ ↦ MeasurableEquiv.refl _)
    hρ (fun _ ↦ MeasurePreserving.id _) π (Equiv.refl J) hΘ hG h2).trans ?_
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  congr 2
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving f _).trans (ae_of_all _ fun z ↦ rfl))

/-- **The reflection rule with the reflection of the variables** (no hypothesis on the
reflection): for a slab from the class `a` to the class `b` with the measurable integrand `G` of
square-integrable absolute kernel, any measure-preserving relabelings `ρ`, `ρ'` of the collars and
`θ` of the interiors, and the reflected slab from `b` to `a` with collars separated by more than
`2δ`, the reflected integrand `((G ∘ slabReflect)_{π' π})ᴴ` has the slab operator
`V 𝔖[G]⋆ V'⁻¹`. -/
theorem transferOp_sigmaSlabKernel_slabReflect (hδ0 : 0 ≤ δ) {v v' : X} {a b : O} {H : ℤ}
    (hH' : ofs b + δ + δ < h v' + ofs a)
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ)
    (θ : InteriorCellVar e hfin δ M₁ M₂ k (ofs b) (h v' + ofs a) ≃ᵐ
      InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (hθ : MeasurePreserving θ (interiorMeasure e hfin δ k μ₁ μ₂ (ofs b) (h v' + ofs a))
      (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H))
    {ρ ρ' : ∀ q, CollarCellVar e hfin δ M₁ M₂ k (ofs q) ≃ᵐ CollarCellVar e hfin δ M₁ M₂ k (ofs q)}
    (hρ : ∀ q, MeasurePreserving (ρ q) (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))
      (collarMeasure e hfin δ k μ₁ μ₂ (ofs q)))
    (hρ' : ∀ q, MeasurePreserving (ρ' q) (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))
      (collarMeasure e hfin δ k μ₁ μ₂ (ofs q))) (π π' : J ≃ J)
    (hG : ∀ I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k (ofs a) ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × CollarCellVar e hfin δ M₁ M₂ k (ofs b) ↦
      G (slabAssemble e hfin δ v (ofs a) (ofs b) H q.1.1 q.1.2 q.2) I I')
    (h2 : ∫⁻ p, (∫⁻ w, ‖G (slabAssemble e hfin δ v (ofs a) (ofs b) H p.2.1 w p.1.1)
          p.1.2 p.2.2‖ₑ ∂(interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)) ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ (ofs b)).prod (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs a)).prod Measure.count)) ≠ ⊤) :
    transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs b) (h v' + ofs a))
        (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂)
        (sigmaSlabKernel e hfin δ v' b a fun D ↦
          ((G (slabReflect e hfin δ v v' (ρ a) θ (ρ' b) D)).submatrix π' π).conjTranspose) =
      (Lp.compMeasurePreservingₗᵢ ℂ (sigmaMirrorEquiv ρ π)
          (measurePreserving_sigmaMirrorEquiv μ₁ μ₂ hρ π)).toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)
          (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) (sigmaSlabKernel e hfin δ v a b G)) ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ (sigmaMirrorEquiv ρ' π').symm
          (measurePreserving_sigmaMirrorEquiv μ₁ μ₂ hρ' π').symm).toContinuousLinearMap :=
  transferOp_sigmaSlabKernel_reflect μ₁ μ₂ G _ θ hθ hρ hρ' π π'
    (fun y w y' ↦ slabReflect_slabAssemble hδ0 hH' (ρ a) θ (ρ' b) y w y') hG h2

end CubicalCochain
