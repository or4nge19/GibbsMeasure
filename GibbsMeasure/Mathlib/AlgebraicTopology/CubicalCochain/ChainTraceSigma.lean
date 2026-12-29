/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTrace
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.SigmaPi

/-!
# The transfer-matrix trace of a chain with several offsets, on the disjoint union of its collars

A chain cuts a torus at the levels `h(s_j) + ofs(o_j)`. The offsets of its cuts come from a
finite set of classes, `o_j ∈ O` with `o_r = o₀` and `ofs : O → ℤ`. Each class has a standard
collar, and the collar variables of all classes form one space: the disjoint union
`Z = Σ q, CollarCellVar (ofs q)` (`SigmaCollarVar`) with the disjoint-union measure
(`sigmaCollarMeasure`). On `Z`, the kernel of the integrand `G` of a slab from the class `a` to
the class `b` (`sigmaSlabKernel`) is `G` on the pair of pieces `(a, b)` and `0` on every other
pair. Its absolute kernel is square integrable on `Z` exactly when it is on the two pieces
(`lintegral_transferAbsKernel_sigmaSlabKernel_sq`).

**The integral over the torus of `tr (G_{r-1}(D_{r-1}) ⋯ G₀(D₀))` is the trace of the product of
the transfer operators of these kernels on `L²(Z)`**
(`integral_trace_readSlab_eq_tsum_inner_sigma`). The proof goes through the single-space trace
formula
`MeasureTheory.tsum_inner_list_prod_eq_integral_trace_transferKernel`: the cyclic integrand
vanishes unless the collar variable at the cut `j` lies in the piece `o_j`, and the product
measure on those points is the product of the collar measures of the classes
(`MeasureTheory.Measure.restrict_pi_sigma`).

For the two classes of a coordinate direction, the site walls (offset `0`) and the link walls (an
odd offset), the slab operators alternate between the two pieces.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace CubicalCochain

open CubicalCell

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] {π : X →+ T} {h : X →+ ℤ} {e : ι → X}
  [Fintype ι] {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ}

/-! ### The collar variables of several classes of offsets -/

section Sigma

variable (e hfin δ) (M₁ M₂ : Type*) [MeasurableSpace M₁] [MeasurableSpace M₂] (k : ℕ)
  {O : Type*} (ofs : O → ℤ)

/-- **The variables of the standard collars of all classes of offsets**: their disjoint union. -/
abbrev SigmaCollarVar : Type _ := Σ q : O, CollarCellVar e hfin δ M₁ M₂ k (ofs q)

variable {M₁ M₂} (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- **The disjoint-union measure on the collar variables of all classes.** -/
noncomputable def sigmaCollarMeasure : Measure (SigmaCollarVar e hfin δ M₁ M₂ k ofs) :=
  Measure.sigma fun q ↦ collarMeasure e hfin δ k μ₁ μ₂ (ofs q)

instance [Finite O] : SigmaFinite (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) := by
  unfold sigmaCollarMeasure
  infer_instance

variable {k ofs} [Zero M₁] [Zero M₂] [DecidableEq O] {J : Type*}

/-- **The kernel on the collars of all classes of a slab integrand `G` from the class `a` to the
class `b`**: `G (x, w, x')` on the pair of pieces `(a, b)`, the upper collar read through the
translation by `v`, and `0` on every other pair. -/
noncomputable def sigmaSlabKernel (v : X) (a b : O) {H : ℤ}
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ) :
    SigmaCollarVar e hfin δ M₁ M₂ k ofs → InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H →
      SigmaCollarVar e hfin δ M₁ M₂ k ofs → Matrix J J ℂ := fun z w z' ↦
  if z.1 = a ∧ z'.1 = b then
    G (slabAssemble e hfin δ v (ofs a) (ofs b) H (Sigma.getD a 0 z) w (Sigma.getD b 0 z'))
  else 0

variable {e hfin δ}

omit [MeasurableSpace M₁] [MeasurableSpace M₂] in
theorem sigmaSlabKernel_mk (v : X) (a b : O) {H : ℤ}
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ)
    (x : CollarCellVar e hfin δ M₁ M₂ k (ofs a)) (w : InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (x' : CollarCellVar e hfin δ M₁ M₂ k (ofs b)) :
    sigmaSlabKernel e hfin δ v a b G ⟨a, x⟩ w ⟨b, x'⟩ =
      G (slabAssemble e hfin δ v (ofs a) (ofs b) H x w x') := by
  simp [sigmaSlabKernel]

omit [MeasurableSpace M₁] [MeasurableSpace M₂] in
theorem sigmaSlabKernel_of_not (v : X) (a b : O) {H : ℤ}
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ)
    {z z' : SigmaCollarVar e hfin δ M₁ M₂ k ofs} (hz : ¬(z.1 = a ∧ z'.1 = b))
    (w : InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) :
    sigmaSlabKernel e hfin δ v a b G z w z' = 0 := by
  rw [sigmaSlabKernel, ite_eq_right_iff]
  exact fun h ↦ absurd h hz

/-- **The kernel on the collars of all classes is measurable** if the integrand is, read on the
two pieces. -/
theorem measurable_sigmaSlabKernel (v : X) (a b : O) {H : ℤ}
    {G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ}
    (hG : ∀ I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k (ofs a) ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × CollarCellVar e hfin δ M₁ M₂ k (ofs b) ↦
      G (slabAssemble e hfin δ v (ofs a) (ofs b) H q.1.1 q.1.2 q.2) I I') (I I' : J) :
    Measurable fun q : (SigmaCollarVar e hfin δ M₁ M₂ k ofs ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × SigmaCollarVar e hfin δ M₁ M₂ k ofs ↦
      sigmaSlabKernel e hfin δ v a b G q.1.1 q.1.2 q.2 I I' := by
  classical
  have hset : MeasurableSet {q : (SigmaCollarVar e hfin δ M₁ M₂ k ofs ×
      InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × SigmaCollarVar e hfin δ M₁ M₂ k ofs |
        q.1.1 ∈ range (Sigma.mk a) ∧ q.2 ∈ range (Sigma.mk b)} :=
    ((MeasurableSet.range_sigmaMk a).preimage measurable_fst.fst).inter
      ((MeasurableSet.range_sigmaMk b).preimage measurable_snd)
  have hf : Measurable fun q : (SigmaCollarVar e hfin δ M₁ M₂ k ofs ×
      InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × SigmaCollarVar e hfin δ M₁ M₂ k ofs ↦
        ((Sigma.getD a (0 : CollarCellVar e hfin δ M₁ M₂ k (ofs a)) q.1.1, q.1.2),
          Sigma.getD b (0 : CollarCellVar e hfin δ M₁ M₂ k (ofs b)) q.2) :=
    (((measurable_sigma_getD (β := fun q ↦ CollarCellVar e hfin δ M₁ M₂ k (ofs q)) a 0).comp
      measurable_fst.fst).prodMk measurable_fst.snd).prodMk
        ((measurable_sigma_getD (β := fun q ↦ CollarCellVar e hfin δ M₁ M₂ k (ofs q)) b 0).comp
          measurable_snd)
  have hmeas := (hG I I').comp hf
  convert hmeas.indicator hset using 1
  funext q
  simp only [indicator_apply, mem_ofPred_eq, mem_range_sigmaMk, sigmaSlabKernel,
    Function.comp_apply]
  split_ifs <;> rfl

/-- **The absolute kernel on the collars of all classes is square integrable exactly when it is
on the two pieces**: the two square integrals are equal. -/
theorem lintegral_transferAbsKernel_sigmaSlabKernel_sq [Finite O] [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] (v : X) (a b : O) {H : ℤ}
    (ν : Measure (InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H))
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ) :
    ∫⁻ p, transferAbsKernel ν (sigmaSlabKernel e hfin δ v a b G) p ^ 2
      ∂(((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod (Measure.count : Measure J)).prod
        ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod Measure.count)) =
    ∫⁻ p, (∫⁻ w, ‖G (slabAssemble e hfin δ v (ofs a) (ofs b) H p.2.1 w p.1.1) p.1.2 p.2.2‖ₑ
      ∂ν) ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ (ofs b)).prod (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs a)).prod Measure.count)) := by
  classical
  set R : Set ((SigmaCollarVar e hfin δ M₁ M₂ k ofs × J) ×
      (SigmaCollarVar e hfin δ M₁ M₂ k ofs × J)) :=
    (range (Sigma.mk b) ×ˢ univ) ×ˢ (range (Sigma.mk a) ×ˢ univ) with hR
  -- the kernel vanishes off the pair of pieces
  have hsupp : (Function.support fun p ↦
      transferAbsKernel ν (sigmaSlabKernel e hfin δ v a b G) p ^ 2) ⊆ R := by
    intro p hp
    by_contra hpR
    refine hp ?_
    have h0 : ∀ w, sigmaSlabKernel e hfin δ v a b G p.2.1 w p.1.1 = 0 := fun w ↦
      sigmaSlabKernel_of_not v a b G (fun h ↦ hpR ⟨⟨mem_range_sigmaMk.2 h.2, mem_univ _⟩,
        ⟨mem_range_sigmaMk.2 h.1, mem_univ _⟩⟩) w
    simp [transferAbsKernel, h0]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  -- the restriction to the pair of pieces is the image of the product of the two collars
  have hm : ∀ q : O, ((Measure.sigma fun q ↦ collarMeasure e hfin δ k μ₁ μ₂ (ofs q)).restrict
      (range (Sigma.mk q))).prod (Measure.count : Measure J) =
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs q)).prod Measure.count).map
          (Prod.map (Sigma.mk q) id) := fun q ↦ by
    rw [Measure.restrict_range_sigmaMk, ← Measure.map_prod_map _ _ (measurable_sigmaMk q)
      measurable_id, Measure.map_id]
  have hres : (((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod (Measure.count : Measure J)).prod
      ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod Measure.count)).restrict R =
      ((((collarMeasure e hfin δ k μ₁ μ₂ (ofs b)).prod (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs a)).prod Measure.count))).map
          (Prod.map (Prod.map (Sigma.mk b) id) (Prod.map (Sigma.mk a) id)) := by
    rw [hR, ← Measure.prod_restrict, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_univ, sigmaCollarMeasure, hm, hm, Measure.map_prod_map _ _
        ((measurable_sigmaMk b).prodMap measurable_id) ((measurable_sigmaMk a).prodMap
          measurable_id)]
  rw [hres, (((measurableEmbedding_sigmaMk b).prodMap MeasurableEmbedding.id).prodMap
    ((measurableEmbedding_sigmaMk a).prodMap MeasurableEmbedding.id)).lintegral_map]
  refine lintegral_congr fun p ↦ ?_
  simp only [transferAbsKernel, Prod.map_fst, Prod.map_snd, id_eq, sigmaSlabKernel_mk]

end Sigma

/-! ### The trace formula -/

section Trace

variable {M₁ M₂ : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂] {k : ℕ}
  (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- **The transfer-matrix trace of a torus cut along a chain with several offsets**: for a torus
`T` with `π : X →+ T` onto with kernel `ℤ (s_r - s₀)`, cut at the levels `h(s_j) + ofs(o_j)` of
the chain `s₀, …, s_r` (`r = m + 2`, `o_r = o₀`, gaps larger than `2δ`), product measures `μ₁`,
`μ₂` on its variables, and matrix-valued integrands `G_j` of the variables of the slabs with
absolute kernels square integrable on their two collars, in every countable Hilbert basis of
`L²(Z ⊗ count)`, `Z` the collar variables of all classes,

`∫ tr (G_{r-1}(D_{r-1}) ⋯ G₀(D₀)) = Tr (𝔖_{r-1} ⋯ 𝔖₀)`,

`D_j` the variables of the slab `j` read on the torus at `s_j` (`readSlab`) and `𝔖_j` the transfer
operator on `L²(Z ⊗ count)` of the kernel of `G_j` from the piece `o_j` to the piece `o_{j+1}`
(`sigmaSlabKernel`). The slabs are listed from the top. All the slab operators act on the one
Hilbert space `L²(Z ⊗ count)`, and the right side is `tr (1 · ∏_l 𝔖_l)`: the trace of a slab
cycle closed by the identity. -/
theorem integral_trace_readSlab_eq_tsum_inner_sigma [Fintype T] [Zero M₁] [Zero M₂]
    {O : Type*} [Finite O] [DecidableEq O] (ofs : O → ℤ) {m : ℕ} {s : Fin (m + 2 + 1) → X}
    {o : Fin (m + 2 + 1) → O} (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ n : ℤ, x = n • (s (Fin.last (m + 2)) - s 0))
    (hπ : π (s (Fin.last (m + 2)) - s 0) = 0) (hP : 0 < h (s (Fin.last (m + 2)) - s 0))
    (hδ0 : 0 ≤ δ) (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last (m + 2)) = o 0)
    (hgap : ∀ j : Fin (m + 2),
      h (s j.castSucc) + ofs (o j.castSucc) + 2 * δ < h (s j.succ) + ofs (o j.succ))
    {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (G : (j : Fin (m + 2)) → SlabCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc))
      (h (s j.succ - s j.castSucc) + ofs (o j.succ)) → Matrix J J ℂ)
    (hG : ∀ j I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc)) ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc))
          (h (s j.succ - s j.castSucc) + ofs (o j.succ))) ×
          CollarCellVar e hfin δ M₁ M₂ k (ofs (o (finRotate (m + 2) j).castSucc)) ↦
      G j (slabAssemble e hfin δ (s j.succ - s j.castSucc) (ofs (o j.castSucc))
        (ofs (o (finRotate (m + 2) j).castSucc)) _ q.1.1 q.1.2 q.2) I I')
    (h2 : ∀ j, ∫⁻ p, (∫⁻ w, ‖G j (slabAssemble e hfin δ (s j.succ - s j.castSucc)
          (ofs (o j.castSucc)) (ofs (o (finRotate (m + 2) j).castSucc)) _ p.2.1 w p.1.1)
            p.1.2 p.2.2‖ₑ ∂(interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc))
              (h (s j.succ - s j.castSucc) + ofs (o j.succ)))) ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ (ofs (o (finRotate (m + 2) j).castSucc))).prod
          Measure.count).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc))).prod Measure.count)) ≠ ⊤)
    {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod
      (Measure.count : Measure J)))) :
    ∫ p, Matrix.trace (List.ofFn fun l : Fin (m + 2) ↦ G l.rev (readSlab π e hfin δ
        (s l.rev.castSucc) (ofs (o l.rev.castSucc))
        (h (s l.rev.succ - s l.rev.castSucc) + ofs (o l.rev.succ)) p)).prod
      ∂((Measure.pi fun _ : CubicalCell T ι k ↦ μ₁).prod
        (Measure.pi fun _ : CubicalCell T ι (k + 1) ↦ μ₂)) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (m + 2) ↦ transferOp
        (interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o l.rev.castSucc))
          (h (s l.rev.succ - s l.rev.castSucc) + ofs (o l.rev.succ)))
        (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂)
        (sigmaSlabKernel e hfin δ (s l.rev.succ - s l.rev.castSucc) (o l.rev.castSucc)
          (o (finRotate (m + 2) l.rev).castSucc) (G l.rev))).prod (b i)⟫_ℂ := by
  classical
  have hgZ : ∀ j : Fin (m + 2), ∀ I I', Measurable fun q : (SigmaCollarVar e hfin δ M₁ M₂ k ofs ×
      InteriorCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc))
        (h (s j.succ - s j.castSucc) + ofs (o j.succ))) × SigmaCollarVar e hfin δ M₁ M₂ k ofs ↦
      sigmaSlabKernel e hfin δ (s j.succ - s j.castSucc) (o j.castSucc)
        (o (finRotate (m + 2) j).castSucc) (G j) q.1.1 q.1.2 q.2 I I' :=
    fun j ↦ measurable_sigmaSlabKernel _ _ _ (hG j)
  have h2Z : ∀ j : Fin (m + 2), ∫⁻ p, transferAbsKernel
      (interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc))
        (h (s j.succ - s j.castSucc) + ofs (o j.succ)))
      (sigmaSlabKernel e hfin δ (s j.succ - s j.castSucc) (o j.castSucc)
        (o (finRotate (m + 2) j).castSucc) (G j)) p ^ 2
        ∂(((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod (Measure.count : Measure J)).prod
          ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod (Measure.count : Measure J))) ≠ ⊤ :=
    fun j ↦ (lintegral_transferAbsKernel_sigmaSlabKernel_sq (J := J) (μ₁ := μ₁) (μ₂ := μ₂)
      (s j.succ - s j.castSucc) (o j.castSucc) (o (finRotate (m + 2) j).castSucc)
      (interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc))
        (h (s j.succ - s j.castSucc) + ofs (o j.succ))) (G j)).trans_ne (h2 j)
  -- the transfer-matrix trace formula on the collars of all classes, the slabs from the top
  rw [tsum_inner_list_prod_eq_integral_trace_transferKernel
    (ζ := sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂)
    (S := fun l : Fin (m + 2) ↦ InteriorCellVar e hfin δ M₁ M₂ k (ofs (o l.rev.castSucc))
      (h (s l.rev.succ - s l.rev.castSucc) + ofs (o l.rev.succ)))
    (ν := fun l ↦ interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o l.rev.castSucc))
      (h (s l.rev.succ - s l.rev.castSucc) + ofs (o l.rev.succ)))
    (g := fun l ↦ sigmaSlabKernel e hfin δ (s l.rev.succ - s l.rev.castSucc) (o l.rev.castSucc)
      (o (finRotate (m + 2) l.rev).castSucc) (G l.rev))
    (fun l ↦ hgZ l.rev) (fun l ↦ h2Z l.rev) _
    (fun l ↦ hasL2Kernel_transferOp (hgZ l.rev) (h2Z l.rev)) b]
  -- the torus variables as the variables of the blocks
  have ho' : ofs (o (Fin.last (m + 2))) = ofs (o 0) := by rw [ho]
  have hmp := measurePreserving_torusPairSplit (π := π) (e := e) (hfin := hfin) (δ := δ)
    (s := s) (o := fun j ↦ ofs (o j)) (k := k) μ₁ μ₂ hsurj hker hπ hP hδ0 hδ ho' hgap
  set F : ((j : Fin (m + 2)) → CollarCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc))) ×
      ((j : Fin (m + 2)) → InteriorCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc))
        (h (s j.succ - s j.castSucc) + ofs (o j.succ))) → ℂ := fun q ↦
    Matrix.trace (List.ofFn fun l : Fin (m + 2) ↦ G l.rev (slabAssemble e hfin δ
      (s l.rev.succ - s l.rev.castSucc) (ofs (o l.rev.castSucc))
      (ofs (o (finRotate (m + 2) l.rev).castSucc)) _ (q.1 l.rev) (q.2 l.rev)
      (q.1 (finRotate (m + 2) l.rev)))).prod with hF
  have hLHS : (fun p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂) ↦
      Matrix.trace (List.ofFn fun l : Fin (m + 2) ↦ G l.rev (readSlab π e hfin δ
        (s l.rev.castSucc) (ofs (o l.rev.castSucc))
        (h (s l.rev.succ - s l.rev.castSucc) + ofs (o l.rev.succ)) p)).prod) =
      fun p ↦ F (torusPairSplit π e hfin δ s (fun j ↦ ofs (o j)) M₁ M₂ k hsurj hker hπ hP hδ0 hδ
        ho' hgap p) := by
    funext p
    simp only [hF]
    refine congrArg (fun L ↦ Matrix.trace (List.prod L)) (List.ofFn_inj.2 (funext fun l ↦ ?_))
    rw [readSlab_eq_slabAssemble (o := fun j ↦ ofs (o j)) hsurj hker hπ hP hδ0 hδ ho' hgap p
      l.rev]
  rw [hLHS, hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) F]
  -- the slabs listed from the bottom
  have hRmp : MeasurePreserving
      (((MeasurableEquiv.piCongrLeft (fun _ ↦ SigmaCollarVar e hfin δ M₁ M₂ k ofs)
        Fin.revPerm).symm.prodCongr (MeasurableEquiv.piCongrLeft (fun j : Fin (m + 2) ↦
          InteriorCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc))
            (h (s j.succ - s j.castSucc) + ofs (o j.succ))) Fin.revPerm).symm :
        (Fin (m + 2) → SigmaCollarVar e hfin δ M₁ M₂ k ofs) ×
          ((j : Fin (m + 2)) → InteriorCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc))
            (h (s j.succ - s j.castSucc) + ofs (o j.succ))) ≃ᵐ
        (Fin (m + 2) → SigmaCollarVar e hfin δ M₁ M₂ k ofs) ×
          ((l : Fin (m + 2)) → InteriorCellVar e hfin δ M₁ M₂ k (ofs (o l.rev.castSucc))
            (h (s l.rev.succ - s l.rev.castSucc) + ofs (o l.rev.succ)))))
      ((Measure.pi fun _ : Fin (m + 2) ↦ sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod
        (Measure.pi fun j : Fin (m + 2) ↦ interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc))
          (h (s j.succ - s j.castSucc) + ofs (o j.succ))))
      ((Measure.pi fun _ : Fin (m + 2) ↦ sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod
        (Measure.pi fun l : Fin (m + 2) ↦ interiorMeasure e hfin δ k μ₁ μ₂
          (ofs (o l.rev.castSucc)) (h (s l.rev.succ - s l.rev.castSucc) + ofs (o l.rev.succ)))) :=
    (measurePreserving_piCongrLeft
      (fun _ : Fin (m + 2) ↦ sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) Fin.revPerm).symm.prod
    (measurePreserving_piCongrLeft (fun j : Fin (m + 2) ↦
      interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc))
        (h (s j.succ - s j.castSucc) + ofs (o j.succ))) Fin.revPerm).symm
  rw [← hRmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  -- the cyclic integrand vanishes unless the collar variable of each cut lies in its piece
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (univ.pi fun j : Fin (m + 2) ↦ range (Sigma.mk (o j.castSucc))) ×ˢ univ) ?_)
  swap
  · rintro q hq
    have hq' : q.1 ∉ univ.pi fun j : Fin (m + 2) ↦ range (Sigma.mk (o j.castSucc)) :=
      fun h' ↦ hq ⟨h', mem_univ _⟩
    simp only [mem_univ_pi, not_forall, mem_range_sigmaMk] at hq'
    obtain ⟨j, hj⟩ := hq'
    have hj' : (q.1 j.rev.rev).1 ≠ o j.rev.rev.castSucc := by rwa [Fin.rev_rev]
    refine (congrArg Matrix.trace (List.prod_eq_zero (List.mem_ofFn.2 ⟨j.rev, ?_⟩))).trans
      (Matrix.trace_zero _ _)
    exact sigmaSlabKernel_of_not _ _ _ _ (fun h' ↦ hj' h'.1) _
  -- the product measure on those points is the product of the collar measures of the classes
  have hι := measurableEmbedding_pi_sigmaMk
    (β := fun q ↦ CollarCellVar e hfin δ M₁ M₂ k (ofs q)) (fun j : Fin (m + 2) ↦ o j.castSucc)
  rw [← Measure.prod_restrict, Measure.restrict_univ, sigmaCollarMeasure,
    Measure.restrict_pi_sigma (fun q ↦ collarMeasure e hfin δ k μ₁ μ₂ (ofs q))
      (fun j : Fin (m + 2) ↦ o j.castSucc),
    ← Measure.map_id (μ := Measure.pi fun j : Fin (m + 2) ↦
      interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc))
        (h (s j.succ - s j.castSucc) + ofs (o j.succ))),
    Measure.map_prod_map _ _ hι.measurable measurable_id,
    (hι.prodMap MeasurableEmbedding.id).integral_map (G := ℂ), Measure.map_id]
  refine integral_congr_ae (G := ℂ) (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [hF]
  refine congrArg (fun L ↦ Matrix.trace (List.prod L)) (List.ofFn_inj.2 (funext fun l ↦ ?_))
  change _ = sigmaSlabKernel e hfin δ (s l.rev.succ - s l.rev.castSucc) (o l.rev.castSucc)
    (o (finRotate (m + 2) l.rev).castSucc) (G l.rev) ⟨o l.rev.castSucc, q.1 l.rev⟩ (q.2 l.rev)
    ⟨o ((finRotate (m + 2)).symm l).rev.castSucc, q.1 ((finRotate (m + 2)).symm l).rev⟩
  rw [rev_finRotate_symm]
  exact (sigmaSlabKernel_mk _ _ _ _ _ _ _).symm

end Trace

end CubicalCochain
