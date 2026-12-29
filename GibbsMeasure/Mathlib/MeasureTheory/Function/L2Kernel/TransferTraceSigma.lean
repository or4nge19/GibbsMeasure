/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTrace
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferReflection
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferRelabel
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.SigmaCongr
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.SigmaPi
public import GibbsMeasure.Mathlib.Analysis.Convolution.Young

/-!
# The transfer-matrix trace formula with several kinds of mirrors

A chain of `m + 2` slabs whose mirrors are of several kinds `q ∈ O` (site planes, link planes,
diagonal levels, …), the mirror `j` of the kind `o_j` (`o_{m+2} = o₀`) with the configuration space
`Z (o_j)` and the measure `ζ (o_j)`, and the slab `l` with an interior `S l` and a matrix-valued
integrand `g l` of its lower mirror, its interior and its upper mirror. On the disjoint union
`Σ q, Z q` with the disjoint-union measure, the kernel of `g l` (`sigmaKernel`) is `g l` on the
pair of pieces of its two mirrors and `0` elsewhere, and

`∫ tr (g_{m+1} ⋯ g_0) d(∏ⱼ ζ (o_j) ⊗ ∏ₗ νₗ) = Tr (𝔖_{m+1} ⋯ 𝔖_0)`

(`integral_trace_eq_tsum_inner_sigmaKernel`). The cyclic integrand of the single-space formula
(`MeasureTheory.tsum_inner_list_prod_eq_integral_trace_transferKernel`) vanishes unless the
mirror variable `j` lies in the piece `o_j`, and the product measure on those points is the
product of the measures of the kinds (`MeasureTheory.Measure.restrict_pi_sigma`).

A slab from the piece `b` to the piece `a` whose integrand is the reflection of that of a slab from
`a` to `b` has the adjoint transfer operator (`transferOp_sigmaKernel_eq_adjoint`, from
`MeasureTheory.transferOp_eq_comp_adjoint_comp` with the identity relabelings).

This is the abstract half of `CubicalCochain.integral_trace_readSlab_eq_tsum_inner_sigma`, for
mirror spaces that are not collars of a cubical chain (the dual mirror spaces of [LP1] §4.2: the
cells of a level and the Gram variables of its cut cells).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {O : Type*} {Z : O → Type*} [∀ q, MeasurableSpace (Z q)] [∀ q, Zero (Z q)]
  [DecidableEq O] {S : Type*} [MeasurableSpace S] {J : Type*}

/-! ### The kernel of a slab on the disjoint union of the mirror spaces -/

/-- **The kernel on the disjoint union of the mirror spaces of a slab integrand `g` from the
piece `a` to the piece `b`**: `g` on the pair of pieces `(a, b)` and `0` on every other pair. -/
noncomputable def sigmaKernel (a b : O) (g : Z a → S → Z b → Matrix J J ℂ) :
    (Σ q, Z q) → S → (Σ q, Z q) → Matrix J J ℂ := fun z w z' ↦
  if z.1 = a ∧ z'.1 = b then g (Sigma.getD a 0 z) w (Sigma.getD b 0 z') else 0

omit [∀ q, MeasurableSpace (Z q)] [MeasurableSpace S] in
theorem sigmaKernel_mk (a b : O) (g : Z a → S → Z b → Matrix J J ℂ) (x : Z a) (w : S)
    (x' : Z b) : sigmaKernel a b g ⟨a, x⟩ w ⟨b, x'⟩ = g x w x' := by
  simp [sigmaKernel, Sigma.getD_mk_self]

omit [∀ q, MeasurableSpace (Z q)] [MeasurableSpace S] in
theorem sigmaKernel_of_not (a b : O) (g : Z a → S → Z b → Matrix J J ℂ) {z z' : Σ q, Z q}
    (hz : ¬(z.1 = a ∧ z'.1 = b)) (w : S) : sigmaKernel a b g z w z' = 0 := by
  rw [sigmaKernel, ite_eq_right_iff]
  exact fun h ↦ absurd h hz

/-- **The kernel on the disjoint union is measurable** if the integrand is. -/
theorem measurable_sigmaKernel (a b : O) {g : Z a → S → Z b → Matrix J J ℂ}
    (hg : ∀ I I', Measurable fun q : (Z a × S) × Z b ↦ g q.1.1 q.1.2 q.2 I I') (I I' : J) :
    Measurable fun q : ((Σ q, Z q) × S) × (Σ q, Z q) ↦ sigmaKernel a b g q.1.1 q.1.2 q.2 I I' := by
  classical
  have hset : MeasurableSet {q : ((Σ q, Z q) × S) × (Σ q, Z q) |
      q.1.1 ∈ range (Sigma.mk a) ∧ q.2 ∈ range (Sigma.mk b)} :=
    ((MeasurableSet.range_sigmaMk a).preimage measurable_fst.fst).inter
      ((MeasurableSet.range_sigmaMk b).preimage measurable_snd)
  have hf : Measurable fun q : ((Σ q, Z q) × S) × (Σ q, Z q) ↦
      ((Sigma.getD a (0 : Z a) q.1.1, q.1.2), Sigma.getD b (0 : Z b) q.2) :=
    (((measurable_sigma_getD (β := Z) a 0).comp measurable_fst.fst).prodMk
      measurable_fst.snd).prodMk ((measurable_sigma_getD (β := Z) b 0).comp measurable_snd)
  have hmeas := (hg I I').comp hf
  convert hmeas.indicator hset using 1
  funext q
  simp only [indicator_apply, mem_ofPred_eq, mem_range_sigmaMk, sigmaKernel,
    Function.comp_apply]
  split_ifs <;> rfl

variable (ζ : ∀ q, Measure (Z q)) [∀ q, SigmaFinite (ζ q)]

/-- **The absolute kernel on the disjoint union is square integrable exactly when it is on the two
pieces**: the two square integrals are equal. -/
theorem lintegral_transferAbsKernel_sigmaKernel_sq [Finite O] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] (a b : O) (ν : Measure S) (g : Z a → S → Z b → Matrix J J ℂ) :
    ∫⁻ p, transferAbsKernel ν (sigmaKernel a b g) p ^ 2
      ∂(((Measure.sigma ζ).prod (Measure.count : Measure J)).prod
        ((Measure.sigma ζ).prod Measure.count)) =
    ∫⁻ p, (∫⁻ w, ‖g p.2.1 w p.1.1 p.1.2 p.2.2‖ₑ ∂ν) ^ 2
      ∂(((ζ b).prod (Measure.count : Measure J)).prod ((ζ a).prod Measure.count)) := by
  classical
  set R : Set (((Σ q, Z q) × J) × ((Σ q, Z q) × J)) :=
    (range (Sigma.mk b) ×ˢ univ) ×ˢ (range (Sigma.mk a) ×ˢ univ) with hR
  have hsupp : (Function.support fun p ↦ transferAbsKernel ν (sigmaKernel a b g) p ^ 2) ⊆ R := by
    intro p hp
    by_contra hpR
    refine hp ?_
    have h0 : ∀ w, sigmaKernel a b g p.2.1 w p.1.1 = 0 := fun w ↦
      sigmaKernel_of_not a b g (fun h ↦ hpR ⟨⟨mem_range_sigmaMk.2 h.2, mem_univ _⟩,
        ⟨mem_range_sigmaMk.2 h.1, mem_univ _⟩⟩) w
    simp [transferAbsKernel, h0]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  have hm : ∀ q : O, ((Measure.sigma ζ).restrict (range (Sigma.mk q))).prod
      (Measure.count : Measure J) = ((ζ q).prod Measure.count).map (Prod.map (Sigma.mk q) id) :=
    fun q ↦ by
      rw [Measure.restrict_range_sigmaMk, ← Measure.map_prod_map _ _ (measurable_sigmaMk q)
        measurable_id, Measure.map_id]
  have hres : (((Measure.sigma ζ).prod (Measure.count : Measure J)).prod
      ((Measure.sigma ζ).prod Measure.count)).restrict R =
      ((((ζ b).prod (Measure.count : Measure J)).prod ((ζ a).prod Measure.count))).map
        (Prod.map (Prod.map (Sigma.mk b) id) (Prod.map (Sigma.mk a) id)) := by
    rw [hR, ← Measure.prod_restrict, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_univ, hm, hm, Measure.map_prod_map _ _
        ((measurable_sigmaMk b).prodMap measurable_id) ((measurable_sigmaMk a).prodMap
          measurable_id)]
  rw [hres, (((measurableEmbedding_sigmaMk b).prodMap MeasurableEmbedding.id).prodMap
    ((measurableEmbedding_sigmaMk a).prodMap MeasurableEmbedding.id)).lintegral_map]
  refine lintegral_congr fun p ↦ ?_
  simp only [transferAbsKernel, Prod.map_fst, Prod.map_snd, id_eq, sigmaKernel_mk]

/-! ### The trace formula -/

/-- **The transfer-matrix trace formula with several kinds of mirrors**: for slab integrands
`g l` from the mirror of kind `o_l` to the mirror of kind `o_{l+1}` with absolute kernels square
integrable on their two mirrors, in every countable Hilbert basis of `L²((Σ q, Z q) ⊗ count)`,

`∫ tr (g_{m+1}(x_{m+1}, w_{m+1}, x_{m+2}) ⋯ g_0(x_0, w_0, x_1)) = Tr (𝔖_{m+1} ⋯ 𝔖_0)`,

`x_{m+2} = x_0`, `𝔖_l` the transfer operator of `sigmaKernel (o_l) (o_{l+1}) (g l)`. -/
theorem integral_trace_eq_tsum_inner_sigmaKernel [Finite O]
    [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] {m : ℕ}
    (o : Fin (m + 2 + 1) → O) {S : Fin (m + 2) → Type*} [∀ l, MeasurableSpace (S l)]
    (ν : ∀ l, Measure (S l)) [∀ l, SigmaFinite (ν l)]
    (g : ∀ l : Fin (m + 2), Z (o l.castSucc) → S l → Z (o (finRotate (m + 2) l).castSucc) →
      Matrix J J ℂ)
    (hg : ∀ l I I', Measurable fun q : (Z (o l.castSucc) × S l) ×
      Z (o (finRotate (m + 2) l).castSucc) ↦ g l q.1.1 q.1.2 q.2 I I')
    (h2 : ∀ l, ∫⁻ p, (∫⁻ w, ‖g l p.2.1 w p.1.1 p.1.2 p.2.2‖ₑ ∂ν l) ^ 2
      ∂(((ζ (o (finRotate (m + 2) l).castSucc)).prod (Measure.count : Measure J)).prod
        ((ζ (o l.castSucc)).prod Measure.count)) ≠ ⊤)
    {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 ((Measure.sigma ζ).prod (Measure.count : Measure J)))) :
    ∫ p, Matrix.trace (List.ofFn fun l : Fin (m + 2) ↦ g l.rev (p.1 l.rev) (p.2 l.rev)
        (p.1 (finRotate (m + 2) l.rev))).prod
      ∂((Measure.pi fun j : Fin (m + 2) ↦ ζ (o j.castSucc)).prod (Measure.pi ν)) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (m + 2) ↦ transferOp (ν l.rev) (Measure.sigma ζ)
        (sigmaKernel (o l.rev.castSucc) (o (finRotate (m + 2) l.rev).castSucc)
          (g l.rev))).prod (b i)⟫_ℂ := by
  classical
  have hgZ : ∀ l I I', Measurable fun q : ((Σ q, Z q) × S l) × (Σ q, Z q) ↦
      sigmaKernel (o l.castSucc) (o (finRotate (m + 2) l).castSucc) (g l) q.1.1 q.1.2 q.2 I I' :=
    fun l ↦ measurable_sigmaKernel _ _ (hg l)
  have h2Z : ∀ l, ∫⁻ p, transferAbsKernel (ν l)
      (sigmaKernel (o l.castSucc) (o (finRotate (m + 2) l).castSucc) (g l)) p ^ 2
        ∂(((Measure.sigma ζ).prod (Measure.count : Measure J)).prod
          ((Measure.sigma ζ).prod (Measure.count : Measure J))) ≠ ⊤ :=
    fun l ↦ (lintegral_transferAbsKernel_sigmaKernel_sq ζ _ _ (ν l) (g l)).trans_ne (h2 l)
  rw [tsum_inner_list_prod_eq_integral_trace_transferKernel (ζ := Measure.sigma ζ)
    (S := fun l : Fin (m + 2) ↦ S l.rev) (ν := fun l ↦ ν l.rev)
    (g := fun l ↦ sigmaKernel (o l.rev.castSucc) (o (finRotate (m + 2) l.rev).castSucc)
      (g l.rev))
    (fun l ↦ hgZ l.rev) (fun l ↦ h2Z l.rev) _
    (fun l ↦ hasL2Kernel_transferOp (hgZ l.rev) (h2Z l.rev)) b]
  -- the slabs listed from the bottom
  have hRmp : MeasurePreserving
      (((MeasurableEquiv.piCongrLeft (fun _ ↦ Σ q, Z q) Fin.revPerm).symm.prodCongr
        (MeasurableEquiv.piCongrLeft (fun l : Fin (m + 2) ↦ S l) Fin.revPerm).symm :
        (Fin (m + 2) → Σ q, Z q) × ((l : Fin (m + 2)) → S l) ≃ᵐ
          (Fin (m + 2) → Σ q, Z q) × ((l : Fin (m + 2)) → S l.rev)))
      ((Measure.pi fun _ : Fin (m + 2) ↦ Measure.sigma ζ).prod (Measure.pi ν))
      ((Measure.pi fun _ : Fin (m + 2) ↦ Measure.sigma ζ).prod
        (Measure.pi fun l : Fin (m + 2) ↦ ν l.rev)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (m + 2) ↦ Measure.sigma ζ) Fin.revPerm).symm.prod
      (measurePreserving_piCongrLeft ν Fin.revPerm).symm
  rw [← hRmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  -- the cyclic integrand vanishes unless the mirror variable of each cut lies in its piece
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
    exact sigmaKernel_of_not _ _ _ (fun h' ↦ hj' h'.1) _
  -- the product measure on those points is the product of the measures of the kinds
  have hι := measurableEmbedding_pi_sigmaMk (β := Z) (fun j : Fin (m + 2) ↦ o j.castSucc)
  rw [← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_pi_sigma ζ (fun j : Fin (m + 2) ↦ o j.castSucc),
    ← Measure.map_id (μ := Measure.pi ν),
    Measure.map_prod_map _ _ hι.measurable measurable_id,
    (hι.prodMap MeasurableEmbedding.id).integral_map (G := ℂ), Measure.map_id]
  refine integral_congr_ae (G := ℂ) (Filter.Eventually.of_forall fun q ↦ ?_)
  refine congrArg (fun L ↦ Matrix.trace (List.prod L)) (List.ofFn_inj.2 (funext fun l ↦ ?_))
  change _ = sigmaKernel (o l.rev.castSucc) (o (finRotate (m + 2) l.rev).castSucc) (g l.rev)
    ⟨o l.rev.castSucc, q.1 l.rev⟩ (q.2 l.rev)
    ⟨o ((finRotate (m + 2)).symm l).rev.castSucc, q.1 ((finRotate (m + 2)).symm l).rev⟩
  have hrev : ((finRotate (m + 2)).symm l).rev = finRotate (m + 2) l.rev := by
    obtain ⟨l', rfl⟩ := (finRotate (m + 2)).surjective l
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega
  rw [hrev]
  exact (sigmaKernel_mk _ _ _ _ _ _).symm

/-! ### The reflection rule -/

open scoped ComplexConjugate in
/-- **The reflection rule on the disjoint union of the mirror spaces** ([LP1]
`eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`): if the integrand `g'` of a slab from the piece `b`
to the piece `a` is the reflection of the integrand `g` of a slab from `a` to `b`,
`g'(z, w, z')_{I' I} = conj g(z', θ w, z)_{I I'}` with `θ` measure preserving between the
interiors, and the absolute kernel of `g` is square integrable on its two mirrors, the transfer
operator of `g'` is the adjoint of that of `g`. -/
theorem transferOp_sigmaKernel_eq_adjoint [Finite O] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {S' : Type*} [MeasurableSpace S'] {ν : Measure S}
    {ν' : Measure S'} [SigmaFinite ν] [SigmaFinite ν'] {a b : O}
    {g : Z a → S → Z b → Matrix J J ℂ} {g' : Z b → S' → Z a → Matrix J J ℂ} (θ : S' ≃ᵐ S)
    (hθ : MeasurePreserving θ ν' ν)
    (hrel : ∀ z w z' I' I, g' z w z' I' I = conj (g z' (θ w) z I I'))
    (hg : ∀ I I', Measurable fun q : (Z a × S) × Z b ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, (∫⁻ w, ‖g p.2.1 w p.1.1 p.1.2 p.2.2‖ₑ ∂ν) ^ 2
      ∂(((ζ b).prod (Measure.count : Measure J)).prod ((ζ a).prod Measure.count)) ≠ ⊤) :
    transferOp ν' (Measure.sigma ζ) (sigmaKernel b a g') =
      ContinuousLinearMap.adjoint (transferOp ν (Measure.sigma ζ) (sigmaKernel a b g)) := by
  have hrelS : ∀ (x : Σ q, Z q) (w : S') (x' : Σ q, Z q) (I' I : J),
      sigmaKernel b a g' x w x' I' I = conj (sigmaKernel a b g
        ((MeasurableEquiv.refl ((Σ q, Z q) × J)) (x', I')).1 (θ w)
        ((MeasurableEquiv.refl ((Σ q, Z q) × J)) (x, I)).1
        ((MeasurableEquiv.refl ((Σ q, Z q) × J)) (x, I)).2
        ((MeasurableEquiv.refl ((Σ q, Z q) × J)) (x', I')).2) := by
    intro x w x' I' I
    simp only [MeasurableEquiv.refl_apply, sigmaKernel]
    by_cases hx : x.1 = b ∧ x'.1 = a
    · rw [ite_eq_left hx, ite_eq_left hx.symm, hrel]
    · rw [ite_eq_right hx, ite_eq_right fun h ↦ hx h.symm]
      simp
  have key := transferOp_eq_comp_adjoint_comp (ζ := Measure.sigma ζ) θ hθ
    (MeasurableEquiv.refl _) (MeasurableEquiv.refl _) (MeasurePreserving.id _)
    (MeasurePreserving.id _) hrelS (measurable_sigmaKernel a b hg)
    ((lintegral_transferAbsKernel_sigmaKernel_sq ζ a b ν g).trans_ne h2)
  refine key.trans (ContinuousLinearMap.ext fun f ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  have hB : Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.refl ((Σ q, Z q) × J)).symm
      (MeasurePreserving.id _).symm f = f :=
    Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans (ae_of_all _ fun z ↦ rfl))
  rw [hB]
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans (ae_of_all _ fun z ↦ rfl))

open scoped ComplexConjugate Matrix in
/-- **The signed reflection rule for block kernels on the disjoint union of the mirror spaces**
([LP1] `eq:slab-operator-rules`, a reflection composed with a translation): for block integrands
`g(z, w, z') = (E(z, w, z') placed on the pieces (a, b))ᵀ` from `a` to `b` and
`g'(z, w, z') = (E'(z, w, z') placed on (b, a))ᵀ` from `b` to `a` with
`E'(z, w, z')_{K K''} = σ(K'') conj E(ρ z', θ w, z)_{f K'', K}`, `θ`, `ρ` measure preserving, `f`
relabelings of the blocks and `|σ| = 1`, the transfer operator of `g'` is `U 𝔖[g]⋆` with the
unitary `U = M_σ V_{ρ, f}` (`unitMul_comp_compMeasurePreserving_mem_unitary`). -/
theorem exists_transferOp_sigmaKernel_eq_comp_adjoint [Finite O] {Φ : O → Type*}
    [MeasurableSpace (Σ q, Φ q)] [Countable (Σ q, Φ q)] [MeasurableSingletonClass (Σ q, Φ q)]
    {S' : Type*} [MeasurableSpace S'] {ν : Measure S} {ν' : Measure S'} [SigmaFinite ν]
    [SigmaFinite ν'] {a b : O} {E : Z a → S → Z b → Matrix (Φ a) (Φ b) ℂ}
    {E' : Z b → S' → Z a → Matrix (Φ b) (Φ a) ℂ} (θ : S' ≃ᵐ S) (hθ : MeasurePreserving θ ν' ν)
    (ρ : ∀ q, Z q ≃ᵐ Z q) (hρ : ∀ q, MeasurePreserving (ρ q) (ζ q) (ζ q)) (f : ∀ q, Φ q ≃ Φ q)
    (σ : ∀ q, Φ q → ℂ) (hσ : ∀ q x, ‖σ q x‖ = 1)
    (hrel : ∀ z w z' K K'', E' z w z' K K'' = σ a K'' * conj (E (ρ a z') (θ w) z (f a K'') K))
    (hg : ∀ I I', Measurable fun q : (Z a × S) × Z b ↦
      (Matrix.sigmaBlock a b (E q.1.1 q.1.2 q.2))ᵀ I I')
    (h2 : ∫⁻ p, (∫⁻ w, ‖(Matrix.sigmaBlock a b (E p.2.1 w p.1.1))ᵀ p.1.2 p.2.2‖ₑ ∂ν) ^ 2
      ∂(((ζ b).prod (Measure.count : Measure (Σ q, Φ q))).prod ((ζ a).prod Measure.count)) ≠
        ⊤) :
    ∃ U ∈ unitary (Lp ℂ 2 ((Measure.sigma ζ).prod (Measure.count : Measure (Σ q, Φ q))) →L[ℂ]
        Lp ℂ 2 ((Measure.sigma ζ).prod (Measure.count : Measure (Σ q, Φ q)))),
      transferOp ν' (Measure.sigma ζ)
          (sigmaKernel b a fun z w z' ↦ (Matrix.sigmaBlock b a (E' z w z'))ᵀ) =
        U ∘L ContinuousLinearMap.adjoint (transferOp ν (Measure.sigma ζ)
          (sigmaKernel a b fun z w z' ↦ (Matrix.sigmaBlock a b (E z w z'))ᵀ)) := by
  classical
  set A : (Σ q, Z q) × (Σ q, Φ q) ≃ᵐ (Σ q, Z q) × (Σ q, Φ q) :=
    (MeasurableEquiv.sigmaCongrRight ρ).prodCongr
      (MeasurableEquiv.ofCountable (Equiv.sigmaCongrRight f)) with hAdef
  have hA : MeasurePreserving A ((Measure.sigma ζ).prod Measure.count)
      ((Measure.sigma ζ).prod Measure.count) :=
    (MeasurePreserving.sigmaCongrRight ρ hρ).prod
      (MeasurableEquiv.measurePreserving_count (MeasurableEquiv.ofCountable _))
  set s : (Σ q, Z q) × (Σ q, Φ q) → ℂ := fun p ↦ σ p.2.1 p.2.2 with hsdef
  have hs : Measurable s :=
    (measurable_of_countable fun I : Σ q, Φ q ↦ σ I.1 I.2).comp measurable_snd
  have h1 : ∀ y, ‖s y‖ = 1 := fun y ↦ hσ _ _
  have hrelS : ∀ x w x' I' I,
      sigmaKernel b a (fun z w z' ↦ (Matrix.sigmaBlock b a (E' z w z'))ᵀ) x w x' I' I =
        s (x', I') * conj (sigmaKernel a b (fun z w z' ↦ (Matrix.sigmaBlock a b (E z w z'))ᵀ)
          (A (x', I')).1 (θ w) ((MeasurableEquiv.refl _) (x, I)).1
          ((MeasurableEquiv.refl _) (x, I)).2 (A (x', I')).2) := by
    rintro ⟨c, z⟩ w ⟨c', z'⟩ ⟨d', K''⟩ ⟨d, K⟩
    have hAx : A (⟨c', z'⟩, ⟨d', K''⟩) = (⟨c', ρ c' z'⟩, ⟨d', f d' K''⟩) := rfl
    rw [hAx, MeasurableEquiv.refl_apply]
    change _ = σ d' K'' * _
    by_cases hc : c = b ∧ c' = a
    · obtain ⟨rfl, rfl⟩ := hc
      rw [sigmaKernel_mk, sigmaKernel_mk, Matrix.transpose_apply, Matrix.transpose_apply]
      by_cases hd : d = c ∧ d' = c'
      · obtain ⟨rfl, rfl⟩ := hd
        rw [Matrix.sigmaBlock_apply_mk, Matrix.sigmaBlock_apply_mk, hrel]
      · simp only [Matrix.sigmaBlock, Matrix.of_apply, hd, dite_false]
        rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hd ⟨h.2, h.1⟩)]
        simp
    · rw [sigmaKernel_of_not _ _ _ hc, sigmaKernel_of_not _ _ _ fun h ↦ hc ⟨h.2, h.1⟩]
      simp
  have key := transferOp_eq_unitMul_comp_adjoint_comp (ζ := Measure.sigma ζ) θ hθ A
    (MeasurableEquiv.refl _) hA (MeasurePreserving.id _) s hs h1 hrelS
    (measurable_sigmaKernel a b hg)
    ((lintegral_transferAbsKernel_sigmaKernel_sq ζ a b ν _).trans_ne h2)
  refine ⟨(Lp.unitMulₗᵢ s hs h1).toContinuousLinearMap ∘L
    (Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap,
    unitMul_comp_compMeasurePreserving_mem_unitary A hA s hs h1, key.trans ?_⟩
  · refine ContinuousLinearMap.ext fun F ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    have hB : Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.refl ((Σ q, Z q) × (Σ q, Φ q))).symm
        (MeasurePreserving.id _).symm F = F :=
      Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans (ae_of_all _ fun z ↦ rfl))
    rw [hB]

/-! ### A Hilbert–Schmidt bound for kernels on mirror spaces with Gram variables -/

section HilbertSchmidt

/-- **The iterated Hilbert–Schmidt integral of a kernel dominated by a slab weight and
square-integrable Gram envelopes is finite.** The mirror spaces are products `Z × E` (the cells
in a level and the Gram variables of its cut cells). If `∫ a(x, ·, x') ≤ c(x) c'(x') K`,
`∫ U(x, y, x', ·)² ≤ B`, `∫ V(x, y, x', ·)² ≤ B` and `c`, `c'` are square integrable, then
`∫∫ (∫ C a) (∫ C a (U V)²) < ∞` over the two mirror spaces: the bound of the square of the
absolute kernel of `‖g‖ ≤ C a U V` by the weighted Cauchy–Schwarz inequality. -/
theorem lintegral_lintegral_mul_gram_ne_top {Z Z' E E' S : Type*} [MeasurableSpace Z]
    [MeasurableSpace Z'] [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace S]
    (ζ : Measure Z) (ζ' : Measure Z') (μE : Measure E) (μE' : Measure E') (ν : Measure S)
    [SigmaFinite ζ] [SigmaFinite ζ'] [SigmaFinite μE] [SigmaFinite μE'] [SigmaFinite ν]
    {a : Z → S → Z' → ℝ≥0∞} {U : Z → S → Z' → E → ℝ≥0∞} {V : Z → S → Z' → E' → ℝ≥0∞}
    (ha : Measurable fun t : (Z × S) × Z' ↦ a t.1.1 t.1.2 t.2)
    (hU : Measurable fun t : ((Z × S) × Z') × E ↦ U t.1.1.1 t.1.1.2 t.1.2 t.2)
    (hV : Measurable fun t : ((Z × S) × Z') × E' ↦ V t.1.1.1 t.1.1.2 t.1.2 t.2)
    {c : Z → ℝ≥0∞} {c' : Z' → ℝ≥0∞} (hc : Measurable c) (hc' : Measurable c') {K B C : ℝ≥0∞}
    (hK : K ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤) (hay : ∀ x x', ∫⁻ y, a x y x' ∂ν ≤ c x * c' x' * K)
    (hUB : ∀ x y x', ∫⁻ η, U x y x' η ^ 2 ∂μE ≤ B)
    (hVB : ∀ x y x', ∫⁻ η', V x y x' η' ^ 2 ∂μE' ≤ B)
    (hc2 : ∫⁻ x, c x ^ 2 ∂ζ ≠ ⊤) (hc2' : ∫⁻ x', c' x' ^ 2 ∂ζ' ≠ ⊤) :
    ∫⁻ ξ', ∫⁻ ξ, (∫⁻ y, C * a ξ.1 y ξ'.1 ∂ν) *
        (∫⁻ y, C * a ξ.1 y ξ'.1 * (U ξ.1 y ξ'.1 ξ.2 * V ξ.1 y ξ'.1 ξ'.2) ^ 2 ∂ν)
      ∂(ζ.prod μE) ∂(ζ'.prod μE') ≠ ⊤ := by
  set W : Z → Z' → ℝ≥0∞ := fun x x' ↦ ∫⁻ y, C * a x y x' ∂ν with hW
  set R' : Z → Z' → E' → ℝ≥0∞ := fun x x' η' ↦ ∫⁻ y, C * a x y x' * V x y x' η' ^ 2 ∂ν
    with hR'
  have hWle (x : Z) (x' : Z') : W x x' ≤ C * (c x * c' x' * K) := by
    simp only [hW]
    rw [lintegral_const_mul' _ _ hC]
    exact mul_le_mul_right (hay x x') _
  -- the Gram variables of the upper level of the slab
  have hRη (x : Z) (x' : Z') (η' : E') :
      ∫⁻ η, ∫⁻ y, C * a x y x' * (U x y x' η * V x y x' η') ^ 2 ∂ν ∂μE ≤ B * R' x x' η' := by
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by
      have h1 := ha.comp (f := fun t : E × S ↦ ((x, t.2), x')) (by fun_prop)
      have h2 := hU.comp (f := fun t : E × S ↦ (((x, t.2), x'), t.1)) (by fun_prop)
      have h3 := hV.comp (f := fun t : E × S ↦ (((x, t.2), x'), η')) (by fun_prop)
      exact (measurable_const.mul h1).mul ((h2.mul h3).pow_const 2)))]
    simp only [hR']
    rw [← lintegral_const_mul' _ _ hB]
    refine lintegral_mono fun y ↦ ?_
    have hUm : Measurable fun η ↦ U x y x' η ^ 2 :=
      (hU.comp (f := fun η : E ↦ (((x, y), x'), η)) (by fun_prop)).pow_const 2
    calc ∫⁻ η, C * a x y x' * (U x y x' η * V x y x' η') ^ 2 ∂μE
        = ∫⁻ η, C * a x y x' * V x y x' η' ^ 2 * U x y x' η ^ 2 ∂μE :=
          lintegral_congr fun η ↦ by ring
      _ = C * a x y x' * V x y x' η' ^ 2 * ∫⁻ η, U x y x' η ^ 2 ∂μE :=
          lintegral_const_mul _ hUm
      _ ≤ C * a x y x' * V x y x' η' ^ 2 * B := mul_le_mul_right (hUB x y x') _
      _ = B * (C * a x y x' * V x y x' η' ^ 2) := by ring
  -- the Gram variables of the lower level of the slab
  have hRη' (x : Z) (x' : Z') : ∫⁻ η', R' x x' η' ∂μE' ≤ B * W x x' := by
    simp only [hR', hW]
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by
      have h1 := ha.comp (f := fun t : E' × S ↦ ((x, t.2), x')) (by fun_prop)
      have h3 := hV.comp (f := fun t : E' × S ↦ (((x, t.2), x'), t.1)) (by fun_prop)
      exact (measurable_const.mul h1).mul (h3.pow_const 2)))]
    rw [← lintegral_const_mul' _ _ hB]
    refine lintegral_mono fun y ↦ ?_
    have hVm : Measurable fun η' ↦ V x y x' η' ^ 2 :=
      (hV.comp (f := fun η' : E' ↦ (((x, y), x'), η')) (by fun_prop)).pow_const 2
    rw [lintegral_const_mul _ hVm]
    calc C * a x y x' * ∫⁻ η', V x y x' η' ^ 2 ∂μE' ≤ C * a x y x' * B :=
          mul_le_mul_right (hVB x y x') _
      _ = B * (C * a x y x') := by ring
  -- measurability of the weight and of the lower Gram integral
  have hWm (x' : Z') : Measurable fun x ↦ W x x' :=
    (Measurable.lintegral_prod_right' (ν := ν) (f := fun t : Z × S ↦ C * a t.1 t.2 x')
      (measurable_const.mul (ha.comp (f := fun t : Z × S ↦ ((t.1, t.2), x')) (by fun_prop))))
  have hR'm (x' : Z') : Measurable fun t : E' × Z ↦ R' t.2 x' t.1 :=
    (Measurable.lintegral_prod_right' (ν := ν)
      (f := fun t : (E' × Z) × S ↦ C * a t.1.2 t.2 x' * V t.1.2 t.2 x' t.1.1 ^ 2)
      ((measurable_const.mul (ha.comp (f := fun t : (E' × Z) × S ↦ ((t.1.2, t.2), x'))
        (by fun_prop))).mul ((hV.comp (f := fun t : (E' × Z) × S ↦ (((t.1.2, t.2), x'), t.1.1))
          (by fun_prop)).pow_const 2)))
  -- the inner integral over a lower mirror
  have hin (ξ' : Z' × E') : ∫⁻ ξ, W ξ.1 ξ'.1 *
      (∫⁻ y, C * a ξ.1 y ξ'.1 * (U ξ.1 y ξ'.1 ξ.2 * V ξ.1 y ξ'.1 ξ'.2) ^ 2 ∂ν) ∂(ζ.prod μE) ≤
      ∫⁻ x, W x ξ'.1 * (B * R' x ξ'.1 ξ'.2) ∂ζ := by
    refine (lintegral_prod_le _).trans (lintegral_mono fun x ↦ ?_)
    have hm : Measurable fun η ↦
        ∫⁻ y, C * a x y ξ'.1 * (U x y ξ'.1 η * V x y ξ'.1 ξ'.2) ^ 2 ∂ν :=
      Measurable.lintegral_prod_right' (ν := ν)
        (f := fun t : E × S ↦ C * a x t.2 ξ'.1 * (U x t.2 ξ'.1 t.1 * V x t.2 ξ'.1 ξ'.2) ^ 2)
        ((measurable_const.mul (ha.comp (f := fun t : E × S ↦ ((x, t.2), ξ'.1))
          (by fun_prop))).mul (((hU.comp (f := fun t : E × S ↦ (((x, t.2), ξ'.1), t.1))
            (by fun_prop)).mul (hV.comp (f := fun t : E × S ↦ (((x, t.2), ξ'.1), ξ'.2))
              (by fun_prop))).pow_const 2))
    dsimp only
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul_right (hRη x ξ'.1 ξ'.2) _
  refine ne_top_of_le_ne_top ?_ ((lintegral_mono hin).trans (lintegral_prod_le _))
  have hx' (x' : Z') : ∫⁻ η', ∫⁻ x, W x x' * (B * R' x x' η') ∂ζ ∂μE' ≤
      ∫⁻ x, B * B * (C * K) ^ 2 * c' x' ^ 2 * c x ^ 2 ∂ζ := by
    rw [lintegral_lintegral_swap (Measurable.aemeasurable
      (((hWm x').comp measurable_snd).mul (measurable_const.mul (hR'm x'))))]
    refine lintegral_mono fun x ↦ ?_
    have hm : Measurable fun η' ↦ R' x x' η' :=
      (hR'm x').comp (f := fun η' : E' ↦ (η', x)) (by fun_prop)
    simp_rw [← mul_assoc]
    rw [lintegral_const_mul _ hm]
    calc W x x' * B * ∫⁻ η', R' x x' η' ∂μE'
        ≤ W x x' * B * (B * W x x') := mul_le_mul_right (hRη' x x') _
      _ = B * B * W x x' ^ 2 := by ring
      _ ≤ B * B * (C * (c x * c' x' * K)) ^ 2 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hWle x x') 2) _
      _ = B * B * (C * K) ^ 2 * c' x' ^ 2 * c x ^ 2 := by ring
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hx')
  have hcm : Measurable fun x ↦ c x ^ 2 := hc.pow_const 2
  simp_rw [lintegral_const_mul _ hcm]
  rw [lintegral_mul_const' _ _ hc2, lintegral_const_mul _ (hc'.pow_const 2)]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hB)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top hC hK))) hc2') hc2

end HilbertSchmidt

end MeasureTheory
