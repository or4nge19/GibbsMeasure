/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ChamberChainSlab
public import GibbsMeasure.Model.AbelianGauge.CylinderSlabKernel
public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceStep
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Group.List.OfFn
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SigmaBlock
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasurableMul
public import GibbsMeasure.Mathlib.LinearAlgebra.Basis.Semilinear
public import GibbsMeasure.Mathlib.Probability.Kernel.CountableMatrix

/-!
# The chamber functional of a torus as the trace of slab operators along a chain

A torus `T` is cut along a chain of levels of its cylinder `X` (`ChamberChainGauss`,
`ChamberChainSlab`), the levels of classes `q j` with offsets `ofs (q j)`. This file writes the
unnormalized chamber functional of the photon–fermion weight with the doubled spins
`γ_μ = diag(σ_μ, -σ_μ)`,

`Z[G] = ∫ e^{-‖F‖²/2} |det 𝒟̄|² G(F) dc`,

as the integral of the trace of slab integrands and, through `ChainTraceSigma`, as the trace of
the product of the slab operators on `L²(Z ⊗ count)`, `Z` the collar variables of the classes
([LP1] `eq:slab-trace` with insertions, at site and link walls).

* **The slab integrand** (`chainSlabIntegrand`): the slab weight with a split `θ` of the collar
  Gaussians (`CubicalCochain.slabWeight`) times the transpose of the slab transfer matrix with the
  Grassmann insertion `G_l(D)` of the open slab (any parity), placed between the Fock spaces of
  the classes of the two levels of the slab (`AffineSignedPerm.chainFock`):
  `K_l(D) = w_θ(D) • 𝔉_l(D; G_l(D))ᵀ`. Its rows are the Fock states of the upper level and its
  columns those of the lower level, the orientation of the slab kernels of `ChainTraceSigma`. The
  entries are linear in the insertion (`chainFock_apply_eq_sum_repr`) and bounded by its `ℓ¹`
  coefficient norm (`exists_norm_chainFock_le`); a real insertion `Y_l` is the case `G_l = Y_l`
  (`chainSlabIntegrand_algebraMap`).
* **The trace of the slab integrands read on the torus** (`trace_chainSlabIntegrand`): for torus
  variables `x = (A, z)`,
  `tr (K_{r-1}(D_{r-1}) ⋯ K₀(D₀)) = e^{-‖F‖²/2} [dz = 0] ∫ e^{-ψ̄ 𝒟 ψ} G_0(D_0) ⋯ G_{r-1}(D_{r-1})`,
  and `= e^{-‖F‖²/2} [dz = 0] ∏_l Y_l(D_l) det 𝒟` for real insertions
  (`trace_chainSlabIntegrand_algebraMap`).
* **The configuration integral as a product integral** (`integral_configuration_eq`): the
  configurations are the potentials on `(0, r]` and the closed integer fluxes.
* **The bridge** (`integral_photonFermionWeight_eq_integral_trace`): for an observable that factors
  over the slabs, `G(F(x)) = ∏_l Y_l(D_l)`, the chamber functional is `∫ tr (∏_l K_l(D_l))`; and
  (`integral_photonFermionWeight_eq_tsum_inner`) the trace of the product of the slab operators,
  every hypothesis of `CubicalCochain.integral_trace_readSlab_eq_tsum_inner_sigma` discharged: the
  entries are measurable, and the absolute kernels are Hilbert–Schmidt when the insertions grow at
  most like the split slab weight allows (`slabGauss` domination, `HasSlabGaussDomination`).
* **Grassmann observables** (`chamberFunctional_eq_integral_trace`,
  `chamberFunctional_eq_tsum_inner`): for any spins `γ` and a Grassmann observable
  `Φ(A, z) = ∏_l G_l(D_l)` that factors over the slabs (insertions of any parity with measurable
  coefficients), `Z_𝕋[Φ] = ∫ tr (∏_l K_l(D_l))`, and `Z_𝕋[Φ] = Tr (𝔖[K_{r-1}] ⋯ 𝔖[K₀])` when the
  coefficients of the insertions are dominated by a slab Gaussian.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-trace`, `eq:slab-integrand-growth`, `eq:slab-kernel-bound`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped InnerProductSpace

namespace ExteriorAlgebra

/-- **Bounds on the coefficients bound the `ℓ¹` coefficient norm**: if `|x_S| a ≤ b` for every
ordered monomial `ψ^S`, then `‖x‖₁ a ≤ 2^{|I|} b`. -/
theorem weightedCoeffNorm_mul_le_card_mul {I : Type*} [Fintype I] [LinearOrder I]
    (x : ExteriorAlgebra ℂ (I → ℂ)) {a b : ℝ}
    (h : ∀ S, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖ * a ≤ b) :
    weightedCoeffNorm (Pi.basisFun ℂ I) (fun _ ↦ 1) x * a ≤ Fintype.card (Finset I) * b := by
  simp only [weightedCoeffNorm, Finset.prod_const_one, mul_one, Finset.sum_mul]
  refine (Finset.sum_le_sum fun S _ ↦ h S).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The coefficients of a scalar are bounded by its modulus**: `|c_S| ≤ |c|` for every ordered
monomial `ψ^S` (only `S = ∅` carries `c`). -/
theorem norm_repr_algebraMap_le {I : Type*} [Finite I] [LinearOrder I] (c : ℂ) (S : Finset I) :
    ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ (I → ℂ)) c) S‖ ≤
      ‖c‖ := by
  rw [Algebra.algebraMap_eq_smul_one, ← basis_empty (Pi.basisFun ℂ I), map_smul,
    (Pi.basisFun ℂ I).ExteriorAlgebra.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  split_ifs <;> simp

/-- The coefficients of `1` are bounded by `1`. -/
theorem norm_repr_one_le {I : Type*} [Finite I] [LinearOrder I] (S : Finset I) :
    ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (1 : ExteriorAlgebra ℂ (I → ℂ)) S‖ ≤ 1 := by
  simpa using norm_repr_algebraMap_le (I := I) (1 : ℂ) S

/-- **The insertion `1` inherits the bounds of the weight**: `|1| w ≤ b` with `w ≥ 0` gives
`|1_S| w ≤ b` for every ordered monomial `ψ^S`. -/
theorem norm_repr_one_mul_le {I : Type*} [Finite I] [LinearOrder I] {w b : ℝ} (hw : 0 ≤ w)
    (h : |(1 : ℝ)| * w ≤ b) (S : Finset I) :
    ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (1 : ExteriorAlgebra ℂ (I → ℂ)) S‖ * w ≤ b :=
  (mul_le_mul_of_nonneg_right (norm_repr_one_le S) hw).trans (by simpa using h)

/-- **A real scalar insertion inherits the bounds of its value**: `|a| w ≤ b` with `w ≥ 0` gives
`|a_S| w ≤ b` for every ordered monomial `ψ^S`. -/
theorem norm_repr_algebraMap_ofReal_mul_le {I : Type*} [Finite I] [LinearOrder I] {a w b : ℝ}
    (hw : 0 ≤ w) (h : |a| * w ≤ b) (S : Finset I) :
    ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ (I → ℂ)) (a : ℂ))
      S‖ * w ≤ b :=
  (mul_le_mul_of_nonneg_right ((norm_repr_algebraMap_le _ S).trans_eq
    (by rw [Complex.norm_real, Real.norm_eq_abs])) hw).trans h

/-- The coefficients of a measurable scalar insertion are measurable. -/
theorem measurable_repr_algebraMap {α I : Type*} [MeasurableSpace α] [Finite I] [LinearOrder I]
    {f : α → ℂ} (hf : Measurable f) (S : Finset I) :
    Measurable fun x ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr
      (algebraMap ℂ (ExteriorAlgebra ℂ (I → ℂ)) (f x)) S := by
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact hf.mul_const _

/-- **The coefficients of a semilinear image are measurable** if those of the argument are and the
twist is: `(f x)_K = ∑_S σ (x_S) (f ψ^S)_K` (`Module.Basis.repr_semilinearMap_apply`). -/
theorem measurable_repr_semilinearMap {α I J : Type*} [MeasurableSpace α] [Finite I]
    [LinearOrder I] [Finite J] [LinearOrder J] {σ : ℂ →+* ℂ} (hσ : Measurable σ)
    (f : ExteriorAlgebra ℂ (I → ℂ) →ₛₗ[σ] ExteriorAlgebra ℂ (J → ℂ))
    {x : α → ExteriorAlgebra ℂ (I → ℂ)}
    (hx : ∀ S, Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (x a) S)
    (K : Finset J) :
    Measurable fun a ↦ (Pi.basisFun ℂ J).ExteriorAlgebra.repr (f (x a)) K := by
  have := Fintype.ofFinite I
  have h : (fun a ↦ (Pi.basisFun ℂ J).ExteriorAlgebra.repr (f (x a)) K) = fun a ↦
      ∑ S, σ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr (x a) S) *
        (Pi.basisFun ℂ J).ExteriorAlgebra.repr (f ((Pi.basisFun ℂ I).ExteriorAlgebra S)) K :=
    funext fun a ↦ Module.Basis.repr_semilinearMap_apply _ _ f (x a) K
  rw [h]
  exact Finset.measurable_sum _ fun S _ ↦ (hσ.comp (hx S)).mul_const _

end ExteriorAlgebra

namespace AbelianGauge

/-! ### The configurations as potentials and closed fluxes -/

section Configuration

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

theorem measurableSet_cocycles :
    MeasurableSet (cocycles ℤ e (k + 1) : Set (CubicalCell X ι (k + 1) → ℤ)) :=
  (Set.to_countable _).measurableSet

/-- Counting measure on the closed integer cochains is counting measure restricted to them. -/
theorem map_subtype_count_cocycles :
    (Measure.count : Measure (cocycles ℤ e (k + 1))).map Subtype.val =
      (Measure.count : Measure (CubicalCell X ι (k + 1) → ℤ)).restrict
        (cocycles ℤ e (k + 1) : Set (CubicalCell X ι (k + 1) → ℤ)) := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton z),
    Measure.restrict_apply (measurableSet_singleton z)]
  by_cases hz : z ∈ (cocycles ℤ e (k + 1) : Set (CubicalCell X ι (k + 1) → ℤ))
  · have h1 : (Subtype.val ⁻¹' {z} : Set (cocycles ℤ e (k + 1))) = {⟨z, hz⟩} := by
      ext y
      simp [Subtype.ext_iff]
    rw [h1, Set.singleton_inter_of_mem hz, Measure.count_singleton, Measure.count_singleton]
  · have h1 : (Subtype.val ⁻¹' {z} : Set (cocycles ℤ e (k + 1))) = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hz y.2
    rw [h1, Set.singleton_inter_of_notMem hz, measure_empty, measure_empty]

/-- **The configuration integral as an integral over the potentials on `(0, r]` and the integer
fluxes**, the closedness `dz = 0` as an indicator: for `Φ` on the configurations and `ψ` on the
variables with `Φ (A, z) = ψ (A, z)` on the closed fluxes,
`∫ Φ = ∫ [dz = 0] ψ d(∏ λ_{(0, r]} ⊗ ∏ count)`. -/
theorem integral_configuration_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : Configuration e r k → E} (hΦ : AEStronglyMeasurable Φ volume)
    (ψ : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ) → E)
    (hψ : ∀ (A : CubicalCell X ι k → ℝ) (z : cocycles ℤ e (k + 1)),
      Φ ((A, z) : Configuration e r k) = ψ (A, z)) :
    ∫ c, Φ c = ∫ x, (if coboundary e (k + 1) x.2 = 0 then ψ x else 0)
      ∂((Measure.pi fun _ : CubicalCell X ι k ↦ boxReal r 0).prod
        (Measure.pi fun _ : CubicalCell X ι (k + 1) ↦ (Measure.count : Measure ℤ))) := by
  classical
  set C : Set (CubicalCell X ι (k + 1) → ℤ) := SetLike.coe (cocycles ℤ e (k + 1)) with hC
  have hCm : MeasurableSet C := measurableSet_cocycles
  have hvol : (volume : Measure (CubicalCell X ι k → ℝ)).restrict
      (Set.univ.pi fun _ ↦ Set.Ico 0 r) =
        Measure.pi fun _ : CubicalCell X ι k ↦ boxReal r 0 := by
    rw [volume_pi, Measure.restrict_pi_pi]
    congr 1
    funext _
    rw [boxReal, zero_add]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [volume_eq, integral_map measurable_mk.aemeasurable (by rwa [← volume_eq]), hvol]
  have hemb : MeasurableEmbedding (Prod.map id Subtype.val :
      (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) →
        (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hCm)
  have hmap : ((Measure.pi fun _ : CubicalCell X ι k ↦ boxReal r 0).prod
      (Measure.count : Measure (cocycles ℤ e (k + 1)))).map (Prod.map id Subtype.val) =
      ((Measure.pi fun _ : CubicalCell X ι k ↦ boxReal r 0).prod
        (Measure.count : Measure (CubicalCell X ι (k + 1) → ℤ))).restrict (Set.univ ×ˢ C) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe, Measure.map_id,
      map_subtype_count_cocycles, ← Measure.prod_restrict, Measure.restrict_univ]
  calc ∫ q, Φ (q : Configuration e r k)
        ∂((Measure.pi fun _ : CubicalCell X ι k ↦ boxReal r 0).prod Measure.count)
      = ∫ q, ψ (Prod.map id Subtype.val q)
          ∂((Measure.pi fun _ : CubicalCell X ι k ↦ boxReal r 0).prod Measure.count) :=
        integral_congr_ae (ae_of_all _ fun q ↦ hψ q.1 q.2)
    _ = ∫ x, ψ x ∂(((Measure.pi fun _ : CubicalCell X ι k ↦ boxReal r 0).prod
          (Measure.count : Measure (CubicalCell X ι (k + 1) → ℤ))).restrict (Set.univ ×ˢ C)) := by
        rw [← hmap, hemb.integral_map]
    _ = _ := by
        rw [← integral_indicator (MeasurableSet.univ.prod hCm), Measure.pi_count]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, C, SetLike.mem_coe,
          mem_cocycles_iff]

end Configuration

/-! ### The slab integrands along the chain -/

section Integrand

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]

omit [DecidableEq O] [DecidableEq X] [DecidableEq Sp]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))] in
/-- Levels more than `2δ` apart, `δ ≥ 1`, are at least `3` apart. -/
theorem chainGap_two {δ : ℤ} (hδ : 1 ≤ δ)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (j : Fin (L + 2)) :
    h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ) := by
  have := hgap j
  omega

/-- The variables of the slab `l` of the chain. -/
abbrev ChainSlabVar (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (s : Fin (L + 2 + 1) → X)
    (q : Fin (L + 2 + 1) → O) (l : Fin (L + 2)) : Type _ :=
  SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1 (ofs (q l.castSucc))
    (chainHeight (h := h) s l + ofs (q l.succ))

omit [DecidableEq X] [DecidableEq Sp] [∀ k, Fintype (keySite h m Sp k)] in
/-- **A scalar insertion factors out of the slab Fock matrix**: `𝔑[B; c] = c 𝔑[B]`. -/
theorem slabFock_algebraMap {o o' H : ℤ}
    (B : Matrix (chainBlockSite h m Sp o H) (chainBlockSite h m Sp o H) ℂ) (c : ℂ) (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)] :
    slabFock h m B (algebraMap ℂ _ c) v hH hgap = c • slabFock h m B 1 v hH hgap := by
  ext I I'
  simp only [slabFock, Matrix.of_apply, Matrix.smul_apply, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]

variable (h m) in
/-- **The slab integrand of the chamber functional along the chain** ([LP1] `eq:slab-kernel`):
`K_l(D) = w_θ(D) • 𝔉_l(D; G_l(D))ᵀ`, the slab weight with the split `θ` of the collar Gaussians
and the transpose of the slab transfer matrix of the slab with the Grassmann insertion `G_l(D)` of
its open slab (any parity) between the Fock spaces of the classes of its levels (`chainFock`, the
background `τ` read at the slab). The rows of `K_l` are the Fock states of the upper level, its
columns those of the lower level. A real insertion `Y_l` is the case `G_l = Y_l`
(`chainSlabIntegrand_algebraMap`). -/
noncomputable def chainSlabIntegrand (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) (l : Fin (L + 2)) (D : ChainSlabVar p ofs hfin δ s q l) :
    Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ :=
  (((slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ (s l.succ - s l.castSucc)
      (ofs (q (finRotate (L + 2) l).castSucc)) D : ℝ) : ℂ) •
    chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D (G l D))ᵀ

/-- The entries of a slab integrand: `K_l(D)_{I' I} = w_θ(D) 𝔉_l(D; G_l(D))_{I I'}`. -/
theorem chainSlabIntegrand_apply (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) (l : Fin (L + 2)) (D : ChainSlabVar p ofs hfin δ s q l)
    (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq hgap θ G l D I I' =
      ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ (s l.succ - s l.castSucc)
        (ofs (q (finRotate (L + 2) l).castSucc)) D : ℝ) : ℂ) *
        chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D (G l D) I' I := by
  simp only [chainSlabIntegrand, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]

/-- **A scalar insertion factors out of the slab transfer matrix of the chain**:
`𝔉_l[D; c] = c 𝔉_l[D]`. -/
theorem chainFock_algebraMap (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) (D : ChainSlabVar p ofs hfin δ s q l) (c : ℂ) :
    chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D (algebraMap ℂ _ c) =
      c • chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D 1 := by
  rw [chainFock, chainFock, slabTransfer, slabTransfer, slabFock_algebraMap, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.sigmaBlock_smul]

/-- **The slab integrand of a real insertion** `G_l = Y_l`: the transposed slab transfer matrix
without insertion scaled by the slab weight and the insertion, `K_l(D) = (w_θ(D) Y_l(D) • 𝔉_l(D))ᵀ`
(`chainFock_algebraMap`). -/
theorem chainSlabIntegrand_algebraMap (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (Y : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ℝ) (l : Fin (L + 2))
    (D : ChainSlabVar p ofs hfin δ s q l) :
    chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq hgap θ
        (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l D =
      (((slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ (s l.succ - s l.castSucc)
        (ofs (q (finRotate (L + 2) l).castSucc)) D * Y l D : ℝ) : ℂ) •
        chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D 1)ᵀ := by
  rw [chainSlabIntegrand, chainFock_algebraMap, smul_smul, Complex.ofReal_mul]

/-- **The trace of the slab integrands read on the torus** ([LP1] `eq:slab-trace`, pointwise, with
Grassmann insertions of any parity): for the torus variables `x = (A, z)`, `D_l` the slab `l` read
on the torus and `G_l(D_l)` placed on the torus along the sites of its slab (`chainProj`,
extension by zero),
`tr (K_{r-1}(D_{r-1}) ⋯ K₀(D₀)) = e^{-‖F‖²/2} [dz = 0] ∫ e^{-ψ̄ 𝒟 ψ} G_0(D_0) ⋯ G_{r-1}(D_{r-1})`,
`𝒟 = 𝒟(τ e^{2πi A/r})` (`berezin_exp_chamberDirac_mul_eq_trace_chainFock`). -/
theorem trace_chainSlabIntegrand [DecidableEq T] [Fintype T] [Fintype O]
    [Fintype ((T × SignedPerm (Fin (n + 1))) × Sp)]
    [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) :
    trace (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq
        (chainGap_two ofs hδ hgap) θ G l.rev (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ
          (s l.rev.castSucc) (ofs (q l.rev.castSucc))
          (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ)) x)).prod =
      ((Real.exp (-(∑ σ, torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x σ ^ 2) / 2) *
          (if coboundary (fun i ↦ (π.comp p) (Pi.single i 1)) (1 + 1) x.2 = 0 then 1 else 0) :
          ℝ) : ℂ) *
        berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M
            (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)))) *
            (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
              (lexMap (chainProj π s (fun j ↦ ofs (q j)) l)))
                (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x))).prod) := by
  have hδ0 : 0 ≤ δ := by omega
  have hmono : StrictMono fun j ↦ h (s j) + ofs (q j) :=
    Fin.strictMono_iff_lt_succ.2 fun j ↦ by have := hgap j; omega
  have hP : 0 < h (s (Fin.last (L + 2)) - s 0) := by
    have h1 : h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) + 2 * δ <
        h (s (Fin.last (L + 2))) + ofs (q (Fin.last (L + 2))) := hgap (Fin.last (L + 1))
    have h2 : h (s 0) + ofs (q 0) ≤
        h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) :=
      hmono.monotone (Fin.zero_le _)
    rw [hq] at h1
    rw [map_sub]
    omega
  have hq' : (fun j ↦ ofs (q j)) (Fin.last (L + 2)) = (fun j ↦ ofs (q j)) 0 := congrArg ofs hq
  let S : Fin (L + 2) → Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ := fun l ↦
    (chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq (chainGap_two ofs hδ hgap) θ G l
      (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s l.castSucc) (ofs (q l.castSucc))
        (h (s l.succ - s l.castSucc) + ofs (q l.succ)) x))ᵀ
  have hS : (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq
      (chainGap_two ofs hδ hgap) θ G l.rev (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ
        (s l.rev.castSucc) (ofs (q l.rev.castSucc))
        (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ)) x)) =
      List.ofFn fun l ↦ (S l.rev)ᵀ := by
    simp only [S, Matrix.transpose_transpose]
  have hT : (List.ofFn fun l : Fin (L + 2) ↦ (S l.rev)ᵀ).prod = (List.ofFn S).prodᵀ := by
    rw [Matrix.transpose_list_prod, List.map_ofFn, List.reverse_ofFn]
    rfl
  rw [hS, hT, trace_transpose]
  simp only [S, chainSlabIntegrand, Matrix.transpose_transpose, chainFock,
    ← Matrix.sigmaBlock_smul]
  rw [Matrix.trace_list_ofFn_prod_sigmaBlock (fun i ↦ q i.castSucc),
    berezin_exp_chamberDirac_mul_eq_trace_chainFock p π hfin δ r s ofs q γ w ρ M τ hm hh hδ hsurj
      hker hπ hq (chainGap_two ofs hδ hgap)
      (fun l ↦ G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x)) x]
  simp only [chainFock]
  rw [Matrix.trace_list_ofFn_prod_sigmaBlock (fun i ↦ q i.castSucc), Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.ofReal_prod]
  congr 1
  exact prod_slabWeight_readSlab (e := fun i ↦ p (Pi.single i 1)) (hfin := hfin) (δ := δ) r
    (π := π) (o := fun j ↦ ofs (q j)) (fun _ ↦ rfl) θ hsurj hker hπ hP hδ0 hδe hq' hgap x

/-- **The trace of the slab integrands of real insertions read on the torus** ([LP1]
`eq:slab-trace`, pointwise): `tr (K_{r-1}(D_{r-1}) ⋯ K₀(D₀)) = e^{-‖F‖²/2} [dz = 0] ∏_l Y_l(D_l)
det 𝒟(τ e^{2πi A/r})` for the torus variables `x = (A, z)`, `D_l` the slab `l` read on the torus
(the case `G_l = Y_l` of `trace_chainSlabIntegrand`). -/
theorem trace_chainSlabIntegrand_algebraMap [DecidableEq T] [Fintype T] [Fintype O]
    [Fintype ((T × SignedPerm (Fin (n + 1))) × Sp)]
    [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (Y : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ℝ)
    (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) :
    trace (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq
        (chainGap_two ofs hδ hgap) θ (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l.rev
        (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s l.rev.castSucc) (ofs (q l.rev.castSucc))
          (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ)) x)).prod =
      ((Real.exp (-(∑ σ, torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x σ ^ 2) / 2) *
          (if coboundary (fun i ↦ (π.comp p) (Pi.single i 1)) (1 + 1) x.2 = 0 then 1 else 0) *
          ∏ l, Y l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x) : ℝ) : ℂ) *
        det (chamberDirac (π.comp p) γ w ρ M
          (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b))) := by
  have hprod : (List.ofFn fun l ↦ algebraMap ℂ (ExteriorAlgebra ℂ
      (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ))
        ((Y l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x) : ℝ) : ℂ)).prod =
      algebraMap ℂ _ (∏ l, ((Y l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x) : ℝ) : ℂ)) := by
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
    rfl
  have hb : berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M
        (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b))))) =
      det (chamberDirac (π.comp p) γ w ρ M
        (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b))) := by
    convert berezin_exp_gaussianForm _ using 2
  rw [trace_chainSlabIntegrand p π hfin δ r ofs γ w ρ M τ hm hh hδ hδe hsurj hker hπ hq hgap θ _ x]
  simp only [AlgHom.commutes]
  rw [hprod, ← Algebra.commutes, ← Algebra.smul_def, map_smul, hb, smul_eq_mul]
  push_cast
  ring

/-! ### Continuity, boundedness and measurability of the slab integrands -/

/-- **Gaussian moments with elements on both sides are continuous** in the matrix. -/
theorem _root_.ExteriorAlgebra.continuous_berezin_mul_exp_gaussianForm_mul {κ : Type*}
    [Fintype κ] [LinearOrder κ] (x y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    Continuous fun A : Matrix κ κ ℂ ↦
      berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (x * IsNilpotent.exp (gaussianForm A) * y) := by
  have hc (A : Matrix κ κ ℂ) : x * IsNilpotent.exp (gaussianForm A) * y =
      IsNilpotent.exp (gaussianForm A) * (x * y) := by
    have hcen := mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower A)
    have hcomm : Commute (IsNilpotent.exp (gaussianForm A)) x :=
      IsNilpotent.commute_exp_left ((Subalgebra.mem_center_iff.1 hcen _).symm)
    rw [← hcomm.eq, mul_assoc]
  simp only [hc]
  exact ExteriorAlgebra.continuous_berezin_exp_gaussianForm_mul _

omit [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))] in
/-- **The slab Fock matrix of the block of a link field depends continuously on the link
field.** -/
theorem continuous_slabFock (v : X) {o o' H : ℤ} (hH : H = h v + o') (hgap : o < H)
    [Fintype (chainBlockSite h m Sp o H)]
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) :
    Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      slabFock h m (slabBlockMatrix h m p γ w ρ M u o H) x v hH hgap := by
  have hD : Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      chamberDirac p γ w ρ M u :=
    continuous_chamberDirac p γ w ρ M
  have hB : Continuous fun u ↦ slabBlockMatrix h m p γ w ρ M u o H := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [slabBlockMatrix, Matrix.of_apply]
    split_ifs
    · exact hD.matrix_elem a.1 b.1
    · exact continuous_const
  refine continuous_matrix fun I I' ↦ ?_
  simp only [slabFock, Matrix.of_apply, ← mul_assoc]
  simp only [mul_assoc _ x]
  exact (ExteriorAlgebra.continuous_berezin_mul_exp_gaussianForm_mul _ _).comp hB

omit [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))] in
/-- **The slab transfer matrix with an insertion `x` depends continuously on the link field.** -/
theorem continuous_slabTransfer (v : X) {o o' H : ℤ} (hH : H = h v + o') (hgap : o < H)
    [Fintype (chainBlockSite h m Sp o H)]
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) :
    Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      slabTransfer h m p γ w ρ M u v hH hgap x := by
  have hD : Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      chamberDirac p γ w ρ M u :=
    continuous_chamberDirac p γ w ρ M
  refine Continuous.matrix_mul (continuous_slabFock p γ w ρ M v hH hgap x) ?_
  refine continuous_matrix fun I I' ↦ ?_
  simp only [fockWeight, Matrix.diagonal_apply]
  split_ifs
  · refine continuous_finsetProd _ fun μ _ ↦ ?_
    simp only [slabCross, crossCoeff]
    split_ifs
    · exact (hD.matrix_elem _ _).neg
    · exact hD.matrix_elem _ _
  · exact continuous_const

variable (h m) in
/-- **The slab transfer matrix of the slab `l` with the insertion `ξ` as a function of the link
phases `φ` of the window of the slab**: `chainFock l D ξ = chainFockOf l ξ (e^{2πi A / r})`. -/
noncomputable def chainFockOf (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ))
    (φ : slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) 1 → Circle) :
    Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ :=
  Matrix.sigmaBlock (q l.castSucc) (q (finRotate (L + 2) l).castSucc)
    (slabTransfer h m p γ w ρ M (slabLinkFieldOf p hfin δ (readLinkField π (s l.castSucc) τ) φ)
      (s l.succ - s l.castSucc) (chainHeight_add_eq ofs hq l)
      (lt_chainHeight_add_of_gap ofs hgap l) ξ * (if l = Fin.last (L + 1) then fockParity else 1))

omit [DecidableEq O] in
theorem chainFock_eq_chainFockOf (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) (D : ChainSlabVar p ofs hfin δ s q l) [DecidableEq O]
    (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
    chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D ξ =
      chainFockOf h m p π hfin δ ofs γ w ρ M τ hq hgap l ξ
        fun ℓ ↦ Circle.exp (2 * Real.pi / r * D.1 ℓ) :=
  rfl

/-- The slab transfer matrix of a slab with an insertion `ξ` depends continuously on the link
phases of its window. -/
theorem continuous_chainFockOf (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
    Continuous (chainFockOf h m p π hfin δ ofs γ w ρ M τ hq hgap l ξ) := by
  have h1 := (continuous_slabTransfer (m := m) p γ w ρ M (s l.succ - s l.castSucc)
    (chainHeight_add_eq ofs hq l) (lt_chainHeight_add_of_gap ofs hgap l) ξ).comp
    (continuous_slabLinkFieldOf p hfin δ (readLinkField π (s l.castSucc) τ)
      (o := ofs (q l.castSucc)) (H := chainHeight (h := h) s l + ofs (q l.succ)))
  have h2 := h1.matrix_mul (continuous_const (y := (if l = Fin.last (L + 1) then
    (fockParity : Matrix (Finset (chainMode h m Sp (ofs (q (finRotate (L + 2) l).castSucc)) ×ₗ
      Fin 2)) _ ℂ) else 1)))
  refine continuous_matrix fun x y ↦ ?_
  simp only [chainFockOf, Matrix.sigmaBlock, Matrix.of_apply]
  by_cases hxy : x.1 = q l.castSucc ∧ y.1 = q (finRotate (L + 2) l).castSucc
  · simp only [dite_eq_left hxy]
    exact h2.matrix_elem _ _
  · simp only [dite_eq_right hxy]
    exact continuous_const

/-- **The entries of a slab transfer matrix of the chain are linear in the insertion**: for the
ordered monomials `ψ^S` of the Grassmann algebra of the open slab,
`𝔉_l[D; ξ]_{I I'} = ∑_S ξ_S 𝔉_l[D; ψ^S]_{I I'}`. -/
theorem chainFock_apply_eq_sum_repr (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) (D : ChainSlabVar p ofs hfin δ s q l)
    (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ))
    (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D ξ I I' =
      ∑ S, (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr ξ S *
        chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D
          ((Pi.basisFun ℂ _).ExteriorAlgebra S) I I' := by
  obtain ⟨c, I⟩ := I
  obtain ⟨c', I'⟩ := I'
  by_cases hc : c = q l.castSucc ∧ c' = q (finRotate (L + 2) l).castSucc
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [chainFock, Matrix.sigmaBlock_apply_mk, slabTransfer,
      slabTransfer_mul_parity_apply, slabFock, Matrix.of_apply]
    conv_lhs => rw [← (Pi.basisFun ℂ _).ExteriorAlgebra.sum_repr ξ]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  · have h0 : ∀ y, chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D y ⟨c, I⟩ ⟨c', I'⟩ = 0 :=
      fun y ↦ by unfold chainFock; exact Matrix.sigmaBlock_apply_of_not _ _ _ hc
    simp only [h0, mul_zero, Finset.sum_const_zero]

/-- **The slab transfer matrices of the chain are bounded by the coefficients of the insertion**,
uniformly in the slab variables: `|𝔉_l[D; ξ]_{I I'}| ≤ C ‖ξ‖₁`, `‖ξ‖₁ = ∑_S |ξ_S|`
(`weightedCoeffNorm` with unit weights). The matrix is linear in `ξ`
(`chainFock_apply_eq_sum_repr`), and for every monomial `ψ^S` it depends on the slab variables
only through the link phases of the window of the slab, which range over a compact torus. -/
theorem exists_norm_chainFock_le [Finite O] (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) :
    ∃ C, 0 ≤ C ∧ ∀ (D : ChainSlabVar p ofs hfin δ s q l) ξ I I',
      ‖chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D ξ I I'‖ ≤
        C * weightedCoeffNorm (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)) (fun _ ↦ 1) ξ := by
  classical
  have := Fintype.ofFinite O
  have hfix (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
      ∃ C, 0 ≤ C ∧ ∀ (D : ChainSlabVar p ofs hfin δ s q l) I I',
        ‖chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D ξ I I'‖ ≤ C := by
    have hf := continuous_pi fun xy : (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ×
        (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ↦
      (continuous_chainFockOf (m := m) p π hfin δ ofs γ w ρ M τ hq hgap l ξ).matrix_elem xy.1
        xy.2
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨C, (norm_nonneg _).trans (hC (fun _ ↦ 1) (Set.mem_univ _)), fun D I I' ↦ ?_⟩
    rw [chainFock_eq_chainFockOf]
    exact (norm_le_pi_norm (fun xy : (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ×
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ↦
        chainFockOf h m p π hfin δ ofs γ w ρ M τ hq hgap l ξ
          (fun ℓ ↦ Circle.exp (2 * Real.pi / r * D.1 ℓ)) xy.1 xy.2) (I, I')).trans
      (hC _ (Set.mem_univ _))
  choose C hC0 hC using fun S ↦ hfix ((Pi.basisFun ℂ _).ExteriorAlgebra S)
  refine ⟨∑ S, C S, Finset.sum_nonneg fun S _ ↦ hC0 S, fun D ξ I I' ↦ ?_⟩
  rw [chainFock_apply_eq_sum_repr p π hfin δ r ofs γ w ρ M τ hq hgap l D ξ I I']
  simp only [weightedCoeffNorm, Finset.prod_const_one, mul_one, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [norm_mul, mul_comm (∑ S, C S)]
  exact mul_le_mul_of_nonneg_left ((hC S D I I').trans
    (Finset.single_le_sum (fun S _ ↦ hC0 S) (Finset.mem_univ S))) (norm_nonneg _)

/-- **The entries of the slab transfer matrices with an insertion `G(D)` are measurable** in the
slab variables, for insertions with measurable coefficients: the entries are linear in the
insertion (`chainFock_apply_eq_sum_repr`), and for a fixed insertion continuous in the link
phases of the window. -/
theorem measurable_chainFock_apply (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) {G : ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hG : ∀ S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) S)
    (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    Measurable fun D : ChainSlabVar p ofs hfin δ s q l ↦
      chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D (G D) I I' := by
  have hfix (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
      Measurable fun D : ChainSlabVar p ofs hfin δ s q l ↦
        chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D ξ I I' := by
    have hc : Continuous fun A : slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ
        (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) 1 → ℝ ↦
        chainFockOf h m p π hfin δ ofs γ w ρ M τ hq hgap l ξ
          (fun ℓ ↦ Circle.exp (2 * Real.pi / r * A ℓ)) I I' :=
      ((continuous_chainFockOf (m := m) p π hfin δ ofs γ w ρ M τ hq hgap l ξ).matrix_elem I
        I').comp (continuous_pi fun ℓ ↦ Circle.exp.continuous.comp
          (continuous_const.mul (continuous_apply ℓ)))
    exact hc.measurable.comp measurable_fst
  simp only [chainFock_apply_eq_sum_repr p π hfin δ r ofs γ w ρ M τ hq hgap l _ (G _) I I']
  exact Finset.measurable_sum _ fun S _ ↦ (hG S).mul (hfix _)

/-- **The entries of the slab integrands are measurable** for insertions with measurable
coefficients. -/
theorem measurable_chainSlabIntegrand_apply (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    (l : Fin (L + 2)) (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    Measurable fun D : ChainSlabVar p ofs hfin δ s q l ↦
      chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq hgap θ G l D I I' := by
  simp only [chainSlabIntegrand_apply]
  exact (Complex.measurable_ofReal.comp (measurable_slabWeight θ _ _)).mul
    (measurable_chainFock_apply (m := m) p π hfin δ r ofs γ w ρ M τ hq hgap l (hGm l) I' I)

/-- **The slab integrands are dominated by a slab Gaussian** when the coefficients of the
insertions are: if `|(G_l)_S| w_θ ≤ C_G e^{-κ ∑ F²}` on the slab for every ordered monomial `ψ^S`,
the entries of `K_l` are at most `C e^{-κ ∑ F²}`, `C = C_F 2^{|I|} C_G` with `C_F` the bound of the
transfer matrices in the `ℓ¹` norm of the insertion (`exists_norm_chainFock_le`). -/
theorem norm_chainSlabIntegrand_le [Finite O] (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (κ : ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) (l : Fin (L + 2)) {CG : ℝ} (hCG : 0 ≤ CG)
    (hG : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin δ r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D) :
    ∃ C, 0 ≤ C ∧ ∀ D I I',
      ‖chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq hgap θ G l D I I'‖ ≤
        C * slabGauss (fun i ↦ p (Pi.single i 1)) hfin δ r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_norm_chainFock_le (m := m) p π hfin δ r ofs γ w ρ M τ hq hgap l
  refine ⟨CF * (Fintype.card (Finset (chainBlockSite h m Sp (ofs (q l.castSucc))
    (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)) * CG), by positivity, fun D I I' ↦ ?_⟩
  have hw := slabWeight_nonneg (r := r) θ (v := s l.succ - s l.castSucc)
    (o' := ofs (q (finRotate (L + 2) l).castSucc)) D
  rw [chainSlabIntegrand_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  calc slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D *
        ‖chainFock h m p π hfin δ r γ w ρ M τ hq hgap l D (G l D) I' I‖
      ≤ slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D *
        (CF * weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (G l D)) :=
        mul_le_mul_of_nonneg_left (hCF D _ I' I) hw
    _ = CF * (weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (G l D) *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D) := by ring
    _ ≤ CF * (Fintype.card (Finset (chainBlockSite h m Sp (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)) *
        (CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin δ r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)) :=
        mul_le_mul_of_nonneg_left (weightedCoeffNorm_mul_le_card_mul _ (hG D)) hCF0
    _ = _ := by ring

end Integrand

/-! ### The bridge -/

section Bridge

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] [Fintype O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] [DecidableEq T] [Fintype T] {S : Type*} [Fintype S] [DecidableEq S]
  (σ : Fin (n + 1) → Matrix S S ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  [∀ k, Fintype (keySite h m (S ⊕ S) k)]
  [∀ j, Fintype (chainBlockSite h m (S ⊕ S) (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × (S ⊕ S))]

/-- **The chamber functional is the integral of the trace of the slab integrands** ([LP1]
`eq:slab-trace` with insertions): for an observable `G` of the field strength that factors over
the slabs of the chain, `G(F(x)) = ∏_l Y_l(D_l)`,
`Z[G] = ∫ e^{-‖F‖²/2} |det 𝒟̄|² G(F) dc = ∫ tr (K_{r-1}(D_{r-1}) ⋯ K₀(D₀)) dx`,
the slab integrands `K_l` of the insertions `Y_l` (`chainSlabIntegrand`) with the doubled spins
`diag(σ, -σ)` and any split `θ` of the collar Gaussians, the torus variables `x = (A, z)` under
`∏ λ_{(0, r]} ⊗ ∏ count`. -/
theorem integral_photonFermionWeight_eq_integral_trace
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (hσ : ∀ μ, (σ μ).IsHermitian) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (Y : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ℝ)
    {G : (CubicalCell T (Fin (n + 1)) (1 + 1) → ℝ) → ℝ} (hG : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) =
      ∏ l, Y l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x)) :
    ((∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∫ x, trace (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ hq (chainGap_two ofs hδ hgap) θ
          (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l.rev
          (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s l.rev.castSucc)
            (ofs (q l.rev.castSucc)) (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ))
            x)).prod
        ∂((Measure.pi fun _ : CubicalCell T (Fin (n + 1)) 1 ↦ boxReal r 0).prod
          (Measure.pi fun _ : CubicalCell T (Fin (n + 1)) (1 + 1) ↦
            (Measure.count : Measure ℤ))) := by
  rw [← integral_complex_ofReal]
  rw [integral_configuration_eq (Φ := fun c ↦ ((photonFermionWeight (π.comp p) σ w ρ M τ c *
      G (fieldStrength _ r 1 c) : ℝ) : ℂ))
    ((Complex.measurable_ofReal.comp ((measurable_photonFermionWeight (π.comp p) σ w ρ M τ).mul
      (hG.comp measurable_fieldStrength))).aestronglyMeasurable)
    (fun x ↦ ((Real.exp (-(∑ b, torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x b ^ 2) / 2) *
      Complex.normSq (det (chamberDirac (π.comp p) σ w ρ M
        (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)))) *
      G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) : ℝ) : ℂ)) (fun A z ↦ rfl)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [trace_chainSlabIntegrand_algebraMap p π hfin δ r ofs _ w ρ M τ hm hh hδ hδe hsurj hker hπ hq
    hgap θ Y x, ← hYG]
  have hdet : det (chamberDirac (π.comp p) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
      (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b))) =
      (Complex.normSq (det (chamberDirac (π.comp p) σ w ρ M
        (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)))) : ℂ) := by
    convert det_chamberDirac_fromBlocks_neg_eq_normSq (π.comp p) w ρ M _ hσ
  rw [hdet]
  split_ifs <;> push_cast <;> ring

/-- **The chamber functional is the trace of the product of the slab operators** ([LP1]
`eq:slab-trace` with insertions, at site and link walls): with the hypotheses of
`integral_photonFermionWeight_eq_integral_trace`, measurable insertions dominated on each slab by
a slab Gaussian, `|Y_l| w_θ ≤ C_Y e^{-κ ∑ F²}` (`κ > 0`), and in every countable Hilbert basis of
`L²(Z ⊗ count)`, `Z` the collar variables of the classes,
`Z[G] = Tr (𝔖[K_{r-1}] ⋯ 𝔖[K₀])`, `𝔖[K_l]` the transfer operator of the slab kernel of `K_l` from
the piece of the class of its lower level to the piece of the class of its upper level
(`CubicalCochain.sigmaSlabKernel`). Every hypothesis of
`CubicalCochain.integral_trace_readSlab_eq_tsum_inner_sigma` is discharged. -/
theorem integral_photonFermionWeight_eq_tsum_inner (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (hσ : ∀ μ, (σ μ).IsHermitian) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {Y : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CY * slabGauss (fun i ↦ p (Pi.single i 1)) hfin δ r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    {G : (CubicalCell T (Fin (n + 1)) (1 + 1) → ℝ) → ℝ} (hG : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) =
      ∏ l, Y l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x))
    [MeasurableSpace (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs
      (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc)) (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ)))
        (sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ p (Pi.single i 1)) hfin δ (s l.rev.succ - s l.rev.castSucc)
          (q l.rev.castSucc) (q (finRotate (L + 2) l.rev).castSucc)
          (chainSlabIntegrand h m p π hfin δ r ofs (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ
            hq (chainGap_two ofs hδ hgap) θ (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
            l.rev))).prod (b i)⟫_ℂ := by
  have hδ0 : 0 ≤ δ := by omega
  have hmono : StrictMono fun j ↦ h (s j) + ofs (q j) :=
    Fin.strictMono_iff_lt_succ.2 fun j ↦ by have := hgap j; omega
  have hP : 0 < h (s (Fin.last (L + 2)) - s 0) := by
    have h1 : h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) + 2 * δ <
        h (s (Fin.last (L + 2))) + ofs (q (Fin.last (L + 2))) := hgap (Fin.last (L + 1))
    have h2 : h (s 0) + ofs (q 0) ≤
        h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) :=
      hmono.monotone (Fin.zero_le _)
    rw [hq] at h1
    rw [map_sub]
    omega
  rw [integral_photonFermionWeight_eq_integral_trace p π hfin δ r ofs σ w ρ M τ hm hh hδ hδe hsurj
    hker hπ hq hgap hσ θ Y hG hYG]
  refine integral_trace_readSlab_eq_tsum_inner_sigma (boxReal r 0) Measure.count ofs hsurj hker hπ
    hP hδ0 hδe hq hgap _ (fun j I I' ↦ ?_) (fun j ↦ ?_) b
  · exact (measurable_chainSlabIntegrand_apply (m := m) p π hfin δ r ofs _ w ρ M τ hq
      (chainGap_two ofs hδ hgap) θ (fun l S ↦ measurable_repr_algebraMap
        (f := fun D ↦ (Y l D : ℂ)) (Complex.measurable_ofReal.comp (hYm l)) S) j I I').comp
      (measurable_slabAssemble _ _ _ _)
  · obtain ⟨C, hC0, hC⟩ := norm_chainSlabIntegrand_le (m := m) p π hfin δ r ofs
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ hq (chainGap_two ofs hδ hgap) θ κ
      (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) j hCY
      (fun D S ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) θ D) (hY j D) S)
    have hHv := chainHeight_add_eq (h := h) (s := s) ofs hq j
    have hlt : ofs (q j.castSucc) + δ + δ <
        h (s j.succ - s j.castSucc) + ofs (q (finRotate (L + 2) j).castSucc) := by
      have := hgap j
      simp only [chainHeight, map_sub] at hHv ⊢
      omega
    exact lintegral_slabKernel_sq_ne_top hr hκ 0 hδ0 hHv hlt hC0 fun x w x' I' I ↦ hC _ I' I

omit [DecidableEq X] in
/-- **Witness**: constant insertions and the symmetric split are dominated by the slab Gaussian of
exponent `1/4`, so the hypotheses of `integral_photonFermionWeight_eq_tsum_inner` hold for the
partition function itself. -/
theorem abs_one_mul_slabWeight_le (v : X) (o' : ℤ) {o H : ℤ}
    (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1 o H) :
    |(1 : ℝ)| * slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r (fun _ ↦ 1 / 4) v o' D ≤
      1 * slabGauss (fun i ↦ p (Pi.single i 1)) hfin δ r (1 / 4) v o' D := by
  rw [abs_one, one_mul, one_mul]
  exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D

end Bridge

/-! ### The chamber functional of Grassmann observables as the trace of the slab operators -/

section GrassmannBridge

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] [Fintype O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] [DecidableEq T] [Fintype T] {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]

/-- **The chamber functional of a Grassmann observable is the integral of the trace of the slab
integrands** ([LP1] `eq:slab-trace` with Grassmann insertions of any parity, at site and link
walls): for a Grassmann observable `Φ` with `Φ(A, z) = ∏_l G_l(D_l)`, `D_l` the slab `l` read on
the torus and `G_l(D_l)` placed on the torus along the sites of its slab (`chainProj`, extension
by zero), insertions with measurable coefficients, any spins `γ` and any split `θ`,
`Z_𝕋[Φ] = ∫ tr (K_{r-1}(D_{r-1}) ⋯ K₀(D₀)) dx` (`chainSlabIntegrand`), the torus variables
`x = (A, z)` under `∏ λ_{(0, r]} ⊗ ∏ count`. -/
theorem chamberFunctional_eq_integral_trace
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {Φ : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (chainProj π s (fun j ↦ ofs (q j)) l)))
            (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l (A, z)))).prod) :
    chamberFunctional (π.comp p) γ w ρ M τ r Φ =
      ∫ x, trace (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M
          τ hq (chainGap_two ofs hδ hgap) θ G l.rev
          (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s l.rev.castSucc)
            (ofs (q l.rev.castSucc)) (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ))
            x)).prod
        ∂((Measure.pi fun _ : CubicalCell T (Fin (n + 1)) 1 ↦ boxReal r 0).prod
          (Measure.pi fun _ : CubicalCell T (Fin (n + 1)) (1 + 1) ↦
            (Measure.count : Measure ℤ))) := by
  have hread (o H : ℤ) (v : X) : Measurable (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ v o H :
      (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ) →
        SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1 o H) := by
    unfold readSlab readCells
    fun_prop
  have hT : Measurable fun x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) ×
      (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ) ↦
      trace (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M
        τ hq (chainGap_two ofs hδ hgap) θ G l.rev
        (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s l.rev.castSucc)
          (ofs (q l.rev.castSucc)) (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ))
          x)).prod :=
    (Measurable.matrix_list_prod_ofFn fun l ↦ Measurable.of_eval_matrix _ fun I I' ↦
      (measurable_chainSlabIntegrand_apply (m := m) p π hfin δ r ofs γ w ρ M τ hq
        (chainGap_two ofs hδ hgap) θ hGm l.rev I I').comp (hread _ _ _)).matrix_trace
  have hrep (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)) :
      ((Real.exp (-(∑ b, fieldStrength _ r 1
        ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) b ^ 2) / 2) : ℝ) : ℂ) *
        berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M (τ * linkField
            ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1)))) *
            Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1)) =
      trace (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M
        τ hq (chainGap_two ofs hδ hgap) θ G l.rev
        (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s l.rev.castSucc)
          (ofs (q l.rev.castSucc)) (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ))
          (A, (z : CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)))).prod := by
    rw [trace_chainSlabIntegrand p π hfin δ r ofs γ w ρ M τ hm hh hδ hδe hsurj hker hπ hq hgap θ G,
      ite_eq_left (mem_cocycles_iff.1 z.2), mul_one, hΦ, linkField_mk]
    rfl
  have hmeas : Measurable fun c : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 ↦
      ((Real.exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) : ℝ) : ℂ) *
        berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M (τ * linkField c))) *
            Φ c) := by
    refine measurable_from_quotient.2 ?_
    convert hT.comp (measurable_id.prodMap measurable_subtype_coe) using 1
    funext ⟨A, z⟩
    exact hrep A z
  rw [chamberFunctional_eq_integral]
  refine (integral_configuration_eq hmeas.aestronglyMeasurable (fun x ↦ trace (List.ofFn
    fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq
      (chainGap_two ofs hδ hgap) θ G l.rev (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ
        (s l.rev.castSucc) (ofs (q l.rev.castSucc))
        (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ)) x)).prod) hrep).trans
    (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  split_ifs with hz
  · rfl
  · rw [trace_chainSlabIntegrand p π hfin δ r ofs γ w ρ M τ hm hh hδ hδe hsurj hker hπ hq hgap θ G,
      ite_eq_right hz]
    simp

omit [Fintype O] in
/-- **The chamber functional of a Grassmann observable is the trace of the product of the slab
operators** ([LP1] `eq:slab-trace` with Grassmann insertions of any parity, at site and link
walls; the class `𝓘_Ξ` of `eq:slab-integrand-growth` in the form `|(G_l)_S| w_θ ≤ C_G e^{-κ ∑ F²}`
after the slab weight): with the hypotheses of `chamberFunctional_eq_integral_trace`,
coefficients of the insertions dominated on each slab by a slab Gaussian (`κ > 0`), and in every
countable Hilbert basis of `L²(Z ⊗ count)`, `Z` the collar variables of the classes,
`Z_𝕋[Φ] = Tr (𝔖[K_{r-1}] ⋯ 𝔖[K₀])`, `𝔖[K_l]` the transfer operator of the slab kernel of `K_l`
from the piece of the class of its lower level to the piece of the class of its upper level
(`CubicalCochain.sigmaSlabKernel`). Any spins `γ`. -/
theorem chamberFunctional_eq_tsum_inner [Finite O] (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ l D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin δ r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    {Φ : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (chainProj π s (fun j ↦ ofs (q j)) l)))
            (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l (A, z)))).prod)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs
      (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))))) :
    chamberFunctional (π.comp p) γ w ρ M τ r Φ =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc)) (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ)))
        (sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ p (Pi.single i 1)) hfin δ (s l.rev.succ - s l.rev.castSucc)
          (q l.rev.castSucc) (q (finRotate (L + 2) l.rev).castSucc)
          (chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M τ hq (chainGap_two ofs hδ hgap) θ G
            l.rev))).prod (b i)⟫_ℂ := by
  have := Fintype.ofFinite O
  have hδ0 : 0 ≤ δ := by omega
  have hmono : StrictMono fun j ↦ h (s j) + ofs (q j) :=
    Fin.strictMono_iff_lt_succ.2 fun j ↦ by have := hgap j; omega
  have hP : 0 < h (s (Fin.last (L + 2)) - s 0) := by
    have h1 : h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) + 2 * δ <
        h (s (Fin.last (L + 2))) + ofs (q (Fin.last (L + 2))) := hgap (Fin.last (L + 1))
    have h2 : h (s 0) + ofs (q 0) ≤
        h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) :=
      hmono.monotone (Fin.zero_le _)
    rw [hq] at h1
    rw [map_sub]
    omega
  rw [chamberFunctional_eq_integral_trace p π hfin δ r ofs γ w ρ M τ hm hh hδ hδe hsurj hker hπ hq
    hgap θ hGm hΦ]
  refine integral_trace_readSlab_eq_tsum_inner_sigma (boxReal r 0) Measure.count ofs hsurj hker hπ
    hP hδ0 hδe hq hgap _ (fun j I I' ↦ ?_) (fun j ↦ ?_) b
  · exact (measurable_chainSlabIntegrand_apply (m := m) p π hfin δ r ofs γ w ρ M τ hq
      (chainGap_two ofs hδ hgap) θ hGm j I I').comp (measurable_slabAssemble _ _ _ _)
  · obtain ⟨C, hC0, hC⟩ := norm_chainSlabIntegrand_le (m := m) p π hfin δ r ofs γ w ρ M τ hq
      (chainGap_two ofs hδ hgap) θ κ G j hCG (hG j)
    have hHv := chainHeight_add_eq (h := h) (s := s) ofs hq j
    have hlt : ofs (q j.castSucc) + δ + δ <
        h (s j.succ - s j.castSucc) + ofs (q (finRotate (L + 2) j).castSucc) := by
      have := hgap j
      simp only [chainHeight, map_sub] at hHv ⊢
      omega
    exact lintegral_slabKernel_sq_ne_top hr hκ 0 hδ0 hHv hlt hC0 fun x w x' I' I ↦ hC _ I' I

/-- **The chamber functional of a Grassmann observable with insertions of prescribed slab
heights** (`chamberFunctional_eq_integral_trace` with the heights `H l` given as data): if the
slab `l` has the height `H l = h (s_{l+1} - s_l) + o_{l+1}` and `Φ(A, z) = ∏_l G_l(D_l)`, `D_l`
the slab `l` read on the torus with the height `H l` and `G_l(D_l)` placed on the torus along the
sites of its slab (`chamberProj` at `s_l`, extension by zero), then
`Z_𝕋[Φ] = ∫ tr (K_{r-1}(D_{r-1}) ⋯ K₀(D₀)) dx` for the slab integrands `K_l` of the insertions
`G'_l` of the slabs of the chain equal to `G_l` read through `slabVarCast`. -/
theorem chamberFunctional_eq_integral_trace_of_height
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (H : Fin (L + 2) → ℤ)
    (hH : ∀ l, chainHeight (h := h) s l + ofs (q l.succ) = H l)
    [∀ l, Finite (chainBlockSite h m Sp (ofs (q l.castSucc)) (H l) ×ₗ Fin 2)]
    {G : (l : Fin (L + 2)) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1
      (ofs (q l.castSucc)) (H l) →
        ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) (H l) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (H l) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {G' : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hG' : ∀ l D, HEq (G' l D) (G l (slabVarCast _ hfin δ (hH l) D)))
    {Φ : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun a : chainBlockSite h m Sp (ofs (q l.castSucc)) (H l) ↦
            (chamberProj π (s l.castSucc) a.1.1, a.1.2)))
            (G l (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s l.castSucc)
              (ofs (q l.castSucc)) (H l) (A, z)))).prod) :
    chamberFunctional (π.comp p) γ w ρ M τ r Φ =
      ∫ x, trace (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand h m p π hfin δ r ofs γ w ρ M
          τ hq (chainGap_two ofs hδ hgap) θ G' l.rev
          (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s l.rev.castSucc)
            (ofs (q l.rev.castSucc)) (h (s l.rev.succ - s l.rev.castSucc) + ofs (q l.rev.succ))
            x)).prod
        ∂((Measure.pi fun _ : CubicalCell T (Fin (n + 1)) 1 ↦ boxReal r 0).prod
          (Measure.pi fun _ : CubicalCell T (Fin (n + 1)) (1 + 1) ↦
            (Measure.count : Measure ℤ))) := by
  have hH' : H = fun l ↦ chainHeight (h := h) s l + ofs (q l.succ) :=
    funext fun l ↦ (hH l).symm
  subst hH'
  have hGG : G' = G := funext fun l ↦ funext fun D ↦ eq_of_heq (hG' l D)
  subst hGG
  exact chamberFunctional_eq_integral_trace p π hfin δ r ofs γ w ρ M τ hm hh hδ hδe hsurj hker hπ
    hq hgap θ hGm hΦ

end GrassmannBridge

end AbelianGauge
