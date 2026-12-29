/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChainTraceHolder
public import GibbsMeasure.Model.AbelianGauge.DualChainStep
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.HilbertSchmidtFold
public import GibbsMeasure.Specification.RandomField.AnySide

/-!
# The trace Hölder bound of the chamber functional on the dual slab operators

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`
(L4256–4287), the Hölder half of its proof (L4310–4322): on a torus cut along a chain of `2k`
slabs of a mirror family, `Z_𝕋[∏ⱼ Gⱼ] = Tr (closing · 𝔖[G_{2k}] ⋯ 𝔖[G₁])`, every slab operator is
Hilbert–Schmidt, and the Schatten Hölder inequality eq:slab-schatten-holder (L1825–1828) with every
exponent `2k` gives `|Z_𝕋[∏ⱼ Gⱼ]|^{2k} ≤ ∏ⱼ ‖𝔖[Gⱼ]‖_{2k}^{2k}`. With eq:sides-slab-norm
(L4275–4277, `Z_{𝕋ⱼ}[fold Gⱼ] = ‖𝔖[Gⱼ]‖_{2k}^{2k} ≥ 0`) this is eq:sides-holder (L4278–4281).

ChainTraceHolder proves the bound for the COLLAR slab operators; every fold identity of the
carrier is stated for the DUAL slab operators (`dualSlabOp`, DualChainStep), so the bound is
restated here on the dual operators of the slab data, with the Schatten norm as the printed
object: it then composes with the fold identities (which may live on another dual mirror space)
without a common Hilbert basis.

* `ContinuousLinearMap.schattenNorm_adjoint`: `‖T⋆‖_p = ‖T‖_p`.
* `ContinuousLinearMap.norm_tsum_inner_prod_ofFn_rev_pow_le_prod_schattenNorm`: the trace Hölder
  inequality `|Tr (T_{2K+1} ⋯ T₀)|^{2(K+1)} ≤ ∏ⱼ ‖Tⱼ‖_{2(K+1)}^{2(K+1)}`.
* `ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner`: a real number equal to the
  fold trace `Tr (T⋆ T)^N` of a Hilbert–Schmidt `T` is `‖T‖_{2N}^{2N}` (the form in which a fold
  identity `Z = Tr (𝔖⋆ 𝔖)^N` enters eq:sides-holder).
* `AbelianGauge.tsum_enorm_dualSlabOp_apply_sq_ne_top_of_step`: the dual slab operator of the data
  of any slab of a chain (closing parity on the last one) is Hilbert–Schmidt.
* `AbelianGauge.abs_integral_photonFermionWeight_pow_le_prod_schattenNorm` (HOLDER-DUAL): for a
  chain of `2(K + 1)` slabs with any classes, steps, heights and backgrounds and photon insertions
  dominated by a slab Gaussian, `|Z[G]|^{2(K+1)} ≤ ∏ⱼ ‖𝔖ⱼ‖_{2(K+1)}^{2(K+1)}`.
* `AbelianGauge.abs_integral_photonFermionWeight_le_prod_rpow_of_fold`: eq:sides-holder in its
  printed form `|Z_𝕋[∏ⱼ Gⱼ]| ≤ ∏ⱼ Zⱼ^{1/(2k)}`, `Zⱼ ≥ 0`, for numbers `Zⱼ = ‖𝔖ⱼ‖_{2k}^{2k}`
  (reduction of eq:sides-holder to eq:sides-slab-norm on the replacement tori `𝕋ⱼ`, the
  hypothesis `hZ`; the instance at the empty slab along `ℓ₋` is
  `abs_integral_photonFermionWeight_diagTorus_diagMinus_le_prod_rpow`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §4.2 `thm:slab-operators`, `eq:slab-schatten-holder`, §10
  `prop:unequal-slabs`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The Schatten norm is invariant under the adjoint**: `‖T⋆‖_p = ‖T‖_p`
(`eSchattenNorm_adjoint`). -/
theorem schattenNorm_adjoint {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (T : E →L[ℂ] F) (p : ℝ) : (adjoint T).schattenNorm p = T.schattenNorm p :=
  congrArg ENNReal.toReal (eSchattenNorm_adjoint T)

/-- **The trace Hölder inequality in Schatten norms**: for `2(K + 1)` Hilbert–Schmidt operators
`Tⱼ`, `|Tr (T_{2K+1} ⋯ T₀)|^{2(K+1)} ≤ ∏ⱼ ‖Tⱼ‖_{2(K+1)}^{2(K+1)}`
(`norm_tsum_inner_prod_ofFn_rev_pow_le`, `norm_tsum_inner_adjoint_mul_pow_apply_eq`). -/
theorem norm_tsum_inner_prod_ofFn_rev_pow_le_prod_schattenNorm (b : HilbertBasis ι ℂ E) (K : ℕ)
    (T : Fin (2 * K + 2) → E →L[ℂ] E) (hT : ∀ j, ∑' i, ‖T j (b i)‖ₑ ^ 2 ≠ ⊤) :
    ‖∑' i, ⟪b i, (List.ofFn fun l ↦ T l.rev).prod (b i)⟫_ℂ‖ ^ (2 * (K + 1)) ≤
      ∏ j, (T j).schattenNorm (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1)) :=
  (norm_tsum_inner_prod_ofFn_rev_pow_le b K T hT).trans_eq
    (Finset.prod_congr rfl fun j _ ↦
      norm_tsum_inner_adjoint_mul_pow_apply_eq b (hT j) (Nat.succ_ne_zero K))

/-- **A real fold trace is a Schatten norm**: if `z = Tr (T⋆ T)^N` for a Hilbert–Schmidt `T` and
`N ≥ 1`, then `z = ‖T‖_{2N}^{2N}` (`tsum_inner_adjoint_mul_pow_apply_eq`: the trace is a
nonnegative real; `norm_tsum_inner_adjoint_mul_pow_apply_eq`). -/
theorem eq_schattenNorm_pow_of_ofReal_eq_tsum_inner (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}
    (hT : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ⊤) {N : ℕ} (hN : N ≠ 0) {z : ℝ}
    (hz : (z : ℂ) = ∑' i, ⟪b i, ((adjoint T * T) ^ N) (b i)⟫_ℂ) :
    z = T.schattenNorm (2 * (N : ℝ)) ^ (2 * N) := by
  have hre := hz.trans (tsum_inner_adjoint_mul_pow_apply_eq b hT hN)
  have hz0 : 0 ≤ z := by
    rw [Complex.ofReal_injective hre]
    exact ENNReal.toReal_nonneg
  have hn := (congrArg norm hz).trans (norm_tsum_inner_adjoint_mul_pow_apply_eq b hT hN)
  rw [Complex.norm_real, Real.norm_of_nonneg hz0] at hn
  exact hn

end ContinuousLinearMap

namespace AbelianGauge

/-! ### Every slab operator of a chain is Hilbert–Schmidt -/

section HilbertSchmidt

open scoped ENNReal

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] {Sp : Type*} [Finite Sp] [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The dual slab operator of the data of a slab of a chain is Hilbert–Schmidt** (the
Hilbert–Schmidt property of [LP1] `thm:slab-operators`, L1706–1737, for the slab `l` of any chain,
the closing parity on the last slab): for the step `v`, the height `H`, the background `u` read at
`s_l` on its window and a Grassmann insertion `G` with measurable coefficients dominated by the
slab Gaussian, `∑ᵢ ‖𝔖 bᵢ‖² < ∞` in every Hilbert basis of the dual mirror space
(`measurable_dualSlabKernel_apply_of_step`, `lintegral_dualSlabKernel_sq_ne_top_of_step`). -/
theorem tsum_enorm_dualSlabOp_apply_sq_ne_top_of_step (hm : m ⬝ᵥ m ∣ 2) (hr : 0 < r)
    (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (l : Fin (L + 2)) {v : X} {H : ℤ}
    (hv : s l.succ - s l.castSucc = v) (hH : H = h v + ofs (q (finRotate (L + 2) l).castSucc))
    (hg : ofs (q l.castSucc) < H) [Fintype (chainBlockSite h m Sp (ofs (q l.castSucc)) H)]
    {u : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q l.castSucc)) H 1,
      readLinkField π (s l.castSucc) τ b = u b)
    {G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc)) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) H ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) S‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v
        (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
      CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v
        (ofs (q (finRotate (L + 2) l).castSucc)) D)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    {ι' : Type*}
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))))) :
    ∑' i, ‖dualSlabOp h m p hfin r γ w ρ M ofs (q l.castSucc) (q (finRotate (L + 2) l).castSucc)
      v hH hg u (β (q l.castSucc)) (α (q (finRotate (L + 2) l).castSucc))
      (if l = Fin.last (L + 1) then fockParity else 1) θ G (b i)‖ₑ ^ 2 ≠ ⊤ := by
  have := Fintype.ofFinite O
  have : ∀ j : Fin (L + 2), Finite (chainBlockSite h m Sp (ofs (q j.castSucc))
      (chainHeight (h := h) s j + ofs (q j.succ))) := fun _ ↦ finite_chainBlockSite hm hfin _ _
  have hK := measurable_sigmaKernel (Z := DualMirrorVar p hfin ofs) (q l.castSucc)
    (q (finRotate (L + 2) l).castSucc)
    (measurable_dualSlabKernel_apply_of_step p π hfin r ofs γ w ρ M τ α β hm hq hgap θ l hv hH hg
      hu hGm)
  have h2 := (lintegral_transferAbsKernel_sigmaKernel_sq (dualMirrorMeasure p hfin r ofs) _ _ _
    _).trans_ne (lintegral_dualSlabKernel_sq_ne_top_of_step p π hfin r ofs γ w ρ M τ α β hm hr hq
      hgap θ l hv hH hg hu G hκ hCG hG)
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_transferOp hK h2)
    (memLp_transferKernel hK h2) b

end HilbertSchmidt

/-! ### The trace Hölder bound on the dual slab operators -/

section Holder

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {K : ℕ} {s : Fin (2 * K + 2 + 1) → X}
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ) {q : Fin (2 * K + 2 + 1) → O}
  [DecidableEq X] [DecidableEq T] [Fintype T] {S : Type*} [Fintype S] [DecidableEq S]
  (σ : Fin (n + 1) → Matrix S S ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  [∀ k, Fintype (keySite h m (S ⊕ S) k)]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  (α β : (o : O) → chainMode h m (S ⊕ S) (ofs o) ×ₗ Fin 2 → ℂ)

/-- **HOLDER-DUAL: the trace Hölder bound of the chamber functional on the dual slab operators**
([LP1] `prop:unequal-slabs`, the Hölder half of the proof L4310–4322 with
`eq:slab-schatten-holder` L1825–1828; a reduction of `eq:sides-holder` (L4278–4281) to the
Schatten norms of the slab operators, NOT the source statement, whose right side is the folded
partition functions — `abs_integral_photonFermionWeight_le_prod_rpow_of_fold`): with the
hypotheses of `integral_photonFermionWeight_eq_tsum_inner_dual_of_step` for a chain of `2(K + 1)`
slabs (any mirror family `m ⬝ m ∣ 2`, any closing period, any classes `q`, steps `v l`, heights
`H l` and backgrounds `u l`, photon insertions `Y l` dominated by a slab Gaussian),
`|Z[G]|^{2(K+1)} ≤ ∏ⱼ ‖𝔖ⱼ‖_{2(K+1)}^{2(K+1)}`, `𝔖ⱼ` the dual slab operator of the data of the slab
`j` (closing parity on the last one). The Hilbert basis `b` is a datum of the trace formula only
(`exists_countable_hilbertBasis_dualMirror`). -/
theorem abs_integral_photonFermionWeight_pow_le_prod_schattenNorm (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (2 * K + 2)) - s 0))
    (hπ : π (s (Fin.last (2 * K + 2)) - s 0) = 0) (hq : q (Fin.last (2 * K + 2)) = q 0)
    (hgap : ∀ j : Fin (2 * K + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (hαβ : ∀ l : Fin (2 * K + 2), slabCross h m p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
      (readLinkField π (s l.castSucc) τ) (s l.succ - s l.castSucc)
        (o' := ofs (q (finRotate (2 * K + 2) l).castSucc)) =
          α (q (finRotate (2 * K + 2) l).castSucc) * β (q (finRotate (2 * K + 2) l).castSucc))
    (hσ : ∀ μ, (σ μ).IsHermitian) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (v : Fin (2 * K + 2) → X) (H : Fin (2 * K + 2) → ℤ)
    (hv : ∀ l, s l.succ - s l.castSucc = v l)
    (hH : ∀ l, H l = h (v l) + ofs (q (finRotate (2 * K + 2) l).castSucc))
    (hHg : ∀ l, ofs (q l.castSucc) < H l)
    [∀ l, Fintype (chainBlockSite h m (S ⊕ S) (ofs (q l.castSucc)) (H l))]
    (u : Fin (2 * K + 2) → CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hu : ∀ l, ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q l.castSucc))
      (H l) 1, readLinkField π (s l.castSucc) τ b = u l b)
    {Y : (l : Fin (2 * K + 2)) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (ofs (q l.castSucc)) (H l) → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (v l)
      (ofs (q (finRotate (2 * K + 2) l).castSucc)) D ≤
        CY * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (v l)
          (ofs (q (finRotate (2 * K + 2) l).castSucc)) D)
    {G : (CubicalCell T (Fin (n + 1)) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) =
      ∏ l, Y l (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.castSucc)
        (ofs (q l.castSucc)) (H l) x))
    [MeasurableSpace (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))) :
    |∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c)| ^
        (2 * (K + 1)) ≤
      ∏ j : Fin (2 * K + 2), (dualSlabOp h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
        ofs (q j.castSucc) (q (finRotate (2 * K + 2) j).castSucc) (v j) (hH j) (hHg j) (u j)
        (β (q j.castSucc)) (α (q (finRotate (2 * K + 2) j).castSucc))
        (if j = Fin.last (2 * K + 1) then fockParity else 1) θ
        (fun D ↦ algebraMap ℂ _ (Y j D : ℂ))).schattenNorm (2 * ((K + 1 : ℕ) : ℝ)) ^
          (2 * (K + 1)) := by
  have hHS : ∀ j : Fin (2 * K + 2), ∑' i, ‖dualSlabOp h m p hfin r
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs (q j.castSucc)
      (q (finRotate (2 * K + 2) j).castSucc) (v j) (hH j) (hHg j) (u j) (β (q j.castSucc))
      (α (q (finRotate (2 * K + 2) j).castSucc))
      (if j = Fin.last (2 * K + 1) then fockParity else 1) θ
      (fun D ↦ algebraMap ℂ _ (Y j D : ℂ)) (b i)‖ₑ ^ 2 ≠ ⊤ := fun j ↦
    tsum_enorm_dualSlabOp_apply_sq_ne_top_of_step p π hfin r ofs _ w ρ M τ α β hm hr hq hgap θ j
      (hv j) (hH j) (hHg j) (hu j) (fun S ↦ measurable_repr_algebraMap
        (f := fun D ↦ (Y j D : ℂ)) (Complex.measurable_ofReal.comp (hYm j)) S) hκ hCY
      (fun D S ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) θ D) (hY j D) S)
      b
  have e := integral_photonFermionWeight_eq_tsum_inner_dual_of_step p π hfin r ofs σ w ρ M τ α β
    hr hm hh hδe hsurj hker hπ hq hgap hαβ hσ θ v H hv hH hHg u hu hYm hκ hCY hY hYG b
  have key := ContinuousLinearMap.norm_tsum_inner_prod_ofFn_rev_pow_le_prod_schattenNorm b K _ hHS
  refine Eq.trans_le ?_ ((le_of_eq (congrArg (fun z : ℂ ↦ ‖z‖ ^ (2 * (K + 1))) e)).trans key)
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- **eq:sides-holder from the Schatten norms of the slab operators** ([LP1] `prop:unequal-slabs`,
`eq:sides-holder` L4278–4281 in its printed form; reduction to `hZ`, i.e. to `eq:sides-slab-norm`
(L4275–4277) on the replacement tori `𝕋ⱼ` together with the identification of the slab operator
of `𝕋ⱼ` with that of the slab `j` of `𝕋` (L4297–4299), NOT the source statement): under the
hypotheses of `abs_integral_photonFermionWeight_pow_le_prod_schattenNorm`, for numbers
`Zⱼ = ‖𝔖ⱼ‖_{2(K+1)}^{2(K+1)}` (the folded partition functions `Z_{𝕋ⱼ}[fold Gⱼ]` of
eq:sides-slab-norm, e.g. through `ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner`
from a fold trace identity), every `Zⱼ ≥ 0` and `|Z_𝕋[G]| ≤ ∏ⱼ Zⱼ^{1/(2(K+1))}`
(`abs_integral_photonFermionWeight_pow_le_prod_schattenNorm`, `RandomField.le_prod_rpow_of_pow_le`).
-/
theorem abs_integral_photonFermionWeight_le_prod_rpow_of_fold (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (2 * K + 2)) - s 0))
    (hπ : π (s (Fin.last (2 * K + 2)) - s 0) = 0) (hq : q (Fin.last (2 * K + 2)) = q 0)
    (hgap : ∀ j : Fin (2 * K + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (hαβ : ∀ l : Fin (2 * K + 2), slabCross h m p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
      (readLinkField π (s l.castSucc) τ) (s l.succ - s l.castSucc)
        (o' := ofs (q (finRotate (2 * K + 2) l).castSucc)) =
          α (q (finRotate (2 * K + 2) l).castSucc) * β (q (finRotate (2 * K + 2) l).castSucc))
    (hσ : ∀ μ, (σ μ).IsHermitian) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (v : Fin (2 * K + 2) → X) (H : Fin (2 * K + 2) → ℤ)
    (hv : ∀ l, s l.succ - s l.castSucc = v l)
    (hH : ∀ l, H l = h (v l) + ofs (q (finRotate (2 * K + 2) l).castSucc))
    (hHg : ∀ l, ofs (q l.castSucc) < H l)
    [∀ l, Fintype (chainBlockSite h m (S ⊕ S) (ofs (q l.castSucc)) (H l))]
    (u : Fin (2 * K + 2) → CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hu : ∀ l, ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q l.castSucc))
      (H l) 1, readLinkField π (s l.castSucc) τ b = u l b)
    {Y : (l : Fin (2 * K + 2)) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (ofs (q l.castSucc)) (H l) → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (v l)
      (ofs (q (finRotate (2 * K + 2) l).castSucc)) D ≤
        CY * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (v l)
          (ofs (q (finRotate (2 * K + 2) l).castSucc)) D)
    {G : (CubicalCell T (Fin (n + 1)) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) =
      ∏ l, Y l (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.castSucc)
        (ofs (q l.castSucc)) (H l) x))
    [MeasurableSpace (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))))))
    (Z : Fin (2 * K + 2) → ℝ)
    (hZ : ∀ j, Z j = (dualSlabOp h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs
      (q j.castSucc) (q (finRotate (2 * K + 2) j).castSucc) (v j) (hH j) (hHg j) (u j)
      (β (q j.castSucc)) (α (q (finRotate (2 * K + 2) j).castSucc))
      (if j = Fin.last (2 * K + 1) then fockParity else 1) θ
      (fun D ↦ algebraMap ℂ _ (Y j D : ℂ))).schattenNorm (2 * ((K + 1 : ℕ) : ℝ)) ^
        (2 * (K + 1))) :
    (∀ j, 0 ≤ Z j) ∧
      |∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c)| ≤
        ∏ j, Z j ^ (1 / ((2 * (K + 1) : ℕ) : ℝ)) := by
  have hZ0 : ∀ j, 0 ≤ Z j := fun j ↦ by
    rw [hZ j]
    exact pow_nonneg ENNReal.toReal_nonneg _
  refine ⟨hZ0, RandomField.le_prod_rpow_of_pow_le (by omega) (abs_nonneg _) hZ0 ?_⟩
  refine (abs_integral_photonFermionWeight_pow_le_prod_schattenNorm p π hfin r ofs σ w ρ M τ α β
    hr hm hh hδe hsurj hker hπ hq hgap hαβ hσ θ v H hv hH hHg u hu hYm hκ hCY hY hYG b).trans_eq ?_
  exact Finset.prod_congr rfl fun j _ ↦ (hZ j).symm

end Holder

end AbelianGauge
