/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualChainStep

/-!
# The trace of a chain of alternating slab operators

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, the
fold identity `eq:sides-slab-norm` (L4272–4277, proof L4297–4308, through `eq:slab-fold-holder`
L1856–1886): on the torus `𝕋(Ξ; 2kh)` the fold of an insertion `G` of one slab has the partition
function `Tr (𝔖[G]⋆ 𝔖[G])^k`, because the slab operators of the `2k` slabs of the fold are
`𝔖[G]` on the translated copies and `𝔖[G]⋆` on the reflected ones, and their product, listed from
the top, telescopes. `chamberFunctional_slabFold_eq_tsum_inner` (DualChainStep) is this for a
chain of ONE class and ONE step; along `ℓ₋` with an odd slab height the reflected copies start at
another offset (the two-class chain of DiagonalMinusFold), so the classes, steps, heights and
backgrounds of the slabs must be arbitrary.

* `ContinuousLinearMap.tsum_inner_prod_ofFn_rev_eq_adjoint_mul_pow`: the trace of the product,
  listed from the top, of `2(K + 1)` operators alternating `A`, `A⋆` is `Tr (A⋆ A)^{K+1}`.
* `AbelianGauge.dualSlabOp_congr_of_eq`: the dual slab operator is determined by its data (classes,
  step, height, background, upper matrix, insertion), which the slabs of a chain have only up to
  equality.
* `AbelianGauge.integral_photonFermionWeight_eq_tsum_inner_pow_of_alternate` (the step from a
  chain of two slabs to a chain of `2(K + 1)` slabs; reduction of `eq:sides-slab-norm` to the
  slab rules `halt`): for a chain of `2(K + 1)` slabs with ANY classes, steps, heights and
  backgrounds, in which the dual slab operator of the data of slab `l` is `𝔖` for even `l` and `𝔖⋆`
  for odd `l` (the translation and reflection rules of `eq:slab-operator-rules` with the closing),
  `Z[G] = Tr (𝔖⋆ 𝔖)^{K+1}` (`integral_photonFermionWeight_eq_tsum_inner_dual_of_step`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §4.2 `eq:slab-operator-rules`, §4.3 `prop:slab-fold-holder`,
  §10 `prop:unequal-slabs`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped InnerProductSpace

/-- **The trace of an alternating product listed from the top**: for `2(K + 1)` operators equal
to `A` at the even and to `A⋆` at the odd positions, `Tr (T_{2K+1} ⋯ T₀) = Tr (A⋆ A)^{K+1}` in every
Hilbert basis (`List.prod_ofFn_rev_ite_even`). -/
theorem ContinuousLinearMap.tsum_inner_prod_ofFn_rev_eq_adjoint_mul_pow {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ι ℂ E)
    (K : ℕ) (A : E →L[ℂ] E) (T : Fin (2 * K + 2) → E →L[ℂ] E)
    (hT : ∀ l, T l = if Even (l : ℕ) then A else ContinuousLinearMap.adjoint A) :
    ∑' i, ⟪b i, (List.ofFn fun l ↦ T l.rev).prod (b i)⟫_ℂ =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint A * A) ^ (K + 1)) (b i)⟫_ℂ := by
  rw [← List.prod_ofFn_rev_ite_even A (ContinuousLinearMap.adjoint A) K]
  exact congrArg (fun S : E →L[ℂ] E ↦ ∑' i, ⟪b i, S (b i)⟫_ℂ)
    (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ hT l.rev)))

namespace AbelianGauge

section Congr

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ)
  [∀ o H, Fintype (chainBlockSite h m Sp o H)]
  [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]

/-- **The dual slab operator of a slab is determined by its data**: equal classes, steps,
heights, backgrounds, upper matrices and insertions give the same operator, the weights, upper
matrices and insertions given as families over the classes (and heights). The slabs of a chain
have their data only up to equality (e.g. the class of the level `l` of an alternating chain is
`0` for even `l`), so this transports the slab rules of `dualSlabOp` to the slabs of a chain. -/
theorem dualSlabOp_congr_of_eq {c c' c₀ c₁ : O} {v v₀ : X} {H H₀ : ℤ} (hc : c = c₀)
    (hc' : c' = c₁) (hv : v = v₀) (hHH : H = H₀) (hH : H = h v + ofs c') (hg : ofs c < H)
    (hH₀ : H₀ = h v₀ + ofs c₁) (hg₀ : ofs c₀ < H₀)
    {u u₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hu : u = u₀)
    (β α : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)
    {P P₀ : (o : O) → Matrix (Finset (chainMode h m Sp (ofs o) ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs o) ×ₗ Fin 2)) ℂ} (hP : ∀ o, P o = P₀ o)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G G₀ : (o : O) → (H : ℤ) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs o) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs o) H ×ₗ Fin 2 → ℂ)}
    (hG : ∀ o H, G o H = G₀ o H) :
    dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hg u (β c) (α c') (P c') θ (G c H) =
      dualSlabOp h m p hfin r γ w ρ M ofs c₀ c₁ v₀ hH₀ hg₀ u₀ (β c₀) (α c₁) (P₀ c₁) θ
        (G₀ c₀ H₀) := by
  have hP' : P = P₀ := funext hP
  have hG' : G = G₀ := funext fun o ↦ funext (hG o)
  subst hc hc' hv hHH hu hP' hG'
  rfl

end Congr

section Alternate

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

/-- **The partition function of a chain of `2(K + 1)` alternating slabs is `Tr (𝔖⋆ 𝔖)^{K+1}`**
(reduction of [LP1] `eq:sides-slab-norm`, L4272–4277, proof L4297–4308, to the slab rules
`halt`; NOT the source statement, whose tori and folds are the concrete instances, e.g.
`integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow`): with the hypotheses of
`integral_photonFermionWeight_eq_tsum_inner_dual_of_step` for a chain of `2(K + 1)` slabs of any
classes `q`, steps `v l`, heights `H l` and backgrounds `u l`, if the dual slab operator of the
data of slab `l` (with the closing parity on the last one) is `𝔖` for even `l` and `𝔖⋆` for odd
`l`, then `Z[G] = Tr (𝔖⋆ 𝔖)^{K+1}` in every countable Hilbert basis of the dual mirror space. -/
theorem integral_photonFermionWeight_eq_tsum_inner_pow_of_alternate (hr : 0 < r)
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
    (𝔖 : Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))
    (halt : ∀ l : Fin (2 * K + 2), dualSlabOp h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
      w ρ M ofs (q l.castSucc) (q (finRotate (2 * K + 2) l).castSucc) (v l) (hH l) (hHg l) (u l)
      (β (q l.castSucc)) (α (q (finRotate (2 * K + 2) l).castSucc))
      (if l = Fin.last (2 * K + 1) then fockParity else 1) θ
      (fun D ↦ algebraMap ℂ _ (Y l D : ℂ)) =
        if Even (l : ℕ) then 𝔖 else ContinuousLinearMap.adjoint 𝔖)
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint 𝔖 * 𝔖) ^ (K + 1)) (b i)⟫_ℂ := by
  have key := integral_photonFermionWeight_eq_tsum_inner_dual_of_step p π hfin r ofs σ w ρ M τ α
    β hr hm hh hδe hsurj hker hπ hq hgap hαβ hσ θ v H hv hH hHg u hu hYm hκ hCY hY hYG b
  have hpow := ContinuousLinearMap.tsum_inner_prod_ofFn_rev_eq_adjoint_mul_pow b K 𝔖 _ halt
  exact key.trans hpow

end Alternate

end AbelianGauge
