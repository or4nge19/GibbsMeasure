/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalSameSlab
public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusPhotonFold
public import GibbsMeasure.Model.AbelianGauge.DualSlabGauge

/-!
# The second fold of the any-side chessboard: `D'(a, n, n)` along `ℓ₊`

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`, the
second fold (L4505–4515): `lem:one-step` (L4375–4410) on `D'(m/2, n, n)` along the family
`ℓ² = x₁ + x₂`, cross-section `⟨(m/2) e₋, n e₃⟩`, closing vector `n e₊` (`χ(n e₊) = +1`, the
parity of the trace), the cuts at `jh`, `0 ≤ j ≤ 2k₂ - 1`, and at `2n` (L4402). The slabs of the
one-step chain from `e₁` (steps `j m₊`, exceptional closing step `j' m₊`, `n = (2K + 1) j + j'`)
have the slab operators of the folds of `D(a, b, n)` and `D(a, b', n)`, read at `e₁` in the seams
of those tori (SAME-SLAB `dualSlabOp_diagTorus_diagPlus_sameSlab`: equal operators), the closing
parity removed by `schattenNorm_dualSlabOp_fockParity`; with HOLDER-DUAL
(`abs_integral_photonFermionWeight_pow_le_prod_schattenNorm`):

* `abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_fold` (operator form);
* `abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_prod_fold` (eq:sides-step at the
  second fold in power form, through eq:sides-slab-norm
  `integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm` on `D(m/2, m, n)` and
  `integral_photonFermionWeight_diagTorus_diagPlus_eq_schattenNorm` on `D(m/2, k₂(h + 2s), n)`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2; archived `QED3/OLD/` §10 (`lem:one-step`, `prop:unequal-slabs`,
  `prop:fold-any-side`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

section OfEq

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {Sp : Type*} [DecidableEq Sp] (γ : Fin 3 → Matrix Sp Sp ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal Sp k)]
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ)
  [MeasurableSpace (Σ c : O, Finset (chainMode (planeHeight hS) diagPlusNormal Sp (ofs c) ×ₗ
    Fin 2))]

/-- **SAME-SLAB for the second fold with the base point and the step given up to equality**
(`dualSlabOp_diagTorus_diagPlus_sameSlab`, [LP1] L4297–4299 at L4505–4515): the slab operator of
a slab of `D'(a, n, n)` at `x = x₀ + k e₊` of step `v = v₀` is the slab operator at `x₀` of
`D(a, b', n)` of step `v₀`, for every slab datum. -/
theorem dualSlabOp_diagTorus_diagPlus_sameSlab_of_eq {a b' n : ℕ}
    (h₁ : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (h₂ : S ≤ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ))
    (ea ec : ℤ) {x x₀ : PlaneCylinder S} {k : ℤ}
    (hx : x = x₀ + k • planeCylinderHom S diagPlusNormal) (c c' : O) {H : ℤ}
    {v v₀ : PlaneCylinder S} (hv : v = v₀) (hH : H = planeHeight hS v + ofs c')
    (hH₀ : H = planeHeight hS v₀ + ofs c') (hgap : ofs c < H)
    [Fintype (chainBlockSite (planeHeight hS) diagPlusNormal Sp (ofs c) H)]
    (β : chainMode (planeHeight hS) diagPlusNormal Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode (planeHeight hS) diagPlusNormal Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode (planeHeight hS) diagPlusNormal Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode (planeHeight hS) diagPlusNormal Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal Sp (ofs c) H ×ₗ Fin 2 →
        ℂ)) :
    dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v hH
        hgap (readLinkField (planeProj h₁) x (diagTorusBackground a n n ea 0 ec)) β α P θ G =
      dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v₀
        hH₀ hgap (readLinkField (planeProj h₂) x₀ (diagTorusBackground a b' n ea 0 ec)) β α P θ
        G := by
  subst hx hv
  exact dualSlabOp_diagTorus_diagPlus_sameSlab hS hfin r γ w ρ M ofs h₁ h₂ ea ec x₀ k c c' v hH
    hgap β α P θ G

/-- `dualSlabOp_diagTorus_diagPlus_sameSlab_of_eq` for the Schatten norms, with the closing parity
on the slab of `D'(a, n, n)` (`schattenNorm_dualSlabOp_fockParity`): the last slab of the chain
of `D'(a, n, n)` and the slab of `D(a, b', n)` with the matrix `1` have the same Schatten norms. -/
theorem schattenNorm_dualSlabOp_diagTorus_diagPlus_sameSlab_fockParity_of_eq {a b' n : ℕ}
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode (planeHeight hS) diagPlusNormal Sp
      (ofs c) ×ₗ Fin 2))]
    (h₁ : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (h₂ : S ≤ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ))
    (ea ec : ℤ) {x x₀ : PlaneCylinder S} {k : ℤ}
    (hx : x = x₀ + k • planeCylinderHom S diagPlusNormal) (c c' : O) {H : ℤ}
    {v v₀ : PlaneCylinder S} (hv : v = v₀) (hH : H = planeHeight hS v + ofs c')
    (hH₀ : H = planeHeight hS v₀ + ofs c') (hgap : ofs c < H)
    [Fintype (chainBlockSite (planeHeight hS) diagPlusNormal Sp (ofs c) H)]
    (β : chainMode (planeHeight hS) diagPlusNormal Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode (planeHeight hS) diagPlusNormal Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal Sp (ofs c) H ×ₗ Fin 2 →
        ℂ)) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v hH
        hgap (readLinkField (planeProj h₁) x (diagTorusBackground a n n ea 0 ec)) β α fockParity
        θ G).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v₀
        hH₀ hgap (readLinkField (planeProj h₂) x₀ (diagTorusBackground a b' n ea 0 ec)) β α 1 θ
        G).schattenNorm e := by
  rw [schattenNorm_dualSlabOp_fockParity (planeCylinderHom S) hfin r γ w ρ M ofs c c' v hH hgap
    (readLinkField (planeProj h₁) x (diagTorusBackground a n n ea 0 ec)) β α θ G e]
  exact congrArg (fun T ↦ ContinuousLinearMap.schattenNorm T e)
    (dualSlabOp_diagTorus_diagPlus_sameSlab_of_eq hS hfin r γ w ρ M ofs h₁ h₂ ea ec hx c c' hv hH
      hH₀ hgap β α 1 θ G)

end OfEq

section FoldTwo

/-- **The second fold, operator form** ([LP1] `prop:fold-any-side`, second fold L4505–4515:
`lem:one-step` L4375–4410 on `D'(a, n, n)` along `ℓ₊` with the cuts of L4402; HOLDER-DUAL and
SAME-SLAB L4297–4299): for every side `n = (2K + 1) j + j'` (`j, j' > 1`), all sides `a`, `b`,
`b'` with the cross-section `S = ⟨a e₋, n e₃⟩` of `D'(a, n, n)` along `ℓ₊` in `D(a, b, n)` and
`D(a, b', n)`, `w ≥ 0`, `|ρ| ≤ 1`, and bounded measurable photon insertions `Y l` of the `2K + 2`
slabs of the one-step chain of `D'(a, n, n)` from `e₁` (steps `j m₊`, the exceptional closing
step `j' m₊`; the observable `G` is their product), `|Z_{D'(a,n,n)}[G]|^{2(K+1)}` is at most the
product of the `2(K+1)`-th powers of the Schatten norms of the slab operators of `D(a, b, n)`
(step `j m₊`) for the `2K + 1` regular slabs and of `D(a, b', n)` (step `j' m₊`) for the
exceptional one, read at `e₁` (`abs_integral_photonFermionWeight_pow_le_prod_schattenNorm`,
`dualSlabOp_diagTorus_diagPlus_sameSlab_of_eq`, `schattenNorm_dualSlabOp_fockParity`). -/
theorem abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_fold {a n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))] {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H)]
    [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
    (b b' : ℕ) (hSD : S ≤ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))
    (hSD' : S ≤ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ)) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {K : ℕ} {j j' : ℤ} (hj : 1 < j) (hj' : 1 < j') (hn : (n : ℤ) = (2 * K + 1) * j + j')
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ i : Fin (2 * K + 1),
      H i.castSucc = planeHeight hS (j • planeCylinderHom S diagPlusNormal) + diagOfs ())
    (hg₀ : ∀ i : Fin (2 * K + 1), diagOfs () < H i.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) =
      planeHeight hS (j' • planeCylinderHom S diagPlusNormal) + diagOfs ())
    (hg₁ : diagOfs () < H (Fin.last (2 * K + 1)))
    {Y : (l : Fin (2 * K + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 (diagOfs ()) (H l) → ℝ} (hYm : ∀ l, Measurable (Y l)) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ l D, |Y l D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l, Y l (readSlab (planeProj (le_of_isSection hSec))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          (oneStepChain (planeCylinderHom S (Pi.single 0 1))
            (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
              l.castSucc) (diagOfs ()) (H l) x)) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
            G (fieldStrength _ r 1 c)| ^ (2 * (K + 1)) ≤
      (∏ i : Fin (2 * K + 1), (dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S)
          hfin r (normalGamma diagPlusNormal) w ρ M diagOfs () ()
          (j • planeCylinderHom S diagPlusNormal) (hH₀ i) (hg₀ i)
          (readLinkField (planeProj hSD) (planeCylinderHom S (Pi.single 0 1))
            (diagTorusBackground a b n 1 0 1))
          (planeSign hS w ρ M diagOfs ()) (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ (Y i.castSucc D : ℂ))).schattenNorm
            (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1))) *
        (dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r
          (normalGamma diagPlusNormal) w ρ M diagOfs () ()
          (j' • planeCylinderHom S diagPlusNormal) hH₁ hg₁
          (readLinkField (planeProj hSD') (planeCylinderHom S (Pi.single 0 1))
            (diagTorusBackground a b' n 1 0 1))
          (planeSign hS w ρ M diagOfs ()) (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ (Y (Fin.last (2 * K + 1)) D : ℂ))).schattenNorm
            (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1)) := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    diagOfs (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
      (diagOfs c) ×ₗ Fin 2))
  have hj2 := planeHeight_zsmul_diagPlusNormal hS j
  have hgv : planeCylinderHom S ![(n : ℤ), n, 0] = (n : ℤ) • planeCylinderHom S diagPlusNormal := by
    rw [← map_zsmul]
    congr 1
    funext i
    fin_cases i <;> simp [diagPlusNormal]
  have hgn : planeHeight hS (planeCylinderHom S ![(n : ℤ), n, 0]) = 2 * n := by
    rw [hgv]
    exact planeHeight_zsmul_diagPlusNormal hS n
  have hcl := closing_diagTorus_diagPlus (a : ℤ) (n : ℤ) (n : ℤ)
  have hsec := planeProj_chain_of_closing hSec hcl.1 hcl.2
    (oneStepChain_last_sub (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K)
  have hs : ∀ l : Fin (2 * K + 2), oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
        l.castSucc = planeCylinderHom S (Pi.single 0 1) +
          (((l : ℕ) : ℤ) * j) • planeCylinderHom S diagPlusNormal := fun l ↦ by
    rw [oneStepChain_castSucc, ← natCast_zsmul, smul_smul]
  have hvreg : ∀ i : Fin (2 * K + 1), oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
        i.castSucc.succ - oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
        i.castSucc.castSucc = j • planeCylinderHom S diagPlusNormal := fun i ↦
    oneStepChain_sub_of_ne _ _ _ K (Fin.castSucc_lt_last i).ne
  have hvexc : oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
        (Fin.last (2 * K + 1)).succ - oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
        (Fin.last (2 * K + 1)).castSucc = j' • planeCylinderHom S diagPlusNormal := by
    rw [oneStepChain_sub_last, hgv, ← natCast_zsmul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    linarith
  have hHall : ∀ l : Fin (2 * K + 2), H l = planeHeight hS
      (oneStepChain (planeCylinderHom S (Pi.single 0 1)) (j • planeCylinderHom S diagPlusNormal)
        (planeCylinderHom S ![(n : ℤ), n, 0]) K l.succ -
      oneStepChain (planeCylinderHom S (Pi.single 0 1)) (j • planeCylinderHom S diagPlusNormal)
        (planeCylinderHom S ![(n : ℤ), n, 0]) K l.castSucc) + diagOfs () := by
    intro l
    induction l using Fin.lastCases with
    | last => rw [hH₁, hvexc]
    | cast i => rw [hH₀ i, hvreg i]
  have hHg : ∀ l : Fin (2 * K + 2), diagOfs () < H l := by
    intro l
    induction l using Fin.lastCases with
    | last => exact hg₁
    | cast i => exact hg₀ i
  have hgap : ∀ l : Fin (2 * K + 2),
      planeHeight hS (oneStepChain (planeCylinderHom S (Pi.single 0 1))
        (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
          l.castSucc) + diagOfs () + 2 <
      planeHeight hS (oneStepChain (planeCylinderHom S (Pi.single 0 1))
        (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
          l.succ) + diagOfs () := fun l ↦ by
    have h1 := oneStepChain_gap (planeHeight hS) (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
      (diagOfs ()) 1 (by rw [hj2]; omega) (by rw [hgn, hj2]; linarith) l
    linarith
  have key := abs_integral_photonFermionWeight_pow_le_prod_schattenNorm (planeCylinderHom S)
    (planeProj (le_of_isSection hSec)) hfin r (K := K)
    (s := oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K)
    diagOfs (q := fun _ ↦ ()) (normalFrame diagPlusNormal) w ρ M
    (diagTorusBackground a n n 1 0 1) (planeRoot hS w ρ M diagOfs) (planeSign hS w ρ M diagOfs) hr
    diagPlusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagPlusNormal_dvd_two) (surjective_planeProj _) hsec.1
    hsec.2 rfl hgap (fun l ↦ slabCross_diagPlus hS w ρ M hw hρ _ _ _)
    (fun μ ↦ isHermitian_conj isHermitian_pauli _ μ) (fun _ ↦ 1 / 4)
    (fun l ↦ oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K l.succ -
      oneStepChain (planeCylinderHom S (Pi.single 0 1)) (j • planeCylinderHom S diagPlusNormal)
        (planeCylinderHom S ![(n : ℤ), n, 0]) K l.castSucc) H (fun _ ↦ rfl) hHall hHg
    (fun l ↦ readLinkField (planeProj (le_of_isSection hSec))
      (oneStepChain (planeCylinderHom S (Pi.single 0 1)) (j • planeCylinderHom S diagPlusNormal)
        (planeCylinderHom S ![(n : ℤ), n, 0]) K l.castSucc) (diagTorusBackground a n n 1 0 1))
    (fun _ _ _ ↦ rfl) (Y := Y) hYm (by norm_num : (0 : ℝ) < 1 / 4) hC
    (fun l D ↦ (mul_le_mul_of_nonneg_right (hYb l D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num)
        (fun _ ↦ by norm_num) D) hC)) (G := G) hYG B
  have hint : (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ)
      (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
        (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
          G (fieldStrength _ r 1 c)) =
      ∫ c : Configuration (fun μ ↦ ((planeProj (le_of_isSection hSec)).comp
        (planeCylinderHom S)) (Pi.single μ 1)) r 1, photonFermionWeight
          ((planeProj (le_of_isSection hSec)).comp (planeCylinderHom S))
          (normalFrame diagPlusNormal) w ρ M (diagTorusBackground a n n 1 0 1) c *
            G (fieldStrength _ r 1 c) :=
    integral_congr_ae (ae_of_all _ fun c ↦ congrArg (· * G (fieldStrength _ r 1 c))
      (photonFermionWeight_normalFrame diagPlusNormal _ w ρ M _ c).symm)
  rw [hint]
  refine key.trans_eq ((Fin.prod_univ_castSucc _).trans (congrArg₂ (· * ·) ?_ ?_))
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ite_eq_right (Fin.castSucc_lt_last i).ne]
    exact congrArg (fun T ↦ ContinuousLinearMap.schattenNorm T (2 * ((K + 1 : ℕ) : ℝ)) ^
      (2 * (K + 1))) (dualSlabOp_diagTorus_diagPlus_sameSlab_of_eq hS hfin r
        (normalGamma diagPlusNormal) w ρ M diagOfs (le_of_isSection hSec) hSD 1 1 (hs i.castSucc)
        () () (hvreg i) (hHall i.castSucc) (hH₀ i) (hHg i.castSucc)
        (planeSign hS w ρ M diagOfs ()) (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4)
        (fun D ↦ algebraMap ℂ _ (Y i.castSucc D : ℂ)))
  · rw [ite_eq_left rfl]
    exact congrArg (· ^ (2 * (K + 1)))
      (schattenNorm_dualSlabOp_diagTorus_diagPlus_sameSlab_fockParity_of_eq hS hfin r
        (normalGamma diagPlusNormal) w ρ M diagOfs (le_of_isSection hSec) hSD' 1 1
        (hs (Fin.last (2 * K + 1))) () () hvexc (hHall (Fin.last (2 * K + 1))) hH₁
        (hHg (Fin.last (2 * K + 1))) (planeSign hS w ρ M diagOfs ())
        (planeRoot hS w ρ M diagOfs ()) (fun _ ↦ 1 / 4)
        (fun D ↦ algebraMap ℂ _ (Y (Fin.last (2 * K + 1)) D : ℂ)) _)

/-- **The second fold, as printed in power form** ([LP1] `prop:fold-any-side`, second fold
L4505–4515: eq:sides-step L4386–4393 of `lem:one-step` on `D'(m/2, n, n)` along `ℓ₊`, raised to
the power `2k₂`, `k₂ = K + 1`): under the hypotheses of
`abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_fold` with `b = (2K + 2) j` (`= m` at
`2j = h`), `b' = (2K + 2) j'` (`= k₂(h + 2s)` at `2j' = h + 2s`), the exceptional slab without
insertion (`Y_exc = 1`) and the fold observables `G' i` of the regular insertions on `D(a, b, n)`
(`hYG'`, the array `𝔑₂^{i,2k₂}`: `Y` on the even slabs, `Y ∘ μ` on the odd ones, L4366–4373):
`|Z_{D'(a,n,n)}[G]|^{2k₂} ≤ ∏ᵢ Z_{D(a,b,n)}[G' i] · Z_{D(a,b',n)}[1]` (eq:sides-slab-norm
`integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm`,
`integral_photonFermionWeight_diagTorus_diagPlus_eq_schattenNorm`). Every factor on the right is
`≥ 0`, so this is eq:sides-step after the `2k₂`-th root. -/
theorem abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_prod_fold {a n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))] {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    (b b' : ℕ) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ))]
    (hSD : S ≤ diagTorus (a : ℤ) (b : ℤ) (n : ℤ)) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {K : ℕ} {j j' : ℤ} (hj : 1 < j) (hj' : 1 < j') (hn : (n : ℤ) = (2 * K + 1) * j + j')
    (hb : (b : ℤ) = (2 * K + 2) * j) (hb' : (b' : ℤ) = (2 * K + 2) * j')
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ i : Fin (2 * K + 1),
      H i.castSucc = planeHeight hS (j • planeCylinderHom S diagPlusNormal) + diagOfs ())
    (hg₀ : ∀ i : Fin (2 * K + 1), diagOfs () < H i.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) =
      planeHeight hS (j' • planeCylinderHom S diagPlusNormal) + diagOfs ())
    (hg₁ : diagOfs () < H (Fin.last (2 * K + 1)))
    (hoH : ∀ i : Fin (2 * K + 1), diagOfs () + H i.castSucc = 2 * j)
    (hHo : ∀ i : Fin (2 * K + 1), H i.castSucc + diagOfs () = 2 * j)
    {Y : (l : Fin (2 * K + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 (diagOfs ()) (H l) → ℝ} (hYm : ∀ l, Measurable (Y l)) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ l D, |Y l D| ≤ C) (hY1 : ∀ D, Y (Fin.last (2 * K + 1)) D = 1)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l, Y l (readSlab (planeProj (le_of_isSection hSec))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          (oneStepChain (planeCylinderHom S (Pi.single 0 1))
            (j • planeCylinderHom S diagPlusNormal) (planeCylinderHom S ![(n : ℤ), n, 0]) K
              l.castSucc) (diagOfs ()) (H l) x))
    {G' : Fin (2 * K + 1) →
      (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG' : ∀ i x, G' i (torusField r (fun i ↦ ((planeProj hSD).comp (planeCylinderHom S))
      (Pi.single i 1)) x) =
        ∏ l : Fin (2 * K + 2), slabFoldIns (slabMirrorVar
          (planeSlabRefl diagPlusNormal_dvd_two hS j) r
            (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (hoH i) (hHo i)) id
          (Y i.castSucc) l (readSlab (planeProj hSD) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 (planeCylinderHom S (Pi.single 0 1) +
              (l : ℕ) • (j • planeCylinderHom S diagPlusNormal)) (diagOfs ()) (H i.castSucc) x)) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
            G (fieldStrength _ r 1 c)| ^ (2 * (K + 1)) ≤
      (∏ i : Fin (2 * K + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground a b n 1 1 1) c * G' i (fieldStrength _ r 1 c)) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b' : ℤ) (n : ℤ)))
          (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            (b' : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a b' n 1 1 1) c := by
  classical
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have : Countable (PlaneCylinder S) := Quotient.countable
  let _ : Encodable ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (k : ℤ) : Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagPlusNormal_dvd_two hfin k
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o
      H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) diagPlusNormal_dvd_two hfin o H
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)) := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hSecB : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (n : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0 :=
    fun v ↦ (hSec v).trans (mem_planeSection.symm.trans
      (isSection_diagTorus_diagPlus_anySide (a : ℤ) (b : ℤ) (n : ℤ) (n : ℤ) v))
  have hSecB' : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0 :=
    fun v ↦ (hSec v).trans (mem_planeSection.symm.trans
      (isSection_diagTorus_diagPlus_anySide (a : ℤ) (b' : ℤ) (n : ℤ) (n : ℤ) v))
  have hx₀ : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 := by
    rw [planeHeight_single_diagPlus]
    rfl
  have hop := abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_fold hSec hS hfin b b' hSD
    (le_of_isSection hSecB') r w ρ M hj hj' hn hr hw hρ H hH₀ hg₀ hH₁ hg₁ hYm hC hYb hYG
  refine hop.trans_eq (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) ?_)
  · exact (integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm hSecB hS hfin r w
      ρ M hj hb (planeCylinderHom S (Pi.single 0 1)) rfl (hH₀ i) (hg₀ i) 1 1 hr hw hρ hx₀ (hoH i)
      (hHo i) (hYm i.castSucc) hC (hYb i.castSucc) (hYG' i)).symm
  · simp only [hY1]
    exact (integral_photonFermionWeight_diagTorus_diagPlus_eq_schattenNorm hSecB' hS hfin r w ρ M
      hj' hb' (planeCylinderHom S (Pi.single 0 1)) rfl hH₁ hg₁ 1 1 hr hw hρ hx₀).symm

end FoldTwo

/-! ### The instance at the printed scale and an odd side -/

section Witness

/-- **The second fold at the printed scale `h = 18`, `m = 72`, at the odd side `n = 73`**
(`K = 3`, `j = 9`, `j' = 10`: seven regular slabs of height `18` along `ℓ₊` and the exceptional
slab of height `20 = h + 2s`; the replacement tori `D(36, 72, 73) = D(m/2, m, n)` and
`D(36, 80, 73) = D(m/2, k₂(h + 2s), n)`), the instance of
`abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_prod_fold` with empty insertions:
`Z_{D'(36,73,73)}[1]^8 ≤ Z_{D(36,72,73)}[1]^7 · Z_{D(36,80,73)}[1]`. -/
theorem abs_integral_photonFermionWeight_diagTorus_seventyThree_diagPlus_pow_le_prod_fold
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ)
        ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli w ρ M
            (diagTorusBackground 36 73 73 1 0 1) c * 1| ^ (2 * (3 + 1)) ≤
      (∏ _i : Fin (2 * 3 + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
            ((73 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 72 73 1 1 1) c * 1) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli
            w ρ M (diagTorusBackground 36 80 73 1 1 1) c := by
  have hSec : ∀ v, v ∈ planeSection (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))
      diagPlusNormal ↔ v ∈ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ∧
        diagPlusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagPlusNormal_dvd_two hSec
  have h9 := planeHeight_zsmul_diagPlusNormal hS 9
  have h10 := planeHeight_zsmul_diagPlusNormal hS 10
  have hreg : ∀ i : Fin (2 * 3 + 1),
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc = 18 := by
    intro i
    have := i.isLt
    dsimp only
    rw [Fin.val_castSucc, ite_eq_right (show (i : ℕ) ≠ 7 by omega)]
  have hH₀ : ∀ i : Fin (2 * 3 + 1),
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc =
        planeHeight hS ((9 : ℤ) • planeCylinderHom _ diagPlusNormal) + diagOfs () := fun i ↦ by
    rw [hreg i, h9]
    rfl
  have hg₀ : ∀ i : Fin (2 * 3 + 1), diagOfs () <
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc := fun i ↦ by
    rw [hreg i]
    decide
  have hoH : ∀ i : Fin (2 * 3 + 1), diagOfs () +
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc = 2 * 9 :=
    fun i ↦ by
      rw [hreg i]
      rfl
  have hHo : ∀ i : Fin (2 * 3 + 1),
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc + diagOfs () =
        2 * 9 := fun i ↦ by
    rw [hreg i]
    rfl
  have hH₁ : (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18)
      (Fin.last (2 * 3 + 1)) =
        planeHeight hS ((10 : ℤ) • planeCylinderHom _ diagPlusNormal) + diagOfs () := by
    rw [h10]
    rfl
  exact abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_prod_fold hSec hS hfin 72 80
    (fun v hv ↦ ((isSection_diagTorus_diagPlus_anySide ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
      ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ) v).1 hv).1) r w ρ M (K := 3) (j := 9) (j' := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr hw hρ
    (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) hH₀ hg₀ hH₁ (by decide) hoH
    hHo (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) zero_le_one (fun _ _ ↦ by simp)
    (fun _ ↦ rfl) (G := fun _ ↦ 1) (fun _ ↦ Finset.prod_const_one.symm) (G' := fun _ _ ↦ 1)
    (fun _ _ ↦ (Finset.prod_eq_one fun l _ ↦ by unfold slabFoldIns; split_ifs <;> rfl).symm)

end Witness

end AbelianGauge
