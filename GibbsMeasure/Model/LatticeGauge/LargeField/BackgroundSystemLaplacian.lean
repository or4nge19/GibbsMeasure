/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystemGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCutoff
public import GibbsMeasure.Model.LatticeGauge.DomainSequence

/-!
# The Dirichlet Laplacian is `Dᵀ D` on the kernel of the scalar mean

`YM3/YM3_main.tex` @5d883a6 (YM3), the boundary term of the region Laplacian (L27830–27834,
`(Δ° - Dᵀ D) f(x) = ξ⁻² (6 - n(x)) f(x)`) at the constrained background system
`backgroundSystem L N K Ω P` of a domain sequence: on the scalar fields with `Q′ λ = 0`,
`Dᵀ D λ = Δ° λ`. This is the hypothesis `hlap` of the gauge clause of CMP 102b (45)
(`BackgroundSystem.meanComplement_comp_gradientTranspose_comp_physicalLift`) for this system; the
print's scalar operator is `D* D` (CMP 99b (3.114)–(3.115)), YM3's is the Dirichlet `Δ°` with its
full diagonal.

Said first: the separation `ϱ` of the domain sequence is asked to be at least `1` (the print's
`ϱ = R M₁` is large); the other two hypotheses of the gauge clause (`hQ`, `hπ`) are not shown
here for this system.

* `innerNeighbourCount_eq_of_layer_ne_zero`: a site of `Ω 0` of positive layer has all its `2 d`
  neighbours in `Ω 0` (the separation at `j = 0`);
* `apply_eq_zero_of_orderedScalarMean_eq_zero`: a scalar field with `Q′ λ = 0` vanishes at the
  sites of layer `0` (the tops of the bare level, blocks of one site, transport `1`);
* `backgroundSystem_gradientTranspose_gradient_eq_laplacian`: `Dᵀ D λ = Δ° λ` if `Q′ λ = 0`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}

omit [Fintype n] [DecidableEq n] in
/-- **A site of positive layer is an inner site of `Ω 0`** (CMP 99 (1985), 75, (1.4)): for a domain
sequence with separation `ϱ ≥ 1`, a site of `Ω 0` whose layer is not `0` lies in `Ω 1`, so its
`2 d` neighbours `x ± e_μ` lie in `Ω 0` (a site outside `Ω 0` is farther than `ϱ` from `Ω 1`). -/
theorem innerNeighbourCount_eq_of_layer_ne_zero [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 ≤ ϱ)
    {x : BareSite ι L N K} (hx : x ∈ Ω 0) (hl : Multiscale.layer K Ω x ≠ 0) :
    innerNeighbourCount (Pi.single · 1) (↑(Ω 0) : Set (BareSite ι L N K)) x =
      2 * Fintype.card ι := by
  have hle := Multiscale.layer_le K Ω x
  have hK : 0 < K := by omega
  have hx1 : x ∈ Ω 1 := (hΩ.mem_iff_le_layer (by omega) hx).2 (by omega)
  have hplus (μ : ι) : x + Pi.single μ 1 ∈ Ω 0 := by
    by_contra hy
    have h := hΩ.separated 0 hK _ hy x hx1
    have h1 := Multiscale.dist_add_single_le_one x μ
    rw [SimpleGraph.dist_comm] at h1
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_one] at h2
    simp only [pow_zero, mul_one] at h
    linarith
  have hminus (μ : ι) : x - Pi.single μ 1 ∈ Ω 0 := by
    by_contra hy
    have h := hΩ.separated 0 hK _ hy x hx1
    have h1 := Multiscale.dist_add_single_le_one (x - Pi.single μ 1) μ
    rw [sub_add_cancel] at h1
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_one] at h2
    simp only [pow_zero, mul_one] at h
    linarith
  simp only [innerNeighbourCount, Finset.mem_coe, hplus, hminus, Finset.filter_true,
    Finset.card_univ]
  omega

/-- **A scalar field of the kernel of `Q′` vanishes at the sites of layer `0`** (YM3 L19290–19292
with eq:flat-complex-scalar-transport): such a site `x` is the top `(K, x)` of the bare level, whose
block is `{x}`, with the weight `L^{-d·0} = 1` and the transport over `0` steps `1`, so that
`(Q′ λ)(K, x) = λ(x)`. -/
theorem apply_eq_zero_of_orderedScalarMean_eq_zero [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (BareSite ι L N K)} {U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {lam : ↥(Ω 0) → tracelessSubmodule n} (h : orderedScalarMean L N K Ω U lam = 0)
    (x : ↥(Ω 0)) (hx : Multiscale.layer K Ω x.1 = 0) : lam x = 0 := by
  have hmem : towerIndex L N K K x.1 ∈ levelSites L N K Ω ((Fin.last K : Fin (K + 1)) : ℕ) :=
    Finset.mem_image.2 ⟨x.1, Finset.mem_filter.2 ⟨x.2, by simp [hx]⟩, rfl⟩
  have hT : ∀ (m : ℕ) (_ : m = 0) (e : towerSize L N K = towerSize L N (K + m))
      (V : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (z : BareSite ι L N K),
      scalarTransport (n := n) L N K m
        (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) e) V)
        (cast (congrArg (fun s : ℕ ↦ ι → ZMod s) e) z) = 1 := by
    rintro m rfl e V z
    rfl
  have hc (X : tracelessSubmodule n) : tracelessConj n (1 : Matrix n n ℂ) X = X :=
    Subtype.ext (by rw [coe_tracelessConj_apply, Ring.inverse_one, Matrix.mul_one, Matrix.one_mul])
  have e2 : tracelessConj n (scalarTransport L N K (K - K)
      (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
        (towerSize_eq_add_sub L N K le_rfl)) U)
      (cast (congrArg (fun s : ℕ ↦ ι → ZMod s) (towerSize_eq_add_sub L N K le_rfl)) x.1))
      (lam x) = lam x :=
    (congrArg (fun T ↦ tracelessConj n T (lam x)) (hT (K - K) (Nat.sub_self K)
      (towerSize_eq_add_sub L N K le_rfl) U x.1)).trans (hc _)
  have e1 : orderedScalarMean L N K Ω U lam ⟨Fin.last K, ⟨_, hmem⟩⟩ = lam x := by
    rw [orderedScalarMean_apply]
    change ((((L : ℝ) ^ (Fintype.card ι * (K - K)))⁻¹ : ℝ) : ℂ) •
      ∑ x' ∈ univ.filter (fun x' : ↥(Ω 0) ↦ towerIndex L N K K x'.1 = towerIndex L N K K x.1),
        tracelessConj n (scalarTransport L N K (K - K)
          (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
            (towerSize_eq_add_sub L N K le_rfl)) U)
          (cast (congrArg (fun s : ℕ ↦ ι → ZMod s) (towerSize_eq_add_sub L N K le_rfl)) x'.1))
          (lam x') = lam x
    rw [Finset.sum_eq_single_of_mem
      (s := univ.filter fun x' : ↥(Ω 0) ↦ towerIndex L N K K x'.1 = towerIndex L N K K x.1) x
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      fun b hb hbx ↦ (hbx (Subtype.ext (by simpa using (Finset.mem_filter.1 hb).2))).elim,
      e2, Nat.sub_self, mul_zero, pow_zero, inv_one, Complex.ofReal_one, one_smul]
  rw [h] at e1
  exact e1.symm

/-- Said first: the separation of the domain sequence is asked to be at least `1`.

**`Dᵀ D = Δ°` on the kernel of the scalar mean** (YM3 L27830–27834, L19269–19275, L19290–19292):
for the constrained background system `backgroundSystem L N K Ω P` of a domain sequence with
separation `ϱ ≥ 1`, every scalar field `λ` with `Q′ λ = 0` has `Dᵀ D λ = Δ° λ`, the transpose for
the site and bond pairings of weight `ξ^d`: `(Δ° - Dᵀ D) λ(x) = ξ⁻² (2 d - n(x)) λ(x)`
(`regionLaplacian_sub_regionDivergence_regionGradient`), `n(x) = 2 d` at a site of positive layer
and `λ(x) = 0` at a site of layer `0`. It is the hypothesis `hlap` of the gauge clause of
CMP 102b (45) at this system. -/
theorem backgroundSystem_gradientTranspose_gradient_eq_laplacian [NeZero L] [NeZero N] {M : ℕ}
    {ϱ : ℝ} {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 ≤ ϱ)
    (P : Pair ι n (BareSite ι L N K)) {χ : ↥(Ω 0) → tracelessSubmodule n}
    (hχ : (backgroundSystem L N K Ω P).scalarMean χ = 0) :
    (backgroundSystem L N K Ω P).gradientTranspose ((backgroundSystem L N K Ω P).gradient χ) =
      (backgroundSystem L N K Ω P).laplacian χ := by
  have hw : levelSpacing L K ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K).ne'
  have hext : (fun l ↦ (innerExtend n (Pi.single · 1) (Ω 0)
      (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1 χ) l : Matrix n n ℂ)) =
      regionGradient (Pi.single · 1) (↑(Ω 0) : Set (BareSite ι L N K)) (levelSpacing L K) P.1
        (fun z ↦ if h : z ∈ Ω 0 then (χ ⟨z, h⟩ : Matrix n n ℂ) else 0) := by
    funext l
    by_cases hl : l ∈ innerBonds (Pi.single · 1) (Ω 0)
    · have h1 : innerExtend n (Pi.single · 1) (Ω 0)
          (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1 χ) l =
          regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1 χ ⟨l, hl⟩ := by
        simp [innerExtend, hl]
      rw [h1]
      exact coe_regionGradientOp_apply _ _ _ _ _ ⟨l, hl⟩
    · have hl' : ¬ IsInnerLink (Pi.single · 1) (↑(Ω 0) : Set (BareSite ι L N K)) l :=
        fun h ↦ hl ((mem_innerBonds _).2 h)
      rw [regionGradient, ite_eq_right hl']
      simp [innerExtend, hl]
  funext x
  apply Subtype.ext
  change (pairingTranspose (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
      (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
      (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1)
      (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1 χ) x : Matrix n n ℂ) =
    (regionLaplacianOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1 χ x : Matrix n n ℂ)
  rw [coe_pairingTranspose_regionGradientOp_apply _ _ _ _ hw, coe_regionLaplacianOp_apply, hext]
  have key := regionLaplacian_sub_regionDivergence_regionGradient (Pi.single · 1)
    (↑(Ω 0) : Set (BareSite ι L N K)) (levelSpacing L K) P.1
    (fun z ↦ if h : z ∈ Ω 0 then (χ ⟨z, h⟩ : Matrix n n ℂ) else 0) x.1
  rw [ite_eq_left (Finset.mem_coe.2 x.2)] at key
  refine (sub_eq_zero.1 (key.trans ?_)).symm
  by_cases hl : Multiscale.layer K Ω x.1 = 0
  · have h0 : χ x = 0 := apply_eq_zero_of_orderedScalarMean_eq_zero hχ x hl
    simp [h0]
  · rw [innerNeighbourCount_eq_of_layer_ne_zero hΩ hϱ x.2 hl, sub_self, smul_zero]

end LatticeGauge.LargeField
