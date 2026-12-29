/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMatrixCover
public import GibbsMeasure.Model.LatticeGauge.FlatTowerCoercive
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlochPeriodize
public import GibbsMeasure.Mathlib.Analysis.Matrix.SaddleChart

/-!
# The flat charge sector column: periodizations, saddle entries, torus inequalities

At the flat background `1` (flux `0`), let `X` be the charge sector block of the saddle matrix
`E Σ Eᴴ` of the Gaussian tower in the chart of the blocks of side `L^k` over the torus
`(ℤ/L^{K-k} N)^ι` of the multipliers
(`isMagneticCovariant_blockChart_fromBlocks_curvatureBackground`, `bijOn_blockChart_charge`) and
`C` its centred column, the kernel on `ℤ^ι` with the value
`X (u, ·) (0, ·)` at `v_a = (u a).valMinAbs`. This file owns the hypotheses of
`MagneticKernel.exists_reindex_symbT_eq_fromBlocks_of_periodize` for `C`:

* `isTorusInvariant_blockChart_one`: the flat block commutes with the translations;
* `periodize_mapDomain_valMinAbs_blockChart_one`: **for `N ∣ P` and `3 ≤ L^{K-k} N`, the
  periodization of `C` on the torus of side `L^{K-k} P` is the flat block over `(ℤ/P)^ι`**
  (`exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform` at `U = 1`);
* `mapDomain_valMinAbs_blockChart_one_saddle_entries`: for the split `Equiv.sumProdDistrib` of
  the fibre into fields and multipliers, the entries of `C` between two multipliers vanish and
  those from a field to a multiplier at `v` are minus the conjugates of those from the multiplier
  to the field at `-v` (`h22`, `h12`);
* `flatSectorBlock_torus_inequalities`: **the three torus inequalities** of the flat block, for
  `τ = re tr`, with constants independent of `N` and `K`: the corner on the fields is accretive,
  the augmented corner is coercive with `min(1, w) Λ^{-k}`, the constraint is bounded below with
  `(L^d)^{-k}` (the coercivity of the flat tower
  `div_pow_mul_dotProduct_self_le_dotProduct_towerSlice_one` and
  `dotProduct_self_le_pow_mul_transpose_towerConstraint_one`, read through the chart by
  `Matrix.mul_re_star_dotProduct_diagonal_le_saddle` and its companions).

* `exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks`: **the flat symbol of `C`
  is a saddle** for `τ = re tr`: at every momentum it is `[[A, Mᴴ], [-M, 0]]` with `A` accretive,
  `A + Mᴴ Z M` strictly accretive and `M Mᴴ` invertible, the hypothesis `hJ` of
  `MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` for the kernel
  `C` (`MagneticKernel.exists_reindex_symbT_eq_fromBlocks_of_periodize` with the items above);
* `exists_reindex_symbT_blockChart_one_eq_fromBlocks_fin_two`: its premises hold together on
  `Matrix (Fin 2) (Fin 2) ℂ` with `re tr`, `Matrix.hermitianBasis`, `L = 2`, `K = k = 1`, for every
  `N ≥ 3`, all charges and every momentum.

The jets of the sector column in the flux and its identification with the column at the flux `s`
(the family `h(s)` with `J.k₀ = C`) are in `SectorColumnFrame`
(`eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred`,
`exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L]

open scoped Matrix Matrix.Norms.L2Operator in
/-- **The flat charge sector block is torus invariant**: at the flat background `1` (flux `0`),
for a cyclic `τ`, a basis `b` orthonormal for `τ` and `k ≤ K`, the charge sector block of the
saddle matrix `E Σ Eᴴ` in the chart of the blocks commutes with the translations of the torus of
the level `K - k` (`isMagneticCovariant_blockChart_fromBlocks_curvatureBackground` at `s = 0`,
`curvatureBackground_zero`, `MagneticKernel.isMagneticCovariant_zero_iff`). -/
theorem isTorusInvariant_blockChart_one
    {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    (d : n → ℝ) (p₀ : n × n) {N K k : ℕ} [NeZero N] (hk : k ≤ K) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
      Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x α) (x β)) →
    X.IsTorusInvariant := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx X hX
  have hH : (Matrix.diagonal fun k ↦ ((d k : ℝ) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ by simp)
  obtain ⟨t₀, ht⟩ : ∃ t₀ : selfAdjoint (Matrix n n ℂ),
      (t₀ : Matrix n n ℂ) = Matrix.diagonal fun k ↦ ((d k : ℝ) : ℂ) := ⟨⟨_, hH⟩, rfl⟩
  have hql : IsLinkQuantizedAlong (towerSize L N K)
      ((0 : ℝ) • (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)) t₀ := fun v w ↦ by simp
  have hc := isMagneticCovariant_blockChart_fromBlocks_curvatureBackground hτ hb o ht hql 0 hk p₀
    Q (by rw [curvatureBackground_zero]; exact hQ) S (by rw [curvatureBackground_zero]; exact hS)
    R (by rw [curvatureBackground_zero]; exact hR) E₀ hE₀ E₁ hE₁ e _ rfl x hx
  have hz : (((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) •
      ((0 : ℝ) • (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ))).flip = 0 := by
    ext
    simp
  rw [hz] at hc
  have hc' := MagneticKernel.isMagneticCovariant_zero_iff.1 hc
  convert hc' using 1
  rw [hX]
  ext
  simp [MagneticKernel.phase]

open scoped Matrix Matrix.Norms.L2Operator in
/-- **The periodized flat sector column is the flat sector block of every multiple side**: at
the flat background `1` (flux `0`), for a cyclic `τ`, a basis `b` orthonormal for `τ`, `N ∣ P`,
`k ≤ K` and `3 ≤ L^{K-k} N`, the centred column `C` of the charge sector block `X₁` of the saddle
matrix `E Σ Eᴴ` over `(ℤ/N)^ι` in the chart of the blocks periodizes on the torus of side
`L^{K-k} P` to the charge sector block `X` over `(ℤ/P)^ι`: `periodize C = X`
(`exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform` at `U = 1`, flux `0`;
`isTorusInvariant_blockChart_one`; `Matrix.IsTorusInvariant.periodize_mapDomain_eq` at the
section `valMinAbs`). -/
theorem periodize_mapDomain_valMinAbs_blockChart_one
    {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    (d : n → ℝ) (p₀ : n × n) {N P K k : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) (hk : k ≤ K)
    (hN : 3 ≤ towerSize L N (K - k)) :
    ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))) k →
    ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
      S₁ᵀ * S₁) Q₁ᵀ (-Q₁) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ x₁, x₁ = (fun α : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₁, X₁ = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
      (Matrix.fromBlocks E₀ 0 0 E₁ * R₁.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x₁ α) (x₁ β)) →
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L P K)) ι → unitary (Matrix n n ℂ))) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L P K)) ι → unitary (Matrix n n ℂ)))
      (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (1 : LatticeLink (ι → ZMod (towerSize L P K)) ι → unitary (Matrix n n ℂ)) k 0 +
      Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L P (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L P (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L P (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L P (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L P (K - k)) ≃+* ZMod (towerSize L P (K - 0)),
    ∀ x, x = (fun α : (ι → ZMod (towerSize L P (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L P (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L P (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L P (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L P (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
      (Matrix.fromBlocks F₀ 0 0 F₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x α) (x β)) →
    MagneticKernel.periodize (towerSize L P (K - k))
      (Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₁ (u, i) (0, j))) = X := by
  intro Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ x₁ hx₁ X₁ hX₁ Q hQ S hS R hR F₀ hF₀ F₁ hF₁ e x hx X hX
  obtain ⟨r, hr, H⟩ :=
    exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform (L := L) (κ := κ) b hτ o
  have hq0 : MagneticKernel.IsTorusQuantized (towerSize L N K)
      (-((d p₀.1 - d p₀.2) • ((0 : ℝ) • (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ))).flip) := by
    intro v w
    simp [MagneticKernel.phase]
  have h2 := H d 0 0 p₀ h 1 (towerLoopsNear_one hr) hk hN hq0 Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁
    e₁ _ rfl x₁ hx₁ X₁ (by rw [hX₁]; ext; simp [MagneticKernel.phase]) Q hQ S hS R hR F₀ hF₀
    F₁ hF₁ e _ rfl x hx X (by rw [hX]; ext; simp [MagneticKernel.phase])
  rw [← h2]
  exact (isTorusInvariant_blockChart_one b hτ hb o d p₀ hk Q hQ S hS R hR F₀ hF₀ F₁ hF₁ e x hx X
    hX).periodize_mapDomain_eq fun u ↦ MagneticKernel.toTorus_valMinAbs u

open scoped Matrix Matrix.Norms.L2Operator in
/-- **The saddle entries of the flat centred sector column**: at the flat background `1`
(flux `0`), for a cyclic `τ`, a basis `b` orthonormal for `τ`, `k ≤ K` and `3 ≤ L^{K-k} N`, the
centred column `C` of the charge sector block of `E Σ Eᴴ` in the chart of the blocks, with the
fibre split into the fields and the multipliers (`Equiv.sumProdDistrib`), vanishes between two
multipliers, and its entry from a field to a multiplier at `v` is minus the conjugate of its entry
from that multiplier to that field at `-v`: the hypotheses `h22`, `h12` of
`MagneticKernel.exists_reindex_symbT_eq_fromBlocks_of_periodize`. The multiplier block of `Σ` is
`0` and its off-diagonal blocks are `Qᵀ`, `-Q`, real
(`Matrix.fromBlocks_mul_map_saddle_mul_conjTranspose_inr_inl`); the block is torus invariant
(`isTorusInvariant_blockChart_one`); off the unit box both entries vanish
(`abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero`), and on it `v` and `-v` are the centred
representatives of their classes (`3 ≤ L^{K-k} N`). -/
theorem mapDomain_valMinAbs_blockChart_one_saddle_entries
    {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    (d : n → ℝ) (p₀ : n × n) {N K k : ℕ} [NeZero N] (hk : k ≤ K) (hN : 3 ≤ towerSize L N (K - k)) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
      Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x α) (x β)) →
    ∀ C, C = (Finsupp.mapDomain
      (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X (u, i) (0, j))) →
    (∀ v i j, C v ((Equiv.sumProdDistrib _ _ _).symm (Sum.inr i))
      ((Equiv.sumProdDistrib _ _ _).symm (Sum.inr j)) = 0) ∧
    (∀ v i j, C v ((Equiv.sumProdDistrib _ _ _).symm (Sum.inl i))
      ((Equiv.sumProdDistrib _ _ _).symm (Sum.inr j)) =
        -star (C (-v) ((Equiv.sumProdDistrib _ _ _).symm (Sum.inr j))
          ((Equiv.sumProdDistrib _ _ _).symm (Sum.inl i)))) := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx X hX C hC
  have hT := isTorusInvariant_blockChart_one b hτ hb o d p₀ hk Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx
    X hX
  have hinj : Function.Injective
      (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs) := fun u u' hu ↦
    funext fun a ↦ ZMod.valMinAbs_inj.1 (congrFun hu a)
  have hcol : ∀ u, C (fun a ↦ (u a).valMinAbs) = Matrix.of fun i j ↦ X (u, i) (0, j) := by
    intro u
    rw [hC]
    exact (Finsupp.mapDomain_apply_of_injective hinj _ u).trans
      (by rw [Finsupp.coe_equivFunOnFinite_symm])
  have hval : ∀ w : ι → ℤ, (∀ a, |w a| ≤ 1) →
      (fun a ↦ (((w a : ℤ) : ZMod (towerSize L N (K - k)))).valMinAbs) = w := by
    intro w hw
    funext a
    have h1 := abs_le.1 (hw a)
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  have hbox := abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero b hτ
    (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) o hk d 0 0 p₀
    Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e _ rfl x hx X (by rw [hX]; ext; simp [MagneticKernel.phase])
  rw [← hC] at hbox
  have hcol' : ∀ w : ι → ℤ, (∀ a, |w a| ≤ 1) → C w =
      Matrix.of fun i j ↦ X (fun a ↦ ((w a : ℤ) : ZMod (towerSize L N (K - k))), i) (0, j) := by
    intro w hw
    conv_lhs => rw [← hval w hw]
    exact hcol _
  rw [hX, hR] at hT
  constructor
  · intro v i j
    by_cases hv : ∀ a, |v a| ≤ 1
    · rw [hcol' v hv, Matrix.of_apply, hX, Matrix.of_apply, hR,
        Matrix.fromBlocks_mul_map_fromBlocks_mul_conjTranspose]
      rcases i with ⟨μ, p⟩
      rcases j with ⟨μ', p'⟩
      simp [hx]
    · have h0 : C v = 0 := by
        by_contra h0
        exact hv (hbox v h0)
      rw [h0]
      rfl
  · intro v i j
    by_cases hv : ∀ a, |v a| ≤ 1
    · have hv' : ∀ a, |(-v) a| ≤ 1 := fun a ↦ by rw [Pi.neg_apply, abs_neg]; exact hv a
      rw [hcol' v hv, hcol' (-v) hv', Matrix.of_apply, Matrix.of_apply]
      have hs := hT (fun a ↦ (((-v) a : ℤ) : ZMod (towerSize L N (K - k)))) 0
        (fun a ↦ ((v a : ℤ) : ZMod (towerSize L N (K - k))))
        ((Equiv.sumProdDistrib _ _ _).symm (Sum.inr j))
        ((Equiv.sumProdDistrib _ _ _).symm (Sum.inl i))
      have hadd : (fun a ↦ (((-v) a : ℤ) : ZMod (towerSize L N (K - k)))) +
          (fun a ↦ ((v a : ℤ) : ZMod (towerSize L N (K - k)))) = 0 := by
        funext a
        simp
      rw [hadd, zero_add] at hs
      simp only [Matrix.of_apply] at hs
      rw [hX, Matrix.of_apply, Matrix.of_apply, hR, ← hs]
      rcases i with ⟨f, p⟩
      rcases j with ⟨μ, p'⟩
      simp only [hx, Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
        Sum.elim_inl, Sum.elim_inr]
      rw [Matrix.fromBlocks_mul_map_saddle_mul_conjTranspose_inr_inl, star_neg, star_star,
        neg_neg]
    · obtain ⟨a, ha⟩ := not_forall.1 hv
      have h0 : C v = 0 := by
        by_contra h0
        exact hv (hbox v h0)
      have h0' : C (-v) = 0 := by
        by_contra h0'
        have := hbox (-v) h0' a
        rw [Pi.neg_apply, abs_neg] at this
        exact ha this
      rw [h0, h0']
      simp

open scoped Matrix Matrix.Norms.L2Operator in
/-- **The three torus inequalities of the flat charge sector block**: at the flat
background `1` (flux `0`), for `τ = re tr`, a basis `b` orthonormal for `τ`, an ordering `o` of
the directions, `k ≤ K` and `w > 0`, the charge sector block `X` of the saddle matrix `E Σ Eᴴ` in
the chart of the blocks, with `P`, `P'` the projections on the fields `(r, μ)` and on the
multipliers `μ` of the fibre, satisfies `Re ⟨g, P X P g⟩ ≥ 0`,
`min(1, w) Λ^{-k} ⟨g, P g⟩ ≤ Re ⟨g, (P X P + w (P' X P)ᴴ (P' X P)) g⟩` and
`(L^d)^{-k} ⟨g, P' g⟩ ≤ Re ⟨g, (P X P')ᴴ (P X P') g⟩`, `Λ` the constant of
`div_pow_mul_dotProduct_self_le_dotProduct_towerSlice_one`, independent of `N` and `K`. The chart
is a bijection onto the indices of one charge (`bijOn_blockChart_charge`), `E Σ Eᴴ` vanishes
between different charges
(`fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero` at `s = 0`), `E` is
unitary (`of_entries_conjTranspose_mul_eq_one`); the real inequalities are the coercivity of the
flat tower (`div_pow_mul_dotProduct_self_le_dotProduct_towerSlice_one`), the lower bound of its
transposed constraint (`dotProduct_self_le_pow_mul_transpose_towerConstraint_one`) and the curl form
of the flat Hessian (`dotProduct_curl_kronecker_eq_dotProduct_towerHessianMatrix_one`), passed
through the chart by `Matrix.re_star_dotProduct_diagonal_mul_mul_diagonal_saddle_nonneg`,
`Matrix.mul_re_star_dotProduct_diagonal_le_saddle` and
`Matrix.mul_re_star_dotProduct_diagonal_le_saddle_constraint`. -/
theorem flatSectorBlock_torus_inequalities
    {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x, τ x = (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (d : n → ℝ) (p₀ : n × n) {N K k : ℕ} [NeZero N]
    (hk : k ≤ K) {w : ℝ} (hw : 0 < w) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
      Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x α) (x β)) →
    ∀ u, u = (fun α : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (Equiv.sumProdDistrib _ _ _ α.2)) →
    ∀ v, v = (fun α : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) (Equiv.sumProdDistrib _ _ _ α.2)) →
    (∀ g, 0 ≤ RCLike.re (star g ⬝ᵥ ((@Matrix.diagonal _ _ instDecidableEqProd _ u * X *
      @Matrix.diagonal _ _ instDecidableEqProd _ u) *ᵥ g))) ∧
    (∀ g, min 1 w / (1 + 2 * Abelian.axialCurlConstant L (Fintype.card ι) +
          4 * (L : ℝ) ^ Fintype.card ι +
          (1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
            4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
              (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) +
          4 * (L : ℝ) ^ 4) ^ k *
        RCLike.re (star g ⬝ᵥ (@Matrix.diagonal _ _ instDecidableEqProd _ u *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ ((@Matrix.diagonal _ _ instDecidableEqProd _ u * X *
        @Matrix.diagonal _ _ instDecidableEqProd _ u + (w : ℂ) •
        ((@Matrix.diagonal _ _ instDecidableEqProd _ v * X *
          @Matrix.diagonal _ _ instDecidableEqProd _ u)ᴴ *
          (@Matrix.diagonal _ _ instDecidableEqProd _ v * X *
            @Matrix.diagonal _ _ instDecidableEqProd _ u))) *ᵥ g))) ∧
    (∀ g, (((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ *
        RCLike.re (star g ⬝ᵥ (@Matrix.diagonal _ _ instDecidableEqProd _ v *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ (((@Matrix.diagonal _ _ instDecidableEqProd _ u * X *
        @Matrix.diagonal _ _ instDecidableEqProd _ v)ᴴ *
        (@Matrix.diagonal _ _ instDecidableEqProd _ u * X *
          @Matrix.diagonal _ _ instDecidableEqProd _ v)) *ᵥ g))) := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx X hX u hu v hv
  let _ : DecidableEq ((ι → ZMod (towerSize L N (K - k))) ×
      ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) :=
    instDecidableEqProd
  have hτc : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  have hbt : ∀ p q, (Matrix.trace ((b p : Matrix n n ℂ) * (b q : Matrix n n ℂ))).re =
      if p = q then 1 else 0 := fun p q ↦ by rw [← hτ]; exact hb p q
  obtain ⟨hE₀a, hE₀b⟩ := of_entries_conjTranspose_mul_eq_one b hbt (K - 0) E₀ hE₀
  obtain ⟨hE₁a, hE₁b⟩ := of_entries_conjTranspose_mul_eq_one b hbt (K - k) E₁ hE₁
  have hH : (Matrix.diagonal fun k ↦ ((d k : ℝ) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ by simp)
  obtain ⟨t₀, ht⟩ : ∃ t₀ : selfAdjoint (Matrix n n ℂ),
      (t₀ : Matrix n n ℂ) = Matrix.diagonal fun k ↦ ((d k : ℝ) : ℂ) := ⟨⟨_, hH⟩, rfl⟩
  have hdec := fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero hτc hb o ht
    0 0 0 hk Q (by rw [curvatureBackground_zero]; exact hQ)
    S (by rw [curvatureBackground_zero]; exact hS) R (by rw [curvatureBackground_zero]; exact hR)
    E₀ hE₀ E₁ hE₁ _ rfl
  have hbij := bijOn_blockChart_charge (L := L) (N := N) (K := K) (d := d) p₀ e _ rfl x hx
  have hinj : Function.Injective x := fun a a' h ↦ hbij.injOn trivial trivial h
  rw [hR] at hdec
  have hXs : X = (Matrix.fromBlocks E₀ 0 0 E₁ * (Matrix.fromBlocks
      (towerHessianMatrix b τ Finset.univ
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
        Sᵀ * S) Qᵀ (-Q) 0).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x := by
    rw [hX, ← hR]
    rfl
  have hu' : ∀ α, u α = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) (x α) := by
    rintro ⟨z, f | μ, p⟩ <;> simp [hu, hx]
  have hv' : ∀ α, v α = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (x α) := by
    rintro ⟨z, f | μ, p⟩ <;> simp [hv, hx]
  have hHpsd : ∀ r : levelCoordIndex ι κ L N (K - 0) → ℝ, 0 ≤ r ⬝ᵥ
      ((towerHessianMatrix b τ Finset.univ
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
        Sᵀ * S) *ᵥ r) := by
    intro r
    have h1 : r ⬝ᵥ ((Sᵀ * S) *ᵥ r) = (S *ᵥ r) ⬝ᵥ (S *ᵥ r) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [Matrix.add_mulVec, dotProduct_add, h1,
      ← dotProduct_curl_kronecker_eq_dotProduct_towerHessianMatrix_one (K := K) b hτc hb k r]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have hHQ : ∀ r : levelCoordIndex ι κ L N (K - 0) → ℝ,
      min 1 w / (1 + 2 * Abelian.axialCurlConstant L (Fintype.card ι) +
            4 * (L : ℝ) ^ Fintype.card ι +
            (1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
              4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
                (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) +
            4 * (L : ℝ) ^ 4) ^ k *
      (r ⬝ᵥ r) ≤ r ⬝ᵥ ((towerHessianMatrix b τ Finset.univ
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 + Sᵀ * S +
        w • (Qᵀ * Q)) *ᵥ r) := by
    intro r
    rw [hS, hQ]
    exact div_pow_mul_dotProduct_self_le_dotProduct_towerSlice_one b hτc hb ho ho' hk k hw r
  have hQc : ∀ r : levelCoordIndex ι κ L N (K - k) → ℝ,
      (((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * (r ⬝ᵥ r) ≤ (Qᵀ *ᵥ r) ⬝ᵥ (Qᵀ *ᵥ r) := by
    intro r
    have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (NeZero.pos L)
    rw [inv_mul_le_iff₀ (pow_pos (pow_pos hL _) _), hQ]
    exact dotProduct_self_le_pow_mul_transpose_towerConstraint_one b hk r
  exact ⟨fun g ↦ Matrix.re_star_dotProduct_diagonal_mul_mul_diagonal_saddle_nonneg hinj hHpsd hu'
      hXs g,
    fun g ↦ Matrix.mul_re_star_dotProduct_diagonal_le_saddle hbij hE₀b hE₁a hdec hHQ hu' hv' hXs g,
    fun g ↦ Matrix.mul_re_star_dotProduct_diagonal_le_saddle_constraint hbij hE₀a hE₁b hdec hQc hu'
      hv' hXs g⟩

open scoped Matrix Matrix.Norms.L2Operator in
/-- **The flat symbol of the charge sector column is a saddle**: at the flat background `1`
(flux `0`), for `τ = re tr`, a basis `b` orthonormal for `τ`, an ordering `o` of the directions,
`k ≤ K`, `3 ≤ L^{K-k} N` and `w > 0`, the centred column `C` of the charge sector block of the
saddle matrix `E Σ Eᴴ` in the chart of the blocks has at every momentum `ξ`, with the fibre split
into the fields and the multipliers (`Equiv.sumProdDistrib`), the symbol `[[A, Mᴴ], [-M, 0]]`
with `A` accretive, `A + Mᴴ Z M` strictly accretive for some `Z` and `M Mᴴ` invertible: the
hypothesis `hJ` of `MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks`
for the kernel `C`. The proof is `MagneticKernel.exists_reindex_symbT_eq_fromBlocks_of_periodize`
with `D₀ = L^{K-k} N`, `m₀ = 1`, `γ = min(1, w) Λ^{-k}` and `c = (L^d)^{-k}`
(`flatSectorBlock_torus_inequalities` at the sides `N m`, carried to the periodizations of `C`
by `periodize_mapDomain_valMinAbs_blockChart_one`; `h22`, `h12` are
`mapDomain_valMinAbs_blockChart_one_saddle_entries`). -/
theorem exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks
    {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x, τ x = (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (d : n → ℝ) (p₀ : n × n) {N K k : ℕ} [NeZero N]
    (hk : k ≤ K) (hN : 3 ≤ towerSize L N (K - k)) {w : ℝ} (hw : 0 < w) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
      Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x α) (x β)) →
    ∀ C, C = (Finsupp.mapDomain
      (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X (u, i) (0, j))) →
    ∀ ξ : ι → ℝ, ∃ (A : Matrix (((ι → ZMod (L ^ k)) × ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        (((ι → ZMod (L ^ k)) × ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
      (M : Matrix (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        (((ι → ZMod (L ^ k)) × ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
      (Z : Matrix (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ) (c : ℝ), 0 < c ∧
      Matrix.reindex (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)
        (MagneticKernel.symbT ⇑C ξ) = Matrix.fromBlocks A Mᴴ (-M) 0 ∧
      (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
      (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
      IsUnit (M * Mᴴ).det := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx X hX C hC ξ
  have hτc : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (NeZero.pos L)
  obtain ⟨h22, h12⟩ := mapDomain_valMinAbs_blockChart_one_saddle_entries b hτc hb o d p₀ hk hN
    Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx X hX C hC
  have H : ∀ (P : ℕ) [NeZero P], N ∣ P → ∀ (M' : ℕ) [NeZero M'], M' = towerSize L P (K - k) →
      ∀ u, u = (fun xi : (ι → ZMod M') ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (Equiv.sumProdDistrib _ _ _ xi.2)) →
      ∀ v, v = (fun xi : (ι → ZMod M') ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) (Equiv.sumProdDistrib _ _ _ xi.2)) →
      (∀ g, 0 ≤ RCLike.re (star g ⬝ᵥ ((@Matrix.diagonal _ _ instDecidableEqProd _ u *
        MagneticKernel.periodize M' C * @Matrix.diagonal _ _ instDecidableEqProd _ u) *ᵥ g))) ∧
      (∀ g, min 1 w / (1 + 2 * Abelian.axialCurlConstant L (Fintype.card ι) +
            4 * (L : ℝ) ^ Fintype.card ι +
            (1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
              4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
                (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) +
            4 * (L : ℝ) ^ 4) ^ k *
          RCLike.re (star g ⬝ᵥ (@Matrix.diagonal _ _ instDecidableEqProd _ u *ᵥ g)) ≤
        RCLike.re (star g ⬝ᵥ ((@Matrix.diagonal _ _ instDecidableEqProd _ u *
          MagneticKernel.periodize M' C * @Matrix.diagonal _ _ instDecidableEqProd _ u + (w : ℂ) •
          ((@Matrix.diagonal _ _ instDecidableEqProd _ v * MagneticKernel.periodize M' C *
            @Matrix.diagonal _ _ instDecidableEqProd _ u)ᴴ *
            (@Matrix.diagonal _ _ instDecidableEqProd _ v * MagneticKernel.periodize M' C *
              @Matrix.diagonal _ _ instDecidableEqProd _ u))) *ᵥ g))) ∧
      (∀ g, (((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ *
          RCLike.re (star g ⬝ᵥ (@Matrix.diagonal _ _ instDecidableEqProd _ v *ᵥ g)) ≤
        RCLike.re (star g ⬝ᵥ (((@Matrix.diagonal _ _ instDecidableEqProd _ u *
          MagneticKernel.periodize M' C * @Matrix.diagonal _ _ instDecidableEqProd _ v)ᴴ *
          (@Matrix.diagonal _ _ instDecidableEqProd _ u * MagneticKernel.periodize M' C *
            @Matrix.diagonal _ _ instDecidableEqProd _ v)) *ᵥ g))) := by
    intro P _ hNP M' _ hM u hu v hv
    subst hM
    have hsize : L ^ k * towerSize L P (K - k) = towerSize L P (K - 0) := by
      rw [Nat.sub_zero, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
    have hP := periodize_mapDomain_valMinAbs_blockChart_one b hτc hb o d p₀ hNP hk hN
      Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx X hX _ rfl _ rfl _ rfl _ rfl _ rfl
      (ZMod.ringEquivCongr hsize) _ rfl _ rfl
    rw [← hC] at hP
    rw [hP]
    exact flatSectorBlock_torus_inequalities b hτ hb ho ho' d p₀ (N := P) hk hw _ rfl _ rfl _ rfl
      _ rfl _ rfl (ZMod.ringEquivCongr hsize) _ rfl _ rfl u hu v hv
  have hsz : ∀ m : ℕ, towerSize L N (K - k) * m = towerSize L (N * m) (K - k) := fun m ↦ by
    rw [towerSize_eq, towerSize_eq, mul_assoc]
  have hγ : 0 < min 1 w / (1 + 2 * Abelian.axialCurlConstant L (Fintype.card ι) +
            4 * (L : ℝ) ^ Fintype.card ι +
            (1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
              4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
                (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) +
            4 * (L : ℝ) ^ 4) ^ k :=
    div_pos (lt_min one_pos hw) (pow_pos (by rw [Abelian.axialCurlConstant]; positivity) k)
  exact MagneticKernel.exists_reindex_symbT_eq_fromBlocks_of_periodize (Equiv.sumProdDistrib _ _ _)
    (k := C) hγ (inv_pos.2 (pow_pos (pow_pos hL _) _)) w (towerSize L N (K - k)) 1 h22 h12
    (fun m _ _ g ↦ (H (N * m) (Dvd.intro m rfl) _ (hsz m) _ rfl _ rfl).1 g)
    (fun m _ _ g ↦ (H (N * m) (Dvd.intro m rfl) _ (hsz m) _ rfl _ rfl).2.1 g)
    (fun m _ _ g ↦ (H (N * m) (Dvd.intro m rfl) _ (hsz m) _ rfl _ rfl).2.2 g) ξ

open scoped Matrix Matrix.Norms.L2Operator in
/-- **Joint witness of the flat symbol of the charge sector column**: on
`Matrix (Fin 2) (Fin 2) ℂ` with `τ = re tr` (`reTrace`, `reTrace_apply`), the basis
`Matrix.hermitianBasis` (orthonormal for `re tr`, `reTrace_hermitianBasis_mul`), the ordering
`[0, 1]` of the two directions, `L = 2`, `K = k = 1` and `w = 1`, every side `N ≥ 3` and all
charges `d` and pairs `p₀` satisfy the premises of
`exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks` together: at every momentum
`ξ` the flat symbol of the centred charge sector column over `(ℤ/N)²` is the saddle matrix of an
accretive corner whose augmented form is strictly accretive and of a constraint `M` with `M Mᴴ`
invertible. -/
theorem exists_reindex_symbT_blockChart_one_eq_fromBlocks_fin_two
    (d : Fin 2 → ℝ) (p₀ : Fin 2 × Fin 2) {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex (Fin 2) (Fin 2 × Fin 2) 2 N
      (1 - j))
      (gaussianStepMatrix Matrix.hermitianBasis
        (1 : LatticeLink ((Fin 2) → ZMod (towerSize 2 N 1)) (Fin 2) → unitary (Matrix (Fin 2)
          (Fin 2) ℂ))) 1 →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex (Fin 2) (Fin 2 × Fin 2) 2 N (1 - j))
      (gaussianStepMatrix Matrix.hermitianBasis
        (1 : LatticeLink ((Fin 2) → ZMod (towerSize 2 N 1)) (Fin 2) → unitary (Matrix (Fin 2)
          (Fin 2) ℂ)))
      (levelAxialSlice (Fin 2) (Fin 2 × Fin 2) 2 N 1 [0, 1] 1 0)
      (fun j ↦ levelAxialSlice (Fin 2) (Fin 2 × Fin 2) 2 N 1 [0, 1] 1 (j + 1)) 1 →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace
      (Fin 2)) Finset.univ
      (1 : LatticeLink ((Fin 2) → ZMod (towerSize 2 N 1)) (Fin 2) → unitary (Matrix (Fin 2)
        (Fin 2) ℂ)) 1 0 +
      Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink ((Fin 2) → ZMod (towerSize 2 N (1 - 0))) (Fin 2) ×
      ((Fin 2) × (Fin 2)))
      (y : levelCoordIndex (Fin 2) (Fin 2 × Fin 2) 2 N (1 - 0)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink ((Fin 2) → ZMod (towerSize 2 N (1 - 1))) (Fin 2) ×
      ((Fin 2) × (Fin 2)))
      (y : levelCoordIndex (Fin 2) (Fin 2 × Fin 2) 2 N (1 - 1)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (2 ^ 1 * towerSize 2 N (1 - 1)) ≃+* ZMod (towerSize 2 N (1 - 0)),
    ∀ x, x = (fun α : ((Fin 2) → ZMod (towerSize 2 N (1 - 1))) ×
        (((((Fin 2) → ZMod (2 ^ 1)) × (Fin 2)) ⊕ (Fin 2)) × {p : (Fin 2) ×
          (Fin 2) // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : ((Fin 2) → ZMod (2 ^ 1)) × (Fin 2) ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (2 ^ 1) (towerSize 2 N (1 - 1)) (Fin 2)).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink ((Fin 2) → ZMod (towerSize 2 N (1 - 0))) (Fin 2) × ((Fin 2) × (Fin 2)) ⊕
              LatticeLink ((Fin 2) → ZMod (towerSize 2 N (1 - 1))) (Fin 2) × ((Fin 2) × (Fin 2))))
        (fun μ : (Fin 2) ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X, X = (Matrix.of fun (α β : ((Fin 2) → ZMod (towerSize 2 N (1 - 1))) ×
        (((((Fin 2) → ZMod (2 ^ 1)) × (Fin 2)) ⊕ (Fin 2)) × {p : (Fin 2) ×
          (Fin 2) // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x α) (x β)) →
    ∀ C, C = (Finsupp.mapDomain
      (fun (u : (Fin 2) → ZMod (towerSize 2 N (1 - 1))) (a : Fin 2) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X (u, i) (0, j))) →
    ∀ ξ : Fin 2 → ℝ, ∃ (A : Matrix ((((Fin 2) → ZMod (2 ^ 1)) × (Fin 2)) × {p : (Fin 2) ×
      (Fin 2) // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((Fin 2) → ZMod (2 ^ 1)) × (Fin 2)) × {p : (Fin 2) × (Fin 2) // d p.1 - d p.2 =
          d p₀.1 - d p₀.2}) ℂ)
      (M : Matrix ((Fin 2) × {p : (Fin 2) × (Fin 2) // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((Fin 2) → ZMod (2 ^ 1)) × (Fin 2)) × {p : (Fin 2) × (Fin 2) // d p.1 - d p.2 =
          d p₀.1 - d p₀.2}) ℂ)
      (Z : Matrix ((Fin 2) × {p : (Fin 2) × (Fin 2) // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((Fin 2) × {p : (Fin 2) × (Fin 2) // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
      (c : ℝ), 0 < c ∧
      Matrix.reindex (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)
        (MagneticKernel.symbT ⇑C ξ) = Matrix.fromBlocks A Mᴴ (-M) 0 ∧
      (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
      (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
      IsUnit (M * Mᴴ).det :=
  exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks (ι := Fin 2) (L := 2)
    Matrix.hermitianBasis (τ := reTrace (Fin 2)) reTrace_apply (reTrace_hermitianBasis_mul (Fin 2))
    (o := [0, 1]) (by decide) (by decide) d p₀ (K := 1) (k := 1) le_rfl
    (show 3 ≤ towerSize 2 N (1 - 1) from hN) one_pos

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.isTorusInvariant_blockChart_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isTorusInvariant_blockChart_one

/-- info:
'LatticeGauge.periodize_mapDomain_valMinAbs_blockChart_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.periodize_mapDomain_valMinAbs_blockChart_one

/-- info:
'LatticeGauge.mapDomain_valMinAbs_blockChart_one_saddle_entries' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mapDomain_valMinAbs_blockChart_one_saddle_entries

/-- info:
'LatticeGauge.flatSectorBlock_torus_inequalities' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.flatSectorBlock_torus_inequalities

/-- info:
'LatticeGauge.exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks

/-- info:
'LatticeGauge.exists_reindex_symbT_blockChart_one_eq_fromBlocks_fin_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_reindex_symbT_blockChart_one_eq_fromBlocks_fin_two
