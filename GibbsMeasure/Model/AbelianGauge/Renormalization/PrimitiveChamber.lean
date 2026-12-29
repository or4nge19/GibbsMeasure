/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Model.ChamberDirac.BlockedPolymer
public import GibbsMeasure.Model.ChamberDirac.BlockedLevelZero
public import GibbsMeasure.Model.ChamberDirac.LevelZeroPolymer
public import GibbsMeasure.Model.ChamberDirac.CoarseFamilies
public import GibbsMeasure.Model.ChamberDirac.TerminalTorus

/-!
# The blocked chamber families are primitive kernels

CV1 §4.2 (`IsPrimitiveKernel`, `Model/AbelianGauge/Renormalization/CoverShell.lean`) asks for
entrywise bounds `‖O(t, t')‖ ≤ C e^{-γ d(t, t')}` in the sup-norm distance of the site supports.
The chamber families of FBM1 (`Model/ChamberDirac/*`) are bounded instead in row norms weighted
by `e^{α d₁(x, x')}`, `d₁` the `ℓ¹` distance of the photon sites (`LatticeGauge.torusDist`).
This file bridges the two.

## Main results

* `AbelianGauge.IsPrimitiveKernel.of_weightedRowNorm` (and `of_weightedColNorm`): a matrix whose
  row (column) norm weighted by `e^{α d}`, `α ≥ 0`, is at most `c` for a distance `d` dominating
  the index distance is primitive with constants `c` and `α` (entries decay like the inverse
  weight, `Matrix.nnnorm_le_weightedRowNorm_div`).
* `AbelianGauge.indexDist_chamber_le_torusDist`: for chamber indices the sup-norm distance of the
  site supports is at most the `ℓ¹` distance of the photon sites, so
  `AbelianGauge.IsPrimitiveKernel.of_weightedRowNorm_torusDist` applies to every chamber matrix
  bounded in the norms of `Model/ChamberDirac/BlockedRowNorm`.
* `AbelianGauge.IsPrimitiveKernel.of_blockMajorant_le`: for block-indexed matrices, a block
  majorant decaying in a block distance that dominates the index distance gives a primitive
  kernel (`Matrix.norm_le_blockMajorant`: each entry is at most its block majorant).
* The instances for the chamber families of `Model/ChamberDirac`:
  `AbelianGauge.isPrimitiveKernel_polymerKernel_blockedChamberDirac` (FBM1 Proposition 4.1, the
  polymer propagators `S_y(Z)`, constants `2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` and `ϑ / ℓ₁`),
  `AbelianGauge.isPrimitiveKernel_weakenedSum_polymerKernel_blockedChamberDirac` (the weakened
  family `S(s)`, `|s_□| ≤ r`), `AbelianGauge.isPrimitiveKernel_polymerKernelSym_blockedChamberDirac`
  (the symmetrized propagators `S^sy(Z)` and `S^sy(s)`),
  `AbelianGauge.isPrimitiveKernel_blockedChamberDirac_inv_of_small` (a reduction of FBM1
  Proposition 3.2, the first bound, at `k ≥ 1`: the blocked inverse at small connections,
  constants `2 C ℓ₁` and `ϑ / ℓ₁`),
  `AbelianGauge.isPrimitiveKernel_levelZeroDirac_inv` (FBM1 (level-zero-kernel), constants
  `C₀₀ (1 + |y|)⁻¹` and `a_z`), `AbelianGauge.isPrimitiveKernel_levelZeroPolymerKernel` (the
  level-zero polymer propagators `S_{0,y}(Z, A)` at nonzero connection,
  `2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹ / r^{#Z}` and `α`), and
  `AbelianGauge.isPrimitiveKernel_coarseCovariance` (FBM1 Proposition 4.3, the weakened coarse
  covariance `Γ(s)` and the coarse polymers `M(X)`, rate `ϑ`) with its torus form
  `AbelianGauge.isPrimitiveKernel_coarseCovariance_torus`.

## The coarse instances

`Model/ChamberDirac/CoarseFamilies` states the coarse bounds for abstract unit blocks `B₁` with an
abstract block distance `d_Y`; `isPrimitiveKernel_coarseCovariance` takes a site support of
`B₁ × s` and `indexDist ≤ d_Y`. On the native torus block chart these are discharged
(`isPrimitiveKernel_coarseCovariance_torus`): the unit-lattice spinor indices `(z, α)` have support
`{z}` (`CoverShell`), `d_Y` is the `ℓ¹` distance of `(ℤ/J)^{n+1}`
(`indexDist_spinor_le_torusDist`), the fibres are photon cubes
(`exists_photonCube_torusBlockIndex`) and blocking compresses distances with
`D = (n + 1)(ℓ₁ - 1)` (`LatticeGauge.Abelian.mul_torusDist_torusBlockIndex_le`). As in
`Model/ChamberDirac`, the block types are quantified after the constants, so every constant here
is uniform in the block types and in the coarse torus size `J`. FBM1's `H_k(s)` is bounded in
`‖·‖_{∞→∞}` only (`exists_sum_norm_blockedField_le`), not entrywise with exponential decay, so it
is not a primitive kernel instance here; its torus form `exists_sum_norm_blockedField_le_torus`
takes the unit-block type `(ℤ/J)^{n+1}` after the constants.

## References

* CV1: *Cover tuning*, §4.2, primitive systems.
* FBM1: *Chamber fermion locality and local integration*, Propositions 3.2, 4.1 and
  (level-zero-kernel).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ZMod
open scoped Kronecker NNReal

namespace AbelianGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
/-- **Weighted row norms give primitive kernels**: if the row norm of `O` weighted by
`e^{α d}`, `α ≥ 0`, is at most `c` and `d` dominates the index distance, then
`‖O(i, k)‖ ≤ c e^{-α d(i, k)}`. -/
theorem IsPrimitiveKernel.of_weightedRowNorm {I K 𝕜 : Type*} [Fintype I] [Fintype K]
    [SiteSupport I (ι → ZMod n)] [SiteSupport K (ι → ZMod n)] [SeminormedAddCommGroup 𝕜]
    {O : Matrix I K 𝕜} {α : ℝ} (hα : 0 ≤ α) {d : I → K → ℝ}
    (hd : ∀ i k, (indexDist i k : ℝ) ≤ d i k) {c : ℝ}
    (hO : (weightedRowNorm (expWeight α d) O : ℝ) ≤ c) : IsPrimitiveKernel O c α := by
  intro i k
  have h := nnnorm_le_weightedRowNorm_div i k (expWeight_ne_zero α d i k) (A := O)
  rw [← NNReal.coe_le_coe, NNReal.coe_div, coe_nnnorm, coe_expWeight, div_eq_mul_inv,
    ← Real.exp_neg] at h
  refine h.trans (mul_le_mul hO (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    ((NNReal.coe_nonneg _).trans hO))
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hd i k) hα

omit [DecidableEq ι] in
/-- **Weighted column norms give primitive kernels**: as `of_weightedRowNorm`, for the column
norm. -/
theorem IsPrimitiveKernel.of_weightedColNorm {I K 𝕜 : Type*} [Fintype I] [Fintype K]
    [SiteSupport I (ι → ZMod n)] [SiteSupport K (ι → ZMod n)] [SeminormedAddCommGroup 𝕜]
    {O : Matrix I K 𝕜} {α : ℝ} (hα : 0 ≤ α) {d : I → K → ℝ}
    (hd : ∀ i k, (indexDist i k : ℝ) ≤ d i k) {c : ℝ}
    (hO : (weightedColNorm (expWeight α d) O : ℝ) ≤ c) : IsPrimitiveKernel O c α := by
  intro i k
  have h := nnnorm_le_weightedColNorm_div i k (expWeight_ne_zero α d i k) (A := O)
  rw [← NNReal.coe_le_coe, NNReal.coe_div, coe_nnnorm, coe_expWeight, div_eq_mul_inv,
    ← Real.exp_neg] at h
  refine h.trans (mul_le_mul hO (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    ((NNReal.coe_nonneg _).trans hO))
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hd i k) hα

/-- **An entry is at most its block majorant**: `‖A a b‖ ≤ |A|(p a, q b)`. -/
theorem _root_.Matrix.norm_le_blockMajorant {m n' Y R : Type*} [Fintype m] [Fintype n']
    [DecidableEq Y] [SeminormedAddCommGroup R] {p : m → Y} {q : n' → Y} (A : Matrix m n' R)
    (a : m) (b : n') : ‖A a b‖ ≤ blockMajorant p q A (p a) (q b) := by
  unfold blockMajorant
  have hb : b ∈ univ.filter (fun b' ↦ q b' = q b) := by simp
  have ha : a ∈ univ.filter (fun a' ↦ p a' = p a) := by simp
  have h1 : ‖A a b‖₊ ≤ ∑ b' ∈ univ.filter (fun b' ↦ q b' = q b), ‖A a b'‖₊ :=
    single_le_sum (f := fun b' ↦ ‖A a b'‖₊) (fun _ _ ↦ zero_le) hb
  have h2 := le_sup (f := fun a' ↦ ∑ b' ∈ univ.filter (fun b' ↦ q b' = q b), ‖A a' b'‖₊) ha
  rw [← coe_nnnorm]
  exact_mod_cast h1.trans h2

omit [DecidableEq ι] in
/-- **Block majorants give primitive kernels**: for block-indexed rows and columns `(y, α)`, if
the block majorant of `O` decays like `C e^{-α d(y, y')}`, `α ≥ 0`, in a distance `d` of the
blocks dominating the index distance, then `O` is primitive with constants `C` and `α`
(each entry is at most its block majorant, `Matrix.norm_le_blockMajorant`). -/
theorem IsPrimitiveKernel.of_blockMajorant_le {Y s s' 𝕜 : Type*} [Fintype Y]
    [Fintype s] [Fintype s'] [DecidableEq Y]
    [SiteSupport (Y × s) (ι → ZMod n)] [SiteSupport (Y × s') (ι → ZMod n)]
    [SeminormedAddCommGroup 𝕜] {O : Matrix (Y × s) (Y × s') 𝕜} {α : ℝ} (hα : 0 ≤ α)
    {d : Y → Y → ℝ} (hd : ∀ (i : Y × s) (k : Y × s'), (indexDist i k : ℝ) ≤ d i.1 k.1) {C : ℝ}
    (hO : ∀ y y', blockMajorant Prod.fst Prod.fst O y y' ≤ C * Real.exp (-(α * d y y'))) :
    IsPrimitiveKernel O C α := by
  intro i k
  have h0 := blockMajorant_nonneg Prod.fst Prod.fst O i.1 k.1
  refine (norm_le_blockMajorant O i k).trans ((hO i.1 k.1).trans ?_)
  have hC : 0 ≤ C := by
    by_contra hC
    push Not at hC
    have := (h0.trans (hO i.1 k.1))
    nlinarith [Real.exp_pos (-(α * d i.1 k.1))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hd i k) hα

omit [DecidableEq ι] in
/-- **The index distance of chamber indices is at most the `ℓ¹` distance of their photon
sites.** -/
theorem indexDist_chamber_le_torusDist {s : Type*} (a b : ((ι → ZMod n) × SignedPerm ι) × s) :
    (indexDist a b : ℝ) ≤ LatticeGauge.torusDist a.1.1 b.1.1 := by
  have h : indexDist a b ≤ torusSupDist a.1.1 b.1.1 :=
    setTorusSupDist_le (by simp [siteSupport_chamber]) (by simp [siteSupport_chamber])
  exact ((Nat.cast_le (α := ℝ)).2 h).trans (torusSupDist_le_torusDist _ _)

omit [DecidableEq ι] in
/-- The index distance of unit-lattice spinor indices is at most the `ℓ¹` distance of their
sites. -/
theorem indexDist_spinor_le_torusDist {s : Type*} (a b : (ι → ZMod n) × s) :
    (indexDist a b : ℝ) ≤ LatticeGauge.torusDist a.1 b.1 := by
  have h : indexDist a b ≤ torusSupDist a.1 b.1 :=
    setTorusSupDist_le (by simp [siteSupport_spinor]) (by simp [siteSupport_spinor])
  exact ((Nat.cast_le (α := ℝ)).2 h).trans (torusSupDist_le_torusDist _ _)

/-- **The chamber norms give primitive kernels**: a chamber matrix whose row norm weighted by
`e^{α d₁}`, `d₁` the `ℓ¹` distance of the photon sites, is at most `c` is primitive with
constants `c` and `α`. -/
theorem IsPrimitiveKernel.of_weightedRowNorm_torusDist [NeZero n] {s 𝕜 : Type*} [Fintype s]
    [SeminormedAddCommGroup 𝕜] {O : Matrix (((ι → ZMod n) × SignedPerm ι) × s)
      (((ι → ZMod n) × SignedPerm ι) × s) 𝕜} {α : ℝ} (hα : 0 ≤ α) {c : ℝ}
    (hO : (weightedRowNorm (expWeight α fun x x' : ((ι → ZMod n) × SignedPerm ι) × s ↦
      LatticeGauge.torusDist x.1.1 x'.1.1) O : ℝ) ≤ c) : IsPrimitiveKernel O c α :=
  IsPrimitiveKernel.of_weightedRowNorm hα (fun a b ↦ indexDist_chamber_le_torusDist a b) hO


/-! ### The chamber families -/

section Chamber

open AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 4.1 as a primitive system**: the polymer propagators `S(Z)` of
`AffineSignedPerm.exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le` are primitive
kernels with constants `2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` and `ϑ / ℓ₁`, uniformly in the torus. -/
theorem isPrimitiveKernel_polymerKernel_blockedChamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ Z : Finset κ', IsPrimitiveKernel
          (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2)
            (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
              (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
            (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              blockedLocalInverse γ w ρ L ℓ₁
                (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
                cutoffMatrix sc k) Z)
          (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) (ϑ / ℓ₁):= by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM'
      u φ₁' φL
    g δ hδ hu hφ₁ hφL hsmall Z ↦ ?_⟩
  exact IsPrimitiveKernel.of_weightedRowNorm_torusDist (div_nonneg hϑ.le (Nat.cast_nonneg _))
    ((h N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K hNK hdvd hodd
      hN3
      hsc κ' X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall).1 Z)

/-- **Reduction of FBM1 Proposition 3.2, the first bound, at `k ≥ 1`, as a primitive kernel**
(QED3.tex 31a47c5 `prop:small-connection-inverse` l.7164–7173, eq:small-row-bounds; NOT the source
statement, with the differences of
`AffineSignedPerm.exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`: the depths `k ≥ 1`
only, abstract block data and phases, `U(1)` link fields within `δ` of one in place of a complex
connection with `e_k ‖B‖_∞ ≤ δ`, a carrier `C_V`, and a primitive-kernel bound from the carrier's
`ℓ¹`-weighted row norm in place of `N_γ`; Divergences DEF-W111-SCALE (13)): at small connections
the blocked inverse of that reduction is a primitive kernel with constants `2 C ℓ₁` and `ϑ / ℓ₁`,
uniformly in the torus. -/
theorem isPrimitiveKernel_blockedChamberDirac_inv_of_small (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) → (∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ) →
      (∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ) → CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
        IsPrimitiveKernel (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹
          (2 * (C * ℓ₁)) (ϑ / ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, h⟩ :=
    exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨hU, hN, -⟩ := h N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0
    hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall
  exact ⟨hU, IsPrimitiveKernel.of_weightedRowNorm_torusDist
    (div_nonneg hϑ.le (Nat.cast_nonneg _)) hN⟩

/-- **FBM1 (level-zero-kernel) as a primitive kernel**: the level-zero inverse kernel
`F_y(0)⁻¹` of `AffineSignedPerm.exists_norm_levelZeroDirac_inv_apply_le` is a primitive kernel
with constants `C₀₀ (1 + |y|)⁻¹` and `a_z`, uniformly in the torus, the mass, `y` and `γ₅`. -/
theorem isPrimitiveKernel_levelZeroDirac_inv (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) :
    ∃ C₀₀, 0 ≤ C₀₀ ∧ ∃ az > 0, ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ m : ℝ, 0 ≤ m → ∀ y : ℝ,
      IsUnit (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
            bL y) ∧
        IsPrimitiveKernel (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
            bL y)⁻¹ (C₀₀ * (1 + |y|)⁻¹) az := by
  obtain ⟨C₀₀, hC₀₀, az, haz, h⟩ := exists_norm_levelZeroDirac_inv_apply_le γ w ρ hγ hγγ hρ hw0 ℓ
    hbL
  refine ⟨C₀₀, hC₀₀, az, haz, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβ m hm y ↦ ?_⟩
  obtain ⟨hU, hK⟩ := h Γ hΓ hΓΓ hanti N p hp β hβ m hm y
  refine ⟨hU, fun x x' ↦ (hK x x').trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (indexDist_chamber_le_torusDist x x') haz.le

/-- **The level-zero polymer propagators at nonzero connection as a primitive system**: the
propagators `S_{0,y}(Z, A)` of `AffineSignedPerm.exists_levelZeroPolymerKernel_spec`, at its
complex data and hypotheses, are primitive kernels with constants
`2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹ / r^{#Z}` and rate `α`, uniformly in the torus, the mass, `y`
and `γ₅`. The hypothesis `hn : 1 ≤ n` holds at the source dimension `n = 2`. -/
theorem isPrimitiveKernel_levelZeroPolymerKernel (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks ℓ β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → ℓ ∣ sc → Odd (sc / ℓ) →
      3 * sc + ℓ ≤ N → 4 * ℓ < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖u (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(u (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) →
      (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
          ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) →
      (∀ x, ‖bondPhaseC p u x (Fin.last (n + 1))‖ ≤ c) →
      (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      ∀ (y : ℝ) (Z : Finset κ'),
      IsPrimitiveKernel
        (levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' Z y)
        (2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ / r ^ #Z) α := by
  obtain ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, h⟩ := exists_levelZeroPolymerKernel_spec γ w ρ hn hγ hγγ
    hρ hw0 ℓ hbL hc
  refine ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβ m hm sc K _ hNK
    hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φL g δ hδ hu hφL hcu hcφ hsmall y Z ↦ ?_⟩
  exact IsPrimitiveKernel.of_weightedRowNorm_torusDist hα.le
    ((h Γ hΓ hΓΓ hanti N p hp β hβ m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u φL g δ
      hδ hu hφL hcu hcφ hsmall y).2.2.1 Z)

/-- **FBM1 Proposition 4.1, the weakened family, as a primitive kernel**: for `|s_□| ≤ r` the
weakened sum `S(s) = ∑_Z s^Z S(Z)` of `exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le`
is primitive with constants `2^(n+3) r^{K_c} C ℓ₁` and `ϑ / ℓ₁`. -/
theorem isPrimitiveKernel_weakenedSum_polymerKernel_blockedChamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → IsPrimitiveKernel
          (weakenedSum (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2)
            (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
              (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
            (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              blockedLocalInverse γ w ρ L ℓ₁
                (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
                cutoffMatrix sc k)) t)
          (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁)) (ϑ / ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM'
      u φ₁' φL
    g δ hδ hu hφ₁ hφL hsmall t ht ↦ ?_⟩
  exact IsPrimitiveKernel.of_weightedRowNorm_torusDist (div_nonneg hϑ.le (Nat.cast_nonneg _))
    ((h N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K hNK hdvd hodd
      hN3
      hsc κ' X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall).2.2 t ht)

/-- **FBM1 Proposition 4.1, the symmetrized family, as a primitive system**: the symmetrized
propagators `S^sy(Z)` of `exists_weightedRowNorm_polymerKernelSym_blockedChamberDirac_le` and
their weakened sums `S^sy(s)`, `|s_□| ≤ r`, are primitive with constants
`2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` (resp. `2^(n+3) r^{K_c} C ℓ₁`) and `ϑ / ℓ₁`. -/
theorem isPrimitiveKernel_polymerKernelSym_blockedChamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let supp := fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2
      let Ssy := fun Z ↦ (1 / 2 : ℂ) •
        (polymerKernel supp 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k) Z +
        polymerKernelLeft supp (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := N) sc k⁆) Z)
      (∀ Z, IsPrimitiveKernel (Ssy Z) (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) (ϑ / ℓ₁)) ∧
        ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
          IsPrimitiveKernel (weakenedSum Ssy t) (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁)) (ϑ / ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    exists_weightedRowNorm_polymerKernelSym_blockedChamberDirac_le γ w ρ hn hγ hγγ hw hρ hw0 L hb
      hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM'
      u φ₁' φL
    g δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  dsimp only
  obtain ⟨h1, -, h3⟩ := h N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0
    hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hα : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le (Nat.cast_nonneg _)
  exact ⟨fun Z ↦ IsPrimitiveKernel.of_weightedRowNorm_torusDist hα (h1 Z),
    fun t ht ↦ IsPrimitiveKernel.of_weightedRowNorm_torusDist hα (h3 t ht)⟩

/-- **FBM1 Proposition 4.3 as a primitive system**: given a site support of the unit-block
indices `B₁ × s` whose index distance is dominated by the block distance `d_Y`, the weakened
coarse covariance `Γ(s)` and the coarse polymers `M(X) = b² 𝒬 S^sy(X) 𝒬♯` of
`exists_blockMajorant_coarseCovariance_le` are primitive kernels with its constants and rate
`ϑ`. -/
theorem isPrimitiveKernel_coarseCovariance (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] {nU : ℕ}
      [SiteSupport (B₁ × s) (Fin (n + 1) → ZMod nU)] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (π : B₁ → Bc) (ψ : B₁ → Circle) (R : ℝ), (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ (Su : Matrix (B₁ × s) (B₁ × s) ℂ) (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ i k : B₁ × s, (indexDist i k : ℝ) ≤ dY i.1 k.1) →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let supp := fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2
      let Ssy := fun Z ↦ (1 / 2 : ℂ) •
        (polymerKernel supp 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k) Z +
        polymerKernelLeft supp (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := N) sc k⁆) Z)
      let Q := blockAverage (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁'
      let Q' := blockLift (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁'
      let 𝓑 := coarsePenaltyInverse Su (blockMean (s := s) π ψ) b' c' 0
      IsPrimitiveKernel (𝓑 + 𝓑 * Q * weakenedSum Ssy t * (((a * b' ^ 2 : ℝ) : ℂ) • Q') * 𝓑)
          (2 / b' * Real.exp (ϑ * R) + 4 * |a| * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁)) *
            Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) ϑ ∧
        ∀ Z, IsPrimitiveKernel (((b' ^ 2 : ℝ) : ℂ) • (Q * Ssy Z * Q'))
          (b' ^ 2 * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) * Real.exp (ϑ / ℓ₁ * D)) ϑ := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    exists_blockMajorant_coarseCovariance_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁ Bc} _ _ _ _ {nU} _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r
      hr
    hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall t ht dY D hd htri π ψ R hπ Su a b' c' hb' hc' hdist ↦ ?_⟩
  dsimp only
  obtain ⟨h1, h2⟩ := h N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0
    hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall t ht dY D
      hd htri
    π ψ R hπ Su a b' c' hb' hc'
  exact ⟨IsPrimitiveKernel.of_blockMajorant_le hϑ.le hdist h1,
    fun Z ↦ IsPrimitiveKernel.of_blockMajorant_le hϑ.le hdist (h2 Z)⟩

/-- **FBM1 Proposition 4.3 on torus blocks**: for the native torus block chart
(`torusBlockIndex ℓ₁ J`, unit sites `(ℤ/J)^{n+1}` with the `ℓ¹` distance), the weakened coarse
covariance and the coarse polymers of `isPrimitiveKernel_coarseCovariance` are primitive kernels
on the unit-lattice spinor indices; the fibre, compression (`D = (n + 1)(ℓ₁ - 1)`), triangle and
index-distance hypotheses are discharged. The constants are uniform in `J` and in the block
types. -/
theorem isPrimitiveKernel_coarseCovariance_torus (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B Bc : Type*} [DecidableEq B] [DecidableEq Bc] (J : ℕ) [NeZero J] (ℓ₁ : ℕ) [NeZero ℓ₁]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ₁ * J))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin (n + 1) → ZMod (ℓ₁ * J)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (φ₁ : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = ℓ₁ * J → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ ℓ₁ * J → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod (ℓ₁ * J)) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod (ℓ₁ * J)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin (n + 1) → ZMod J) → Circle,
        ∀ v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)), v.1 ∈ cubeSites sc K
            (cubeNeighbours k) →
          ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 * c₁ (torusBlockIndex ℓ₁ J v.1) : Circle)‖ ≤
            ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ (π : (Fin (n + 1) → ZMod J) → Bc) (ψ : (Fin (n + 1) → ZMod J) → Circle) (R : ℝ),
      (∀ z z', π z = π z' → torusDist z z' ≤ R) →
      ∀ (Su : Matrix ((Fin (n + 1) → ZMod J) × s) ((Fin (n + 1) → ZMod J) × s) ℂ)
        (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let supp := fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2
      let Ssy := fun Z ↦ (1 / 2 : ℂ) •
        (polymerKernel supp 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := ℓ₁ * J) sc k, F⁆ * G k * cutoffMatrix sc k) Z +
        polymerKernelLeft supp (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := ℓ₁ * J) sc k⁆) Z)
      let Q := blockAverage (s := s)
        (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦
          torusBlockIndex ℓ₁ J v.1) φ₁'
      let Q' := blockLift (s := s)
        (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦
          torusBlockIndex ℓ₁ J v.1) φ₁'
      let 𝓑 := coarsePenaltyInverse Su (blockMean (s := s) π ψ) b' c' 0
      IsPrimitiveKernel (𝓑 + 𝓑 * Q * weakenedSum Ssy t * (((a * b' ^ 2 : ℝ) : ℂ) • Q') * 𝓑)
          (2 / b' * Real.exp (ϑ * R) + 4 * |a| * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁)) *
            Real.exp (ϑ / ℓ₁ * ((n + 1) * ((ℓ₁ : ℝ) - 1))) * Real.exp (ϑ * (R + R))) ϑ ∧
        ∀ Z, IsPrimitiveKernel (((b' ^ 2 : ℝ) : ℂ) • (Q * Ssy Z * Q'))
          (b' ^ 2 * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) *
            Real.exp (ϑ / ℓ₁ * ((n + 1) * ((ℓ₁ : ℝ) - 1)))) ϑ := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    isPrimitiveKernel_coarseCovariance γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B Bc} _ _ J _ ℓ₁ _ p hp β hβt φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φ₁' φL g δ
      hδ hu
    hφ₁ hφL hsmall t ht π ψ R hπ Su a b' c' hb' hc' ↦ ?_⟩
  have hD : ∀ x x' : Fin (n + 1) → ZMod (ℓ₁ * J), (ℓ₁ : ℝ) *
      torusDist (torusBlockIndex ℓ₁ J x) (torusBlockIndex ℓ₁ J x') ≤
        torusDist x x' + (n + 1) * ((ℓ₁ : ℝ) - 1) := fun x x' ↦ by
    have := LatticeGauge.Abelian.mul_torusDist_torusBlockIndex_le (n := ℓ₁) (N := J) x x'
    simpa using this
  exact h (B₁ := Fin (n + 1) → ZMod J) (nU := J) (ℓ₁ * J) p hp ℓ₁ β hβt (torusBlockIndex ℓ₁ J)
    (isTorusBlocks_torusBlockIndex ℓ₁ J) φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL
      hsmall t
    ht torusDist _ hD torusDist_triangle π ψ R hπ Su a b' c' hb' hc'
    (fun i k ↦ indexDist_spinor_le_torusDist i k)

/-- **FBM1 Proposition 4.3, the blocked field, on torus blocks**: the bound
`‖S(s) 𝒬♯‖_{∞ → ∞} ≤ 2^(n+3) r^{K_c} C ℓ₁` of `AffineSignedPerm.exists_sum_norm_blockedField_le`
for the native unit-block chart `torusBlockIndex ℓ₁ J`, whose block type `(ℤ/J)^{n+1}` depends on
the coarse torus size `J`; the fibre hypothesis is discharged
(`exists_photonCube_torusBlockIndex`). The constants are chosen before `J` and the `L`-block
type. -/
theorem exists_sum_norm_blockedField_le_torus (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B : Type*} [DecidableEq B] (J : ℕ) [NeZero J] (ℓ₁ : ℕ) [NeZero ℓ₁]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ₁ * J))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin (n + 1) → ZMod (ℓ₁ * J)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (φ₁ : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = ℓ₁ * J → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ ℓ₁ * J → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod (ℓ₁ * J)) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod (ℓ₁ * J)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin (n + 1) → ZMod J) → Circle,
        ∀ v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)), v.1 ∈ cubeSites sc K
            (cubeNeighbours k) →
          ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 * c₁ (torusBlockIndex ℓ₁ J v.1) : Circle)‖ ≤
            ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ x : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s,
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      ∑ e, ‖(weakenedSum (polymerKernel
          (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
            X' (ω.2 0) ∪ walkSupport X' ω.2) 1
          (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := ℓ₁ * J) sc k, F⁆ * G k * cutoffMatrix sc k)) t *
        blockLift (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦
            torusBlockIndex ℓ₁ J v.1) φ₁' :
        Matrix _ ((Fin (n + 1) → ZMod J) × s) ℂ) x e‖ ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    exists_sum_norm_blockedField_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  exact ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B} _ J _ ℓ₁ _ p hp β hβt φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φ₁' φL g δ
      hδ hu
    hφ₁ hφL hsmall t ht x ↦ h (B₁ := Fin (n + 1) → ZMod J) (ℓ₁ * J) p hp ℓ₁ β hβt
      (torusBlockIndex ℓ₁ J) (isTorusBlocks_torusBlockIndex ℓ₁ J) φ₁ hL₁ Γ hΓ
      hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u φ₁' φL g
        δ hδ hu
      hφ₁ hφL hsmall t ht x⟩

end Chamber

end AbelianGauge
