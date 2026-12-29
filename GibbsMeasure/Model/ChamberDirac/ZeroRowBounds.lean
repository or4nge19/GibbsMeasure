/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantExpansion
public import GibbsMeasure.Model.ChamberDirac.BlockedSmallField
public import GibbsMeasure.Model.ChamberDirac.LevelZeroPolymer
public import GibbsMeasure.Mathlib.Analysis.Matrix.PiEuclideanOpNorm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell

/-!
# FBM1 (zero-row-bounds) at the zero-field operators of FBM1 Proposition 6.1

QED3.tex 31a47c5 l.7139–7161: the localized norm
`N_γ(T) = sup_z ∑_{z'} e^{γ d(z, z')} ‖1_{Δ_z} T 1_{Δ_{z'}}‖_{∞→∞}` over the unit blocks `Δ_z`,
`d` the sup distance of the blocks on the torus, and (zero-row-bounds)
`N_γ(F_y(0)⁻¹) ≤ a' w_k(y)`, `w_k = 1` at `k ≥ 1`, `w_0(y) = (1 + |y|)⁻¹`, for the zero-field
blocked operators `F_y(0)` of eq:blocked-zero-operator (l.6903–6908): at `k ≥ 1` for
`y ∈ ℝ ∪ {∞}`, at `k = 0` for `y ∈ ℝ`.

The printed `N_γ` forms the sup norms with the Euclidean spinor norm (l.7783): it is the weighted
row norm (`Matrix.weightedRowNorm`, weight `Matrix.expWeight γ` of `ZMod.torusSupDist`) of the
block norms (`Matrix.blockNorm`) for the `ℓ^∞(ℓ²)` operator norm
(`Matrix.piEuclideanOpNormedAddCommGroup`). The estimates are proved for the block majorant
(`Matrix.blockMajorant`, the maximum modulus `|·|_c` on the spin components) in the form
`2 N_γ^{|·|_c} ≤ a' w_k(y)`; `|v|_2 ≤ 2 |v|_c` (l.7890–7892) gives `N_γ ≤ 2 N_γ^{|·|_c}`
(`weightedRowNorm_blockNorm_piEuclidean_le_two_mul`). The blocks are the unit blocks of side `L^j`
translated by `t j` (`t j = ⌊L^j/2⌋`: FBM1's centred blocks of l.6884–6887; `t = 0`: the carrier's
cornered blocks).

`IsZeroRowConstant` is eq:zero-row-bounds at FBM1's data at the objects of FBM1 Proposition 6.1 at
`A = 0`, at every unitary character of l.6427–6430 (the flat seam link field on the boundaries of
the translated blocks, the means at phase one): the Pauli `γ_μ`, the standard weights,
`γ₅ = [[0, 1], [1, 0]]`, the running `b_k = blockPenaltyCoeff L k`, `b_L = L⁻¹`; in lattice units
at mesh `ℓ₁⁻¹ = L^{-k}` the physical inverse is `ℓ₁⁻¹ F⁻¹`. At level zero the first bound holds
also in the kernel row norm `N_γ^ker` of l.7158–7161 (the supremum over the two clusters of the
`ℓ² → ℓ²` operator norms `|K(x, x')|_2` of the spin blocks of the kernel `K` with respect to the
chamber measure `dx = (a³/48) ∑`, l.6433–6437; `K = 48 a⁻³ T` for the action matrix `T`,
l.6450–6452, so `K = 48 F⁻¹` at `a = 1`). The existence of the constants is
`exists_isZeroRowConstant` in `ChamberDirac/CharacterRowBounds` (the periodic-moduli argument); the
operators of the finals of FBM1 Propositions 6.1–6.2 at the seam connection are these operators
(cornered: `ChamberDirac/CharacterDeterminant`; centred: `ChamberDirac/CentredDepth`).

## Main results

* `LatticeGauge.torusDist_add_right`, `EuclideanSpace.torusCoarse_add_mul_natCast`,
  `exists_photonCube_of_eq_comp_add`: translation invariance of the `ℓ¹` torus distance, blocks of
  translated sites, and translated partitions into cubes.
* `weightedRowNorm_blockMajorant_torusCoarse_le`: `N_γ` (component norm, blocks translated by `u`)
  of a matrix from its row norm weighted by `e^{(ϑ/ℓ₁) d_{ℓ¹}}`, for `γ ≤ ϑ/2`, uniformly in the
  torus.
* `expLinkC_zero`, `expPhaseC_eq_one_of_eq_zero`, `expPhaseC_zero`, `exp_seam_zero`: the link
  field and the phases of the zero connection, and the seam link field of the periodic character,
  are one.
* `weightedRowNorm_blockNorm_piEuclidean_le_two_mul`: the Euclidean `N_γ` is at most twice the
  component `N_γ` for four spin components (l.7890–7892).
* `IsZeroRowConstant`, `IsZeroRowConstant.mono_right`: a rate and a constant satisfying the
  printed (zero-row-bounds) at every level and every unitary character, and at level zero also in
  `N_γ^ker` (of the kernel `48 F_y(0)⁻¹`), over the blocks translated by `t` (the conjunct of
  FBM1 Propositions 6.1–6.2 in `ChamberDirac/CharacterDeterminant`, `…/CharacterSmallFieldGain`
  (every `t`), `…/CentredDepth`, `…/CentredSmallFieldGain` (FBM1's centred blocks)).
* `IsZeroRowConstant.periodic_levelZero`, `IsZeroRowConstant.periodic_pos_level`: the predicate
  at the periodic character `α = 0` (link field and transports one).
* `fermionThreshold`, `mul_exp_le_of_fermionThreshold_le`, `fermionThreshold_mono`,
  `fermionThreshold_le_mul_exp`: FBM1's `M_F` (l.20907–20910) and the comparison
  `M ≥ M_F ⇒ M ≥ M₀ e^{27 κ_w}` once `a' ≥ M₀ / (108 π C_V)`.

## References

* QED3.tex 31a47c5, §(blocked zero inverse) l.6869–7161, `prop:zero-blocked-inverse`,
  eq:level-zero-kernel, eq:zero-row-bounds.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell EuclideanSpace LatticeGauge LatticeGauge.Abelian
open ZMod Complex
open scoped Kronecker NNReal

namespace LatticeGauge

/-- **The `ℓ¹` torus distance is invariant under translations.** -/
theorem torusDist_add_right {ι : Type*} [Fintype ι] {n : ℕ} (x y z : ι → ZMod n) :
    torusDist (x + z) (y + z) = torusDist x y := by
  simp only [torusDist, Pi.add_apply, add_sub_add_right_eq_sub]

end LatticeGauge

namespace EuclideanSpace

/-- **Moving a site by `a c` moves its block of side `a` by `c`.** -/
theorem torusCoarse_add_mul_natCast {ι : Type*} {a R : ℕ} [NeZero a] [NeZero R]
    (x : ι → ZMod (a * R)) (c : ℕ) :
    torusCoarse a R (x + fun _ ↦ (((a * c : ℕ) : ℤ) : ZMod (a * R))) =
      torusCoarse a R x + fun _ ↦ (((c : ℕ) : ℤ) : ZMod R) := by
  have hx0 : x = fun i ↦ ((ZMod.torusLift x i : ℤ) : ZMod (a * R)) := funext fun i ↦ by
    rw [ZMod.torusLift_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hxa : (x + fun _ ↦ (((a * c : ℕ) : ℤ) : ZMod (a * R))) =
      fun i ↦ (((ZMod.torusLift x i + ((a * c : ℕ) : ℤ) : ℤ)) : ZMod (a * R)) := by
    funext i
    simp [ZMod.torusLift_apply]
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne a
  rw [hxa, torusCoarse_intCast]
  conv_rhs => rw [hx0, torusCoarse_intCast]
  funext i
  rw [Pi.add_apply, show ZMod.torusLift x i + ((a * c : ℕ) : ℤ) =
      ZMod.torusLift x i + (c : ℤ) * a by push_cast; ring, Int.add_mul_ediv_right _ _ ha0,
    Int.cast_add]

end EuclideanSpace

namespace AffineSignedPerm

/-- **A translate of a partition into cubes is a partition into cubes**: if the blocks of `β` are
the cubes of side `ℓ` (`photonCube`), so are the blocks of `β' = β (· + h)`, at the corners
moved by `-h`. -/
theorem exists_photonCube_of_eq_comp_add {n : ℕ} {X B : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] [DecidableEq B] {p : (Fin (n + 1) → ℤ) →+ X} {ℓ : ℕ} {β β' : X → B}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) (h : X) (hβ' : ∀ x, β' x = β (x + h))
    (x : X) :
    ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β' x' = β' x} : Finset _) = photonCube p k₀ ℓ := by
  obtain ⟨k₀, hinj, heq⟩ := hβ (x + h)
  have hsite : ∀ i, photonCubeSite p (k₀ - h) ℓ i = photonCubeSite p k₀ ℓ i - h := fun i ↦ by
    simp only [photonCubeSite]
    abel
  refine ⟨k₀ - h, fun i j hij ↦ hinj ?_, ?_⟩
  · rw [hsite, hsite] at hij
    exact sub_left_injective hij
  · ext x'
    have hx' := Finset.ext_iff.1 heq (x' + h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, photonCube, Finset.mem_image]
      at hx' ⊢
    rw [hβ', hβ', hx']
    simp only [hsite, sub_eq_iff_eq_add]

/-! ### The block norm `N_γ` -/

section BlockNorm

/-- **`N_γ` is homogeneous**: the block norm of `c • A` is `‖c‖` times that of `A`. -/
theorem weightedRowNorm_of_blockMajorant_smul {m n Y 𝕜 : Type*} [Fintype m] [Fintype n]
    [Fintype Y] [DecidableEq Y] [SeminormedRing 𝕜] [SMul 𝕜 ℂ] [NormSMulClass 𝕜 ℂ]
    (w : Y → Y → ℝ≥0) (p : m → Y) (q : n → Y) (c : 𝕜) (A : Matrix m n ℂ) :
    (weightedRowNorm w (of (blockMajorant p q (c • A))) : ℝ) =
      ‖c‖ * weightedRowNorm w (of (blockMajorant p q A)) := by
  have h : (of (blockMajorant p q (c • A)) : Matrix Y Y ℝ) = ‖c‖ • of (blockMajorant p q A) := by
    ext z z'
    simp [blockMajorant_smul]
  rw [h, weightedRowNorm_smul, NNReal.coe_mul, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg c)]

/-- **FBM1's `N_γ` from a weighted row norm** (QED3.tex 31a47c5 l.7139–7143): if the row norm of
`S` weighted by `exp ((ϑ / a) d)`, `d` the `ℓ¹` distance of the sites `π x`, `π' x'` of `(ℤ/aR)³`
of its rows and columns, is at most `c`, then for `γ ≤ ϑ / 2` the block norm over the unit blocks
of side `a` translated by `u` (`torusCoarse a R (· + u)`), weighted by `exp (γ d_∞)` of the blocks,
is at most
`e^ϑ (2 / (1 - e^{-ϑ/6}))³ c`, uniformly in `a` and `R`
(`Matrix.blockMajorant_le_of_weightedRowNorm_expWeight_le`,
`EuclideanSpace.mul_torusSupDist_torusCoarse_le`, `LatticeGauge.sum_exp_neg_mul_torusDist_le`). -/
theorem weightedRowNorm_blockMajorant_torusCoarse_le {m n : Type*} [Fintype m] [Fintype n]
    {a R : ℕ} [NeZero a] [NeZero R] (π : m → Fin 3 → ZMod (a * R))
    (π' : n → Fin 3 → ZMod (a * R)) (u : Fin 3 → ZMod (a * R)) {ϑ γ c : ℝ} (hϑ : 0 < ϑ)
    (hγ : γ ≤ ϑ / 2) (S : Matrix m n ℂ)
    (hS : (weightedRowNorm (expWeight (ϑ / a) fun x x' ↦ torusDist (π x) (π' x')) S : ℝ) ≤ c) :
    (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦ (ZMod.torusSupDist z z' : ℝ))
        (of (blockMajorant (fun x ↦ torusCoarse a R (π x + u))
          (fun x ↦ torusCoarse a R (π' x + u)) S)) :
          ℝ) ≤ Real.exp ϑ * (2 / (1 - Real.exp (-(ϑ / 6)))) ^ 3 * c := by
  have hc : 0 ≤ c := (NNReal.coe_nonneg _).trans hS
  have hδ : (0 : ℝ) < ϑ / 6 := by positivity
  have hr : Real.exp (-(ϑ / 6)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr' : 0 < 1 - Real.exp (-(ϑ / 6)) := by linarith
  have ha : (0 : ℝ) < a := by exact_mod_cast NeZero.pos a
  set K := Real.exp ϑ * (2 / (1 - Real.exp (-(ϑ / 6)))) ^ 3 * c with hKdef
  have hK : 0 ≤ K := by positivity
  have hblock : ∀ z z' : Fin 3 → ZMod R,
      blockMajorant (fun x ↦ torusCoarse a R (π x + u)) (fun x ↦ torusCoarse a R (π' x + u))
        S z z' ≤
        Real.exp ϑ * Real.exp (-(ϑ * ZMod.torusSupDist z z')) * c := fun z z' ↦ by
    have h := blockMajorant_le_of_weightedRowNorm_expWeight_le
      (p := fun x ↦ torusCoarse a R (π x + u)) (q := fun x ↦ torusCoarse a R (π' x + u))
      (d := fun x x' ↦ torusDist (π x) (π' x'))
      (dY := fun z z' : Fin 3 → ZMod R ↦ (ZMod.torusSupDist z z' : ℝ)) (ℓ := a) (D := a)
      (div_nonneg hϑ.le ha.le) (fun x x' ↦ by
        have h1 := (Nat.cast_le (α := ℝ)).2
          (mul_torusSupDist_torusCoarse_le (π x + u) (π' x' + u))
        push_cast at h1
        linarith [LatticeGauge.torusSupDist_le_torusDist (π x + u) (π' x' + u),
          torusDist_add_right (π x) (π' x') u]) hS z z'
    refine h.trans (le_of_eq ?_)
    rw [div_mul_cancel₀ _ ha.ne']
    ring
  have hrow : ∀ z : Fin 3 → ZMod R, ∑ z', Real.exp (γ * ZMod.torusSupDist z z') *
      blockMajorant (fun x ↦ torusCoarse a R (π x + u)) (fun x ↦ torusCoarse a R (π' x + u))
        S z z' ≤
        K := by
    intro z
    calc _ ≤ ∑ z', Real.exp ϑ * c * Real.exp (-((ϑ / 6) * torusDist z z')) := by
          refine sum_le_sum fun z' _ ↦ ?_
          have h2 : torusDist z z' ≤ 3 * (ZMod.torusSupDist z z' : ℝ) := by
            simpa using AbelianGauge.OddCover.torusDist_le_card_mul_torusSupDist z z'
          have hd : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
          calc Real.exp (γ * ZMod.torusSupDist z z') * blockMajorant _ _ S z z'
              ≤ Real.exp (γ * ZMod.torusSupDist z z') *
                  (Real.exp ϑ * Real.exp (-(ϑ * ZMod.torusSupDist z z')) * c) :=
                mul_le_mul_of_nonneg_left (hblock z z') (Real.exp_pos _).le
            _ = Real.exp ϑ * c * Real.exp (γ * ZMod.torusSupDist z z' -
                  ϑ * ZMod.torusSupDist z z') := by
                rw [sub_eq_add_neg, Real.exp_add]
                ring
            _ ≤ Real.exp ϑ * c * Real.exp (-((ϑ / 6) * torusDist z z')) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
                nlinarith [mul_le_mul_of_nonneg_right hγ hd, mul_le_mul_of_nonneg_left h2 hδ.le]
      _ = Real.exp ϑ * c * ∑ z', Real.exp (-((ϑ / 6) * torusDist z z')) := by rw [mul_sum]
      _ ≤ Real.exp ϑ * c * (2 / (1 - Real.exp (-(ϑ / 6)))) ^ Fintype.card (Fin 3) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le z hδ) (by positivity)
      _ = K := by rw [Fintype.card_fin, hKdef]; ring
  have h : weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦
      (ZMod.torusSupDist z z' : ℝ))
      (of (blockMajorant (fun x ↦ torusCoarse a R (π x + u))
        (fun x ↦ torusCoarse a R (π' x + u)) S)) ≤
        K.toNNReal := by
    refine weightedRowNorm_le_iff.2 fun z ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK, NNReal.coe_sum]
    refine le_of_eq_of_le (sum_congr rfl fun z' _ ↦ ?_) (hrow z)
    rw [NNReal.coe_mul, coe_expWeight, coe_nnnorm, of_apply,
      Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
  exact (NNReal.coe_le_coe.2 h).trans_eq (Real.coe_toNNReal _ hK)

end BlockNorm

/-! ### The zero-field objects -/

section ZeroField

/-- The link field of the zero connection is one. -/
theorem expLinkC_zero (q : ℝ) {Λ : Type*} :
    expLinkC q (0 : Λ → ℂ) = fun _ ↦ ((1 : Circle) : ℂ) := by
  funext l
  simp [expLinkC]

/-- The phases of a connection at which the phase map vanishes are one. -/
theorem expPhaseC_eq_one_of_eq_zero (q : ℝ) {Λ V : Type*} {τ : (Λ → ℂ) → V → ℂ} {A : Λ → ℂ}
    (h : τ A = 0) : expPhaseC q τ A = 1 := by
  funext v
  ext
  simp [coe_expPhaseC, h]

/-- The phases of the zero connection are one, for a linear phase map. -/
theorem expPhaseC_zero (q : ℝ) {Λ V : Type*} (τ : (Λ → ℂ) →ₗ[ℂ] (V → ℂ)) :
    expPhaseC q τ 0 = 1 := by
  funext v
  ext
  simp [coe_expPhaseC]

/-- The block mean with unit phases is `blockMean` with unit phases. -/
theorem blockMeanUnits_one_eq_blockMean {V B s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] (β : V → B) : blockMeanUnits (s := s) β 1 = blockMean β 1 := by
  rw [blockMean]
  congr 1
  funext v
  simp


/-- **The seam link field of the periodic character is one**: at `α = 0` the seam cochain
vanishes. -/
theorem exp_seam_zero {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ι → ℕ} {Λ : Type*}
    (f : Λ → CubicalCell (∀ i, ZMod (n i)) ι 1) :
    (fun b ↦ (Circle.exp (CubicalCochain.seam (n := n) (0 : Set.powersetCard ι 1 → ℝ) (f b)) :
      ℂ)) = 1 := by
  funext b
  rw [map_zero, Pi.zero_apply, Circle.exp_zero, Circle.coe_one, Pi.one_apply]

end ZeroField

/-! ### FBM1's zero-row constants -/

section ZeroRowConstant

/-- **For four spin components, `N_γ` in the Euclidean spinor norm is at most twice `N_γ` in the
component norm** (QED3.tex 31a47c5 l.7890–7892, `|v|_2 ≤ 2 |v|_c`;
`Matrix.weightedRowNorm_blockNorm_piEuclidean_le` at `√4 = 2`). -/
theorem weightedRowNorm_blockNorm_piEuclidean_le_two_mul {m n Y : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype Y] [DecidableEq Y] (w : Y → Y → ℝ≥0)
    (p : m × (Fin 2 ⊕ Fin 2) → Y) (q : n × (Fin 2 ⊕ Fin 2) → Y)
    (A : Matrix (m × (Fin 2 ⊕ Fin 2)) (n × (Fin 2 ⊕ Fin 2)) ℂ) :
    (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := m) (n := n)
        (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
      (weightedRowNorm w (of (blockNorm p q A)) : ℝ)) ≤
        2 * weightedRowNorm w (of (blockMajorant p q A)) := by
  have h4 : √(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, show ((2 + 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact (weightedRowNorm_blockNorm_piEuclidean_le w p q A).trans_eq (by rw [h4])

/-- **FBM1's zero-row constant** (QED3.tex 31a47c5 eq:zero-row-bounds l.7146–7161, `N_γ`
l.7139–7143 formed with the Euclidean spinor norm, l.7783, at every unitary character of
l.6427–6430): the rate `γd` and the constant `a'` satisfy eq:zero-row-bounds at FBM1's zero-field
blocked operators `F_y(0)` (the objects of FBM1 Proposition 6.1 at `A = 0`; `0 ≤ μ ≤ 1`) at every
character `χ_μ = e^{i α_μ}` ("uniform in `k, R`, the character, `μ`, and `y`", l.6956), over the
blocks translated by `t` (unit blocks of side `L^j` translated by `t j`, `L`-blocks of the coarse
torus by `t 1`; `t j = ⌊L^j/2⌋` are FBM1's centred blocks `{c : |c - L^j z|_∞ < L^j/2}` of
l.6884–6887, `t = 0` the carrier's cornered blocks). On the torus `(ℤ/L^k L N')³` the character is
the flat seam link field `e^{i α_μ}` (`CubicalCochain.seam`) on the links whose sites translated by
`t k + L^k t 1` cross `-1 → 0`, the boundaries of the translated `L`-blocks, and the means are at
phase one; the Hölder quotient `δ_{α,0}` of l.7131–7137 carries the seam transport of each pair
(`e^{i ∑_μ α_μ ⌊(x̂_μ + d_μ)/R⌋}`, `x̂ ∈ [0, R)` the representative of the translated first site,
`d` the shortest displacement to the second: the transport of FBM1's `χ`-quasi-periodic functions,
`U_0 = 1` on the covering lattice). At level zero `N_γ(F_y(0)⁻¹) ≤ a' (1 + |y|)⁻¹` with
invertibility, and the same bound in the kernel row norm `N_γ^ker` of l.7158–7161 of the kernel
`48 F_y(0)⁻¹` of `F_y(0)⁻¹` with respect to the chamber measure `dx = (a³/48) ∑` at `a = 1`
(l.6433–6437, l.6450–6452: the kernel of the identity is `48 a⁻³ δ`) — the weighted row norm of
the block norms, for the supremum over the entries `Matrix.normedAddCommGroup`, of the matrix of
`4 × 4` spin blocks `48 F_y(0)⁻¹(x, x')` (`Matrix.comp`) in the `ℓ² → ℓ²` operator norm
`Matrix.instL2OpNormedAddCommGroup`: the supremum of `|48 F_y(0)⁻¹(x, x')|_2` over the two
clusters),
and at every depth `k ≥ 1`, for `y ∈ ℝ` and `y = ∞`, invertibility, `N_γ(F_y(0)⁻¹) ≤ a'` and, for
every family of pairs with `d_X ≤ 1`, `N_γ(δ_{α,0} F_y(0)⁻¹) ≤ a'` at the Hölder exponent `αh`
(rows over the block of the first point). `N_γ` is the weighted row norm (`expWeight γd` of the
sup distance of the blocks) of the block norms (`Matrix.blockNorm`) for the `ℓ^∞(ℓ²)` operator
norm (`Matrix.piEuclideanOpNormedAddCommGroup`). For given `γd`, every `a' ≥ a₀` is one at every
translation (`exists_isZeroRowConstant`, `ChamberDirac/CharacterRowBounds`); larger constants
remain (`IsZeroRowConstant.mono_right`). At `α = 0` (the periodic character) the link field and
the transports are one (`exp_seam_zero`). -/
def IsZeroRowConstant (ρ : ℝ) (L : ℕ) [NeZero L] (αh γd a' : ℝ) (t : ℕ → ℕ) : Prop :=
  (∀ (N' : ℕ) [NeZero N'] (m : ℝ), 0 ≤ m → ∀ (y : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ),
    let β : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ 0) (L * N')
        (v.1 + fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))))
    let F : Matrix
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (fun b ↦ (Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) α
            ⟨b.site + fun _ ↦ (((t 0 + L ^ 0 * t 1 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))),
              b.dirs⟩) : ℂ)) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v ↦ torusCoarse L N' (β v + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * I) • (1 ⊗ₖ fromBlocks 0 1 1 0)
    IsUnit F ∧
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1)
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1) F⁻¹)) : ℝ)) ≤ a' * (1 + |y|)⁻¹ ∧
      (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
          Matrix.instL2OpNormedAddCommGroup;
        letI := Matrix.normedAddCommGroup
          (m := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (α := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm β β ((Matrix.comp _ _ (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm
            ((48 : ℂ) • F⁻¹)))) : ℝ)) ≤ a' * (1 + |y|)⁻¹) ∧
  (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
    ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
    let β₁ : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ k₀) (L * N')
        (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
    let F : (Bool × Bool → ℂ) → Matrix
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun c ↦ blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (fun b ↦ (Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ k₀ * (L * N')) α
          ⟨b.site + fun _ ↦ (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))),
            b.dirs⟩) : ℂ))
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ 1 * blockAverageUnits β₁ 1)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ 1 *
          blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
            torusCoarse L N' (z + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 *
          blockAverageUnits β₁ 1) c
    let P : (Bool × Bool → ℂ) → Prop := fun c ↦ IsUnit (F c) ∧
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1) (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (F c)⁻¹))) : ℝ)) ≤ a' ∧
      ∀ (Q : Type) [Fintype Q]
        (fst snd : Q → (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
        (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := Q)
            (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
            (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
          (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
              (ZMod.torusSupDist z z' : ℝ))
            (of (blockNorm (fun r : Q × (Fin 2 ⊕ Fin 2) ↦ β₁ (fst r.1))
              (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
              (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
                (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
                (fun q ↦ (Circle.exp (∑ μ, α (Set.powersetCard.ofSingleton μ) *
                  ((((((fst q).1 μ +
                    (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val : ℤ) +
                    ((snd q).1 μ - (fst q).1 μ).valMinAbs) /
                      ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)) * (F c)⁻¹)))) : ℝ)) ≤ a'
    (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
      P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ))

variable (ρ : ℝ)

/-- **A larger constant is a zero-row constant.** -/
theorem IsZeroRowConstant.mono_right {L : ℕ} [NeZero L] {αh γd a b : ℝ} {t : ℕ → ℕ}
    (h : IsZeroRowConstant ρ L αh γd a t) (hab : a ≤ b) : IsZeroRowConstant ρ L αh γd b t := by
  refine ⟨fun N' _ m hm0 y α ↦ ?_, fun N' k₀ _ hk₀ m hm0 hm1 α ↦ ?_⟩
  · obtain ⟨hU, hN, hK⟩ := h.1 N' m hm0 y α
    exact ⟨hU, hN.trans (mul_le_mul_of_nonneg_right hab (by positivity)),
      hK.trans (mul_le_mul_of_nonneg_right hab (by positivity))⟩
  · obtain ⟨hy, hinf⟩ := h.2 N' k₀ hk₀ m hm0 hm1 α
    exact ⟨fun y ↦ ⟨(hy y).1, (hy y).2.1.trans hab, fun Q _ fst snd hs ↦
      ((hy y).2.2 Q fst snd hs).trans hab⟩, ⟨hinf.1, hinf.2.1.trans hab, fun Q _ fst snd hs ↦
      (hinf.2.2 Q fst snd hs).trans hab⟩⟩

/-- **The zero-row constant at the periodic character, level zero** (`α = 0`, FBM1's
`f(c + R e_μ) = f(c)`: the seam link field is one, `exp_seam_zero`): the level-zero conjunct of
`IsZeroRowConstant` at the zero-field operator `D_1 + b_L Π_L(1) + i y γ₅` of the periodic torus. -/
theorem IsZeroRowConstant.periodic_levelZero {L : ℕ} [NeZero L] {αh γd a' : ℝ} {t : ℕ → ℕ}
    (h : IsZeroRowConstant ρ L αh γd a' t) (N' : ℕ) [NeZero N'] (m : ℝ) (hm : 0 ≤ m) (y : ℝ) :
    let β : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ 0) (L * N')
        (v.1 + fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))))
    let F : Matrix
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          1 + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v ↦ torusCoarse L N' (β v + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * I) • (1 ⊗ₖ fromBlocks 0 1 1 0)
    IsUnit F ∧
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1)
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1) F⁻¹)) : ℝ)) ≤ a' * (1 + |y|)⁻¹ ∧
      (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
          Matrix.instL2OpNormedAddCommGroup;
        letI := Matrix.normedAddCommGroup
          (m := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (α := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm β β ((Matrix.comp _ _ (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm
            ((48 : ℂ) • F⁻¹)))) : ℝ)) ≤ a' * (1 + |y|)⁻¹ := by
  have h0 := h.1 N' m hm y 0
  simp only [map_zero, Pi.zero_apply, Circle.exp_zero, Circle.coe_one] at h0
  exact h0

/-- **The zero-row constant at the periodic character, depth `k₀ ≥ 1`** (`α = 0`: the seam link
field and the seam transports are one, `exp_seam_zero`): the depth conjunct of `IsZeroRowConstant`
at the zero-field blocked operators of the periodic torus, with `δ_{α,0}` at unit transports. -/
theorem IsZeroRowConstant.periodic_pos_level {L : ℕ} [NeZero L] {αh γd a' : ℝ} {t : ℕ → ℕ}
    (h : IsZeroRowConstant ρ L αh γd a' t) (N' k₀ : ℕ) [NeZero N'] (hk₀ : 1 ≤ k₀) (m : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / (L ^ k₀ : ℕ)) :
    let β₁ : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ k₀) (L * N')
        (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
    let F : (Bool × Bool → ℂ) → Matrix
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun c ↦ blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ 1 * blockAverageUnits β₁ 1)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ 1 *
          blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
            torusCoarse L N' (z + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 *
          blockAverageUnits β₁ 1) c
    let P : (Bool × Bool → ℂ) → Prop := fun c ↦ IsUnit (F c) ∧
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1) (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (F c)⁻¹))) : ℝ)) ≤ a' ∧
      ∀ (Q : Type) [Fintype Q]
        (fst snd : Q → (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
        (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := Q)
            (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
            (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
          (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
              (ZMod.torusSupDist z z' : ℝ))
            (of (blockNorm (fun r : Q × (Fin 2 ⊕ Fin 2) ↦ β₁ (fst r.1))
              (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
              (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
                (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
                (1 : Q → ℂ) * (F c)⁻¹)))) : ℝ)) ≤ a'
    (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
      P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ) := by
  have h0 := h.2 N' k₀ hk₀ m hm0 hm1 0
  simp only [map_zero, Pi.zero_apply, Circle.exp_zero, Circle.coe_one, zero_mul,
    Finset.sum_const_zero] at h0
  exact h0

end ZeroRowConstant

/-! ### FBM1's fermion threshold -/

section Threshold

/-- **FBM1's fermion threshold** `M_F` (QED3.tex 31a47c5 l.20907–20910):
`M_F = max {4L + 1, (108 π C_V a')², 108 π C_V a' e^{27 κ'}}`. -/
def fermionThreshold (L CV a κ' : ℝ) : ℝ :=
  max (4 * L + 1)
    (max ((108 * Real.pi * CV * a) ^ 2) (108 * Real.pi * CV * a * Real.exp (27 * κ')))

/-- **FBM1's fermion threshold dominates a threshold `M₀ e^{27 κ_w}`** once `a'` is at least
`M₀ / (108 π C_V)` (QED3.tex 31a47c5 l.20907–20918: `M ≥ M_F` with `κ' ≥ κ_w`). -/
theorem mul_exp_le_of_fermionThreshold_le {L CV a M₀ κw κ' M : ℝ} (hCV : 0 < CV) (ha : 0 ≤ a)
    (haM : M₀ / (108 * Real.pi * CV) ≤ a) (hκ : κw ≤ κ')
    (hM : fermionThreshold L CV a κ' ≤ M) : M₀ * Real.exp (27 * κw) ≤ M := by
  have hP : 0 < 108 * Real.pi * CV := by positivity
  have h1 : M₀ ≤ 108 * Real.pi * CV * a := by rwa [div_le_iff₀ hP, mul_comm] at haM
  calc M₀ * Real.exp (27 * κw) ≤ 108 * Real.pi * CV * a * Real.exp (27 * κw) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ 108 * Real.pi * CV * a * Real.exp (27 * κ') :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ ≤ fermionThreshold L CV a κ' := (le_max_right _ _).trans' (le_max_right _ _)
    _ ≤ M := hM

/-- **FBM1's fermion threshold is monotone in `a'`** (for `C_V ≥ 0`, `0 ≤ a ≤ b`). -/
theorem fermionThreshold_mono {L CV a b κ' : ℝ} (hCV : 0 ≤ CV) (ha : 0 ≤ a) (hab : a ≤ b) :
    fermionThreshold L CV a κ' ≤ fermionThreshold L CV b κ' := by
  have h1 : 108 * Real.pi * CV * a ≤ 108 * Real.pi * CV * b :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  have h0 : 0 ≤ 108 * Real.pi * CV * a := by positivity
  refine max_le_max le_rfl (max_le_max (pow_le_pow_left₀ h0 h1 2) ?_)
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- **FBM1's fermion threshold is at most a constant times `e^{27 κ'}`** for `κ' ≥ 0`. -/
theorem fermionThreshold_le_mul_exp (L CV a : ℝ) {κ' : ℝ} (hκ' : 0 ≤ κ') :
    fermionThreshold L CV a κ' ≤ max (4 * L + 1)
      (max ((108 * Real.pi * CV * a) ^ 2) (108 * Real.pi * CV * a)) * Real.exp (27 * κ') := by
  set M := max (4 * L + 1) (max ((108 * Real.pi * CV * a) ^ 2) (108 * Real.pi * CV * a))
  have hM : 0 ≤ M := (sq_nonneg _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have he : 1 ≤ Real.exp (27 * κ') := Real.one_le_exp (by positivity)
  have hMe : M ≤ M * Real.exp (27 * κ') := le_mul_of_one_le_right hM he
  refine max_le ((le_max_left _ _).trans hMe) (max_le
    (((le_max_left _ _).trans (le_max_right _ _)).trans hMe) ?_)
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (Real.exp_pos _).le

end Threshold

end AffineSignedPerm
