/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincare
public import GibbsMeasure.Model.LatticeGauge.AxialGauge
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomas
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The covariant block Laplacian of a small gauge field is bounded below

Let the torus `(ℤ/LN)^ι` (`d = #ι` directions) be divided into the blocks of side `L` of
`torusBlockIndex`, and let a matter field `φ` take values in a complex Hilbert space `H` (the
fibre), transported by a gauge field `U` with values in the unitaries of `H →L[ℂ] H`.

**Objects.**
* `torusBlockSite L N z i`: the site `L z + i` at position `i : ι → Fin L` in the block `z`;
  `torusBlockChart` identifies the torus with blocks times positions, so that sums over the torus
  are sums over blocks of sums over the box `ι → Fin L` (`sum_eq_sum_sum_torusBlockSite`).
* `covariantEnergy e S U φ`: the energy `∑ ‖U(x, μ) φ (x + e μ) - φ x‖ ^ 2` of the bonds
  `x → x + e μ` of a bond set `S`, on any lattice; more bonds give more energy
  (`covariantEnergy_le_covariantEnergy`). `innerBlockEnergy φ`, `covariantInnerBlockEnergy U φ`:
  the free and covariant energies of the bonds inside the blocks of the torus; the Neumann energy
  of a domain that is a union of blocks, and the energy of the torus, are at least these.
* `torusBlockMean φ`: the average of `φ` over the block of each site.
* `torusBlockTransport o U x`: the transport along the axial contour (order `o`) from the centre
  of the block of `x` to `x`; `covariantBlockMean o U φ x`: the covariant block average, the
  average of the transported values over the block, transported back to `x`. These are gauge
  covariant (`torusBlockTransport_gaugeTransform`, `covariantBlockMean_gaugeTransform`), and the
  energy is gauge invariant (`covariantEnergy_gaugeTransform`).

**Results.**
* `sum_norm_sub_torusBlockMean_sq_le`: the block Poincaré inequality
  `∑_x ‖φ x - (Pφ) x‖ ^ 2 ≤ (d / 2) L ^ 2 innerBlockEnergy φ` (`Pφ` the block average), from
  `sum_norm_sub_mean_sq_le_boxEnergy` on each block.
* `norm_sub_one_le_of_torusBlockTransport_eq_one`: in the axial gauge of the blocks, if every
  plaquette holonomy is within `δ` of `1`, every link inside a block is within `d L δ` of `1`.
  The axial contours to `x` and to `x + e μ` differ by one step moved past the steps of the
  directions after `μ` (discrete non-abelian Stokes, `norm_pathHolonomy_cons_sub_append_le`).
* `mul_sum_norm_sq_le_covariantInnerBlockEnergy`: **the lower bound**. For `a ≥ 0`,
  `0 < θ ≤ 1` and plaquettes within `δ` of `1`,

    `((1 - θ) min (2 / d, a) - (θ⁻¹ - 1) d ^ 3 (L ^ 2 δ) ^ 2) ∑ ‖φ‖ ^ 2`
      `≤ L ^ 2 covariantInnerBlockEnergy U φ + a ∑ ‖covariantBlockMean o U φ‖ ^ 2`.

  On the lattice of spacing `η = 1 / L` (blocks of unit size) the right side is the quadratic
  form of `-Δ_U^η + a P(U)` on the bonds inside the blocks. For small fields,
  `‖U(∂p) - 1‖ ≤ ε₀ η ^ 2`, the error is `(θ⁻¹ - 1) d ^ 3 ε₀ ^ 2`: the bound is uniform in `L`,
  `N` and the field. With `θ = 1 / 2` it is `min (2 / d, a) / 4` once
  `d ^ 3 ε₀ ^ 2 ≤ min (2 / d, a) / 4`. Proof: pass to the axial gauge
  (`exists_torusBlockAxialGauge`), where the covariant block average is the block average; bound
  the links by the previous item and compare with the free energy; conclude by the block Poincaré
  inequality and Pythagoras for the block average.

**Green functions** (fibre `ℂ^n`, `n` colours). `covariantDiffMatrix e S U` and
`torusBlockSumMatrix L N o U` are the covariant difference along the bonds `S` and the covariant
block sum as matrices, and `covariantBlockOperator S o U a = L ^ 2 Dᴴ D + (a / L ^ d) Qᴴ Q` is
Hermitian (`isHermitian_covariantBlockOperator`) with quadratic form
`L ^ 2 covariantEnergy + a ∑ ‖covariantBlockMean‖ ^ 2`
(`re_star_dotProduct_covariantBlockOperator_mulVec`): on the lattice of spacing `η = 1 / L` it
is `-Δ_U^η + a P(U)` with the bonds of `S`, e.g. all bonds of the torus, or the bonds inside the
blocks and inside a domain that is a union of blocks.
* `mul_re_dotProduct_le_re_dotProduct_covariantBlockOperator_mulVec`: the lower bound above, for
  every `S` containing the bonds inside the blocks.
* `covariantBlockOperator_green_bounds`: for a lower bound `γ > 0`, `G = B⁻¹` and `∇ = L D`,
  `‖G v‖ ≤ γ⁻¹ ‖v‖`, `‖∇ G v‖ ^ 2 ≤ γ⁻¹ ‖v‖ ^ 2`, `‖G ∇ᴴ w‖ ^ 2 ≤ γ⁻¹ ‖w‖ ^ 2`,
  `‖∇ G ∇ᴴ w‖ ≤ ‖w‖`.
* `norm_star_dotProduct_inv_covariantBlockOperator_mulVec_le`: localized `L²` decay,
  `‖⟨g, (B + t)⁻¹ f⟩‖ ≤ (γ + Re t - s₀)⁻¹ exp (-ε₀ D / L) ‖g‖ ‖f‖` for supports at lattice
  distance `D` (`torusDist`), with `s₀` independent of `L`, `N` and `U`: the second-order
  Combes–Thomas estimate (`Matrix.norm_star_dotProduct_inv_add_smul_one_mulVec_le_of_isHermitian`)
  with the error bound `sum_cosh_sub_one_mul_norm_covariantBlockOperator_apply_le` and
  `sq_mul_cosh_div_sub_one_le`.

* `norm_star_dotProduct_covariantDiffMatrix_inv_covariantBlockOperator_mulVec_le`,
  `norm_star_dotProduct_inv_covariantBlockOperator_mulVec_conjTranspose_mulVec_le`,
  `norm_star_dotProduct_covariantDiffMatrix_inv_covariantBlockOperator_mulVec_conjTranspose_le`:
  **localized `L²` decay of `∇ G`, `G ∇ᴴ` and `∇ G ∇ᴴ`**, with the rate `ε₀` per unit of physical
  length and constants `(16 / γ + 32 η² / γ²)^{1/2}` and `√8 (1 + 2 η² / γ)`,
  `η² = d (ε₀ e^{ε₀})²`, once `s₀ ≤ γ / 4`; nothing depends on `L`, `N` or the field. Proof: the
  weighted energy estimate `Matrix.norm_star_dotProduct_mulVec_inv_mulVec_le_of_exp_conj` with the
  weight `e^{(ε₀ / L) dist(·, supp f)}`, whose commutator with `∇` is at most `η`
  (`re_star_dotProduct_covariantDiffMatrix_exp_conj_sub_le`).

Not proved here: the pointwise and Hölder bounds of the Green function and of its covariant
difference uniform in the lattice spacing (CMP 89 (1.9)–(1.12), Lemmas 2.2 and 2.4).

## References

* T. Bałaban, *Regularity and decay of lattice Green's functions*, Comm. Math. Phys. 89 (1983),
  (1.8), (2.27)–(2.28): the lower bound `-Δ^{η,N}_{A,Ω} + a P_k(A) ≥ γ₀`, for regular fields `A`;
  Lemma 2.1 (2.15): the `L²` bounds; Corollary 2.3 (2.30): the `L²` decay of `G`, `∇ G`, `G ∇*`
  and `∇ G ∇*`.
  Here the regular fields are the small fields of plaquette deviation `ε₀ η ^ 2`, the class of
  T. Bałaban, Comm. Math. Phys. 109 (1987), (1.2), and the constant is explicit.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N]

/-! ### The block chart of the torus -/

/-- The site `L z + i` of the torus `(ℤ/LN)^ι` at position `i` in the block `z` of side `L`,
counted from the corner of the block. -/
def torusBlockSite (L N : ℕ) (z : ι → ZMod N) (i : ι → Fin L) : ι → ZMod (L * N) :=
  fun μ ↦ ((L * (z μ).val + i μ : ℕ) : ZMod (L * N))

/-- The position `x mod L` of a site of the torus in its block. -/
def torusBlockPos (L N : ℕ) [NeZero L] (x : ι → ZMod (L * N)) : ι → Fin L :=
  fun μ ↦ ⟨(x μ).val % L, Nat.mod_lt _ (NeZero.pos L)⟩

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
theorem val_torusBlockSite (z : ι → ZMod N) (i : ι → Fin L) (μ : ι) :
    (torusBlockSite L N z i μ).val = L * (z μ).val + i μ := by
  refine ZMod.val_natCast_of_lt ?_
  have hz := (z μ).val_lt
  have hi := (i μ).2
  calc L * (z μ).val + i μ < L * (z μ).val + L := by omega
    _ = L * ((z μ).val + 1) := by ring
    _ ≤ L * N := Nat.mul_le_mul_left _ hz

omit [Fintype ι] [DecidableEq ι] in
theorem torusBlockIndex_torusBlockSite (z : ι → ZMod N) (i : ι → Fin L) :
    torusBlockIndex L N (torusBlockSite L N z i) = z := by
  funext μ
  simp only [torusBlockIndex, val_torusBlockSite]
  rw [Nat.mul_add_div (NeZero.pos L), Nat.div_eq_of_lt (i μ).2, add_zero, ZMod.natCast_zmod_val]

omit [Fintype ι] [DecidableEq ι] in
theorem torusBlockPos_torusBlockSite (z : ι → ZMod N) (i : ι → Fin L) :
    torusBlockPos L N (torusBlockSite L N z i) = i := by
  funext μ
  ext
  simp only [torusBlockPos, val_torusBlockSite]
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (i μ).2]

omit [Fintype ι] [DecidableEq ι] in
theorem torusBlockSite_torusBlockIndex_torusBlockPos (x : ι → ZMod (L * N)) :
    torusBlockSite L N (torusBlockIndex L N x) (torusBlockPos L N x) = x := by
  funext μ
  simp only [torusBlockSite, val_torusBlockIndex, torusBlockPos]
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
theorem val_mod_torusBlockSite (z : ι → ZMod N) (i : ι → Fin L) (μ : ι) :
    (torusBlockSite L N z i μ).val % L = i μ := by
  rw [val_torusBlockSite, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (i μ).2]

variable (L N) in
/-- **The block chart**: a site of the torus is its block and its position in the block. -/
def torusBlockChart : (ι → ZMod (L * N)) ≃ (ι → ZMod N) × (ι → Fin L) where
  toFun x := (torusBlockIndex L N x, torusBlockPos L N x)
  invFun p := torusBlockSite L N p.1 p.2
  left_inv x := torusBlockSite_torusBlockIndex_torusBlockPos x
  right_inv p := Prod.ext (torusBlockIndex_torusBlockSite p.1 p.2)
    (torusBlockPos_torusBlockSite p.1 p.2)

/-- Sums over the torus are sums over the blocks of sums over the positions. -/
theorem sum_eq_sum_sum_torusBlockSite {M : Type*} [AddCommMonoid M]
    (F : (ι → ZMod (L * N)) → M) :
    ∑ x, F x = ∑ z, ∑ i, F (torusBlockSite L N z i) := by
  rw [← (torusBlockChart L N).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] [NeZero L] in
/-- A step inside a block. -/
theorem torusBlockSite_add_single (z : ι → ZMod N) (i : ι → Fin L) {μ : ι}
    (h : (i μ : ℕ) + 1 < L) :
    torusBlockSite L N z i + Pi.single μ 1 = torusBlockSite L N z (update i μ ⟨i μ + 1, h⟩) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [Pi.add_apply, torusBlockSite, Pi.single_eq_same, update_self]
    push_cast
    ring
  · simp [torusBlockSite, hν]

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
/-- The offset of a site from the centre of its block is its position minus `⌊L / 2⌋`. -/
theorem torusBlockOffset_torusBlockSite (z : ι → ZMod N) (i : ι → Fin L) :
    torusBlockOffset L N (torusBlockSite L N z i) = fun μ ↦ (i μ : ℤ) - (L / 2 : ℕ) := by
  funext μ
  simp only [torusBlockOffset, val_mod_torusBlockSite]

/-! ### Block averages and the block Poincaré inequality -/

section Flat

/-- The average of `φ` over the block of side `L` of each site. -/
noncomputable def torusBlockMean {H : Type*} [AddCommGroup H] [Module ℝ H] (L N : ℕ) [NeZero L]
    [NeZero N] (φ : (ι → ZMod (L * N)) → H) (x : ι → ZMod (L * N)) : H :=
  (Fintype.card (ι → Fin L) : ℝ)⁻¹ • ∑ i, φ (torusBlockSite L N (torusBlockIndex L N x) i)

/-- The energy `∑ ‖φ (x + e μ) - φ x‖ ^ 2` of the bonds `x → x + e μ` inside the blocks of side
`L`. -/
noncomputable def innerBlockEnergy {H : Type*} [SeminormedAddCommGroup H] (L N : ℕ) [NeZero L]
    [NeZero N] (φ : (ι → ZMod (L * N)) → H) : ℝ :=
  ∑ x, ∑ μ, if (x μ).val % L + 1 < L then ‖φ (x + Pi.single μ 1) - φ x‖ ^ 2 else 0

theorem torusBlockMean_torusBlockSite {H : Type*} [AddCommGroup H] [Module ℝ H]
    (φ : (ι → ZMod (L * N)) → H) (z : ι → ZMod N) (i : ι → Fin L) :
    torusBlockMean L N φ (torusBlockSite L N z i) =
      (Fintype.card (ι → Fin L) : ℝ)⁻¹ • ∑ j, φ (torusBlockSite L N z j) := by
  rw [torusBlockMean, torusBlockIndex_torusBlockSite]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- The inner energy is the sum over the blocks of the energies of the boxes. -/
theorem innerBlockEnergy_eq_sum_boxEnergy (φ : (ι → ZMod (L * N)) → H) :
    innerBlockEnergy L N φ = ∑ z, ∑ μ, boxEnergy μ fun i ↦ φ (torusBlockSite L N z i) := by
  rw [innerBlockEnergy, sum_eq_sum_sum_torusBlockSite]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [boxEnergy]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [val_mod_torusBlockSite]
  by_cases h : (i μ : ℕ) + 1 < L
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    rw [torusBlockSite_add_single z i h]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

/-- **The block Poincaré inequality**:
`∑_x ‖φ x - (Pφ) x‖ ^ 2 ≤ (d / 2) L ^ 2 innerBlockEnergy φ`, `Pφ` the block average. -/
theorem sum_norm_sub_torusBlockMean_sq_le (φ : (ι → ZMod (L * N)) → H) :
    ∑ x, ‖φ x - torusBlockMean L N φ x‖ ^ 2 ≤
      Fintype.card ι / 2 * L ^ 2 * innerBlockEnergy L N φ := by
  rw [innerBlockEnergy_eq_sum_boxEnergy, sum_eq_sum_sum_torusBlockSite, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  simp only [torusBlockMean_torusBlockSite]
  exact sum_norm_sub_mean_sq_le_boxEnergy fun i ↦ φ (torusBlockSite L N z i)

/-- **Pythagoras for the block average**: `∑ ‖φ‖ ^ 2 = ∑ ‖φ - Pφ‖ ^ 2 + ∑ ‖Pφ‖ ^ 2`. -/
theorem sum_norm_sq_eq_sum_norm_sub_torusBlockMean_sq_add (φ : (ι → ZMod (L * N)) → H) :
    ∑ x, ‖φ x‖ ^ 2 =
      ∑ x, ‖φ x - torusBlockMean L N φ x‖ ^ 2 + ∑ x, ‖torusBlockMean L N φ x‖ ^ 2 := by
  simp only [sum_eq_sum_sum_torusBlockSite (fun x ↦ ‖φ x‖ ^ 2),
    sum_eq_sum_sum_torusBlockSite (fun x ↦ ‖φ x - torusBlockMean L N φ x‖ ^ 2),
    sum_eq_sum_sum_torusBlockSite (fun x ↦ ‖torusBlockMean L N φ x‖ ^ 2), ← sum_add_distrib,
    torusBlockMean_torusBlockSite, sum_const, card_univ, nsmul_eq_mul]
  refine sum_congr rfl fun z _ ↦ ?_
  exact sum_norm_sq_eq_sum_norm_sub_sq_add fun i ↦ φ (torusBlockSite L N z i)

end Flat

/-! ### Transports along the axial contours of the blocks -/

section Transport

variable {G : Type*} [Group G]

/-- The transport along the axial contour (in the order `o`) from the centre of the block of `x`
to `x`. -/
def torusBlockTransport (o : List ι) (U : LatticeLink (ι → ZMod (L * N)) ι → G)
    (x : ι → ZMod (L * N)) : G :=
  pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
    (axialWord o (torusBlockOffset L N x))

omit [Fintype ι] in
theorem pathEnd_torusBlockTransport [Finite ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (x : ι → ZMod (L * N)) :
    pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = x := by
  have := Fintype.ofFinite ι
  rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
  exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x

omit [Fintype ι] in
/-- **Gauge covariance of the block transport**: it is conjugated by the frames at the centre of
the block and at the site. -/
theorem torusBlockTransport_gaugeTransform [Finite ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (u : (ι → ZMod (L * N)) → G) (U : LatticeLink (ι → ZMod (L * N)) ι → G)
    (x : ι → ZMod (L * N)) :
    torusBlockTransport o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) x =
      u (torusBlockCenter L N (torusBlockIndex L N x)) * torusBlockTransport o U x * (u x)⁻¹ := by
  rw [torusBlockTransport, pathHolonomy_gaugeTransform, pathEnd_torusBlockTransport ho ho']
  rfl

end Transport

/-! ### Covariant energies and block averages -/

section Covariant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **covariant energy** `∑ ‖U(x, μ) φ (x + e μ) - φ x‖ ^ 2` of the bonds `x → x + e μ`,
`S x μ`, of a lattice `X` with unit steps `e`, for a gauge field with values in the unitaries
of `H`. -/
noncomputable def covariantEnergy {X : Type*} [Add X] [Fintype X] (e : ι → X)
    (S : X → ι → Prop) [∀ x μ, Decidable (S x μ)] (U : LatticeLink X ι → unitary (H →L[ℂ] H))
    (φ : X → H) : ℝ :=
  ∑ x, ∑ μ, if S x μ then ‖(U ⟨x, μ⟩ : H →L[ℂ] H) (φ (x + e μ)) - φ x‖ ^ 2 else 0

/-- The covariant energy of the bonds inside the blocks of side `L` of the torus. -/
noncomputable def covariantInnerBlockEnergy (L N : ℕ) [NeZero L] [NeZero N]
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (H →L[ℂ] H))
    (φ : (ι → ZMod (L * N)) → H) : ℝ :=
  covariantEnergy (Pi.single · 1) (fun x μ ↦ (x μ).val % L + 1 < L) U φ

omit [DecidableEq ι] in
/-- More bonds, more energy. -/
theorem covariantEnergy_le_covariantEnergy {X : Type*} [Add X] [Fintype X] (e : ι → X)
    {S S' : X → ι → Prop} [∀ x μ, Decidable (S x μ)] [∀ x μ, Decidable (S' x μ)]
    (h : ∀ x μ, S x μ → S' x μ) (U : LatticeLink X ι → unitary (H →L[ℂ] H)) (φ : X → H) :
    covariantEnergy e S U φ ≤ covariantEnergy e S' U φ :=
  sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ by
    by_cases hS : S x μ
    · simp [hS, h x μ hS]
    · simp only [hS, ↓reduceIte]
      split_ifs <;> positivity

/-- The **covariant block average**: the values of `φ` on the block of `x`, transported to the
centre of the block along the axial contours, averaged, and transported back to `x`. -/
noncomputable def covariantBlockMean (L N : ℕ) [NeZero L] [NeZero N] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (H →L[ℂ] H))
    (φ : (ι → ZMod (L * N)) → H) (x : ι → ZMod (L * N)) : H :=
  ((torusBlockTransport o U x)⁻¹ : unitary (H →L[ℂ] H)).1
    (torusBlockMean L N
      (fun y ↦ ((torusBlockTransport o U y : unitary (H →L[ℂ] H)) : H →L[ℂ] H) (φ y)) x)

theorem coe_unitary_mul_apply (g h : unitary (H →L[ℂ] H)) (v : H) :
    ((g * h : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v = (g : H →L[ℂ] H) ((h : H →L[ℂ] H) v) :=
  rfl

theorem coe_unitary_inv_apply_apply (g : unitary (H →L[ℂ] H)) (v : H) :
    ((g⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((g : H →L[ℂ] H) v) = v := by
  rw [← coe_unitary_mul_apply, inv_mul_cancel]
  rfl

theorem coe_unitary_apply_inv_apply (g : unitary (H →L[ℂ] H)) (v : H) :
    (g : H →L[ℂ] H) (((g⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v) = v := by
  rw [← coe_unitary_mul_apply, mul_inv_cancel]
  rfl

omit [DecidableEq ι] in
/-- **Gauge invariance of the covariant energy.** -/
theorem covariantEnergy_gaugeTransform {X : Type*} [Add X] [Fintype X] (e : ι → X)
    (S : X → ι → Prop) [∀ x μ, Decidable (S x μ)] (u : X → unitary (H →L[ℂ] H))
    (U : LatticeLink X ι → unitary (H →L[ℂ] H)) (φ : X → H) :
    covariantEnergy e S (gaugeTransform LatticeLink.site (LatticeLink.target e) u U)
        (fun x ↦ (u x : H →L[ℂ] H) (φ x)) = covariantEnergy e S U φ := by
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ ?_
  split_ifs
  · congr 1
    have h : ((gaugeTransform LatticeLink.site (LatticeLink.target e) u U ⟨x, μ⟩ :
        unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((u (x + e μ) : H →L[ℂ] H) (φ (x + e μ))) -
          (u x : H →L[ℂ] H) (φ x) =
        (u x : H →L[ℂ] H) ((U ⟨x, μ⟩ : H →L[ℂ] H) (φ (x + e μ)) - φ x) := by
      simp only [gaugeTransform_apply, LatticeLink.target_mk, coe_unitary_mul_apply,
        coe_unitary_inv_apply_apply, map_sub]
    rw [h, Unitary.norm_map]
  · rfl

/-- **Gauge covariance of the covariant block average.** -/
theorem covariantBlockMean_gaugeTransform {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (u : (ι → ZMod (L * N)) → unitary (H →L[ℂ] H))
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (H →L[ℂ] H)) (φ : (ι → ZMod (L * N)) → H)
    (x : ι → ZMod (L * N)) :
    covariantBlockMean L N o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        (fun y ↦ (u y : H →L[ℂ] H) (φ y)) x =
      (u x : H →L[ℂ] H) (covariantBlockMean L N o U φ x) := by
  set c := torusBlockCenter L N (torusBlockIndex L N x)
  have hmean : torusBlockMean L N (fun y ↦ ((torusBlockTransport o
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) y :
        unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((u y : H →L[ℂ] H) (φ y))) x =
      (u c : H →L[ℂ] H) (torusBlockMean L N
        (fun y ↦ ((torusBlockTransport o U y : unitary (H →L[ℂ] H)) : H →L[ℂ] H) (φ y)) x) := by
    simp only [torusBlockMean, ContinuousLinearMap.map_smul_of_tower, map_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [torusBlockTransport_gaugeTransform ho ho', torusBlockIndex_torusBlockSite,
      coe_unitary_mul_apply, coe_unitary_mul_apply, coe_unitary_inv_apply_apply]
  rw [covariantBlockMean, hmean, torusBlockTransport_gaugeTransform ho ho', mul_inv_rev,
    mul_inv_rev, inv_inv, coe_unitary_mul_apply, coe_unitary_mul_apply,
    coe_unitary_inv_apply_apply]
  rfl

/-- The covariant block average in terms of the block sums of the transported values:
`∑_x ‖P φ x‖ ^ 2 = L^{-d} ∑_z ‖∑_{x ∈ z} T(x) φ(x)‖ ^ 2`. -/
theorem sum_norm_covariantBlockMean_sq (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (H →L[ℂ] H)) (φ : (ι → ZMod (L * N)) → H) :
    ∑ x, ‖covariantBlockMean L N o U φ x‖ ^ 2 = (Fintype.card (ι → Fin L) : ℝ)⁻¹ *
      ∑ z, ‖∑ i, ((torusBlockTransport o U (torusBlockSite L N z i) : unitary (H →L[ℂ] H)) :
        H →L[ℂ] H) (φ (torusBlockSite L N z i))‖ ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card (ι → Fin L) := by
    have : Nonempty (ι → Fin L) := ⟨fun _ ↦ ⟨0, NeZero.pos L⟩⟩
    exact_mod_cast Fintype.card_pos
  rw [sum_eq_sum_sum_torusBlockSite, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [covariantBlockMean, torusBlockMean_torusBlockSite, Unitary.norm_map, norm_smul,
    norm_inv, Real.norm_natCast, mul_pow, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- In the axial gauge of the blocks the covariant block average is the block average. -/
theorem covariantBlockMean_eq_torusBlockMean {o : List ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → unitary (H →L[ℂ] H)}
    (hT : ∀ x, torusBlockTransport o U x = 1) (φ : (ι → ZMod (L * N)) → H) :
    covariantBlockMean L N o U φ = torusBlockMean L N φ := by
  funext x
  simp only [covariantBlockMean, hT, inv_one]
  rfl

end Covariant

/-! ### Links in the axial gauge of a small field -/

section AxialLink

variable {A : Type*} [CStarAlgebra A] [LinearOrder ι]

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] [NeZero L] in
theorem natAbs_torusBlockOffset_torusBlockSite_le (z : ι → ZMod N) (i : ι → Fin L) (ν : ι) :
    (torusBlockOffset L N (torusBlockSite L N z i) ν).natAbs ≤ L := by
  rw [torusBlockOffset_torusBlockSite]
  dsimp only
  have h1 := (i ν).2
  have h2 : L / 2 ≤ L := Nat.div_le_self L 2
  omega

/-- **Links inside the blocks in the axial gauge.** If the transport along every axial contour
from the centre of a block is `1` and every plaquette holonomy is within `δ` of `1`, then every
link inside a block is within `d L δ` of `1`. -/
theorem norm_sub_one_le_of_torusBlockTransport_eq_one {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A} {δ : ℝ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) (hδ : 0 ≤ δ)
    (hT : ∀ x, torusBlockTransport o U x = 1) {x : ι → ZMod (L * N)} {μ : ι}
    (hx : (x μ).val % L + 1 < L) :
    ‖((U ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ Fintype.card ι * L * δ := by
  set e : ι → ι → ZMod (L * N) := (Pi.single · 1)
  set z := torusBlockIndex L N x
  set i := torusBlockPos L N x
  have hxi : torusBlockSite L N z i = x := torusBlockSite_torusBlockIndex_torusBlockPos x
  have h : (i μ : ℕ) + 1 < L := hx
  set i' := update i μ ⟨i μ + 1, h⟩
  set c := torusBlockCenter L N z
  have hn : torusBlockOffset L N x = fun ν ↦ (i ν : ℤ) - (L / 2 : ℕ) := by
    conv_lhs => rw [← hxi]
    exact torusBlockOffset_torusBlockSite z i
  set n := torusBlockOffset L N x
  have hn' : torusBlockOffset L N (torusBlockSite L N z i') = n + Pi.single μ (1 : ℤ) := by
    rw [hn, torusBlockOffset_torusBlockSite]
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp [i']
      ring
    · simp [i', hν]
  have hTx : pathHolonomy e U c (axialWord o n) = 1 := hT x
  have hTx' : pathHolonomy e U c (axialWord o (n + Pi.single μ (1 : ℤ))) = 1 := by
    have := hT (torusBlockSite L N z i')
    rwa [torusBlockTransport, torusBlockIndex_torusBlockSite, hn'] at this
  have hend : pathEnd e c (axialWord o n) = x := pathEnd_torusBlockTransport ho ho' x
  have hlink : pathHolonomy e U c (axialWord o n ++ [(μ, true)]) = U ⟨x, μ⟩ := by
    rw [pathHolonomy_append, hTx, one_mul, hend, pathHolonomy_singleton]
    rfl
  obtain ⟨o₁, o₂, rfl⟩ := List.mem_iff_append.1 (ho' μ)
  have hμ : μ ∉ o₁ ++ o₂ := (List.nodup_cons.1 (List.nodup_middle.1 ho)).1
  have hμ₁ : ∀ ν ∈ o₁, n ν = (n + Pi.single μ (1 : ℤ) : ι → ℤ) ν := fun ν hν ↦ by
    have : ν ≠ μ := fun h ↦ hμ (h ▸ List.mem_append_left _ hν)
    simp [this]
  have hμ₂ : ∀ ν ∈ o₂, n ν = (n + Pi.single μ (1 : ℤ) : ι → ℤ) ν := fun ν hν ↦ by
    have : ν ≠ μ := fun h ↦ hμ (h ▸ List.mem_append_right _ hν)
    simp [this]
  set W₁ := axialWord o₁ n
  set W₂ := axialWord o₂ n
  set R := List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ))
  have hsplit : ∀ m : ι → ℤ, axialWord (o₁ ++ μ :: o₂) m = axialWord o₁ m ++
      (List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ)) ++ axialWord o₂ m) := fun m ↦ by
    rw [axialWord_append]
    rfl
  -- the contour to `x + e μ`, with the step along `μ` inserted before the directions after `μ`
  have hB : pathHolonomy e U c (W₁ ++ R ++ (μ, true) :: W₂) = 1 := by
    rw [← hTx', hsplit, ← axialWord_congr hμ₁, ← axialWord_congr hμ₂]
    simp only [Pi.add_apply, Pi.single_eq_same]
    rcases le_or_gt 0 (n μ) with hnμ | hnμ
    · have h1 : (n μ + 1).natAbs = (n μ).natAbs + 1 := by omega
      have h2 : decide (0 ≤ n μ + 1) = decide (0 ≤ n μ) := by
        simp [hnμ, show 0 ≤ n μ + 1 by omega]
      rw [h1, h2, List.replicate_succ']
      simp [R, W₁, W₂, hnμ]
    · have h1 : (n μ).natAbs = (n μ + 1).natAbs + 1 := by omega
      have h2 : List.replicate (n μ + 1).natAbs (μ, decide (0 ≤ n μ + 1)) =
          List.replicate (n μ + 1).natAbs (μ, false) := by
        rcases eq_or_lt_of_le (show n μ + 1 ≤ 0 by omega) with h0 | h0
        · rw [h0]
          rfl
        · simp [show ¬ 0 ≤ n μ + 1 by omega]
      have h3 : decide (0 ≤ n μ) = false := by simp [hnμ]
      have hR : R = List.replicate (n μ + 1).natAbs (μ, false) ++ [(μ, false)] := by
        simp only [R, h1, h3, List.replicate_succ']
      rw [h2, hR]
      have := pathHolonomy_append_cons_cons_not (e := e) U c
        (W₁ ++ List.replicate (n μ + 1).natAbs (μ, false)) W₂ (μ, false)
      simp only [Bool.not_false] at this
      simp only [List.append_assoc, List.cons_append] at this ⊢
      exact this
  -- moving the step past the directions after `μ`
  have hA : ‖((pathHolonomy e U c (axialWord (o₁ ++ μ :: o₂) n ++ [(μ, true)]) : unitary A) : A) -
      ((pathHolonomy e U c (W₁ ++ R ++ (μ, true) :: W₂) : unitary A) : A)‖ ≤ W₂.length * δ := by
    have e1 : axialWord (o₁ ++ μ :: o₂) n ++ [(μ, true)] = (W₁ ++ R) ++ (W₂ ++ [(μ, true)]) := by
      rw [hsplit]
      simp [W₁, W₂, R, List.append_assoc]
    rw [e1, pathHolonomy_append U c (W₁ ++ R) (W₂ ++ [(μ, true)]),
      pathHolonomy_append U c (W₁ ++ R) ((μ, true) :: W₂), Submonoid.coe_mul, Submonoid.coe_mul,
      ← mul_sub, CStarRing.norm_coe_unitary_mul, norm_sub_rev]
    exact norm_pathHolonomy_cons_sub_append_le hU hδ _ _ _
  have hlen : (W₂.length : ℝ) ≤ Fintype.card ι * L := by
    have h1 : W₂.length ≤ o₂.length * L := by
      rw [length_axialWord]
      refine (List.sum_le_length_nsmul _ L fun k hk ↦ ?_).trans_eq (by simp)
      obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hk
      rw [show n = torusBlockOffset L N (torusBlockSite L N z i) by rw [hxi]]
      exact natAbs_torusBlockOffset_torusBlockSite_le z i ν
    have h2 : o₂.length ≤ Fintype.card ι :=
      ((List.nodup_middle.1 ho).of_cons.sublist (List.sublist_append_right _ _)).length_le_card
    exact_mod_cast h1.trans (Nat.mul_le_mul_right L h2)
  have heq : ((U ⟨x, μ⟩ : unitary A) : A) - 1 =
      ((pathHolonomy e U c (axialWord (o₁ ++ μ :: o₂) n ++ [(μ, true)]) : unitary A) : A) -
        ((pathHolonomy e U c (W₁ ++ R ++ (μ, true) :: W₂) : unitary A) : A) := by
    rw [hlink, hB]
    rfl
  rw [heq]
  exact hA.trans (mul_le_mul_of_nonneg_right hlen hδ)

end AxialLink


/-! ### The lower bound -/

section LowerBound

/-- `(1 - θ) p ^ 2 - (θ⁻¹ - 1) q ^ 2 ≤ r ^ 2` whenever `0 ≤ p ≤ r + q` and `0 < θ ≤ 1`. -/
theorem one_sub_mul_sq_sub_le_sq {p q r θ : ℝ} (hp : 0 ≤ p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (h : p ≤ r + q) : (1 - θ) * p ^ 2 - (θ⁻¹ - 1) * q ^ 2 ≤ r ^ 2 := by
  have h1 : (1 - θ) * p ^ 2 ≤ (1 - θ) * (r + q) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h 2) (by linarith)
  have h2 : (1 - θ) * (r + q) ^ 2 ≤ r ^ 2 + (θ⁻¹ - 1) * q ^ 2 := by
    rw [← sub_nonneg]
    have : r ^ 2 + (θ⁻¹ - 1) * q ^ 2 - (1 - θ) * (r + q) ^ 2 = (θ * r - (1 - θ) * q) ^ 2 / θ := by
      field_simp
      ring
    rw [this]
    positivity
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [LinearOrder ι]

/-- **The covariant block Laplacian of a small field is bounded below.** For `a ≥ 0`,
`0 < θ ≤ 1` and a gauge field whose plaquette holonomies are within `δ` of `1`,
`((1 - θ) min (2 / d, a) - (θ⁻¹ - 1) d ^ 3 (L ^ 2 δ) ^ 2) ∑ ‖φ‖ ^ 2` is at most
`L ^ 2 covariantInnerBlockEnergy U φ + a ∑ ‖covariantBlockMean o U φ‖ ^ 2`. -/
theorem mul_sum_norm_sq_le_covariantInnerBlockEnergy {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod (L * N)) ι → unitary (H →L[ℂ] H)} {δ : ℝ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a)
    (φ : (ι → ZMod (L * N)) → H) :
    ((1 - θ) * min (2 / (Fintype.card ι : ℝ)) a -
        (θ⁻¹ - 1) * (Fintype.card ι : ℝ) ^ 3 * (L ^ 2 * δ) ^ 2) * ∑ x, ‖φ x‖ ^ 2 ≤
      L ^ 2 * covariantInnerBlockEnergy L N U φ +
        a * ∑ x, ‖covariantBlockMean L N o U φ x‖ ^ 2 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  obtain ⟨u, -, hu⟩ := exists_torusBlockAxialGauge (L := L) (N := N) ho ho' U
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
  set φ' : (ι → ZMod (L * N)) → H := fun x ↦ (u x : H →L[ℂ] H) (φ x)
  have hT : ∀ x, torusBlockTransport o U' x = 1 := hu
  set d : ℝ := (Fintype.card ι : ℝ)
  set K : ℝ := d * L * δ
  have hK : 0 ≤ K := by positivity
  -- gauge invariance
  have hE : covariantInnerBlockEnergy L N U' φ' = covariantInnerBlockEnergy L N U φ :=
    covariantEnergy_gaugeTransform _ _ u U φ
  have hP : ∑ x, ‖covariantBlockMean L N o U φ x‖ ^ 2 = ∑ x, ‖torusBlockMean L N φ' x‖ ^ 2 := by
    rw [← covariantBlockMean_eq_torusBlockMean hT]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [covariantBlockMean_gaugeTransform ho ho', Unitary.norm_map]
  have hφ : ∑ x, ‖φ x‖ ^ 2 = ∑ x, ‖φ' x‖ ^ 2 :=
    sum_congr rfl fun x _ ↦ by rw [Unitary.norm_map]
  -- the links inside the blocks
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U' p : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - 1‖ ≤
        δ := fun p ↦ by
    have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (u p.site)⁻¹
      (plaquetteHolonomy (Pi.single · 1) U p)
    rw [inv_inv] at h
    rw [plaquetteHolonomy_gaugeTransform, h]
    exact hU p
  have hlink : ∀ x μ, (x μ).val % L + 1 < L →
      ‖((U' ⟨x, μ⟩ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - 1‖ ≤ K := fun x μ hx ↦
    norm_sub_one_le_of_torusBlockTransport_eq_one ho ho' hU' hδ hT hx
  clear_value φ' U'
  -- comparison with the free energy
  have hterm : ∀ x μ, (1 - θ) * (if (x μ).val % L + 1 < L then
      ‖φ' (x + Pi.single μ 1) - φ' x‖ ^ 2 else 0) - (θ⁻¹ - 1) * (K ^ 2 *
        ‖φ' (x + Pi.single μ 1)‖ ^ 2) ≤ (if (x μ).val % L + 1 < L then
      ‖((U' ⟨x, μ⟩ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) (φ' (x + Pi.single μ 1)) - φ' x‖ ^ 2
        else 0) := fun x μ ↦ by
    have hθ' : 0 ≤ θ⁻¹ - 1 := by
      rw [sub_nonneg]
      exact one_le_inv₀ hθ |>.2 hθ1
    split_ifs with hx
    · set v := φ' (x + Pi.single μ 1)
      set B : H →L[ℂ] H := ((U' ⟨x, μ⟩ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - 1
      have hq : ‖B v‖ ≤ K * ‖v‖ :=
        (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hlink x μ hx) (norm_nonneg _))
      have hsplit : v - φ' x = (((U' ⟨x, μ⟩ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v - φ' x) -
          B v := by
        have hB : B v = ((U' ⟨x, μ⟩ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v - v := by simp [B]
        rw [hB]
        abel
      have h1 := one_sub_mul_sq_sub_le_sq (norm_nonneg _) hθ hθ1
        (hsplit ▸ norm_sub_le (((U' ⟨x, μ⟩ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v - φ' x) (B v))
      have h2 : ‖B v‖ ^ 2 ≤ K ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hq 2
      nlinarith
    · have : 0 ≤ (θ⁻¹ - 1) * (K ^ 2 * ‖φ' (x + Pi.single μ 1)‖ ^ 2) := by positivity
      linarith
  have hshift : ∑ x : ι → ZMod (L * N), ∑ μ : ι, ‖φ' (x + Pi.single μ 1)‖ ^ 2 =
      d * ∑ x, ‖φ' x‖ ^ 2 := by
    rw [sum_comm]
    have h : ∀ μ : ι, ∑ x, ‖φ' (x + Pi.single μ 1)‖ ^ 2 = ∑ x, ‖φ' x‖ ^ 2 := fun μ ↦ by
      have := Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : ι → ZMod (L * N)))
        fun x ↦ ‖φ' x‖ ^ 2
      simpa only [Equiv.coe_addRight] using this
    simp only [h, sum_const, card_univ, nsmul_eq_mul, d]
  have hcomp : (1 - θ) * innerBlockEnergy L N φ' - (θ⁻¹ - 1) * (K ^ 2 * d) *
      ∑ x, ‖φ' x‖ ^ 2 ≤ covariantInnerBlockEnergy L N U' φ' := by
    have := sum_le_sum fun x (_ : x ∈ univ) ↦ sum_le_sum fun μ (_ : μ ∈ univ) ↦ hterm x μ
    simp only [sum_sub_distrib, ← mul_sum] at this
    rw [hshift] at this
    refine le_of_eq_of_le ?_ this
    rw [innerBlockEnergy]
    ring
  -- the free bound
  have hpoin := sum_norm_sub_torusBlockMean_sq_le (L := L) (N := N) φ'
  have hpyth := sum_norm_sq_eq_sum_norm_sub_torusBlockMean_sq_add (L := L) (N := N) φ'
  have hE0 : 0 ≤ innerBlockEnergy L N φ' :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hfree : min (2 / d) a * ∑ x, ‖φ' x‖ ^ 2 ≤
      L ^ 2 * innerBlockEnergy L N φ' + a * ∑ x, ‖torusBlockMean L N φ' x‖ ^ 2 := by
    rw [hpyth, mul_add]
    have hS0 : 0 ≤ ∑ x, ‖φ' x - torusBlockMean L N φ' x‖ ^ 2 := by positivity
    have hP0 : 0 ≤ ∑ x, ‖torusBlockMean L N φ' x‖ ^ 2 := by positivity
    have h1 : min (2 / d) a * ∑ x, ‖φ' x - torusBlockMean L N φ' x‖ ^ 2 ≤
        L ^ 2 * innerBlockEnergy L N φ' := by
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hS0).trans ?_
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ d by positivity) with hd | hd
      · rw [← hd, div_zero, zero_mul]
        positivity
      · calc 2 / d * ∑ x, ‖φ' x - torusBlockMean L N φ' x‖ ^ 2
            ≤ 2 / d * (d / 2 * L ^ 2 * innerBlockEnergy L N φ') :=
              mul_le_mul_of_nonneg_left hpoin (by positivity)
          _ = L ^ 2 * innerBlockEnergy L N φ' := by
              field_simp
    have h2 : min (2 / d) a * ∑ x, ‖torusBlockMean L N φ' x‖ ^ 2 ≤
        a * ∑ x, ‖torusBlockMean L N φ' x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hP0
    linarith
  -- assembling
  have hL2 : (0 : ℝ) ≤ L ^ 2 := by positivity
  have hP0 : 0 ≤ a * ∑ x, ‖torusBlockMean L N φ' x‖ ^ 2 := by positivity
  have hcomp' := mul_le_mul_of_nonneg_left hcomp hL2
  have hfree' := mul_le_mul_of_nonneg_left hfree (show 0 ≤ 1 - θ by linarith)
  have hkey : (L : ℝ) ^ 2 * ((θ⁻¹ - 1) * (K ^ 2 * d) * ∑ x, ‖φ' x‖ ^ 2) =
      (θ⁻¹ - 1) * d ^ 3 * (L ^ 2 * δ) ^ 2 * ∑ x, ‖φ' x‖ ^ 2 := by
    simp only [K]
    ring
  rw [hφ, ← hE, hP]
  nlinarith

end LowerBound

/-! ### The periodic distance of the torus -/

section TorusDist

variable {M : ℕ}

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
/-- The periodic distance on `ZMod M` is at most the absolute value of any integer lift. -/
theorem natAbs_valMinAbs_le_of_intCast_eq [NeZero M] {a : ZMod M} {k : ℤ} (h : (k : ZMod M) = a) :
    a.valMinAbs.natAbs ≤ k.natAbs :=
  ZMod.natAbs_min_of_le_div_two M _ _ (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le a)

/-- The `ℓ¹` distance of the torus `(ℤ/M)^ι`: the sum over the directions of the periodic
distances. -/
noncomputable def torusDist (x y : ι → ZMod M) : ℝ :=
  ∑ ν, ((x ν - y ν).valMinAbs.natAbs : ℝ)

omit [DecidableEq ι] [NeZero L] [NeZero N] in
theorem torusDist_self (x : ι → ZMod M) : torusDist x x = 0 := by
  simp [torusDist, ZMod.valMinAbs_zero]

omit [DecidableEq ι] [NeZero L] [NeZero N] in
theorem torusDist_comm (x y : ι → ZMod M) : torusDist x y = torusDist y x := by
  simp only [torusDist]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

omit [DecidableEq ι] [NeZero L] [NeZero N] in
theorem torusDist_triangle (x y z : ι → ZMod M) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist, ← sum_add_distrib]
  refine sum_le_sum fun ν _ ↦ ?_
  have h := ZMod.natAbs_valMinAbs_add_le (x ν - y ν) (y ν - z ν)
  rw [sub_add_sub_cancel] at h
  exact_mod_cast h.trans (Int.natAbs_add_le _ _)

omit [NeZero L] [NeZero N] in
theorem torusDist_add_single_le [NeZero M] (x : ι → ZMod M) (μ : ι) :
    torusDist x (x + Pi.single μ 1) ≤ 1 := by
  rw [torusDist, ← sum_erase_add _ _ (mem_univ μ)]
  have h1 : ∑ ν ∈ univ.erase μ,
      (((x ν - (x + Pi.single μ (1 : ZMod M) : ι → ZMod M) ν).valMinAbs.natAbs : ℕ) : ℝ) = 0 :=
    sum_eq_zero fun ν hν ↦ by simp [Pi.single_eq_of_ne (ne_of_mem_erase hν)]
  have h2 : (x μ - (x + Pi.single μ (1 : ZMod M) : ι → ZMod M) μ).valMinAbs.natAbs ≤ 1 :=
    natAbs_valMinAbs_le_of_intCast_eq (k := -1) (by simp)
  rw [h1, zero_add]
  exact_mod_cast h2

/-- The pseudometric space structure of the torus given by `torusDist`. -/
@[instance_reducible]
noncomputable def torusPseudoMetricSpace (M : ℕ) : PseudoMetricSpace (ι → ZMod M) where
  dist := torusDist
  dist_self := torusDist_self
  dist_comm := torusDist_comm
  dist_triangle := torusDist_triangle

/-- The pseudometric space structure on sites and colours given by `torusDist` of the sites. -/
@[instance_reducible]
noncomputable def torusColourPseudoMetricSpace (M : ℕ) (n : Type*) :
    PseudoMetricSpace ((ι → ZMod M) × n) :=
  @PseudoMetricSpace.induced _ _ Prod.fst (torusPseudoMetricSpace M)

omit [DecidableEq ι] in
/-- Two sites of one block are at distance at most `d L`. -/
theorem torusDist_torusBlockSite_le (z : ι → ZMod N) (i j : ι → Fin L) :
    torusDist (torusBlockSite L N z i) (torusBlockSite L N z j) ≤ Fintype.card ι * L := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  rw [torusDist]
  calc ∑ ν, (((torusBlockSite L N z i ν - torusBlockSite L N z j ν).valMinAbs.natAbs : ℕ) : ℝ)
      ≤ ∑ _ν : ι, (L : ℝ) := by
        refine sum_le_sum fun ν _ ↦ ?_
        have h : (((i ν : ℤ) - j ν : ℤ) : ZMod (L * N)) =
            torusBlockSite L N z i ν - torusBlockSite L N z j ν := by
          simp only [torusBlockSite]
          push_cast
          ring
        have h2 := natAbs_valMinAbs_le_of_intCast_eq h
        have h3 : ((i ν : ℤ) - j ν).natAbs ≤ L := by
          have := (i ν).2
          have := (j ν).2
          omega
        exact_mod_cast h2.trans h3
    _ = Fintype.card ι * L := by simp

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
/-- **The periodic exponential sum in one coordinate** (research note RS20 (24.30)):
`∑_{t ∈ ℤ/M} e^{-α |t|} ≤ ∑_{k ∈ ℤ} e^{-α |k|} = (1 + e^{-α}) / (1 - e^{-α})`, `|t|` the periodic
absolute value. -/
theorem sum_exp_neg_mul_natAbs_valMinAbs_le_one_add_div [NeZero M] {α : ℝ} (hα : 0 < α) :
    ∑ t : ZMod M, Real.exp (-(α * (t.valMinAbs.natAbs : ℝ))) ≤
      (1 + Real.exp (-α)) / (1 - Real.exp (-α)) := by
  set r := Real.exp (-α)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ k : ℕ, Real.exp (-(α * k)) = r ^ k := fun k ↦ by
    rw [← Real.exp_nat_mul]
    ring_nf
  simp only [hterm]
  rw [Finset.sum_comp (fun j ↦ r ^ j) (fun t : ZMod M ↦ t.valMinAbs.natAbs)]
  set S := univ.image fun t : ZMod M ↦ t.valMinAbs.natAbs
  have h0S : 0 ∈ S := mem_image.2 ⟨0, mem_univ _, by simp⟩
  have hfib : ∀ j : ℕ, (#({t ∈ (univ : Finset (ZMod M)) | t.valMinAbs.natAbs = j}) : ℝ) ≤
      2 - if j = 0 then 1 else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have : #({t ∈ (univ : Finset (ZMod M)) | t.valMinAbs.natAbs = 0}) ≤ 1 :=
        card_le_one.2 fun a ha b hb ↦ by
          simp only [mem_filter, mem_univ, true_and, Int.natAbs_eq_zero,
            ZMod.valMinAbs_eq_zero] at ha hb
          rw [ha, hb]
      have h' : (#({t ∈ (univ : Finset (ZMod M)) | t.valMinAbs.natAbs = 0}) : ℝ) ≤ 1 := by
        exact_mod_cast this
      simp only [↓reduceIte]
      linarith
    · have : #({t ∈ (univ : Finset (ZMod M)) | t.valMinAbs.natAbs = j}) ≤ 2 :=
        calc #({t ∈ (univ : Finset (ZMod M)) | t.valMinAbs.natAbs = j}) ≤
              #({(j : ℤ), -(j : ℤ)} : Finset ℤ) := by
              refine card_le_card_of_injOn (fun t ↦ t.valMinAbs) (fun t ht ↦ ?_)
                ZMod.injective_valMinAbs.injOn
              simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
              simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
              rcases Int.natAbs_eq t.valMinAbs with h | h <;> [left; right] <;> rw [h, ht]
          _ ≤ 2 := card_le_two
      simp only [hj, ite_false, sub_zero]
      exact_mod_cast this
  calc ∑ j ∈ S, #({t ∈ (univ : Finset (ZMod M)) | t.valMinAbs.natAbs = j}) • r ^ j
      ≤ ∑ j ∈ S, (2 - if j = 0 then 1 else 0) * r ^ j :=
        sum_le_sum fun j _ ↦ by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hfib j) (pow_nonneg hr0 j)
    _ = 2 * ∑ j ∈ S, r ^ j - 1 := by
        simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_sum,
          sum_ite_eq' S 0, h0S, ite_true, pow_zero]
    _ ≤ 2 * ∑' j : ℕ, r ^ j - 1 := by
        gcongr
        exact Summable.sum_le_tsum _ (fun j _ ↦ by positivity)
          (summable_geometric_of_lt_one hr0 hr1)
    _ = (1 + r) / (1 - r) := by
        rw [tsum_geometric_of_lt_one hr0 hr1]
        field_simp [(sub_pos.2 hr1).ne']
        ring

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
/-- `∑_{t ∈ ℤ/M} e^{-δ |t|} ≤ 2 / (1 - e^{-δ})`, `|t|` the periodic absolute value: the bound
`sum_exp_neg_mul_natAbs_valMinAbs_le_one_add_div` with `1 + e^{-δ} ≤ 2`. -/
theorem sum_exp_neg_mul_natAbs_valMinAbs_le [NeZero M] {δ : ℝ} (hδ : 0 < δ) :
    ∑ t : ZMod M, Real.exp (-(δ * (t.valMinAbs.natAbs : ℝ))) ≤ 2 / (1 - Real.exp (-δ)) := by
  have hr : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact (sum_exp_neg_mul_natAbs_valMinAbs_le_one_add_div hδ).trans
    (div_le_div_of_nonneg_right (by linarith) (by linarith))

omit [NeZero L] [NeZero N] in
/-- **Exponential sums over the torus** (research note RS20 (24.30)): uniformly in its size,
`∑_y e^{-α d(x, y)} ≤ K_d(α) = ((1 + e^{-α}) / (1 - e^{-α}))^d`. -/
theorem sum_exp_neg_mul_torusDist_le_one_add_div [NeZero M] (x : ι → ZMod M) {α : ℝ} (hα : 0 < α) :
    ∑ y, Real.exp (-(α * torusDist x y)) ≤
      ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) ^ Fintype.card ι := by
  classical
  have h1 : ∀ y : ι → ZMod M, Real.exp (-(α * torusDist x y)) =
      ∏ ν, Real.exp (-(α * ((x ν - y ν).valMinAbs.natAbs : ℝ))) := fun y ↦ by
    rw [← Real.exp_sum, torusDist, mul_sum, ← sum_neg_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun ν t ↦ Real.exp (-(α * ((x ν - t).valMinAbs.natAbs : ℝ)))),
    ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun ν _ ↦ sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun ν _ ↦ ?_
  calc ∑ t, Real.exp (-(α * ((x ν - t).valMinAbs.natAbs : ℝ))) =
        ∑ t : ZMod M, Real.exp (-(α * (t.valMinAbs.natAbs : ℝ))) :=
        Equiv.sum_comp (Equiv.subLeft (x ν)) fun t ↦ Real.exp (-(α * (t.valMinAbs.natAbs : ℝ)))
    _ ≤ _ := sum_exp_neg_mul_natAbs_valMinAbs_le_one_add_div hα

omit [NeZero L] [NeZero N] in
/-- **Exponential sums over the torus are bounded uniformly in its size**:
`∑_y e^{-δ d(x, y)} ≤ (2 / (1 - e^{-δ}))^d` (`sum_exp_neg_mul_torusDist_le_one_add_div`). -/
theorem sum_exp_neg_mul_torusDist_le [NeZero M] (x : ι → ZMod M) {δ : ℝ} (hδ : 0 < δ) :
    ∑ y, Real.exp (-(δ * torusDist x y)) ≤ (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι := by
  have hr : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine (sum_exp_neg_mul_torusDist_le_one_add_div x hδ).trans (pow_le_pow_left₀ ?_ ?_ _)
  · exact div_nonneg (by positivity) (by linarith)
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)

omit [NeZero L] [NeZero N] in
/-- **The balls of the torus have volume bounded uniformly in its size**. -/
theorem card_filter_torusDist_le [NeZero M] (x : ι → ZMod M) (r : ℝ) :
    (#(univ.filter fun y ↦ torusDist x y ≤ r) : ℝ) ≤
      Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι := by
  classical
  calc (#(univ.filter fun y ↦ torusDist x y ≤ r) : ℝ)
      = ∑ y ∈ univ.filter fun y ↦ torusDist x y ≤ r, (1 : ℝ) := by simp
    _ ≤ ∑ y ∈ univ.filter fun y ↦ torusDist x y ≤ r,
          Real.exp r * Real.exp (-(1 * torusDist x y)) :=
        sum_le_sum fun y hy ↦ by
          rw [← Real.exp_add]
          simp only [mem_filter, mem_univ, true_and] at hy
          exact Real.one_le_exp (by linarith)
    _ ≤ ∑ y, Real.exp r * Real.exp (-(1 * torusDist x y)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ ≤ Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le x one_pos)
          (Real.exp_pos _).le


end TorusDist

/-! ### Matrices of the covariant block operator and its Green function -/

section Green

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The field `x ↦ (v (x, i))_i` with values in `ℂ^n` of a vector indexed by sites and colours. -/
def euclideanField {X : Type*} (v : X × n → ℂ) (x : X) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun i ↦ v (x, i)

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] [DecidableEq n] in
theorem re_star_dotProduct_self_eq_sum_norm_euclideanField_sq {X : Type*} [Fintype X]
    (v : X × n → ℂ) : RCLike.re (star v ⬝ᵥ v) = ∑ x, ‖euclideanField v x‖ ^ 2 := by
  rw [re_star_dotProduct_self, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
/-- The coordinates of the image of a vector under an operator on `ℂ^n`. -/
theorem apply_eq_sum_apply_single (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (w : EuclideanSpace ℂ n) (i : n) :
    (T w) i = ∑ j, (T (EuclideanSpace.single j 1)) i * w j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun n ℂ).sum_repr w]
  simp [map_sum, mul_comm]

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
/-- The coefficients of a unitary operator on `ℂ^n` are at most `1`. -/
theorem norm_apply_single_le_one (T : unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (i j : n) : ‖((T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
      (EuclideanSpace.single j 1)) i‖ ≤ 1 := by
  refine (PiLp.norm_apply_le _ i).trans ?_
  rw [Unitary.norm_map, PiLp.norm_single, norm_one]

/-- The **covariant difference** along the bonds `S` of a lattice `X` with unit steps `e`, as a
matrix from fields to fields on the bonds: `(D v) (x, μ) = U(x, μ) v (x + e μ) - v x`. -/
noncomputable def covariantDiffMatrix {X : Type*} [Add X] [DecidableEq X] (e : ι → X)
    (S : X → ι → Prop) [∀ x μ, Decidable (S x μ)]
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) :
    Matrix ((X × ι) × n) (X × n) ℂ :=
  of fun b y ↦ if S b.1.1 b.1.2 then
    (if y.1 = b.1.1 + e b.1.2 then ((U ⟨b.1.1, b.1.2⟩ :
      EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (EuclideanSpace.single y.2 1)) b.2 else 0) -
        (if y = (b.1.1, b.2) then 1 else 0) else 0

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
theorem covariantDiffMatrix_mulVec {X : Type*} [Add X] [DecidableEq X] [Fintype X] (e : ι → X)
    (S : X → ι → Prop) [∀ x μ, Decidable (S x μ)]
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (v : X × n → ℂ) (x : X) (μ : ι) (i : n) :
    (covariantDiffMatrix e S U *ᵥ v) ((x, μ), i) = if S x μ then
      ((U ⟨x, μ⟩ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (euclideanField v (x + e μ)) -
        euclideanField v x) i else 0 := by
  simp only [mulVec, dotProduct, covariantDiffMatrix, of_apply]
  split_ifs with h
  · rw [PiLp.sub_apply, apply_eq_sum_apply_single]
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    · rw [Fintype.sum_prod_type, sum_comm]
      simp [euclideanField]
    · simp [euclideanField]
  · simp

omit [DecidableEq ι] [NeZero L] [NeZero N] in
/-- The squared norm of the covariant difference is the covariant energy. -/
theorem re_star_dotProduct_covariantDiffMatrix_mulVec {X : Type*} [Add X] [DecidableEq X]
    [Fintype X] (e : ι → X) (S : X → ι → Prop) [∀ x μ, Decidable (S x μ)]
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (v : X × n → ℂ) :
    RCLike.re (star (covariantDiffMatrix e S U *ᵥ v) ⬝ᵥ (covariantDiffMatrix e S U *ᵥ v)) =
      covariantEnergy e S U (euclideanField v) := by
  rw [re_star_dotProduct_self, Fintype.sum_prod_type, Fintype.sum_prod_type, covariantEnergy]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ ?_
  simp only [covariantDiffMatrix_mulVec]
  split_ifs
  · rw [EuclideanSpace.norm_sq_eq]
  · simp

/-- The **covariant block sum**: the sum over the block `z` of the values transported to its
centre along the axial contours, as a matrix from fields to fields on the blocks. -/
noncomputable def torusBlockSumMatrix (L N : ℕ) [NeZero L] [NeZero N] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) :
    Matrix ((ι → ZMod N) × n) ((ι → ZMod (L * N)) × n) ℂ :=
  of fun b y ↦ if torusBlockIndex L N y.1 = b.1 then
    ((torusBlockTransport o U y.1 : unitary _) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
      (EuclideanSpace.single y.2 1) b.2 else 0

theorem torusBlockSumMatrix_mulVec (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (v : (ι → ZMod (L * N)) × n → ℂ) (z : ι → ZMod N) (k : n) :
    (torusBlockSumMatrix L N o U *ᵥ v) (z, k) = (∑ i : ι → Fin L,
      ((torusBlockTransport o U (torusBlockSite L N z i) : unitary _) :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          (euclideanField v (torusBlockSite L N z i))) k := by
  simp only [mulVec, dotProduct, torusBlockSumMatrix, of_apply, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, sum_eq_sum_sum_torusBlockSite]
  simp only [torusBlockIndex_torusBlockSite]
  rw [Fintype.sum_eq_single z fun z' hz' ↦ by simp [hz']]
  simp only [↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [apply_eq_sum_apply_single]
  rfl

omit [DecidableEq ι] [NeZero L] [NeZero N] in
theorem re_star_dotProduct_torusBlockSumMatrix_mulVec [DecidableEq ι] [NeZero L] [NeZero N]
    (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (v : (ι → ZMod (L * N)) × n → ℂ) :
    RCLike.re (star (torusBlockSumMatrix L N o U *ᵥ v) ⬝ᵥ (torusBlockSumMatrix L N o U *ᵥ v)) =
      ∑ z, ‖∑ i, ((torusBlockTransport o U (torusBlockSite L N z i) : unitary _) :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          (euclideanField v (torusBlockSite L N z i))‖ ^ 2 := by
  rw [re_star_dotProduct_self, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [torusBlockSumMatrix_mulVec]
  rw [EuclideanSpace.norm_sq_eq]

/-- The **covariant block operator** `L ^ 2 Dᴴ D + (a / L ^ d) Qᴴ Q` of a bond set `S` on the
torus: its quadratic form is `L ^ 2 covariantEnergy + a ∑ ‖covariantBlockMean‖ ^ 2`
(`re_star_dotProduct_covariantBlockOperator_mulVec`). On the lattice of spacing `1 / L` it is
`-Δ_U + a P(U)` with the bonds of `S`. -/
noncomputable def covariantBlockOperator (S : (ι → ZMod (L * N)) → ι → Prop)
    [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (a : ℝ) : Matrix ((ι → ZMod (L * N)) × n) ((ι → ZMod (L * N)) × n) ℂ :=
  ((L : ℝ) ^ 2) • ((covariantDiffMatrix (Pi.single · 1) S U)ᴴ *
      covariantDiffMatrix (Pi.single · 1) S U) +
    (a / Fintype.card (ι → Fin L)) • ((torusBlockSumMatrix L N o U)ᴴ * torusBlockSumMatrix L N o U)

theorem isHermitian_covariantBlockOperator (S : (ι → ZMod (L * N)) → ι → Prop)
    [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (a : ℝ) : (covariantBlockOperator S o U a).IsHermitian :=
  ((isHermitian_conjTranspose_mul_self _).smul (IsSelfAdjoint.all _)).add
    ((isHermitian_conjTranspose_mul_self _).smul (IsSelfAdjoint.all _))

/-- The quadratic form of the covariant block operator. -/
theorem re_star_dotProduct_covariantBlockOperator_mulVec (S : (ι → ZMod (L * N)) → ι → Prop)
    [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (a : ℝ) (v : (ι → ZMod (L * N)) × n → ℂ) :
    RCLike.re (star v ⬝ᵥ (covariantBlockOperator S o U a *ᵥ v)) =
      L ^ 2 * covariantEnergy (Pi.single · 1) S U (euclideanField v) +
        a * ∑ x, ‖covariantBlockMean L N o U (euclideanField v) x‖ ^ 2 := by
  have hc : (Fintype.card (ι → Fin L) : ℝ) ≠ 0 := by
    have : Nonempty (ι → Fin L) := ⟨fun _ ↦ ⟨0, NeZero.pos L⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [covariantBlockOperator, add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    star_dotProduct_conjTranspose_mulVec, star_dotProduct_conjTranspose_mulVec, map_add,
    RCLike.smul_re, RCLike.smul_re, re_star_dotProduct_covariantDiffMatrix_mulVec,
    re_star_dotProduct_torusBlockSumMatrix_mulVec, sum_norm_covariantBlockMean_sq]
  field_simp

variable [LinearOrder ι]

/-- **The covariant block operator of a small field is bounded below**: if `S` contains the
bonds inside the blocks, `γ ‖v‖ ^ 2 ≤ Re ⟨v, B v⟩` with
`γ = (1 - θ) min (2 / d, a) - (θ⁻¹ - 1) d ^ 3 (L ^ 2 δ) ^ 2`. -/
theorem mul_re_dotProduct_le_re_dotProduct_covariantBlockOperator_mulVec
    {S : (ι → ZMod (L * N)) → ι → Prop} [∀ x μ, Decidable (S x μ)]
    (hS : ∀ x μ, (x μ).val % L + 1 < L → S x μ) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)}
    {δ : ℝ} (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a)
    (v : (ι → ZMod (L * N)) × n → ℂ) :
    ((1 - θ) * min (2 / (Fintype.card ι : ℝ)) a -
        (θ⁻¹ - 1) * (Fintype.card ι : ℝ) ^ 3 * (L ^ 2 * δ) ^ 2) * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (covariantBlockOperator S o U a *ᵥ v)) := by
  rw [re_star_dotProduct_self_eq_sum_norm_euclideanField_sq,
    re_star_dotProduct_covariantBlockOperator_mulVec]
  refine (mul_sum_norm_sq_le_covariantInnerBlockEnergy ho ho' hU hδ hθ hθ1 ha
    (euclideanField v)).trans ?_
  have := covariantEnergy_le_covariantEnergy (Pi.single · 1) hS U (euclideanField v)
  have hL : (0 : ℝ) ≤ L ^ 2 := by positivity
  rw [covariantInnerBlockEnergy] at *
  nlinarith

omit [LinearOrder ι] in
/-- The covariant difference scaled to the lattice of spacing `1 / L`, `L D`, is controlled by
the covariant block operator: `‖L D v‖ ^ 2 ≤ Re ⟨v, B v⟩` for `a ≥ 0`. -/
theorem re_star_dotProduct_smul_covariantDiffMatrix_mulVec_le (S : (ι → ZMod (L * N)) → ι → Prop)
    [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {a : ℝ} (ha : 0 ≤ a) (v : (ι → ZMod (L * N)) × n → ℂ) :
    RCLike.re (star (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v) ⬝ᵥ
        (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v)) ≤
      RCLike.re (star v ⬝ᵥ (covariantBlockOperator S o U a *ᵥ v)) := by
  rw [re_star_dotProduct_covariantBlockOperator_mulVec, smul_mulVec, star_smul, star_trivial,
    dotProduct_smul, smul_dotProduct, RCLike.smul_re, RCLike.smul_re,
    re_star_dotProduct_covariantDiffMatrix_mulVec]
  have : 0 ≤ a * ∑ x, ‖covariantBlockMean L N o U (euclideanField v) x‖ ^ 2 := by positivity
  nlinarith

omit [LinearOrder ι] in
/-- **`L²` bounds for the Green function of the covariant block operator.** If the operator is
bounded below by `γ > 0`, then with `G = B⁻¹` and `∇ = L D` (the covariant difference on the
lattice of spacing `1 / L`): `‖G v‖ ≤ γ⁻¹ ‖v‖`, `‖∇ G v‖ ^ 2 ≤ γ⁻¹ ‖v‖ ^ 2`,
`‖G ∇ᴴ w‖ ^ 2 ≤ γ⁻¹ ‖w‖ ^ 2` and `‖∇ G ∇ᴴ w‖ ≤ ‖w‖`. -/
theorem covariantBlockOperator_green_bounds (S : (ι → ZMod (L * N)) → ι → Prop)
    [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hB : ∀ v, γ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (covariantBlockOperator S o U a *ᵥ v)))
    (v : (ι → ZMod (L * N)) × n → ℂ) (w : ((ι → ZMod (L * N)) × ι) × n → ℂ) :
    RCLike.re (star ((covariantBlockOperator S o U a)⁻¹ *ᵥ v) ⬝ᵥ
        ((covariantBlockOperator S o U a)⁻¹ *ᵥ v)) ≤ γ⁻¹ ^ 2 * RCLike.re (star v ⬝ᵥ v) ∧
      RCLike.re (star (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ
          ((covariantBlockOperator S o U a)⁻¹ *ᵥ v)) ⬝ᵥ
        (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ
          ((covariantBlockOperator S o U a)⁻¹ *ᵥ v))) ≤ γ⁻¹ * RCLike.re (star v ⬝ᵥ v) ∧
      RCLike.re (star ((covariantBlockOperator S o U a)⁻¹ *ᵥ
          (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U)ᴴ *ᵥ w)) ⬝ᵥ
        ((covariantBlockOperator S o U a)⁻¹ *ᵥ
          (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U)ᴴ *ᵥ w))) ≤
        γ⁻¹ * RCLike.re (star w ⬝ᵥ w) ∧
      RCLike.re (star (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ
          ((covariantBlockOperator S o U a)⁻¹ *ᵥ
            (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U)ᴴ *ᵥ w))) ⬝ᵥ
        (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ
          ((covariantBlockOperator S o U a)⁻¹ *ᵥ
            (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U)ᴴ *ᵥ w)))) ≤
        RCLike.re (star w ⬝ᵥ w) := by
  have hD := re_star_dotProduct_smul_covariantDiffMatrix_mulVec_le S o U ha
  exact ⟨re_star_dotProduct_inv_mulVec_le hγ hB v,
    re_star_dotProduct_mulVec_inv_mulVec_le hγ hB hD v,
    re_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le hγ hB hD w,
    re_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le hγ hB hD w⟩

/-! #### Locality of the covariant block operator -/

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] [LinearOrder ι] in
theorem norm_covariantDiffMatrix_apply_le {X : Type*} [Add X] [DecidableEq X] (e : ι → X)
    (S : X → ι → Prop) [∀ x μ, Decidable (S x μ)]
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (b : (X × ι) × n) (y : X × n) :
    ‖covariantDiffMatrix e S U b y‖ ≤
      (if y.1 = b.1.1 + e b.1.2 then 1 else 0) + (if y = (b.1.1, b.2) then 1 else 0) := by
  have h0 : (0 : ℝ) ≤ (if y.1 = b.1.1 + e b.1.2 then 1 else 0) +
      (if y = (b.1.1, b.2) then 1 else 0) := by
    split_ifs <;> norm_num
  by_cases hS : S b.1.1 b.1.2
  · simp only [covariantDiffMatrix, of_apply, hS, ↓reduceIte]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs
      · exact norm_apply_single_le_one _ _ _
      · simp
    · split_ifs <;> simp
  · simpa only [covariantDiffMatrix, of_apply, hS, ↓reduceIte, norm_zero] using h0

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] [LinearOrder ι] in
theorem covariantDiffMatrix_apply_ne_zero {X : Type*} [Add X] [DecidableEq X] {e : ι → X}
    {S : X → ι → Prop} [∀ x μ, Decidable (S x μ)]
    {U : LatticeLink X ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)}
    {b : (X × ι) × n} {y : X × n} (h : covariantDiffMatrix e S U b y ≠ 0) :
    y.1 = b.1.1 + e b.1.2 ∨ y.1 = b.1.1 := by
  by_contra hne
  rw [not_or] at hne
  apply h
  have h2 : y ≠ (b.1.1, b.2) := fun h' ↦ hne.2 (by rw [h'])
  simp [covariantDiffMatrix, hne.1, h2]

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] [LinearOrder ι] in
theorem sum_norm_covariantDiffMatrix_apply_le {X : Type*} [Add X] [DecidableEq X] [Fintype X]
    (e : ι → X) (S : X → ι → Prop) [∀ x μ, Decidable (S x μ)]
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (b : (X × ι) × n) : ∑ y, ‖covariantDiffMatrix e S U b y‖ ≤ Fintype.card n + 1 := by
  refine (sum_le_sum fun y _ ↦ norm_covariantDiffMatrix_apply_le e S U b y).trans (le_of_eq ?_)
  rw [sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_prod_type,
    Fintype.sum_eq_single (b.1.1 + e b.1.2) fun y1 h ↦ by simp [h]]
  simp

omit [DecidableEq ι] [NeZero L] [NeZero N] [LinearOrder ι] in
theorem sum_norm_covariantDiffMatrix_apply_le' {X : Type*} [AddGroup X] [DecidableEq X]
    [Fintype X] (e : ι → X) (S : X → ι → Prop) [∀ x μ, Decidable (S x μ)]
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (y : X × n) :
    ∑ b, ‖covariantDiffMatrix e S U b y‖ ≤ Fintype.card ι * (Fintype.card n + 1) := by
  refine (sum_le_sum fun b _ ↦ norm_covariantDiffMatrix_apply_le e S U b y).trans (le_of_eq ?_)
  have h1 : ∀ μ : ι, ∑ w : X, (if y.1 = w + e μ then (1 : ℝ) else 0) = 1 := fun μ ↦ by
    rw [Fintype.sum_eq_single (y.1 - e μ) fun w hw ↦ by
      rw [ite_eq_right_iff]
      intro h
      exact absurd (eq_sub_of_add_eq h.symm) hw]
    simp
  have h2 : ∀ w : X, ∑ k : n, (if y = (w, k) then (1 : ℝ) else 0) =
      if y.1 = w then 1 else 0 := fun w ↦ by
    by_cases hw : y.1 = w
    · rw [Fintype.sum_eq_single y.2 fun k hk ↦ by
        rw [ite_eq_right_iff]
        intro h
        exact absurd (congrArg Prod.snd h).symm hk]
      rw [show (if y = (w, y.2) then (1 : ℝ) else 0) = 1 by simp [Prod.ext_iff, hw],
        show (if y.1 = w then (1 : ℝ) else 0) = 1 by simp [hw]]
    · rw [show (if y.1 = w then (1 : ℝ) else 0) = 0 by simp [hw]]
      exact sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff]
        intro h
        exact absurd (congrArg Prod.fst h) hw
  calc ∑ b : (X × ι) × n, ((if y.1 = b.1.1 + e b.1.2 then (1 : ℝ) else 0) +
        (if y = (b.1.1, b.2) then 1 else 0))
      = ∑ μ : ι, ∑ w : X, (Fintype.card n * (if y.1 = w + e μ then (1 : ℝ) else 0) +
          (if y.1 = w then 1 else 0)) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun w _ ↦ ?_
        dsimp only
        rw [sum_add_distrib, h2]
        by_cases hc : y.1 = w + e μ <;> simp [hc]
    _ = ∑ _μ : ι, ((Fintype.card n : ℝ) + 1) := by
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_add_distrib, ← mul_sum, h1, Fintype.sum_ite_eq, mul_one]
    _ = Fintype.card ι * (Fintype.card n + 1) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

omit [LinearOrder ι] in
theorem norm_torusBlockSumMatrix_apply_le (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (b : (ι → ZMod N) × n) (y : (ι → ZMod (L * N)) × n) :
    ‖torusBlockSumMatrix L N o U b y‖ ≤ if torusBlockIndex L N y.1 = b.1 then 1 else 0 := by
  simp only [torusBlockSumMatrix, of_apply]
  split_ifs
  · exact norm_apply_single_le_one _ _ _
  · simp

/-- For `L ≥ 1`, `L ^ 2 (cosh (ε / L) - 1) ≤ (ε ^ 2 / 2) exp (ε ^ 2 / 2)`: the second-order error
of a nearest-neighbour hopping `L ^ 2` with rate `ε / L` is bounded uniformly in `L`. -/
theorem sq_mul_cosh_div_sub_one_le {L ε : ℝ} (hL : 1 ≤ L) :
    L ^ 2 * (Real.cosh (ε / L) - 1) ≤ ε ^ 2 / 2 * Real.exp (ε ^ 2 / 2) := by
  have hL0 : 0 < L := by linarith
  set y := (ε / L) ^ 2 / 2
  have hy : 0 ≤ y := by positivity
  have h1 : Real.cosh (ε / L) - 1 ≤ y * Real.exp y := by
    have := Real.cosh_le_exp_half_sq (ε / L)
    have h2 := Real.add_one_le_exp (-y)
    have h3 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos y]
  have hyL : L ^ 2 * y = ε ^ 2 / 2 := by
    simp only [y]
    field_simp
  have hyle : y ≤ ε ^ 2 / 2 := by
    rw [← hyL]
    nlinarith [sq_nonneg L, one_le_pow₀ (n := 2) hL]
  calc L ^ 2 * (Real.cosh (ε / L) - 1) ≤ L ^ 2 * (y * Real.exp y) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε ^ 2 / 2 * Real.exp y := by rw [← mul_assoc, hyL]
    _ ≤ ε ^ 2 / 2 * Real.exp (ε ^ 2 / 2) := by gcongr

omit [LinearOrder ι] in
/-- **The second-order Combes–Thomas error of the covariant block operator**: for the distance
`torusDist` of the sites, `∑_q (cosh (ε d(p, q)) - 1) ‖B p q‖` is at most
`L ^ 2 (cosh ε - 1) d (n + 1) ^ 2 + a (cosh (ε d L) - 1) n ^ 2`. -/
theorem sum_cosh_sub_one_mul_norm_covariantBlockOperator_apply_le
    (S : (ι → ZMod (L * N)) → ι → Prop) [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (p : (ι → ZMod (L * N)) × n) :
    ∑ q, (Real.cosh (ε * torusDist p.1 q.1) - 1) * ‖covariantBlockOperator S o U a p q‖ ≤
      L ^ 2 * (Real.cosh ε - 1) * Fintype.card ι * (Fintype.card n + 1) ^ 2 +
        a * (Real.cosh (ε * (Fintype.card ι * L)) - 1) * Fintype.card n ^ 2 := by
  let _ : PseudoMetricSpace ((ι → ZMod (L * N)) × n) := torusColourPseudoMetricSpace (L * N) n
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  have hcard : (0 : ℝ) < Fintype.card (ι → Fin L) := by
    have : Nonempty (ι → Fin L) := ⟨fun _ ↦ ⟨0, NeZero.pos L⟩⟩
    exact_mod_cast Fintype.card_pos
  set D := covariantDiffMatrix (n := n) (Pi.single · (1 : ZMod (L * N))) S U
  set Q := torusBlockSumMatrix (n := n) L N o U
  have hw : ∀ q : (ι → ZMod (L * N)) × n, 0 ≤ Real.cosh (ε * torusDist p.1 q.1) - 1 := fun q ↦ by
    linarith [Real.one_le_cosh (ε * torusDist p.1 q.1)]
  -- the hopping part
  have hD := sum_cosh_sub_one_mul_norm_conjTranspose_mul_self_apply_le (D := D) (ε := ε) (r := 1)
    (α := Fintype.card n + 1) (β := Fintype.card ι * (Fintype.card n + 1)) hε
    (fun b x y hx hy ↦ by
      change torusDist x.1 y.1 ≤ 1
      rcases covariantDiffMatrix_apply_ne_zero hx with hx | hx <;>
        rcases covariantDiffMatrix_apply_ne_zero hy with hy | hy <;> rw [hx, hy]
      · rw [torusDist_self]; norm_num
      · rw [torusDist_comm]; exact torusDist_add_single_le _ _
      · exact torusDist_add_single_le _ _
      · rw [torusDist_self]; norm_num)
    (fun b ↦ sum_norm_covariantDiffMatrix_apply_le _ S U b) (by positivity)
    (fun x ↦ sum_norm_covariantDiffMatrix_apply_le' _ S U x) p
  -- the block part
  have hQ := sum_cosh_sub_one_mul_norm_conjTranspose_mul_self_apply_le (D := Q) (ε := ε)
    (r := Fintype.card ι * L) (α := Fintype.card (ι → Fin L) * Fintype.card n)
    (β := Fintype.card n) hε
    (fun b x y hx hy ↦ by
      change torusDist x.1 y.1 ≤ Fintype.card ι * L
      have hx' : torusBlockIndex L N x.1 = b.1 := by
        by_contra h
        exact hx (by simp [Q, torusBlockSumMatrix, h])
      have hy' : torusBlockIndex L N y.1 = b.1 := by
        by_contra h
        exact hy (by simp [Q, torusBlockSumMatrix, h])
      rw [← torusBlockSite_torusBlockIndex_torusBlockPos x.1,
        ← torusBlockSite_torusBlockIndex_torusBlockPos y.1, hx', hy']
      exact torusDist_torusBlockSite_le _ _ _)
    (fun b ↦ by
      calc ∑ y, ‖Q b y‖ ≤ ∑ y : (ι → ZMod (L * N)) × n,
            (if torusBlockIndex L N y.1 = b.1 then (1 : ℝ) else 0) :=
          sum_le_sum fun y _ ↦ norm_torusBlockSumMatrix_apply_le o U b y
        _ = Fintype.card (ι → Fin L) * Fintype.card n := by
          rw [Fintype.sum_prod_type, sum_eq_sum_sum_torusBlockSite]
          simp only [torusBlockIndex_torusBlockSite, sum_const, card_univ, nsmul_eq_mul]
          rw [Fintype.sum_eq_single b.1 fun z hz ↦ by simp [hz]]
          simp)
    (by positivity)
    (fun x ↦ by
      calc ∑ b, ‖Q b x‖ ≤ ∑ b : (ι → ZMod N) × n,
            (if torusBlockIndex L N x.1 = b.1 then (1 : ℝ) else 0) :=
          sum_le_sum fun b _ ↦ norm_torusBlockSumMatrix_apply_le o U b x
        _ = Fintype.card n := by
          rw [Fintype.sum_prod_type, Fintype.sum_eq_single (torusBlockIndex L N x.1)
            fun z hz ↦ by simp [Ne.symm hz]]
          simp) p
  have hent : ∀ q, ‖covariantBlockOperator S o U a p q‖ ≤
      L ^ 2 * ‖(Dᴴ * D) p q‖ + a / Fintype.card (ι → Fin L) * ‖(Qᴴ * Q) p q‖ := fun q ↦ by
    simp only [covariantBlockOperator, Matrix.add_apply, Matrix.smul_apply]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have hD' : ∑ q, (Real.cosh (ε * torusDist p.1 q.1) - 1) * ‖(Dᴴ * D) p q‖ ≤
      (Real.cosh (ε * 1) - 1) * (Fintype.card n + 1) *
        (Fintype.card ι * (Fintype.card n + 1)) := hD
  have hQ' : ∑ q, (Real.cosh (ε * torusDist p.1 q.1) - 1) * ‖(Qᴴ * Q) p q‖ ≤
      (Real.cosh (ε * (Fintype.card ι * L)) - 1) * (Fintype.card (ι → Fin L) * Fintype.card n) *
        Fintype.card n := hQ
  calc ∑ q, (Real.cosh (ε * torusDist p.1 q.1) - 1) * ‖covariantBlockOperator S o U a p q‖
      ≤ ∑ q, (Real.cosh (ε * torusDist p.1 q.1) - 1) * (L ^ 2 * ‖(Dᴴ * D) p q‖ +
          a / Fintype.card (ι → Fin L) * ‖(Qᴴ * Q) p q‖) :=
        sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hent q) (hw q)
    _ = L ^ 2 * ∑ q, (Real.cosh (ε * torusDist p.1 q.1) - 1) * ‖(Dᴴ * D) p q‖ +
          a / Fintype.card (ι → Fin L) * ∑ q, (Real.cosh (ε * torusDist p.1 q.1) - 1) *
            ‖(Qᴴ * Q) p q‖ := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> exact sum_congr rfl fun q _ ↦ by ring
    _ ≤ L ^ 2 * ((Real.cosh (ε * 1) - 1) * (Fintype.card n + 1) *
          (Fintype.card ι * (Fintype.card n + 1))) +
        a / Fintype.card (ι → Fin L) * ((Real.cosh (ε * (Fintype.card ι * L)) - 1) *
          (Fintype.card (ι → Fin L) * Fintype.card n) * Fintype.card n) := by
        gcongr
    _ = L ^ 2 * (Real.cosh ε - 1) * Fintype.card ι * (Fintype.card n + 1) ^ 2 +
        a * (Real.cosh (ε * (Fintype.card ι * L)) - 1) * Fintype.card n ^ 2 := by
        rw [mul_one]
        field_simp

omit [LinearOrder ι] in
/-- **Localized `L²` decay of the Green function of the covariant block operator, uniform in the
lattice spacing.** If the operator is bounded below by `γ`, then for every `ε₀ ≥ 0` and `t` with
`s₀ < γ + Re t`, `s₀ = d (n + 1) ^ 2 (ε₀ ^ 2 / 2) exp (ε₀ ^ 2 / 2) + a n ^ 2 (cosh (d ε₀) - 1)`,
and for `f`, `g` whose supports are at distance at least `D` (in lattice units):
`‖⟨g, (B + t)⁻¹ f⟩‖ ≤ (γ + Re t - s₀)⁻¹ exp (-ε₀ D / L) ‖g‖ ‖f‖`. The rate `ε₀` is per unit of
physical length `D / L`, and nothing depends on `L`, `N` or the field. -/
theorem norm_star_dotProduct_inv_covariantBlockOperator_mulVec_le
    (S : (ι → ZMod (L * N)) → ι → Prop) [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {a γ ε₀ D : ℝ} (ha : 0 ≤ a)
    (hB : ∀ v, γ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (covariantBlockOperator S o U a *ᵥ v)))
    (hε₀ : 0 ≤ ε₀) {t : ℂ}
    (ht : Fintype.card ι * (Fintype.card n + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
      a * (Real.cosh (Fintype.card ι * ε₀) - 1) * Fintype.card n ^ 2 < γ + RCLike.re t)
    {f g : (ι → ZMod (L * N)) × n → ℂ}
    (hD : ∀ p q, g p ≠ 0 → f q ≠ 0 → D ≤ torusDist p.1 q.1) :
    ‖star g ⬝ᵥ ((covariantBlockOperator S o U a + t • 1)⁻¹ *ᵥ f)‖ ≤
      (γ + RCLike.re t - (Fintype.card ι * (Fintype.card n + 1) ^ 2 *
        (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
          a * (Real.cosh (Fintype.card ι * ε₀) - 1) * Fintype.card n ^ 2))⁻¹ *
        Real.exp (-(ε₀ * (D / L))) *
        (Real.sqrt (RCLike.re (star g ⬝ᵥ g)) * Real.sqrt (RCLike.re (star f ⬝ᵥ f))) := by
  let _ : PseudoMetricSpace ((ι → ZMod (L * N)) × n) := torusColourPseudoMetricSpace (L * N) n
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  set ε := ε₀ / L
  have hε : 0 ≤ ε := div_nonneg hε₀ hL0.le
  have hs : ∀ p : (ι → ZMod (L * N)) × n, ∑ q, (Real.cosh (ε * dist p q) - 1) *
      ‖covariantBlockOperator S o U a p q‖ ≤
        Fintype.card ι * (Fintype.card n + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
          a * (Real.cosh (Fintype.card ι * ε₀) - 1) * Fintype.card n ^ 2 := fun p ↦ by
    refine (sum_cosh_sub_one_mul_norm_covariantBlockOperator_apply_le S o U ha hε p).trans ?_
    have h1 := sq_mul_cosh_div_sub_one_le (ε := ε₀) hL
    have h2 : ε * (Fintype.card ι * L) = Fintype.card ι * ε₀ := by
      simp only [ε]
      field_simp
    rw [h2]
    have hc : (0 : ℝ) ≤ Fintype.card ι * (Fintype.card n + 1) ^ 2 := by positivity
    nlinarith
  have h := norm_star_dotProduct_inv_add_smul_one_mulVec_le_of_isHermitian
    (isHermitian_covariantBlockOperator S o U a) hB hε hs ht (D := D) (fun p q hp hq ↦ hD p q hp hq)
  refine h.trans_eq ?_
  congr 3
  simp only [ε]
  ring


/-! #### Decay of the differentiated Green functions -/

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] [LinearOrder ι] in
theorem euclideanField_diagonal_mulVec {X : Type*} [Fintype X] [DecidableEq X] (c : X → ℝ)
    (v : X × n → ℂ) (x : X) :
    euclideanField (diagonal (fun p : X × n ↦ (c p.1 : ℂ)) *ᵥ v) x =
      (c x : ℂ) • euclideanField v x := by
  ext i
  simp [euclideanField, mulVec_diagonal]

omit [LinearOrder ι] in
/-- **The commutator of the covariant difference with an exponential weight.** -/
theorem covariantDiffMatrix_exp_conj_sub_mulVec (S : (ι → ZMod (L * N)) → ι → Prop)
    [∀ x μ, Decidable (S x μ)]
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (r : (ι → ZMod (L * N)) → ℝ) (v : (ι → ZMod (L * N)) × n → ℂ) (x : ι → ZMod (L * N))
    (μ : ι) (i : n) :
    ((diagonal (fun b : ((ι → ZMod (L * N)) × ι) × n ↦ (Real.exp (r b.1.1) : ℂ)) *
        ((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *
          diagonal (fun p : (ι → ZMod (L * N)) × n ↦ (Real.exp (-r p.1) : ℂ)) -
        (L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v) ((x, μ), i) =
      if S x μ then (L : ℂ) * ((Real.exp (r x - r (x + Pi.single μ 1)) - 1 : ℝ) : ℂ) *
        ((U ⟨x, μ⟩ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          (euclideanField v (x + Pi.single μ 1))) i else 0 := by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal,
    smul_mulVec, smul_mulVec, Pi.smul_apply, Pi.smul_apply,
    covariantDiffMatrix_mulVec, covariantDiffMatrix_mulVec]
  rw [euclideanField_diagonal_mulVec (fun y ↦ Real.exp (-r y)),
    euclideanField_diagonal_mulVec (fun y ↦ Real.exp (-r y))]
  split_ifs with h
  · simp only [map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
    have e1 : (Real.exp (r x) : ℂ) * Real.exp (-r (x + Pi.single μ 1)) =
        ((Real.exp (r x - r (x + Pi.single μ 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg]
    have e2 : (Real.exp (r x) : ℂ) * Real.exp (-r x) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one]
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination (↑L * ((U ⟨x, μ⟩ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
      (euclideanField v (x + Pi.single μ 1))) i) * e1 - (↑L * (euclideanField v x) i) * e2
  · simp

omit [LinearOrder ι] in
/-- **The commutator of the covariant difference with a slowly varying exponential weight is
small**: if `|r x - r (x + e μ)| ≤ ε`, then `‖(e^{r} ∇ e^{-r} - ∇) v‖² ≤ d (L (e^ε - 1))² ‖v‖²`,
`∇ = L D`. -/
theorem re_star_dotProduct_covariantDiffMatrix_exp_conj_sub_le
    (S : (ι → ZMod (L * N)) → ι → Prop) [∀ x μ, Decidable (S x μ)]
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (r : (ι → ZMod (L * N)) → ℝ) {ε : ℝ} (hr : ∀ x μ, |r x - r (x + Pi.single μ 1)| ≤ ε)
    (v : (ι → ZMod (L * N)) × n → ℂ) :
    RCLike.re (star ((diagonal (fun b : ((ι → ZMod (L * N)) × ι) × n ↦ (Real.exp (r b.1.1) : ℂ)) *
        ((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *
          diagonal (fun p : (ι → ZMod (L * N)) × n ↦ (Real.exp (-r p.1) : ℂ)) -
        (L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v) ⬝ᵥ
      ((diagonal (fun b : ((ι → ZMod (L * N)) × ι) × n ↦ (Real.exp (r b.1.1) : ℂ)) *
        ((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *
          diagonal (fun p : (ι → ZMod (L * N)) × n ↦ (Real.exp (-r p.1) : ℂ)) -
        (L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v)) ≤
      Fintype.card ι * ((L : ℝ) * (Real.exp ε - 1)) ^ 2 * RCLike.re (star v ⬝ᵥ v) := by
  set K : ℝ := ((L : ℝ) * (Real.exp ε - 1)) ^ 2
  have hterm : ∀ x μ, ∑ i, ‖((diagonal (fun b : ((ι → ZMod (L * N)) × ι) × n ↦
      (Real.exp (r b.1.1) : ℂ)) * ((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *
        diagonal (fun p : (ι → ZMod (L * N)) × n ↦ (Real.exp (-r p.1) : ℂ)) -
      (L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v) ((x, μ), i)‖ ^ 2 ≤
        K * ‖euclideanField v (x + Pi.single μ 1)‖ ^ 2 := fun x μ ↦ by
    simp only [covariantDiffMatrix_exp_conj_sub_mulVec]
    split_ifs with h
    · have hc : |Real.exp (r x - r (x + Pi.single μ 1)) - 1| ≤ Real.exp ε - 1 :=
        (Real.abs_exp_sub_one_le_exp_abs_sub_one _).trans (by gcongr; exact hr x μ)
      simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      rw [← mul_sum, ← EuclideanSpace.norm_sq_eq, Unitary.norm_map]
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have h0 : 0 ≤ |Real.exp (r x - r (x + Pi.single μ 1)) - 1| := abs_nonneg _
      calc (L : ℝ) ^ 2 * |Real.exp (r x - r (x + Pi.single μ 1)) - 1| ^ 2 *
            ‖euclideanField v (x + Pi.single μ 1)‖ ^ 2
          ≤ (L : ℝ) ^ 2 * (Real.exp ε - 1) ^ 2 * ‖euclideanField v (x + Pi.single μ 1)‖ ^ 2 := by
            gcongr
        _ = K * ‖euclideanField v (x + Pi.single μ 1)‖ ^ 2 := by ring
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
      positivity
  rw [re_star_dotProduct_self, re_star_dotProduct_self_eq_sum_norm_euclideanField_sq,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc ∑ x, ∑ μ, ∑ i, ‖((diagonal (fun b : ((ι → ZMod (L * N)) × ι) × n ↦
        (Real.exp (r b.1.1) : ℂ)) * ((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *
          diagonal (fun p : (ι → ZMod (L * N)) × n ↦ (Real.exp (-r p.1) : ℂ)) -
        (L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v) ((x, μ), i)‖ ^ 2
      ≤ ∑ x, ∑ μ, K * ‖euclideanField v (x + Pi.single μ 1)‖ ^ 2 :=
        sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ hterm x μ
    _ = ∑ μ : ι, K * ∑ x, ‖euclideanField v x‖ ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [← mul_sum]
        congr 1
        exact Equiv.sum_comp (Equiv.addRight (Pi.single μ 1)) (fun x ↦ ‖euclideanField v x‖ ^ 2)
    _ = Fintype.card ι * K * ∑ x, ‖euclideanField v x‖ ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

omit [LinearOrder ι] in
/-- The second-order Combes–Thomas error of the covariant block operator at the rate `ε₀ / L`:
at most `s₀ = d (n + 1)² (ε₀² / 2) e^{ε₀² / 2} + a (cosh (d ε₀) - 1) n²`, uniformly in `L`. -/
theorem sum_cosh_div_sub_one_mul_norm_covariantBlockOperator_apply_le
    (S : (ι → ZMod (L * N)) → ι → Prop) [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {a ε₀ : ℝ} (ha : 0 ≤ a) (hε₀ : 0 ≤ ε₀) (p : (ι → ZMod (L * N)) × n) :
    ∑ q, (Real.cosh (ε₀ / L * torusDist p.1 q.1) - 1) * ‖covariantBlockOperator S o U a p q‖ ≤
      Fintype.card ι * (Fintype.card n + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
        a * (Real.cosh (Fintype.card ι * ε₀) - 1) * Fintype.card n ^ 2 := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  refine (sum_cosh_sub_one_mul_norm_covariantBlockOperator_apply_le S o U ha
    (div_nonneg hε₀ hL0.le) p).trans ?_
  have h1 := sq_mul_cosh_div_sub_one_le (ε := ε₀) hL
  have h2 : ε₀ / L * (Fintype.card ι * L) = Fintype.card ι * ε₀ := by field_simp
  rw [h2]
  have hc : (0 : ℝ) ≤ Fintype.card ι * (Fintype.card n + 1) ^ 2 := by positivity
  nlinarith

omit [LinearOrder ι] in
/-- `L (e^{ε₀ / L} - 1) ≤ ε₀ e^{ε₀}`. -/
theorem mul_exp_div_sub_one_le {L ε₀ : ℝ} (hL : 1 ≤ L) (hε₀ : 0 ≤ ε₀) :
    L * (Real.exp (ε₀ / L) - 1) ≤ ε₀ * Real.exp ε₀ := by
  have hL0 : 0 < L := by linarith
  have h1 : Real.exp (ε₀ / L) - 1 ≤ ε₀ / L * Real.exp (ε₀ / L) := by
    have h2 : Real.exp (-(ε₀ / L)) * Real.exp (ε₀ / L) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.add_one_le_exp (-(ε₀ / L)), Real.exp_pos (ε₀ / L)]
  have h3 : Real.exp (ε₀ / L) ≤ Real.exp ε₀ := Real.exp_le_exp.2 (div_le_self hε₀ hL)
  calc L * (Real.exp (ε₀ / L) - 1) ≤ L * (ε₀ / L * Real.exp (ε₀ / L)) :=
        mul_le_mul_of_nonneg_left h1 hL0.le
    _ = ε₀ * Real.exp (ε₀ / L) := by field_simp
    _ ≤ ε₀ * Real.exp ε₀ := mul_le_mul_of_nonneg_left h3 hε₀

omit [LinearOrder ι] in
/-- **Localized `L²` decay of the covariant derivative of the Green function, uniform in the
lattice spacing.** -/
theorem norm_star_dotProduct_covariantDiffMatrix_inv_covariantBlockOperator_mulVec_le
    (S : (ι → ZMod (L * N)) → ι → Prop) [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {a γ ε₀ D : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hB : ∀ v, γ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (covariantBlockOperator S o U a *ᵥ v)))
    (hε₀ : 0 ≤ ε₀)
    (hs : Fintype.card ι * (Fintype.card n + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
      a * (Real.cosh (Fintype.card ι * ε₀) - 1) * Fintype.card n ^ 2 ≤ γ / 4)
    {f : (ι → ZMod (L * N)) × n → ℂ} {g : ((ι → ZMod (L * N)) × ι) × n → ℂ}
    (hD : ∀ b p, g b ≠ 0 → f p ≠ 0 → D ≤ torusDist b.1.1 p.1) :
    ‖star g ⬝ᵥ (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ
        ((covariantBlockOperator S o U a)⁻¹ *ᵥ f))‖ ≤
      Real.sqrt (16 / γ + 32 * (Fintype.card ι * (ε₀ * Real.exp ε₀) ^ 2) / γ ^ 2) *
        Real.exp (-(ε₀ * (D / L))) *
        (Real.sqrt (RCLike.re (star g ⬝ᵥ g)) * Real.sqrt (RCLike.re (star f ⬝ᵥ f))) := by
  let _ : PseudoMetricSpace (ι → ZMod (L * N)) := torusPseudoMetricSpace (L * N)
  let _ : PseudoMetricSpace ((ι → ZMod (L * N)) × n) := torusColourPseudoMetricSpace (L * N) n
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hf0
  set ε := ε₀ / L with hεdef
  have hε : 0 ≤ ε := div_nonneg hε₀ hL0.le
  set F : Set (ι → ZMod (L * N)) := {y | ∃ i, f (y, i) ≠ 0}
  set r : (ι → ZMod (L * N)) → ℝ := fun x ↦ ε * Metric.infDist x F
  have hlip : ∀ x y, |r x - r y| ≤ ε * torusDist x y := fun x y ↦
    abs_mul_infDist_sub_mul_infDist_le hε F x y
  have hr : ∀ x μ, |r x - r (x + Pi.single μ 1)| ≤ ε := fun x μ ↦ (hlip x _).trans (by
    have := torusDist_add_single_le x μ
    nlinarith)
  set η := Real.sqrt (Fintype.card ι) * (ε₀ * Real.exp ε₀)
  have hη2 : η ^ 2 = Fintype.card ι * (ε₀ * Real.exp ε₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : ((L : ℝ) * (Real.exp ε - 1)) ^ 2 ≤ (ε₀ * Real.exp ε₀) ^ 2 := by
    have h1 := mul_exp_div_sub_one_le hL hε₀
    have h0 : 0 ≤ (L : ℝ) * (Real.exp ε - 1) :=
      mul_nonneg hL0.le (by linarith [Real.add_one_le_exp ε])
    exact pow_le_pow_left₀ h0 h1 2
  have hcomm : ∀ v, _ ≤ η ^ 2 * RCLike.re (star v ⬝ᵥ v) := fun v ↦
    (re_star_dotProduct_covariantDiffMatrix_exp_conj_sub_le S U r hr v).trans (by
      rw [hη2]
      have hv := re_star_dotProduct_nonneg v
      gcongr)
  have hconj := fun v ↦ re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian
    (isHermitian_covariantBlockOperator S o U a)
    (fun p ↦ sum_cosh_div_sub_one_mul_norm_covariantBlockOperator_apply_le S o U ha hε₀ p)
    (a := fun p ↦ r p.1) (fun p q ↦ hlip p.1 q.1) v
  have hf : ∀ p, f p ≠ 0 → r p.1 = 0 := fun p hp ↦ by
    have : p.1 ∈ F := show ∃ i, f (p.1, i) ≠ 0 from ⟨p.2, hp⟩
    simp only [r, Metric.infDist_zero_of_mem this, mul_zero]
  have hg : ∀ b, g b ≠ 0 → ε₀ * (D / L) ≤ r b.1.1 := fun b hb ↦ by
    have hF : D ≤ Metric.infDist b.1.1 F :=
      (Metric.le_infDist ⟨p₀.1, show ∃ i, f (p₀.1, i) ≠ 0 from ⟨p₀.2, hp₀⟩⟩).2
        fun y hy ↦ by obtain ⟨i, hi⟩ := hy; exact hD b (y, i) hb hi
    calc ε₀ * (D / L) = ε * D := by rw [hεdef]; ring
      _ ≤ r b.1.1 := mul_le_mul_of_nonneg_left hF hε
  have h := norm_star_dotProduct_mulVec_inv_mulVec_le_of_exp_conj hγ hs hB
    (re_star_dotProduct_smul_covariantDiffMatrix_mulVec_le S o U ha) hconj hcomm hf hg
  rwa [hη2] at h

omit [LinearOrder ι] in
/-- **Localized `L²` decay of `G ∇ᴴ`**, uniform in the lattice spacing: the adjoint of the
previous bound. -/
theorem norm_star_dotProduct_inv_covariantBlockOperator_mulVec_conjTranspose_mulVec_le
    (S : (ι → ZMod (L * N)) → ι → Prop) [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {a γ ε₀ D : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hB : ∀ v, γ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (covariantBlockOperator S o U a *ᵥ v)))
    (hε₀ : 0 ≤ ε₀)
    (hs : Fintype.card ι * (Fintype.card n + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
      a * (Real.cosh (Fintype.card ι * ε₀) - 1) * Fintype.card n ^ 2 ≤ γ / 4)
    {g : (ι → ZMod (L * N)) × n → ℂ} {h : ((ι → ZMod (L * N)) × ι) × n → ℂ}
    (hD : ∀ p b, g p ≠ 0 → h b ≠ 0 → D ≤ torusDist b.1.1 p.1) :
    ‖star g ⬝ᵥ ((covariantBlockOperator S o U a)⁻¹ *ᵥ
        (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U)ᴴ *ᵥ h))‖ ≤
      Real.sqrt (16 / γ + 32 * (Fintype.card ι * (ε₀ * Real.exp ε₀) ^ 2) / γ ^ 2) *
        Real.exp (-(ε₀ * (D / L))) *
        (Real.sqrt (RCLike.re (star g ⬝ᵥ g)) * Real.sqrt (RCLike.re (star h ⬝ᵥ h))) := by
  rw [star_dotProduct_inv_mulVec_conjTranspose_mulVec (isHermitian_covariantBlockOperator S o U a),
    norm_star]
  refine (norm_star_dotProduct_covariantDiffMatrix_inv_covariantBlockOperator_mulVec_le S o U ha
    hγ hB hε₀ hs fun b p hb hp ↦ hD p b hp hb).trans_eq ?_
  ring

omit [LinearOrder ι] in
/-- **Localized `L²` decay of `∇ G ∇ᴴ`**, uniform in the lattice spacing. -/
theorem norm_star_dotProduct_covariantDiffMatrix_inv_covariantBlockOperator_mulVec_conjTranspose_le
    (S : (ι → ZMod (L * N)) → ι → Prop) [∀ x μ, Decidable (S x μ)] (o : List ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {a γ ε₀ D : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hB : ∀ v, γ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (covariantBlockOperator S o U a *ᵥ v)))
    (hε₀ : 0 ≤ ε₀)
    (hs : Fintype.card ι * (Fintype.card n + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
      a * (Real.cosh (Fintype.card ι * ε₀) - 1) * Fintype.card n ^ 2 ≤ γ / 4)
    {g h : ((ι → ZMod (L * N)) × ι) × n → ℂ}
    (hD : ∀ b b', g b ≠ 0 → h b' ≠ 0 → D ≤ torusDist b.1.1 b'.1.1) :
    ‖star g ⬝ᵥ (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ
        ((covariantBlockOperator S o U a)⁻¹ *ᵥ
          (((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U)ᴴ *ᵥ h)))‖ ≤
      Real.sqrt 8 * (1 + 2 * (Fintype.card ι * (ε₀ * Real.exp ε₀) ^ 2) / γ) *
        Real.exp (-(ε₀ * (D / L))) *
        (Real.sqrt (RCLike.re (star g ⬝ᵥ g)) * Real.sqrt (RCLike.re (star h ⬝ᵥ h))) := by
  let _ : PseudoMetricSpace (ι → ZMod (L * N)) := torusPseudoMetricSpace (L * N)
  let _ : PseudoMetricSpace ((ι → ZMod (L * N)) × n) := torusColourPseudoMetricSpace (L * N) n
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hh0
  set ε := ε₀ / L with hεdef
  have hε : 0 ≤ ε := div_nonneg hε₀ hL0.le
  set F : Set (ι → ZMod (L * N)) := {y | ∃ μ i, h ((y, μ), i) ≠ 0}
  set r : (ι → ZMod (L * N)) → ℝ := fun x ↦ ε * Metric.infDist x F
  have hlip : ∀ x y, |r x - r y| ≤ ε * torusDist x y := fun x y ↦
    abs_mul_infDist_sub_mul_infDist_le hε F x y
  have hr : ∀ x μ, |r x - r (x + Pi.single μ 1)| ≤ ε := fun x μ ↦ (hlip x _).trans (by
    have := torusDist_add_single_le x μ
    nlinarith)
  have hr' : ∀ x μ, |-r x - -r (x + Pi.single μ 1)| ≤ ε := fun x μ ↦ by
    rw [show -r x - -r (x + Pi.single μ 1) = -(r x - r (x + Pi.single μ 1)) by ring, abs_neg]
    exact hr x μ
  set η := Real.sqrt (Fintype.card ι) * (ε₀ * Real.exp ε₀)
  have hη2 : η ^ 2 = Fintype.card ι * (ε₀ * Real.exp ε₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : ((L : ℝ) * (Real.exp ε - 1)) ^ 2 ≤ (ε₀ * Real.exp ε₀) ^ 2 := by
    have h1 := mul_exp_div_sub_one_le hL hε₀
    have h0 : 0 ≤ (L : ℝ) * (Real.exp ε - 1) :=
      mul_nonneg hL0.le (by linarith [Real.add_one_le_exp ε])
    exact pow_le_pow_left₀ h0 h1 2
  have hcomm : ∀ v, _ ≤ η ^ 2 * RCLike.re (star v ⬝ᵥ v) := fun v ↦
    (re_star_dotProduct_covariantDiffMatrix_exp_conj_sub_le S U r hr v).trans (by
      rw [hη2]
      have hv := re_star_dotProduct_nonneg v
      gcongr)
  have hcomm' : ∀ v : (ι → ZMod (L * N)) × n → ℂ,
      RCLike.re (star ((diagonal (fun b : ((ι → ZMod (L * N)) × ι) × n ↦
          (Real.exp (-r b.1.1) : ℂ)) * ((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *
            diagonal (fun p : (ι → ZMod (L * N)) × n ↦ (Real.exp (r p.1) : ℂ)) -
          (L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v) ⬝ᵥ
        ((diagonal (fun b : ((ι → ZMod (L * N)) × ι) × n ↦ (Real.exp (-r b.1.1) : ℂ)) *
          ((L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *
            diagonal (fun p : (ι → ZMod (L * N)) × n ↦ (Real.exp (r p.1) : ℂ)) -
          (L : ℝ) • covariantDiffMatrix (Pi.single · 1) S U) *ᵥ v)) ≤
        η ^ 2 * RCLike.re (star v ⬝ᵥ v) := fun v ↦ by
    have h1 := re_star_dotProduct_covariantDiffMatrix_exp_conj_sub_le S U (fun x ↦ -r x) hr' v
    simp only [neg_neg] at h1
    refine h1.trans ?_
    rw [hη2]
    have hv := re_star_dotProduct_nonneg v
    gcongr
  have hconj := fun v ↦ re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian
    (isHermitian_covariantBlockOperator S o U a)
    (fun p ↦ sum_cosh_div_sub_one_mul_norm_covariantBlockOperator_apply_le S o U ha hε₀ p)
    (a := fun p ↦ r p.1) (fun p q ↦ hlip p.1 q.1) v
  have hh : ∀ b, h b ≠ 0 → r b.1.1 = 0 := fun b hb ↦ by
    have : b.1.1 ∈ F := show ∃ μ i, h ((b.1.1, μ), i) ≠ 0 from ⟨b.1.2, b.2, hb⟩
    simp only [r, Metric.infDist_zero_of_mem this, mul_zero]
  have hg : ∀ b, g b ≠ 0 → ε₀ * (D / L) ≤ r b.1.1 := fun b hb ↦ by
    have hF : D ≤ Metric.infDist b.1.1 F :=
      (Metric.le_infDist ⟨b₀.1.1, show ∃ μ i, h ((b₀.1.1, μ), i) ≠ 0 from
        ⟨b₀.1.2, b₀.2, hb₀⟩⟩).2 fun y hy ↦ by
          obtain ⟨μ, i, hi⟩ := hy
          exact hD b ((y, μ), i) hb hi
    calc ε₀ * (D / L) = ε * D := by rw [hεdef]; ring
      _ ≤ r b.1.1 := mul_le_mul_of_nonneg_left hF hε
  have h₀ := norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_exp_conj hγ hs hB
    (re_star_dotProduct_smul_covariantDiffMatrix_mulVec_le S o U ha) hconj hcomm hcomm' hh hg
  rwa [hη2] at h₀


end Green

end LatticeGauge
