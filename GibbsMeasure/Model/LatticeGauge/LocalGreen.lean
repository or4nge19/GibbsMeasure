/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincare
public import GibbsMeasure.Model.LatticeGauge.AxialGauge
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The covariant block Laplacian of a small gauge field is bounded below

Let the torus `(ℤ/LN)^ι` (`d = #ι` directions) be divided into the blocks of side `L` of
`torusBlockIndex`, and let a matter field `φ` take values in a complex Hilbert space `H` (the
fibre), transported by a gauge field `U` with values in the unitaries of `H →L[ℂ] H`.

**Objects.**
* `torusBlockSite L N z i`: the site `L z + i` at position `i : ι → Fin L` in the block `z`;
  `torusBlockChart` identifies the torus with blocks times positions, so that sums over the torus
  are sums over blocks of sums over the box `ι → Fin L` (`sum_eq_sum_sum_torusBlockSite`).
* `innerBlockEnergy φ`, `covariantInnerBlockEnergy U φ`: the energies
  `∑ ‖φ (x + e μ) - φ x‖ ^ 2`, `∑ ‖U(x, μ) φ (x + e μ) - φ x‖ ^ 2` of the bonds inside the blocks;
  for every domain that is a union of blocks the Neumann energy is at least this.
* `torusBlockMean φ`: the average of `φ` over the block of each site.
* `torusBlockTransport o U x`: the transport along the axial contour (order `o`) from the centre
  of the block of `x` to `x`; `covariantBlockMean o U φ x`: the covariant block average, the
  average of the transported values over the block, transported back to `x`. These are gauge
  covariant (`torusBlockTransport_gaugeTransform`, `covariantBlockMean_gaugeTransform`), and the
  energy is gauge invariant (`covariantInnerBlockEnergy_gaugeTransform`).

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

## References

* T. Bałaban, *Regularity and decay of lattice Green's functions*, Comm. Math. Phys. 89 (1983),
  (1.8), (2.27)–(2.28): the lower bound `-Δ^{η,N}_{A,Ω} + a P_k(A) ≥ γ₀`, for regular fields `A`.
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem torusBlockMean_torusBlockSite (φ : (ι → ZMod (L * N)) → H) (z : ι → ZMod N)
    (i : ι → Fin L) :
    torusBlockMean L N φ (torusBlockSite L N z i) =
      (Fintype.card (ι → Fin L) : ℝ)⁻¹ • ∑ j, φ (torusBlockSite L N z j) := by
  rw [torusBlockMean, torusBlockIndex_torusBlockSite]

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

/-- The **covariant energy** `∑ ‖U(x, μ) φ (x + e μ) - φ x‖ ^ 2` of the bonds `x → x + e μ` inside
the blocks of side `L`, for a gauge field with values in the unitaries of `H`. -/
noncomputable def covariantInnerBlockEnergy (L N : ℕ) [NeZero L] [NeZero N]
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (H →L[ℂ] H))
    (φ : (ι → ZMod (L * N)) → H) : ℝ :=
  ∑ x, ∑ μ, if (x μ).val % L + 1 < L then
    ‖(U ⟨x, μ⟩ : H →L[ℂ] H) (φ (x + Pi.single μ 1)) - φ x‖ ^ 2 else 0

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

/-- **Gauge invariance of the covariant energy.** -/
theorem covariantInnerBlockEnergy_gaugeTransform (u : (ι → ZMod (L * N)) → unitary (H →L[ℂ] H))
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (H →L[ℂ] H)) (φ : (ι → ZMod (L * N)) → H) :
    covariantInnerBlockEnergy L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        (fun x ↦ (u x : H →L[ℂ] H) (φ x)) = covariantInnerBlockEnergy L N U φ := by
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ ?_
  split_ifs
  · congr 1
    have h : ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ⟨x, μ⟩ :
        unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((u (x + Pi.single μ 1) : H →L[ℂ] H)
          (φ (x + Pi.single μ 1))) - (u x : H →L[ℂ] H) (φ x) =
        (u x : H →L[ℂ] H) ((U ⟨x, μ⟩ : H →L[ℂ] H) (φ (x + Pi.single μ 1)) - φ x) := by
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
    covariantInnerBlockEnergy_gaugeTransform u U φ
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

end LatticeGauge
