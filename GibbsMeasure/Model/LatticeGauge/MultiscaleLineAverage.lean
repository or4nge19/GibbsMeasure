/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauSolve
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneForm

/-!
# The multiscale line average of gauge fields

T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.16), (3.35); the averaging of CMP 98
(1985), Sect. C (the operation `Q_0` of line integrals `[x, x(c)]` transported to the corner),
at the linear order.

On the torus `(ℤ/n)^ι` with a unitary gauge field `U` on `ℂ^κ`, nested domains `Ω` and an order
`o` of the directions, a block of side `L ^ j` has the axial transport `T_j(x)` from its corner to
each of its sites (`blockTransport`; on the cells of the layers it is `layerTransport`,
`layerTransport_eq_blockTransport`). The straight transport of `t` steps along `μ` is
`P_t(x)` (`lineTransport`). For a field `w` on the sites and a `1`-form `v` on the links:

* **the block sum of level `j`** (CMP 99 (3.19), in the normalisation of sums):
  `(Q'_j w)(y) = ∑_{x ∈ B_j(y)} T_j(x) w(x)` (`levelBlockSum`);
* **the line sum of level `j`** on the bond from the block of `y` along `μ` (CMP 98 Sect. C):
  `(Q_j v)(y, μ) = ∑_{x ∈ B_j(y)} ∑_{t < L^j} T_j(x) P_t(x) v(x + t e μ, μ)` (`levelLineSum`),
  the transported sums of `v` along the `L ^ j` lines of length `L ^ j` from the block of `y` to
  the next block along `μ`.

**The intertwining with the covariant gradient** (`levelLineSum_torusDiffMatrix_mulVec`): for
every field `U`, the line sums of a gradient telescope,
`Q_j(D_U w)(y, μ) = ∑_{x ∈ B_j(y)} T_j(x) P_{L^j}(x) w(x + L^j e μ) - (Q'_j w)(y)`. At `U = 1`
(`levelLineSum_one_torusDiffMatrix_mulVec`) the first sum is the block sum of the next block:
`Q_j(D w)(y, μ) = (Q'_j w)(y + L^j e μ) - (Q'_j w)(y)`, CMP 98 (63) at the flat field. A block of
side `L ^ j` made of cells of layers `≤ j` has vanishing block sum when all its cells have
(`levelBlockSum_one_eq_zero`), so at `U = 1` the line sums of the bonds between two such blocks
vanish on the gradients of the fields with vanishing cell sums: the averaging energy of CMP 99
(3.16) (`lineAverageEnergy`) is invariant under the gauge transformations `N(Q')` of CMP 96 (2.7)
(`lineAverageEnergy_one_add_gradient`).

**A non-source reading of the bond set** (`IsPrintedLevelBond`: the bonds with an end block of
layer `j`; not the set of CMP 99 (3.16), whose `Λ_j`, read as a set of bonds by CMP 96 (1984),
223, p. 224, (2.3), is `IsLevelBond`) also contains interface bonds into blocks inside a coarser
cell;
the energy over it (`printedLineAverageEnergy`) is the energy plus those bonds
(`printedLineAverageEnergy_eq`, `isLevelBond_iff`), agrees with it when every printed bond joins
blocks of layers `≤ j` (`lineAverageEnergy_eq_printedLineAverageEnergy`), and is at least the
energy (`lineAverageEnergy_le_printedLineAverageEnergy`).
At `U ≠ 1` the first sum differs from `V(y, μ) (Q'_j w)(y + L^j e μ)` by the holonomies of the
loops of two adjacent blocks: the curvature defect of CMP 98 (60)–(63).

**The bonds of level `j`** (`IsLevelBond`, CMP 99 (3.16), `b ∈ Λ_j`): `y` is a corner of a block
of side `L ^ j`, the blocks of `y` and of `y + L^j e μ` have layers `≤ j`, one of them has
layer `j`, and the bond meets `S`. Their weights are `a (L^j)^{-d-4}` (`levelBondWeight`): with
`Q_j` a sum of `L^{j(d+1)}` link values, `a ℓ^{d-2} |ℓ^{-d-1} Q_j v|²` is the term of (3.16).

**Small plaquettes at `S`** (`IsSmallAt`): every plaquette with a corner `z ∈ S` has holonomy
within `ε₀ ℓ(z)^{-2}` of `1`. This is regularity data in the sense of CMP 99 (3.35) (`|∇A| <
O(1) M α₀ ℓ^{-2}` in a gauge on the cubes meeting `S`), on all the plaquettes touching `S`,
including those that straddle two cells. It holds at `U = 1` (`isSmallAt_one`), is gauge invariant
(`isSmallAt_gaugeTransform`), and gives the plaquette hypothesis of the scalar estimates on the
cells of `S` (`IsSmallAt.cell`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### Transports -/

section Transport

variable {G : Type*} [Group G]

/-- **The axial transport of a block of side `L ^ j`**: along the axial contour (order `o`) from
the corner of the `j`-block of `x` to `x`. -/
def blockTransport (o : List ι) (L j : ℕ) (U : LatticeLink (ι → ZMod n) ι → G)
    (x : ι → ZMod n) : G :=
  pathHolonomy (Pi.single · 1) U (blockCorner L j x)
    (axialWord o fun μ ↦ (((x μ - blockCorner L j x μ).val : ℕ) : ℤ))

/-- The axial transport of the cells is that of the blocks of their own layer. -/
theorem layerTransport_eq_blockTransport (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → G) (x : ι → ZMod n) :
    layerTransport o L k Ω U x = blockTransport o L (layer k Ω x) U x :=
  rfl

/-- **The straight transport** of `t` steps along `μ` from `x`. -/
def lineTransport (U : LatticeLink (ι → ZMod n) ι → G) (x : ι → ZMod n) (μ : ι) (t : ℕ) : G :=
  pathHolonomy (Pi.single · 1) U x (List.replicate t (μ, true))

omit [Fintype ι] in
theorem lineTransport_zero (U : LatticeLink (ι → ZMod n) ι → G) (x : ι → ZMod n) (μ : ι) :
    lineTransport U x μ 0 = 1 :=
  rfl

omit [Fintype ι] in
/-- One more step of a straight transport. -/
theorem lineTransport_succ (U : LatticeLink (ι → ZMod n) ι → G) (x : ι → ZMod n) (μ : ι)
    (t : ℕ) :
    lineTransport U x μ (t + 1) =
      lineTransport U x μ t * U ⟨x + t • (Pi.single μ 1 : ι → ZMod n), μ⟩ := by
  rw [lineTransport, List.replicate_succ', pathHolonomy_append, pathEnd_replicate,
    pathHolonomy_singleton]
  rfl

end Transport

/-! ### Level sums -/

section Sums

variable [NeZero n]

/-- **The block sum of level `j`**: `(Q'_j w)(y) = ∑_{x ∈ B_j(y)} T_j(x) w(x)`, `B_j(y)` the sites
with `j`-block corner `y` (CMP 99 (3.19), normalised as a sum). -/
noncomputable def levelBlockSum (o : List ι) (L j : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : (ι → ZMod n) × κ → ℂ)
    (y : ι → ZMod n) : 𝔼 :=
  ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
    ((blockTransport o L j U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (euclideanField w x)

/-- **The line sum of level `j`** on the bond from the `j`-block of `y` along `μ` (CMP 98, Sect. C,
the operation `Q_0`, normalised as a sum): the transported sums of the `1`-form `v` along the
`L ^ j` straight lines of length `L ^ j` starting in the block,
`(Q_j v)(y, μ) = ∑_{x ∈ B_j(y)} ∑_{t < L^j} T_j(x) P_t(x) v(x + t e μ, μ)`. -/
noncomputable def levelLineSum (o : List ι) (L j : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (y : ι → ZMod n) (μ : ι) : 𝔼 :=
  ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ∑ t ∈ range (L ^ j),
    ((blockTransport o L j U x * lineTransport U x μ t : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
      (euclideanField v (x + t • (Pi.single μ 1 : ι → ZMod n), μ))

/-- **The line sums of a gradient telescope** (every `U`):
`Q_j(D_U w)(y, μ) = ∑_{x ∈ B_j(y)} T_j(x) P_{L^j}(x) w(x + L^j e μ) - (Q'_j w)(y)`. -/
theorem levelLineSum_torusDiffMatrix_mulVec (o : List ι) (L j : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : (ι → ZMod n) × κ → ℂ)
    (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j U (torusDiffMatrix U *ᵥ w) y μ =
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
        ((blockTransport o L j U x * lineTransport U x μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (euclideanField w (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))) -
        levelBlockSum o L j U w y := by
  rw [levelLineSum, levelBlockSum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  set F : ℕ → 𝔼 := fun t ↦
    ((blockTransport o L j U x * lineTransport U x μ t : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
      (euclideanField w (x + t • (Pi.single μ 1 : ι → ZMod n))) with hF
  have hstep : ∀ t, ((blockTransport o L j U x * lineTransport U x μ t :
      unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (torusDiffMatrix U *ᵥ w) (x + t • (Pi.single μ 1 : ι → ZMod n), μ)) =
      F (t + 1) - F t := by
    intro t
    have hD : euclideanField (torusDiffMatrix U *ᵥ w) (x + t • (Pi.single μ 1 : ι → ZMod n), μ) =
        (U ⟨x + t • (Pi.single μ 1 : ι → ZMod n), μ⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w (x + t • (Pi.single μ 1 : ι → ZMod n) + Pi.single μ 1)) -
          euclideanField w (x + t • (Pi.single μ 1 : ι → ZMod n)) := by
      ext i
      simp only [euclideanField, torusDiffMatrix, covariantDiffMatrix_mulVec, ite_true]
    rw [hD, map_sub, hF]
    simp only [lineTransport_succ, succ_nsmul, add_assoc, ← mul_assoc]
    rfl
  simp only [hstep]
  rw [sum_range_sub F (L ^ j)]
  simp [hF, lineTransport_zero]

omit [Fintype ι] in
/-- The block corners of a translate by `L ^ j e μ` are the translates of the block corners, if
`L ^ j` divides the side. -/
theorem blockCorner_add_pow_smul_single {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n)
    (x : ι → ZMod n) (μ : ι) :
    blockCorner L j (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      blockCorner L j x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
  have hb : 0 < L ^ j := pow_pos hL j
  have key : ∀ z : ZMod n, ((z.val / L ^ j * L ^ j : ℕ) : ZMod n) =
      z - ((z.val % L ^ j : ℕ) : ZMod n) := by
    intro z
    have h := Nat.mod_add_div z.val (L ^ j)
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, mul_comm, add_comm, h, ZMod.natCast_zmod_val]
  funext ν
  simp only [blockCorner, Pi.add_apply, Pi.smul_apply, Pi.single_apply, key]
  by_cases hν : ν = μ
  · subst hν
    simp only [ite_true, nsmul_eq_mul, mul_one]
    have hmod : ((x ν + (L ^ j : ℕ)).val % L ^ j) = (x ν).val % L ^ j := by
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hLn, ZMod.val_natCast, Nat.add_mod,
        Nat.mod_mod_of_dvd _ hLn, Nat.mod_self, add_zero, Nat.mod_mod]
    push_cast at hmod ⊢
    rw [hmod]
    ring
  · simp [hν]

omit [DecidableEq κ] in
/-- At the flat field the block sum is the plain sum. -/
theorem levelBlockSum_one (o : List ι) (L j : ℕ) (w : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) :
    levelBlockSum o L j 1 w y = ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
      euclideanField w x := by
  simp [levelBlockSum, blockTransport]

/-- **The flat intertwining** (CMP 98 (63) at `U = 1`): if `L ^ j` divides the side,
`Q_j(D w)(y, μ) = (Q'_j w)(y + L^j e μ) - (Q'_j w)(y)`. -/
theorem levelLineSum_one_torusDiffMatrix_mulVec (o : List ι) {L j : ℕ} (hL : 0 < L)
    (hLn : L ^ j ∣ n) (w : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j 1 (torusDiffMatrix 1 *ᵥ w) y μ =
      levelBlockSum o L j 1 w (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) -
        levelBlockSum o L j 1 w y := by
  rw [levelLineSum_torusDiffMatrix_mulVec]
  simp only [levelBlockSum_one]
  congr 1
  have h1 : ∀ x : ι → ZMod n, ((blockTransport o L j 1 x * lineTransport 1 x μ (L ^ j) :
      unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := fun x ↦ by
    simp [blockTransport, lineTransport]
  simp only [h1, one_apply_eq_self]
  set a := (L ^ j) • (Pi.single μ 1 : ι → ZMod n)
  refine sum_nbij' (· + a) (· - a) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
    (fun x _ ↦ ?_) (fun x _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [blockCorner_add_pow_smul_single hL hLn, hx]
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have := blockCorner_add_pow_smul_single hL hLn (x - a) μ
    rw [sub_add_cancel, hx] at this
    exact (add_right_cancel this.symm)
  · simp
  · simp

omit [DecidableEq κ] in
/-- **A block made of cells with vanishing sums has vanishing sum** (at `U = 1`): if every site of
the `j`-block of `y` has layer `≤ j` and every cell has vanishing sum, the block sum vanishes. -/
theorem levelBlockSum_one_eq_zero {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) {j : ℕ} {w : (ι → ZMod n) × κ → ℂ}
    (hw : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), euclideanField w x = 0)
    {y : ι → ZMod n} (hy : ∀ x, blockCorner L j x = y → layer k Ω x ≤ j) :
    levelBlockSum o L j 1 w y = 0 := by
  obtain ⟨hL, -, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  rw [levelBlockSum_one]
  set s := univ.filter (fun x ↦ blockCorner L j x = y)
  rw [← sum_fiberwise_of_maps_to (g := layerCorner L k Ω) (t := s.image (layerCorner L k Ω))
    fun x hx ↦ mem_image_of_mem _ hx]
  refine sum_eq_zero fun c hc ↦ ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hc
  have hx₀y : blockCorner L j x₀ = y := (mem_filter.1 hx₀).2
  have hfil : s.filter (fun x ↦ layerCorner L k Ω x = layerCorner L k Ω x₀) =
      univ.filter (fun x ↦ layerCorner L k Ω x = layerCorner L k Ω x₀) := by
    ext x
    simp only [s, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hx
    have hlay : layer k Ω x = layer k Ω x₀ := by
      rw [← layer_layerCorner hL0 hΩ hblock x, hx, layer_layerCorner hL0 hΩ hblock]
    have hb : blockCorner L (layer k Ω x₀) x = blockCorner L (layer k Ω x₀) x₀ := by
      have h1 : layerCorner L k Ω x = blockCorner L (layer k Ω x₀) x := by
        rw [layerCorner, hlay]
      rw [← h1, hx]
      rfl
    rw [blockCorner_eq_of_le hL0 (hy x₀ hx₀y) hb, hx₀y]
  rw [hfil]
  exact hw _ (layerCorner_layerCorner hL0 hΩ hblock x₀)

omit [DecidableEq κ] in
/-- The line sums are additive in the `1`-form. -/
theorem levelLineSum_add (o : List ι) (L j : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v v' : ((ι → ZMod n) × ι) × κ → ℂ)
    (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j U (v + v') y μ =
      levelLineSum o L j U v y μ + levelLineSum o L j U v' y μ := by
  have he : ∀ z, euclideanField (v + v') z = euclideanField v z + euclideanField v' z :=
    fun z ↦ by ext i; rfl
  simp only [levelLineSum, he, map_add, sum_add_distrib]

/-! ### The bonds of the levels and the averaging energy -/

/-- **The bonds of level `j`** (CMP 99 (3.16), `b ∈ Λ_j`, between blocks of layers `≤ j`): `y` is
the corner of a block of side `L ^ j`, the blocks of `y` and of `y + L^j e μ` have layers `≤ j`,
one of them has layer `j`, and the bond meets `S`. -/
def IsLevelBond (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (j : ℕ)
    (y : ι → ZMod n) (μ : ι) : Prop :=
  blockCorner L j y = y ∧
    (∀ x, blockCorner L j x = y → layer k Ω x ≤ j) ∧
    (∀ x, blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) → layer k Ω x ≤ j) ∧
    (layer k Ω y = j ∨ layer k Ω (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) = j) ∧
    (y ∈ S ∨ y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) ∈ S)

instance (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (j : ℕ)
    (y : ι → ZMod n) (μ : ι) : Decidable (IsLevelBond S L k Ω j y μ) := by
  unfold IsLevelBond
  infer_instance

/-- **The weight of a bond of level `j`**: `a (L^j)^{-d-4}`, so that `a ℓ^{d-2} |ℓ^{-d-1} Q_j v|²`
of CMP 99 (3.16) is `levelBondWeight ‖Q_j v‖²` for the line sums `Q_j` normalised as sums. -/
noncomputable def levelBondWeight (d L j : ℕ) (a : ℝ) : ℝ :=
  a / ((L : ℝ) ^ j) ^ (d + 4)

/-- **The averaging energy of a `1`-form** (CMP 99 (3.16)):
`∑_{j ≤ k} ∑_{bonds of level j} a (L^j)^{-d-4} ‖(Q_j v)(y, μ)‖²`. -/
noncomputable def lineAverageEnergy (S : Finset (ι → ZMod n)) (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (a : ℝ) (v : ((ι → ZMod n) × ι) × κ → ℂ) : ℝ :=
  ∑ j ∈ range (k + 1), ∑ y, ∑ μ, if IsLevelBond S L k Ω j y μ then
    levelBondWeight (Fintype.card ι) L j a * ‖levelLineSum o L j U v y μ‖ ^ 2 else 0

/-- **The averaging energy is invariant under the gauge transformations with vanishing cell sums**
(at `U = 1`; CMP 96 (2.7), CMP 99 (3.16)–(3.21)): if `L ^ k` divides the side and every cell sum of
`w` vanishes, `lineAverageEnergy (v + D w) = lineAverageEnergy v`. -/
theorem lineAverageEnergy_one_add_gradient {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) {w : (ι → ZMod n) × κ → ℂ}
    (hw : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), euclideanField w x = 0) :
    lineAverageEnergy S o L k Ω 1 a (v + torusDiffMatrix 1 *ᵥ w) =
      lineAverageEnergy S o L k Ω 1 a v := by
  have hL0 : 0 < L := hgeom.one_le
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun μ _ ↦ ?_
  split_ifs with hb
  · obtain ⟨-, hy, hy', -, -⟩ := hb
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
    rw [levelLineSum_add, levelLineSum_one_torusDiffMatrix_mulVec o hL0 hLn,
      levelBlockSum_one_eq_zero hgeom o hw hy, levelBlockSum_one_eq_zero hgeom o hw hy', sub_zero,
      add_zero]
  · rfl

end Sums

/-! ### Small plaquettes at `S` -/

section Small

/-- **Small plaquettes at `S`** (regularity data, CMP 99 (3.35) on the plaquettes): every
plaquette with a corner `z ∈ S` has holonomy within `ε₀ ℓ(z)^{-2}` of `1`. -/
def IsSmallAt (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε₀ : ℝ) : Prop :=
  ∀ x μ ν, ∀ z, (z = x ∨ z = x + Pi.single μ 1 ∨ z = x + Pi.single ν 1 ∨
      z = x + Pi.single μ 1 + Pi.single ν 1) → z ∈ S →
    ‖((squareHolonomy (Pi.single · 1) U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      ε₀ / layerScale L k Ω z ^ 2

omit [DecidableEq κ] in
/-- **Witness**: the flat field has small plaquettes at every `S`. -/
theorem isSmallAt_one (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : IsSmallAt (κ := κ) S L k Ω 1 ε₀ := by
  intro x μ ν z _ _
  simp only [squareHolonomy, Pi.one_apply, mul_one, inv_one, OneMemClass.coe_one, sub_self,
    norm_zero]
  positivity

omit [DecidableEq κ] in
/-- **Witness**: small plaquettes are a gauge-invariant condition, so every field gauge
equivalent to the flat field has them. -/
theorem isSmallAt_gaugeTransform {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {ε₀ : ℝ} (hU : IsSmallAt S L k Ω U ε₀) (u : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) :
    IsSmallAt S L k Ω
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) ε₀ := by
  intro x μ ν z hz hzS
  rw [squareHolonomy_gaugeTransform]
  have h : ((u x * squareHolonomy (Pi.single · 1) U x μ ν * (u x)⁻¹ :
      unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1 =
      (u x : 𝔼 →L[ℂ] 𝔼) * (((squareHolonomy (Pi.single · 1) U x μ ν :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1) * ((star (u x) : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) := by
    rw [← Unitary.star_eq_inv, mul_sub, sub_mul, mul_one, Unitary.coe_star,
      Unitary.mul_star_self_of_mem (u x).2]
    rfl
  rw [h, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  exact hU x μ ν z hz hzS

omit [DecidableEq κ] in
theorem IsSmallAt.mono {S : Finset (ι → ZMod n)} {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {ε₀ ε₁ : ℝ}
    (hU : IsSmallAt S L k Ω U ε₀) (hε : ε₀ ≤ ε₁) : IsSmallAt S L k Ω U ε₁ :=
  fun x μ ν z hz hzS ↦ (hU x μ ν z hz hzS).trans
    (div_le_div_of_nonneg_right hε (by unfold layerScale; positivity))

omit [DecidableEq κ] in
/-- **Small plaquettes at `S` give the plaquette hypothesis of the cells of `S`** (the hypothesis
of `exists_norm_inv_cornerGreenSq_apply_le`): for `S` a union of cells, every plaquette of the
cell of a corner `c ∈ S` is within `ε₀ ℓ(c)^{-2}` of `1`. -/
theorem IsSmallAt.cell [NeZero n] [LinearOrder ι] {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {ε₀ : ℝ} (hU : IsSmallAt S L k Ω U ε₀) (hgeom : IsMultiscaleGeometry L k Ω)
    (hS : ∀ x, x ∈ S ↔ layerCorner L k Ω x ∈ S) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (hcS : c ∈ S) (p : LatticePlaquette (ι → ZMod n) ι) (hp : p.InCornerBox c (L ^ layer k Ω c)) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      ε₀ / layerScale L k Ω c ^ 2 := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨i, hi, -, -⟩ := hp
  have hcell : layerCorner L k Ω p.site = c := by
    rw [← hi]
    exact layerCorner_cornerBoxSite hL hLn hΩ hblock hc i
  have hpS : p.site ∈ S := (hS _).2 (hcell ▸ hcS)
  have hscale : layerScale L k Ω p.site = layerScale L k Ω c := by
    rw [layerScale, layerScale, ← layer_layerCorner hL hΩ hblock p.site, hcell]
  rw [← hscale]
  exact hU p.site p.dir1 p.dir2 p.site (Or.inl rfl) hpS

end Small

/-! ### A non-source reading of the bond set of CMP 99 (3.16) -/

section Printed

variable [NeZero n]

/-- **A non-source reading of the bonds of CMP 99 (3.16)**: the bonds of the lattice of blocks of
side `L ^ j` with an end block of layer `j`, meeting `S`. CMP 96 (1984), 223, p. 224, (2.3) defines
`Λ_j` for sets of sites and of bonds, so the source set is `IsLevelBond`; this reading (an earlier
misreading of ours, not Bałaban's) is kept for `printedLineAverageEnergy_circle_ne`, which refutes
only it. -/
def IsPrintedLevelBond (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (j : ℕ) (y : ι → ZMod n) (μ : ι) : Prop :=
  blockCorner L j y = y ∧
    (layer k Ω y = j ∨ layer k Ω (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) = j) ∧
    (y ∈ S ∨ y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) ∈ S)

instance (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (j : ℕ)
    (y : ι → ZMod n) (μ : ι) : Decidable (IsPrintedLevelBond S L k Ω j y μ) := by
  unfold IsPrintedLevelBond
  infer_instance

omit [NeZero n] in
/-- **The bonds of `lineAverageEnergy` are the printed bonds between blocks of layers `≤ j`.** -/
theorem isLevelBond_iff {S : Finset (ι → ZMod n)} {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {j : ℕ} {y : ι → ZMod n} {μ : ι} :
    IsLevelBond S L k Ω j y μ ↔ IsPrintedLevelBond S L k Ω j y μ ∧
      (∀ x, blockCorner L j x = y → layer k Ω x ≤ j) ∧
      (∀ x, blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) →
        layer k Ω x ≤ j) := by
  unfold IsLevelBond IsPrintedLevelBond
  tauto

/-- **The averaging energy with the printed bonds** of CMP 99 (3.16). -/
noncomputable def printedLineAverageEnergy (S : Finset (ι → ZMod n)) (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (a : ℝ) (v : ((ι → ZMod n) × ι) × κ → ℂ) : ℝ :=
  ∑ j ∈ range (k + 1), ∑ y, ∑ μ, if IsPrintedLevelBond S L k Ω j y μ then
    levelBondWeight (Fintype.card ι) L j a * ‖levelLineSum o L j U v y μ‖ ^ 2 else 0

omit [DecidableEq κ] in
/-- **The printed energy is the energy plus the interface bonds**: the printed bonds that are
not bonds of `lineAverageEnergy` are those with an end block containing a site of layer `> j`. -/
theorem printedLineAverageEnergy_eq (S : Finset (ι → ZMod n)) (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (a : ℝ) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    printedLineAverageEnergy S o L k Ω U a v = lineAverageEnergy S o L k Ω U a v +
      ∑ j ∈ range (k + 1), ∑ y, ∑ μ,
        if IsPrintedLevelBond S L k Ω j y μ ∧ ¬ IsLevelBond S L k Ω j y μ then
          levelBondWeight (Fintype.card ι) L j a * ‖levelLineSum o L j U v y μ‖ ^ 2 else 0 := by
  simp only [printedLineAverageEnergy, lineAverageEnergy, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun μ _ ↦ ?_
  by_cases hb : IsLevelBond S L k Ω j y μ
  · have hp := (isLevelBond_iff.1 hb).1
    simp [hb, hp]
  · by_cases hp : IsPrintedLevelBond S L k Ω j y μ <;> simp [hb, hp]

omit [DecidableEq κ] in
/-- **The two energies agree where every printed bond joins blocks of layers `≤ j`** (in
particular in one layer, and whenever no block of layer `j` borders a coarser block): nothing
downstream depends on the reading of (3.16) away from the interfaces. -/
theorem lineAverageEnergy_eq_printedLineAverageEnergy {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    (h : ∀ j ∈ range (k + 1), ∀ y μ, IsPrintedLevelBond S L k Ω j y μ →
      (∀ x, blockCorner L j x = y → layer k Ω x ≤ j) ∧
      (∀ x, blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) → layer k Ω x ≤ j))
    (o : List ι) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    lineAverageEnergy S o L k Ω U a v = printedLineAverageEnergy S o L k Ω U a v := by
  rw [printedLineAverageEnergy_eq, left_eq_add]
  refine sum_eq_zero fun j hj ↦ sum_eq_zero fun y _ ↦ sum_eq_zero fun μ _ ↦ ?_
  rw [ite_eq_right fun hb ↦ hb.2 (isLevelBond_iff.2 ⟨hb.1, h j hj y μ hb.1⟩)]

omit [DecidableEq κ] in
/-- The energy is at most the printed energy. -/
theorem lineAverageEnergy_le_printedLineAverageEnergy (S : Finset (ι → ZMod n)) (o : List ι)
    (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {a : ℝ} (ha : 0 ≤ a)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    lineAverageEnergy S o L k Ω U a v ≤ printedLineAverageEnergy S o L k Ω U a v := by
  rw [printedLineAverageEnergy_eq, le_add_iff_nonneg_right]
  refine sum_nonneg fun j _ ↦ sum_nonneg fun y _ ↦ sum_nonneg fun μ _ ↦ ?_
  split_ifs
  · exact mul_nonneg (div_nonneg ha (by positivity)) (by positivity)
  · exact le_rfl

end Printed


end LatticeGauge.Multiscale
