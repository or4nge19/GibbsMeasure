/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity.TraceHolder
public import GibbsMeasure.Mathlib.Analysis.Convex.SeparatelyConvex

/-!
# Reflected folds, the chessboard comparison through straightenings, and the pressure

A torus functional with a transfer-operator representation — a closing trace
`Z_𝕋[G₁ ⋯ G_r] = Tr(W 𝔖[G_r] ⋯ 𝔖[G₁])` of slab operators with a unitary closing factor `W` — is
compared with the functional of the straightened torus `𝕋⁰`, on which the reflected fold of each
slab content is a positive trace `Tr((𝔖[G]⋆ 𝔖[G])^k)`. This file collects the parts of that
argument which do not depend on the lattice: the telescoping of the reflected copies of a slab
operator, the iteration of the one-direction comparison over the directions of a frame, and the
pressure of a model whose partition functions are traces of powers.

## Main results

* `prod_ofFn_reflectedCopies` ([M] Proposition 8.3, the fold identity (8.2)): in a monoid, the
  `2k` reflected and translated copies `V_s Y V_s⁻¹`, `V_{s+1} Y⋆ V_s⁻¹` of one slab operator
  multiply in trace order to `V_k (Y⋆ Y)^k V_0⁻¹`.
* The Hölder inequality with a closing twist ([M] (8.3)) is the operator inequality
  `ContinuousLinearMap.norm_tsum_inner_unitary_mul_prod_ofFn_comp_pow_le`: with the closing trace
  (7.21) and the fold identity (8.2) it reads `|Z_𝕋[G₁ ⋯ G_{2k}]| ≤ ∏ⱼ Z_{𝕋⁰}[fold Gⱼ]^{1/(2k)}`.
* `norm_pow_prod_le_prod_cellMove` ([LP] Proposition `thm:slab-chessboard`, the iteration, for a
  class of arrays closed under the moves `layerMove` of the layers, with transformations depending
  on the source and the target layer; the full fold of a cell is `cellMove`), and its case
  `norm_pow_prod_le_prod_cellFold` ([LP] Proposition `thm:slab-chessboard`, the iteration;
  [M] Theorem 8.7, in any number of directions): on cell arrays, the one-direction comparisons
  `‖Z_a(𝔊)‖^{N_a} ≤ ∏ⱼ ‖Z_{a+1}(R_a^j 𝔊)‖` at the layer copies `R_a^j = layerCopy θ a j` iterate
  to `‖Z_0(𝔊)‖^{N_0 ⋯ N_{d-1}} ≤ ∏_κ ‖Z_d(Fold 𝔊_κ)‖`, the full folds `cellFold θ` of the cell
  contents; for one functional in every direction (a rectangular torus) this is
  `eq:slab-chessboard-rectangular` (`norm_pow_prod_le_prod_cellFold_const`).
* `mul_log_trace_pow_le`, `mul_log_trace_pow_le_add` ([M] Proposition 8.9): for a positive
  operator `T` of trace class with `Tr T^s > 0`, `s ↦ log Tr T^s` is convex and
  `(log Tr T^s)/s` non-increasing; with `SeparatelyConvex` this gives the pressure
  ([M] Lemma 8.8, `tendsto_div_prod_add_atTop`).
* `pressureError` ([M] Theorem 8.10): a chain `Z₁ ≤ Z₂ ≤ Z₃ ≤ Z₄` between the cubic torus and the
  elongated coordinate torus of the same volume has `0 ≤ Δ ≤ f(n/2, n/2, n/2) - f_∞`, and every
  logarithmic ratio in the chain is at most `n³ Δ`.
* [LP] Proposition 4.4, first part: with the pressure trace `Z = Tr (Y⋆ Y)^{n₁}`
  (`eq:slab-pressure-trace`) in each side, `u = log Z` has `p u(q) ≤ q u(p)`
  (`mul_log_trace_pow_le`, `HasAntitoneRatioOn`) and is convex in each side
  (`mul_log_trace_pow_le_add`, `IsSeparatelyConvexOn`); the pressure `u / (n₁ n₂ n₃)` is then
  non-increasing in each side (`div_prod_le_div_prod`) and converges to its finite infimum as
  all sides tend to infinity (`tendsto_div_prod_add_atTop`). The lattice instance on `∏ᵢ ℤ/mᵢ`
  is `AbelianGauge.cubicPressure_antitone`, `AbelianGauge.tendsto_cubicPressure`
  (`Model/AbelianGauge/SlabPressure`).

## Owed for the lattice instances

In the coordinate time-slice framework of `AbelianGauge` (slabs of a coordinate time direction,
mirror space `L²(G × J)` of the slice configurations and the modes) the closing trace
`eq:slab-trace` is `AbelianGauge.integral_trace_eq_tsum_inner_slabOp`, the Hilbert–Schmidt
property is `AbelianGauge.hasL2Kernel_slabOp` (with `eq:slab-kernel-bound` for slab integrands
of one step dominated by the square root of the Maxwell weight of a mirror,
`AbelianGauge.lintegral_slabAbsKernel_sq_ne_top`), the rules of `eq:slab-operator-rules` are
`AbelianGauge.slabOp_reflectIntegrand` (reflection), `AbelianGauge.slabOp_translate` (spatial
translations) and `AbelianGauge.slabOp_covariant_phase` with the mode signs
`ExteriorAlgebra.slabFermionMatrix_map_relabel`, and `eq:slab-fold-holder` is
`AbelianGauge.integral_trace_fold_eq` and `AbelianGauge.norm_integral_trace_pow_le_prod_fold`
(the fold started at the lower boundary of each slab, as in [LP]'s proof of Proposition 4.2),
for layers of `H` slabs `AbelianGauge.integral_trace_foldLayer_eq` and
`AbelianGauge.norm_integral_trace_layer_pow_le_prod_foldLayer`. A functional of cell arrays with
a layered slab-trace representation in the direction `a` satisfies the one-direction comparison
of `norm_pow_prod_le_prod_cellFold` (`AbelianGauge.norm_pow_le_prod_layerCopy`).
The chamber Berezin integral with Grassmann insertions is regrouped into slab fermion matrices
(`AffineSignedPerm.berezin_exp_chamberDirac_mul_eq_trace`), and `eq:slab-trace` with insertions
on the chamber functional is `AbelianGauge.chamberFunctional_halfSlab_eq_tsum_inner_slabOp`
(unconditional for fixed insertions:
`AbelianGauge.chamberFunctional_halfSlab_const_eq_tsum_inner_slabOp`); with the seam cancelling
the closing parity and the mirror weights split, every slab carries the reflection-symmetric
integrand (`AbelianGauge.chamberFunctional_halfSlab_eq_integral_trace_sym`,
`AbelianGauge.reflectIntegrand_chamberSymSlabIntegrand`), and the fold inequality of the chamber
functional in the time direction is
`AbelianGauge.norm_chamberFunctional_halfSlab_pow_le_prod_fold`.
On a rectangular torus `∏ᵢ ℤ/mᵢ` the iteration is [LP] `eq:slab-chessboard-rectangular` for even
fermion fields of the open cells of thick slabs in every coordinate direction
(`AbelianGauge.norm_cellArrayFunctional_pow_le_prod_cellMove`, `Model/AbelianGauge/
SlabChamberChessboard`): each direction is a time direction through `AbelianGauge.sliceIsometry`
and the cell contents are placed in the thick slab coordinates of each direction. Still owed for
[LP] Proposition 4.3 on `∏ᵢ ℤ/mᵢ`: bosonic factors of the cell integrands, and, for cells of
half-integer width, slabs between coordinate link planes. Owed for [LP] Proposition 4.1
`thm:slab-operators` (= [M] Theorem 7.17): the mirror spaces `𝓗(c) = L²(Y_c, μ_c)` of the
diagonal mirror families (cut cells, the photon gluing `eq:slab-photon-gluing`); the
straightening geometry (closing vectors `eq:slab-straight-vector`, cell representatives, box
embeddings) of the proof of [LP] Proposition 4.3 (= [M] Lemma 8.2, Proposition 8.6, Theorem 8.7).

The a priori bound [LP] `eq:diag-polynomial-apriori` is downstream of the diagonal slab
operators: the amplification [LP] `thm:diag-amplification` uses the diagonal chessboard
`eq:slab-chessboard-diagonal` on `D(n/2, n, n)` and the pressure error `eq:slab-pressure-error`,
i.e. slab operators at the mirrors `x₁ ± x₂ = c`. These mirrors cut plaquettes and cubes, so the
diagonal torus is not a product of a time cycle with a spatial torus and the coordinate
time-slice framework (`CubicalCochain.cellEquiv` of `T × Y`) does not apply; a signed
permutation of the coordinates carries coordinate mirrors to coordinate mirrors only. Owed for
it: the diagonal slab cell complex (`𝓜^j(c)`, `𝓧^j(c)`, `𝓑^j(c, c')`), the dual crossing variables
and the photon gluing `eq:slab-photon-gluing`, the mirror spaces `L²(Y_c, μ_c)`; and, at a
coordinate link plane, the identification `‖·‖_# = ‖·‖` of [LP] `prop:diag-local-norm` (stated
as not formalized in `Mathlib/Analysis/Fourier/WeylAlgebra`) and the coordinate bound
`eq:diag-coordinate-bound` of [LP] `prop:diag-coordinate-insertions` (slab operators with the
local operator insertions of a coordinate link plane).

## References

* [LP] *Reflection positivity for chamber QED on the infinite lattice* (paper host, `LPM1`, the
  current source): `eq:slab-schatten-holder` Schatten's inequality, Proposition 4.2
  `prop:slab-fold-holder` the fold identity and the Hölder inequality with a closing twist,
  Proposition 4.3 `thm:slab-chessboard` the chessboard estimates through the straightenings
  `eq:slab-three-untwistings`, Proposition 4.4 `prop:slab-pressure` the partition chain, the
  pressure error and the pressure trace.
* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host (the earlier
  source): Lemma 8.1 = [LP] `eq:slab-schatten-holder`, Proposition 8.3 = [LP] Proposition 4.2,
  Theorem 8.7 = [LP] Proposition 4.3, Lemma 8.8 and Proposition 8.9 = [LP] Proposition 4.4
  (monotonicity and convexity in the sides), Theorem 8.10 = [LP] Proposition 4.4 (chain and error).
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*,
  Proposition 3.2, Theorem 3.3, Proposition 3.4.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.GibbsMeasure

/-! ### The reflected copies of a slab operator -/

/-- **The fold identity** ([M] (8.2), [Q] Proposition 3.2): in a monoid, with `V' s * V s = 1`,
the product in trace order (later copies on the left) of the copies `V s Y V' s` (slab `2s`)
and `V (s+1) Y' V' s` (slab `2s+1`), `s < k`, is `V k (Y' Y)^k V' 0`. With `Y` the slab operator,
`Y'` its adjoint and `V` the translations, the closing translation `V_{g⁰}⁻¹ = V' k` then leaves
`Tr (Y⋆ Y)^k`. -/
theorem prod_ofFn_reflectedCopies {M : Type*} [Monoid M] (V V' : ℕ → M)
    (hV : ∀ s, V' s * V s = 1) (Y Y' : M) (k : ℕ) :
    (List.ofFn fun i : Fin k ↦ (V (k - 1 - i + 1) * Y' * V' (k - 1 - i)) *
      (V (k - 1 - i) * Y * V' (k - 1 - i))).prod * V 0 = V k * (Y' * Y) ^ k := by
  set f : ℕ → M := fun s ↦ (V (s + 1) * Y' * V' s) * (V s * Y * V' s) with hf
  change (List.ofFn fun i : Fin k ↦ f (k - 1 - i)).prod * V 0 = V k * (Y' * Y) ^ k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, show (List.ofFn fun i : Fin k ↦
      f (k + 1 - 1 - (i.succ : ℕ))) = List.ofFn fun i : Fin k ↦ f (k - 1 - i) from
        List.ofFn_inj.2 (funext fun i ↦ by simp only [Fin.val_succ]; congr 1; omega), ih]
    simp only [hf, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, pow_succ']
    have h := hV k
    calc V (k + 1) * Y' * V' k * (V k * Y * V' k) * (V k * (Y' * Y) ^ k)
        = V (k + 1) * Y' * (V' k * V k) * Y * (V' k * V k) * (Y' * Y) ^ k := by
          simp only [mul_assoc]
      _ = V (k + 1) * (Y' * Y * (Y' * Y) ^ k) := by rw [h, mul_one, mul_one]; simp only [mul_assoc]

/-! ### Cell arrays and the iteration over the directions of a frame -/

section CellArray

variable {d : ℕ} {N : Fin d → ℕ} {A : Type*}

/-- **The move of a layer** of a cell array in the direction `a`: every cell `κ` receives the
content of the cell of the layer `j` in its column, transformed by `θ a j (κ a)` (the copy from the
layer `j` to the layer `κ a`: for slabs a translation, composed with the reflection on the even
layers). -/
def layerMove (θ : (a : Fin d) → Fin (N a) → Fin (N a) → A → A) (a : Fin d) (j : Fin (N a))
    (G : (∀ a, Fin (N a)) → A) : (∀ a, Fin (N a)) → A :=
  fun κ ↦ θ a j (κ a) (G (Function.update κ a j))

/-- **The fold of the content of the cell `κ₀`** through a frame: the array whose cell `κ` carries
`g` moved by `θ 0 (κ₀ 0) (κ 0)`, then by `θ 1 (κ₀ 1) (κ 1)`, and so on ([LP]
`eq:slab-chessboard-norm`, `Fold_𝕋 G`). -/
def cellMove (θ : (a : Fin d) → Fin (N a) → Fin (N a) → A → A) (κ₀ : ∀ a, Fin (N a)) (g : A)
    (κ : ∀ a, Fin (N a)) : A :=
  Fin.foldl d (fun x a ↦ θ a (κ₀ a) (κ a) x) g

/-- **The copy of a layer** with a transformation depending only on the target layer
(`layerMove` with `θ a j i = θ a i`). -/
def layerCopy (θ : (a : Fin d) → Fin (N a) → A → A) (a : Fin d) (j : Fin (N a))
    (G : (∀ a, Fin (N a)) → A) : (∀ a, Fin (N a)) → A :=
  layerMove (fun a _ ↦ θ a) a j G

/-- **The fold of a cell content** with a transformation depending only on the target layer
(`cellMove` with `θ a j i = θ a i`). -/
def cellFold (θ : (a : Fin d) → Fin (N a) → A → A) (g : A) (κ : ∀ a, Fin (N a)) : A :=
  Fin.foldl d (fun x a ↦ θ a (κ a) x) g

/-- **The chessboard estimate through the directions of a frame** ([LP] Proposition
`thm:slab-chessboard`, the iteration; [M] Theorem 8.7), for the arrays of a class `P` closed under
the moves of the layers: if in each direction `a` the comparison
`‖Z_a(𝔊)‖^{N_a} ≤ ∏ⱼ ‖Z_{a+1}(R_a^j 𝔊)‖` holds on `P` at the moves `R_a^j = layerMove θ a j` of
the layers perpendicular to `a` (the Hölder inequality with a closing twist, `Z_{a+1}` the
functional of the straightened torus), then

`‖Z_0(𝔊)‖^{N_0 ⋯ N_{d-1}} ≤ ∏_κ ‖Z_d(Fold_κ 𝔊_κ)‖`:

after all directions each array is the full fold `cellMove θ κ` of the content of one original
cell. -/
theorem norm_pow_prod_le_prod_cellMove {E : Type*} [SeminormedAddCommGroup E] :
    ∀ {d : ℕ} {N : Fin d → ℕ} {A : Type*} (θ : (a : Fin d) → Fin (N a) → Fin (N a) → A → A)
      (P : ((∀ a, Fin (N a)) → A) → Prop) (Z : Fin (d + 1) → ((∀ a, Fin (N a)) → A) → E),
      (∀ a j G, P G → P (layerMove θ a j G)) →
      (∀ a G, P G → ‖Z a.castSucc G‖ ^ N a ≤ ∏ j, ‖Z a.succ (layerMove θ a j G)‖) →
      ∀ G : (∀ a, Fin (N a)) → A, P G →
        ‖Z 0 G‖ ^ ∏ a, N a ≤ ∏ κ, ‖Z (Fin.last d) (cellMove θ κ (G κ))‖
  | 0, N, A, θ, P, Z, _, _, G, _ => by
    have : Unique (∀ a : Fin 0, Fin (N a)) := Pi.uniqueOfIsEmpty _
    rw [Fin.prod_univ_zero, pow_one, Fintype.prod_unique]
    refine le_of_eq (congrArg (fun G ↦ ‖Z 0 G‖) (funext fun κ ↦ ?_))
    rw [cellMove, Fin.foldl_zero, Subsingleton.elim κ default]
  | d + 1, N, A, θ, P, Z, hP, hstep, G, hG => by
    -- the arrays of the columns in the direction `0`
    let N' : Fin d → ℕ := fun b ↦ N b.succ
    let θ' : (b : Fin d) → Fin (N' b) → Fin (N' b) → (Fin (N 0) → A) → Fin (N 0) → A :=
      fun b j i x k ↦ θ b.succ j i (x k)
    let unc : ((∀ b, Fin (N' b)) → Fin (N 0) → A) → (∀ a, Fin (N a)) → A :=
      fun G' κ ↦ G' (Fin.tail κ) (κ 0)
    let P' : ((∀ b, Fin (N' b)) → Fin (N 0) → A) → Prop := fun G' ↦ P (unc G')
    let Z' : Fin (d + 1) → ((∀ b, Fin (N' b)) → Fin (N 0) → A) → E :=
      fun b G' ↦ Z b.succ (unc G')
    have hunc (b : Fin d) (j : Fin (N' b)) (G' : (∀ b, Fin (N' b)) → Fin (N 0) → A) :
        unc (layerMove θ' b j G') = layerMove θ b.succ j (unc G') := by
      funext κ
      simp only [unc, layerMove, θ', Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero b).symm]
      rfl
    have hP' : ∀ b j G', P' G' → P' (layerMove θ' b j G') := fun b j G' h ↦ by
      simp only [P', hunc]
      exact hP b.succ j _ h
    have hstep' : ∀ b G', P' G' →
        ‖Z' b.castSucc G'‖ ^ N' b ≤ ∏ j, ‖Z' b.succ (layerMove θ' b j G')‖ := by
      intro b G' h
      simp only [Z', hunc]
      rw [Fin.succ_castSucc]
      exact hstep b.succ (unc G') h
    -- the moves of the layers in the direction `0`, as arrays of columns
    let C : Fin (N 0) → (∀ b, Fin (N' b)) → Fin (N 0) → A :=
      fun j κ' k ↦ layerMove θ 0 j G (Fin.cons k κ')
    have hC (j : Fin (N 0)) : unc (C j) = layerMove θ 0 j G := by
      funext κ
      simp only [unc, C, Fin.cons_self_tail]
    have hPC (j : Fin (N 0)) : P' (C j) := by
      change P (unc (C j))
      rw [hC]
      exact hP 0 j G hG
    have hpi : ∀ {n : ℕ} (f : Fin n → A → A) (x : Fin (N 0) → A) (k : Fin (N 0)),
        Fin.foldl n (fun y a c ↦ f a (y c)) x k = Fin.foldl n (fun y a ↦ f a y) (x k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro f x k; simp only [Fin.foldl_succ_last, ih fun a ↦ f a.castSucc]
    have hfold (j : Fin (N 0)) (κ' : ∀ b, Fin (N' b)) :
        unc (cellMove θ' κ' (C j κ')) = cellMove θ (Fin.cons j κ') (G (Fin.cons j κ')) := by
      funext κ
      simp only [unc, cellMove, θ', C, layerMove, hpi, Fin.update_cons_zero, Fin.foldl_succ]
      rfl
    have hih (j : Fin (N 0)) := norm_pow_prod_le_prod_cellMove θ' P' Z' hP' hstep' (C j) (hPC j)
    simp only [Z', hC, hfold, Fin.succ_zero_eq_one, Fin.succ_last] at hih
    calc ‖Z 0 G‖ ^ ∏ a, N a = (‖Z 0 G‖ ^ N 0) ^ ∏ b, N' b := by
          rw [Fin.prod_univ_succ, pow_mul]
      _ ≤ (∏ j, ‖Z 1 (layerMove θ 0 j G)‖) ^ ∏ b, N' b :=
          pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (hstep 0 G hG) _
      _ = ∏ j, ‖Z 1 (layerMove θ 0 j G)‖ ^ ∏ b, N' b := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ j, ∏ κ' : ∀ b, Fin (N' b), ‖Z (Fin.last (d + 1))
            (cellMove θ (Fin.cons j κ') (G (Fin.cons j κ')))‖ :=
          Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦ hih j
      _ = ∏ κ, ‖Z (Fin.last (d + 1)) (cellMove θ κ (G κ))‖ := by
          rw [← Fintype.prod_prod_type']
          exact Fintype.prod_equiv (Fin.consEquiv fun a ↦ Fin (N a)) _ _ fun _ ↦ rfl

/-- **The chessboard estimate through the directions of a frame** with transformations depending
only on the target layer (`norm_pow_prod_le_prod_cellMove` for all arrays). -/
theorem norm_pow_prod_le_prod_cellFold {E : Type*} [SeminormedAddCommGroup E]
    (θ : (a : Fin d) → Fin (N a) → A → A) (Z : Fin (d + 1) → ((∀ a, Fin (N a)) → A) → E)
    (hstep : ∀ a G, ‖Z a.castSucc G‖ ^ N a ≤ ∏ j, ‖Z a.succ (layerCopy θ a j G)‖)
    (G : (∀ a, Fin (N a)) → A) :
    ‖Z 0 G‖ ^ ∏ a, N a ≤ ∏ κ, ‖Z (Fin.last d) (cellFold θ (G κ))‖ :=
  norm_pow_prod_le_prod_cellMove (fun a _ ↦ θ a) (fun _ ↦ True) Z (fun _ _ _ _ ↦ trivial)
    (fun a G _ ↦ hstep a G) G trivial

/-- **The chessboard estimate on a rectangular torus** ([LP] `eq:slab-chessboard-rectangular`,
in the power form): every straightening leaves a rectangular torus unchanged, so one functional
`Z` compares with itself in every direction, and `‖Z(𝔊)‖^{N} ≤ ∏_κ ‖Z(Fold 𝔊_κ)‖`,
`N = N_0 ⋯ N_{d-1}` the number of cells. -/
theorem norm_pow_prod_le_prod_cellFold_const {E : Type*} [SeminormedAddCommGroup E]
    (θ : (a : Fin d) → Fin (N a) → A → A) (Z : ((∀ a, Fin (N a)) → A) → E)
    (hstep : ∀ a G, ‖Z G‖ ^ N a ≤ ∏ j, ‖Z (layerCopy θ a j G)‖) (G : (∀ a, Fin (N a)) → A) :
    ‖Z G‖ ^ ∏ a, N a ≤ ∏ κ, ‖Z (cellFold θ (G κ))‖ :=
  norm_pow_prod_le_prod_cellFold θ (fun _ ↦ Z) hstep G

/-- **The normalized chessboard estimate** ([LP] `eq:slab-chessboard-rectangular`, divided by the
partition function): if `‖Z(𝔊)‖^N ≤ ∏_κ ‖Z(Fold 𝔊_κ)‖`, `N = N_0 ⋯ N_{d-1} > 0` the number of
cells, then for every `z > 0` (the partition function `Z(1)`),
`‖Z(𝔊)‖ / z ≤ ∏_κ (‖Z(Fold 𝔊_κ)‖ / z)^{1/N}`. -/
theorem norm_div_le_prod_rpow_of_pow_le_prod {E : Type*} [SeminormedAddCommGroup E]
    {ι : Type*} [Fintype ι] {x : E} {y : ι → E} (h : ‖x‖ ^ Fintype.card ι ≤ ∏ i, ‖y i‖)
    (hι : 0 < Fintype.card ι) {z : ℝ} (hz : 0 < z) :
    ‖x‖ / z ≤ ∏ i, (‖y i‖ / z) ^ (1 / (Fintype.card ι : ℝ)) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hι
  rw [Real.finsetProd_rpow _ _ fun i _ ↦ div_nonneg (norm_nonneg _) hz.le, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  have hx : ‖x‖ / z = ((‖x‖ / z) ^ Fintype.card ι) ^ (1 / (Fintype.card ι : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hz.le),
      mul_one_div_cancel hN.ne', Real.rpow_one]
  rw [hx]
  refine Real.rpow_le_rpow (pow_nonneg (div_nonneg (norm_nonneg _) hz.le) _) ?_
    (one_div_nonneg.2 hN.le)
  rw [div_pow]
  exact div_le_div_of_nonneg_right h (pow_nonneg hz.le _)

/-- **The normalized chessboard estimate on a rectangular torus** ([LP]
`eq:slab-chessboard-rectangular`; VTM1 the cell arrays `O^♯ = ∏_c O^{[c]}`): with one functional
comparing with itself in every direction and `z = Z(1) > 0`,
`‖Z(𝔊)‖ / z ≤ ∏_κ (‖Z(Fold 𝔊_κ)‖ / z)^{1/(N_0 ⋯ N_{d-1})}`. -/
theorem norm_div_le_prod_rpow_cellFold {E : Type*} [SeminormedAddCommGroup E]
    (θ : (a : Fin d) → Fin (N a) → A → A) (Z : ((∀ a, Fin (N a)) → A) → E)
    (hstep : ∀ a G, ‖Z G‖ ^ N a ≤ ∏ j, ‖Z (layerCopy θ a j G)‖) (hN : ∀ a, 0 < N a)
    (G : (∀ a, Fin (N a)) → A) {z : ℝ} (hz : 0 < z) :
    ‖Z G‖ / z ≤ ∏ κ, (‖Z (cellFold θ (G κ))‖ / z) ^ (1 / ((∏ a, N a : ℕ) : ℝ)) := by
  have hcard : Fintype.card (∀ a, Fin (N a)) = ∏ a, N a := by simp
  have h := norm_pow_prod_le_prod_cellFold_const θ Z hstep G
  rw [← hcard] at h ⊢
  exact norm_div_le_prod_rpow_of_pow_le_prod h
    (hcard ▸ Finset.prod_pos fun a _ ↦ hN a) hz

end CellArray

/-! ### Traces of powers and the pressure -/

section Pressure

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}

/-- **The ratio bound for the logarithms of the traces of powers** ([M] Proposition 8.9): for a
positive `T` and `1 ≤ p ≤ q` with `0 < Tr T^p, Tr T^q < ∞`, `p log Tr T^q ≤ q log Tr T^p`. -/
theorem mul_log_trace_pow_le (hT : 0 ≤ T) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hfin : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ ∞)
    (hpos : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ 0) :
    (p : ℝ) * Real.log (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ).toReal ≤
      q * Real.log (∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ).toReal := by
  have h := ContinuousLinearMap.tsum_enorm_inner_pow_apply_pow_le b hT (by omega) hpq
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top (hfin p hp)) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_pow] at h'
  have hq0 : 0 < (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ).toReal :=
    ENNReal.toReal_pos (hpos q (by omega)) (hfin q (by omega))
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_le_log (pow_pos hq0 _) h'

/-- **Convexity of the logarithms of the traces of powers** ([M] Proposition 8.9): for a positive
`T` and `1 ≤ p ≤ m ≤ q` with positive finite traces,
`(q - p) log Tr T^m ≤ (q - m) log Tr T^p + (m - p) log Tr T^q`. -/
theorem mul_log_trace_pow_le_add (hT : 0 ≤ T) {p m q : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m)
    (hmq : m ≤ q) (hfin : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ ∞)
    (hpos : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ 0) :
    ((q : ℝ) - p) * Real.log (∑' i, ‖⟪b i, (T ^ m) (b i)⟫_ℂ‖ₑ).toReal ≤
      ((q : ℝ) - m) * Real.log (∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ).toReal +
        ((m : ℝ) - p) * Real.log (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ).toReal := by
  have h := ContinuousLinearMap.tsum_enorm_inner_pow_apply_pow_le_mul b hT hp hpm hmq
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (hfin p hp))
    (ENNReal.pow_ne_top (hfin q (by omega)))) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow] at h'
  have hpos' : ∀ k, 1 ≤ k → 0 < (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ).toReal := fun k hk ↦
    ENNReal.toReal_pos (hpos k hk) (hfin k hk)
  have hl := Real.log_le_log (pow_pos (hpos' m (by omega)) _) h'
  rw [Real.log_mul (pow_pos (hpos' p hp) _).ne' (pow_pos (hpos' q (by omega)) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at hl
  rw [Nat.cast_sub (by omega : p ≤ q), Nat.cast_sub hmq, Nat.cast_sub hpm] at hl
  exact hl

end Pressure

/-- **[M] Theorem 8.10, [Q] Proposition 3.4, the pressure error.** Let `f` be the pressure of the
coordinate tori, non-increasing in each side on the box `n ≥ a` and bounded below there by `fInf`.
For a chain `Z₁ ≤ Z₂ ≤ Z₃ ≤ Z₄` of positive partition functions with `log Z₁ = V f(n, n, n)` and
`log Z₄ = V f(n/2, 2n, n)` (the cubic and the elongated coordinate torus, both of volume `V`),
the error `Δ = f(n/2, 2n, n) - f(n, n, n)` satisfies `0 ≤ Δ ≤ f(n/2, n/2, n/2) - fInf`, and every
logarithmic ratio in the chain is at most `V Δ`. The chain itself is the Hölder inequality with a
closing twist applied to constant contents along the straightenings
`C(n) → D'(n/2, n, n) → D(n/2, n, n) → C(n/2, 2n, n)`. -/
theorem pressureError {f : (Fin 3 → ℕ) → ℝ} {a : Fin 3 → ℕ}
    (hf : ∀ n n', a ≤ n → n ≤ n' → f n' ≤ f n) {fInf : ℝ} (hinf : ∀ n, a ≤ n → fInf ≤ f n)
    {n : ℕ} (hn : a ≤ ![n / 2, n / 2, n / 2]) {V : ℝ} (hV : 0 < V) {Z₁ Z₂ Z₃ Z₄ : ℝ}
    (hZ₁ : 0 < Z₁) (h₁₂ : Z₁ ≤ Z₂) (h₂₃ : Z₂ ≤ Z₃) (h₃₄ : Z₃ ≤ Z₄)
    (hlog₁ : Real.log Z₁ = V * f ![n, n, n]) (hlog₄ : Real.log Z₄ = V * f ![n / 2, 2 * n, n]) :
    0 ≤ f ![n / 2, 2 * n, n] - f ![n, n, n] ∧
      f ![n / 2, 2 * n, n] - f ![n, n, n] ≤ f ![n / 2, n / 2, n / 2] - fInf ∧
      ∀ X ∈ ({Z₁, Z₂, Z₃, Z₄} : Set ℝ), ∀ Y ∈ ({Z₁, Z₂, Z₃, Z₄} : Set ℝ),
        |Real.log X - Real.log Y| ≤ V * (f ![n / 2, 2 * n, n] - f ![n, n, n]) := by
  have hle : ∀ x, x ∈ ({Z₁, Z₂, Z₃, Z₄} : Set ℝ) →
      Real.log Z₁ ≤ Real.log x ∧ Real.log x ≤ Real.log Z₄ := by
    have hZ₂ := hZ₁.trans_le h₁₂
    have hZ₃ := hZ₂.trans_le h₂₃
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨le_rfl, Real.log_le_log hZ₁ (h₁₂.trans (h₂₃.trans h₃₄))⟩
    · exact ⟨Real.log_le_log hZ₁ h₁₂, Real.log_le_log hZ₂ (h₂₃.trans h₃₄)⟩
    · exact ⟨Real.log_le_log hZ₁ (h₁₂.trans h₂₃), Real.log_le_log hZ₃ h₃₄⟩
    · exact ⟨Real.log_le_log hZ₁ (h₁₂.trans (h₂₃.trans h₃₄)), le_rfl⟩
  have h14 : V * (f ![n / 2, 2 * n, n] - f ![n, n, n]) = Real.log Z₄ - Real.log Z₁ := by
    rw [hlog₁, hlog₄]; ring
  have hΔ : 0 ≤ f ![n / 2, 2 * n, n] - f ![n, n, n] := by
    have := (hle Z₄ (by simp)).1
    nlinarith
  refine ⟨hΔ, ?_, fun X hX Y hY ↦ ?_⟩
  · have h1 : f ![n / 2, 2 * n, n] ≤ f ![n / 2, n / 2, n / 2] := hf _ _ hn (fun i ↦ by
      fin_cases i <;> simp <;> omega)
    have h2 : fInf ≤ f ![n, n, n] := hinf _ (hn.trans fun i ↦ by fin_cases i <;> simp <;> omega)
    linarith
  · rw [h14, abs_le]
    obtain ⟨hX1, hX4⟩ := hle X hX
    obtain ⟨hY1, hY4⟩ := hle Y hY
    constructor <;> linarith

end MeasureTheory.GibbsMeasure
