/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant

/-!
# The `ℓ^∞(ℓ²)` operator norm of matrices on sites and components

A matrix `A : Matrix (m × s) (n × s') 𝕜` acts on the fields `v : n → EuclideanSpace 𝕜 s'` (a
vector of components `s'` at every site of `n`) by `(A v)(x)_i = ∑_{(y, j)} A (x, i) (y, j) v(y)_j`
(`Matrix.toPiEuclideanLin`, `Matrix.toPiEuclideanCLM`). The fields carry the supremum over the
sites of the Euclidean norm of the components, `‖v‖ = sup_y |v(y)|_2`, and the operator norm of `A`
for these norms is the **`ℓ^∞(ℓ²)` operator norm** (`Matrix.piEuclideanOpNormedAddCommGroup`,
`Matrix.piEuclidean_opNorm_def`): the `‖·‖_{∞→∞}` of QED3.tex 31a47c5 l.7139–7143 formed with the
Euclidean spinor norm (l.7783). Its block norm (`Matrix.blockNorm`) is the localized operator norm
`‖1_{Δ_z} T 1_{Δ_{z'}}‖_{∞→∞}` of QED3's `N_γ`.

**The component conversion** (QED3.tex 31a47c5 l.7890–7892, `|v|_c ≤ |v|_2 ≤ √|s| |v|_c` with
the maximum modulus `|v|_c` of the components, `√|s| = 2` for four components): the `ℓ^∞(ℓ²)` and
the `ℓ^∞` operator norm (`Matrix.linftyOpSeminormedAddCommGroup`, the maximum modulus on all
components) satisfy `‖A‖_{∞(2)} ≤ √|s| ‖A‖_∞` and `‖A‖_∞ ≤ √|s'| ‖A‖_{∞(2)}`
(`Matrix.piEuclidean_opNorm_le_sqrt_card_mul_linfty_opNorm`,
`Matrix.linfty_opNorm_le_sqrt_card_mul_piEuclidean_opNorm`). At the blocks the block norm and the
block majorant `Matrix.blockMajorant` satisfy the same bounds
(`Matrix.blockNorm_piEuclidean_le_sqrt_card_mul_blockMajorant`,
`Matrix.blockMajorant_le_sqrt_card_mul_blockNorm_piEuclidean`), and so do their weighted row norms
(`Matrix.weightedRowNorm_blockNorm_piEuclidean_le`,
`Matrix.weightedRowNorm_blockMajorant_le_blockNorm_piEuclidean`).

**The entry row norm** of a matrix `A` (the localized operator norm replaced by the supremum of
the `ℓ² → ℓ²` norms `|A(x, x')|_2` of its component blocks over the two blocks) is the weighted row
norm of the block norms of the matrix of component blocks (`Matrix.comp`) for the entrywise
supremum (`Matrix.normedAddCommGroup`) of the `ℓ² → ℓ²` operator norms
(`Matrix.instL2OpNormedAddCommGroup`); it is at most the `ℓ^∞(ℓ²)` row norm of `A` (counting
measure on the sites: `Matrix.blockNorm_comp_symm_le_blockNorm_piEuclidean`,
`Matrix.weightedRowNorm_blockNorm_comp_symm_le`) and homogeneous
(`Matrix.weightedRowNorm_blockNorm_comp_symm_smul`), so the entry row norm of `c • A` is at most
`‖c‖` times the `ℓ^∞(ℓ²)` row norm of `A` (`Matrix.weightedRowNorm_blockNorm_comp_symm_smul_le`).
The kernel row norm `N_γ^ker` of QED3.tex 31a47c5 l.7158–7161 is the entry row norm of the KERNEL
of the operator with respect to the chamber measure `a³/48 ∑` (l.6433–6437), which is
`48 a⁻³ A` for the action matrix `A` (l.6450–6452: the kernel of the identity is `48 a⁻³ δ`):
`N_γ^ker(T) ≤ 48 a⁻³ N_γ(T)` is the last comparison at `c = 48 a⁻³`. The counting comparison
alone is not `N_γ^ker ≤ N_γ` (at `T = 1`, `a = 1`: `N_γ = 1`, `N_γ^ker = 48`).

## Implementation notes

`Matrix.piEuclideanOpNormedAddCommGroup` is a definition, not an instance (several norms on
matrices are natural); its topology is the one induced by `Matrix.toPiEuclideanCLM`, as for
`Matrix.l2OpNormedAddCommGroupAux`. Searched (pin `d13f23b7`): `Matrix.linfty_opNorm` takes the
maximum modulus on all components, `Matrix.l2_opNorm` the `ℓ²` norm of all components; neither is
the supremum over sites of a Euclidean norm, and the carrier has no such norm.
-/

@[expose] public section

noncomputable section

open Finset WithLp
open scoped NNReal

namespace EuclideanSpace

variable {𝕜 s : Type*} [RCLike 𝕜] [Fintype s]

/-- **The Euclidean norm is at most `√|s|` times the maximum modulus of the components.** -/
theorem norm_le_sqrt_card_mul_of_forall_norm_le {f : EuclideanSpace 𝕜 s} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖f i‖ ≤ c) : ‖f‖ ≤ √(Fintype.card s) * c := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖f i‖ ^ 2) ≤ √(∑ _i : s, c ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = √(Fintype.card s) * c := by
      rw [sum_const, card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc]

end EuclideanSpace

namespace Matrix

variable {𝕜 m n s s' Y : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype s] [Fintype s']
  [DecidableEq n] [DecidableEq s']

/-- The components of a field of `EuclideanSpace 𝕜 s'`-vectors on `n`, as a function on
`n × s'`. -/
def piEuclideanUncurry (n s' : Type*) :
    (n → EuclideanSpace 𝕜 s') ≃ₗ[𝕜] (n × s' → 𝕜) :=
  (LinearEquiv.piCongrRight fun _ ↦ WithLp.linearEquiv 2 𝕜 (s' → 𝕜)).trans
    (LinearEquiv.curry 𝕜 𝕜 n s').symm

omit [Fintype m] [Fintype n] [Fintype s'] [DecidableEq n] [DecidableEq s'] in
theorem piEuclideanUncurry_apply (v : n → EuclideanSpace 𝕜 s') (b : n × s') :
    piEuclideanUncurry (𝕜 := 𝕜) n s' v b = v b.1 b.2 :=
  rfl

omit [Fintype m] [Fintype n] [Fintype s'] [DecidableEq n] [DecidableEq s'] in
theorem piEuclideanUncurry_symm_apply (u : n × s' → 𝕜) (y : n) (j : s') :
    (piEuclideanUncurry (𝕜 := 𝕜) n s').symm u y j = u (y, j) :=
  rfl

/-- **A matrix on sites and components as an operator on fields of Euclidean vectors**:
`(A v)(x)_i = ∑_{(y, j)} A (x, i) (y, j) v(y)_j`, from `n → EuclideanSpace 𝕜 s'` to
`m → EuclideanSpace 𝕜 s`. -/
def toPiEuclideanLin :
    Matrix (m × s) (n × s') 𝕜 ≃ₗ[𝕜]
      ((n → EuclideanSpace 𝕜 s') →ₗ[𝕜] (m → EuclideanSpace 𝕜 s)) :=
  Matrix.toLin'.trans
    (LinearEquiv.arrowCongr (piEuclideanUncurry n s').symm (piEuclideanUncurry m s).symm)

/-- `Matrix.toPiEuclideanLin` with values in the continuous linear maps. -/
def toPiEuclideanCLM :
    Matrix (m × s) (n × s') 𝕜 ≃ₗ[𝕜]
      ((n → EuclideanSpace 𝕜 s') →L[𝕜] (m → EuclideanSpace 𝕜 s)) :=
  toPiEuclideanLin.trans LinearMap.toContinuousLinearMap

omit [Fintype m] in
theorem toPiEuclideanCLM_apply (A : Matrix (m × s) (n × s') 𝕜) (v : n → EuclideanSpace 𝕜 s')
    (x : m) (i : s) :
    toPiEuclideanCLM A v x i = (A *ᵥ fun b ↦ v b.1 b.2) (x, i) :=
  rfl

/-- **The `ℓ^∞(ℓ²)` operator norm** on `Matrix (m × s) (n × s') 𝕜`: the operator norm of
`Matrix.toPiEuclideanCLM`, for the supremum over the sites of the Euclidean norm of the
components. Not an instance. -/
@[instance_reducible]
def piEuclideanOpNormedAddCommGroup : NormedAddCommGroup (Matrix (m × s) (n × s') 𝕜) :=
  @NormedAddCommGroup.induced
    ((Matrix (m × s) (n × s') 𝕜) ≃ₗ[𝕜]
      ((n → EuclideanSpace 𝕜 s') →L[𝕜] (m → EuclideanSpace 𝕜 s))) _ _ _
    _ ContinuousLinearMap.toNormedAddCommGroup.toNormedAddGroup _ _
    toPiEuclideanCLM.injective

theorem piEuclidean_opNorm_def (A : Matrix (m × s) (n × s') 𝕜) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
      ‖A‖) = ‖toPiEuclideanCLM A‖ :=
  rfl

/-- **`‖A‖_{∞(2)} ≤ √|s| ‖A‖_∞`** (QED3.tex 31a47c5 l.7890–7892, `|w|_2 ≤ √|s| |w|_c` on the
image and `|v|_c ≤ |v|_2` on the field). -/
theorem piEuclidean_opNorm_le_sqrt_card_mul_linfty_opNorm (A : Matrix (m × s) (n × s') 𝕜) :
    ‖toPiEuclideanCLM A‖ ≤ √(Fintype.card s) *
      (letI := Matrix.linftyOpSeminormedAddCommGroup (m := m × s) (n := n × s') (α := 𝕜);
        ‖A‖) := by
  let := Matrix.linftyOpSeminormedAddCommGroup (m := m × s) (n := n × s') (α := 𝕜)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
  have hu : ‖fun b : n × s' ↦ v b.1 b.2‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun b ↦
      (PiLp.norm_apply_le (v b.1) b.2).trans (norm_le_pi_norm v b.1)
  have hrow : ∀ i, ‖toPiEuclideanCLM A v x i‖ ≤ ‖A‖ * ‖v‖ := fun i ↦ by
    rw [toPiEuclideanCLM_apply]
    exact (norm_le_pi_norm _ (x, i)).trans ((linfty_opNorm_mulVec A _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg A)))
  calc ‖toPiEuclideanCLM A v x‖ ≤ √(Fintype.card s) * (‖A‖ * ‖v‖) :=
        EuclideanSpace.norm_le_sqrt_card_mul_of_forall_norm_le (by positivity) hrow
    _ = √(Fintype.card s) * ‖A‖ * ‖v‖ := by ring

/-- **`‖A‖_∞ ≤ √|s'| ‖A‖_{∞(2)}`** (QED3.tex 31a47c5 l.7890–7892, the direction used there:
`|w|_c ≤ |w|_2` on the image and `|v|_2 ≤ √|s'| |v|_c` on the field). -/
theorem linfty_opNorm_le_sqrt_card_mul_piEuclidean_opNorm (A : Matrix (m × s) (n × s') 𝕜) :
    (letI := Matrix.linftyOpSeminormedAddCommGroup (m := m × s) (n := n × s') (α := 𝕜);
      ‖A‖) ≤ √(Fintype.card s') * ‖toPiEuclideanCLM A‖ := by
  let := Matrix.linftyOpSeminormedAddCommGroup (m := m × s) (n := n × s') (α := 𝕜)
  rw [linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  set v := (piEuclideanUncurry (𝕜 := 𝕜) n s').symm u
  have hv : ‖v‖ ≤ √(Fintype.card s') * ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y ↦
      EuclideanSpace.norm_le_sqrt_card_mul_of_forall_norm_le (norm_nonneg u) fun j ↦
        norm_le_pi_norm u (y, j)
  have hvu : (fun b : n × s' ↦ v b.1 b.2) = u := rfl
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
  change ‖(A *ᵥ u) a‖ ≤ _
  rw [← hvu, ← toPiEuclideanCLM_apply A v a.1 a.2]
  calc ‖toPiEuclideanCLM A v a.1 a.2‖ ≤ ‖toPiEuclideanCLM A v‖ :=
        (PiLp.norm_apply_le _ _).trans (norm_le_pi_norm _ _)
    _ ≤ ‖toPiEuclideanCLM A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖toPiEuclideanCLM A‖ * (√(Fintype.card s') * ‖u‖) :=
        mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = √(Fintype.card s') * ‖toPiEuclideanCLM A‖ * ‖u‖ := by ring

/-! ### Blocks -/

variable [DecidableEq Y]

/-- **The `ℓ^∞(ℓ²)` block norm is at most `√|s|` times the block majorant.** -/
theorem blockNorm_piEuclidean_le_sqrt_card_mul_blockMajorant (p : m × s → Y) (q : n × s' → Y)
    (A : Matrix (m × s) (n × s') 𝕜) (y y' : Y) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
      blockNorm p q A y y') ≤ √(Fintype.card s) * blockMajorant p q A y y' := by
  rw [blockMajorant_eq_blockNorm]
  exact piEuclidean_opNorm_le_sqrt_card_mul_linfty_opNorm _

/-- **The block majorant is at most `√|s'|` times the `ℓ^∞(ℓ²)` block norm.** -/
theorem blockMajorant_le_sqrt_card_mul_blockNorm_piEuclidean (p : m × s → Y) (q : n × s' → Y)
    (A : Matrix (m × s) (n × s') 𝕜) (y y' : Y) :
    blockMajorant p q A y y' ≤ √(Fintype.card s') *
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        blockNorm p q A y y') := by
  rw [blockMajorant_eq_blockNorm]
  exact linfty_opNorm_le_sqrt_card_mul_piEuclidean_opNorm _

/-- **The entry block norm is at most the `ℓ^∞(ℓ²)` block norm** (counting measure on the sites;
the source's `N_γ^ker` of QED3.tex 31a47c5 l.7158–7161 is formed with the kernel `48 a⁻³ A` of the
chamber measure, l.6450–6452, see `Matrix.weightedRowNorm_blockNorm_comp_symm_smul_le`): the block
norm of the matrix of component blocks
`A(x, x') = (A (x, i) (x', j))_{i j}` (`Matrix.comp`) for the supremum over the entries
(`Matrix.normedAddCommGroup`) of the `ℓ² → ℓ²` operator norm on the components
(`Matrix.instL2OpNormedAddCommGroup`) is at most `‖1_y A 1_{y'}‖_{∞(2)}`: `A(x, x') v` is the value
at `x` of `1_y A 1_{y'}` on the field equal to `v` at `x'` and to zero elsewhere. -/
theorem blockNorm_comp_symm_le_blockNorm_piEuclidean (p : m → Y) (q : n → Y)
    (A : Matrix (m × s) (n × s') 𝕜) (y y' : Y) :
    (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
      letI := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜);
      blockNorm p q ((Matrix.comp m n s s' 𝕜).symm A) y y') ≤
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A y y') := by
  let : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup
  let := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜)
  set T := toPiEuclideanCLM
    (blockIndicator (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A y y') with hT
  change ‖blockIndicator p q ((Matrix.comp m n s s' 𝕜).symm A) y y'‖ ≤ ‖T‖
  refine (Matrix.norm_le_iff (norm_nonneg T)).2 fun x x' ↦ ?_
  rw [blockIndicator_apply]
  split_ifs with h
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
    have hv : (toEuclideanLin.trans LinearMap.toContinuousLinearMap
        ((Matrix.comp m n s s' 𝕜).symm A x x')) v = T (Pi.single x' v) x := by
      ext i
      rw [hT, toPiEuclideanCLM_apply, LinearEquiv.trans_apply,
        LinearMap.coe_toContinuousLinearMap', toLpLin_apply, PiLp.toLp_apply, mulVec, mulVec,
        dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x']
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockIndicator_apply, ite_eq_left h, Pi.single_eq_same, Matrix.comp_symm_apply]
      · intro z _ hz
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Pi.single_eq_of_ne hz, PiLp.zero_apply, mul_zero]
      · intro hx
        exact absurd (Finset.mem_univ x') hx
    rw [hv]
    have h1 : ‖T (Pi.single x' v) x‖ ≤ ‖T (Pi.single x' v)‖ := norm_le_pi_norm _ x
    have h2 := T.le_opNorm (Pi.single x' v : n → EuclideanSpace 𝕜 s')
    rw [Pi.norm_single] at h2
    exact h1.trans h2
  · simp

variable [Fintype Y]

/-- **`N_γ` in the Euclidean spinor norm is at most `√|s|` times `N_γ` in the component norm**:
the weighted row norms of the `ℓ^∞(ℓ²)` block norms and of the block majorants. -/
theorem weightedRowNorm_blockNorm_piEuclidean_le (w : Y → Y → ℝ≥0) (p : m × s → Y)
    (q : n × s' → Y) (A : Matrix (m × s) (n × s') 𝕜) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
      (weightedRowNorm w (of (blockNorm p q A)) : ℝ)) ≤
        √(Fintype.card s) * weightedRowNorm w (of (blockMajorant p q A)) := by
  let := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s')
  have h := weightedRowNorm_mono (w := w) (w' := w) (A := of (blockNorm p q A))
    (B := √(Fintype.card s) • of (blockMajorant p q A)) (fun _ _ ↦ le_rfl) fun y y' ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, of_apply, Matrix.smul_apply, of_apply,
        smul_eq_mul, Real.norm_of_nonneg (blockNorm_nonneg (fun _ ↦ norm_nonneg _) _ _ _ _ _),
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (blockMajorant_nonneg _ _ _ _ _))]
      exact blockNorm_piEuclidean_le_sqrt_card_mul_blockMajorant p q A y y'
  rw [weightedRowNorm_smul, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  exact h

/-- **`N_γ` in the component norm is at most `√|s'|` times `N_γ` in the Euclidean spinor norm.** -/
theorem weightedRowNorm_blockMajorant_le_blockNorm_piEuclidean (w : Y → Y → ℝ≥0)
    (p : m × s → Y) (q : n × s' → Y) (A : Matrix (m × s) (n × s') 𝕜) :
    (weightedRowNorm w (of (blockMajorant p q A)) : ℝ) ≤ √(Fintype.card s') *
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        (weightedRowNorm w (of (blockNorm p q A)) : ℝ)) := by
  let := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s')
  have h := weightedRowNorm_mono (w := w) (w' := w) (A := of (blockMajorant p q A))
    (B := √(Fintype.card s') • of (blockNorm p q A)) (fun _ _ ↦ le_rfl) fun y y' ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, of_apply, Matrix.smul_apply, of_apply,
        smul_eq_mul, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _),
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (blockNorm_nonneg (fun _ ↦ norm_nonneg _) _ _ _ _ _))]
      exact blockMajorant_le_sqrt_card_mul_blockNorm_piEuclidean p q A y y'
  rw [weightedRowNorm_smul, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  exact h

/-- **The entry row norm is at most the `ℓ^∞(ℓ²)` row norm** (counting measure on the sites): the
weighted row norm of the entry block norms (`blockNorm_comp_symm_le_blockNorm_piEuclidean`) is at
most that of the `ℓ^∞(ℓ²)` block norms. This is NOT QED3.tex 31a47c5's `N_γ^ker ≤ N_γ`: the
source's kernel is `48 a⁻³ A` (l.6450–6452), and the source-normalized comparison is
`Matrix.weightedRowNorm_blockNorm_comp_symm_smul_le` at `c = 48 a⁻³`. -/
theorem weightedRowNorm_blockNorm_comp_symm_le (w : Y → Y → ℝ≥0) (p : m → Y) (q : n → Y)
    (A : Matrix (m × s) (n × s') 𝕜) :
    (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
      letI := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜);
      (weightedRowNorm w (of (blockNorm p q ((Matrix.comp m n s s' 𝕜).symm A))) : ℝ)) ≤
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        (weightedRowNorm w (of (blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A)) :
          ℝ)) := by
  let : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup
  let := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜)
  refine NNReal.coe_le_coe.2 (weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun y y' ↦ ?_)
  have h1 := blockNorm_comp_symm_le_blockNorm_piEuclidean p q A y y'
  have h0 : 0 ≤ blockNorm p q ((Matrix.comp m n s s' 𝕜).symm A) y y' := norm_nonneg _
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, of_apply, of_apply, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact abs_le_abs h1 (by linarith)

omit [DecidableEq n] in
/-- **The entry row norm is homogeneous**: the weighted row norm of the entry block norms of
`c • A` is `‖c‖` times that of `A`. -/
theorem weightedRowNorm_blockNorm_comp_symm_smul (w : Y → Y → ℝ≥0) (p : m → Y) (q : n → Y)
    (c : 𝕜) (A : Matrix (m × s) (n × s') 𝕜) :
    (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
      letI := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜);
      weightedRowNorm w (of (blockNorm p q ((Matrix.comp m n s s' 𝕜).symm (c • A))))) =
      ‖c‖₊ * (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
        letI := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜);
        weightedRowNorm w (of (blockNorm p q ((Matrix.comp m n s s' 𝕜).symm A)))) := by
  let : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup
  let : NormedSpace 𝕜 (Matrix s s' 𝕜) := Matrix.instL2OpNormedSpace
  let := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜)
  let : NormedSpace 𝕜 (Matrix m n (Matrix s s' 𝕜)) := Matrix.normedSpace
  have hM : of (blockNorm p q ((Matrix.comp m n s s' 𝕜).symm (c • A))) =
      ‖c‖ • of (blockNorm p q ((Matrix.comp m n s s' 𝕜).symm A)) := by
    ext y y'
    rw [of_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
        ← blockNorm_smul (fun c X ↦ norm_smul c X)]
    rfl
  rw [hM, weightedRowNorm_smul, nnnorm_norm]

/-- **The entry row norm of `c • A` is at most `‖c‖` times the `ℓ^∞(ℓ²)` row norm of `A`**
(`weightedRowNorm_blockNorm_comp_symm_smul`, `weightedRowNorm_blockNorm_comp_symm_le`). At
`c = 48 a⁻³` this is QED3.tex 31a47c5's `N_γ^ker(T) ≤ 48 a⁻³ N_γ(T)` (l.7158–7161 with the kernel
`48 a⁻³ A` of the chamber measure `a³/48 ∑`, l.6433–6437, l.6450–6452); the factor is attained at
`A = 1`. -/
theorem weightedRowNorm_blockNorm_comp_symm_smul_le (w : Y → Y → ℝ≥0) (p : m → Y) (q : n → Y)
    (c : 𝕜) (A : Matrix (m × s) (n × s') 𝕜) :
    (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
      letI := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜);
      (weightedRowNorm w (of (blockNorm p q ((Matrix.comp m n s s' 𝕜).symm (c • A)))) : ℝ)) ≤
      ‖c‖ * (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        (weightedRowNorm w (of (blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A)) :
          ℝ)) := by
  refine (congrArg NNReal.toReal (weightedRowNorm_blockNorm_comp_symm_smul w p q c A)).trans_le ?_
  rw [NNReal.coe_mul, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (weightedRowNorm_blockNorm_comp_symm_le w p q A) (norm_nonneg c)

/-! ### Relabelling the sites -/

section Relabel

variable {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']

omit [Fintype m] [Fintype m'] in
/-- **A relabelling of the sites acts on fields by relabelling**:
`(A (e × id, f × id)) v = (A (v ∘ f⁻¹)) ∘ e`. -/
theorem toPiEuclideanCLM_submatrix_prodCongr (e : m' → m) (f : n' ≃ n)
    (A : Matrix (m × s) (n × s') 𝕜) (v : n' → EuclideanSpace 𝕜 s') (x : m') :
    toPiEuclideanCLM (A.submatrix (Prod.map e id) (f.prodCongr (Equiv.refl s'))) v x =
      toPiEuclideanCLM A (v ∘ f.symm) (e x) := by
  ext i
  rw [toPiEuclideanCLM_apply, toPiEuclideanCLM_apply]
  simp only [mulVec, dotProduct, submatrix_apply]
  exact Fintype.sum_equiv (f.prodCongr (Equiv.refl s')) _ _ fun b ↦ by simp

/-- A relabelling of the sites does not increase the `ℓ^∞(ℓ²)` operator norm (any row map, a
bijection on the columns). -/
theorem norm_toPiEuclideanCLM_submatrix_prodCongr_le (e : m' → m) (f : n' ≃ n)
    (A : Matrix (m × s) (n × s') 𝕜) :
    ‖toPiEuclideanCLM (A.submatrix (Prod.map e id) (f.prodCongr (Equiv.refl s')))‖ ≤
      ‖toPiEuclideanCLM A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
  rw [toPiEuclideanCLM_submatrix_prodCongr]
  refine (norm_le_pi_norm _ (e x)).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun y ↦ norm_le_pi_norm v (f.symm y)

/-- **The `ℓ^∞(ℓ²)` operator norm is invariant under relabelling the sites** by bijections. -/
theorem piEuclidean_opNorm_submatrix_prodCongr (e : m' ≃ m) (f : n' ≃ n)
    (A : Matrix (m × s) (n × s') 𝕜) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m') (n := n') (s := s) (s' := s');
      ‖A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s'))‖) =
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        ‖A‖) := by
  have hA : (A.submatrix (Prod.map e id) (f.prodCongr (Equiv.refl s'))).submatrix
      (Prod.map e.symm id) (f.symm.prodCongr (Equiv.refl s')) = A := by
    ext a b
    simp [Prod.map]
  have h := norm_toPiEuclideanCLM_submatrix_prodCongr_le e.symm f.symm
    (A.submatrix (Prod.map e id) (f.prodCongr (Equiv.refl s')))
  rw [hA] at h
  exact le_antisymm (norm_toPiEuclideanCLM_submatrix_prodCongr_le e f A) h

omit [DecidableEq Y] in
/-- **The weighted row norm under a relabelling of the rows and the columns** by bijections, for
the pulled-back weight (home: `Mathlib/Analysis/Matrix/WeightedNorm`, next to
`Matrix.weightedRowNorm_submatrix_le`). -/
theorem weightedRowNorm_submatrix_equiv {R k k' l l' : Type*} [SeminormedAddCommGroup R]
    [Fintype k] [Fintype k'] [Fintype l] [Fintype l'] (w : k → l → ℝ≥0) (e : k' ≃ k)
    (f : l' ≃ l) (A : Matrix k l R) :
    weightedRowNorm (fun a b ↦ w (e a) (f b)) (A.submatrix e f) = weightedRowNorm w A := by
  refine le_antisymm (weightedRowNorm_submatrix_le A e f.injective) ?_
  have h := weightedRowNorm_submatrix_le (w := fun a b ↦ w (e a) (f b)) (A.submatrix e f) e.symm
    f.symm.injective
  simpa using h

omit [DecidableEq Y] in
/-- **The weighted row norm under a relabelling that preserves the weight**:
`w (g y) (g y') = w y y'` gives `‖M (g ·, g ·)‖_w = ‖M‖_w`. -/
theorem weightedRowNorm_submatrix_equiv_of_comp {R : Type*} [SeminormedAddCommGroup R]
    (w : Y → Y → ℝ≥0) (g : Y ≃ Y) (hw : ∀ y y', w (g y) (g y') = w y y') (M : Matrix Y Y R) :
    weightedRowNorm w (M.submatrix g g) = weightedRowNorm w M := by
  rw [← weightedRowNorm_submatrix_equiv w g g M]
  congr 1
  funext y y'
  exact (hw y y').symm

omit [Fintype Y] in
/-- **The `ℓ^∞(ℓ²)` block norm under a relabelling of the sites and of the blocks**: with
`p ∘ e = g ∘ p'` and `q ∘ f = g ∘ q'`, the block `(y, y')` of `A (e × id, f × id)` for `p'`, `q'`
has the norm of the block `(g y, g y')` of `A` for `p`, `q`. -/
theorem blockNorm_piEuclidean_submatrix_prodCongr (e : m' ≃ m) (f : n' ≃ n) (g : Y ≃ Y)
    {p : m → Y} {q : n → Y} {p' : m' → Y} {q' : n' → Y} (hp : ∀ a, p (e a) = g (p' a))
    (hq : ∀ b, q (f b) = g (q' b)) (A : Matrix (m × s) (n × s') 𝕜) (y y' : Y) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m') (n := n') (s := s) (s' := s');
      blockNorm (fun a : m' × s ↦ p' a.1) (fun b : n' × s' ↦ q' b.1)
        (A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s'))) y y') =
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A (g y) (g y')) := by
  have hb : blockIndicator (fun a : m' × s ↦ p' a.1) (fun b : n' × s' ↦ q' b.1)
      (A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s'))) y y' =
      (blockIndicator (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A (g y) (g y')).submatrix
        (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s')) := by
    ext a b
    simp only [blockIndicator_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map_fst, hp, hq,
      g.injective.eq_iff]
  unfold blockNorm
  rw [hb]
  exact piEuclidean_opNorm_submatrix_prodCongr e f _

omit [DecidableEq n] [DecidableEq n'] [Fintype Y] in
/-- **The entry block norm under a relabelling of the sites and of the blocks** (the entrywise
supremum of the `ℓ² → ℓ²` norms of the component blocks). -/
theorem blockNorm_comp_symm_submatrix_prodCongr (e : m' ≃ m) (f : n' ≃ n) (g : Y ≃ Y)
    {p : m → Y} {q : n → Y} {p' : m' → Y} {q' : n' → Y}
    (hp : ∀ a, p (e a) = g (p' a)) (hq : ∀ b, q (f b) = g (q' b))
    (A : Matrix (m × s) (n × s') 𝕜) (y y' : Y) :
    (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
      letI := Matrix.normedAddCommGroup (m := m') (n := n') (α := Matrix s s' 𝕜);
      blockNorm p' q' ((Matrix.comp m' n' s s' 𝕜).symm
        (A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s')))) y y') =
      (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
        letI := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜);
        blockNorm p q ((Matrix.comp m n s s' 𝕜).symm A) (g y) (g y')) := by
  let : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup
  have hb : blockIndicator p' q' ((Matrix.comp m' n' s s' 𝕜).symm
      (A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s')))) y y' =
      (blockIndicator p q ((Matrix.comp m n s s' 𝕜).symm A) (g y) (g y')).submatrix e f := by
    ext a b
    simp only [blockIndicator_apply, submatrix_apply, hp, hq, g.injective.eq_iff]
    split_ifs <;> rfl
  unfold blockNorm
  rw [hb]
  set X := blockIndicator p q ((Matrix.comp m n s s' 𝕜).symm A) (g y) (g y')
  let := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜)
  let := Matrix.normedAddCommGroup (m := m') (n := n') (α := Matrix s s' 𝕜)
  refine le_antisymm ((Matrix.norm_le_iff (norm_nonneg X)).2 fun a b ↦
    Matrix.norm_entry_le_entrywise_sup_norm X) ((Matrix.norm_le_iff (norm_nonneg _)).2 fun a b ↦ ?_)
  have h := Matrix.norm_entry_le_entrywise_sup_norm (X.submatrix e f) (i := e.symm a)
    (j := f.symm b)
  rwa [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

/-- **`N_γ` is invariant under a relabelling of the sites and of the blocks**: for a weight
invariant under the block relabelling `g` (`w (g y) (g y') = w y y'`), the weighted row norm of
the `ℓ^∞(ℓ²)` block norms of `A (e × id, f × id)` for `p'`, `q'` is that of `A` for `p`, `q`
(`p ∘ e = g ∘ p'`, `q ∘ f = g ∘ q'`). -/
theorem weightedRowNorm_blockNorm_piEuclidean_submatrix_prodCongr
    (w : Y → Y → ℝ≥0) (g : Y ≃ Y) (hw : ∀ y y', w (g y) (g y') = w y y') (e : m' ≃ m)
    (f : n' ≃ n) {p : m → Y} {q : n → Y} {p' : m' → Y} {q' : n' → Y}
    (hp : ∀ a, p (e a) = g (p' a)) (hq : ∀ b, q (f b) = g (q' b))
    (A : Matrix (m × s) (n × s') 𝕜) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m') (n := n') (s := s) (s' := s');
      weightedRowNorm w (of (blockNorm (fun a : m' × s ↦ p' a.1) (fun b : n' × s' ↦ q' b.1)
        (A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s')))))) =
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        weightedRowNorm w (of (blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A))) := by
  have hM :
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m') (n := n') (s := s) (s' := s');
        of (blockNorm (fun a : m' × s ↦ p' a.1) (fun b : n' × s' ↦ q' b.1)
        (A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s'))))) =
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        (of (blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A)).submatrix g g) := by
    ext y y'
    exact blockNorm_piEuclidean_submatrix_prodCongr e f g hp hq A y y'
  rw [hM]
  exact weightedRowNorm_submatrix_equiv_of_comp w g hw _

omit [DecidableEq n] [DecidableEq n'] in
/-- **The entry row norm is invariant under a relabelling of the sites and of the blocks** (the
entry form of `Matrix.weightedRowNorm_blockNorm_piEuclidean_submatrix_prodCongr`; applied to the
kernel `48 a⁻³ A`, the source's `N_γ^ker`). -/
theorem weightedRowNorm_blockNorm_comp_symm_submatrix_prodCongr
    (w : Y → Y → ℝ≥0) (g : Y ≃ Y) (hw : ∀ y y', w (g y) (g y') = w y y')
    (e : m' ≃ m) (f : n' ≃ n) {p : m → Y} {q : n → Y} {p' : m' → Y} {q' : n' → Y}
    (hp : ∀ a, p (e a) = g (p' a)) (hq : ∀ b, q (f b) = g (q' b))
    (A : Matrix (m × s) (n × s') 𝕜) :
    (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
      letI := Matrix.normedAddCommGroup (m := m') (n := n') (α := Matrix s s' 𝕜);
      weightedRowNorm w (of (blockNorm p' q' ((Matrix.comp m' n' s s' 𝕜).symm
        (A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s'))))))) =
      (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
        letI := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜);
        weightedRowNorm w (of (blockNorm p q ((Matrix.comp m n s s' 𝕜).symm A)))) := by
  let : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup
  have hM : (letI := Matrix.normedAddCommGroup (m := m') (n := n') (α := Matrix s s' 𝕜);
      of (blockNorm p' q' ((Matrix.comp m' n' s s' 𝕜).symm
        (A.submatrix (e.prodCongr (Equiv.refl s)) (f.prodCongr (Equiv.refl s')))))) =
      (letI := Matrix.normedAddCommGroup (m := m) (n := n) (α := Matrix s s' 𝕜);
        (of (blockNorm p q ((Matrix.comp m n s s' 𝕜).symm A))).submatrix g g) := by
    ext y y'
    exact blockNorm_comp_symm_submatrix_prodCongr e f g hp hq A y y'
  rw [hM]
  exact weightedRowNorm_submatrix_equiv_of_comp w g hw _

end Relabel

end Matrix
