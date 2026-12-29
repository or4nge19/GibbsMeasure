/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroPolymer
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ColPerturbation
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.HolomorphicLeft
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.HasseBox
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusCoarse
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusLift

/-!
# The level-zero weakened fermion families

QED3.tex 31a47c5 eq:local-level-zero-families (l.7756–7766). At level zero the operators `b_0`,
`S_∞`, `𝓑_{0,y}` and `M_0` are not defined (l.7727–7729), so the coarse families of
eq:local-coarse-families (`weakenedMeanField`, `weakenedCovariance`, `k ≥ 1`) are replaced by

  `(H_0(s, A) u)(c, g) = (∏_{□ ∈ Cub(c)} s_□) u(c, g)`,   `Γ_0(s, A) = S_0^{sy}(s, A)`,

`Cub(c)` the `M`-cubes having a lattice site in common with `K_c = {c' : |c' - c|_∞ ≤ 2L}`
(l.7553, l.7757–7759), and `S_0^{sy}(s, A)` the symmetrized weakened walk expansion at `y = 0` of
the level-zero operator `F_0 = D_A + μ + b_L J P_L J^*` (eq:level-zero-covariance,
l.7730–7733): `levelZeroDiracAt` at `y = 0`, whose right polymer propagators `S_{0,y}(X, A)` are
`levelZeroPolymerKernel`. The operators are their matrices on the chamber spinors (point
evaluation has normalized kernel `48 1[x = x']`, which cancels the chamber measure `1/48`).

## Main definitions

* `levelZeroCubes`: `Cub(c)`.
* `levelZeroDiagonal`: `H_0(s)`, the diagonal multiplier (independent of `A`, scalar in the spin
  and chamber labels).
* `levelZeroLocalOperatorLeft`, `levelZeroPieceLeft`, `levelZeroDefectLeft`,
  `levelZeroPolymerKernelLeft`: the left walk expansion of `F_y(A)` (the columns of `F_y(A)` along
  the chart under the cutoff, `Matrix.localOfRefCol`), the level-zero form of
  `perturbedPolymerKernelLeft`.
* `levelZeroPolymerKernelSym`: `S_{0,y}^{sy}(X) = (S_{0,y}(X) + S'_{0,y}(X)) / 2`.
* `levelZeroCovariance`: `Γ_0(s, A) = ∑_X s^X S_{0,0}^{sy}(X)`.

## Main results

* `levelZeroDiagonal_one`: `H_0(1) = 1` (l.7823–7824).
* `levelZeroDiagonal_apply_eq_zero`: the row of `H_0(s)` at `(c, g)` vanishes unless every cube
  meeting `K_c` is active (l.7825–7826).
* `norm_levelZeroDiagonal_apply_le`: for `‖s_□‖ ≤ R` the entries are at most `R^{#Cub(c)}` on the
  diagonal and zero off it.
* `card_levelZeroCubes_le`, `card_levelZeroCubes_le_eight`,
  `norm_levelZeroDiagonal_apply_le_pow_eight`: the degree bound of l.7874–7877 — `#Cub(c) ≤ 2^{n+1}`
  when the cubes tile the torus and `4L + 1 ≤ s_c`, `#Cub(c) ≤ 8` at the source's `M ≥ L²`, `L ≥ 5`,
  hence entries at most `R⁸` (the source's `M^{8 α₀}`) for `R ≥ 1`.
* `connected_induce_levelZeroCubes`: `Cub(c)` is face-connected (l.7876), whenever the cubes tile
  the torus, in every dimension.
* `differentiable_levelZeroDiagonal_apply`, `differentiable_levelZeroCovariance_apply`: both
  families are entire in the weakening parameters.
* `levelZeroCovariance_one`, `levelZeroCovariance_one_eq_inv`: `Γ_0(1) = ∑_X S_{0,0}^{sy}(X)`, which
  is `F_0⁻¹` when the right and the left polymer propagators both add up to `F_0⁻¹` (reduction of
  "at `s = 1` these are the exact operators", l.7767; the right sum is
  `exists_levelZeroPolymerKernel_spec`, the left one is owed).
* `differentiableOn_levelZeroPolymerKernelLeft_apply`,
  `differentiableOn_levelZeroPolymerKernelSym_apply`, `differentiableOn_levelZeroCovariance_apply`:
  along a holomorphic curve of nowhere vanishing link fields and unit block phases with invertible
  right and left local operators and uniform majorants of the local pieces and defects, every entry
  is holomorphic (reductions in the form of `differentiableOn_levelZeroPolymerKernel_apply`; the
  right local hypotheses are conclusions of `exists_levelZeroPolymerKernel_spec`, the left ones are
  owed).
* `blockPenaltyCoeff_zero`, `not_sub_le_blockPenaltyCoeff_zero`: the formula `b_k` evaluated at
  `k = 0` is the junk value `0`, and the first conclusion `1 - L⁻¹ ≤ b_k` of
  `blockPenaltyCoeffs_mesh_conditions` is false at `k = 0`: the level-`k ≥ 1` penalty data have no
  level-zero instance; the source's level zero uses `F_0` (`b̄_0 = b_L`, `H_0 = 1`, `Σ_0^+ = Γ_0`,
  l.10435–10437) instead.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1–4.3
  (eq:local-level-zero-families, Proposition 4.3), QED3.tex 31a47c5.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The penalty coefficient has no level-zero instance -/

/-- **The blocking coefficient at `k = 0` is a junk value**: `(1 - L⁻¹) / (1 - L⁰) = 0`. -/
theorem blockPenaltyCoeff_zero (L : ℝ) : blockPenaltyCoeff L 0 = 0 := by
  simp [blockPenaltyCoeff]

/-- **The level-`k ≥ 1` penalty bound fails at `k = 0`**: `1 - L⁻¹ ≤ b_0` is false for `L > 1`,
so the premise `1 ≤ k` of `blockPenaltyCoeffs_mesh_conditions` cannot be dropped. -/
theorem not_sub_le_blockPenaltyCoeff_zero {L : ℝ} (hL : 1 < L) :
    ¬ 1 - L⁻¹ ≤ blockPenaltyCoeff L 0 := by
  rw [blockPenaltyCoeff_zero, not_le, sub_pos]
  exact inv_lt_one_of_one_lt₀ hL

/-! ### The level-zero diagonal family -/

section Diagonal

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s]

variable (sc K L : ℕ) in
/-- **The cubes meeting `K_c`** (QED3.tex 31a47c5 l.7757–7759): `Cub(c)`, the cubes of side `sc`
(`cubeIndex sc K`) having a site in common with `K_c = {c' : |c' - c|_∞ ≤ 2L}` (l.7553). -/
def levelZeroCubes (c : Fin (n + 1) → ZMod N) : Finset (Fin (n + 1) → ZMod K) :=
  (univ.filter fun c' : Fin (n + 1) → ZMod N ↦ ZMod.torusSupDist c' c ≤ 2 * L).image
    (cubeIndex sc K)

theorem mem_levelZeroCubes {sc K L : ℕ} {c : Fin (n + 1) → ZMod N}
    {a : Fin (n + 1) → ZMod K} :
    a ∈ levelZeroCubes sc K L c ↔
      ∃ c', ZMod.torusSupDist c' c ≤ 2 * L ∧ cubeIndex sc K c' = a := by
  simp [levelZeroCubes]

/-- The cube of `c` meets `K_c`. -/
theorem cubeIndex_mem_levelZeroCubes (sc K L : ℕ) (c : Fin (n + 1) → ZMod N) :
    cubeIndex sc K c ∈ levelZeroCubes sc K L c :=
  mem_levelZeroCubes.2 ⟨c, by simp [ZMod.torusSupDist], rfl⟩

/-- **One coordinate interval of `K_c` meets at most two consecutive blocks** (QED3.tex 31a47c5
l.7874–7875): on the torus `ℤ/(s_c K)` with blocks of side `s_c ≥ 4L + 1`, a point `a` at
distance at most `2L` from `b` lies in the block of the left end `b - 2L` of the interval or in
the next one (indices mod `K`). -/
theorem natCast_val_div_eq_or_eq_add_one {sc K L : ℕ} [NeZero (sc * K)] (hL : 4 * L + 1 ≤ sc)
    {a b : ZMod (sc * K)} (hab : (a - b).valMinAbs.natAbs ≤ 2 * L) :
    ((a.val / sc : ℕ) : ZMod K) = (((b - ((2 * L : ℕ) : ZMod (sc * K))).val / sc : ℕ) : ZMod K) ∨
      ((a.val / sc : ℕ) : ZMod K) =
        (((b - ((2 * L : ℕ) : ZMod (sc * K))).val / sc : ℕ) : ZMod K) + 1 := by
  set e : ZMod (sc * K) := b - ((2 * L : ℕ) : ZMod (sc * K)) with he
  set z : ℤ := (a - b).valMinAbs with hz
  have hz1 : -(2 * L : ℤ) ≤ z ∧ z ≤ 2 * L := by
    rcases Int.natAbs_eq z with h | h <;> omega
  have hnn : 0 ≤ z + 2 * L := by omega
  have hae : a - e = (((z + 2 * L).toNat : ℕ) : ZMod (sc * K)) := by
    have hcast : ((((z + 2 * L).toNat : ℕ) : ℤ) : ZMod (sc * K)) =
        (((z + 2 * L).toNat : ℕ) : ZMod (sc * K)) := Int.cast_natCast _
    rw [← hcast, Int.toNat_of_nonneg hnn]
    push_cast
    rw [hz, ZMod.coe_valMinAbs, he]
    push_cast
    ring
  have ht : (a - e).val ≤ 4 * L := by
    have h4 : (z + 2 * L).toNat ≤ 4 * L := by
      rw [Int.toNat_le]
      omega
    rw [hae, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans h4
  have hv : a.val = (e.val + (a - e).val) % (sc * K) := by
    rw [← ZMod.val_add, add_sub_cancel]
  have hdiv : a.val / sc = (e.val + (a - e).val) / sc % K := by
    rw [hv, Nat.mod_mul_right_div_self]
  have hsc : 0 < sc := by omega
  have hj : (e.val + (a - e).val) / sc = e.val / sc ∨
      (e.val + (a - e).val) / sc = e.val / sc + 1 := by
    have h1 : e.val / sc ≤ (e.val + (a - e).val) / sc := Nat.div_le_div_right (by omega)
    have h2 : (e.val + (a - e).val) / sc < e.val / sc + 2 := by
      rw [Nat.div_lt_iff_lt_mul hsc, add_mul]
      have h3 := Nat.lt_div_mul_add (a := e.val) hsc
      generalize e.val / sc * sc = J at h3 ⊢
      omega
    generalize (e.val + (a - e).val) / sc = P at h1 h2 ⊢
    generalize e.val / sc = Q at h1 h2 ⊢
    omega
  rw [hdiv, ZMod.natCast_mod]
  rcases hj with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Nat.cast_succ])

/-- **`#Cub(c) ≤ 2^{n+1}`** (QED3.tex 31a47c5 l.7874–7877 in dimension `n + 1`): when the cubes
of side `s_c` tile the torus (`s_c K = N`) and `4L + 1 ≤ s_c`, each coordinate interval of `K_c`
meets at most two consecutive blocks, so `Cub(c)` lies in a product of two-element sets. -/
theorem card_levelZeroCubes_le {sc K L : ℕ} (hN : sc * K = N) (hL : 4 * L + 1 ≤ sc)
    (c : Fin (n + 1) → ZMod N) : #(levelZeroCubes sc K L c) ≤ 2 ^ (n + 1) := by
  subst hN
  set j : Fin (n + 1) → ZMod K := fun μ ↦
    (((c μ - ((2 * L : ℕ) : ZMod (sc * K))).val / sc : ℕ) : ZMod K)
  have hsub : levelZeroCubes sc K L c ⊆
      Fintype.piFinset fun μ ↦ ({j μ, j μ + 1} : Finset (ZMod K)) := by
    intro a ha
    obtain ⟨c', hc', rfl⟩ := mem_levelZeroCubes.1 ha
    rw [Fintype.mem_piFinset]
    intro μ
    change (((c' μ).val / sc : ℕ) : ZMod K) ∈ ({j μ, j μ + 1} : Finset (ZMod K))
    rcases natCast_val_div_eq_or_eq_add_one hL ((ZMod.torusSupDist_le_iff.1 hc') μ) with h | h
    · rw [h]
      exact mem_insert_self _ _
    · rw [h]
      exact mem_insert_of_mem (mem_singleton_self _)
  calc #(levelZeroCubes sc K L c)
      ≤ #(Fintype.piFinset fun μ ↦ ({j μ, j μ + 1} : Finset (ZMod K))) := card_le_card hsub
    _ = ∏ μ, #({j μ, j μ + 1} : Finset (ZMod K)) := Fintype.card_piFinset _
    _ ≤ 2 ^ #(univ : Finset (Fin (n + 1))) :=
        prod_le_pow_card univ _ 2 fun μ _ ↦ card_le_two
    _ = 2 ^ (n + 1) := by rw [card_univ, Fintype.card_fin]

/-- **`#Cub(c) ≤ 8`** (QED3.tex 31a47c5 l.7874–7877, at the source's hypotheses `M ≥ L²`,
`L ≥ 5`, `η_0 = 1`): the cubes of side `M` meeting `K_c` are at most eight. -/
theorem card_levelZeroCubes_le_eight {sc K L : ℕ} (hN : sc * K = N) (hL : 5 ≤ L)
    (hM : L ^ 2 ≤ sc) (c : Fin 3 → ZMod N) : #(levelZeroCubes sc K L c) ≤ 8 := by
  have h5 : 5 * L ≤ L * L := Nat.mul_le_mul_right L hL
  have hM' : L * L ≤ sc := by rwa [sq] at hM
  generalize L * L = Q at h5 hM'
  exact (card_levelZeroCubes_le hN (by omega) c).trans (by norm_num)

/-- **`Cub(c)` is face-connected** (QED3.tex 31a47c5 l.7876, "Its at most eight meeting cubes are
face-connected and contain the cube of `c`", the face-connectedness clause; the containment is
`cubeIndex_mem_levelZeroCubes`): when the cubes of side `s_c` tile the torus (`s_c K = N`), the
cubes meeting `K_c = {c' : |c' - c|_∞ ≤ 2L}` induce a connected subgraph of the cube wall graph,
for every `L` and in every dimension. `Cub(c)` is the image of the integer box `[-2L, 2L]^{n+1}`
under `v ↦ cubeIndex (c + v)` (`ZMod.coe_valMinAbs`,
`ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq`); the box is connected
(`SimpleGraph.connected_induce_hasse_pi_int_Icc`), a wall of `ℤ^{n+1}` reduces to equal or
adjacent sites of the fine torus (`intCast_eq_or_adj_of_adj`, translated by `c`), and adjacent
sites lie in equal or adjacent cubes (`torusCoarse_eq_or_adj`; `cubeIndex = torusCoarse` at
`N = s_c K`), so the image is connected (`Connected.induce_image_of_forall_adj`). -/
theorem connected_induce_levelZeroCubes {sc K L : ℕ} (hN : sc * K = N)
    (c : Fin (n + 1) → ZMod N) :
    ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (levelZeroCubes sc K L c : Set (Fin (n + 1) → ZMod K))).Connected := by
  subst hN
  have hsc : sc ≠ 0 := fun h ↦ NeZero.ne (sc * K) (by rw [h, zero_mul])
  have hK : K ≠ 0 := fun h ↦ NeZero.ne (sc * K) (by rw [h, mul_zero])
  have : NeZero sc := ⟨hsc⟩
  have : NeZero K := ⟨hK⟩
  have himg : (levelZeroCubes sc K L c : Set (Fin (n + 1) → ZMod K)) =
      (fun v : Fin (n + 1) → ℤ ↦ cubeIndex sc K (c + fun i ↦ (v i : ZMod (sc * K)))) ''
        Set.Icc (fun _ ↦ -(2 * (L : ℤ))) (fun _ ↦ 2 * (L : ℤ)) := by
    ext a
    simp only [Finset.mem_coe, mem_levelZeroCubes, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨c', hc', rfl⟩
      have hb : ∀ i, (c' i - c i).valMinAbs.natAbs ≤ 2 * L := ZMod.torusSupDist_le_iff.1 hc'
      refine ⟨fun i ↦ (c' i - c i).valMinAbs, ⟨Pi.le_def.2 fun i ↦ ?_, Pi.le_def.2 fun i ↦ ?_⟩,
        ?_⟩
      · have := hb i
        rcases Int.natAbs_eq (c' i - c i).valMinAbs with h | h <;> omega
      · have := hb i
        rcases Int.natAbs_eq (c' i - c i).valMinAbs with h | h <;> omega
      · congr 1
        funext i
        simp only [Pi.add_apply, ZMod.coe_valMinAbs, add_sub_cancel]
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      refine ⟨c + fun i ↦ (v i : ZMod (sc * K)), ZMod.torusSupDist_le_iff.2 fun i ↦ ?_, rfl⟩
      simp only [Pi.add_apply, add_sub_cancel_left]
      refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq rfl).trans ?_
      have h1 : -(2 * (L : ℤ)) ≤ v i := Pi.le_def.1 hv1 i
      have h2 : v i ≤ 2 * (L : ℤ) := Pi.le_def.1 hv2 i
      rcases Int.natAbs_eq (v i) with h | h <;> omega
  have htr : ∀ x y : Fin (n + 1) → ZMod (sc * K),
      (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod (sc * K))).Adj x y →
        (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod (sc * K))).Adj (c + x) (c + y) :=
    fun x y hxy ↦ by
      obtain ⟨hne, i, hi⟩ := SimpleGraph.cubeWallGraph_adj_iff.1 hxy
      refine SimpleGraph.cubeWallGraph_adj_iff.2 ⟨fun h ↦ hne (add_left_cancel h), i, ?_⟩
      rcases hi with h | h
      · exact Or.inl (by rw [add_assoc, h])
      · exact Or.inr (by rw [add_assoc, ← h])
  rw [himg]
  have hbox := SimpleGraph.connected_induce_hasse_pi_int_Icc (ι := Fin (n + 1))
    (a := fun _ ↦ -(2 * (L : ℤ))) (b := fun _ ↦ 2 * (L : ℤ)) (Pi.le_def.2 fun i ↦ by omega)
  refine hbox.induce_image_of_forall_adj fun v v' _ _ h ↦ ?_
  · rcases EuclideanSpace.intCast_eq_or_adj_of_adj (N := sc * K)
      (SimpleGraph.cubeWallGraph_adj_of_hasse_adj h) with he | ha
    · left
      rw [he]
    · exact EuclideanSpace.torusCoarse_eq_or_adj (L := sc) (N' := K) (htr _ _ ha)

variable (sc K L : ℕ) in
/-- **The level-zero diagonal family** `H_0(s)` (QED3.tex 31a47c5 eq:local-level-zero-families,
l.7760–7763): `(H_0(s) u)(c, g) = (∏_{□ ∈ Cub(c)} s_□) u(c, g)` on the chamber spinors. -/
def levelZeroDiagonal (t : (Fin (n + 1) → ZMod K) → ℂ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  diagonal fun x ↦ ∏ a ∈ levelZeroCubes sc K L x.1.1, t a

/-- **`H_0(1) = 1`** (l.7823–7824: "equals the identity at `s = 1`"). -/
theorem levelZeroDiagonal_one (sc K L : ℕ) :
    levelZeroDiagonal (n := n) (N := N) (s := s) sc K L 1 = 1 := by
  simp [levelZeroDiagonal, Matrix.diagonal_one]

/-- **The row of `H_0(s)` at `(c, g)` vanishes unless every cube meeting `K_c` is active**
(l.7825–7826). -/
theorem levelZeroDiagonal_apply_eq_zero {sc K L : ℕ} {t : (Fin (n + 1) → ZMod K) → ℂ}
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s} {a : Fin (n + 1) → ZMod K}
    (ha : a ∈ levelZeroCubes sc K L x.1.1) (ht : t a = 0)
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    levelZeroDiagonal sc K L t x x' = 0 := by
  rw [levelZeroDiagonal, diagonal_apply]
  split_ifs
  · exact prod_eq_zero ha ht
  · rfl

/-- **The diagonal family on the polydisc**: for `‖s_□‖ ≤ R` the entries are at most
`R^{#Cub(c)}` on the diagonal and zero off it. -/
theorem norm_levelZeroDiagonal_apply_le {sc K L : ℕ} {R : ℝ} {t : (Fin (n + 1) → ZMod K) → ℂ}
    (ht : ∀ a, ‖t a‖ ≤ R) (x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    ‖levelZeroDiagonal sc K L t x x'‖ ≤
      if x = x' then R ^ #(levelZeroCubes sc K L x.1.1) else 0 := by
  rw [levelZeroDiagonal, diagonal_apply]
  split_ifs
  · rw [norm_prod]
    exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ ht a).trans (le_of_eq (prod_const R))
  · rw [norm_zero]

/-- **The diagonal family on the polydisc, degree eight** (QED3.tex 31a47c5 l.7876–7877, the
source's `M^{8 α₀}` at `R = M^{α₀}`): at `M ≥ L²`, `L ≥ 5` and `R ≥ 1`, `‖s_□‖ ≤ R` gives entries
of `H_0(s)` at most `R⁸` (`card_levelZeroCubes_le_eight`). -/
theorem norm_levelZeroDiagonal_apply_le_pow_eight {sc K L : ℕ} (hN : sc * K = N) (hL : 5 ≤ L)
    (hM : L ^ 2 ≤ sc) {R : ℝ} (hR : 1 ≤ R) {t : (Fin 3 → ZMod K) → ℂ} (ht : ∀ a, ‖t a‖ ≤ R)
    (x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) :
    ‖levelZeroDiagonal sc K L t x x'‖ ≤ R ^ 8 := by
  refine (norm_levelZeroDiagonal_apply_le ht x x').trans ?_
  split_ifs
  · exact pow_le_pow_right₀ hR (card_levelZeroCubes_le_eight hN hL hM _)
  · positivity

/-- **The diagonal family is entire in the weakening parameters.** -/
theorem differentiable_levelZeroDiagonal_apply (sc K L : ℕ) [NeZero K]
    (x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    Differentiable ℂ fun t : (Fin (n + 1) → ZMod K) → ℂ ↦ levelZeroDiagonal sc K L t x x' := by
  have hprod (Z : Finset (Fin (n + 1) → ZMod K)) :
      Differentiable ℂ fun t : (Fin (n + 1) → ZMod K) → ℂ ↦ ∏ c ∈ Z, t c := by
    induction Z using Finset.induction_on with
    | empty => simp
    | insert c Z hc ih => simpa [Finset.prod_insert hc] using (differentiable_apply c).fun_mul ih
  simp only [levelZeroDiagonal, diagonal_apply]
  split_ifs
  · exact hprod _
  · exact differentiable_const _

/-- **`H_0(s)` is scalar in the spin**: `H_0(s) = diag_v (∏_{□ ∈ Cub(v)} s_□) ⊗ 1`. -/
theorem levelZeroDiagonal_eq_kronecker (sc K L : ℕ) (t : (Fin (n + 1) → ZMod K) → ℂ) :
    levelZeroDiagonal (s := s) sc K L t =
      diagonal (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        ∏ a ∈ levelZeroCubes sc K L v.1, t a) ⊗ₖ (1 : Matrix s s ℂ) := by
  ext ⟨v, i⟩ ⟨v', j⟩
  simp only [levelZeroDiagonal, diagonal_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **The barred diagonal family is `H_0(s)`** (`H̄_0(s, A) = C⁻¹ H_0(s, -A) C`, QED3.tex 31a47c5
l.11384, with `H_0` independent of `A` and scalar in the spin; at `s = 1`, `H_0 = H̄_0 = 1`,
l.10976): for `V' V = 1`, `(1 ⊗ V') H_0(s) (1 ⊗ V) = H_0(s)`. -/
theorem one_kronecker_mul_levelZeroDiagonal_mul_one_kronecker [Fintype s] (sc K L : ℕ)
    (t : (Fin (n + 1) → ZMod K) → ℂ) {V V' : Matrix s s ℂ} (hV : V' * V = 1) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        levelZeroDiagonal sc K L t *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) =
      levelZeroDiagonal sc K L t := by
  rw [levelZeroDiagonal_eq_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, hV]

end Diagonal

/-! ### The level-zero left walk expansion and the symmetrized covariance -/

section WalkLeft

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (J sc : ℕ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The level-zero left local operator of the corner `k`**, on the auxiliary torus: the columns
of `F_y(A)` along the chart over the cutoff `h_k`, those of the reference `levelZeroReference`
elsewhere (`Matrix.localOfRefCol`; the right one is `levelZeroLocalOperator`). -/
def levelZeroLocalOperatorLeft (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  localOfRefCol (chartRows s N ℓ J sc k)
    ((cornerChart (s := s) (N := N) ℓ J sc k).toMatrix *
      levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y *
        (cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix)
    (levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k)

/-- **The level-zero left local piece** `h_k S_k h_k`, `S_k = res F_k⁻¹ ext` with the left local
operator. -/
def levelZeroPieceLeft (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k * chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
    (levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) *
    cutoffMatrix sc k

/-- **The level-zero left defect** `h_k S_k ⁅F_y(A), h_k⁆`. -/
def levelZeroDefectLeft (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k * chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
    (levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) *
    ⁅levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y,
      cutoffMatrix (s := s) (N := N) sc k⁆

/-- **The level-zero left polymer propagator** `S'_{0,y}(Z, A)`: the left walks of the level-zero
parametrix whose support `X'_{ω₀} ∪ walkSupport X' ω` is `Z` (`Matrix.polymerKernelLeft`). -/
def levelZeroPolymerKernelLeft [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  polymerKernelLeft (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      X' (ω.2 0) ∪ walkSupport X' ω.2)
    (levelZeroPieceLeft γ w ρ p β ℓ M Γ bL sc u φL y)
    (levelZeroDefectLeft γ w ρ p β ℓ M Γ bL sc u φL y) Z

/-- **The level-zero symmetrized polymer propagator**
`S_{0,y}^{sy}(Z, A) = (S_{0,y}(Z, A) + S'_{0,y}(Z, A)) / 2` (FBM1's `S^{sy}` at `k = 0`,
QED3.tex 31a47c5 l.7608–7614). -/
def levelZeroPolymerKernelSym [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (1 / 2 : ℂ) • (levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z y +
    levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' Z y)

/-- **The level-zero weakened covariance** `Γ_0(s, A) = S_0^{sy}(s, A)` (QED3.tex 31a47c5
eq:local-level-zero-families, l.7764): the weakened sum `∑_Z s^Z S_{0,0}^{sy}(Z, A)` of the
symmetrized level-zero polymer propagators at `y = 0`. -/
def levelZeroCovariance [NeZero K] {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (t : κ' → ℂ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  weakenedSum (fun Z ↦ levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' Z 0) t

/-- **The level-zero covariance is entire in the weakening parameters.** -/
theorem differentiable_levelZeroCovariance_apply [NeZero K] {κ' : Type*} [Fintype κ']
    [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    Differentiable ℂ fun t ↦ levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t a b :=
  differentiable_weakenedSum_apply _ a b

/-- **At `s = 1` the level-zero covariance is the sum of the symmetrized propagators.** -/
theorem levelZeroCovariance_one [NeZero K] {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') :
    levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' 1 =
      ∑ Z, levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' Z 0 :=
  weakenedSum_one _

/-- **`Γ_0(1) = F_0⁻¹`** (reduction of "at `s = 1` these are the exact operators", QED3.tex
31a47c5 l.7767, to the two walk sums): if the right polymer propagators (`hR`, a conclusion of
`exists_levelZeroPolymerKernel_spec` at `y = 0`) and the left ones (`hL`, owed) both add up to
`F_0(A)⁻¹`, so does the symmetrized family. -/
theorem levelZeroCovariance_one_eq_inv [NeZero K] {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (hR : ∑ Z, levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z 0 =
      (levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0)⁻¹)
    (hL : ∑ Z, levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' Z 0 =
      (levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0)⁻¹) :
    levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' 1 =
      (levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0)⁻¹ := by
  rw [levelZeroCovariance_one]
  simp only [levelZeroPolymerKernelSym, ← smul_sum, sum_add_distrib, hR, hL]
  rw [← two_smul ℂ, smul_smul]
  norm_num

end WalkLeft

/-! ### Holomorphy in the complex data -/

section HolomorphicLeft

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (sc : ℕ) {U : Set ℂ}
  {u : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
  {φL : ℂ → (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}

/-- **The level-zero left polymer propagators are holomorphic in the complex data**: along a curve
`t ↦ (z(t), φ_L(t))` of nowhere vanishing link fields and unit block phases with holomorphic
entries on the open set `U`, with invertible left local operators and majorants of the left local
pieces and defects bounded by `C` and `q < 1` uniformly on `U`, every entry of every
`S'_{0,y}(Z)(t)` is holomorphic on `U` (the left form of
`differentiableOn_levelZeroPolymerKernel_apply`). -/
theorem differentiableOn_levelZeroPolymerKernelLeft_apply [NeZero K] (hU : IsOpen U)
    (hu : ∀ l, DifferentiableOn ℂ (fun t ↦ u t l) U) (hu0 : ∀ t ∈ U, ∀ l, u t l ≠ 0)
    (hφL : ∀ v, DifferentiableOn ℂ (fun t ↦ (φL t v : ℂ)) U) (y : ℝ)
    (hloc : ∀ t ∈ U, ∀ k : Fin (n + 1) → ZMod K, IsUnit (levelZeroLocalOperatorLeft γ w ρ p β ℓ M
      Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroPieceLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroDefectLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ q)
    (hq : q < 1) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ
      (fun t ↦ levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) X' Z y a b) U := by
  have hcst : ∀ {l m : Type _} (A : Matrix l m ℂ) i j,
      DifferentiableOn ℂ (fun _ : ℂ ↦ A i j) U := fun A i j ↦ differentiableOn_const _
  have hcst' := @hcst
  have hF : ∀ i j, DifferentiableOn ℂ (fun t ↦ levelZeroDiracAt p γ w ρ M (u t) Γ
      (blockMeanUnits (fun v ↦ β v.1) (φL t)) bL y i j) U :=
    differentiableOn_levelZeroDiracAt_apply p γ w ρ M hu hu0 Γ
      (fun i j ↦ differentiableOn_blockMeanUnits_apply _ hφL i j) bL y
  have hR : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦
      levelZeroReference γ w ρ ℓ M Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k i j) U :=
    fun k ↦ differentiableOn_levelZeroDiracAt_apply (ZMod.torusCast _) γ w ρ M
      (differentiableOn_chartFoldLinkField_apply _ _ _ _ _ hu hu0)
      (fun t ht ↦ chartFoldLinkField_ne_zero _ _ _ _ _ (hu0 t ht)) Γ
      (fun i j ↦ differentiableOn_blockMeanUnits_apply _ (fun _ ↦ hφL _) i j) bL y
  have hL : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦
      levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k i j)
        U :=
    fun k i j ↦ by
    simp only [levelZeroLocalOperatorLeft, localOfRefCol, Matrix.add_apply, colRestrict_apply,
      Matrix.sub_apply]
    refine (hR k i j).add ?_
    split_ifs
    · exact (differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (hcst' _) hF i j)
        (hcst' _) i j).sub (hR k i j)
    · exact differentiableOn_const _
  have hG : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦ chartInverse
      (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
      (levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k) i j)
        U :=
    fun k i j ↦ by
    simp only [chartInverse]
    exact differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (hcst _)
      (differentiableOn_ringInverse_apply (hL k) fun t ht ↦ hloc t ht k) i j) (hcst _) i j
  have hPd : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦
      levelZeroPieceLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k i j) U :=
    fun k i j ↦ differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (hcst _) (hG k) i j) (hcst _) i j
  have hTd : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦
      levelZeroDefectLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k i j) U := by
    intro k i j
    refine differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (hcst _) (hG k) i j) (fun i j ↦ ?_) i j
    simp only [Ring.lie_def, Matrix.sub_apply]
    exact (differentiableOn_mul_apply hF (hcst _) i j).sub
      (differentiableOn_mul_apply (hcst _) hF i j)
  exact differentiableOn_polymerKernelLeft_apply hU hω0 hωm _ hPd hTd hP hT hq Z a b

/-- **The level-zero symmetrized polymer propagators are holomorphic in the complex data** under
the hypotheses of `differentiableOn_levelZeroPolymerKernel_apply` (right local operators,
`hloc`, `hP`, `hT`) and `differentiableOn_levelZeroPolymerKernelLeft_apply` (left ones, `hlocL`,
`hPL`, `hTL`). -/
theorem differentiableOn_levelZeroPolymerKernelSym_apply [NeZero K] (hU : IsOpen U)
    (hu : ∀ l, DifferentiableOn ℂ (fun t ↦ u t l) U) (hu0 : ∀ t ∈ U, ∀ l, u t l ≠ 0)
    (hφL : ∀ v, DifferentiableOn ℂ (fun t ↦ (φL t v : ℂ)) U) (y : ℝ)
    (hloc : ∀ t ∈ U, ∀ k : Fin (n + 1) → ZMod K, IsUnit (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL
      (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k))
    (hlocL : ∀ t ∈ U, ∀ k : Fin (n + 1) → ZMod K, IsUnit (levelZeroLocalOperatorLeft γ w ρ p β ℓ M
      Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroPiece γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroDefect γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ q)
    (hPL : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroPieceLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ C)
    (hTL : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroDefectLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ q)
    (hq : q < 1) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ
      (fun t ↦ levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc (u t) (φL t) X' Z y a b) U := by
  simp only [levelZeroPolymerKernelSym, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact ((differentiableOn_levelZeroPolymerKernel_apply γ w ρ p β ℓ M Γ bL sc hU hu hu0 hφL y hloc
    hω0 hωm hP hT hq X' Z a b).add (differentiableOn_levelZeroPolymerKernelLeft_apply γ w ρ p β ℓ
      M Γ bL sc hU hu hu0 hφL y hlocL hω0 hωm hPL hTL hq X' Z a b)).const_mul _

/-- **The level-zero covariance is holomorphic in the complex data** (`Γ_0(s, A)` analytic in the
connection, QED3.tex 31a47c5 l.7767–7769, reduced to the local hypotheses at `y = 0`): under the
hypotheses of `differentiableOn_levelZeroPolymerKernelSym_apply` at `y = 0`, for every weakening
parameter `σ`, every entry of `Γ_0(σ)(t)` is holomorphic on `U`. -/
theorem differentiableOn_levelZeroCovariance_apply [NeZero K] (hU : IsOpen U)
    (hu : ∀ l, DifferentiableOn ℂ (fun t ↦ u t l) U) (hu0 : ∀ t ∈ U, ∀ l, u t l ≠ 0)
    (hφL : ∀ v, DifferentiableOn ℂ (fun t ↦ (φL t v : ℂ)) U)
    (hloc : ∀ t ∈ U, ∀ k : Fin (n + 1) → ZMod K, IsUnit (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL
      (3 * (sc / ℓ) / 2) sc (u t) (φL t) 0 k))
    (hlocL : ∀ t ∈ U, ∀ k : Fin (n + 1) → ZMod K, IsUnit (levelZeroLocalOperatorLeft γ w ρ p β ℓ M
      Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) 0 k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroPiece γ w ρ p β ℓ M Γ bL sc (u t) (φL t) 0 k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroDefect γ w ρ p β ℓ M Γ bL sc (u t) (φL t) 0 k).map (‖·‖)) ≤ q)
    (hPL : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroPieceLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) 0 k).map (‖·‖)) ≤ C)
    (hTL : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroDefectLeft γ w ρ p β ℓ M Γ bL sc (u t) (φL t) 0 k).map (‖·‖)) ≤ q)
    (hq : q < 1) {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' → ℂ)
    (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ
      (fun t ↦ levelZeroCovariance γ w ρ p β ℓ M Γ bL sc (u t) (φL t) X' σ a b) U := by
  simp only [levelZeroCovariance, weakenedSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact DifferentiableOn.fun_sum fun Z _ ↦ (differentiableOn_levelZeroPolymerKernelSym_apply γ w ρ
    p β ℓ M Γ bL sc hU hu hu0 hφL 0 hloc hlocL hω0 hωm hP hT hPL hTL hq X' Z a b).const_mul _

end HolomorphicLeft

end AffineSignedPerm
