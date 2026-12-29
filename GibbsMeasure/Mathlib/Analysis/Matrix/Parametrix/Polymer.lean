/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Weakening

/-!
# Polymer kernels of walk expansions

For a family `G ω` indexed by walks (`(k : ℕ) × γ k`, `γ k` finite) and a **support** map
assigning to each walk `ω` a finite set `supp ω` of cubes `κ` (in the sources
`X_ω = ⋃ □_i^{~1}`), the **polymer part** of a set of cubes `Z` collects the terms supported on
`Z`, and the **weakened sum** weights the polymer parts by parameters `s : κ → 𝕜`,

  `S(Z) = ∑_{supp ω = Z} G ω`  (`Parametrix.polymerPart`),
  `S(s) = ∑_Z s^Z S(Z)`, `s^Z = ∏_{c ∈ Z} s c`  (`Parametrix.weakenedSum`),

so that `S(s) = ∑_ω s^{supp ω} G ω` (`Parametrix.weakenedSum_polymerPart`), `S(1) = ∑_Z S(Z)`
(`Parametrix.weakenedSum_one`), and `S(s)` is linear in `S` (`Parametrix.weakenedSum_add`,
`Parametrix.weakenedSum_smul`). These are FBM1's `S_y(X, A)` and `S_y(s, A)`, whose weights
include the first cube; Dimock's weakening omits it (`Parametrix.walkWeight`).

For matrices whose `k`-th shell has majorant of weighted row norm at most `C qᵏ` with `q < 1`:

* `Matrix.sum_polymerPart`: `∑_Z S(Z) = ∑_ω G ω` (FBM1 (polymer-propagator-sum)).
* `Matrix.weightedRowNorm_polymerPart_le`: **polymer decay**. If every walk of length `k` has
  `#supp ω ≤ K (k + 1)` and `p ≥ 1` with `p^K q < 1`, then
  `‖S(Z)‖_w ≤ p^K C / ((1 - p^K q) p^{#Z})`: the indicator of `supp ω = Z` is at most
  `p^{-#Z} p^{K (k + 1)}` (`Matrix.summable_and_weightedRowNorm_tsum_smul_le_of_shell`). This is
  FBM1 (polymer-propagator-bound) with `p = e^{κ'}`; since `d_M(X) ≤ |X|_M - 1`, the decay in the
  number of cubes implies FBM1's decay in `d_M`.
* `Matrix.weightedRowNorm_weakenedSum_polymerPart_le`: **the weakened family**. For `‖s c‖ ≤ r`,
  `r ≥ 1`, `r^K q < 1`, `‖S(s)‖_w ≤ r^K C / (1 - r^K q)` (FBM1 (weakened-propagator-bound) with
  `r = M^{α₀}`).

The **polymer kernel** of a walk expansion `D A⁻¹ = ∑_ω D G_ω` (`Matrix.walkProd`) is the polymer
part of its walk terms, `S(Z) = ∑_{supp ω = Z} D G_ω` (`Matrix.polymerKernel`), with the three
results above (`Matrix.sum_polymerKernel`, `Matrix.weightedRowNorm_polymerKernel_le`,
`Matrix.weightedRowNorm_weakenedSum_polymerKernel_le`) when `‖∑ |D P|‖_{w'} ≤ C` and
`‖∑ |T|‖_w ≤ q`. A left factor passes inside: `D' S(Z) = ∑_{supp ω = Z} D' D G_ω` and
`D' S(s) = ∑_Z s^Z D' S(Z)` (`Matrix.mul_polymerKernel`, `Matrix.mul_weakenedSum`); this is how a
Hölder quotient of `S(s)` only meets the first factor of each walk.

* `Matrix.polymerKernel_congr`: `S(Z)` only reads the factors of the corners `k` whose cubes
  `X'_k` lie in `Z`, when every step of a walk weakens cubes of its support
  (`Parametrix.subset_union_walkSupport`, `Parametrix.walkProd_congr`).
* `Matrix.exists_apply_ne_zero_of_polymerKernel_apply_ne_zero`: a nonzero entry of `S(Z)` is a
  nonzero entry of a walk term supported on `Z`; with
  `Matrix.exists_mem_cons_apply_ne_zero_of_mul_prod_apply_ne_zero` this locates the rows and
  columns of `S(Z)` in the first and last factors.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1,
  Proposition 4.1 (`prop:weakened-polymer-propagators`).
* J. Dimock, *The renormalization group according to Balaban I. Small fields*, arXiv:1108.1335,
  §2.5.
-/

@[expose] public section

open Finset Parametrix
open scoped NNReal

namespace Parametrix

variable {ι κ 𝒜 : Type*}

/-- Every cube weakened by a step of a walk is in its support `X'_{ω₀} ∪ walkSupport X' ω`. -/
theorem subset_union_walkSupport [DecidableEq κ] (X' : ι → Finset κ) {n : ℕ}
    (ω : Fin (n + 1) → ι) (i : Fin (n + 1)) : X' (ω i) ⊆ X' (ω 0) ∪ walkSupport X' ω := by
  cases i using Fin.cases with
  | zero => exact subset_union_left
  | succ j => exact fun x hx ↦ mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ j, hx⟩)

/-- **A walk term only reads its factors along the walk.** -/
theorem walkProd_congr [Monoid 𝒜] {P T P' T' : ι → 𝒜} {n : ℕ} {ω : Fin (n + 1) → ι}
    (h : ∀ i, P (ω i) = P' (ω i) ∧ T (ω i) = T' (ω i)) : walkProd P T ω = walkProd P' T' ω := by
  unfold walkProd
  rw [(h 0).1]
  congr 2
  exact List.ofFn_inj.2 (funext fun k ↦ (h k.succ).2)


section Part

variable {α M : Type*} [AddCommMonoid M]

/-- **The polymer part** `∑_{supp ω = Z} G ω` of a family indexed by walks: its terms supported
on the set of cubes `Z` (FBM1's `S_y(X, A) = ∑_{X_ω = X} S_{y,ω}(A)`). -/
noncomputable def polymerPart [TopologicalSpace M] [DecidableEq κ] (supp : α → Finset κ)
    (G : α → M) (Z : Finset κ) : M :=
  ∑' ω, if supp ω = Z then G ω else 0

/-- **A polymer part only reads the terms supported on its cubes.** -/
theorem polymerPart_congr [TopologicalSpace M] [DecidableEq κ] {supp : α → Finset κ}
    {G G' : α → M} {Z : Finset κ} (h : ∀ ω, supp ω = Z → G ω = G' ω) :
    polymerPart supp G Z = polymerPart supp G' Z := by
  unfold polymerPart
  refine tsum_congr fun ω ↦ ?_
  split_ifs with hω
  · exact h ω hω
  · rfl

/-- **The weakened sum** `S(s) = ∑_Z s^Z S(Z)`, `s^Z = ∏_{c ∈ Z} s c`, of a family `S` of polymer
parts: FBM1's weakened families `S_y(s, A) = ∑_ω s_ω S_{y,ω}(A)`, `s_ω = ∏_{□ ⊂ X_ω} s_□`
(`Parametrix.weakenedSum_polymerPart`). -/
def weakenedSum [Fintype κ] {𝕜 : Type*} [CommMonoid 𝕜] [SMul 𝕜 M] (S : Finset κ → M)
    (s : κ → 𝕜) : M :=
  ∑ Z, (∏ c ∈ Z, s c) • S Z

variable [Fintype κ] {𝕜 : Type*} [CommMonoid 𝕜]

/-- **At `s = 1` the weakened sum is the sum of the polymer parts.** -/
@[simp]
theorem weakenedSum_one [MulAction 𝕜 M] (S : Finset κ → M) :
    weakenedSum S (1 : κ → 𝕜) = ∑ Z, S Z := by
  simp [weakenedSum]

theorem weakenedSum_add [DistribMulAction 𝕜 M] (S S' : Finset κ → M) (s : κ → 𝕜) :
    weakenedSum (fun Z ↦ S Z + S' Z) s = weakenedSum S s + weakenedSum S' s := by
  simp only [weakenedSum, smul_add, sum_add_distrib]

theorem weakenedSum_smul {𝕜' : Type*} [Monoid 𝕜'] [DistribMulAction 𝕜' M] [SMul 𝕜 M]
    [SMulCommClass 𝕜 𝕜' M] (c : 𝕜') (S : Finset κ → M) (s : κ → 𝕜) :
    weakenedSum (fun Z ↦ c • S Z) s = c • weakenedSum S s := by
  simp only [weakenedSum, smul_comm _ c, Finset.smul_sum]

/-- **The weakened sum of the polymer parts weights each term by its support**:
`∑_Z s^Z ∑_{supp ω = Z} G ω = ∑_ω s^{supp ω} G ω`. -/
theorem weakenedSum_polymerPart [TopologicalSpace M] [DecidableEq κ] [T2Space M] [ContinuousAdd M]
    [DistribMulAction 𝕜 M] [ContinuousConstSMul 𝕜 M] {supp : α → Finset κ} {G : α → M}
    (h : ∀ Z, Summable fun ω ↦ if supp ω = Z then G ω else 0) (s : κ → 𝕜) :
    weakenedSum (polymerPart supp G) s = ∑' ω, (∏ c ∈ supp ω, s c) • G ω := by
  have h' : ∀ Z ∈ (univ : Finset (Finset κ)), Summable fun ω ↦
      (∏ c ∈ Z, s c) • (if supp ω = Z then G ω else 0) := fun Z _ ↦ (h Z).const_smul _
  rw [weakenedSum]
  simp_rw [polymerPart]
  rw [show ∑ Z, (∏ c ∈ Z, s c) • ∑' ω, (if supp ω = Z then G ω else 0) =
      ∑ Z, ∑' ω, (∏ c ∈ Z, s c) • (if supp ω = Z then G ω else 0) from
    sum_congr rfl fun Z _ ↦ ((h Z).tsum_const_smul _).symm, ← Summable.tsum_finsetSum h']
  refine tsum_congr fun ω ↦ ?_
  simp only [smul_ite, smul_zero]
  rw [sum_ite_eq univ (supp ω), ite_eq_left (mem_univ _)]

end Part

end Parametrix

namespace Matrix

variable {ι κ m n X Y R 𝕜 : Type*}

/-- The rows of a product with a list of factors on the right: a nonzero column `b` of
`A * (M₁ ⋯ Mₖ)` is a nonzero column of `A` or of some `Mᵢ`. -/
theorem exists_mem_cons_apply_ne_zero_of_mul_prod_apply_ne_zero [Fintype X] [Semiring R]
    {A : Matrix Y X R} {l : List (Matrix X X R)} [DecidableEq X] {c : Y} {b : X}
    (h : (A * l.prod) c b ≠ 0) :
    (∃ d, A d b ≠ 0) ∨ ∃ M ∈ l, ∃ d, M d b ≠ 0 := by
  induction l generalizing A with
  | nil =>
    rw [List.prod_nil, Matrix.mul_one] at h
    exact Or.inl ⟨c, h⟩
  | cons M l ih =>
    rw [List.prod_cons, ← Matrix.mul_assoc] at h
    rcases ih h with ⟨d, hd⟩ | ⟨M', hM', d, hd⟩
    · rw [Matrix.mul_apply] at hd
      obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero hd
      exact Or.inr ⟨M, List.mem_cons_self, e, right_ne_zero_of_mul he⟩
    · exact Or.inr ⟨M', List.mem_cons_of_mem _ hM', d, hd⟩

/-- **A multiple has weighted row norm at most `‖c‖` times.** -/
theorem weightedRowNorm_smul_le [Fintype m] [Fintype n] [NormedField 𝕜]
    [SeminormedAddCommGroup R] [NormedSpace 𝕜 R] (w : m → n → ℝ≥0) (c : 𝕜) (A : Matrix m n R) :
    weightedRowNorm w (c • A) ≤ ‖c‖₊ * weightedRowNorm w A :=
  weightedRowNorm_le_iff.2 fun i ↦ by
    calc ∑ j, w i j * ‖(c • A) i j‖₊ = ‖c‖₊ * ∑ j, w i j * ‖A i j‖₊ := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ ↦ by rw [Matrix.smul_apply, nnNorm_smul]; ring
      _ ≤ ‖c‖₊ * weightedRowNorm w A :=
          mul_le_mul_of_nonneg_left (sum_le_weightedRowNorm i) zero_le

section Part

variable [Fintype X] [Fintype Y] [DecidableEq κ] [NormedAddCommGroup R] [NormedSpace ℝ R]
  [CompleteSpace R] {γ : ℕ → Type*} [∀ k, Fintype (γ k)] {w : Y → X → ℝ≥0} {C q : ℝ≥0}
  {G : (k : ℕ) × γ k → Matrix Y X R}

omit [Fintype X] [Fintype Y] [NormedSpace ℝ R] [CompleteSpace R] in
/-- A nonzero entry of a polymer part is a nonzero entry of one of its terms. -/
theorem exists_apply_ne_zero_of_polymerPart_apply_ne_zero {α : Type*} {supp : α → Finset κ}
    {G : α → Matrix Y X R} {Z : Finset κ} {a : Y} {b : X} (h : polymerPart supp G Z a b ≠ 0) :
    ∃ ω, supp ω = Z ∧ G ω a b ≠ 0 := by
  by_contra hall
  push Not at hall
  refine h ?_
  unfold polymerPart
  by_cases hs : Summable fun ω ↦ if supp ω = Z then G ω else 0
  · rw [← (Pi.hasSum.1 (Pi.hasSum.1 hs.hasSum a) b).tsum_eq]
    refine (tsum_congr fun ω ↦ ?_).trans tsum_zero
    split_ifs with hω
    · exact hall ω hω
    · rfl
  · rw [tsum_eq_zero_of_not_summable hs]
    rfl

/-- **The terms of a family with geometric shells are summable**: if the majorant of the `k`-th
shell has weighted row norm at most `C qᵏ` with `q < 1`. -/
theorem summable_of_shell (hw0 : ∀ y x, w y x ≠ 0)
    (hG : ∀ k, weightedRowNorm w (∑ c, (G ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k) (hq : q < 1) :
    Summable G := by
  have h := (summable_and_weightedRowNorm_tsum_smul_le_of_shell (𝕜 := ℝ) hw0 hG (a := 1)
    (ρ := 1) (σ := fun _ ↦ 1) (fun _ ↦ by simp) (by rwa [one_mul])).1
  simpa using h

theorem summable_polymerPart (hw0 : ∀ y x, w y x ≠ 0)
    (hG : ∀ k, weightedRowNorm w (∑ c, (G ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k) (hq : q < 1)
    (supp : (k : ℕ) × γ k → Finset κ) (Z : Finset κ) :
    Summable fun ω ↦ if supp ω = Z then G ω else 0 :=
  (summable_of_shell hw0 hG hq).summable_of_eq_zero_or_self fun ω ↦ by split_ifs <;> simp

/-- **The polymer parts add up to the sum** (FBM1 (polymer-propagator-sum)):
`∑_Z ∑_{supp ω = Z} G ω = ∑_ω G ω`. -/
theorem sum_polymerPart [Fintype κ] (hw0 : ∀ y x, w y x ≠ 0)
    (hG : ∀ k, weightedRowNorm w (∑ c, (G ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k) (hq : q < 1)
    (supp : (k : ℕ) × γ k → Finset κ) : ∑ Z, polymerPart supp G Z = ∑' ω, G ω := by
  rw [← weakenedSum_one (𝕜 := ℝ), weakenedSum_polymerPart (summable_polymerPart hw0 hG hq supp)]
  simp

/-- **Polymer decay of the polymer parts** (FBM1 (polymer-propagator-bound)): if every term of
the `k`-th shell is supported on at most `K (k + 1)` cubes and `p ≥ 1` with `p^K q < 1`, then
`‖∑_{supp ω = Z} G ω‖_w ≤ p^K C / ((1 - p^K q) p^{#Z})`: the indicator of `supp ω = Z` is at
most `p^{-#Z} p^{K (k + 1)}`. -/
theorem weightedRowNorm_polymerPart_le (hw0 : ∀ y x, w y x ≠ 0)
    (hG : ∀ k, weightedRowNorm w (∑ c, (G ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k)
    {supp : (k : ℕ) × γ k → Finset κ} {K : ℕ} (hsupp : ∀ ω, #(supp ω) ≤ K * (ω.1 + 1))
    {p : ℝ≥0} (hp : 1 ≤ p) (hpq : p ^ K * q < 1) (Z : Finset κ) :
    weightedRowNorm w (polymerPart supp G Z) ≤ p ^ K * (C / (1 - p ^ K * q)) / p ^ #Z := by
  have hp0 : (0 : ℝ≥0) < p := zero_lt_one.trans_le hp
  have hσ : ∀ ω : (k : ℕ) × γ k, ‖(if supp ω = Z then (1 : ℝ) else 0)‖₊ ≤
      p ^ K / p ^ #Z * (p ^ K) ^ ω.1 := fun ω ↦ by
    split_ifs with h
    · rw [nnNorm_one, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp0 _), one_mul, ← pow_mul,
        ← pow_add]
      exact pow_le_pow_right₀ hp (by rw [← h]; nlinarith [hsupp ω])
    · simp
  obtain ⟨-, hN⟩ := summable_and_weightedRowNorm_tsum_smul_le_of_shell hw0 hG hσ hpq
  have e : ∑' ω, (if supp ω = Z then (1 : ℝ) else 0) • G ω = polymerPart supp G Z := by
    unfold polymerPart
    exact tsum_congr fun ω ↦ by split_ifs <;> simp
  rw [e] at hN
  refine hN.trans (le_of_eq ?_)
  simp only [div_eq_mul_inv]
  ring

/-- **The weakened sum of the polymer parts** (FBM1 (weakened-propagator-bound)): if every term of
the `k`-th shell is supported on at most `K (k + 1)` cubes and the parameters satisfy
`‖s c‖ ≤ r` with `r ≥ 1` and `r^K q < 1`, then `‖∑_Z s^Z S(Z)‖_w ≤ r^K C / (1 - r^K q)`:
`|s^{supp ω}| ≤ r^K (r^K)ᵏ` on the `k`-th shell. -/
theorem weightedRowNorm_weakenedSum_polymerPart_le [Fintype κ] {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 R] (hw0 : ∀ y x, w y x ≠ 0)
    (hG : ∀ k, weightedRowNorm w (∑ c, (G ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k)
    {supp : (k : ℕ) × γ k → Finset κ} {K : ℕ} (hsupp : ∀ ω, #(supp ω) ≤ K * (ω.1 + 1))
    {r : ℝ≥0} (hr : 1 ≤ r) (hrq : r ^ K * q < 1) {s : κ → 𝕜} (hs : ∀ c, ‖s c‖₊ ≤ r) :
    weightedRowNorm w (weakenedSum (polymerPart supp G) s) ≤ r ^ K * C / (1 - r ^ K * q) := by
  have hq : q < 1 := (le_mul_of_one_le_left zero_le (one_le_pow₀ hr)).trans_lt hrq
  rw [weakenedSum_polymerPart (summable_polymerPart hw0 hG hq supp)]
  refine (summable_and_weightedRowNorm_tsum_smul_le_of_shell hw0 hG (fun ω ↦ ?_) hrq).2
  rw [nnNorm_prod]
  calc ∏ c ∈ supp ω, ‖s c‖₊ ≤ ∏ _c ∈ supp ω, r := prod_le_prod fun c _ ↦ hs c
    _ = r ^ #(supp ω) := prod_const r
    _ ≤ r ^ (K * (ω.1 + 1)) := pow_le_pow_right₀ hr (hsupp ω)
    _ = r ^ K * (r ^ K) ^ ω.1 := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring

end Part

section Kernel

variable [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq κ] [NormedRing R]
  [NormedSpace ℝ R] [CompleteSpace R] {w : X → X → ℝ≥0} {w' : Y → X → ℝ≥0} {C q : ℝ≥0}

/-- **The polymer kernel** `S(Z) = ∑_{supp ω = Z} D G_ω` of a walk expansion: the walks whose
support is the set of cubes `Z`. -/
noncomputable def polymerKernel (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (D : Matrix Y X R) (P T : ι → Matrix X X R) (Z : Finset κ) : Matrix Y X R :=
  polymerPart supp (fun ω ↦ D * walkProd P T ω.2) Z

omit [NormedSpace ℝ R] [CompleteSpace R] in
/-- The shells of a left factor of a walk expansion are geometric. -/
theorem weightedRowNorm_sum_map_norm_mul_walkProd_le_mul_pow
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (k : ℕ) :
    weightedRowNorm w' (∑ c : Fin (k + 1) → ι, (D * walkProd P T c).map (‖·‖)) ≤ C * q ^ k :=
  (weightedRowNorm_sum_map_norm_mul_walkProd_le hw' D P T k).trans
    (mul_le_mul' hD (pow_le_pow_left₀ zero_le hT k))

/-- The series of a polymer kernel converges absolutely. -/
theorem summable_polymerKernel (hw0' : ∀ y x, w' y x ≠ 0) (hw' : ∀ y x z, w' y z ≤ w' y x * w x z)
    (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) (Z : Finset κ) :
    Summable fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦
      if supp ω = Z then D * walkProd P T ω.2 else 0 :=
  summable_polymerPart (γ := fun k ↦ Fin (k + 1) → ι)
    (G := fun ω ↦ D * walkProd P T ω.2) hw0'
    (weightedRowNorm_sum_map_norm_mul_walkProd_le_mul_pow hw' D P T hD hT) hq supp Z

/-- **The polymer kernels add up to the walk expansion** (FBM1 (polymer-propagator-sum)):
`∑_Z S(Z) = ∑_ω D G_ω`. -/
theorem sum_polymerKernel [Fintype κ] (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z)
    (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) :
    ∑ Z, polymerKernel supp D P T Z =
      ∑' ω : (k : ℕ) × (Fin (k + 1) → ι), D * walkProd P T ω.2 :=
  sum_polymerPart (γ := fun k ↦ Fin (k + 1) → ι)
    (G := fun ω ↦ D * walkProd P T ω.2) hw0'
    (weightedRowNorm_sum_map_norm_mul_walkProd_le_mul_pow hw' D P T hD hT) hq supp

/-- **Polymer decay of the polymer kernels** (FBM1 (polymer-propagator-bound)): if every walk of
length `k` is supported on at most `K (k + 1)` cubes and `p ≥ 1` with `p^K q < 1`, then
`‖S(Z)‖_{w'} ≤ p^K C / ((1 - p^K q) p^{#Z})`. -/
theorem weightedRowNorm_polymerKernel_le (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z) {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ}
    {K : ℕ} (hsupp : ∀ ω, #(supp ω) ≤ K * (ω.1 + 1)) (D : Matrix Y X R)
    (P T : ι → Matrix X X R) (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) {p : ℝ≥0} (hp : 1 ≤ p)
    (hpq : p ^ K * q < 1) (Z : Finset κ) :
    weightedRowNorm w' (polymerKernel supp D P T Z) ≤
      p ^ K * (C / (1 - p ^ K * q)) / p ^ #Z :=
  weightedRowNorm_polymerPart_le (γ := fun k ↦ Fin (k + 1) → ι)
    (G := fun ω ↦ D * walkProd P T ω.2) hw0'
    (weightedRowNorm_sum_map_norm_mul_walkProd_le_mul_pow hw' D P T hD hT) hsupp hp hpq Z

/-- **The weakened polymer kernels** (FBM1 (weakened-propagator-bound)): if every walk of length
`k` is supported on at most `K (k + 1)` cubes, `‖s c‖ ≤ r` with `r ≥ 1` and `r^K q < 1`, then
`‖∑_Z s^Z S(Z)‖_{w'} ≤ r^K C / (1 - r^K q)`. -/
theorem weightedRowNorm_weakenedSum_polymerKernel_le [Fintype κ] {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 R] (hw0' : ∀ y x, w' y x ≠ 0) (hw' : ∀ y x z, w' y z ≤ w' y x * w x z)
    {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ} {K : ℕ}
    (hsupp : ∀ ω, #(supp ω) ≤ K * (ω.1 + 1)) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * q < 1) {s : κ → 𝕜} (hs : ∀ c, ‖s c‖₊ ≤ r) :
    weightedRowNorm w' (weakenedSum (polymerKernel supp D P T) s) ≤
      r ^ K * C / (1 - r ^ K * q) :=
  weightedRowNorm_weakenedSum_polymerPart_le (γ := fun k ↦ Fin (k + 1) → ι)
    (G := fun ω ↦ D * walkProd P T ω.2) hw0'
    (weightedRowNorm_sum_map_norm_mul_walkProd_le_mul_pow hw' D P T hD hT) hsupp hr hrq hs

/-- **A left factor passes into the polymer kernels**: `D' S(Z) = ∑_{supp ω = Z} D' D G_ω`. -/
theorem mul_polymerKernel (hw0' : ∀ y x, w' y x ≠ 0) (hw' : ∀ y x z, w' y z ≤ w' y x * w x z)
    (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) {Y' : Type*}
    (D' : Matrix Y' Y R) (Z : Finset κ) :
    D' * polymerKernel supp D P T Z = polymerKernel supp (D' * D) P T Z := by
  rw [polymerKernel, polymerKernel, polymerPart, polymerPart,
    ← (hasSum_mul_left_of_hasSum D'
      (summable_polymerKernel hw0' hw' supp D P T hD hT hq Z).hasSum).tsum_eq]
  refine tsum_congr fun ω ↦ ?_
  split_ifs
  · rw [Matrix.mul_assoc]
  · rw [Matrix.mul_zero]

omit [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ] [NormedSpace ℝ R]
  [CompleteSpace R] in
/-- **A left factor passes into the weakened sums**: `D' ∑_Z s^Z S(Z) = ∑_Z s^Z D' S(Z)`. -/
theorem mul_weakenedSum [Fintype κ] {𝕜 : Type*} [CommMonoid 𝕜] [DistribMulAction 𝕜 R]
    [SMulCommClass 𝕜 R R] {Y' : Type*} (D' : Matrix Y' Y R) (S : Finset κ → Matrix Y X R)
    (s : κ → 𝕜) : D' * weakenedSum S s = weakenedSum (fun Z ↦ D' * S Z) s := by
  simp only [weakenedSum, Matrix.mul_sum, Matrix.mul_smul]

omit [Fintype ι] [Fintype Y] [NormedSpace ℝ R] [CompleteSpace R] in
/-- **The polymer kernel only reads the factors of the cubes it contains**: if every step of a
walk weakens cubes of its support, `X' (ω i) ⊆ supp ω`, then `S(Z)` is unchanged by changing
`P k`, `T k` for the corners `k` with `X' k ⊄ Z`. -/
theorem polymerKernel_congr {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ}
    {X' : ι → Finset κ} (hX' : ∀ ω i, X' (ω.2 i) ⊆ supp ω) (D : Matrix Y X R)
    {P T P' T' : ι → Matrix X X R} {Z : Finset κ}
    (h : ∀ i, X' i ⊆ Z → P i = P' i ∧ T i = T' i) :
    polymerKernel supp D P T Z = polymerKernel supp D P' T' Z :=
  polymerPart_congr fun ω hω ↦ by rw [walkProd_congr fun i ↦ h _ (hω ▸ hX' ω i)]

omit [Fintype ι] [Fintype Y] [NormedSpace ℝ R] [CompleteSpace R] in
/-- A nonzero entry of a polymer kernel is a nonzero entry of one of its walk terms. -/
theorem exists_apply_ne_zero_of_polymerKernel_apply_ne_zero
    {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ} {D : Matrix Y X R}
    {P T : ι → Matrix X X R} {Z : Finset κ} {a : Y} {b : X}
    (h : polymerKernel supp D P T Z a b ≠ 0) :
    ∃ ω : (k : ℕ) × (Fin (k + 1) → ι), supp ω = Z ∧ (D * walkProd P T ω.2) a b ≠ 0 :=
  exists_apply_ne_zero_of_polymerPart_apply_ne_zero h

end Kernel

end Matrix
