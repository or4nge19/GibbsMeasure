/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix

/-!
# The distance relative to a walk

For a walk `ω = (ω₀, …, ωₙ)` of indices, sets `S i` and a function `ρ`, the distance relative to
the walk `walkDist ρ S ω x y` is the infimum over the chains `z₁ ∈ S ω₁, …, zₙ ∈ S ωₙ` of
`ρ(x, z₁) + ρ(z₁, z₂) + ⋯ + ρ(zₙ, y)`. If the rows of the defects `T i` of a parametrix expansion
lie in `S i`, every walk term `P ω₀ T ω₁ ⋯ T ωₙ` decays in the distance relative to its walk at the
rate of the decay of the single factors, each walk bounded by itself (Bałaban's random walk
expansions of propagators).

* `Parametrix.walkDist`: the distance relative to a walk;
* `Parametrix.walkDist_le_sum`, `Parametrix.walkDist_cons_le`, `Parametrix.walkDist_zero`: it is
  at most the length of every admissible chain, it splits at the first step, and a walk of one
  index gives `ρ`;
* `Parametrix.le_walkDist`: for `ρ` with the triangle inequality and nonempty sets it is at least
  `ρ`;
* `Parametrix.walkDist_le_walkDist_add`: moving the chain points by a map into other sets that
  moves points by at most `c₀` costs at most `2 n c₀`;
* `Matrix.weightedRowNorm_mul_le_of_apply_ne_zero`: the weighted row norm is submultiplicative for
  weights compatible on the support of the factors; `Matrix.weightedRowNorm_le_mul_of_le_mul`: a
  weight at most `K` times another gives at most `K` times the norm;
* `Matrix.lie_diagonal_mul_apply_eq_zero`: the rows of `⁅diag d, A⁆ B` vanish off the support of
  `d` and its `A`-neighbours;
* `Matrix.weightedRowNorm_walkProd_le_walkDist`: **the walk bound**: if the rows of `T i` lie in
  `S i`, `‖P i‖ ≤ c` in `w₀ e^{t ρ}` and `‖T i‖ ≤ ε` in `w e^{t ρ}` for compatible
  submultiplicative `w₀`, `w` and `t ≥ 0`, then `‖P ω₀ T ω₁ ⋯ T ωₙ‖ ≤ c εⁿ` in
  `w₀ e^{t d(ω, ·, ·)}`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Parametrix

variable {ι Y : Type*}

/-- **The distance relative to a walk**: for a walk `ω = (ω₀, …, ωₙ)` of indices, sets `S i` and a
function `ρ`, the infimum over the chains `z = (z₁, …, zₙ)` with `zₖ ∈ S ωₖ` of
`ρ(x, z₁) + ρ(z₁, z₂) + ⋯ + ρ(zₙ, y)`, the chain `x, z₁, …, zₙ, y` written
`Fin.cons x (Fin.snoc z y)`. For a walk of one index it is `ρ(x, y)` (`walkDist_zero`); for `ρ`
with the triangle inequality and nonempty sets it is at least `ρ(x, y)` (`le_walkDist`). The value
is `0` in two junk cases: some set is empty (the infimum is over no chain), or the chain lengths
are not bounded below (`Real.iInf_of_not_bddBelow`); `ρ ≥ 0`, or the triangle inequality (every
chain length is at least `ρ(x, y)`, `le_sum_cons_snoc`), excludes the second. -/
noncomputable def walkDist (ρ : Y → Y → ℝ) (S : ι → Set Y) {n : ℕ} (ω : Fin (n + 1) → ι)
    (x y : Y) : ℝ :=
  ⨅ z : {z : Fin n → Y // ∀ k, z k ∈ S (ω k.succ)},
    ∑ k : Fin (n + 1), ρ ((Fin.cons x (Fin.snoc z.1 y : Fin (n + 1) → Y) : Fin (n + 2) → Y)
      k.castSucc) ((Fin.cons x (Fin.snoc z.1 y : Fin (n + 1) → Y) : Fin (n + 2) → Y) k.succ)

/-- The length of the chain `x, y` with no intermediate point is `ρ(x, y)`. -/
theorem sum_cons_snoc_zero (ρ : Y → Y → ℝ) (x y : Y) (z : Fin 0 → Y) :
    ∑ k : Fin 1, ρ ((Fin.cons x (Fin.snoc z y : Fin 1 → Y) : Fin 2 → Y) k.castSucc)
      ((Fin.cons x (Fin.snoc z y : Fin 1 → Y) : Fin 2 → Y) k.succ) = ρ x y := by
  simp [Fin.snoc]

/-- **The length of a chain splits at its first step**: the chain `x, z, c₁, …, cₙ, y` has length
`ρ(x, z)` plus the length of `z, c₁, …, cₙ, y`. -/
theorem sum_cons_snoc_cons (ρ : Y → Y → ℝ) {n : ℕ} (x z y : Y) (c : Fin n → Y) :
    ∑ k : Fin (n + 2), ρ ((Fin.cons x (Fin.snoc (Fin.cons z c : Fin (n + 1) → Y) y :
        Fin (n + 2) → Y) : Fin (n + 3) → Y) k.castSucc)
      ((Fin.cons x (Fin.snoc (Fin.cons z c : Fin (n + 1) → Y) y : Fin (n + 2) → Y) :
        Fin (n + 3) → Y) k.succ) =
      ρ x z + ∑ k : Fin (n + 1), ρ ((Fin.cons z (Fin.snoc c y : Fin (n + 1) → Y) :
        Fin (n + 2) → Y) k.castSucc) ((Fin.cons z (Fin.snoc c y : Fin (n + 1) → Y) :
        Fin (n + 2) → Y) k.succ) := by
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
    ← Fin.succ_castSucc, Fin.cons_succ]

/-- **The distance relative to a walk is at most the length of every admissible chain**, for
`ρ ≥ 0`. -/
theorem walkDist_le_sum {ρ : Y → Y → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) (S : ι → Set Y) {n : ℕ}
    (ω : Fin (n + 1) → ι) (x y : Y) {z : Fin n → Y} (hz : ∀ k, z k ∈ S (ω k.succ)) :
    walkDist ρ S ω x y ≤ ∑ k : Fin (n + 1), ρ ((Fin.cons x (Fin.snoc z y : Fin (n + 1) → Y) :
      Fin (n + 2) → Y) k.castSucc) ((Fin.cons x (Fin.snoc z y : Fin (n + 1) → Y) :
      Fin (n + 2) → Y) k.succ) :=
  ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact sum_nonneg fun _ _ ↦ hρ _ _⟩
    (⟨z, hz⟩ : {z : Fin n → Y // ∀ k, z k ∈ S (ω k.succ)})

/-- **The distance relative to a walk of one index** is `ρ(x, y)`. -/
theorem walkDist_zero (ρ : Y → Y → ℝ) (S : ι → Set Y) (ω : Fin 1 → ι) (x y : Y) :
    walkDist ρ S ω x y = ρ x y := by
  have : Unique {z : Fin 0 → Y // ∀ k, z k ∈ S (ω k.succ)} :=
    ⟨⟨⟨Fin.elim0, fun k ↦ k.elim0⟩⟩, fun z ↦ Subtype.ext (funext fun k ↦ k.elim0)⟩
  rw [walkDist, ciInf_unique]
  exact sum_cons_snoc_zero ρ x y _

/-- **The distance relative to a walk splits at its first step**: for `ρ ≥ 0` and `z ∈ S ω₀`,
`d((i, ω), x, y) ≤ ρ(x, z) + d(ω, z, y)`. -/
theorem walkDist_cons_le {ρ : Y → Y → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) (S : ι → Set Y) {n : ℕ}
    (i : ι) (ω : Fin (n + 1) → ι) (x : Y) {z : Y} (hz : z ∈ S (ω 0)) (y : Y) :
    walkDist ρ S (Fin.cons i ω : Fin (n + 2) → ι) x y ≤ ρ x z + walkDist ρ S ω z y := by
  rcases isEmpty_or_nonempty {c : Fin n → Y // ∀ k, c k ∈ S (ω k.succ)} with hE | hN
  · have hE' : IsEmpty {c : Fin (n + 1) → Y //
        ∀ k, c k ∈ S ((Fin.cons i ω : Fin (n + 2) → ι) k.succ)} :=
      ⟨fun c ↦ hE.false ⟨Fin.tail c.1, fun k ↦ by simpa [Fin.tail] using c.2 k.succ⟩⟩
    rw [walkDist, walkDist, Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, add_zero]
    exact hρ x z
  · rw [← sub_le_iff_le_add']
    refine le_ciInf fun c ↦ ?_
    rw [sub_le_iff_le_add']
    refine (walkDist_le_sum hρ S _ x y (z := Fin.cons z c.1) fun k ↦ ?_).trans_eq
      (sum_cons_snoc_cons ρ x z y c.1)
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simpa using hz
    · simpa using c.2 k

/-- **The chain inequality**: for `ρ` with the triangle inequality, `ρ(x, y)` is at most the length
of every chain from `x` to `y`. -/
theorem le_sum_cons_snoc {ρ : Y → Y → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) :
    ∀ {n : ℕ} (x y : Y) (z : Fin n → Y), ρ x y ≤ ∑ k : Fin (n + 1),
      ρ ((Fin.cons x (Fin.snoc z y : Fin (n + 1) → Y) : Fin (n + 2) → Y) k.castSucc)
        ((Fin.cons x (Fin.snoc z y : Fin (n + 1) → Y) : Fin (n + 2) → Y) k.succ)
  | 0, x, y, z => (sum_cons_snoc_zero ρ x y z).ge
  | n + 1, x, y, z => by
    rw [← Fin.cons_self_tail z, sum_cons_snoc_cons]
    linarith [hρ x (z 0) y, le_sum_cons_snoc hρ (z 0) y (Fin.tail z)]

/-- **The distance relative to a walk is at least `ρ`**: for `ρ` with the triangle inequality and
nonempty sets `S ωₖ`, `ρ(x, y) ≤ d(ω, x, y)`. -/
theorem le_walkDist {ρ : Y → Y → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) (S : ι → Set Y)
    {n : ℕ} (ω : Fin (n + 1) → ι) (hS : ∀ k : Fin n, (S (ω k.succ)).Nonempty) (x y : Y) :
    ρ x y ≤ walkDist ρ S ω x y := by
  have : Nonempty {z : Fin n → Y // ∀ k, z k ∈ S (ω k.succ)} :=
    ⟨⟨fun k ↦ (hS k).some, fun k ↦ (hS k).some_mem⟩⟩
  exact le_ciInf fun z ↦ le_sum_cons_snoc hρ x y z.1

end Parametrix

namespace Matrix

open Parametrix

variable {ι X Y R : Type*}

/-- **The weighted row norm is submultiplicative for weights compatible on the support**: it
suffices that `w₁ i k ≤ w₂ i j * w₃ j k` where `A i j ≠ 0` and `B j k ≠ 0`
(`weightedRowNorm_mul_le` asks it everywhere). -/
theorem weightedRowNorm_mul_le_of_apply_ne_zero {l m n : Type*} [Fintype l] [Fintype m]
    [Fintype n] [NonUnitalSeminormedRing R] {w₁ : l → n → ℝ≥0} {w₂ : l → m → ℝ≥0}
    {w₃ : m → n → ℝ≥0} {A : Matrix l m R} {B : Matrix m n R}
    (hw : ∀ i j k, A i j ≠ 0 → B j k ≠ 0 → w₁ i k ≤ w₂ i j * w₃ j k) :
    weightedRowNorm w₁ (A * B) ≤ weightedRowNorm w₂ A * weightedRowNorm w₃ B := by
  refine weightedRowNorm_le_iff.2 fun i ↦ ?_
  calc ∑ k, w₁ i k * ‖(A * B) i k‖₊
      ≤ ∑ k, ∑ j, w₂ i j * ‖A i j‖₊ * (w₃ j k * ‖B j k‖₊) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Matrix.mul_apply]
        calc w₁ i k * ‖∑ j, A i j * B j k‖₊ ≤ w₁ i k * ∑ j, ‖A i j‖₊ * ‖B j k‖₊ :=
              mul_le_mul_right (nnNorm_sum_le_of_le _ fun j _ ↦ nnNorm_mul_le _ _) _
          _ = ∑ j, w₁ i k * (‖A i j‖₊ * ‖B j k‖₊) := Finset.mul_sum _ _ _
          _ ≤ ∑ j, w₂ i j * ‖A i j‖₊ * (w₃ j k * ‖B j k‖₊) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hA : A i j = 0
              · simp [hA]
              by_cases hB : B j k = 0
              · simp [hB]
              calc w₁ i k * (‖A i j‖₊ * ‖B j k‖₊)
                  ≤ w₂ i j * w₃ j k * (‖A i j‖₊ * ‖B j k‖₊) :=
                    mul_le_mul_left (hw i j k hA hB) _
                _ = _ := by ring
    _ = ∑ j, w₂ i j * ‖A i j‖₊ * ∑ k, w₃ j k * ‖B j k‖₊ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, w₂ i j * ‖A i j‖₊ * weightedRowNorm w₃ B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_right (sum_le_weightedRowNorm j) _
    _ = (∑ j, w₂ i j * ‖A i j‖₊) * weightedRowNorm w₃ B := (Finset.sum_mul _ _ _).symm
    _ ≤ weightedRowNorm w₂ A * weightedRowNorm w₃ B :=
        mul_le_mul_left (sum_le_weightedRowNorm i) _

/-- **The rows of `⁅diag d, A⁆ B` vanish off the support of `d` and its `A`-neighbours**: if
`d z = 0` and `A z u = 0` wherever `d u ≠ 0`, the row `z` of `⁅diag d, A⁆ B` is zero. -/
theorem lie_diagonal_mul_apply_eq_zero [Fintype X] [DecidableEq X] [NormedRing R] {d : X → R}
    {A : Matrix X X R} {z : X} (hz : d z = 0) (hA : ∀ u, d u ≠ 0 → A z u = 0)
    (B : Matrix X X R) (y : X) : (⁅diagonal d, A⁆ * B) z y = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun u _ ↦ ?_
  rw [lie_diagonal_apply, hz, zero_mul, zero_sub]
  by_cases hu : d u = 0
  · rw [hu, mul_zero, neg_zero, zero_mul]
  · rw [hA u hu, zero_mul, neg_zero, zero_mul]

/-- **Each walk term decays in the distance relative to its walk.** Let the rows of the defects
`T i` lie in the sets `S i`, read through a map `π : X → Y` (`T i z y ≠ 0 → π z ∈ S i`), let
`ρ ≥ 0` on `Y` and `t ≥ 0`, and let `w` be submultiplicative and `w₀` compatible with it
(`w₀ x z ≤ w₀ x y * w y z`). If `‖T i‖ ≤ ε` in the weight `w e^{t ρ}` and `‖P i‖ ≤ c` in
`w₀ e^{t ρ}`, then for every walk `ω` of length `n` the term `P ω₀ T ω₁ ⋯ T ωₙ` has weighted row
norm at most `c εⁿ` in the weight `w₀(x, y) e^{t d(ω, π x, π y)}`, `d` the distance relative to the
walk (`Parametrix.walkDist`): the sums over the intermediate points are the row sums of the
factors, and an intermediate point `z` of a nonzero term lies in the set of the next index, where
`d((i, ω), x, y) ≤ ρ(x, z) + d(ω, z, y)` (`Parametrix.walkDist_cons_le`). -/
theorem weightedRowNorm_walkProd_le_walkDist [Fintype X] [DecidableEq X] [NormedRing R]
    (π : X → Y) {ρ : Y → Y → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {S : ι → Set Y}
    {T : ι → Matrix X X R} (hT : ∀ i z y, T i z y ≠ 0 → π z ∈ S i) {w : X → X → ℝ≥0}
    (hw : ∀ x y z, w x z ≤ w x y * w y z) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ≥0}
    (hTε : ∀ i, weightedRowNorm (fun x y ↦ w x y * expWeight t (fun a b ↦ ρ (π a) (π b)) x y)
      (T i) ≤ ε) :
    ∀ {n : ℕ} {P : ι → Matrix X X R} {w₀ : X → X → ℝ≥0},
      (∀ x y z, w₀ x z ≤ w₀ x y * w y z) → ∀ {c : ℝ≥0},
      (∀ i, weightedRowNorm (fun x y ↦ w₀ x y * expWeight t (fun a b ↦ ρ (π a) (π b)) x y)
        (P i) ≤ c) → ∀ ω : Fin (n + 1) → ι,
      weightedRowNorm (fun x y ↦ w₀ x y * expWeight t (fun a b ↦ walkDist ρ S ω (π a) (π b)) x y)
        (walkProd P T ω) ≤ c * ε ^ n
  | 0, P, w₀, _, c, hP, ω => by
    rw [walkProd_zero, pow_zero, mul_one]
    refine Eq.trans_le ?_ (hP (ω 0))
    congr 1
    funext x y
    simp only [expWeight, walkDist_zero]
  | n + 1, P, w₀, hw₀, c, hP, ω => by
    obtain ⟨i, ω', rfl⟩ : ∃ i ω', ω = (Fin.cons i ω' : Fin (n + 2) → ι) :=
      ⟨ω 0, Fin.tail ω, (Fin.cons_self_tail ω).symm⟩
    rw [walkProd_cons, pow_succ']
    refine (weightedRowNorm_mul_le_of_apply_ne_zero
      (w₂ := fun x y ↦ w₀ x y * expWeight t (fun a b ↦ ρ (π a) (π b)) x y)
      (w₃ := fun x y ↦ w x y * expWeight t (fun a b ↦ walkDist ρ S ω' (π a) (π b)) x y)
      fun x z y _ hB ↦ ?_).trans (mul_le_mul' (hP i)
        (weightedRowNorm_walkProd_le_walkDist π hρ hT hw ht hTε hw hTε ω'))
    rw [walkProd, Matrix.mul_apply] at hB
    obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero hB
    have hz : π z ∈ S (ω' 0) := hT _ _ _ (left_ne_zero_of_mul hu)
    have he : expWeight t (fun a b ↦ walkDist ρ S (Fin.cons i ω' : Fin (n + 2) → ι) (π a) (π b))
        x y ≤ expWeight t (fun a b ↦ ρ (π a) (π b)) x z *
          expWeight t (fun a b ↦ walkDist ρ S ω' (π a) (π b)) z y := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
        ← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left (walkDist_cons_le hρ S i ω' (π x) hz (π y)) ht
    calc w₀ x y * expWeight t (fun a b ↦ walkDist ρ S (Fin.cons i ω' : Fin (n + 2) → ι)
          (π a) (π b)) x y
        ≤ w₀ x z * w z y * (expWeight t (fun a b ↦ ρ (π a) (π b)) x z *
          expWeight t (fun a b ↦ walkDist ρ S ω' (π a) (π b)) z y) := mul_le_mul' (hw₀ x z y) he
      _ = _ := by ring

end Matrix

namespace Parametrix

variable {ι Y : Type*}

/-- **Changing the start of a chain** costs at most `ρ(a', a)`, by the triangle inequality on the
first step. -/
theorem sum_cons_snoc_le_add {ρ : Y → Y → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) :
    ∀ {n : ℕ} (a a' y : Y) (z : Fin n → Y),
      ∑ k : Fin (n + 1), ρ ((Fin.cons a' (Fin.snoc z y : Fin (n + 1) → Y) : Fin (n + 2) → Y)
        k.castSucc) ((Fin.cons a' (Fin.snoc z y : Fin (n + 1) → Y) : Fin (n + 2) → Y) k.succ) ≤
      ρ a' a + ∑ k : Fin (n + 1), ρ ((Fin.cons a (Fin.snoc z y : Fin (n + 1) → Y) :
        Fin (n + 2) → Y) k.castSucc) ((Fin.cons a (Fin.snoc z y : Fin (n + 1) → Y) :
        Fin (n + 2) → Y) k.succ)
  | 0, a, a', y, z => (sum_cons_snoc_zero ρ a' y z).trans_le
      ((hρ a' a y).trans_eq (congrArg (ρ a' a + ·) (sum_cons_snoc_zero ρ a y z).symm))
  | n + 1, a, a', y, z => by
    rw [← Fin.cons_self_tail z, sum_cons_snoc_cons, sum_cons_snoc_cons]
    linarith [hρ a' a (z 0)]

/-- **Moving the points of a chain by a map** `r` with `ρ(z, r z), ρ(r z, z) ≤ c₀` lengthens it by
at most `2 n c₀`. -/
theorem sum_cons_snoc_comp_le {ρ : Y → Y → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) (r : Y → Y)
    {c₀ : ℝ} (hr : ∀ z, ρ z (r z) ≤ c₀ ∧ ρ (r z) z ≤ c₀) :
    ∀ {n : ℕ} (x y : Y) (z : Fin n → Y),
      ∑ k : Fin (n + 1), ρ ((Fin.cons x (Fin.snoc (r ∘ z) y : Fin (n + 1) → Y) :
        Fin (n + 2) → Y) k.castSucc) ((Fin.cons x (Fin.snoc (r ∘ z) y : Fin (n + 1) → Y) :
        Fin (n + 2) → Y) k.succ) ≤
      ∑ k : Fin (n + 1), ρ ((Fin.cons x (Fin.snoc z y : Fin (n + 1) → Y) : Fin (n + 2) → Y)
        k.castSucc) ((Fin.cons x (Fin.snoc z y : Fin (n + 1) → Y) : Fin (n + 2) → Y) k.succ) +
        2 * n * c₀
  | 0, x, y, z => by
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact le_of_eq ((sum_cons_snoc_zero ρ x y (r ∘ z)).trans (sum_cons_snoc_zero ρ x y z).symm)
  | n + 1, x, y, z => by
    obtain ⟨z0, z', rfl⟩ : ∃ z0 z', z = (Fin.cons z0 z' : Fin (n + 1) → Y) :=
      ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
    rw [Fin.comp_cons, sum_cons_snoc_cons, sum_cons_snoc_cons]
    have h1 := sum_cons_snoc_comp_le hρ r hr (r z0) y z'
    have h2 := sum_cons_snoc_le_add hρ z0 (r z0) y z'
    have h3 := hρ x z0 (r z0)
    have e : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) * c₀ = 2 * n * c₀ + 2 * c₀ := by
      push_cast
      ring
    rw [e]
    linarith [(hr z0).1, (hr z0).2]

/-- **The distance relative to a walk under a map of the sets**: if `r` maps `S i` into `S' i` and
moves points by at most `c₀` in `ρ` (both ways), then `d_{S'}(ω, x, y) ≤ d_S(ω, x, y) + 2 n c₀`,
for `ρ ≥ 0` with the triangle inequality and nonempty sets `S ωₖ`. -/
theorem walkDist_le_walkDist_add {ρ : Y → Y → ℝ} (hρ0 : ∀ a b, 0 ≤ ρ a b)
    (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) {S S' : ι → Set Y} (r : Y → Y)
    (hrS : ∀ i z, z ∈ S i → r z ∈ S' i) {c₀ : ℝ} (hr : ∀ z, ρ z (r z) ≤ c₀ ∧ ρ (r z) z ≤ c₀)
    {n : ℕ} (ω : Fin (n + 1) → ι) (hS : ∀ k : Fin n, (S (ω k.succ)).Nonempty) (x y : Y) :
    walkDist ρ S' ω x y ≤ walkDist ρ S ω x y + 2 * n * c₀ := by
  have : Nonempty {z : Fin n → Y // ∀ k, z k ∈ S (ω k.succ)} :=
    ⟨⟨fun k ↦ (hS k).some, fun k ↦ (hS k).some_mem⟩⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun z ↦ ?_
  rw [sub_le_iff_le_add]
  exact (walkDist_le_sum hρ0 S' ω x y (z := r ∘ z.1) fun k ↦ hrS _ _ (z.2 k)).trans
    (sum_cons_snoc_comp_le hρ r hr x y z.1)

end Parametrix

namespace Matrix

/-- **A weight dominated by a multiple of another**: if `w ≤ K w'` entrywise, then
`‖A‖_w ≤ K ‖A‖_{w'}`. -/
theorem weightedRowNorm_le_mul_of_le_mul {m n R : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R] {w w' : m → n → ℝ≥0} {K : ℝ≥0} (h : ∀ i j, w i j ≤ K * w' i j)
    (A : Matrix m n R) : weightedRowNorm w A ≤ K * weightedRowNorm w' A := by
  refine weightedRowNorm_le_iff.2 fun i ↦ ?_
  calc ∑ j, w i j * ‖A i j‖₊ ≤ ∑ j, K * (w' i j * ‖A i j‖₊) :=
        Finset.sum_le_sum fun j _ ↦ (mul_le_mul' (h i j) le_rfl).trans_eq (mul_assoc _ _ _)
    _ = K * ∑ j, w' i j * ‖A i j‖₊ := (Finset.mul_sum _ _ _).symm
    _ ≤ K * weightedRowNorm w' A := mul_le_mul' le_rfl (sum_le_weightedRowNorm i)

end Matrix

/-- info:
'Parametrix.walkDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.walkDist

/-- info:
'Parametrix.sum_cons_snoc_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.sum_cons_snoc_zero

/-- info:
'Parametrix.sum_cons_snoc_cons'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.sum_cons_snoc_cons

/-- info:
'Parametrix.walkDist_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.walkDist_le_sum

/-- info:
'Parametrix.walkDist_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.walkDist_zero

/-- info:
'Parametrix.walkDist_cons_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.walkDist_cons_le

/-- info:
'Parametrix.le_sum_cons_snoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.le_sum_cons_snoc

/-- info:
'Parametrix.le_walkDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.le_walkDist

/-- info:
'Matrix.weightedRowNorm_mul_le_of_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.weightedRowNorm_mul_le_of_apply_ne_zero

/-- info:
'Matrix.lie_diagonal_mul_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.lie_diagonal_mul_apply_eq_zero

/-- info:
'Matrix.weightedRowNorm_walkProd_le_walkDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.weightedRowNorm_walkProd_le_walkDist

/-- info:
'Parametrix.sum_cons_snoc_le_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.sum_cons_snoc_le_add

/-- info:
'Parametrix.sum_cons_snoc_comp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.sum_cons_snoc_comp_le

/-- info:
'Parametrix.walkDist_le_walkDist_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Parametrix.walkDist_le_walkDist_add

/-- info:
'Matrix.weightedRowNorm_le_mul_of_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.weightedRowNorm_le_mul_of_le_mul
