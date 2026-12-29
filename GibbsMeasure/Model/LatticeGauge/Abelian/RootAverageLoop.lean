/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.AverageTransfer

/-!
# The root average (0.4) is not the line sums on a divergence-free field: a planar loop

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

It concerns the ROOT average CMP 109 (0.4) only. The constraint of CMP 102b (154) (PDF p. 302, a
double bar on the page, "by Eqs. (1.31) in [6]") and of CMP 99a (1.42) (PDF p. 83; (1.31), PDF p.
82) is at the NEW average of CMP 98 (89)–(91) (PDF p. 31), whose linear part at `U₀ = 1` is the line
sums (CMP 98 (125), PDF p. 36). It contradicts nothing in the print.

NOT SHOWN: nothing in dimension `d = 3`, at another `L`, offset or volume; nothing
about the nonlinear averages (the root average or the new average); nothing about CMP 99a (1.56)
itself; nothing against CMP 102b §F or CMP 99a Proposition 3. Their constraint is the NEW average
of CMP 98 (89)–(91) (CMP 102b (154), "by Eqs. (1.31) in [6]", and (156)–(157), PDF p. 302; CMP 99a
(1.31), (1.42), (1.56), PDF pp. 82, 83, 86; CMP 98 Proposition 4, PDF p. 38), whose linear part at
`U₀ = 1` is the line sums (CMP 98 (125), PDF p. 36) -- and the line sums vanish on the field below.

What it shows: the linear part of the carrier's ROOT average, the double-contour average (0.4) of
CMP 109 (`torusBlockAverage`, `LatticeGauge.linearAverageC`), is not the line sums on the
divergence-free fields. On the torus `(ℤ/10)²` blocked to `(ℤ/2)²` (`L = 5`), the unit plaquette
loop whose corner `(3, 2)` is the centre `(2, 2)` of the block `0` shifted by `(1, 0)` (`+1` on the
links `((3, 2), e₀)`, `((4, 2), e₁)`, `-1` on `((3, 3), e₀)`, `((3, 2), e₁)`) has divergence `0` at
every site, every coarse line average (`torusLineAverage`) `0`, the mean contour potential `1/10`
at the block `0` and `0` at the other blocks, hence the root average `1/10` on both coarse links
from the block `0` (`torusBlockAverage = torusLineAverage - ∇ contourPotential`).

* `pathSum_map_addMonoidHom`, `pathSum_eq_rec`: path sums commute with a homomorphism of the
  values; a path sum as the recursor of its word (for the kernel's evaluation).
* `eq_or_eq_of_nodup_of_forall_mem_fin_two`, `contourFamily_fin_two`, `sum_contourFamily_fin_two`:
  in two dimensions the contour family is the two axial words, and its mean is the mean of the two
  words (also when they coincide).
* `intCast_zmod_eq_natCast_toNat_emod`: an integer read in `ZMod n` through its residue.
* `unitLoop_int_divergence`, `unitLoop_int_lineSum`, `unitLoop_int_potential`: the integer
  identities of the loop, decided by the kernel.
* `unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage`: the statement.
* `re_linearAverageC_unitLoop`, `linearAverageC_unitLoop_ne_zero`: the same at the C⋆-algebra
  object `linearAverageC` of complex fields.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

/-- **Path sums commute with a homomorphism of the values**: `∑_w φ ∘ A = φ (∑_w A)`. -/
theorem pathSum_map_addMonoidHom {X ι M M' : Type*} [AddGroup X] [AddCommGroup M]
    [AddCommGroup M'] (e : ι → X) (φ : M →+ M') (A : LatticeLink X ι → M) (x : X)
    (w : List (ι × Bool)) : pathSum e (fun l ↦ φ (A l)) x w = φ (pathSum e A x w) := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathSum_cons, pathSum_cons, ih, map_add]
    split_ifs <;> simp

/-- **A path sum is the recursor of its word**: the closed form of the recursion of `pathSum`,
which the kernel evaluates on explicit words. -/
theorem pathSum_eq_rec {X ι M : Type*} [AddGroup X] [AddCommGroup M] (e : ι → X)
    (A : LatticeLink X ι → M) (x : X) (w : List (ι × Bool)) :
    pathSum e A x w = List.rec (motive := fun _ ↦ X → M) (fun _ ↦ 0)
      (fun s _ ih y ↦ (if s.2 then A ⟨y, s.1⟩ else -A ⟨y - e s.1, s.1⟩) +
        ih (stepTarget e y s)) w x := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => rw [pathSum_cons, ih]

/-- An ordering of the two directions of the plane is `[0, 1]` or `[1, 0]`. -/
theorem eq_or_eq_of_nodup_of_forall_mem_fin_two {o : List (Fin 2)} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : o = [0, 1] ∨ o = [1, 0] := by
  rcases o with _ | ⟨a, _ | ⟨b, _ | ⟨c, o⟩⟩⟩
  · simpa using ho' 0
  · have h0 := ho' 0
    have h1 := ho' 1
    simp only [List.mem_singleton] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  · fin_cases a <;> fin_cases b <;> simp_all
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at ho

/-- **The contour family of the plane** (`contourFamily`, CMP 109 p. 252): the axial words of
the two orders. -/
theorem contourFamily_fin_two (n : Fin 2 → ℤ) :
    contourFamily n = {axialWord [0, 1] n, axialWord [1, 0] n} := by
  ext w
  rw [mem_contourFamily, mem_insert, mem_singleton]
  constructor
  · rintro ⟨o, ho, ho', rfl⟩
    rcases eq_or_eq_of_nodup_of_forall_mem_fin_two ho ho' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨[0, 1], by decide, fun μ ↦ by fin_cases μ <;> simp, rfl⟩
    · exact ⟨[1, 0], by decide, fun μ ↦ by fin_cases μ <;> simp, rfl⟩

/-- **The mean over the contour family of the plane** is the mean of the two axial words, also
when the two words coincide (an offset on an axis). -/
theorem sum_contourFamily_fin_two (n : Fin 2 → ℤ) (f : List (Fin 2 × Bool) → ℝ) :
    ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ * f Γ =
      (f (axialWord [0, 1] n) + f (axialWord [1, 0] n)) / 2 := by
  rw [contourFamily_fin_two]
  by_cases h : axialWord [0, 1] n = axialWord [1, 0] n
  · rw [h, insert_eq_of_mem (mem_singleton_self _), card_singleton, sum_singleton]
    push_cast
    ring
  · rw [sum_pair h, card_pair h]
    push_cast
    ring

/-- An integer read in `ZMod n` is the cast of its residue `k mod n`, a natural number. -/
theorem intCast_zmod_eq_natCast_toNat_emod (n : ℕ) [NeZero n] (k : ℤ) :
    (k : ZMod n) = (((k % n).toNat : ℕ) : ZMod n) := by
  have h0 : 0 ≤ k % n := Int.emod_nonneg k (by exact_mod_cast NeZero.ne n)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, ZMod.intCast_mod]

/-- **The divergence of the integer loop vanishes** at every site of `(ℤ/10)²` (decided by the
kernel). -/
theorem unitLoop_int_divergence (a : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℤ)
    (ha : a = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0)) :
    ∀ x : Fin 2 → ZMod (5 * 2), ∑ μ : Fin 2, (a ⟨x - Pi.single μ 1, μ⟩ - a ⟨x, μ⟩) = 0 := by
  subst ha
  dsimp only [Nat.reduceMul]
  decide +kernel

/-- **Every coarse line sum of the integer loop vanishes**: on every coarse link of `(ℤ/2)²`, the
sum over the `25` sites of its block of the sums along the `5` links from them (decided by the
kernel). -/
theorem unitLoop_int_lineSum (a : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℤ)
    (ha : a = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0)) :
    ∀ (z : Fin 2 → ZMod 2) (μ : Fin 2), ∑ n ∈ (blockOffsets 5 : Finset (Fin 2 → ℤ)),
      pathSum (Pi.single · 1) a (torusBlockCenter 5 2 z + ∑ ν, n ν • Pi.single ν 1)
        (List.replicate 5 (μ, true)) = 0 := by
  subst ha
  simp only [sum_zsmul_single_one, intCast_zmod_eq_natCast_toNat_emod, pathSum_eq_rec]
  dsimp only [Nat.reduceMul]
  decide +kernel

/-- **The contour sums of the integer loop**: over the `25` offsets of a block, the sums along the
two axial words from the centre add up to `5` at the block `0` and to `0` at the other blocks
(decided by the kernel). -/
theorem unitLoop_int_potential (a : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℤ)
    (ha : a = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0)) :
    ∀ z : Fin 2 → ZMod 2, ∑ n ∈ (blockOffsets 5 : Finset (Fin 2 → ℤ)),
      (pathSum (Pi.single · 1) a (torusBlockCenter 5 2 z) (axialWord [0, 1] n) +
        pathSum (Pi.single · 1) a (torusBlockCenter 5 2 z) (axialWord [1, 0] n)) =
      if z = 0 then 5 else 0 := by
  subst ha
  simp only [pathSum_eq_rec]
  dsimp only [Nat.reduceMul]
  decide +kernel

/-- **The root average (0.4) of a divergence-free field with vanishing coarse line averages is not
zero** (a planar loop; `d = 2`, `L = 5`, the coarse torus `(ℤ/2)²`). At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. It concerns the ROOT average
CMP 109 (0.4) only. The constraint of CMP 102b (154) (PDF p. 302, a double bar on the page, "by Eqs.
(1.31) in [6]") and of CMP 99a (1.42) (PDF p. 83; (1.31), PDF p. 82) is at the NEW average of CMP 98
(89)–(91) (PDF p. 31), whose linear part at `U₀ = 1` is the line sums (CMP 98 (125), PDF p. 36). It
contradicts nothing in the print. NOT SHOWN: nothing in `d = 3`, at another `L`, offset or volume;
nothing about the nonlinear averages; nothing about CMP 99a (1.56) itself; nothing against CMP 102b
§F or CMP 99a Proposition 3, whose constraint is the new average of CMP 98 (89)–(91) with the line
sums as linear part at `U₀ = 1` (CMP 98 (125), PDF p. 36), which vanish here. The unit plaquette
loop `a` with corner `(3, 2)`, the centre `(2, 2)` of the block `0` shifted by `(1, 0)`, has
divergence `0`, every coarse line average (`torusLineAverage`) `0`, the mean contour potential
`1/10` at the block `0` and `0` elsewhere (`contourPotential`), and the root average
(`torusBlockAverage`, the abelian linearisation of the double-contour average (0.4) of CMP 109)
`1/10` on both coarse links from the block `0`. -/
theorem unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage
    (a : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℝ)
    (ha : a = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0)) :
    divergence (Pi.single · 1) a = 0 ∧ torusLineAverage 5 2 a = 0 ∧
      contourPotential 5 2 a = (fun z ↦ if z = 0 then 1 / 10 else 0) ∧
      ∀ μ, torusBlockAverage 5 2 a ⟨0, μ⟩ = 1 / 10 := by
  obtain ⟨b, hb⟩ : ∃ b : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℤ,
      b = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) := ⟨_, rfl⟩
  have hab : a = fun l ↦ ((b l : ℤ) : ℝ) := by
    rw [ha, hb]
    funext l
    push_cast
    rfl
  have hps : ∀ x w, pathSum (Pi.single · 1) a x w =
      ((pathSum (Pi.single · 1) b x w : ℤ) : ℝ) := fun x w ↦ by
    rw [hab]
    exact pathSum_map_addMonoidHom _ (Int.castAddHom ℝ) b x w
  have hdiv : divergence (Pi.single · 1) a = 0 := by
    funext x
    rw [divergence_apply, Pi.zero_apply, hab]
    have h := congrArg (Int.cast : ℤ → ℝ) (unitLoop_int_divergence b hb x)
    push_cast at h
    exact h
  have hline : torusLineAverage 5 2 a = 0 := by
    funext c
    obtain ⟨z, μ⟩ := c
    rw [torusLineAverage_apply, Pi.zero_apply]
    simp only [hps]
    rw [← Finset.mul_sum, ← Int.cast_sum, unitLoop_int_lineSum b hb z μ, Int.cast_zero, mul_zero]
  have hpot : contourPotential 5 2 a = fun z ↦ if z = 0 then 1 / 10 else 0 := by
    funext z
    have h := unitLoop_int_potential b hb z
    simp only [contourPotential, sum_contourFamily_fin_two, hps]
    simp only [← Int.cast_add, mul_div_assoc', ← Finset.sum_div, ← Finset.mul_sum,
      ← Int.cast_sum, h]
    split_ifs <;> norm_num
  refine ⟨hdiv, hline, hpot, fun μ ↦ ?_⟩
  have h := congrFun (torusBlockAverage_eq_torusLineAverage_sub_gradient a) ⟨0, μ⟩
  have hne : (Pi.single μ (1 : ZMod 2) : Fin 2 → ZMod 2) ≠ 0 := by
    fin_cases μ <;> decide
  rw [h, Pi.sub_apply, hline, Pi.zero_apply, gradient_apply, hpot]
  simp only [LatticeLink.target_mk, zero_add, hne, ite_false, ite_true]
  norm_num

/-- **The same at the C⋆-algebra object** (`LatticeGauge.linearAverageC`, the linearisation of the
double-contour average (0.4) of CMP 109 for fields with values in a C⋆-algebra, here `ℂ`): the real
part of the root average of the complex loop `l ↦ a l` on the coarse link `(0, μ)` is `1/10`. At the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. It concerns
the ROOT average CMP 109 (0.4) only. The constraint of CMP 102b (154) (PDF p. 302, a double bar on
the page, "by Eqs. (1.31) in [6]") and of CMP 99a (1.42) (PDF p. 83; (1.31), PDF p. 82) is at the
NEW average of CMP 98 (89)–(91) (PDF p. 31), whose linear part at `U₀ = 1` is the line sums (CMP 98
(125), PDF p. 36). It contradicts nothing in the print. NOT SHOWN: as
`unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage`. -/
theorem re_linearAverageC_unitLoop (a : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℝ)
    (ha : a = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0)) (μ : Fin 2) :
    (LatticeGauge.linearAverageC 5 2 (fun l ↦ (a l : ℂ)) ⟨0, μ⟩).re = 1 / 10 := by
  have h := map_linearAverageC_eq_torusLineAverage_sub_gradient (ι := Fin 2) Complex.reCLM
    (fun l ↦ (a l : ℂ)) ⟨0, μ⟩
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  have h2 := congrFun (torusBlockAverage_eq_torusLineAverage_sub_gradient a) ⟨0, μ⟩
  rw [Pi.sub_apply] at h2
  rw [h, ← h2]
  exact (unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage a ha).2.2.2 μ

/-- **The root average (0.4) of the complex loop is not zero at the block `0`**
(`LatticeGauge.linearAverageC`, `A = ℂ`). At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. It concerns the ROOT average CMP 109 (0.4) only. The constraint
of CMP 102b (154) (PDF p. 302, a double bar on the page, "by Eqs. (1.31) in [6]") and of CMP 99a
(1.42) (PDF p. 83; (1.31), PDF p. 82) is at the NEW average of CMP 98 (89)–(91) (PDF p. 31), whose
linear part at `U₀ = 1` is the line sums (CMP 98 (125), PDF p. 36). It contradicts nothing in the
print. NOT SHOWN: as `unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage`. -/
theorem linearAverageC_unitLoop_ne_zero (a : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℝ)
    (ha : a = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0)) (μ : Fin 2) :
    LatticeGauge.linearAverageC 5 2 (fun l ↦ (a l : ℂ)) ⟨0, μ⟩ ≠ 0 := by
  intro h
  have h1 := re_linearAverageC_unitLoop a ha μ
  rw [h, Complex.zero_re] at h1
  norm_num at h1

end LatticeGauge.Abelian
