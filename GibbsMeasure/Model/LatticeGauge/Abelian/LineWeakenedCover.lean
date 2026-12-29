/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PeriodizeFiber
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandauCover
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedSymmetry

/-!
# The weakened photon minimiser under finite torus covers

For `N = M K ∣ P = M K'` (`K ∣ K'`) the reductions `(ℤ/n P)^ι → (ℤ/n N)^ι`, `(ℤ/P)^ι → (ℤ/N)^ι` and
`(ℤ/K')^ι → (ℤ/K)^ι` (`torusReduce`) of the fine tori, the coarse tori and the labels of the
parameter cubes form a cover. QED3.tex 31a47c5 sets the parameter families of the projected system
by pulling back the parameters, `Õ(s) = O₂(p^* s)` (l.12953), and defines the operator on the
smaller torus as the periodic image of `Õ(s)` (l.12961–12967), which the cover family intertwines
because it commutes with the smaller period translations by "parameter covariance" (l.12959–12960).
For the weakened straight-line minimiser `H(s) = weakenedLineMinimizer`
(eq:photon-weakened-definitions l.6052–6061) this file proves:

* the correspondence of the parameters (l.12941, l.12953): the pulled-back parameters
  `p^* s = s ∘ torusReduce` lie on the polydisc exactly when `s` does
  (`forall_norm_comp_torusReduce_le_iff`), are invariant under the deck translations of the cube
  labels (`torusReduce_blockSymm_one_one_smul`), and the parameter cube of a label lies over the
  cube of its reduction (`torusReduce_fineCenter`);
* the deck covariance of `H(p^* s)` (`weakenedLineMinimizer_comp_torusReduce_add`) and its fibre
  sums (`sum_weakenedLineMinimizer_comp_torusReduce_eq`), from the covariance of `H(s)` under
  the cube translations (`weakenedLineMinimizer_linkMap_blockSymm`);
* the intertwining with the periodic image (`weakenedLineMinimizer_mulVec_comp_torusReduce`):
  `H(p^* s) (v ∘ π) = (H̃(s) v) ∘ π`, `H̃(s) = periodize σ π 1 H(p^* s)` for every section `σ`;
* full strength (l.12977–12978, l.12982): `periodize σ π 1 H(1) = H(1)` on the smaller torus
  (`periodize_weakenedLineMinimizer_one`).

For `s ≠ 1` the periodic image `H̃(s)` is NOT SHOWN EQUAL to the smaller torus's own `H(s)`
(the print claims equality only at full strength, l.12977–12978); not shown different either.
The weights `w(b, b'; s)` (l.6039) use the paths from a cube centre to the lifted column, which
differ between the lifts.

* Two sites with the same reduction differ by a multiple of the smaller side
  (`exists_eq_add_of_torusReduce_eq`).
-/

@[expose] public section

open Finset Function Matrix AffineSignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Reduce

omit [Fintype ι] [LinearOrder ι] in
/-- **Two sites with the same reduction differ by a multiple of the smaller side**: for `m ∣ n`,
sites `x`, `y` of `(ℤ/n)^ι` with the same reduction to `(ℤ/m)^ι` satisfy `x = y + m k`,
`k ∈ ℕ^ι`. -/
theorem exists_eq_add_of_torusReduce_eq {m n : ℕ} [NeZero n] (h : m ∣ n) {x y : ι → ZMod n}
    (hxy : torusReduce ι h x = torusReduce ι h y) :
    ∃ k : ι → ℕ, x = y + fun μ ↦ ((m * k μ : ℕ) : ZMod n) := by
  have hc : ∀ μ, ∃ k : ℕ, (x μ - y μ).val = m * k := fun μ ↦ by
    have hμ := congrFun hxy μ
    simp only [torusReduce_apply] at hμ
    have h0 : ((x μ - y μ).val : ZMod m) = 0 := by
      have h1 : ZMod.castHom h (ZMod m) (x μ - y μ) = 0 := by
        rw [map_sub, hμ, sub_self]
      rwa [← ZMod.natCast_zmod_val (x μ - y μ), map_natCast] at h1
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
    exact ⟨k, hk⟩
  choose k hk using hc
  refine ⟨k, funext fun μ ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [← hk μ, ZMod.natCast_zmod_val]
  ring

end Reduce

section Parameters

variable {n N M K P K' : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- **Without sign changes `blockSymm s 1 a` is the translation by `s a`.** -/
theorem blockSymm_translation_smul {R : Type*} [Ring R] (s : ℕ) (a : ι → ℤ) (x : ι → R) :
    blockSymm s 1 a • x = x + fun i ↦ (s : R) * (a i : R) := by
  funext i
  rw [blockSymm_smul_apply]
  simp

omit [Fintype ι] [LinearOrder ι] in
/-- **The pulled-back parameters lie on the polydisc exactly when the parameters do** (QED3.tex
31a47c5 l.12941: "Pullback preserves the parameter polydisc"): `‖s (p a')‖ ≤ R` for every cube
label `a'` of the cover iff `‖s a‖ ≤ R` for every label `a`, the reduction of the labels being
onto. WEAKER THAN THE PRINT: nothing. -/
theorem forall_norm_comp_torusReduce_le_iff [NeZero K] (hK : K ∣ K') (s : (ι → ZMod K) → ℂ)
    (R : ℝ) : (∀ a, ‖s (torusReduce ι hK a)‖ ≤ R) ↔ ∀ a, ‖s a‖ ≤ R := by
  refine ⟨fun H a ↦ ?_, fun H a ↦ H _⟩
  obtain ⟨a', rfl⟩ : ∃ a', torusReduce ι hK a' = a := ⟨fun μ ↦ ((a μ).val : ZMod K'),
    funext fun μ ↦ by rw [torusReduce_apply, map_natCast, ZMod.natCast_zmod_val]⟩
  exact H a'

omit [Fintype ι] [LinearOrder ι] in
/-- **The pulled-back parameters are invariant under the deck translations of the labels**: the
translation by `K v` of the cube labels of `(ℤ/K')^ι` does not change their reduction to
`(ℤ/K)^ι`. -/
theorem torusReduce_blockSymm_one_one_smul (hK : K ∣ K') (v : ι → ℤ) (x : ι → ZMod K') :
    torusReduce ι hK (blockSymm 1 1 (fun i ↦ (K : ℤ) * v i) • x) = torusReduce ι hK x := by
  rw [blockSymm_one_one_smul, map_add]
  conv_rhs => rw [← add_zero (torusReduce ι hK x)]
  congr 1
  funext i
  simp only [torusReduce_apply, Pi.zero_apply, Int.cast_mul, Int.cast_natCast, map_mul,
    map_natCast, ZMod.natCast_self, zero_mul]

omit [Fintype ι] [LinearOrder ι] in
/-- **The parameter cube of a label lies over the cube of its reduction**: for `N = M K`,
`P = M K'`, `N ∣ P`, the centre on `(ℤ/n P)^ι` of the cube of half-side `n M` with label `c`
reduces to the centre on `(ℤ/n N)^ι` of the cube with label `p c`. -/
theorem torusReduce_fineCenter [NeZero K] [NeZero K'] (hN : M * K = N) (hK : K ∣ K')
    (h : N ∣ P) (c : ι → ZMod K') :
    torusReduce ι (mul_dvd_mul_left n h) (fineCenter (N := P) n M c) =
      fineCenter (N := N) n M (torusReduce ι hK c) := by
  funext ν
  rw [torusReduce_apply]
  simp only [fineCenter, cubeCorner, map_add, map_natCast]
  congr 1
  rw [ZMod.natCast_eq_natCast_iff', val_torusReduce, ← hN, ← mul_assoc, Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]

end Parameters

section Deck

variable {n N M K P K' : ℕ} [NeZero n] [NeZero P] [NeZero K']

/-- **The weakened minimiser at pulled-back parameters is invariant under the deck translations**
(QED3.tex 31a47c5 l.12959–12960, "parameter covariance"): on the cover `(ℤ/n P)^ι`, `P = M K'`, at
the parameters `s ∘ p` pulled back from the labels of `(ℤ/K)^ι`, `K ∣ K'`, the kernel is unchanged
when the row moves by `n M K v` and the column by `M K v`. WEAKER THAN THE PRINT: nothing; odd
`n`, `M`, `K'` are the odd tori of l.12926. -/
theorem weakenedLineMinimizer_comp_torusReduce_add (hP : M * K' = P) (hn : Odd n) (hM : Odd M)
    (hK' : Odd K') (hK : K ∣ K') (s : (ι → ZMod K) → ℂ) (v : ι → ℤ)
    (b : LatticeLink (ι → ZMod (n * P)) ι) (b' : LatticeLink (ι → ZMod P) ι) :
    weakenedLineMinimizer n M K' (fun x ↦ s (torusReduce ι hK x))
        ⟨b.site + fun i ↦ ((n * M * K : ℕ) : ZMod (n * P)) * (v i : ZMod (n * P)), b.dir⟩
        ⟨b'.site + fun i ↦ ((M * K : ℕ) : ZMod P) * (v i : ZMod P), b'.dir⟩ =
      weakenedLineMinimizer n M K' (fun x ↦ s (torusReduce ι hK x)) b b' := by
  have h := weakenedLineMinimizer_linkMap_blockSymm hP hn hM hK' (1 : SignedPerm ι) rfl
    (fun i ↦ (K : ℤ) * v i) (fun x ↦ s (torusReduce ι hK x)) b b'
  simp only [torusReduce_blockSymm_one_one_smul] at h
  simp only [linkMap_apply, MulAction.toPerm_apply, blockSymm_translation_smul,
    SemidirectProduct.one_left, SemidirectProduct.one_right, Pi.one_apply, Equiv.Perm.coe_one,
    id_eq, edgeLink, ↓reduceIte, Units.val_one, Int.cast_one, one_mul, one_smul,
    add_sub_cancel_right, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at h
  convert h using 2 <;>
  · congr 1
    funext i
    simp only [Pi.add_apply]
    push_cast
    ring

/-- **The fibre sums of the weakened minimiser at pulled-back parameters depend on the row only
through its reduction** (QED3.tex 31a47c5 l.12959–12960): for rows `b₁`, `b₂` of the cover with
the same reduction to `(ℤ/n N)^ι`, the sums over the columns above a column `j` of `(ℤ/N)^ι`
agree. WEAKER THAN THE PRINT: nothing. -/
theorem sum_weakenedLineMinimizer_comp_torusReduce_eq (hN : M * K = N) (hP : M * K' = P)
    (hn : Odd n) (hM : Odd M) (hK' : Odd K') (hK : K ∣ K') (h : N ∣ P) (s : (ι → ZMod K) → ℂ)
    {b₁ b₂ : LatticeLink (ι → ZMod (n * P)) ι}
    (hb : torusReduce ι (mul_dvd_mul_left n h) b₁.site =
      torusReduce ι (mul_dvd_mul_left n h) b₂.site)
    (hd : b₁.dir = b₂.dir) (j : LatticeLink (ι → ZMod N) ι) :
    ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        weakenedLineMinimizer n M K' (fun x ↦ s (torusReduce ι hK x)) b₁ t =
      ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        weakenedLineMinimizer n M K' (fun x ↦ s (torusReduce ι hK x)) b₂ t := by
  subst hN
  obtain ⟨k, hk⟩ := exists_eq_add_of_torusReduce_eq (mul_dvd_mul_left n h) hb
  set D' : ι → ZMod P := fun i ↦ ((M * K : ℕ) : ZMod P) * (((k i : ℤ)) : ZMod P) with hD'
  have hb₁ : b₁ = ⟨b₂.site + fun i ↦ ((n * M * K : ℕ) : ZMod (n * P)) * (((k i : ℤ)) :
      ZMod (n * P)), b₂.dir⟩ := by
    rcases b₁ with ⟨x₁, d₁⟩
    simp only at hk hd
    subst hd
    rw [hk]
    congr 2
    funext i
    push_cast
    ring
  have hred : ∀ x : ι → ZMod P, torusReduce ι h (x - D') = torusReduce ι h x := by
    intro x
    rw [map_sub, sub_eq_self]
    funext i
    simp only [hD', torusReduce_apply, Pi.zero_apply, map_mul, map_natCast, ZMod.natCast_self,
      zero_mul]
  let e : LatticeLink (ι → ZMod P) ι ≃ LatticeLink (ι → ZMod P) ι :=
    { toFun := fun t ↦ ⟨t.site - D', t.dir⟩
      invFun := fun t ↦ ⟨t.site + D', t.dir⟩
      left_inv := fun t ↦ by simp
      right_inv := fun t ↦ by simp }
  rw [hb₁, sum_filter, sum_filter]
  refine Fintype.sum_equiv e _ _ fun t ↦ ?_
  rcases t with ⟨x, d⟩
  have hw := weakenedLineMinimizer_comp_torusReduce_add hP hn hM hK' hK s (fun i ↦ (k i : ℤ)) b₂
    ⟨x - D', d⟩
  simp only [hD', sub_add_cancel] at hw
  simp only [e, Equiv.coe_fn_mk, hred]
  rw [hw]

/-- **The weakened minimiser at pulled-back parameters intertwines with its periodic image**
(QED3.tex 31a47c5 l.12953–12967 at `O = H_k^ph(s)`, eq:photon-weakened-definitions l.6052–6061):
on the cover, at the pulled-back parameters `p^* s = s ∘ torusReduce`, `H(p^* s)` maps the
pullback of a coarse field `v` on `(ℤ/N)^ι` to the pullback of `H̃(s) v`, `H̃(s) =
periodize σ π 1 H(p^* s)` the periodic image kernel at any section `σ` of the reduction of the fine
links (eq:rgcov-signed-image-kernel l.12963–12967 at the character `χ = 1`). WEAKER THAN THE PRINT:
nothing; odd `n`, `M`, `K'` are the odd tori of l.12926. STRONGER: every `K ∣ K'` (the print takes
`J` odd). NOT SHOWN EQUAL to the smaller torus's own `H(s)` away from `s = 1` (the print claims
equality only at full strength, l.12977–12978); not shown different either; at `s = 1`:
`periodize_weakenedLineMinimizer_one`.

Label RV133-ai. THE WEAKENED OPERATOR AT PULLED-BACK PARAMETERS AND ITS PERIODIC IMAGE, EVERY s.
QED3.tex 31a47c5 l.12953 (Õ(s, A) = O₂(p^*s, p^*A)), l.12959–12960 (deck covariance by parameter
covariance) and eq:rgcov-signed-image-kernel l.12963–12967 at the character χ = 1: O(p^*s) maps the
pullback of v to the pullback of Õ(s)v, Õ(s) the periodic image at any section of the reduction. The
periodic image is the smaller torus's own weakened operator at s = 1 (l.12977–12978: 'At full
strength its operators are the exact smaller-torus operators'); away from s = 1 the print claims no
equality and none is shown, nor a difference. GENERALISATION: every K ∣ K′ (the print: J_c odd,
l.12926); the tori of odd sides are the print's. -/
theorem weakenedLineMinimizer_mulVec_comp_torusReduce [NeZero N] (hN : M * K = N) (hP : M * K' = P)
    (hn : Odd n) (hM : Odd M) (hK' : Odd K') (hK : K ∣ K') (h : N ∣ P) (s : (ι → ZMod K) → ℂ)
    (σ : LatticeLink (ι → ZMod (n * N)) ι → LatticeLink (ι → ZMod (n * P)) ι)
    (hσ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n h) (σ l).site, (σ l).dir⟩ :
      LatticeLink (ι → ZMod (n * N)) ι) = l)
    (v : LatticeLink (ι → ZMod N) ι → ℂ) :
    weakenedLineMinimizer n M K' (fun x ↦ s (torusReduce ι hK x)) *ᵥ
        (fun t ↦ v ⟨torusReduce ι h t.site, t.dir⟩) =
      fun l ↦ (periodize σ (fun t : LatticeLink (ι → ZMod P) ι ↦
          (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι)) 1
          (weakenedLineMinimizer n M K' (fun x ↦ s (torusReduce ι hK x))) *ᵥ v)
        ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ := by
  refine mulVec_comp_eq_periodize_mulVec_comp σ
    (fun l : LatticeLink (ι → ZMod (n * P)) ι ↦
      (⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (n * N)) ι))
    _ _ (fun b j ↦ ?_) v
  have hb := hσ ⟨torusReduce ι (mul_dvd_mul_left n h) b.site, b.dir⟩
  rw [LatticeLink.mk.injEq] at hb
  exact sum_weakenedLineMinimizer_comp_torusReduce_eq hN hP hn hM hK' hK h s hb.1.symm hb.2.symm j

end Deck

section FullStrength

variable {n N M K P K' : ℕ} [NeZero n] [NeZero N] [NeZero K] [NeZero P] [NeZero K']

omit [NeZero N] in
/-- The columns above `j` sum to the pullback of `δ_j`. -/
theorem sum_filter_single_eq_single_comp (h : N ∣ P) (j : LatticeLink (ι → ZMod N) ι) :
    ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        (Pi.single t (1 : ℝ) : LatticeLink (ι → ZMod P) ι → ℝ) =
      fun c : LatticeLink (ι → ZMod P) ι ↦
        (Pi.single j (1 : ℝ) : LatticeLink (ι → ZMod N) ι → ℝ) ⟨torusReduce ι h c.site, c.dir⟩ := by
  funext c
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

/-- **At full strength the periodic image of the weakened minimiser is the smaller torus's
weakened minimiser** (QED3.tex 31a47c5 l.12977–12978, "At full strength its operators are the
exact smaller-torus operators", l.12982; eq:photon-weakened-definitions l.6065, "At `s = 1` the
exact operators are recovered"): `periodize σ π 1 H(1) = H(1)` for every section `σ` of the
reduction of the fine links, both sides being the kernel of the exact minimiser, which commutes
with the pullback (`lineLandauMinimizer_comp_torusReduce`). WEAKER THAN THE PRINT: nothing.
STRONGER: every `N ∣ P`. -/
theorem periodize_weakenedLineMinimizer_one (hN : M * K = N) (hP : M * K' = P)
    (h2 : 2 ≤ n * M) (hK2 : 2 ≤ K) (hK'2 : 2 ≤ K') (h : N ∣ P)
    (σ : LatticeLink (ι → ZMod (n * N)) ι → LatticeLink (ι → ZMod (n * P)) ι)
    (hσ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n h) (σ l).site, (σ l).dir⟩ :
      LatticeLink (ι → ZMod (n * N)) ι) = l) :
    periodize σ (fun t : LatticeLink (ι → ZMod P) ι ↦
        (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι)) 1
        (weakenedLineMinimizer n M K' 1) = weakenedLineMinimizer n M K 1 := by
  ext l j
  rw [periodize_apply, weakenedLineMinimizer_one hN h2 hK2]
  simp only [Pi.one_apply, one_mul, weakenedLineMinimizer_one hP h2 hK'2]
  rw [← Complex.ofReal_sum]
  congr 1
  have key : ∀ x : LatticeLink (ι → ZMod (towerSize n P 1)) ι,
      ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        lineLandauMinimizer n P 1 (Pi.single t 1) x =
      lineLandauMinimizer n P 1 (fun c : LatticeLink (ι → ZMod P) ι ↦
        (Pi.single j (1 : ℝ) : LatticeLink (ι → ZMod N) ι → ℝ)
          ⟨torusReduce ι h c.site, c.dir⟩) x := by
    intro x
    rw [← sum_filter_single_eq_single_comp h j, map_sum, Finset.sum_apply]
  refine (key (σ l)).trans ?_
  refine (congrFun (lineLandauMinimizer_comp_torusReduce h 1 (Pi.single j 1)) (σ l)).trans ?_
  exact congrArg (lineLandauMinimizer n N 1 (Pi.single j 1) :
    LatticeLink (ι → ZMod (n * N)) ι → ℝ) (hσ l)

end FullStrength

end LatticeGauge.Abelian
