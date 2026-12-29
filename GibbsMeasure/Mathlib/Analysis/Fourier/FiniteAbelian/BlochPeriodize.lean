/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTorusCovariant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse

/-!
# Periodized kernels: the multiples of a torus, reflected adjoints, the phase zero

This file owns three facts about the periodization `MagneticKernel.periodize M k` of a finitely
supported reduced kernel `k : ℤ^ι →₀ Matrix n n ℂ` to the torus `(ℤ/M)^ι` and its symbol
`MagneticKernel.symb k κ = ∑_v e^{-iκ·v} k(v)`.

## Main results

* `MagneticKernel.mul_re_dotProduct_symb_mulVec_le_of_mul`: quadratic-form inequalities between
  the periodizations on the tori of the sides `M = D₀ m`, `m ≥ m₀`, pass to the symbols at every
  momentum `κ` (the momenta of every torus are momenta of such a torus,
  `MagneticKernel.exists_torusMomentum_of_dvd`). With a constant independent of `m` this gives
  strict inequalities at every momentum, irrational ones included.
* `MagneticKernel.symb_equivMapDomain_neg_mapRange_conjTranspose`,
  `MagneticKernel.periodize_equivMapDomain_neg_mapRange_conjTranspose`: the reflected adjoint
  kernel `k̃(v) = k(-v)ᴴ` has the symbol `(symb k κ)ᴴ` and the periodization `(periodize M k)ᴴ`.
* `MagneticKernel.magneticPeriodize_zero_eq_periodize`: at the phase `0` the magnetic
  periodization of a finitely supported kernel is its periodization;
  `Matrix.IsTorusInvariant.periodize_mapDomain_eq`: a torus-invariant matrix is the periodization
  of its column at `0`, unwrapped along any section of `ℤ^ι → (ℤ/M)^ι`.
* `MagneticKernel.exists_reindex_symbT_eq_fromBlocks_of_periodize`: **the saddle form of a symbol
  from the tori**: if the `(p, p)` entries of `k` vanish, its `(m, p)` entries are minus the
  reflected adjoints of its `(p, m)` entries, and on the tori of the sides `D₀ m` the projected
  periodizations satisfy `P T P ≥ 0`, `γ P ≤ P T P + w (P' T P)ᴴ (P' T P)` and
  `c P' ≤ (P T P')ᴴ (P T P')`, then at every momentum the symbol is `[[A, Qᴴ], [-Q, 0]]` with `A`
  accretive, `A + w Qᴴ Q ≥ γ` and `Q Qᴴ` invertible: the hypothesis `hJ` of
  `MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks`.

Searched (ONE-LOOP r15 `searches.txt`, entries 1-*): no symbol or periodization of the reflected
adjoint kernel, no zero-phase identification, no transfer from the multiples of one torus in the
carrier, lgt or Mathlib at the pin.
-/

@[expose] public section

open Finset Complex Matrix
open scoped Matrix Real

namespace MagneticKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n]

omit [Fintype ι] [DecidableEq ι] in
/-- **The momenta of a torus are momenta of its multiples**: for `M ∣ M'`, every momentum
`2π p / M` of the torus `(ℤ/M)^ι` is a momentum `2π p' / M'` of the torus `(ℤ/M')^ι`
(`p' = (M' / M) p`). -/
theorem exists_torusMomentum_of_dvd {M M' : ℕ} [NeZero M] [NeZero M'] (h : M ∣ M')
    (p : ι → ZMod M) :
    ∃ p' : ι → ZMod M', (fun a ↦ 2 * π * ((p' a).val : ℝ) / (M' : ℝ)) =
      fun a ↦ 2 * π * ((p a).val : ℝ) / (M : ℝ) := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact NeZero.ne M' (by rw [hc, mul_zero])
  refine ⟨fun a ↦ (((p a).val * c : ℕ) : ZMod M'), funext fun a ↦ ?_⟩
  have hlt : (p a).val * c < M' := by
    rw [hc]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (p a)) (Nat.pos_of_ne_zero hc0)
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc0
  rw [ZMod.val_natCast_of_lt hlt, hc]
  push_cast
  field_simp

/-- **Quadratic-form inequalities of symbols from the multiples of a torus**: if
`γ Re ⟨v, S_M v⟩ ≤ Re ⟨v, T_M v⟩` for the periodizations `S_M`, `T_M` of `k_S`, `k_T` on the
tori of the sides `M = D₀ m`, `m ≥ m₀`, then `γ Re ⟨c, k̂_S(κ) c⟩ ≤ Re ⟨c, k̂_T(κ) c⟩` at every
momentum `κ`: the momenta of every torus are momenta of one of these tori
(`exists_torusMomentum_of_dvd`). -/
theorem mul_re_dotProduct_symb_mulVec_le_of_mul {kS kT : (ι → ℤ) →₀ Matrix n n ℂ} {γ : ℝ}
    (D₀ m₀ : ℕ) [NeZero D₀]
    (h : ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ v : (ι → ZMod (D₀ * m)) × n → ℂ,
      γ * RCLike.re (star v ⬝ᵥ (periodize (D₀ * m) kS *ᵥ v)) ≤
        RCLike.re (star v ⬝ᵥ (periodize (D₀ * m) kT *ᵥ v)))
    (κ : ι → ℝ) (c : n → ℂ) :
    γ * RCLike.re (star c ⬝ᵥ (symb kS κ *ᵥ c)) ≤ RCLike.re (star c ⬝ᵥ (symb kT κ *ᵥ c)) := by
  have hcont (k : (ι → ℤ) →₀ Matrix n n ℂ) (c : n → ℂ) :
      Continuous fun κ ↦ RCLike.re (star c ⬝ᵥ (symb k κ *ᵥ c)) := by
    have : Continuous (symb k) :=
      continuous_finsetSum _ fun v _ ↦ continuous_monoSymbol v (k v)
    fun_prop
  refine mul_re_dotProduct_mulVec_le_of_forall_torusMomentum (hcont kT) (hcont kS)
    (symb_add_single_two_pi kT) (symb_add_single_two_pi kS) (fun M _ p c ↦ ?_) κ c
  have : NeZero (M * (m₀ + 1)) := ⟨Nat.mul_ne_zero (NeZero.ne M) (Nat.succ_ne_zero m₀)⟩
  have : NeZero (D₀ * (M * (m₀ + 1))) :=
    ⟨Nat.mul_ne_zero (NeZero.ne D₀) (NeZero.ne (M * (m₀ + 1)))⟩
  have hdvd : M ∣ D₀ * (M * (m₀ + 1)) := ⟨D₀ * (m₀ + 1), by ring⟩
  have hm : m₀ ≤ M * (m₀ + 1) :=
    (Nat.le_succ m₀).trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  obtain ⟨p', hp'⟩ := exists_torusMomentum_of_dvd hdvd p
  rw [← hp', ← blochSymbol_periodize, ← blochSymbol_periodize]
  exact (isTorusInvariant_periodize kS).mul_re_dotProduct_blochSymbol_mulVec_le
    (isTorusInvariant_periodize kT) (h (M * (m₀ + 1)) hm) p' c

omit [DecidableEq ι] [Fintype n] in
/-- **The adjoint of a magnetic monomial symbol**: `(e^{-iκ·v} A)ᴴ = e^{-iκ·(-v)} Aᴴ`. -/
theorem conjTranspose_monoSymbol (v : ι → ℤ) (A : Matrix n n ℂ) (κ : ι → ℝ) :
    (monoSymbol v A κ)ᴴ = monoSymbol (-v) Aᴴ κ := by
  have hd : dotInt κ (-v) = -dotInt κ v := by
    simp only [dotInt, Pi.neg_apply, Int.cast_neg, mul_neg, sum_neg_distrib]
  rw [monoSymbol, monoSymbol, conjTranspose_smul, hd, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

omit [DecidableEq ι] [Fintype n] in
/-- **The symbol of the reflected adjoint kernel** `k̃(v) = k(-v)ᴴ` is the adjoint of the symbol:
`symb k̃ κ = (symb k κ)ᴴ`. -/
theorem symb_equivMapDomain_neg_mapRange_conjTranspose (k : (ι → ℤ) →₀ Matrix n n ℂ)
    (κ : ι → ℝ) :
    symb (Finsupp.equivMapDomain (Equiv.neg (ι → ℤ))
      (Finsupp.mapRange conjTranspose conjTranspose_zero k)) κ = (symb k κ)ᴴ := by
  rw [symb_eq_sum, Finsupp.sum_equivMapDomain,
    Finsupp.sum_mapRange_index (h := fun a m ↦ monoSymbol ((Equiv.neg (ι → ℤ)) a) m κ)
      (fun v ↦ monoSymbol_zero_right _ κ), symb_eq_sum, Finsupp.sum,
    Finsupp.sum, conjTranspose_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [conjTranspose_monoSymbol]
  rfl

variable {M : ℕ}

omit [DecidableEq ι] [Fintype n] in
/-- **The periodization of the reflected adjoint kernel is the adjoint of the periodization**:
`periodize M k̃ = (periodize M k)ᴴ` for `k̃(v) = k(-v)ᴴ` (both are torus invariant, with the
Bloch symbols `symb k̃ = (symb k)ᴴ`, `symb_equivMapDomain_neg_mapRange_conjTranspose`). -/
theorem periodize_equivMapDomain_neg_mapRange_conjTranspose [NeZero M]
    (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    periodize M (Finsupp.equivMapDomain (Equiv.neg (ι → ℤ))
      (Finsupp.mapRange conjTranspose conjTranspose_zero k)) = (periodize M k)ᴴ := by
  classical
  exact (isTorusInvariant_periodize _).ext_blochSymbol (isTorusInvariant_periodize k).conjTranspose
    fun p ↦ by
      rw [blochSymbol_periodize, symb_equivMapDomain_neg_mapRange_conjTranspose,
        (isTorusInvariant_periodize k).blochSymbol_conjTranspose, blochSymbol_periodize]

omit [DecidableEq ι] [Fintype n] in
/-- **The fold of a finitely supported kernel** is the finite sum over its support:
`k̄(u) = ∑_{v ∈ supp k, v ≡ u} k(v)`. -/
theorem torusFold_finsupp_apply (k : (ι → ℤ) →₀ Matrix n n ℂ) (u : ι → ZMod M) (i j : n) :
    torusFold M ⇑k u i j = ∑ v ∈ k.support with (fun a ↦ (v a : ZMod M)) = u, k v i j := by
  unfold torusFold
  rw [tsum_eq_sum (s := k.support) fun v hv ↦ by simp [Finsupp.notMem_support_iff.1 hv],
    ← Finset.sum_filter, Matrix.sum_apply]
  rfl

omit [DecidableEq ι] [Fintype n] in
/-- **At the phase `0` the magnetic periodization is the periodization**: for a finitely
supported kernel `k`, `T_M(k) = periodize M k` (the phase on the torus is `1` and the fold is the
finite sum over the representatives, `torusFold_finsupp_apply`). -/
theorem magneticPeriodize_zero_eq_periodize (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    magneticPeriodize M (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) ⇑k = periodize M k := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [magneticPeriodize_apply, periodize_apply, torusFold_finsupp_apply]
  simp [torusPhase, phase]

omit [DecidableEq ι] [Fintype n] in
/-- **A torus-invariant matrix is the periodization of its unwrapped column**: for every section
`s` of the reduction `ℤ^ι → (ℤ/M)^ι`, `T = periodize M k` for the finitely supported kernel `k`
with the value `T (u, ·) (0, ·)` at `s u` (`IsMagneticCovariant.magneticPeriodize_mapDomain_eq` at
the phase `0`, `magneticPeriodize_zero_eq_periodize`). -/
theorem _root_.Matrix.IsTorusInvariant.periodize_mapDomain_eq [NeZero M]
    {T : Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ} (hT : T.IsTorusInvariant)
    {s : (ι → ZMod M) → ι → ℤ} (hs : ∀ u, toTorus M (s u) = u) :
    periodize M (Finsupp.mapDomain s
      (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ T (u, i) (0, j))) = T := by
  classical
  rw [← magneticPeriodize_zero_eq_periodize]
  exact (isMagneticCovariant_zero_iff.2 hT).magneticPeriodize_mapDomain_eq hs

omit [DecidableEq ι] [Fintype n] in
/-- The periodization as a sum over any finite set containing the support. -/
theorem periodize_apply_eq_sum_of_support_subset {m m' : Type*}
    (k : (ι → ℤ) →₀ Matrix m m' ℂ) {S : Finset (ι → ℤ)} (hS : k.support ⊆ S)
    (x y : ι → ZMod M) (i : m) (j : m') :
    periodize M k (x, i) (y, j) = ∑ v ∈ S with (fun a ↦ (v a : ZMod M)) = x - y, k v i j := by
  rw [periodize_apply]
  refine sum_subset (filter_subset_filter _ hS) fun v hv hv' ↦ ?_
  have h0 : k v = 0 := Finsupp.notMem_support_iff.1 fun h ↦
    hv' (mem_filter.2 ⟨h, (mem_filter.1 hv).2⟩)
  rw [h0]
  rfl

omit [DecidableEq ι] [Fintype n] in
/-- The periodization is additive. -/
theorem periodize_add {m m' : Type*} (k l : (ι → ℤ) →₀ Matrix m m' ℂ) :
    periodize M (k + l) = periodize M k + periodize M l := by
  classical
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.add_apply, periodize_apply_eq_sum_of_support_subset (k + l)
      (Finsupp.support_add (g₁ := k) (g₂ := l)),
    periodize_apply_eq_sum_of_support_subset k subset_union_left,
    periodize_apply_eq_sum_of_support_subset l subset_union_right, ← sum_add_distrib]
  rfl

omit [DecidableEq ι] [Fintype n] in
/-- The periodization is homogeneous. -/
theorem periodize_smul {m m' : Type*} (z : ℂ) (k : (ι → ℤ) →₀ Matrix m m' ℂ) :
    periodize M (z • k) = z • periodize M k := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.smul_apply, periodize_apply_eq_sum_of_support_subset (z • k) Finsupp.support_smul,
    periodize_apply, smul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Finsupp.smul_apply, Matrix.smul_apply]


omit [DecidableEq ι] in
/-- The symbol of a kernel multiplied by diagonal matrices on both sides. -/
theorem symb_mapRange_diagonal_mul_mul [DecidableEq n] (d d' : n → ℂ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) :
    symb (Finsupp.mapRange (fun A ↦ diagonal d * A * diagonal d') (by simp) k) κ =
      diagonal d * symb k κ * diagonal d' := by
  rw [symb_eq_sum, Finsupp.sum_mapRange_index (h := fun v A ↦ monoSymbol v A κ)
      fun v ↦ monoSymbol_zero_right v κ, symb_eq_sum,
    Finsupp.sum, Finsupp.sum, mul_sum, sum_mul]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [monoSymbol, Matrix.mul_smul, Matrix.smul_mul]

/-- The periodization of a kernel multiplied by diagonal matrices on both sides. -/
theorem periodize_mapRange_diagonal_mul_mul [NeZero M] [DecidableEq n] (d d' : n → ℂ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    periodize M (Finsupp.mapRange (fun A ↦ diagonal d * A * diagonal d') (by simp) k) =
      diagonal (fun xi : (ι → ZMod M) × n ↦ d xi.2) * periodize M k *
        diagonal (fun xi : (ι → ZMod M) × n ↦ d' xi.2) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [mul_diagonal, diagonal_mul,
    periodize_apply_eq_sum_of_support_subset _ Finsupp.support_mapRange, periodize_apply,
    mul_sum, sum_mul]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Finsupp.mapRange_apply, mul_diagonal, diagonal_mul]

omit [DecidableEq ι] in
/-- The symbol of a convolution with the weight `1` is the product of the symbols. -/
theorem symb_wconv_one (k l : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) :
    symb (wconv 1 k l) κ = symb k κ * symb l κ := by
  rw [symb_wconv, symb_eq_sum k, symb_eq_sum l, Finsupp.sum, Finsupp.sum, sum_mul_sum]
  simp only [Pi.one_apply, one_smul]

omit [DecidableEq ι] [Fintype n] in
/-- The identity kernel `1 δ_0` periodizes to the identity. -/
theorem periodize_single_zero_one [DecidableEq n] :
    periodize M (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [periodize_apply_eq_sum_of_support_subset _ Finsupp.support_single_subset]
  by_cases h : x = y
  · subst h
    have h0 : (fun a ↦ (((0 : ι → ℤ) a : ℤ) : ZMod M)) = x - x := by
      funext a
      simp
    rw [filter_singleton, ite_eq_left h0, sum_singleton, Finsupp.single_eq_same]
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
  · have h0 : ¬ (fun a ↦ (((0 : ι → ℤ) a : ℤ) : ZMod M)) = x - y := fun h' ↦
      h (sub_eq_zero.1 (by rw [← h']; funext a; simp))
    rw [filter_singleton, ite_eq_right h0, sum_empty, Matrix.one_apply, ite_eq_right]
    exact fun h' ↦ h (congrArg Prod.fst h')


omit [DecidableEq ι] [Fintype n] in
/-- The symbol of the identity monomial `1 δ_0` is `1`. -/
theorem monoSymbol_zero_one [DecidableEq n] (κ : ι → ℝ) :
    monoSymbol (0 : ι → ℤ) (1 : Matrix n n ℂ) κ = 1 := by
  simp [monoSymbol, dotInt]

/-- **Accretivity of a projected block from the tori**: if the projections `P T_M P` of the
periodizations `T_M` of `k` by the diagonal `P = diag (d)` are accretive on the tori of the sides
`D₀ m`, `m ≥ m₀`, then `diag (d) k̂(κ) diag (d)` is accretive at every momentum. -/
theorem re_dotProduct_symb_mapRange_diagonal_mul_mul_nonneg [DecidableEq n]
    {k : (ι → ℤ) →₀ Matrix n n ℂ} (d : n → ℂ) (D₀ m₀ : ℕ) [NeZero D₀]
    (h : ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ g : (ι → ZMod (D₀ * m)) × n → ℂ,
      0 ≤ RCLike.re (star g ⬝ᵥ ((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2) *
        periodize (D₀ * m) k * diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2)) *ᵥ g)))
    (κ : ι → ℝ) (c : n → ℂ) :
    0 ≤ RCLike.re (star c ⬝ᵥ ((diagonal d * symb k κ * diagonal d) *ᵥ c)) := by
  have key := mul_re_dotProduct_symb_mulVec_le_of_mul (γ := 0) (kS := 0)
    (kT := Finsupp.mapRange (fun A ↦ diagonal d * A * diagonal d) (by simp) k) D₀ m₀
    (fun m _ hm g ↦ by
      rw [zero_mul, periodize_mapRange_diagonal_mul_mul]
      exact h m hm g) κ c
  rwa [zero_mul, symb_mapRange_diagonal_mul_mul] at key

/-- **A saddle form from the tori**: if on the tori of the sides `D₀ m`, `m ≥ m₀`,
`γ ⟨g, P g⟩ ≤ Re ⟨g, (P T P + w (P' T P)ᴴ (P' T P)) g⟩` for the diagonal projections
`P = diag (d)`, `P' = diag (d')` and the periodizations `T` of `k`, then at every momentum
`γ ⟨c, D c⟩ ≤ Re ⟨c, (D k̂ D + w (D' k̂ D)ᴴ (D' k̂ D)) c⟩` (the kernels
`D k D + w (D' k D)~ ⋆ (D' k D)` and `D δ D`, `~` the reflected adjoint; `periodize_wconv_one`,
`symb_wconv_one`, `periodize_equivMapDomain_neg_mapRange_conjTranspose`). -/
theorem mul_re_dotProduct_symb_add_smul_conjTranspose_mul_le [DecidableEq n]
    {k : (ι → ℤ) →₀ Matrix n n ℂ} (d d' : n → ℂ) {γ : ℝ} (w : ℂ) (D₀ m₀ : ℕ) [NeZero D₀]
    (h : ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ g : (ι → ZMod (D₀ * m)) × n → ℂ,
      γ * RCLike.re (star g ⬝ᵥ ((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2) * 1 *
        diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2)) *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ ((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2) *
        periodize (D₀ * m) k * diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2) +
        w • ((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d' xi.2) * periodize (D₀ * m) k *
          diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2))ᴴ *
          (diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d' xi.2) * periodize (D₀ * m) k *
            diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2)))) *ᵥ g)))
    (κ : ι → ℝ) (c : n → ℂ) :
    γ * RCLike.re (star c ⬝ᵥ ((diagonal d * 1 * diagonal d) *ᵥ c)) ≤
      RCLike.re (star c ⬝ᵥ ((diagonal d * symb k κ * diagonal d +
        w • ((diagonal d' * symb k κ * diagonal d)ᴴ * (diagonal d' * symb k κ * diagonal d))) *ᵥ
          c)) := by
  have key := mul_re_dotProduct_symb_mulVec_le_of_mul (γ := γ)
    (kS := Finsupp.mapRange (fun A ↦ diagonal d * A * diagonal d) (by simp)
      (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)))
    (kT := Finsupp.mapRange (fun A ↦ diagonal d * A * diagonal d) (by simp) k +
      w • wconv 1 (Finsupp.equivMapDomain (Equiv.neg (ι → ℤ))
        (Finsupp.mapRange conjTranspose conjTranspose_zero
          (Finsupp.mapRange (fun A ↦ diagonal d' * A * diagonal d) (by simp) k)))
        (Finsupp.mapRange (fun A ↦ diagonal d' * A * diagonal d) (by simp) k)) D₀ m₀
    (fun m _ hm g ↦ by
      simp only [periodize_mapRange_diagonal_mul_mul, periodize_single_zero_one, periodize_add,
        periodize_smul, periodize_wconv_one, periodize_equivMapDomain_neg_mapRange_conjTranspose]
      exact h m hm g) κ c
  have hsm (z : ℂ) (l : (ι → ℤ) →₀ Matrix n n ℂ) : symb (z • l) κ = z • symb l κ := by
    rw [symb_eq_sum, Finsupp.sum_smul_index' (h := fun v A ↦ monoSymbol v A κ)
        fun v ↦ monoSymbol_zero_right v κ, symb_eq_sum, Finsupp.sum, Finsupp.sum, smul_sum]
    exact sum_congr rfl fun v _ ↦ monoSymbol_smul v z (l v) κ
  simp only [symb_mapRange_diagonal_mul_mul, symb_single, monoSymbol_zero_one, symb_add,
    hsm, symb_wconv_one, symb_equivMapDomain_neg_mapRange_conjTranspose] at key
  exact key

/-- **A lower bound of a projected block from the tori**: if on the tori of the sides `D₀ m`,
`m ≥ m₀`, `c ⟨g, P' g⟩ ≤ Re ⟨g, (P T P')ᴴ (P T P') g⟩`, then at every momentum
`c ⟨x, D' x⟩ ≤ Re ⟨x, (D k̂ D')ᴴ (D k̂ D') x⟩`. -/
theorem mul_re_dotProduct_symb_conjTranspose_mul_le [DecidableEq n]
    {k : (ι → ℤ) →₀ Matrix n n ℂ} (d d' : n → ℂ) {c : ℝ} (D₀ m₀ : ℕ) [NeZero D₀]
    (h : ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ g : (ι → ZMod (D₀ * m)) × n → ℂ,
      c * RCLike.re (star g ⬝ᵥ ((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d' xi.2) * 1 *
        diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d' xi.2)) *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ (((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2) *
        periodize (D₀ * m) k * diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d' xi.2))ᴴ *
        (diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d xi.2) * periodize (D₀ * m) k *
          diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦ d' xi.2))) *ᵥ g)))
    (κ : ι → ℝ) (x : n → ℂ) :
    c * RCLike.re (star x ⬝ᵥ ((diagonal d' * 1 * diagonal d') *ᵥ x)) ≤
      RCLike.re (star x ⬝ᵥ (((diagonal d * symb k κ * diagonal d')ᴴ *
        (diagonal d * symb k κ * diagonal d')) *ᵥ x)) := by
  have key := mul_re_dotProduct_symb_mulVec_le_of_mul (γ := c)
    (kS := Finsupp.mapRange (fun A ↦ diagonal d' * A * diagonal d') (by simp)
      (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)))
    (kT := wconv 1 (Finsupp.equivMapDomain (Equiv.neg (ι → ℤ))
        (Finsupp.mapRange conjTranspose conjTranspose_zero
          (Finsupp.mapRange (fun A ↦ diagonal d * A * diagonal d') (by simp) k)))
        (Finsupp.mapRange (fun A ↦ diagonal d * A * diagonal d') (by simp) k)) D₀ m₀
    (fun m _ hm g ↦ by
      simp only [periodize_mapRange_diagonal_mul_mul, periodize_single_zero_one,
        periodize_wconv_one, periodize_equivMapDomain_neg_mapRange_conjTranspose]
      exact h m hm g) κ x
  simp only [symb_mapRange_diagonal_mul_mul, symb_single, monoSymbol_zero_one, symb_wconv_one,
    symb_equivMapDomain_neg_mapRange_conjTranspose] at key
  exact key






/-- **The saddle form of the symbol of a kernel from its periodizations** (the hypothesis `hJ` of
`MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks`): let
`e : n ≃ m ⊕ p` split the fibre, `P`, `P'` the diagonal projections of the tori on the two parts,
and `T = periodize M k`. If the `(p, p)` entries of `k` vanish, its `(m, p)` entries are minus the
reflected adjoints of its `(p, m)` entries, and on the tori of the sides `D₀ m`, `m ≥ m₀`,
`P T P` is accretive, `γ ⟨g, P g⟩ ≤ Re ⟨g, (P T P + w (P' T P)ᴴ (P' T P)) g⟩` and
`c ⟨g, P' g⟩ ≤ ‖P T P' g‖²` (`γ, c > 0`), then at every momentum `κ` the symbol is the saddle
matrix `[[A, Qᴴ], [-Q, 0]]` with `A` accretive, `A + w Qᴴ Q ≥ γ` and `Q Qᴴ` invertible
(`re_dotProduct_symb_mapRange_diagonal_mul_mul_nonneg`,
`mul_re_dotProduct_symb_add_smul_conjTranspose_mul_le`,
`mul_re_dotProduct_symb_conjTranspose_mul_le`, `symb_equivMapDomain_neg_mapRange_conjTranspose`,
`Matrix.isUnit_det_of_mul_re_le`). -/
theorem exists_reindex_symbT_eq_fromBlocks_of_periodize [DecidableEq n] {m p : Type*} [Fintype m]
    [Fintype p] [DecidableEq p] (e : n ≃ m ⊕ p) {k : (ι → ℤ) →₀ Matrix n n ℂ}
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (w : ℝ) (D₀ m₀ : ℕ) [NeZero D₀]
    (h22 : ∀ v i j, k v (e.symm (Sum.inr i)) (e.symm (Sum.inr j)) = 0)
    (h12 : ∀ v i j, k v (e.symm (Sum.inl i)) (e.symm (Sum.inr j)) =
      -star (k (-v) (e.symm (Sum.inr j)) (e.symm (Sum.inl i))))
    (hA : ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ g : (ι → ZMod (D₀ * m)) × n → ℂ,
      0 ≤ RCLike.re (star g ⬝ᵥ ((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
        Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2)) * periodize (D₀ * m) k *
          diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
            Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2))) *ᵥ g)))
    (hC : ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ g : (ι → ZMod (D₀ * m)) × n → ℂ,
      γ * RCLike.re (star g ⬝ᵥ (diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
        Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2)) *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ ((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
        Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2)) * periodize (D₀ * m) k *
          diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
            Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2)) +
        (w : ℂ) • ((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
          Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) (e xi.2)) * periodize (D₀ * m) k *
            diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
              Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2)))ᴴ *
          (diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
            Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) (e xi.2)) * periodize (D₀ * m) k *
              diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
                Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2))))) *ᵥ g)))
    (hQ : ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ g : (ι → ZMod (D₀ * m)) × n → ℂ,
      c * RCLike.re (star g ⬝ᵥ (diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
        Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) (e xi.2)) *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ (((diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
        Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2)) * periodize (D₀ * m) k *
          diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
            Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) (e xi.2)))ᴴ *
        (diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
          Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e xi.2)) * periodize (D₀ * m) k *
            diagonal (fun xi : (ι → ZMod (D₀ * m)) × n ↦
              Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) (e xi.2)))) *ᵥ g)))
    (κ : ι → ℝ) :
    ∃ (A : Matrix m m ℂ) (Q : Matrix p m ℂ) (S : Matrix p p ℂ) (c' : ℝ), 0 < c' ∧
      Matrix.reindex e e (symbT ⇑k κ) = Matrix.fromBlocks A Qᴴ (-Q) 0 ∧
      (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
      (∀ v, c' * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Qᴴ * S * Q) *ᵥ v)).re) ∧
      IsUnit (Q * Qᴴ).det := by
  classical
  set dl : n → ℂ := fun i ↦ Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (e i) with hdl
  set dr : n → ℂ := fun i ↦ Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) (e i) with hdr
  have hsq (i : n) : dl i * dl i = dl i := by
    simp only [hdl]
    cases e i <;> simp
  have hsq' (i : n) : dr i * dr i = dr i := by
    simp only [hdr]
    cases e i <;> simp
  have t1 := re_dotProduct_symb_mapRange_diagonal_mul_mul_nonneg (k := k) dl D₀ m₀ hA κ
  have t2 := mul_re_dotProduct_symb_add_smul_conjTranspose_mul_le (k := k) dl dr (γ := γ)
    (w : ℂ) D₀ m₀ (fun m _ hm g ↦ by
      rw [Matrix.mul_one, diagonal_mul_diagonal]
      simp only [hsq]
      exact hC m hm g) κ
  have t3 := mul_re_dotProduct_symb_conjTranspose_mul_le (k := k) dl dr (c := c) D₀ m₀
    (fun m _ hm g ↦ by
      rw [Matrix.mul_one, diagonal_mul_diagonal]
      simp only [hsq']
      exact hQ m hm g) κ
  rw [symbT_finsupp]
  obtain ⟨A₀, B₀, C₀, E₀, hR⟩ : ∃ A₀ B₀ C₀ E₀, reindex e e (symb k κ) = fromBlocks A₀ B₀ C₀ E₀ :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hmul (X Y : Matrix n n ℂ) : reindex e e (X * Y) = reindex e e X * reindex e e Y := by
    rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]
  have hct (X : Matrix n n ℂ) : reindex e e Xᴴ = (reindex e e X)ᴴ := by
    rw [reindex_apply, reindex_apply, conjTranspose_submatrix]
  have hadd (X Y : Matrix n n ℂ) : reindex e e (X + Y) = reindex e e X + reindex e e Y := by
    ext i j
    rfl
  have hsmul (z : ℂ) (X : Matrix n n ℂ) : reindex e e (z • X) = z • reindex e e X := by
    ext i j
    rfl
  have hneg (X : Matrix n n ℂ) : reindex e e (-X) = -reindex e e X := by
    ext i j
    rfl
  have hdiag (a : m → ℂ) (b : p → ℂ) :
      reindex e e (diagonal fun i ↦ Sum.elim a b (e i)) =
        fromBlocks (diagonal a) 0 0 (diagonal b) := by
    have h : (fun i ↦ Sum.elim a b (e i)) ∘ e.symm = Sum.elim a b := funext fun x ↦ by simp
    rw [reindex_apply, submatrix_diagonal_equiv, h, fromBlocks_diagonal]
  have hL : reindex e e (diagonal dl) = fromBlocks 1 0 0 0 := by
    rw [hdl, hdiag, diagonal_one, diagonal_zero]
  have hR' : reindex e e (diagonal dr) = fromBlocks 0 0 0 1 := by
    rw [hdr, hdiag, diagonal_one, diagonal_zero]
  have hq (X : Matrix n n ℂ) (x : m ⊕ p → ℂ) :
      star (x ∘ e) ⬝ᵥ (X *ᵥ (x ∘ e)) = star x ⬝ᵥ (reindex e e X *ᵥ x) := by
    rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, dotProduct_comp_equiv_symm]
    rfl
  have hb1 (X : Matrix m m ℂ) (v : m → ℂ) :
      star (Sum.elim v (0 : p → ℂ)) ⬝ᵥ (fromBlocks X 0 0 (0 : Matrix p p ℂ) *ᵥ Sum.elim v 0) =
        star v ⬝ᵥ (X *ᵥ v) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  have hb2 (Y : Matrix p p ℂ) (η : p → ℂ) :
      star (Sum.elim (0 : m → ℂ) η) ⬝ᵥ (fromBlocks (0 : Matrix m m ℂ) 0 0 Y *ᵥ Sum.elim 0 η) =
        star η ⬝ᵥ (Y *ᵥ η) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  have hk22 : Finsupp.mapRange (fun A ↦ diagonal dr * A * diagonal dr) (by simp) k = 0 := by
    ext v i j
    rw [Finsupp.mapRange_apply, mul_diagonal, diagonal_mul, Finsupp.coe_zero, Pi.zero_apply,
      Matrix.zero_apply]
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    obtain ⟨b, rfl⟩ := e.symm.surjective j
    rcases a with a | a <;> rcases b with b | b <;> simp [hdr, h22]
  have hk12 : Finsupp.mapRange (fun A ↦ diagonal dl * A * diagonal dr) (by simp) k =
      Finsupp.mapRange (fun A ↦ diagonal dl * A * diagonal (-dr)) (by simp)
        (Finsupp.equivMapDomain (Equiv.neg (ι → ℤ))
          (Finsupp.mapRange conjTranspose conjTranspose_zero k)) := by
    ext v i j
    rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, Finsupp.equivMapDomain_apply,
      Finsupp.mapRange_apply, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul,
      conjTranspose_apply]
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    obtain ⟨b, rfl⟩ := e.symm.surjective j
    rcases a with a | a <;> rcases b with b | b <;> simp [hdl, hdr, h12]
  have hE₀ : E₀ = 0 := by
    have h := congrArg (reindex e e) (show diagonal dr * symb k κ * diagonal dr = 0 by
      rw [← symb_mapRange_diagonal_mul_mul, hk22, symb_eq_sum, Finsupp.sum_zero_index])
    rw [hmul, hmul, hR', hR, reindex_apply, submatrix_zero] at h
    have h2 : fromBlocks (0 : Matrix m m ℂ) 0 0 E₀ = fromBlocks 0 0 0 0 := by
      simpa [fromBlocks_multiply] using h
    exact (fromBlocks_inj.1 h2).2.2.2
  have hB₀ : B₀ = -C₀ᴴ := by
    have h := congrArg (reindex e e) (show diagonal dl * symb k κ * diagonal dr =
        diagonal dl * (symb k κ)ᴴ * diagonal (-dr) by
      rw [← symb_mapRange_diagonal_mul_mul, hk12, symb_mapRange_diagonal_mul_mul,
        symb_equivMapDomain_neg_mapRange_conjTranspose])
    have hnd : diagonal (-dr) = -diagonal dr := (diagonal_neg dr).symm
    rw [hmul, hmul, hmul, hmul, hct, hnd, hneg, hL, hR', hR] at h
    have h2 : fromBlocks (0 : Matrix m m ℂ) B₀ 0 (0 : Matrix p p ℂ) =
        fromBlocks 0 (-C₀ᴴ) 0 0 := by
      simpa [fromBlocks_multiply, fromBlocks_conjTranspose, fromBlocks_neg] using h
    exact (fromBlocks_inj.1 h2).2.1
  refine ⟨A₀, -C₀, (w : ℂ) • 1, γ, hγ, ?_, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [hR, hB₀, hE₀, conjTranspose_neg, neg_neg]
  · have h := t1 (Sum.elim v 0 ∘ e)
    rw [hq, hmul, hmul, hL, hR] at h
    have hm : fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix p p ℂ) * fromBlocks A₀ B₀ C₀ E₀ *
        fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix p p ℂ) = fromBlocks A₀ 0 0 0 := by
      simp [fromBlocks_multiply]
    rw [hm, hb1] at h
    simpa only [RCLike.re_to_complex] using h
  · have h := t2 (Sum.elim v 0 ∘ e)
    rw [Matrix.mul_one, diagonal_mul_diagonal] at h
    simp only [hsq] at h
    simp only [hq, hmul, hadd, hsmul, hct, hL, hR', hR] at h
    have hm1 : fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix p p ℂ) * fromBlocks A₀ B₀ C₀ E₀ *
        fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix p p ℂ) +
        (w : ℂ) • ((fromBlocks (0 : Matrix m m ℂ) 0 0 (1 : Matrix p p ℂ) *
          fromBlocks A₀ B₀ C₀ E₀ * fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix p p ℂ))ᴴ *
          (fromBlocks (0 : Matrix m m ℂ) 0 0 (1 : Matrix p p ℂ) * fromBlocks A₀ B₀ C₀ E₀ *
            fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix p p ℂ))) =
        fromBlocks (A₀ + (-C₀)ᴴ * ((w : ℂ) • (1 : Matrix p p ℂ)) * (-C₀)) 0 0 0 := by
      simp [fromBlocks_multiply, fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hm1, hb1, hb1, one_mulVec] at h
    simpa only [RCLike.re_to_complex] using h
  · have key (η : p → ℂ) : c * (star η ⬝ᵥ η).re ≤ (star η ⬝ᵥ ((C₀ * C₀ᴴ) *ᵥ η)).re := by
      have h := t3 (Sum.elim 0 η ∘ e)
      rw [Matrix.mul_one, diagonal_mul_diagonal] at h
      simp only [hsq'] at h
      simp only [hq, hmul, hct, hL, hR', hR] at h
      have hm1 : (fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix p p ℂ) * fromBlocks A₀ B₀ C₀ E₀ *
          fromBlocks (0 : Matrix m m ℂ) 0 0 (1 : Matrix p p ℂ))ᴴ *
          (fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix p p ℂ) * fromBlocks A₀ B₀ C₀ E₀ *
            fromBlocks (0 : Matrix m m ℂ) 0 0 (1 : Matrix p p ℂ)) =
          fromBlocks 0 0 0 (C₀ * C₀ᴴ) := by
        simp [fromBlocks_multiply, fromBlocks_conjTranspose, hB₀]
      rw [hm1, hb2, hb2, one_mulVec] at h
      simpa only [RCLike.re_to_complex] using h
    have hQQ : -C₀ * (-C₀)ᴴ = C₀ * C₀ᴴ := by
      rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hQQ]
    exact Matrix.isUnit_det_of_mul_re_le hc key

end MagneticKernel

/-! ### Axiom guards -/

/-- info:
'MagneticKernel.exists_torusMomentum_of_dvd' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_torusMomentum_of_dvd

/-- info:
'MagneticKernel.mul_re_dotProduct_symb_mulVec_le_of_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.mul_re_dotProduct_symb_mulVec_le_of_mul

/-- info:
'MagneticKernel.conjTranspose_monoSymbol' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.conjTranspose_monoSymbol

/-- info:
'MagneticKernel.symb_equivMapDomain_neg_mapRange_conjTranspose' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.symb_equivMapDomain_neg_mapRange_conjTranspose

/-- info:
'MagneticKernel.periodize_equivMapDomain_neg_mapRange_conjTranspose' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.periodize_equivMapDomain_neg_mapRange_conjTranspose

/-- info:
'MagneticKernel.torusFold_finsupp_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.torusFold_finsupp_apply

/-- info:
'MagneticKernel.magneticPeriodize_zero_eq_periodize' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.magneticPeriodize_zero_eq_periodize

/-- info:
'Matrix.IsTorusInvariant.periodize_mapDomain_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsTorusInvariant.periodize_mapDomain_eq

/-- info:
'MagneticKernel.periodize_apply_eq_sum_of_support_subset' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.periodize_apply_eq_sum_of_support_subset

/-- info:
'MagneticKernel.periodize_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.periodize_add

/-- info:
'MagneticKernel.periodize_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.periodize_smul

/-- info:
'MagneticKernel.symb_mapRange_diagonal_mul_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.symb_mapRange_diagonal_mul_mul

/-- info:
'MagneticKernel.periodize_mapRange_diagonal_mul_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.periodize_mapRange_diagonal_mul_mul

/-- info:
'MagneticKernel.symb_wconv_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.symb_wconv_one

/-- info:
'MagneticKernel.periodize_single_zero_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.periodize_single_zero_one

/-- info:
'MagneticKernel.monoSymbol_zero_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.monoSymbol_zero_one

/-- info:
'MagneticKernel.re_dotProduct_symb_mapRange_diagonal_mul_mul_nonneg' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.re_dotProduct_symb_mapRange_diagonal_mul_mul_nonneg

/-- info:
'MagneticKernel.mul_re_dotProduct_symb_add_smul_conjTranspose_mul_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.mul_re_dotProduct_symb_add_smul_conjTranspose_mul_le

/-- info:
'MagneticKernel.mul_re_dotProduct_symb_conjTranspose_mul_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.mul_re_dotProduct_symb_conjTranspose_mul_le

/-- info:
'MagneticKernel.exists_reindex_symbT_eq_fromBlocks_of_periodize' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_reindex_symbT_eq_fromBlocks_of_periodize
