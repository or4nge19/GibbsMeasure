/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CubicBackground
public import GibbsMeasure.Model.ChamberDirac.ComplexLinkField
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# The boundary character as a link factor

A chamber field `ψ` on the cover `ℤ^(n+1)` of the rectangular torus `T = ∏ᵢ ℤ/Lᵢ` is
`χ`-quasi-periodic for a boundary character `χ` if `ψ(x + L_ν e_ν) = χ_ν ψ(x)`
(`IsQuasiPeriodic`). The chamber Dirac operator of the cover acts on it by its row formula
`(𝒟 ψ)(a) = ∑_b 𝒟(a, b) ψ(b)` (each row is finite, `finsum_chamberDirac_mul`,
`AffineSignedPerm.finsum_chamberDiracC_mul`), with the link field `z` of `T` lifted to the cover
(`coverLinkField`). At the representatives `ZMod.torusLift t ∈ ∏ [0, Lᵢ)` of the torus sites it
is the torus operator with a seam link factor `t_χ` (`χ_ν` on the links crossing the seam
`x_ν = -1 → 0`, `1` elsewhere) acting on the restriction `ψ̃(t) = ψ(torusLift t)`:

  `(𝒟[z · t_χ] ψ̃)(t) = (𝒟_cover[z] ψ)(torusLift t)`
  (`chamberDiracC_mul_seam_mulVec`, complex link fields `z`, any nonzero `χ`).

The external bonds leaving the box `∏ [0, Lᵢ)` are exactly those crossing the seams
(`torusLift_add_single_eq_add_ite`), where the link factor carries `χ_ν^{±1}` and
quasi-periodicity carries the same factor. Two link factors realize it: the background
`cubicBackground L c` of the real characters `(-1)^{c {ν}}` (`characterSign`;
`chamberDirac_mul_cubicBackground_mulVec`, `U(1)` link fields; FBM1's antiperiodic spinors are
`c = 1`), and the link field `e^{i q A_χ}` of the flat seam connection `A_χ = seam α`
(`CubicalCochain.seam`, real `α {ν}` on the seam links), for the unitary characters
`χ_ν = e^{i q α {ν}}` (`exp_seam_linkEquiv`). QED3 (`QED3/QED3.tex` 31a47c5 l.6428–6431) allows
every unitary character `f(c + R e_μ, g) = -e^{iθ_μ} f(c, g)`: `α {μ} = (θ_μ + π) / q`.

Also here (homes of inputs): `ZMod.seamWind` (the seam winding of a pair, with `_self`, `_add_one`,
`_sub_one`, `_swap`), `ZMod.blockHeight` (with `_add_one`, `_sub_one`, `_of_div_eq`) and
`ZMod.val_add_one_mod_eq_zero`, inputs of `ChamberDirac/SeamTwist`, `SeamHeight`, `SeamLeading`.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (antiperiodic spinors;
  `QED3/OLD/Submanuscripts/Chamber fermion block analysis (FB1)/FBM1.tex` l.159–161).
* QED3: `QED3/QED3.tex` (31a47c5), §6.1, l.6428–6431 (unitary boundary characters).
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, (2.16)–(2.17).
-/

@[expose] public section

noncomputable section

open Finset Matrix AffineSignedPerm CubicalCochain CubicalCell

namespace ZMod

theorem val_neg_one_eq (L : ℕ) [NeZero L] : (-1 : ZMod L).val = L - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  exact ZMod.val_neg_one k

/-- **Adding one to a residue** raises its representative by one, except at `-1`, where it wraps
around by `L`. -/
theorem val_add_one_add_ite {L : ℕ} [NeZero L] (a : ZMod L) :
    ((a + 1).val : ℤ) + (if a = -1 then (L : ℤ) else 0) = a.val + 1 := by
  by_cases ha : a = -1
  · subst ha
    rw [neg_add_cancel, ZMod.val_zero, ite_eq_left rfl, val_neg_one_eq]
    have := NeZero.pos L
    omega
  · rw [ite_eq_right ha, add_zero]
    have hv : a.val ≠ L - 1 := fun h ↦ ha (ZMod.val_injective L (h.trans (val_neg_one_eq L).symm))
    have hL : 1 < L := by
      by_contra h
      have hL1 : L = 1 := by have := NeZero.pos L; omega
      subst hL1
      exact ha (Subsingleton.elim _ _)
    have h1 : (1 : ZMod L).val = 1 := by
      rw [ZMod.val_one'' (by omega)]
    rw [ZMod.val_add_of_lt (by rw [h1]; have := ZMod.val_lt a; omega), h1]
    push_cast
    rfl

section SeamWind

variable {N : ℕ}

/-- **The winding of a step `u → v` of `ℤ/N` across the seam `-1 → 0`**: `1` for `(-1, 0)`, `-1`
for `(0, -1)`, `0` otherwise. -/
def seamWind (u v : ZMod N) : ℤ :=
  if u = -1 ∧ v = 0 then 1 else if u = 0 ∧ v = -1 then -1 else 0

theorem seamWind_self (hN : 1 < N) (u : ZMod N) : seamWind u u = 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  have h10 : (-1 : ZMod N) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rw [seamWind, ite_eq_right (show ¬(u = -1 ∧ u = 0) from fun h ↦ h10 (h.1.symm.trans h.2)),
    ite_eq_right (show ¬(u = 0 ∧ u = -1) from fun h ↦ h10 (h.2.symm.trans h.1))]

theorem seamWind_add_one (hN : 2 < N) (u : ZMod N) :
    seamWind u (u + 1) = if u = -1 then 1 else 0 := by
  have : Fact (2 < N) := ⟨hN⟩
  have h11 : (-1 : ZMod N) ≠ 1 := ZMod.neg_one_ne_one
  by_cases hu : u = -1
  · rw [seamWind, ite_eq_left (show u = -1 ∧ u + 1 = 0 from ⟨hu, by rw [hu, neg_add_cancel]⟩),
      ite_eq_left hu]
  · rw [seamWind, ite_eq_right (show ¬(u = -1 ∧ u + 1 = 0) from fun h ↦ hu h.1),
      ite_eq_right (show ¬(u = 0 ∧ u + 1 = -1) from fun h ↦ h11 (by rw [← h.2, h.1, zero_add])),
      ite_eq_right hu]

theorem seamWind_sub_one (hN : 2 < N) (u : ZMod N) :
    seamWind u (u - 1) = if u = 0 then -1 else 0 := by
  have : Fact (2 < N) := ⟨hN⟩
  have : Fact (1 < N) := ⟨by omega⟩
  have h10 : (-1 : ZMod N) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h11 : (-1 : ZMod N) ≠ 1 := ZMod.neg_one_ne_one
  by_cases hu : u = 0
  · rw [seamWind, ite_eq_right (show ¬(u = -1 ∧ u - 1 = 0) from fun h ↦ h10 (h.1.symm.trans hu)),
      ite_eq_left (show u = 0 ∧ u - 1 = -1 from ⟨hu, by rw [hu, zero_sub]⟩), ite_eq_left hu]
  · rw [seamWind,
      ite_eq_right (show ¬(u = -1 ∧ u - 1 = 0) from fun h ↦ h11 (by linear_combination h.2 - h.1)),
      ite_eq_right (show ¬(u = 0 ∧ u - 1 = -1) from fun h ↦ hu h.1), ite_eq_right hu]

/-- The winding is antisymmetric. -/
theorem seamWind_swap (hN : 1 < N) (u v : ZMod N) : seamWind v u = -seamWind u v := by
  have : Fact (1 < N) := ⟨hN⟩
  have h10 : (-1 : ZMod N) ≠ 0 := neg_ne_zero.2 one_ne_zero
  unfold seamWind
  by_cases h1 : u = -1 ∧ v = 0
  · rw [ite_eq_left h1,
      ite_eq_right (show ¬(v = -1 ∧ u = 0) from fun h ↦ h10 (h.1.symm.trans h1.2)),
      ite_eq_left (show v = 0 ∧ u = -1 from ⟨h1.2, h1.1⟩)]
  · by_cases h2 : u = 0 ∧ v = -1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (show v = -1 ∧ u = 0 from ⟨h2.2, h2.1⟩),
        neg_neg]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (show ¬(v = -1 ∧ u = 0) from
        fun h ↦ h2 ⟨h.2, h.1⟩), ite_eq_right (show ¬(v = 0 ∧ u = -1) from fun h ↦ h1 ⟨h.2, h.1⟩),
        neg_zero]

end SeamWind

section BlockHeight

variable {N : ℕ}

/-- **The block height** of `v ∈ ℤ/N` for blocks of side `L`: `2 (L - 1) ⌊v / L⌋ + (v mod L)`, on
the representative in `[0, N)`. -/
def blockHeight (L : ℕ) (v : ZMod N) : ℤ :=
  2 * ((L : ℤ) - 1) * ((v.val / L : ℕ) : ℤ) + ((v.val % L : ℕ) : ℤ)

/-- **A forward step raises the height by `1` inside a block and by `L - 1` into the next one**,
across the seam once the period `2 N' (L - 1)` is added. -/
theorem blockHeight_add_one [NeZero N] {L N' : ℕ} (hN : 2 < N) (hL : 0 < L) (hNL : L * N' = N)
    (v : ZMod N) :
    blockHeight L (v + 1) - blockHeight L v + ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind v (v + 1) =
      if v.val % L = L - 1 then ((L - 1 : ℕ) : ℤ) else 1 := by
  have hv := val_add_one_add_ite v
  have hN' : 1 ≤ N' := by
    rcases Nat.eq_zero_or_pos N' with h | h
    · rw [h, mul_zero] at hNL
      omega
    · exact h
  have hLN : L ≤ L * N' := Nat.le_mul_of_pos_right L hN'
  have hL1 : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
  have hN1 : ((N' - 1 : ℕ) : ℤ) = (N' : ℤ) - 1 := by omega
  rw [seamWind_add_one hN]
  by_cases hv1 : v = -1
  · have h0 : (v + 1).val = 0 := by rw [hv1, neg_add_cancel, ZMod.val_zero]
    have hval : v.val = L * N' - 1 := by rw [hv1, val_neg_one_eq, hNL]
    have hdm : v.val / L = N' - 1 ∧ v.val % L = L - 1 := by
      refine (Nat.div_mod_unique hL).2 ⟨?_, by omega⟩
      rw [hval, Nat.mul_sub_one]
      omega
    rw [ite_eq_left hv1, ite_eq_left hdm.2, blockHeight, blockHeight, h0, hdm.1, hdm.2,
      Nat.zero_div, Nat.zero_mod]
    push_cast
    simp only [hL1, hN1]
    ring
  · rw [ite_eq_right hv1] at hv ⊢
    have h1 : (v + 1).val = v.val + 1 := by omega
    have hmd := Nat.mod_add_div v.val L
    by_cases hr : v.val % L = L - 1
    · have hdm : (v.val + 1) / L = v.val / L + 1 ∧ (v.val + 1) % L = 0 :=
        (Nat.div_mod_unique hL).2 ⟨by rw [mul_add, mul_one]; omega, hL⟩
      rw [ite_eq_left hr, blockHeight, blockHeight, h1, hdm.1, hdm.2, hr]
      push_cast
      simp only [hL1]
      ring
    · have hdm : (v.val + 1) / L = v.val / L ∧ (v.val + 1) % L = v.val % L + 1 :=
        (Nat.div_mod_unique hL).2 ⟨by omega, by have := Nat.mod_lt v.val hL; omega⟩
      rw [ite_eq_right hr, blockHeight, blockHeight, h1, hdm.1, hdm.2]
      push_cast
      ring

/-- **A backward step lowers the height by `1` inside a block and by `L - 1` into the previous
one** (`blockHeight_add_one` at `v - 1`, `seamWind_swap`). -/
theorem blockHeight_sub_one [NeZero N] {L N' : ℕ} (hN : 2 < N) (hL : 0 < L) (hNL : L * N' = N)
    (v : ZMod N) :
    blockHeight L (v - 1) - blockHeight L v + ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind v (v - 1) =
      -(if (v - 1).val % L = L - 1 then ((L - 1 : ℕ) : ℤ) else 1) := by
  have h := blockHeight_add_one hN hL hNL (v - 1)
  rw [sub_add_cancel] at h
  rw [← h, seamWind_swap (by omega) (v - 1) v]
  ring

/-- **Inside a block the height increment is the increment of the layer**, `N' ≥ 2` blocks: no
block contains both `-1` and `0`. -/
theorem blockHeight_of_div_eq [NeZero N] {L N' : ℕ} (hN' : 2 ≤ N') (hL : 0 < L) (hNL : L * N' = N)
    {u v : ZMod N} (h : u.val / L = v.val / L) :
    blockHeight L v - blockHeight L u + ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind u v =
      ((v.val % L : ℕ) : ℤ) - ((u.val % L : ℕ) : ℤ) := by
  have hLN : 2 * L ≤ L * N' := by
    have := Nat.mul_le_mul_left L hN'
    omega
  have hneg : (-1 : ZMod N).val / L = N' - 1 := by
    rw [val_neg_one_eq, ← hNL]
    exact ((Nat.div_mod_unique (a := L * N' - 1) (b := L) (c := L - 1) (d := N' - 1) hL).2
      ⟨by rw [Nat.mul_sub_one]; omega, by omega⟩).1
  have hw : seamWind u v = 0 := by
    rw [seamWind, ite_eq_right (show ¬(u = -1 ∧ v = 0) from fun h' ↦ by
        rw [h'.1, h'.2, ZMod.val_zero, Nat.zero_div, hneg] at h
        omega),
      ite_eq_right (show ¬(u = 0 ∧ v = -1) from fun h' ↦ by
        rw [h'.1, h'.2, ZMod.val_zero, Nat.zero_div, hneg] at h
        omega)]
  rw [hw, mul_zero, add_zero, blockHeight, blockHeight, h]
  ring

end BlockHeight

/-- **The step out of the last layer of a block lands in the first layer of the next one.** -/
theorem val_add_one_mod_eq_zero {N L : ℕ} [NeZero N] (hL : 0 < L) {x : ZMod N}
    (hx : x.val % L = L - 1) : (x + 1).val % L = 0 := by
  have hv := val_add_one_add_ite x
  by_cases h1 : x = -1
  · rw [h1, neg_add_cancel, ZMod.val_zero, Nat.zero_mod]
  · rw [ite_eq_right h1, add_zero] at hv
    have h2 : (x + 1).val = x.val + 1 := by omega
    rw [h2]
    have hmd := Nat.mod_add_div x.val L
    exact ((Nat.div_mod_unique (a := x.val + 1) (b := L) (c := 0) (d := x.val / L + 1) hL).2
      ⟨by rw [mul_add, mul_one]; omega, hL⟩).2

end ZMod

namespace AbelianGauge

variable {n : ℕ} (L : Fin (n + 1) → ℕ) [∀ i, NeZero (L i)]

/-! ### Representatives and the lifted link field -/

/-- **A step from a representative** is the representative of the step, except across the seam
`x_μ = -1 → 0`, where it differs by `L_μ e_μ`. -/
theorem torusLift_add_single_eq_add_ite (t : ∀ i, ZMod (L i)) (μ : Fin (n + 1)) :
    ZMod.torusLift t + Pi.single μ 1 = ZMod.torusLift (t + Pi.single μ 1) +
      if t μ = -1 then Pi.single μ (L μ : ℤ) else 0 := by
  funext i
  rcases eq_or_ne i μ with rfl | hi
  · have h := ZMod.val_add_one_add_ite (t i)
    simp only [ZMod.torusLift, Pi.add_apply, Pi.single_eq_same]
    split_ifs with ht
    · rw [ite_eq_left ht] at h
      rw [Pi.single_eq_same]
      linarith
    · rw [ite_eq_right ht] at h
      simp only [Pi.zero_apply, add_zero]
      linarith
  · simp only [ZMod.torusLift, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
    split_ifs <;> simp [Pi.single_eq_of_ne hi]

/-- **A step back from a representative**:
`torusLift t - e_μ = torusLift (t - e_μ) - [t_μ = 0] L_μ e_μ`. -/
theorem torusLift_sub_single_eq_sub_ite (t : ∀ i, ZMod (L i)) (μ : Fin (n + 1)) :
    ZMod.torusLift t - Pi.single μ 1 = ZMod.torusLift (t - Pi.single μ 1) -
      if t μ = 0 then Pi.single μ (L μ : ℤ) else 0 := by
  have h := torusLift_add_single_eq_add_ite L (t - Pi.single μ 1) μ
  rw [sub_add_cancel] at h
  have he : (t - Pi.single μ 1 : ∀ i, ZMod (L i)) μ = -1 ↔ t μ = 0 := by
    rw [Pi.sub_apply, Pi.single_eq_same, sub_eq_neg_self]
  simp only [he] at h
  have h2 : ZMod.torusLift t = ZMod.torusLift (t - Pi.single μ 1) + Pi.single μ 1 -
      (if t μ = 0 then Pi.single μ (L μ : ℤ) else 0) := by
    rw [h]
    abel
  conv_lhs => rw [h2]
  abel

/-- **The link field of the torus lifted to the cover** `ℤ^(n+1)`, with values in any type
(`U(1)` and complex link fields). -/
def coverLinkField {G : Type*} (u : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → G) :
    CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → G :=
  fun b ↦ u ⟨cubicProjHom L b.site, b.dirs⟩

omit [∀ i, NeZero (L i)] in
theorem coverLinkField_linkEquiv {G : Type*}
    (u : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → G) (x : Fin (n + 1) → ℤ)
    (ν : Fin (n + 1)) :
    coverLinkField L u (linkEquiv (x, ν)) = u (linkEquiv (cubicProjHom L x, ν)) :=
  rfl

/-- **The seam cochain on a link** `x → x + e ν`: `c {ν}` on the seam `x_ν = -1`, `0` elsewhere
(home: `CubicalCochain/Torus`, next to `seam_apply`). -/
theorem _root_.CubicalCochain.seam_linkEquiv {ι R : Type*} [LinearOrder ι] [Fintype ι]
    [CommRing R] {m : ι → ℕ} (c : Set.powersetCard ι 1 → R) (x : ∀ i, ZMod (m i)) (ν : ι) :
    seam (n := m) c (linkEquiv (x, ν)) =
      if x ν = -1 then c (Set.powersetCard.ofSingleton ν) else 0 := by
  rw [seam_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h1 ν (Finset.mem_singleton_self ν)) h2
  · exact absurd (fun i hi ↦ (Finset.mem_singleton.1 hi) ▸ h2) h1
  · rfl

omit [∀ i, NeZero (L i)] in
/-- **The link field `e^{i q A_χ}` of the flat seam connection** `A_χ = seam α` (real
coefficients `α`) is the seam link factor of the unitary character `χ_ν = e^{i q α {ν}}`. -/
theorem exp_seam_linkEquiv (q : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (x : ∀ i, ZMod (L i)) (ν : Fin (n + 1)) :
    Complex.exp (Complex.I * q * ((seam (n := L) α (linkEquiv (x, ν)) : ℝ) : ℂ)) =
      if x ν = -1 then Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν))
      else 1 := by
  rw [CubicalCochain.seam_linkEquiv]
  split_ifs
  · rfl
  · simp

/-! ### Quasi-periodic fields -/

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- The sign `χ(L_ν e_ν) = (-1)^{c {ν}}` of the boundary character in direction `ν`. -/
def characterSign (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (ν : Fin (n + 1)) : ℂ :=
  (-1 : ℂ) ^ c (Set.powersetCard.ofSingleton ν)

theorem characterSign_mul_self (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (ν : Fin (n + 1)) :
    characterSign c ν * characterSign c ν = 1 := by
  rw [characterSign, ← mul_zpow, neg_one_mul, neg_neg, _root_.one_zpow]

theorem characterSign_inv (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (ν : Fin (n + 1)) :
    (characterSign c ν)⁻¹ = characterSign c ν :=
  inv_eq_of_mul_eq_one_right (characterSign_mul_self c ν)

theorem characterSign_ne_zero (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (ν : Fin (n + 1)) :
    characterSign c ν ≠ 0 :=
  left_ne_zero_of_mul_eq_one (characterSign_mul_self c ν)

variable (s) in
/-- **`χ`-quasi-periodic chamber fields of the cover** for a boundary character
`χ : Fin (n + 1) → ℂ`: `ψ(x + L_ν e_ν) = χ_ν ψ(x)`. QED3's unitary characters are
`χ_ν = -e^{iθ_ν}` (`QED3/QED3.tex` 31a47c5 l.6429–6430); the real ones `(-1)^{c {ν}}` are
`characterSign c`, FBM1's antiperiodic spinors (OLD FBM1.tex l.159–161) `c = 1`. -/
def IsQuasiPeriodic (χ : Fin (n + 1) → ℂ)
    (ψ : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ) : Prop :=
  ∀ (x : Fin (n + 1) → ℤ) (g : SignedPerm (Fin (n + 1))) (α : s) (ν : Fin (n + 1)),
    ψ ((x + Pi.single ν (L ν : ℤ), g), α) = χ ν * ψ ((x, g), α)

omit [DecidableEq s] [Fintype s] [∀ i, NeZero (L i)] in
theorem IsQuasiPeriodic.sub {χ : Fin (n + 1) → ℂ}
    {ψ : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ} (hψ : IsQuasiPeriodic L s χ ψ)
    (x : Fin (n + 1) → ℤ) (g : SignedPerm (Fin (n + 1))) (α : s) {ν : Fin (n + 1)}
    (hχ : χ ν ≠ 0) :
    ψ ((x - Pi.single ν (L ν : ℤ), g), α) = (χ ν)⁻¹ * ψ ((x, g), α) := by
  have h := hψ (x - Pi.single ν (L ν : ℤ)) g α ν
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hχ, one_mul]

omit [DecidableEq s] [Fintype s] in
/-- **Every torus field is the restriction of a `χ`-quasi-periodic field** of the cover, for a
nonzero character: `ψ(x) = ∏_ν χ_ν^{⌊x_ν / L_ν⌋} v(x mod L)` (the witness of `IsQuasiPeriodic`;
the restriction `ψ ↦ ψ ∘ torusLift` is onto). -/
theorem exists_isQuasiPeriodic_torusLift_eq {χ : Fin (n + 1) → ℂ} (hχ : ∀ ν, χ ν ≠ 0)
    (v : ((∀ i, ZMod (L i)) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∃ ψ, IsQuasiPeriodic L s χ ψ ∧ ∀ t g α, ψ ((ZMod.torusLift t, g), α) = v ((t, g), α) := by
  refine ⟨fun a ↦ (∏ ν, χ ν ^ (a.1.1 ν / (L ν : ℤ))) * v ((cubicProjHom L a.1.1, a.1.2), a.2),
    fun x g α ν ↦ ?_, fun t g α ↦ ?_⟩
  · have hproj : cubicProjHom L (x + Pi.single ν (L ν : ℤ)) = cubicProjHom L x := by
      rw [map_add, add_eq_left]
      funext i
      rcases eq_or_ne i ν with rfl | hi
      · simp [cubicProjHom]
      · simp [cubicProjHom, Pi.single_eq_of_ne hi]
    have hpow : ∀ μ, χ μ ^ ((x + Pi.single ν (L ν : ℤ) : Fin (n + 1) → ℤ) μ / (L μ : ℤ)) =
        χ μ ^ (x μ / (L μ : ℤ)) * if μ = ν then χ μ else 1 := by
      intro μ
      rcases eq_or_ne μ ν with rfl | hμ
      · rw [Pi.add_apply, Pi.single_eq_same, Int.add_ediv_of_dvd_right (dvd_refl _),
          Int.ediv_self (by exact_mod_cast NeZero.ne (L μ)), zpow_add₀ (hχ μ), zpow_one,
          ite_eq_left rfl]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero, ite_eq_right hμ, mul_one]
    dsimp only
    rw [hproj, Finset.prod_congr rfl fun μ _ ↦ hpow μ, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ ν, ite_eq_left (Finset.mem_univ ν)]
    ring
  · have h0 : ∀ μ, ZMod.torusLift t μ / (L μ : ℤ) = 0 := fun μ ↦
      Int.ediv_eq_zero_of_lt (ZMod.torusLift_nonneg t μ) (ZMod.torusLift_lt t μ)
    have hproj : cubicProjHom L (ZMod.torusLift t) = t := funext fun j ↦ by simp [ZMod.torusLift]
    simp only [h0, zpow_zero, Finset.prod_const_one, one_mul, hproj]

omit [DecidableEq s] [Fintype s] [∀ i, NeZero (L i)] in
/-- The background of the boundary character on a link, as a complex number. -/
theorem coe_cubicBackground_linkEquiv (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (x : ∀ i, ZMod (L i)) (ν : Fin (n + 1)) :
    ((cubicBackground L c (linkEquiv (x, ν)) : Circle) : ℂ) =
      if x ν = -1 then characterSign c ν else 1 := by
  rw [cubicBackground_linkEquiv]
  split_ifs
  · rw [Circle.coe_zpow, characterSign]
    congr 1
  · rfl

/-! ### The torus operator with a seam link factor is the cover operator -/

/-- **The row formula of the complex chamber Dirac matrix** over any quotient `X`, also infinite:
`∑_b 𝒟(a, b) F(b) = M F(a) - ∑ᵢ ∑_β z(a, a^{(i)}) w(a, a^{(i)})_{a β} F(a^{(i)}, β)` (`U(1)`
fields: `finsum_chamberDirac_mul`; home: `ChamberDirac/ComplexLinkField`). -/
theorem _root_.AffineSignedPerm.finsum_chamberDiracC_mul {X : Type*} [AddCommGroup X]
    [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (F : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ b, chamberDiracC p γ w ρ M z a b * F b = M * F a -
      ∑ i, ∑ β, bondPhaseC p z a.1 i * bondHopping γ w ρ a.1.2 i a.2 β *
        F (chamberNeighbor p a.1 i, β) := by
  classical
  set S : Finset ((X × SignedPerm (Fin (n + 1))) × s) :=
    insert a (Finset.univ.image fun q : Fin (n + 2) × s ↦ (chamberNeighbor p a.1 q.1, q.2))
  have hS : (Function.support fun b ↦ chamberDiracC p γ w ρ M z a b * F b) ⊆ S := by
    intro b hb
    by_contra hbS
    refine hb ?_
    dsimp only
    have h1 : a ≠ b := fun h ↦ hbS (by subst h; exact Finset.mem_insert_self _ _)
    have h2 : ∀ i, chamberNeighbor p a.1 i ≠ b.1 := fun i h ↦ hbS (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(i, b.2), Finset.mem_univ _, Prod.ext h rfl⟩))
    rw [chamberDiracC_apply, ite_eq_right h1,
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right (h2 i)]
    simp
  have hfil : ∀ i, S.filter (fun b ↦ chamberNeighbor p a.1 i = b.1) =
      Finset.univ.map ⟨fun β ↦ (chamberNeighbor p a.1 i, β),
        fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩ := by
    intro i
    ext b
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hb⟩
      exact ⟨b.2, Prod.ext hb rfl⟩
    · rintro ⟨β, rfl⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, β), Finset.mem_univ _, rfl⟩), rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hS]
  simp only [chamberDiracC_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_mul, Finset.sum_ite_eq]
  congr 1
  · exact ite_eq_left (Finset.mem_insert_self _ _)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, hfil, Finset.sum_map]
  rfl

/-- **A boundary character as a seam link factor**: on a `χ`-quasi-periodic field `ψ` of the
cover, the torus chamber Dirac matrix with the complex link field `z · t`, `t` the seam link
factor of `χ` (`χ_ν` on the links `x → x + e ν` with `x_ν = -1`, `1` elsewhere), applied to the
restriction `ψ̃(t) = ψ(torusLift t)`, is the row formula of the cover chamber Dirac matrix with
the lifted link field `z`, at the representatives. -/
theorem chamberDiracC_mul_seam_mulVec (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (z t : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → ℂ)
    {χ : Fin (n + 1) → ℂ} (hχ : ∀ ν, χ ν ≠ 0)
    (ht : ∀ x ν, t (linkEquiv (x, ν)) = if x ν = -1 then χ ν else 1)
    {ψ : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ} (hψ : IsQuasiPeriodic L s χ ψ)
    (a : ((∀ i, ZMod (L i)) × SignedPerm (Fin (n + 1))) × s) :
    (chamberDiracC (cubicProjHom L) γ w ρ M (z * t) *ᵥ
        fun b ↦ ψ ((ZMod.torusLift b.1.1, b.1.2), b.2)) a =
      ∑ᶠ b, chamberDiracC (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ M (coverLinkField L z)
        ((ZMod.torusLift a.1.1, a.1.2), a.2) b * ψ b := by
  have hmv : (chamberDiracC (cubicProjHom L) γ w ρ M (z * t) *ᵥ
      fun b ↦ ψ ((ZMod.torusLift b.1.1, b.1.2), b.2)) a =
      ∑ᶠ b, chamberDiracC (cubicProjHom L) γ w ρ M (z * t) a b *
        ψ ((ZMod.torusLift b.1.1, b.1.2), b.2) := by
    rw [finsum_eq_sum_of_fintype]
    rfl
  rw [hmv, finsum_chamberDiracC_mul, finsum_chamberDiracC_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨⟨t₀, g⟩, α⟩ := a
  have hproj : cubicProjHom L (ZMod.torusLift t₀) = t₀ := funext fun j ↦ by simp [ZMod.torusLift]
  have hsnd : (chamberNeighbor (cubicProjHom L) (t₀, g) i).2 =
      (chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) (ZMod.torusLift t₀, g) i).2 := rfl
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hT := chamberNeighbor_last_fst (cubicProjHom L) (t₀, g)
    have hC := chamberNeighbor_last_fst (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (ZMod.torusLift t₀, g)
    simp only [cubicProjHom_single, AddMonoidHom.id_apply] at hT hC
    simp only [bondPhaseC, ite_true]
    rcases Int.units_eq_one_or (g.left (g.right 0)) with hσ | hσ
    · rw [ite_eq_left hσ, ite_eq_left hσ]
      simp only [hσ, Units.val_one, one_smul] at hT hC
      rw [Pi.mul_apply, coverLinkField_linkEquiv, hproj, ht]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hrep := torusLift_add_single_eq_add_ite L t₀ (g.right 0)
      have hN : chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) (ZMod.torusLift t₀, g)
          (Fin.last (n + 1)) = (ZMod.torusLift t₀ + Pi.single (g.right 0) 1,
            (chamberNeighbor (cubicProjHom L) (t₀, g) (Fin.last (n + 1))).2) :=
        Prod.ext hC hsnd.symm
      rw [hT, hN]
      by_cases hs : t₀ (g.right 0) = -1
      · rw [ite_eq_left hs] at hrep ⊢
        have hψ' := hψ (ZMod.torusLift (t₀ + Pi.single (g.right 0) 1))
          (chamberNeighbor (cubicProjHom L) (t₀, g) (Fin.last (n + 1))).2 β (g.right 0)
        rw [← hrep] at hψ'
        rw [hψ']
        ring
      · rw [ite_eq_right hs, add_zero] at hrep
        rw [ite_eq_right hs, hrep]
        ring
    · have hne : g.left (g.right 0) ≠ 1 := by rw [hσ]; decide
      rw [ite_eq_right hne, ite_eq_right hne]
      simp only [hσ, Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg]
        at hT hC
      rw [Pi.mul_apply, coverLinkField_linkEquiv, cubicProjHom_single, AddMonoidHom.id_apply,
        map_sub, hproj, cubicProjHom_single, ht]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hrep := torusLift_sub_single_eq_sub_ite L t₀ (g.right 0)
      have he : (t₀ - Pi.single (g.right 0) 1 : ∀ i, ZMod (L i)) (g.right 0) = -1 ↔
          t₀ (g.right 0) = 0 := by
        rw [Pi.sub_apply, Pi.single_eq_same, sub_eq_neg_self]
      have hN : chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) (ZMod.torusLift t₀, g)
          (Fin.last (n + 1)) = (ZMod.torusLift t₀ - Pi.single (g.right 0) 1,
            (chamberNeighbor (cubicProjHom L) (t₀, g) (Fin.last (n + 1))).2) :=
        Prod.ext hC hsnd.symm
      rw [hT, hN]
      by_cases hs : t₀ (g.right 0) = 0
      · rw [ite_eq_left (he.2 hs)]
        rw [ite_eq_left hs] at hrep
        have hψ' := hψ.sub L (ZMod.torusLift (t₀ - Pi.single (g.right 0) 1))
          (chamberNeighbor (cubicProjHom L) (t₀, g) (Fin.last (n + 1))).2 β (hχ (g.right 0))
        rw [← hrep] at hψ'
        rw [hψ', mul_inv]
        ring
      · rw [ite_eq_right (mt he.1 hs), mul_one]
        rw [ite_eq_right hs, sub_zero] at hrep
        rw [hrep]
  · have hT := chamberNeighbor_fst_of_ne (cubicProjHom L) (t₀, g) hi
    have hC := chamberNeighbor_fst_of_ne (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (ZMod.torusLift t₀, g) hi
    simp only [bondPhaseC, hi, ite_false]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [show chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) (ZMod.torusLift t₀, g) i =
      (ZMod.torusLift (chamberNeighbor (cubicProjHom L) (t₀, g) i).1,
        (chamberNeighbor (cubicProjHom L) (t₀, g) i).2) from
        Prod.ext (by rw [hC, hT]) hsnd.symm]

/-- **The real boundary characters as a link factor** (`U(1)` link fields): on a
`(-1)^{c {ν}}`-quasi-periodic field `ψ` of the cover, the torus chamber Dirac matrix with the link
field `u · cubicBackground L c`, applied to the restriction `ψ̃(t) = ψ(torusLift t)`, is the row
formula of the cover chamber Dirac matrix with the lifted link field `u`, at the
representatives. -/
theorem chamberDirac_mul_cubicBackground_mulVec (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → Circle)
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    {ψ : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ}
    (hψ : IsQuasiPeriodic L s (characterSign c) ψ)
    (a : ((∀ i, ZMod (L i)) × SignedPerm (Fin (n + 1))) × s) :
    (chamberDirac (cubicProjHom L) γ w ρ M (u * cubicBackground L c) *ᵥ
        fun b ↦ ψ ((ZMod.torusLift b.1.1, b.1.2), b.2)) a =
      ∑ᶠ b, chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ M (coverLinkField L u)
        ((ZMod.torusLift a.1.1, a.1.2), a.2) b * ψ b := by
  have e1 : (fun b ↦ (((u * cubicBackground L c) b : Circle) : ℂ)) =
      (fun b ↦ (u b : ℂ)) * fun b ↦ (cubicBackground L c b : ℂ) := by
    funext b
    simp only [Pi.mul_apply, Circle.coe_mul]
  rw [← chamberDiracC_coe, ← chamberDiracC_coe, e1]
  exact chamberDiracC_mul_seam_mulVec L γ w ρ M _ _ (characterSign_ne_zero c)
    (coe_cubicBackground_linkEquiv L c) hψ a

end AbelianGauge
