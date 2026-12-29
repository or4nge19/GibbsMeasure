/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusSlab
public import GibbsMeasure.Model.AbelianGauge.DualChainAlternate
public import GibbsMeasure.Model.AbelianGauge.ReplacementTorus

/-!
# The fold of `2(K + 1)` slabs along `ℓ₋` of any height on `D'(a, n, n)` at any side

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`,
`eq:sides-slab-norm` (L4272–4277, proof L4297–4308), for the EMPTY slab (`G = 1`): on the
replacement torus `𝕋(Ξ₁; 2kt) = D'(kt, n, n)` of the cubic torus `C(n)` along `ℓ₋ = x₁ - x₂`
(`planeSection_cubicTorus_diagMinus_sup`), the partition function is `Tr (𝔖[1]⋆ 𝔖[1])^k`, `𝔖[1]`
the slab operator of a slab of height `t`. In the fold `C(n) → D'(m/2, n, n)` of
`prop:fold-any-side` (L4496–4503) the empty slab has the height `t = h + s`, `s = n - m`, ODD when
the side `n` is odd; its replacement torus `D'(k₁(h + s), n, n)` is the torus of this file
(`ε = 0` is an even height; the regular slabs, with insertions, are not treated here). An odd slab
height along `ℓ₋` needs the two-class chain of DiagonalMinusFold (the reflected copies start at the
offset `ε`): the levels `x₀ + c_j m`, `c_{2i} = i t`, `c_{2i+1} = i t + b`, `t = 2b + ε`, at the
offsets `0` (even `j`) and `ε` (odd `j`).

* `foldChainClass`, `foldChainOffset`, `diagMinusFoldChain`: the alternating chain; its steps
  `b m`, `(b + ε) m` (`diagMinusFoldChain_sub`), its closing `(K + 1) t m`
  (`diagMinusFoldChain_last_sub`) and its levels `t > 2` apart (`diagMinusFoldChain_gap`).
* `readLinkField_diagCoordSeam_diagMinus_low_add`: the seam of `x₁ - x₂ mod 2a` reads `1` on the
  window of every slab below the closing one (`readLinkField_diagCoordSeam_diagMinus_low` is the
  first slab); `readLinkField_diagTorusBackground_diagMinusFoldChain`: the reads of the background
  of `D'(a, n, n)` on all the slabs of the chain.
* `dualSlabOp_diagMinusFoldChain`: the slab operators of the chain alternate `𝔖[1]`, `𝔖[1]⋆`
  (`dualSlabOp_diagMinus_reflect`, `dualSlabOp_diagMinus_closing`, `dualSlabOp_congr_of_eq`).
* `integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow` ([LP1]
  `eq:sides-slab-norm` for the empty slab, at the torus `D'((K + 1)(2b + ε), n, n)` of every side
  `n`, any parity of `n` and of `t`): `Z_{D'}[1] = Tr ((𝔖[1]⋆ 𝔖[1])^{K+1})`, through
  `integral_photonFermionWeight_eq_tsum_inner_pow_of_alternate` (the assembly
  `…_of_heights` takes the two slab heights as data). The case `K = 0`, `n = 2a` is
  `integral_photonFermionWeight_diagMinus_eq_tsum_inner` with
  `transferOp_dualKernel_diagMinusChain_one`.
* `exists_integral_photonFermionWeight_diagTorus_five_seven_eq_tsum_inner`: the witness at the odd
  side `n = 7` with the odd slab height `5`, on the cross-section of `C(7)`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §4.2 `eq:slab-operator-rules`, `eq:slab-trace`, §10
  `prop:unequal-slabs`, `lem:one-step`, `prop:fold-any-side`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The alternating two-class chain along `ℓ₋` -/

section Chain

/-- **The classes of the alternating chain**: `0` at the even levels, `1` at the odd ones. -/
def foldChainClass (K : ℕ) (j : Fin (2 * K + 2 + 1)) : Fin 2 :=
  if Even (j : ℕ) then 0 else 1

/-- **The positions of the levels of the alternating chain along the normal**, in units of the
normal `m`: `c_{2i} = i (2b + ε)`, `c_{2i+1} = i (2b + ε) + b`. -/
def foldChainOffset (b ε : ℤ) (j : ℕ) : ℤ :=
  ((j / 2 : ℕ) : ℤ) * (2 * b + ε) + ((j % 2 : ℕ) : ℤ) * b

theorem foldChainOffset_two_mul (b ε : ℤ) (i : ℕ) :
    foldChainOffset b ε (2 * i) = i * (2 * b + ε) := by
  have h1 : 2 * i / 2 = i := by omega
  have h2 : 2 * i % 2 = 0 := by omega
  simp only [foldChainOffset, h1, h2, Nat.cast_zero, zero_mul, add_zero]

theorem foldChainOffset_two_mul_add_one (b ε : ℤ) (i : ℕ) :
    foldChainOffset b ε (2 * i + 1) = i * (2 * b + ε) + b := by
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  simp only [foldChainOffset, h1, h2, Nat.cast_one, one_mul]

theorem foldChainOffset_zero (b ε : ℤ) : foldChainOffset b ε 0 = 0 := by
  simpa using foldChainOffset_two_mul b ε 0

/-- **The steps of the alternating chain**: `b` from an even level, `b + ε` from an odd one. -/
theorem foldChainOffset_succ (b ε : ℤ) (j : ℕ) :
    foldChainOffset b ε (j + 1) = foldChainOffset b ε j + if Even j then b else b + ε := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul i), foldChainOffset_two_mul, foldChainOffset_two_mul_add_one]
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one i)),
      foldChainOffset_two_mul_add_one, show 2 * i + 1 + 1 = 2 * (i + 1) by ring,
      foldChainOffset_two_mul]
    push_cast
    ring

theorem twoClassOfs_foldChainClass (ε : ℤ) (K : ℕ) (j : Fin (2 * K + 2 + 1)) :
    twoClassOfs ε (foldChainClass K j) = if Even (j : ℕ) then 0 else ε := by
  unfold foldChainClass
  split_ifs <;> rfl

/-- **The alternating chain closes on its first class**, the last level `2K + 2` being even. -/
theorem foldChainClass_last (K : ℕ) :
    foldChainClass K (Fin.last (2 * K + 2)) = foldChainClass K 0 := by
  unfold foldChainClass
  rw [Fin.val_last, Fin.val_zero, ite_eq_left ⟨K + 1, by ring⟩, ite_eq_left Even.zero]

theorem foldChainClass_castSucc (K : ℕ) (l : Fin (2 * K + 2)) :
    foldChainClass K l.castSucc = if Even (l : ℕ) then 0 else 1 := by
  rw [foldChainClass, Fin.val_castSucc]

/-- **The class of the upper level of the slab `l`**, read through the closing rotation. -/
theorem foldChainClass_finRotate (K : ℕ) (l : Fin (2 * K + 2)) :
    foldChainClass K (finRotate (2 * K + 2) l).castSucc = if Even (l : ℕ) then 1 else 0 := by
  by_cases hl : l = Fin.last (2 * K + 1)
  · subst hl
    have hodd : ¬Even ((Fin.last (2 * K + 1) : Fin (2 * K + 2)) : ℕ) := by
      rw [Fin.val_last]
      exact Nat.not_even_two_mul_add_one K
    rw [finRotate_last, Fin.castSucc_zero, ite_eq_right hodd, foldChainClass, Fin.val_zero,
      ite_eq_left Even.zero]
  · have hv : ((finRotate (2 * K + 2) l).castSucc : ℕ) = l + 1 := by
      rw [Fin.val_castSucc, coe_finRotate_of_ne_last hl]
    rw [foldChainClass, hv]
    by_cases he : Even (l : ℕ)
    · rw [ite_eq_right (fun h ↦ Nat.even_add_one.1 h he), ite_eq_left he]
    · rw [ite_eq_left (Nat.even_add_one.2 he), ite_eq_right he]

variable {S : AddSubgroup (Fin 3 → ℤ)}

/-- **The alternating two-class chain along `ℓ₋`** from `x₀`: the levels `x₀ + c_j m`
(`foldChainOffset`), `2K + 2` slabs of the alternating steps `b m`, `(b + ε) m`. -/
def diagMinusFoldChain (x₀ : PlaneCylinder S) (b ε : ℤ) (K : ℕ) (j : Fin (2 * K + 2 + 1)) :
    PlaneCylinder S :=
  x₀ + foldChainOffset b ε j • planeCylinderHom S diagMinusNormal

theorem diagMinusFoldChain_castSucc (x₀ : PlaneCylinder S) (b ε : ℤ) (K : ℕ)
    (l : Fin (2 * K + 2)) :
    diagMinusFoldChain x₀ b ε K l.castSucc =
      x₀ + foldChainOffset b ε l • planeCylinderHom S diagMinusNormal := by
  rw [diagMinusFoldChain, Fin.val_castSucc]

theorem diagMinusFoldChain_sub (x₀ : PlaneCylinder S) (b ε : ℤ) (K : ℕ) (l : Fin (2 * K + 2)) :
    diagMinusFoldChain x₀ b ε K l.succ - diagMinusFoldChain x₀ b ε K l.castSucc =
      (if Even (l : ℕ) then b else b + ε) • planeCylinderHom S diagMinusNormal := by
  unfold diagMinusFoldChain
  rw [Fin.val_succ, Fin.val_castSucc, foldChainOffset_succ, add_zsmul, ← add_assoc,
    add_sub_cancel_left]

/-- **The alternating chain closes by `(K + 1)(2b + ε) m`.** -/
theorem diagMinusFoldChain_last_sub (x₀ : PlaneCylinder S) (b ε : ℤ) (K : ℕ) :
    diagMinusFoldChain x₀ b ε K (Fin.last (2 * K + 2)) - diagMinusFoldChain x₀ b ε K 0 =
      (((K : ℤ) + 1) * (2 * b + ε)) • planeCylinderHom S diagMinusNormal := by
  unfold diagMinusFoldChain
  rw [Fin.val_last, Fin.val_zero, show 2 * K + 2 = 2 * (K + 1) by ring, foldChainOffset_two_mul,
    foldChainOffset_zero, zero_smul, add_zero, add_sub_cancel_left, Nat.cast_add, Nat.cast_one]

variable (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- **The levels of the alternating chain are `2b + ε > 2` apart** (`b ≥ 2`, `ε ≥ 0`). -/
theorem diagMinusFoldChain_gap (x₀ : PlaneCylinder S) {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (K : ℕ) (j : Fin (2 * K + 2)) :
    planeHeight hS (diagMinusFoldChain x₀ b ε K j.castSucc) +
        twoClassOfs ε (foldChainClass K j.castSucc) + 2 <
      planeHeight hS (diagMinusFoldChain x₀ b ε K j.succ) +
        twoClassOfs ε (foldChainClass K j.succ) := by
  have e' : planeHeight hS (diagMinusFoldChain x₀ b ε K j.succ) -
      planeHeight hS (diagMinusFoldChain x₀ b ε K j.castSucc) =
        planeHeight hS ((if Even (j : ℕ) then b else b + ε) • planeCylinderHom S diagMinusNormal) :=
    by rw [← map_sub, diagMinusFoldChain_sub]
  rw [planeHeight_zsmul_diagMinusNormal hS] at e'
  rw [twoClassOfs_foldChainClass, twoClassOfs_foldChainClass, Fin.val_succ, Fin.val_castSucc]
  by_cases he : Even (j : ℕ)
  · have he' : ¬Even ((j : ℕ) + 1) := fun h ↦ Nat.even_add_one.1 h he
    rw [ite_eq_left he] at e'
    rw [ite_eq_left he, ite_eq_right he']
    linarith
  · have he' : Even ((j : ℕ) + 1) := Nat.even_add_one.2 he
    rw [ite_eq_right he] at e'
    rw [ite_eq_right he, ite_eq_left he']
    linarith

end Chain

/-! ### The diagonal seam below the closing slab -/

section Seam

variable {S Γ : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  {m' : ℕ} (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ 0 - γ 1)

/-- **The diagonal seam is trivial on the window of every slab below the closing one**: from
`[e₁] + c m`, `c ≥ 0`, the links of the window `[o, H]`, `o ≥ 0`, run between the heights
`2c + 1` and `2c + H + 1` of `x₀ - x₁`, below the seam `2m' - 1 → 2m'` (`2c + H + 2 ≤ 2m'`;
`readLinkField_diagCoordSeam_diagMinus_low` is the case `c = 0`, `o = 0`). -/
theorem readLinkField_diagCoordSeam_diagMinus_low_add {c o H : ℤ} (hc : 0 ≤ c) (ho : 0 ≤ o)
    (hH : 2 * c + H + 2 ≤ 2 * m') {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {ℓ : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hℓ : ℓ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H 1) :
    readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1) +
        c • planeCylinderHom S diagMinusNormal) (diagCoordSeam 0 1 hd) ℓ = 1 := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  have hw := planeHeight_of_mem_slabWindowCells_diagMinus hS hℓ
  rw [planeHeight_planeCylinderHom_diagMinus] at hw
  have e1 : (Pi.single 0 1 + c • diagMinusNormal : Fin 3 → ℤ) 0 -
      (Pi.single 0 1 + c • diagMinusNormal : Fin 3 → ℤ) 1 = 2 * c + 1 := by
    simp [diagMinusNormal]
    ring
  rw [← map_zsmul, ← map_add, readLinkField_diagCoordSeam_diagMinus, e1, ite_eq_right_iff]
  rintro (⟨rfl, hk⟩ | ⟨rfl, hk⟩) <;> exfalso <;> simp at hw
  · have := Int.le_of_dvd (by omega) hk
    omega
  · have := Int.le_of_dvd (by omega) hk
    omega

end Seam

/-! ### The reads of the background of `D'(a, n, n)` along the alternating chain -/

section Reads

variable {a n : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

/-- **The reads of the background of `D'(a, n, n)` along the alternating chain**
(`a = (K + 1)(2b + ε)`, `b ≥ 2`, `ε ≥ 0`, any side `n`): on the window of the slab `l` (offsets of
its classes, heights `H₀ = 2b + ε` for even and `H₁ = 2(b + ε)` for odd `l`), from its level `l`,
the background of the characters `-1`, `+1`, `-1` on `a e₋`, `n e₊`, `n e₃` reads the transverse
seam `τ'` (the seam of `x₃` read from `[e₁]`) on every slab below the closing one
(`readLinkField_diagCoordSeam_diagMinus_low_add`) and `τ' · dg` on the closing one, `g` the seam
gauge from the height `H₁ - 1` on (`readLinkField_diagCoordSeam_diagMinus_high`). -/
theorem readLinkField_diagTorusBackground_diagMinusFoldChain {b ε H₀ H₁ : ℤ} {K : ℕ}
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε))
    (hH₀ : H₀ = 2 * b + ε) (hH₁ : H₁ = 2 * (b + ε)) (l : Fin (2 * K + 2))
    {c : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hc : c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      (twoClassOfs ε (foldChainClass K l.castSucc)) (if Even (l : ℕ) then H₀ else H₁) 1) :
    readLinkField (planeProj (le_of_isSection hSec))
        (diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.castSucc)
          (diagTorusBackground a n n 1 0 1) c =
      (if l = Fin.last (2 * K + 1) then
        readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)) *
            gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H₁ - 1))
        else readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n))) c := by
  have hbnd : 0 ≤ 2 * b + ε := by omega
  have hτD : diagTorusBackground a n n 1 0 1 = diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a n n) *
      axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n) := by
    simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
  have htr : ∀ c : ℤ, readLinkField (planeProj (le_of_isSection hSec))
      (planeCylinderHom S (Pi.single 0 1) + c • planeCylinderHom S diagMinusNormal)
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)) =
      readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)) := fun c ↦ by
    rw [← map_zsmul]
    exact readLinkField_add_planeCylinderHom (le_of_isSection hSec)
      (fun x ν ↦ axisCoordSeam_linkEquiv_add _ x (by simp [diagMinusNormal]) ν) _
  rw [hτD, diagMinusFoldChain_castSucc]
  change readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1) +
      foldChainOffset b ε l • planeCylinderHom S diagMinusNormal)
        (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a n n)) c *
    readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1) +
      foldChainOffset b ε l • planeCylinderHom S diagMinusNormal)
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)) c = _
  rw [htr]
  by_cases hl : l = Fin.last (2 * K + 1)
  · have hval : (l : ℕ) = 2 * K + 1 := by rw [hl, Fin.val_last]
    have hodd : ¬Even (l : ℕ) := by
      rw [hval]
      exact Nat.not_even_two_mul_add_one K
    rw [twoClassOfs_foldChainClass, Fin.val_castSucc, ite_eq_right hodd,
      ite_eq_right hodd] at hc
    rw [ite_eq_left hl, hval, foldChainOffset_two_mul_add_one,
      readLinkField_diagCoordSeam_diagMinus_high hS (le_of_isSection hSec)
        (dvd_sub_of_mem_diagTorus a n n)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg K) hbnd) (by omega)) hε
        (by rw [ha, hH₁]; ring) hc]
    exact mul_comm _ _
  · have hval : (l : ℕ) ≠ 2 * K + 1 := fun h ↦ hl (Fin.ext (by rw [h, Fin.val_last]))
    have hlt := l.isLt
    rw [ite_eq_right hl, readLinkField_diagCoordSeam_diagMinus_low_add hS (le_of_isSection hSec)
      (dvd_sub_of_mem_diagTorus a n n) ?_ ?_ ?_ hc, one_mul]
    · unfold foldChainOffset
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hbnd)
        (mul_nonneg (Nat.cast_nonneg _) (by omega))
    · rw [twoClassOfs_foldChainClass]
      split_ifs <;> omega
    · rcases Nat.even_or_odd' (l : ℕ) with ⟨i, hi | hi⟩
      · have hiK : (i : ℤ) ≤ K := by exact_mod_cast (show i ≤ K by omega)
        have hp := mul_le_mul_of_nonneg_right hiK hbnd
        rw [hi, foldChainOffset_two_mul, ite_eq_left (even_two_mul i), hH₀, ha]
        nlinarith
      · have hiK : (i : ℤ) + 1 ≤ K := by exact_mod_cast (show i + 1 ≤ K by omega)
        have hp := mul_le_mul_of_nonneg_right hiK hbnd
        rw [hi, foldChainOffset_two_mul_add_one,
          ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one i)), hH₁, ha]
        nlinarith

end Reads

/-! ### The slab operators along the alternating chain -/

section Ops

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {ε : ℤ}
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

/-- **The slab operators of the alternating chain alternate `𝔖[1]`, `𝔖[1]⋆`** ([LP1]
`eq:slab-operator-rules`, L1719–1724, translation and reflection, with the closing of
`eq:slab-trace`, L1729–1734, along `ℓ₋` at any slab height `2b + ε`): with the data of the slab
`l` of the alternating chain (classes `foldChainClass`, steps `b m`, `(b + ε) m`, heights `H₀`,
`H₁`, the background `τ'` below the closing slab and `τ' · dg` with the closing parity on it) and
the insertion `1`, the dual slab operator is `𝔖[1]` for even `l` and `𝔖[1]⋆` for odd `l`, `𝔖[1]`
the operator of the first slab in `τ'`, for a background `τ'` invariant under the reflection in
the plane `b + ε` (`dualSlabOp_congr_of_eq`, `dualSlabOp_diagMinus_reflect`, `slabReflectIns_one`,
`dualSlabOp_diagMinus_closing`). -/
theorem dualSlabOp_diagMinusFoldChain {b H₀ H₁ : ℤ} {K : ℕ} (hr : 0 < r) (hb : 2 ≤ b)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hg₀ : twoClassOfs ε 0 < H₀)
    (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
    (hg₁ : twoClassOfs ε 1 < H₁) (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε))
    (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε))
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (l : Fin (2 * K + 2))
    (hH : (if Even (l : ℕ) then H₀ else H₁) = planeHeight hS (if Even (l : ℕ) then
      b • planeCylinderHom S diagMinusNormal else (b + ε) • planeCylinderHom S diagMinusNormal) +
        twoClassOfs ε (foldChainClass K (finRotate (2 * K + 2) l).castSucc))
    (hg : twoClassOfs ε (foldChainClass K l.castSucc) < if Even (l : ℕ) then H₀ else H₁) :
    dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) (foldChainClass K l.castSucc)
        (foldChainClass K (finRotate (2 * K + 2) l).castSucc)
        (if Even (l : ℕ) then b • planeCylinderHom S diagMinusNormal
          else (b + ε) • planeCylinderHom S diagMinusNormal) hH hg
        (if l = Fin.last (2 * K + 1) then
          τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H₁ - 1)) else τ')
        (planeSign hS w ρ M (twoClassOfs ε) (foldChainClass K l.castSucc))
        (planeRoot hS w ρ M (twoClassOfs ε) (foldChainClass K (finRotate (2 * K + 2) l).castSucc))
        (if l = Fin.last (2 * K + 1) then fockParity else 1) (fun _ ↦ 1 / 4)
        (fun _ ↦ algebraMap ℂ _ ((1 : ℝ) : ℂ)) =
      if Even (l : ℕ) then dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin
          r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀ τ' (planeSign hS w ρ M (twoClassOfs ε) 0)
          (planeRoot hS w ρ M (twoClassOfs ε) 1) 1 (fun _ ↦ 1 / 4) (fun _ ↦ 1)
        else ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀ τ' (planeSign hS w ρ M (twoClassOfs ε) 0)
          (planeRoot hS w ρ M (twoClassOfs ε) 1) 1 (fun _ ↦ 1 / 4) (fun _ ↦ 1)) := by
  have hrefl := dualSlabOp_diagMinus_reflect hS hfin r w ρ M hr hb hε hε1 rfl rfl hH₀ hg₀ hH₁ hg₁
    hoH hHo τ' hτ' (G := fun _ ↦ 1) (fun _ ↦ measurable_const) (κ := 1 / 4) (CG := 1)
    (by norm_num) zero_le_one (fun D K' ↦ norm_repr_one_mul_le (slabWeight_nonneg (r := r) _ D)
      (by
        rw [abs_one, one_mul, one_mul]
        exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D) K')
  simp only [slabReflectIns_one] at hrefl
  by_cases hl : l = Fin.last (2 * K + 1)
  · have hodd : ¬Even (l : ℕ) := by
      rw [hl, Fin.val_last]
      exact Nat.not_even_two_mul_add_one K
    refine Eq.trans ?_ (ite_eq_right hodd).symm
    refine (dualSlabOp_congr_of_eq (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w
      ρ M (twoClassOfs ε) (c₀ := 1) (c₁ := 0)
      (v₀ := (b + ε) • planeCylinderHom S diagMinusNormal) (H₀ := H₁)
      (by rw [foldChainClass_castSucc, ite_eq_right hodd])
      (by rw [foldChainClass_finRotate, ite_eq_right hodd]) (ite_eq_right hodd)
      (ite_eq_right hodd) _ _ hH₁ hg₁ (ite_eq_left hl) (planeSign hS w ρ M (twoClassOfs ε))
      (planeRoot hS w ρ M (twoClassOfs ε))
      (P := fun _ ↦ if l = Fin.last (2 * K + 1) then fockParity else 1)
      (P₀ := fun _ ↦ fockParity) (fun _ ↦ ite_eq_left hl) (fun _ ↦ 1 / 4)
      (G := fun _ _ _ ↦ algebraMap ℂ _ ((1 : ℝ) : ℂ)) (G₀ := fun _ _ _ ↦ 1)
      (fun _ _ ↦ funext fun _ ↦ by simp only [Complex.ofReal_one, map_one])).trans ?_
    refine (dualSlabOp_diagMinus_closing hS hfin r w ρ M hb hε rfl hH₁ hg₁ τ' (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ (map_one _).symm)).trans ?_
    exact hrefl
  · by_cases he : Even (l : ℕ)
    · refine Eq.trans ?_ (ite_eq_left he).symm
      exact dualSlabOp_congr_of_eq (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w
        ρ M (twoClassOfs ε) (c₀ := 0) (c₁ := 1)
        (v₀ := b • planeCylinderHom S diagMinusNormal) (H₀ := H₀)
        (by rw [foldChainClass_castSucc, ite_eq_left he])
        (by rw [foldChainClass_finRotate, ite_eq_left he]) (ite_eq_left he)
        (ite_eq_left he) _ _ hH₀ hg₀ (ite_eq_right hl) (planeSign hS w ρ M (twoClassOfs ε))
        (planeRoot hS w ρ M (twoClassOfs ε))
        (P := fun _ ↦ if l = Fin.last (2 * K + 1) then fockParity else 1)
        (P₀ := fun _ ↦ 1) (fun _ ↦ ite_eq_right hl) (fun _ ↦ 1 / 4)
        (G := fun _ _ _ ↦ algebraMap ℂ _ ((1 : ℝ) : ℂ)) (G₀ := fun _ _ _ ↦ 1)
        (fun _ _ ↦ funext fun _ ↦ by simp only [Complex.ofReal_one, map_one])
    · refine Eq.trans ?_ (ite_eq_right he).symm
      refine (dualSlabOp_congr_of_eq (planeCylinderHom S) hfin r (normalGamma diagMinusNormal)
        w ρ M (twoClassOfs ε) (c₀ := 1) (c₁ := 0)
        (v₀ := (b + ε) • planeCylinderHom S diagMinusNormal) (H₀ := H₁)
        (by rw [foldChainClass_castSucc, ite_eq_right he])
        (by rw [foldChainClass_finRotate, ite_eq_right he]) (ite_eq_right he)
        (ite_eq_right he) _ _ hH₁ hg₁ (ite_eq_right hl) (planeSign hS w ρ M (twoClassOfs ε))
        (planeRoot hS w ρ M (twoClassOfs ε))
        (P := fun _ ↦ if l = Fin.last (2 * K + 1) then fockParity else 1)
        (P₀ := fun _ ↦ 1) (fun _ ↦ ite_eq_right hl) (fun _ ↦ 1 / 4)
        (G := fun _ _ _ ↦ algebraMap ℂ _ ((1 : ℝ) : ℂ)) (G₀ := fun _ _ _ ↦ 1)
        (fun _ _ ↦ funext fun _ ↦ by simp only [Complex.ofReal_one, map_one])).trans ?_
      exact hrefl

end Ops

/-! ### The fold of the empty slab along `ℓ₋` at any side -/

section FoldTrace

variable {a n : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq (PlaneCylinder S)]
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ j, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) j)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {b ε : ℤ} {H₀ : ℤ}
  (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
  (hg₀ : twoClassOfs ε 0 < H₀)
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

/-- The assembly of `integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow` with
the heights `H₀ = 2b + ε`, `H₁ = 2(b + ε)` of the two slabs and the order of the torus sites given
(the data are discharged there). -/
theorem integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow_of_heights {K : ℕ}
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε))
    {H₁ : ℤ}
    (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
    (hg₁ : twoClassOfs ε 1 < H₁) (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε))
    (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε)) (hH₀' : H₀ = 2 * b + ε) (hH₁' : H₁ = 2 * (b + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c : ℝ) : ℂ) =
      ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun _ ↦ 1)) *
        dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun _ ↦ 1)) ^ (K + 1)) (B i)⟫_ℂ := by
  have hτinv := reflectLinkField_planeSlabRefl_axisCoordSeam_diagMinus hS (le_of_isSection hSec)
    (dvd_two_of_mem_diagTorus a n n) (b + ε) (planeCylinderHom S (Pi.single 0 1))
  have hcl := closing_diagTorus_diagMinus_anySide (a : ℤ) (n : ℤ) (n : ℤ)
  have hlast : diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K
      (Fin.last (2 * K + 2)) - diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K 0 =
        planeCylinderHom S ![(a : ℤ), -(a : ℤ), 0] := by
    rw [diagMinusFoldChain_last_sub, ← ha, ← map_zsmul]
    congr 1
    funext i
    fin_cases i <;> simp [diagMinusNormal]
  have hch := planeProj_chain_of_closing hSec hcl.1 hcl.2 hlast
  have hv : ∀ l : Fin (2 * K + 2),
      diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.succ -
        diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.castSucc =
      if Even (l : ℕ) then b • planeCylinderHom S diagMinusNormal
        else (b + ε) • planeCylinderHom S diagMinusNormal := fun l ↦ by
    rw [diagMinusFoldChain_sub, ite_smul]
  have hH : ∀ l : Fin (2 * K + 2), (if Even (l : ℕ) then H₀ else H₁) =
      planeHeight hS (if Even (l : ℕ) then b • planeCylinderHom S diagMinusNormal
        else (b + ε) • planeCylinderHom S diagMinusNormal) +
      twoClassOfs ε (foldChainClass K (finRotate (2 * K + 2) l).castSucc) := fun l ↦ by
    rw [foldChainClass_finRotate]
    by_cases he : Even (l : ℕ)
    · simp only [he, ↓reduceIte]
      exact hH₀
    · simp only [he, ↓reduceIte]
      exact hH₁
  have hHg : ∀ l : Fin (2 * K + 2),
      twoClassOfs ε (foldChainClass K l.castSucc) < if Even (l : ℕ) then H₀ else H₁ := fun l ↦ by
    rw [foldChainClass_castSucc]
    by_cases he : Even (l : ℕ)
    · simp only [he, ↓reduceIte]
      exact hg₀
    · simp only [he, ↓reduceIte]
      exact hg₁
  refine Eq.trans ?_ (integral_photonFermionWeight_eq_tsum_inner_pow_of_alternate
    (planeCylinderHom S) (planeProj (le_of_isSection hSec)) hfin r (K := K)
    (s := diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K) (twoClassOfs ε)
    (q := foldChainClass K) (normalFrame diagMinusNormal) w ρ M (diagTorusBackground a n n 1 0 1)
    (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε)) hr
    diagMinusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagMinusNormal_dvd_two) (surjective_planeProj _) hch.1
    hch.2 (foldChainClass_last K) (diagMinusFoldChain_gap hS _ hb hε K)
    (fun l ↦ slabCross_diagMinus hS w ρ M hw hρ ε _ _ _)
    (fun μ ↦ isHermitian_conj isHermitian_pauli _ μ) (fun _ ↦ 1 / 4)
    (fun l ↦ if Even (l : ℕ) then b • planeCylinderHom S diagMinusNormal
      else (b + ε) • planeCylinderHom S diagMinusNormal)
    (fun l ↦ if Even (l : ℕ) then H₀ else H₁) hv hH hHg
    (fun l ↦ if l = Fin.last (2 * K + 1) then
      readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)) *
          gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H₁ - 1))
      else readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
    (fun l c hc ↦ readLinkField_diagTorusBackground_diagMinusFoldChain hSec hS hfin hb hε ha
      hH₀' hH₁' l hc)
    (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one ?_
    (G := fun _ ↦ 1) (fun _ ↦ Finset.prod_const_one.symm) _
    (fun l ↦ dualSlabOp_diagMinusFoldChain hS hfin r w ρ M hr hb hε hε1 hH₀ hg₀ hH₁ hg₁ hoH hHo
      _ hτinv l (hH l) (hHg l)) B)
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    exact (photonFermionWeight_normalFrame diagMinusNormal _ _ _ _ _ c).symm.trans
      (mul_one _).symm
  · intro l D
    beta_reduce
    rw [abs_one, one_mul, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D


/-- **The folded partition function of the empty slab along `ℓ₋` is a Schatten norm, at every
side** ([LP1] `eq:sides-slab-norm`, L4272–4277, proof L4297–4308, for the empty slab (`G = 1`) of
the fold `C(n) → D'(m/2, n, n)`, L4496–4503, on its replacement torus `𝕋(Ξ₁; 2(K + 1) t) =
D'((K + 1) t, n, n)`, `t = 2b + ε`, `planeSection_cubicTorus_diagMinus_sup`): for every side `n`
(any parity), every `b ≥ 2` and `ε ∈ {0, 1}` (every slab height `t ≥ 4`, odd included) and every
`K`, on the cylinder of the cross-section `⟨n e₊, n e₃⟩` along `e₁ - e₂`, with `w ≥ 0`, `|ρ| ≤ 1`,
`Z_{D'}[1] = Tr ((𝔖[1]⋆ 𝔖[1])^{K+1})` in every countable Hilbert basis of the dual mirror space,
`𝔖[1]` the dual slab operator of the slab from the level `0` to the level `b m` (offset `ε`) in
the transverse seam `τ'` read from `[e₁]`, in the eigenframe of the normal. Proof: the alternating
chain `diagMinusFoldChain` from `[e₁]` closes on `(K + 1) t e₋`
(`closing_diagTorus_diagMinus_anySide`, `planeProj_chain_of_closing`), the background of `D'`
reads `τ'` below the closing slab and `τ' · dg` on it
(`readLinkField_diagTorusBackground_diagMinusFoldChain`), the slab operators alternate
`𝔖[1]`, `𝔖[1]⋆` (`dualSlabOp_diagMinusFoldChain`), and
`integral_photonFermionWeight_eq_tsum_inner_pow_of_alternate`. -/
theorem integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow {K : ℕ}
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c : ℝ) : ℂ) =
      ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun _ ↦ 1)) *
        dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun _ ↦ 1)) ^ (K + 1)) (B i)⟫_ℂ := by
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hH₀' : H₀ = 2 * b + ε := hH₀.trans (by rw [planeHeight_zsmul_diagMinusNormal hS b]; rfl)
  have hH₁' : planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0 =
      2 * (b + ε) := by
    rw [planeHeight_zsmul_diagMinusNormal hS (b + ε)]
    exact add_zero _
  exact integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow_of_heights hSec hS
    hfin r w ρ M hH₀ hg₀ hb hε hε1 ha rfl
    (by rw [hH₁']; change ε < 2 * (b + ε); omega) (by rw [hH₁']; exact zero_add _)
    (by rw [hH₀']; change 2 * b + ε + ε = _; ring) hH₀' hH₁' hr hw hρ B

end FoldTrace

/-! ### The witness at an odd side -/

section Witness

/-- **The witness at the odd side `n = 7`, with the odd slab height `5`** (`b = 2`, `ε = 1`,
`K = 0`, `a = 5`): on the cylinder of the cross-section of `C(7)` along `ℓ₋` — which is the
cross-section of `D'(5, 7, 7)` (`isSection_cubicTorus_diagMinus_anySide`) — every hypothesis of
`integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow` holds (finite height fibres,
the orders and finite types of the chamber chain, the heights of the two slabs, a countable
Hilbert basis of the dual mirror space), so the partition function of `D'(5, 7, 7)` is
`Tr (𝔖⋆ 𝔖)` for an operator `𝔖` of a Hilbert space with a countable basis. -/
theorem exists_integral_photonFermionWeight_diagTorus_five_seven_eq_tsum_inner
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (ι : Type) (B : HilbertBasis ι ℂ E) (T : E →L[ℂ] E),
      ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ)
          ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ)
            ((7 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 5 7 7 1 0 1) c : ℝ) : ℂ) =
        ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint T * T) ^ (0 + 1)) (B i)⟫_ℂ := by
  classical
  have hSec : ∀ v, v ∈ planeSection (cubicTorus 7) diagMinusNormal ↔
      v ∈ diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 :=
    isSection_cubicTorus_diagMinus_anySide 5 7
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagMinusNormal_dvd_two hSec
  have : Countable (PlaneCylinder (planeSection (cubicTorus 7) diagMinusNormal)) :=
    Quotient.countable
  let _ : Encodable ((PlaneCylinder (planeSection (cubicTorus 7) diagMinusNormal) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) := Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder (planeSection (cubicTorus 7) diagMinusNormal) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagMinusNormal_dvd_two hfin j
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o
      H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) diagMinusNormal_dvd_two hfin o H
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror
    (planeCylinderHom (planeSection (cubicTorus 7) diagMinusNormal)) hfin r (twoClassOfs 1)
    (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs 1 c) ×ₗ Fin 2))
  have hg₀ : twoClassOfs (1 : ℤ) 0 < planeHeight hS ((2 : ℤ) •
      planeCylinderHom (planeSection (cubicTorus 7) diagMinusNormal) diagMinusNormal) +
        twoClassOfs 1 1 := by
    rw [planeHeight_zsmul_diagMinusNormal hS 2]
    change (0 : ℤ) < 2 * 2 + 1
    norm_num
  exact ⟨_, _, _, _, _, B, _, integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow
    hSec hS hfin r w ρ M rfl hg₀ (K := 0) le_rfl zero_le_one le_rfl (by norm_num) hr hw hρ B⟩

end Witness

end AbelianGauge
