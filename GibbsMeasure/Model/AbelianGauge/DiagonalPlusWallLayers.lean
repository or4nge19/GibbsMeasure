/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusWallPairs

/-!
# The fold along `ℓ₊` with slabs of `2p` layers: every height width `h ≥ 1`

[QED3] `eq:slab-chessboard-diagonal` at `𝕋 = D'(n/2, n, n)` (QED3.tex 31a47c5 L2068–2072, proof
L2081–2084, L2140–2143) for every height width `h ≥ 1`. The fold along `ℓ₊` needs slabs of height
`> 2` (the shared chain trace, `norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli`, `1 < j`),
so for `h = 1` the slabs of two layers of DiagonalPlusWallPairs do not suffice. The source's fold
Hölder inequality allows any slab height `h'` of admissible mirrors with `p = 2kh'`
(`prop:slab-fold-holder`, L1940–1988): this file takes `h' = 2p h`, slabs of `2p` layers, whose
copies are the wall copies of the layers (L2023–2030): the translation by one slab is
`(Θ₊ Θ₁⁺)^p`. At the source torus two slabs of `2(k + 1)` layers suffice for every `h`.

* **The copies of the slabs of `2p` layers** (`slabCopy_pow_zero_mul_pow_eq_wallCopy`,
  `mul_slabCopy_pow_mul_inv_mul_pow_eq_wallCopy`, `antidiagShiftAut_mul`,
  `conj_slabCopy_pow_mul_pow_eq_conj_wallCopy`, `prod_plusCopy_multi_eq_prod_conj_wallCopy`): the
  slab `l` carries the layer `i` of the slab `n` to the layer `c(l, i) = 2pl + i` (`l` even) or
  `2pl + 2p - 1 - i` (`l` odd) as the wall copy of the layers (`multiLayer`, `multiCopyEquiv`).
* **The fold Hölder inequality with `2p` layers per slab** (`exists_slabLayers_diagPlus_multi`,
  `norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_multi`; the case `p = 1` is
  `…_pair` of DiagonalPlusLayerPairs) and the exponents (`prod_prod_update_multiCopy_eq_prod_pow`).
* **The arrays** (`norm_chamberFunctional_diagTorus_multiArray_le_wallCopy`, at the source's class
  through `norm_chamberFunctional_diagTorus_wallCopyArray_le`).
* **[QED3, eq:slab-chessboard-diagonal] for every `h ≥ 1`**
  (`norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_multi` at `D'(a, b, 2m)`,
  `norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_pos` at the source torus
  `D'(n/2, n, n)`, `m = n/2 = (k + 1) h ≥ 2`), the offsets `o = (o₋, 1, o₃)`, `o₋ = -1` or
  (`oddMinus`, the chessboard of `D` at `u = e₀`) `0`, `o₃ = -1/2` or (`site`) `0`. NOT the source
  statement in the cells (four offsets; every admissible offset in DiagonalPlusWallOffsets). The
  cubic companion is in
`DiagonalMinusChessboard`; Divergences LP1-GRASSMANN-SLAB.

## References

* [QED3] QED3.tex 31a47c5, §4.3, `prop:slab-fold-holder` (L1940–1988), `eq:slab-cells`
  (L2018–2030), `eq:slab-chessboard-norm` (L2036–2044), `thm:slab-chessboard` (L2045–2072), its
  proof (L2081–2084, L2140–2143).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Finset Matrix CubicalCochain CubicalCell ExteriorAlgebra
  AffineSignedPerm RandomField LatticeGauge

namespace MeasureTheory.GibbsMeasure

/-- **The copies of the slabs of `2p` layers are wall copies of the layers** ([QED3] QED3.tex
31a47c5 L2023–2030, for slabs made of `2p` layers of cells): for the reflections `Θ₀`, `Θ₁` in the
walls `0`, `1` of the layers and the translation `U = (Θ₀ Θ₁)^p` down by `2p` layers (one slab),
`slabCopy U Θ₀ 0 l · Uⁿ` is the wall copy of the layers from `2pn + i` to `2pl + i` (`l` even) or
to `2pl + 2p - 1 - i` (`l` odd), `i < 2p` (`slabCopy_eq_zpow`; the case `p = 1` is
`slabCopy_mul_zero_mul_pow_eq_wallCopy`). -/
theorem slabCopy_pow_zero_mul_pow_eq_wallCopy {G : Type*} [Group G] {Θ₀ Θ₁ : G}
    (h₀ : Θ₀ * Θ₀ = 1) (h₁ : Θ₁ * Θ₁ = 1) (p n l : ℕ) {i : ℕ} (hi : i < 2 * p) :
    slabCopy ((Θ₀ * Θ₁) ^ p) Θ₀ 0 l * ((Θ₀ * Θ₁) ^ p) ^ n =
      wallCopy Θ₀ Θ₁ ((2 * p * n + i : ℕ) : ℤ)
        ((2 * p * l + if Even l then i else 2 * p - 1 - i : ℕ) : ℤ) := by
  have hT : Θ₀ * (Θ₀ * Θ₁) ^ p * Θ₀ = ((Θ₀ * Θ₁) ^ p)⁻¹ := by
    have h := mul_zpow_mul_eq_zpow_neg_mul h₀ h₁ (p : ℤ)
    rw [zpow_natCast, _root_.zpow_neg, zpow_natCast] at h
    rw [h, mul_assoc, h₀, mul_one]
  have e (k : ℤ) : ((Θ₀ * Θ₁) ^ p) ^ k = (Θ₀ * Θ₁) ^ ((p : ℤ) * k) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
  have en : ((Θ₀ * Θ₁) ^ p) ^ n = (Θ₀ * Θ₁) ^ ((p : ℤ) * n) := by
    rw [← e, zpow_natCast]
  rw [slabCopy_eq_zpow h₀ hT, wallCopy, en]
  by_cases hl : Even l
  · have hp : Even (((2 * p * n + i : ℕ) : ℤ) +
        ((2 * p * l + if Even l then i else 2 * p - 1 - i : ℕ) : ℤ)) := by
      rw [ite_eq_left hl]
      exact ⟨p * n + p * l + i, by push_cast; ring⟩
    rw [ite_eq_left (by simpa using hl), ite_eq_left hp, e, ← _root_.zpow_add, ite_eq_left hl]
    congr 1
    have h2 : ((2 * p * n + i : ℕ) : ℤ) - ((2 * p * l + i : ℕ) : ℤ) =
        2 * ((p : ℤ) * n - p * l) := by
      push_cast
      ring
    rw [h2, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring
  · have h1 : ((2 * p - 1 - i : ℕ) : ℤ) = 2 * p - 1 - i := by omega
    have hp : ¬Even (((2 * p * n + i : ℕ) : ℤ) +
        ((2 * p * l + if Even l then i else 2 * p - 1 - i : ℕ) : ℤ)) := by
      rw [ite_eq_right hl, Int.not_even_iff_odd]
      exact ⟨p * n + p * l + p - 1, by push_cast [h1]; ring⟩
    rw [ite_eq_right (by simpa using hl), ite_eq_right hp, e, ite_eq_right hl, mul_assoc,
      mul_zpow_mul_eq_zpow_neg_mul h₀ h₁, ← mul_assoc, ← _root_.zpow_add]
    congr 2
    have h2 : ((2 * p * n + i : ℕ) : ℤ) + ((2 * p * l + (2 * p - 1 - i) : ℕ) : ℤ) + 1 =
        2 * ((p : ℤ) * (n + l + 1)) := by
      push_cast [h1]
      ring
    rw [h2, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring

/-- **The copies of the slabs of `2p` layers conjugated by a commuting element are conjugated wall
copies of the layers**: for `U = (Θ₀ Θ₁)^p` and `S` commuting with `U`,
`S C(U, Θ₀; 0, l) S⁻¹ Uⁿ = S W(2pn + i → 2pl + i') S⁻¹` (`slabCopy_pow_zero_mul_pow_eq_wallCopy`;
the case `p = 1` is `mul_slabCopy_mul_inv_mul_pow_eq_wallCopy`). -/
theorem mul_slabCopy_pow_mul_inv_mul_pow_eq_wallCopy {G : Type*} [Group G] {S U Θ₀ Θ₁ : G}
    {p : ℕ} (hU : (Θ₀ * Θ₁) ^ p = U) (hSU : Commute S U) (h₀ : Θ₀ * Θ₀ = 1) (h₁ : Θ₁ * Θ₁ = 1)
    (n l : ℕ) {i : ℕ} (hi : i < 2 * p) :
    S * slabCopy U Θ₀ 0 l * S⁻¹ * U ^ n =
      S * wallCopy Θ₀ Θ₁ ((2 * p * n + i : ℕ) : ℤ)
        ((2 * p * l + if Even l then i else 2 * p - 1 - i : ℕ) : ℤ) * S⁻¹ := by
  subst hU
  rw [mul_assoc (S * _), ((hSU.pow_right n).inv_left).eq, ← mul_assoc, mul_assoc S,
    slabCopy_pow_zero_mul_pow_eq_wallCopy h₀ h₁ p n l hi]

end MeasureTheory.GibbsMeasure

namespace AbelianGauge

/-! ### The translation by `p` antidiagonal slabs -/

section MulShift

variable (a b c : ℕ) {s : Type*} [Fintype s] [DecidableEq s]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] (r : ℝ)

omit [Fintype s] [DecidableEq s] in
open Classical in
/-- **The translation down by `p` antidiagonal slabs of width `2g` is the `p`-th power of the
translation down by one** (the case `p = 2` is `antidiagShiftAut_two_mul`). -/
theorem antidiagShiftAut_mul (p g : ℕ) :
    antidiagShiftAut a b c s r (p * g) = antidiagShiftAut a b c s r g ^ p := by
  rw [antidiagShiftAut_eq_shiftAut, antidiagShiftAut_eq_shiftAut, shiftAut_pow, ← map_nsmul]
  congr 2
  push_cast
  rw [mul_smul, smul_neg, natCast_zsmul]

end MulShift

/-! ### The layers of the slabs of `2p` layers -/

/-- **The layer `2p l + i` of the slab `l`** of slabs of `2p` layers (`i < 2p`), among the
`2L + 2 = 2p (2K + 2)` layers of a brick: `finProdFinEquiv (l, i) = i + 2p l` (the case `p = 1`
is `pairLayer`). -/
def multiLayer {p K L : ℕ} (hL : L + 1 = 2 * p * (K + 1)) (l : Fin (2 * K + 2))
    (i : Fin (2 * p)) : Fin (2 * L + 2) :=
  finCongr (by rw [show 2 * L + 2 = 2 * (L + 1) by ring, hL]; ring) (finProdFinEquiv (l, i))

theorem multiLayer_val {p K L : ℕ} (hL : L + 1 = 2 * p * (K + 1)) (l : Fin (2 * K + 2))
    (i : Fin (2 * p)) : (multiLayer hL l i : ℕ) = 2 * p * l + i := by
  simp only [multiLayer, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

/-- **The layers of the slabs of `2p` layers enumerate the layers**: `(l, i) ↦ 2p l + i`. -/
def multiLayerEquiv {p K L : ℕ} (hL : L + 1 = 2 * p * (K + 1)) :
    Fin (2 * K + 2) × Fin (2 * p) ≃ Fin (2 * L + 2) :=
  finProdFinEquiv.trans (finCongr (by rw [show 2 * L + 2 = 2 * (L + 1) by ring, hL]; ring))

theorem multiLayerEquiv_apply {p K L : ℕ} (hL : L + 1 = 2 * p * (K + 1))
    (q : Fin (2 * K + 2) × Fin (2 * p)) : multiLayerEquiv hL q = multiLayer hL q.1 q.2 := rfl

/-- **The layer of the slab `l` onto which the copies carry the layer `i` of a slab of `2p`
layers**: `2p l + i` for even `l`, `2p l + 2p - 1 - i` for odd `l` (the reflected copies on the
odd slabs reverse the layers; the case `p = 1` is `pairCopyEquiv`). -/
def multiCopyEquiv {p K L : ℕ} (hL : L + 1 = 2 * p * (K + 1)) :
    Fin (2 * K + 2) × Fin (2 * p) ≃ Fin (2 * L + 2) :=
  (Equiv.prodShear (Equiv.refl _) fun l : Fin (2 * K + 2) ↦
    if Even (l : ℕ) then Equiv.refl (Fin (2 * p)) else Fin.revPerm).trans (multiLayerEquiv hL)

theorem multiCopyEquiv_val {p K L : ℕ} (hL : L + 1 = 2 * p * (K + 1)) (l : Fin (2 * K + 2))
    (i : Fin (2 * p)) :
    (multiCopyEquiv hL (l, i) : ℕ) =
      2 * p * l + if Even (l : ℕ) then (i : ℕ) else 2 * p - 1 - i := by
  simp only [multiCopyEquiv, Equiv.trans_apply, Equiv.prodShear_apply, Equiv.refl_apply,
    multiLayerEquiv_apply, multiLayer_val]
  split_ifs with hl
  · rfl
  · rw [Fin.revPerm_apply, Fin.val_rev]
    omega

/-- **The cells of a brick enumerated by the slabs of `2p` layers**:
`∏_κ f κ = ∏_n ∏_{(i, κ')} f(κ'[1 ↦ 2pn + i])` (`multiLayerEquiv`, `Fin.insertNthEquiv`). -/
theorem prod_eq_prod_multiLayer {p K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 + 1 = 2 * p * (K + 1))
    {M : Type*} [CommMonoid M] (f : (∀ μ, Fin (2 * N μ + 2)) → M) :
    ∏ κ, f κ = ∏ n : Fin (2 * K + 2), ∏ q : (Fin (2 * p) × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2)), f (Fin.insertNth 1 (multiLayer hN n q.1) q.2) :=
  (Fintype.prod_equiv (((Equiv.prodAssoc _ _ _).symm.trans ((multiLayerEquiv hN).prodCongr
    (Equiv.refl _))).trans (Fin.insertNthEquiv (fun μ : Fin 3 ↦ Fin (2 * N μ + 2)) 1))
      (fun q ↦ f (Fin.insertNth 1 (multiLayer hN q.1 q.2.1) q.2.2)) f
      fun _ ↦ rfl).symm.trans (Fintype.prod_prod_type' fun n (q : Fin (2 * p) × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) ↦
          f (Fin.insertNth 1 (multiLayer hN n q.1) q.2))

/-- **The cells of a brick enumerated by the copies of the slabs of `2p` layers**:
`∏_κ f κ = ∏_l ∏_{(i, κ')} f(κ'[1 ↦ c(l, i)])`, `c = multiCopyEquiv`. -/
theorem prod_eq_prod_multiCopy {p K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 + 1 = 2 * p * (K + 1))
    {M : Type*} [CommMonoid M] (f : (∀ μ, Fin (2 * N μ + 2)) → M) :
    ∏ κ, f κ = ∏ l : Fin (2 * K + 2), ∏ q : (Fin (2 * p) × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
        f (Fin.insertNth 1 (multiCopyEquiv hN (l, q.1)) q.2) :=
  (Fintype.prod_equiv (((Equiv.prodAssoc _ _ _).symm.trans ((multiCopyEquiv hN).prodCongr
    (Equiv.refl _))).trans (Fin.insertNthEquiv (fun μ : Fin 3 ↦ Fin (2 * N μ + 2)) 1))
      (fun q ↦ f (Fin.insertNth 1 (multiCopyEquiv hN (q.1, q.2.1)) q.2.2)) f
      fun _ ↦ rfl).symm.trans (Fintype.prod_prod_type' fun l (q : Fin (2 * p) × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) ↦
          f (Fin.insertNth 1 (multiCopyEquiv hN (l, q.1)) q.2))

/-- **The exponents of the arrays of the slabs of `2p` layers**: every cell is the source of
`2K + 2` entries, `∏_n ∏_{κ''} f(κ''[1 ↦ σ_n κ''₁]) = (∏_κ f κ)^{2K+2}`, `σ_n ρ = 2pn + i` for
`ρ = c(l, i)` (`prod_eq_prod_multiCopy`, `prod_eq_prod_multiLayer`). -/
theorem prod_prod_update_multiCopy_eq_prod_pow {p K : ℕ} {N : Fin 3 → ℕ}
    (hN : N 1 + 1 = 2 * p * (K + 1)) {M : Type*} [CommMonoid M]
    (f : (∀ μ, Fin (2 * N μ + 2)) → M) :
    ∏ n : Fin (2 * K + 2), ∏ κ'' : (∀ μ, Fin (2 * N μ + 2)),
      f (Function.update κ'' 1 (multiLayer hN n ((multiCopyEquiv hN).symm (κ'' 1)).2)) =
        (∏ κ, f κ) ^ (2 * K + 2) := by
  have h1 (n : Fin (2 * K + 2)) : ∏ κ'' : (∀ μ, Fin (2 * N μ + 2)),
      f (Function.update κ'' 1 (multiLayer hN n ((multiCopyEquiv hN).symm (κ'' 1)).2)) =
        (∏ q : (Fin (2 * p) × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
          f (Fin.insertNth 1 (multiLayer hN n q.1) q.2)) ^ (2 * K + 2) := by
    rw [prod_eq_prod_multiCopy hN]
    simp only [Fin.insertNth_apply_same, Equiv.symm_apply_apply, Fin.update_insertNth]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [h1]
  rw [Finset.prod_pow, ← prod_eq_prod_multiLayer hN]

/-- **The source cell of the entry `c(l, i)` of the array of the slab `n`** is `κ'[1 ↦ 2pn + i]`. -/
theorem update_insertNth_multiCopy {p K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 + 1 = 2 * p * (K + 1))
    (n l : Fin (2 * K + 2))
    (q : Fin (2 * p) × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) :
    Function.update (Fin.insertNth 1 (multiCopyEquiv hN (l, q.1)) q.2 : ∀ μ, Fin (2 * N μ + 2)) 1
      (multiLayer hN n ((multiCopyEquiv hN).symm
        ((Fin.insertNth 1 (multiCopyEquiv hN (l, q.1)) q.2 : ∀ μ, Fin (2 * N μ + 2)) 1)).2) =
      Fin.insertNth 1 (multiLayer hN n q.1) q.2 := by
  rw [Fin.insertNth_apply_same, Equiv.symm_apply_apply, Fin.update_insertNth]

end AbelianGauge

namespace AbelianGauge

open LatticeGauge

/-! ### The slabs of `2p` layers of open cells along `ℓ₊` on `D(a, b, c)` -/

section PlusLayerMulti

variable {a b c : ℤ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus a b c ∧ diagPlusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hSec in
/-- **The slab insertions of `2p` layers of open cells of the diagonal frame along `ℓ₊` on
`D(a, b, c)`** (the insertions `F_l` of the fold Hölder inequality along `ℓ₊` with the slab height
`h' = 2p h` of [LP1] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1940–1988; a step of the proof of
[QED3, eq:slab-chessboard-diagonal] (L2068–2072), "group the cell integrands into layers" (L2081),
for the operation `D'(n/2, n, n) → D(n/2, n, n)` (L2133–2143); the case `p = 1` is
`exists_slabLayers_diagPlus_pair`): for a base point `x₀`, the brick `0 ≤ κ_μ < 2N_μ + 2`,
`N₁ + 1 = 2p (K + 1)`, of open cells `Q_κ = realCell diagFrame O 2W κ` of width `W > 0`
(`O₁ = 2h(x₀)`) with `(2N₀ + 2) W ≤ 2a`, `b = (2K + 2) j`, `j = p W`, `(2N₂ + 2) W ≤ c`, and
`F_κ ∈ 𝒜(Q_κ)`, the standard slab `[0, H]`, `H = 2j`, read at `x₀ + l v` (`v = j m`) carries the
`2p` layers `2p l + i` (`multiLayer`): there are insertions `F_l` with fermion fields at heights
in `(0, H)`, measurable coefficients and one slab-Gaussian domination, which read at `x₀ + l v` on
every torus with an injective placement are the products of `ι_π F_κ` over the layers
`κ₁ = 2p l + i`, and for every seam gauge `G` equal to `1` below `H` the even product
`∏_κ ι_π F_κ` on `D(a, b, c)` is the ordered product over the slabs of the `F_l`, gauged by `G` on
the last slab. -/
theorem exists_slabLayers_diagPlus_multi [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {j : ℤ} {v : PlaneCylinder S} {H : ℤ} (hv : v = j • planeCylinderHom S diagPlusNormal)
    (hH : H = planeHeight hS v + diagOfs ())
    [Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H)]
    {r : ℝ} [Fact (0 < r)] {p : ℕ} {W : ℤ} (hW0 : 0 < W) (hjW : j = p * W) {N : Fin 3 → ℕ}
    {K : ℕ} (hN : N 1 + 1 = 2 * p * (K + 1)) (ha : (2 * N 0 + 2) * W ≤ 2 * a)
    (hb : b = (2 * K + 2) * j) (hc : (2 * N 2 + 2) * W ≤ c)
    (x₀ : PlaneCylinder S) {O : Fin 3 → ℤ} (ho : O 1 = 2 * planeHeight hS x₀)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * W) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ∃ Fl : Fin (2 * K + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
        ℝ ℤ 1 (diagOfs ()) H →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs ()) H ×ₗ Fin 2 → ℂ),
      (∀ l D, Fl l D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagPlusNormal
        (Fin 2 ⊕ Fin 2) (diagOfs ()) H |
          diagOfs () < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H}) ∧
      (∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
        (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (Fl l D) K) ∧
      (∃ κ CF : ℝ, 0 < κ ∧ 0 ≤ CF ∧ ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
        diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr
          (Fl l D) K‖ *
          slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v
            (diagOfs ()) D ≤
          CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v (diagOfs ())
            D) ∧
      (∀ (l : Fin (2 * K + 2)) {T : Type} [AddCommGroup T] [Fintype T]
        (q : PlaneCylinder S →+ T) (π : (Fin 3 → ℤ) →+ T),
        (∀ x, q (planeCylinderHom S x) = π x) →
        (Function.Injective fun y : chainBlockSite (planeHeight hS) diagPlusNormal
          (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦ (chamberProj q (x₀ + (l : ℕ) • v) y.1.1, y.1.2)) →
        ∀ (A : CubicalCell T (Fin 3) 1 → ℝ) (z : cocycles ℤ (fun i ↦ π (Pi.single i 1)) (1 + 1)),
          ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
            chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj q (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
            (Fl l (readSlab q (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (x₀ + (l : ℕ) • v) (diagOfs ()) H (A, (z : CubicalCell T (Fin 3) (1 + 1) → ℤ)))) =
            (List.ofFn fun i ↦ quotRead π r (F (Fin.insertNth 1 (multiLayer hN l
              ((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
                Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1)
              ((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
                Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).2))
                ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1)).prod) ∧
      ∀ G : PlaneCylinder S → Circle, (∀ x, planeHeight hS x < H → G x = 1) →
      ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → ℝ)
        (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus a b c)) (Pi.single i 1))
          (1 + 1)),
        ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b c)) r (F κ)
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus a b c))
            (Pi.single i 1)) r 1), quotRead_mem_even (hF κ) _ _⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ (((((Fin 3 → ℤ) ⧸ diagTorus a b c) ×
                SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _) =
        (List.ofFn fun l : Fin (2 * K + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
          ((if l = Fin.last (2 * K + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (Matrix.diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal
                (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦ (G y.1.1.1 : ℂ))
              (Matrix.diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal
                (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦ (G y.1.1.1 : ℂ))) (Fl l D)
            else Fl l)
            (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ()) H
                (A, z)))).prod := by
  have hSΓ := le_of_isSection hSec
  have hv2 : planeHeight hS v = 2 * j := by rw [hv]; exact planeHeight_zsmul_diagPlusNormal hS j
  have hH2 : H = 2 * j := by rw [hH, hv2]; simp only [diagOfs, add_zero]
  obtain ⟨κs, hκs⟩ : ∃ κs : Fin (2 * K + 2) → Fin (Fintype.card (Fin (2 * p) × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2))) → ∀ μ, Fin (2 * N μ + 2), ∀ l i, κs l i =
        Fin.insertNth 1 (multiLayer hN l ((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
          Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1)
          ((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
            Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).2 := ⟨_, fun _ _ ↦ rfl⟩
  have hinj : ∀ l, Function.Injective fun i μ ↦ ((κs l i μ : ℕ) : ℤ) := fun l i i' h ↦ by
    have h' : κs l i = κs l i' := funext fun μ ↦ Fin.ext (Nat.cast_inj (R := ℤ).1 (congrFun h μ))
    rw [hκs, hκs] at h'
    obtain ⟨h₁, h₂⟩ := Fin.insertNth_injective2 h'
    have h₃ : (l, ((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1) =
        (l, ((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
          Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i').1) :=
      (multiLayerEquiv hN).injective h₁
    exact (Fintype.equivFin _).symm.injective (Prod.ext (congrArg Prod.snd h₃) h₂)
  have hp0 : (0 : ℤ) < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h] at hN
      omega
    · exact_mod_cast h
  have hj : 0 < j := by rw [hjW]; exact mul_pos hp0 hW0
  have hrow : ∀ l i, ((κs l i 1 : ℕ) : ℤ) = 2 * p * (l : ℕ) +
      (((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1 : ℕ) := fun l i ↦ by
    rw [hκs, Fin.insertNth_apply_same, multiLayer_val]
    push_cast
    ring
  have hκlo : ∀ (l : Fin (2 * K + 2)) i, 2 * planeHeight hS (x₀ + (l : ℕ) • v) ≤
      O 1 + 2 * W * ((κs l i 1 : ℕ) : ℤ) := fun l i ↦ by
    rw [hrow, ho, map_add, map_nsmul, nsmul_eq_mul, hv2, hjW]
    have : (0 : ℤ) ≤ (((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1 : ℕ) := Int.natCast_nonneg _
    nlinarith [mul_nonneg hW0.le this]
  have hκhi : ∀ (l : Fin (2 * K + 2)) i, O 1 + 2 * W * (((κs l i 1 : ℕ) : ℤ) + 1) ≤
      2 * (planeHeight hS (x₀ + (l : ℕ) • v) + H) := fun l i ↦ by
    rw [hrow, ho, map_add, map_nsmul, nsmul_eq_mul, hv2, hH2, hjW]
    have : (((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1 : ℤ) + 1 ≤ 2 * p := by
      have := (((Fintype.equivFin (Fin (2 * p) × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1).isLt
      omega
    nlinarith [mul_nonneg (sub_nonneg.2 this) hW0.le]
  have hbd : ∀ (μ : Fin 3) (κ : Fin (2 * N μ + 2)), 0 ≤ ((κ : ℕ) : ℤ) ∧
      W * (((κ : ℕ) : ℤ) + 1) ≤ (2 * N μ + 2) * W := fun μ κ ↦ by
    have hκ : ((κ : ℕ) : ℤ) + 1 ≤ 2 * N μ + 2 := by have := κ.isLt; omega
    exact ⟨Int.natCast_nonneg _, by nlinarith⟩
  have hb' : b = ((2 * K + 1 : ℕ) + 1) * j := by rw [hb]; push_cast; ring
  have hq : ∀ l : Fin (2 * K + 2), Function.Injective fun y : chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
        (chamberProj (planeProj hSΓ) (x₀ + (l : ℕ) • v) y.1.1, y.1.2) := fun l ↦ by
    subst hv hH
    exact injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2) (planeProj hSΓ) _
      (injOn_chamberProj_diagPlus hSec hS x₀ hj hb' l)
  choose f hfS hfm hfC hfT using fun l : Fin (2 * K + 2) ↦
    exists_slabLayer_diagPlus_of_le hS hfin hSΓ hW0 (x₀ + (l : ℕ) • v) (hinj l) (hκlo l)
    (hκhi l) (fun i ↦ ⟨(hbd 0 _).1, (hbd 0 _).2.trans ha⟩)
    (fun i ↦ ⟨(hbd 2 _).1, (hbd 2 _).2.trans hc⟩) (F := fun i ↦ F (κs l i)) fun i ↦ hF _
  choose C κ hC hκ hfg using hfC
  refine ⟨f, hfS, hfm, ⟨Finset.univ.inf' Finset.univ_nonempty κ, ∑ l, C l,
    (Finset.lt_inf'_iff _).2 fun l _ ↦ hκ l, Finset.sum_nonneg fun l _ ↦ hC l,
      fun l D K ↦ ?_⟩, @fun l T _ _ q π hqp hq' A z ↦ ?_, fun G hG A z ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_right (norm_repr_le_weightedCoeffNorm _ _)
      (slabWeight_nonneg _ D)).trans ((hfg l _ _ D).trans (mul_le_mul
        (Finset.single_le_sum (fun l _ ↦ hC l) (Finset.mem_univ l))
        (slabGauss_le_slabGauss (Finset.inf'_le _ (Finset.mem_univ l)) _ _ D)
        (slabGauss_nonneg _ D) (Finset.sum_nonneg fun l _ ↦ hC l)))
  · rw [hfT l q π hqp hq' A z]
    simp only [hκs]
  · have hreg : ∀ X : (∀ μ, Fin (2 * N μ + 2)) → CliffordAlgebra.even (0 : QuadraticForm ℂ
        ((((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2) → ℂ)), ∏ κ', X κ' = ∏ l, ∏ i, X (κs l i) := fun X ↦
      ((Fintype.prod_equiv (((Equiv.refl _).prodCongr (Fintype.equivFin _).symm).trans
        (((Equiv.prodAssoc _ _ _).symm.trans ((multiLayerEquiv hN).prodCongr
          (Equiv.refl _))).trans (Fin.insertNthEquiv (fun μ : Fin 3 ↦ Fin (2 * N μ + 2)) 1)))
          (fun p ↦ X (κs p.1 p.2)) X fun p ↦ by rw [hκs]; rfl).symm).trans
            (Fintype.prod_prod_type' fun l i ↦ X (κs l i))
    rw [hreg, coe_prod_univ_eq_prod_ofFn]
    congr 1
    refine List.ofFn_inj.2 (funext fun l ↦ ?_)
    have hfΦ := hfT l (planeProj hSΓ) _ (fun x ↦ planeProj_planeCylinderHom hSΓ x) (hq l) A z
    have key : ∀ D, ExteriorAlgebra.map (pairMap
        (Matrix.diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs ()) H ↦ (G y.1.1.1 : ℂ))
        (Matrix.diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs ()) H ↦ (G y.1.1.1 : ℂ))) (f l D) = f l D :=
      fun D ↦ by
        convert map_pairMap_diagonal_eq_self_of_mem_supportAlg (A := {y : chainBlockSite
          (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H |
            diagOfs () < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H})
          (g := fun y ↦ (G y.1.1.1 : ℂ))
          (fun y hy ↦ (congrArg (fun x : Circle ↦ (x : ℂ)) (hG _ hy.2)).trans Circle.coe_one)
          (hfS l D)
    split_ifs
    · dsimp only
      rw [key, hfΦ, coe_prod_univ_eq_prod_ofFn]
    · rw [hfΦ, coe_prod_univ_eq_prod_ofFn]

end PlusLayerMulti

/-! ### The fold Hölder inequality along `ℓ₊` with `2p` layers per slab -/

section PlusMultiHolder

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]

include hSec hfin in
/-- **The fold Hölder inequality along `ℓ₊` with `2p` layers of open cells per slab, with the
arrays of copies on the background of `D`** (a step of the proof of [QED3,
eq:slab-chessboard-diagonal] (QED3.tex 31a47c5 L2068–2072), "group the cell integrands into layers
perpendicular to the first normal, and apply eq:slab-fold-holder" (L2081–2084), for
`D'(n/2, n, n) → D(n/2, n, n)` (L2140–2143), `γ_μ = diag(σ_μ, -σ_μ)` (L744), with the slab height
`h' = 2p h` of `prop:slab-fold-holder` (L1940–1988); the case `p = 1` is
`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_pair`): for a point `x₀` of height
`1`, the brick `0 ≤ κ_μ < 2N_μ + 2`, `N₁ + 1 = 2p (K + 1)`, of open cells
`Q_κ = realCell diagFrame O 2W κ` of width `W > 0` (`O₁ = 2h(x₀)`), `j = p W > 1`,
`(2N₀ + 2) W ≤ 2a`, `b = (2K + 2) j`, `(2N₂ + 2) W ≤ c`, and `F_κ ∈ 𝒜(Q_κ)`, on the slabs of
height `H = 2j` of the layers `2p l + i` (`exists_slabLayers_diagPlus_multi`):

  `‖Z_{D'}[∏_κ ι_π F_κ]‖^{2K+2} ≤ ∏_n ‖Z_D[T_w ∏_l M_{n,l} L_n]‖`,

`L_n = ∏_{i < 2p} ∏_{κ₁ = 2pn + i} ι_π F_κ` the slab `n`, `M_{n,l}` its copy on the slab `l`
(`coe_gaugeAut_plusCopy_apply_of_readSlab`), `w = (b - 1)(e₀ + e₁)`
(`chamberFunctional_diagTorus_shiftAut_eq_gaugeAut_antidiagSeam`); the Pauli fold Hölder
inequality `norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli` at the slab insertions. -/
theorem norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_multi
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] [Fact (0 < r)]
    {j : ℤ} (hj : 1 < j) {p : ℕ} {W : ℤ} (hW0 : 0 < W) (hjW : j = p * W) {v : PlaneCylinder S}
    (hv : v = j • planeCylinderHom S diagPlusNormal)
    {H : ℤ} (hH : H = planeHeight hS v + diagOfs ()) (hoH : diagOfs () + H = 2 * j)
    (hHo : H + diagOfs () = 2 * j) {N : Fin 3 → ℕ} {K : ℕ} (hN : N 1 + 1 = 2 * p * (K + 1))
    (ha : (2 * N 0 + 2) * W ≤ 2 * a) (hb : (b : ℤ) = (2 * K + 2) * j)
    (hc : (2 * N 2 + 2) * W ≤ c) (x₀ : PlaneCylinder S) (hx₀ : planeHeight hS x₀ = 1)
    {O : Fin 3 → ℤ} (ho : O 1 = 2 * planeHeight hS x₀) (ea ec : ℤ) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * W) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (diagTorusBackground a b c ea 0 ec) r
        (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) r
          (F κ) u, quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _))‖ ^ (2 * K + 2) ≤
      ∏ n : Fin (2 * K + 2), ‖chamberFunctional (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground a b c ea 1 ec) r
          (fun u ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ l : Fin (2 * K + 2), (if Even (l : ℕ) then
            shiftAut (planeProj (le_of_isSection hSec) (x₀ + (l : ℕ) • v - (x₀ + (n : ℕ) • v)))
            else shiftAut (planeProj (le_of_isSection hSec) (x₀ + (l : ℕ) • v -
              ((planeRefl diagPlusNormal_dvd_two hS).toFun (x₀ + (n : ℕ) • v) -
                j • planeCylinderHom S diagPlusNormal))) *
              antidiagReflectAut a b c (Fin 2 ⊕ Fin 2)
                (γ := fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) r)
            (fun u' ↦ ∏ q : (Fin (2 * p) × ∀ i : Fin 2,
              Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
              ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) r
                (F (Fin.insertNth 1 (multiLayer hN n q.1) q.2)) u',
                quotRead_mem_even (hF _) _ _⟩))) u :
              ExteriorAlgebra ℂ _))‖ := by
  classical
  let (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H) :=
    @Fintype.ofFinite _ (finite_chainBlockSite diagPlusNormal_dvd_two hfin o H)
  subst hv
  have hj0 : (0 : ℤ) < j := by omega
  have hb1 : 1 ≤ b := by
    have : (1 : ℤ) ≤ b := by rw [hb]; nlinarith
    exact_mod_cast this
  have hb' : (b : ℤ) = (((2 * K + 1 : ℕ) : ℤ) + 1) * j := by rw [hb]; push_cast; ring
  have hinjOn (k : Fin (2 * K + 2)) : Set.InjOn (chamberProj (planeProj (le_of_isSection hSec))
      (x₀ + (k : ℕ) • (j • planeCylinderHom S diagPlusNormal)))
      (stdChamberBlock (planeHeight hS) diagPlusNormal (diagOfs ()) H) := by
    have h := injOn_chamberProj_diagPlus hSec hS x₀ hj0 hb' k
    rwa [← hH] at h
  simp only [chamberFunctional_diagTorus_shiftAut_eq_gaugeAut_antidiagSeam r w ρ M hb1 ea ec]
  refine (exists_slabLayers_diagPlus_multi hSec hS hfin rfl hH hW0 hjW hN ha hb hc x₀ ho hF).elim
    fun Fl hFl ↦ ?_
  refine hFl.2.2.1.elim fun κ h ↦ h.elim fun CF hCF ↦ ?_
  refine norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli hSec hS hfin r w ρ M hj hb x₀ rfl hH
    ea ec Fact.out hw hρ hx₀ hoH hHo hFl.2.1 hCF.1 hCF.2.1 hCF.2.2 (fun A z ↦
      (hFl.2.2.2.2 1 (fun _ _ ↦ rfl) A z).trans
        (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_)))) (fun n A z ↦ ?_)
  · split_ifs
    · refine congrArg _ ?_
      convert map_pairMap_diagonal_eq_self_of_mem_supportAlg (A := {y : chainBlockSite
        (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H |
          diagOfs () < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H})
        (g := fun y ↦ (((1 : PlaneCylinder S → Circle) y.1.1.1 : Circle) : ℂ))
        (fun _ _ ↦ Circle.coe_one) (hFl.1 l _)
    · rfl
  rw [map_prod, Finset.prod_apply, ← List.prod_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
  refine coe_gaugeAut_plusCopy_apply_of_readSlab hSec hS hfin r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hj rfl hH hoH hHo hb x₀ hx₀ (hFl.1 n) n l
    (fun A' z' ↦ ?_) A z
  refine Eq.trans ?_ (hFl.2.2.2.1 n (planeProj (le_of_isSection hSec)) (QuotientAddGroup.mk' _)
    (fun _ ↦ rfl) (injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2) _ _ (hinjOn n)) A' z').symm
  beta_reduce
  rw [← Equiv.prod_comp (Fintype.equivFin _).symm, ← List.prod_ofFn, SubmonoidClass.coe_list_prod,
    List.map_ofFn]
  rfl

end PlusMultiHolder

/-! ### The slabs of `2p` layers as wall copies of the layers -/

section WallMulti

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The copy of a slab of `2p` layers on the slab `l` acts on its layer `i` as the wall copy of
the layers** from the layer `2pn + i` to the layer `c(l, i)` (`multiCopyEquiv`), every width `H`:
with `S = T_{e₀}`, the translation by one slab `antidiagShiftAut (pH) = (Θ₊ Θ₁⁺)^p` for
`v₁₀ + v₁₁ = H` (`antidiagShiftAut_mul`, `diagTorusFrameReflect_one_mul_reflectOne`), so
`S C(T, Θ₊; 0, l) S⁻¹ Tⁿ = S W(2pn + i → c(l, i)) S⁻¹`
(`MeasureTheory.GibbsMeasure.mul_slabCopy_pow_mul_inv_mul_pow_eq_wallCopy`; the case `p = 1` is
`conj_slabCopy_mul_pow_eq_conj_wallCopy`). -/
theorem conj_slabCopy_pow_mul_pow_eq_conj_wallCopy {v : Fin 3 → Fin 3 → ℤ} {H p : ℕ}
    (hv : v 1 0 + v 1 1 = H) {K L : ℕ} (hL : L + 1 = 2 * p * (K + 1)) (n l : Fin (2 * K + 2))
    (i : Fin (2 * p)) :
    (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (p * H))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r (p * H) ^ (n : ℕ)
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) =
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1)
              ((multiLayer hL n i : ℕ) : ℤ)
          ((multiCopyEquiv hL (l, i) : ℕ) : ℤ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) := by
  have hcomm' (u u' : Fin 3 → ℤ) : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u))
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u')) := by
    change _ * _ = _ * _
    rw [shiftAut_mul, shiftAut_mul,
      add_comm (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)]
  have hcomm : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))
      (antidiagShiftAut a b (2 * m) s r (p * H)) := (hcomm' _ _).inv_right
  have hU : (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1 *
      diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ^ p =
      antidiagShiftAut a b (2 * m) s r (p * H) :=
    (congrArg (· ^ p) (diagTorusFrameReflect_one_mul_reflectOne (site := site)
        (oddMinus := oddMinus) a b m r hγ hγγ
        hv)).trans
      (antidiagShiftAut_mul a b (2 * m) r p H).symm
  rw [multiLayer_val, multiCopyEquiv_val]
  exact MeasureTheory.GibbsMeasure.mul_slabCopy_pow_mul_inv_mul_pow_eq_wallCopy
    (G := type_of% (antidiagShiftAut a b (2 * m) s r (p * H))) hU hcomm
    (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) 1)
    (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
      (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) 1))
          (n : ℕ) (l : ℕ) i.isLt

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The array of a slab of `2p` layers is an array of conjugated wall copies of the cells**
(QED3.tex 31a47c5 L2082–2084, for the slabs of height `h' = 2p h`, every width `h`; the case
`p = 1` is `prod_plusCopy_pair_eq_prod_conj_wallCopy`): for the copies
`M_{n,l} = S C(T, Θ₊; 0, l) S⁻¹ Tⁿ` of the slab `n`, `T = antidiagShiftAut (pH)`,

  `∏_l M_{n,l} ∏_{(i, κ')} G(κ'[1 ↦ 2pn + i])`
  `  = ∏_{κ''} S W(σ_n κ''₁ → κ''₁) S⁻¹ G(κ''[1 ↦ σ_n κ''₁])`,

`σ_n (c(l, i)) = 2pn + i` (`conj_slabCopy_pow_mul_pow_eq_conj_wallCopy`,
`prod_eq_prod_multiCopy`). -/
theorem prod_plusCopy_multi_eq_prod_conj_wallCopy {v : Fin 3 → Fin 3 → ℤ} {H p : ℕ}
    (hv : v 1 0 + v 1 1 = H) {K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 + 1 = 2 * p * (K + 1))
    (n : Fin (2 * K + 2))
    (G : (∀ μ, Fin (2 * N μ + 2)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    ∏ l : Fin (2 * K + 2), (shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (p * H))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r (p * H) ^ (n : ℕ)
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
        (fun u ↦ ∏ q : (Fin (2 * p) × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
          G (Fin.insertNth 1 (multiLayer hN n q.1) q.2) u) =
      ∏ κ'' : (∀ μ, Fin (2 * N μ + 2)),
        (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1)
          ((multiLayer hN n ((multiCopyEquiv hN).symm (κ'' 1)).2 : ℕ) : ℤ) ((κ'' 1 : ℕ) : ℤ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 (multiLayer hN n ((multiCopyEquiv hN).symm (κ'' 1)).2))) := by
  have e (Mx : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) :
      Mx (fun u ↦ ∏ q : (Fin (2 * p) × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
        G (Fin.insertNth 1 (multiLayer hN n q.1) q.2) u) =
        ∏ q : (Fin (2 * p) × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
          Mx (G (Fin.insertNth 1 (multiLayer hN n q.1) q.2)) :=
    (congrArg Mx (Finset.prod_fn Finset.univ fun q : (Fin (2 * p) × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) ↦
        G (Fin.insertNth 1 (multiLayer hN n q.1) q.2)).symm).trans (map_prod Mx _ _)
  refine (Finset.prod_congr rfl fun l _ ↦ e _).trans
    (Eq.trans ?_ (prod_eq_prod_multiCopy hN _).symm)
  refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
  have h1 : ((Fin.insertNth 1 (multiCopyEquiv hN (l, q.1)) q.2 : ∀ μ, Fin (2 * N μ + 2)) 1 : ℕ) =
      (multiCopyEquiv hN (l, q.1) : ℕ) := by rw [Fin.insertNth_apply_same]
  have h2 : (multiLayer hN n ((multiCopyEquiv hN).symm
      ((Fin.insertNth 1 (multiCopyEquiv hN (l, q.1)) q.2 : ∀ μ, Fin (2 * N μ + 2)) 1)).2 : ℕ) =
      (multiLayer hN n q.1 : ℕ) := by rw [Fin.insertNth_apply_same, Equiv.symm_apply_apply]
  refine (DFunLike.congr_fun
    (conj_slabCopy_pow_mul_pow_eq_conj_wallCopy (site := site)
        (oddMinus := oddMinus) a b m r hγ hγγ hv hN n l q.1)
        _).trans ?_
  rw [update_insertNth_multiCopy hN n l q, h1, h2]

open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of a slab of `2p` layers at the source's class, every
width** (a step of the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5 L2081–2084,
"apply the same inequality to each such array", for the slabs of height `h' = 2p h`; the case
`p = 1` is `norm_chamberFunctional_diagTorus_pairArray_le_wallCopy`): for the cell integrands
`G_κ = ι F_κ`, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)`, `Q_κ` the open cells of the diagonal frame with doubled
offsets `O = (-2, 2, -1)` or (`oddMinus`) `(0, 2, -1)` (`site`: `O₂ = 0`) and width `H`, on the
brick
`0 ≤ κ_μ < 2N_μ + 2`, `N₁ + 1 = 2p (K + 1)`, and the array of the slab `n`,
`Y_n = ∏_l M_{n,l} ∏_{(i, κ')} G(κ'[1 ↦ 2pn + i])`, at `T_w` on `τ_D` (`u = e₁` or (`oddMinus`)
`u = e₀`):

  `|Z_D[T_w Y_n]| ≤ ∏_{κ''} Z^u[Fold G_{κ''[1 ↦ σ_n κ''₁]}]^{1/N}` in `ℂ`,

the folds with the wall copies (`prod_plusCopy_multi_eq_prod_conj_wallCopy`,
`norm_chamberFunctional_diagTorus_wallCopyArray_le`). -/
theorem norm_chamberFunctional_diagTorus_multiArray_le_wallCopy
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] {H p K : ℕ} {N : Fin 3 → ℕ}
    (hN : N 1 + 1 = 2 * p * (K + 1)) (ha : a = (N 0 + 1) * H) (hb : b = (N 1 + 1) * H)
    (hm : m = (N 2 + 1) * H) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) {Γ : (∀ i, Fin (2 * N i + 2)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H : ℤ))
          fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i + 2)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c)
    (n : Fin (2 * K + 2)) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r
          (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ l : Fin (2 * K + 2), (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (p * H))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹ *
              antidiagShiftAut a b (2 * m) s r (p * H) ^ (n : ℕ)
                : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (fun u ↦ ∏ q : (Fin (2 * p) × ∀ i : Fin 2,
                Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
                G (Fin.insertNth 1 (multiLayer hN n q.1) q.2) u))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i + 2)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) x)))
          (Function.update κ'' 1 (multiLayer hN n ((multiCopyEquiv hN).symm (κ'' 1)).2))
          (G (Function.update κ'' 1 (multiLayer hN n ((multiCopyEquiv hN).symm (κ'' 1)).2))) κ')
            q : _)) ^ (1 / ((∏ i, (2 * N i + 2) : ℕ) : ℂ)) := by
  rw [prod_plusCopy_multi_eq_prod_conj_wallCopy (site := site) (oddMinus := oddMinus) a b m r hγ hγγ
    (v := ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]]) (H := H) (by simp) hN n G]
  exact norm_chamberFunctional_diagTorus_wallCopyArray_le (site := site)
      (oddMinus := oddMinus) a b m (fun i ↦ N i + 1) r
      hγ hγγ ha hb
    hm hw hρ M hr hF (fun κ'' ↦ multiLayer hN n ((multiCopyEquiv hN).symm (κ'' 1)).2) G hG

end WallMulti

/-! ### `eq:slab-chessboard-diagonal` at `D'(a, b, 2m)` for every height width `h ≥ 1` -/

section WallMultiChessboard

open MeasureTheory.GibbsMeasure (slabCopy cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

variable {a b m : ℕ} {site oddMinus : Bool} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] (r : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [NeZero a] [NeZero b] [NeZero m]

open Classical in
open scoped ComplexOrder in
include hSec hfin in
/-- **The chessboard estimate of `D'(a, b, 2m)` by the seminorms of `D(a, b, 2m)` for every height
width `h ≥ 1`** ([QED3] `eq:slab-chessboard-diagonal`, QED3.tex 31a47c5 L2068–2072, at `𝕋 = D'`,
for the rectangular diagonal tori `a = (N₀ + 1) h`, `b = (N₁ + 1) h`, `2m = 2(N₂ + 1) h`,
`N₁ + 1 = 2p (K + 1)`, with `γ_μ = diag(σ_μ, -σ_μ)` (L744); proof L2081–2084, L2140–2143, with
the slab height `h' = 2p h > 2` of `prop:slab-fold-holder` (L1940–1988) and the copies of the
reflections in the walls (L2023–2030); the case `p = 1` is
`norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_pair`): for the cell integrands
`G_κ = ι F_κ` of the source's class, `F_κ ∈ 𝒜(Q_κ)` (`eq:slab-admissible-product` L1552–1565),
`Q_κ` the open cells of the diagonal frame (`eq:slab-cells` L2018–2023) with the offsets
`o = (o₋, 1, o₃)`, `o₋ = -1` or (`oddMinus`) `0`, `o₃ = -1/2` or (`site`) `0` (doubled
`(2o₋, 2, 2o₃)`) and width `h`, `0 ≤ κ_a < 2N_a + 2`,

  `|Z_{D'}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_D`,  `‖G‖_D = Z_D[Fold_D G]^{1/N}`, `N = ∏_a (2N_a + 2)`,

`Z_{D'}` on `τ_D(1, 0, 1)` (`χ(b e₊) = +1`), `Z_D` on `τ_{-u}^* τ_D(1, 1, 1)`, `u = e₁` or
(`oddMinus`, the chessboard of `D` with the walls of `ℓ₋` at `-1 + h ℤ`) `u = e₀`, with the folds of
the wall copies of the cells (`eq:slab-chessboard-norm` L2036–2041; `V₀ = V₁` the translation by
`h e₀`, `V₂` by `h e₂`): the fold along `ℓ₊` with `2p` layers per slab
(`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_multi`), its copies read as
conjugated wall copies of the layers (`prod_plusCopy_multi_eq_prod_conj_wallCopy`), the chessboard
of `D` of each array (`norm_chamberFunctional_diagTorus_multiArray_le_wallCopy`), the exponents
(`prod_prod_update_multiCopy_eq_prod_pow`) and the nonnegative folds
(`chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_admissible`). NOT the
source statement in the cells: four offsets (every admissible offset in DiagonalPlusWallOffsets,
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_admissible_offset`). -/
theorem norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_multi [Fact (0 < r)]
    {H p : ℕ} (hH : 0 < H) (hpH : 1 < p * H) {N : Fin 3 → ℕ} {K : ℕ}
    (hN : N 1 + 1 = 2 * p * (K + 1)) (ha : a = (N 0 + 1) * H) (hb : b = (N 1 + 1) * H)
    (hm : m = (N 2 + 1) * H) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H : ℤ))
          fun μ ↦
          ((κ μ : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 0 1) r
        (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) u,
          quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) x))) κ
          (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u,
            quotRead_mem_even (hF κ) _ _⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * N i + 2) : ℕ) : ℂ)) := by
  have hj' : (1 : ℤ) < ((p * H : ℕ) : ℤ) := by exact_mod_cast hpH
  have hW0 : (0 : ℤ) < ((H : ℕ) : ℤ) := by exact_mod_cast hH
  have hjW : ((p * H : ℕ) : ℤ) = p * ((H : ℕ) : ℤ) := by push_cast; ring
  have hx₀ : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 := by
    rw [planeHeight_planeCylinderHom_diagPlus]
    simp
  have hH' : 2 * ((p * H : ℕ) : ℤ) =
      planeHeight hS (((p * H : ℕ) : ℤ) • planeCylinderHom S diagPlusNormal) + diagOfs () := by
    rw [planeHeight_zsmul_diagPlusNormal]
    simp [diagOfs]
  have hoH : diagOfs () + 2 * ((p * H : ℕ) : ℤ) = 2 * ((p * H : ℕ) : ℤ) := by simp [diagOfs]
  have hHo : 2 * ((p * H : ℕ) : ℤ) + diagOfs () = 2 * ((p * H : ℕ) : ℤ) := by simp [diagOfs]
  have ha' : (2 * (N 0 : ℤ) + 2) * ((H : ℕ) : ℤ) ≤ 2 * (a : ℤ) :=
    le_of_eq (by rw [ha]; push_cast; ring)
  have hb' : (b : ℤ) = (2 * (K : ℤ) + 2) * ((p * H : ℕ) : ℤ) := by
    have hN' : ((N 1 : ℕ) : ℤ) + 1 = 2 * p * (K + 1) := by exact_mod_cast hN
    rw [hb]
    push_cast
    linear_combination (H : ℤ) * hN'
  have hc' : (2 * (N 2 : ℤ) + 2) * ((H : ℕ) : ℤ) ≤ ((2 * m : ℕ) : ℤ) :=
    le_of_eq (by rw [hm]; push_cast; ring)
  have ho : (![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] : Fin 3 → ℤ) 1 =
      2 * planeHeight hS (planeCylinderHom S (Pi.single 0 1)) := by
    rw [hx₀]; norm_num
  have hfold := norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_multi hSec hS hfin r
    w ρ M hj' hW0 hjW rfl hH' hoH hHo hN ha' hb' hc' (planeCylinderHom S (Pi.single 0 1)) hx₀ ho
    1 1 hw hρ hF
  have hO (i : Fin 3) :
      (![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] : Fin 3 → ℤ) i =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt (diagFrame i)
          (bif oddMinus then Pi.single 0 1 else Pi.single 1 1) := by
    have h := offset_add_two_mul_dotInt_diagFrame_neg_kind (site := site) (oddMinus := oddMinus) i
    simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h ⊢
    linarith
  have hnn (κ : ∀ μ, Fin (2 * N μ + 2)) :=
    chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_admissible
        (site := site) (oddMinus := oddMinus) a b m
      (fun i ↦ N i + 1) r isHermitian_fromBlocks_pauli
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ha hb hm hw hρ M Fact.out
      (bif oddMinus then Pi.single 0 1 else Pi.single 1 1) hO hF (fun κ u ↦ ⟨quotRead
      (QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩)
      (fun _ _ ↦ rfl) κ
  refine Complex.ofReal_le_prod_cpow_one_div_of_pow_le (norm_nonneg _) hnn
    (by omega : 2 * K + 2 ≠ 0) ?_
  refine hfold.trans ((Finset.prod_le_prod₀ (fun n _ ↦ norm_nonneg _) fun n _ ↦ ?_).trans_eq
    (prod_prod_update_multiCopy_eq_prod_pow hN _))
  simp only [plusCopy_eq_slabCopy hSec hS r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (g := p * H)
    (v := ((p * H : ℕ) : ℤ) • planeCylinderHom S diagPlusNormal) rfl]
  exact Complex.le_prod_rpow_re_of_ofReal_le_prod_cpow (fun κ'' ↦ hnn _)
    (norm_chamberFunctional_diagTorus_multiArray_le_wallCopy (site := site)
        (oddMinus := oddMinus) a b m r
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hN ha hb hm
      hw hρ M Fact.out hF (fun κ u ↦ ⟨quotRead (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩)
      (fun _ _ ↦ rfl) n)

end WallMultiChessboard

/-! ### `eq:slab-chessboard-diagonal` at the source torus `D'(n/2, n, n)` for every `h ≥ 1` -/

section WallMultiSource

variable {site oddMinus : Bool}

open MeasureTheory.GibbsMeasure (slabCopy cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-diagonal] at `𝕋 = D'(n/2, n, n)` for every height width `h ≥ 1`**
(QED3.tex 31a47c5 L2068–2072, proof L2081–2084, L2140–2143; `γ_μ = diag(σ_μ, -σ_μ)`, L744): for
`n = 2m ∈ 2hℤ`, `m = (k + 1) h ≥ 2` (the source's `n ≥ 8` gives `m ≥ 4`), the cells `Q_κ` of the
diagonal frame with the offsets `o = (o₋, 1, o₃)`, `o₋ = -1` or (`oddMinus`) `0`, `o₃ = -1/2`
or (`site`) `0`, and width `h`, represented by `0 ≤ κ₁ < n/h`, `0 ≤ κ₂ < 2n/h`,
`0 ≤ κ₃ < n/h` (L2066–2067), and `G_κ = ι F_κ`, `F_κ ∈ 𝒜(Q_κ)`,

  `|Z_{D'(n/2, n, n)}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_{D(n/2, n, n)}`,

the seminorms with the folds of the source's copies (the reflections in the walls, L2023–2030).
`norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_multi` at `N = (k, 2k + 1, k)`, two
slabs of `2(k + 1)` layers along `ℓ₊` (`p = k + 1`, `K = 0`, slab height `2m > 2`), its hypotheses
witnessed at `D(m, 2m, 2m)`: the section `planeSection D (e₀ + e₁)` (`mem_planeSection`), the
finite fibres of its heights (`finite_planeHeight_preimage`). The case `h ≥ 2` is also
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy` (slabs of two layers). NOT the source
statement in the cells (four offsets; every admissible offset:
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_admissible_offset`). The cubic
companion is in `DiagonalMinusChessboard`. -/
theorem norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_pos {m H k : ℕ} (hH : 0 < H)
    (hm : m = (k + 1) * H) (hm1 : 1 < m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))] (r : ℝ)
    [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H : ℤ))
          fun μ ↦
          ((κ μ : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground m (2 * m) (2 * m) 1 0 1) r
        (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) u,
          quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
              SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) :
            ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))
                  (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))
                    (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) x))) κ
          (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  have hSec : ∀ v, v ∈ planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      diagPlusNormal ↔ v ∈ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ) ∧
        diagPlusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  exact norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_multi (site := site)
      (oddMinus := oddMinus) hSec
    (dotProduct_eq_zero_of_isSection hSec)
    (finite_planeHeight_preimage diagPlusNormal_dvd_two hSec) r hH (p := k + 1)
    (by rw [← hm]; exact hm1) (N := ![k, 2 * k + 1, k]) (K := 0)
    (by change 2 * k + 1 + 1 = 2 * (k + 1) * (0 + 1); ring) (by exact hm)
    (by rw [hm]; change 2 * ((k + 1) * H) = (2 * k + 1 + 1) * H; ring)
    (by exact hm) hw hρ M hF

end WallMultiSource

end AbelianGauge
