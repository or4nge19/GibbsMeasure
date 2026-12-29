/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleTruncation
public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusDictionary

/-!
# The chessboard of `D(a, b, 2m)` at the source's class `𝒜(Q_κ)`

The chessboard estimates of the diagonal frame (DiagonalSlabReflection) are proved for insertions
local in the open cells with bounded coefficients (`DiagTorusCellLocal`), while the source's cell
integrands `G_κ ∈ 𝒜(Q_κ)` ([QED3] `eq:slab-admissible-product`, QED3.tex 31a47c5 L1552–1565) have
box factors of growth `e^{(1/2 - ε) ∑ (dÂ)²}` (`eq:slab-box-growth`, L1484–1487). This file
passes the chessboard to the source's class through the truncations `F^{(R)}` of
AdmissibleTruncation and dominated convergence.

* **The truncations are cell-local** (`diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc`): for
  `F ∈ 𝒜_Γ(Q_κ)`, `Q_κ` the open cell `κ` of the diagonal frame with doubled offsets `O` and doubled
  width `2H` (`eq:slab-cells`, L2018–2023), the evaluation of `F^{(R)}` on `D(a, b, 2m)`, translated
  by `v` with `O + 2 ℓ(v) = (0, 0, -1)`, is local in the open cell `κ mod 2N` of the frame.
* **The representatives** (`eq_of_mk_site_eq_of_mem_cellsIn_realCell_diagFrame`,
  `injOn_torusCell_cellsIn_realCell_diagFrame`): the cells of the representative open cells
  `0 ≤ κᵢ < 2Nᵢ` inject into the torus (L2066–2072); distinct open cells of the frame of
  `D(a, b, 2m)` are disjoint (`disjoint_diagTorusCellCells`).
* **The growth class** (`AffineSignedPerm.IsGrowthIns`, `DiagTorusCellGrowth`): coefficient norm at
  most `C e^{k ∑_{σ ∈ W} F_σ²}`; carried by the translations and reflections
  (`IsGrowthIns.shiftAut`, `IsGrowthIns.reflectAut`) and by the source's copies of the frame
  (`isGrowthIns_diagTorus_cellMove_slabCopy`, L2025–2030); the source's cell integrands are in it
  (`exists_isGrowthIns_shiftAut_quotRead`).
* **The copies act on scalar factors by a pullback** (`AffineSignedPerm.IsScalarPullback`,
  `isScalarPullback_cellMove_slabCopy`), so the copies of the truncations are dominated by the
  copies of the integrand; the folds converge (`tendsto_chamberFunctional_prod_cellMove_slabCopy`).
* **The chessboard of `D(a, b, 2m)` beyond the bounded class**
  (`norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth`, the class with local
  truncations, closed under the copies) and **at the source's class**
  (`norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_admissible`, `G_κ = ι F_κ`,
  `F_κ ∈ 𝒜(Q_κ)`): `eq:slab-chessboard-rectangular` (L2047–2052) on `D(a, b, 2m)` with the cells
  of the bounded version (NOT the source statement in the cells; Divergences LP1-GRASSMANN-SLAB).

Owed (Divergences LP1-GRASSMANN-SLAB, D+3 I2d): `eq:slab-chessboard-diagonal` (L2068–2072) at
`D'(n/2, n, n)`, the composition of the fold along `ℓ₊` (DiagonalPlusDictionary) with this
chessboard applied to its arrays of copies.

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-box-growth` (L1484–1487), `eq:slab-admissible-product`
  (L1552–1565), `eq:slab-cells` (L2018–2023), `eq:slab-chessboard-norm` (L2036–2044),
  `thm:slab-chessboard` (L2045–2072).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology CubicalCochain CubicalCell ExteriorAlgebra AffineSignedPerm
  RandomField

namespace AbelianGauge

/-! ### The truncations of the admissible products are cell-local -/

section CellLocal

variable {a b m : ℕ} {g N : Fin 3 → ℕ} {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

omit [DecidableEq s] in
/-- **The translate of the box of an open cell is a frame cell**: if `O + 2 ℓ(v) = A`, the
translation by `v` carries the cells of the box of the open cell `κ` with doubled offsets `O` and
doubled width `W` into the open cell `κ` with doubled offsets `A`. -/
theorem add_site_mem_frameCell_of_mem_boxCells {O A : Fin 3 → ℤ} {v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * dotInt (diagFrame i) v = A i) (W : ℤ) (κ : Fin 3 → ℤ) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ boxCells diagFrame (fun i ↦ O i + W * κ i) (fun i ↦ O i + W * (κ i + 1)) k) :
    (⟨c.site + v, c.dirs⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) k) ∈ frameCell diagFrame A W κ k :=
  boxCells_mono (fun i ↦ by linarith [hO i]) (fun i ↦ by linarith [hO i])
    (add_site_mem_boxCells hc v)

omit [DecidableEq s] in
/-- **The truncations of an admissible product of an open cell are local in the cell** (B1b of
Divergences LP1-GRASSMANN-SLAB): for `F ∈ 𝒜_Γ(Q_κ)` ([QED3, eq:slab-admissible-product],
QED3.tex 31a47c5 L1552–1565), `Q_κ` the open cell `κ` of the diagonal frame with doubled offsets
`O` and doubled width `2H` (`realCell`, `eq:slab-cells` L2018–2023), and `v` with
`O + 2 ℓ(v) = (0, 0, -1)`, the evaluation `ι F^{(R)}` of the truncation at height `R` on
`D(a, b, 2m)`, translated by `v`, is local in the open cell `κ mod 2N` of the frame of
`D(a, b, 2m)` (`a = N₀ · 2g₀`, `b = N₁ · 2g₁`, `m = N₂ g₂`, `2g₀ = 2g₁ = g₂ = H`): even, with
measurable bounded coefficients. -/
theorem diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc (hr : 0 < r) {H : ℕ}
    (h0 : 2 * g 0 = H) (h1 : 2 * g 1 = H) (h2 : g 2 = H) (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * dotInt (diagFrame i) v = ![0, 0, -1] i) {κ : Fin 3 → ℤ}
    {j : Fin 3 → ℕ} (hj : ∀ i, ((κ i : ℤ) : ZMod (2 * N i)) = (j i : ZMod (2 * N i)))
    {Γ : AddSubgroup (Fin 3 → ℤ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r Γ (realCell diagFrame O (2 * (H : ℤ)) κ)) (R : ℝ)
    {Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hY : ∀ c, (Y c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
        (curvatureTrunc (cellsIn (realCell diagFrame O (2 * (H : ℤ)) κ) (1 + 1)) R F) c) :
    DiagTorusCellLocal a b m g s r (j 0) (j 1) (j 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v) Y) :=
  diagTorusCellLocal_shiftAut_of_isLocalIns h0 h1 h2 ha hb hm hj
    (fun _ hc ↦ add_site_mem_frameCell_of_mem_boxCells hO _ κ hc)
    (isLocalIns_quotRead_curvatureTrunc _ hr hF diagFrame_separates
      (cellsIn_realCell_subset_boxCells diagFrame O _ κ) R hY)

end CellLocal

/-! ### The cells of the representatives on the torus -/

section Representatives

/-- Two points of an open interval of doubled length `2M` whose difference `M` divides are
equal. -/
theorem eq_of_two_mul_mem_Ioo_of_dvd {A M x y : ℤ} (hx : A < 2 * x ∧ 2 * x < A + 2 * M)
    (hy : A < 2 * y ∧ 2 * y < A + 2 * M) (h : M ∣ y - x) : x = y := by
  have := Int.eq_zero_of_abs_lt_dvd h (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  linarith

/-- The indices of two open intervals `(A + W κ, A + W (κ + 1))` sharing a point are equal. -/
theorem eq_of_mem_Ioo_mul {A W t κ κ' : ℤ} (hW : 0 < W) (h : A + W * κ < t ∧ t < A + W * (κ + 1))
    (h' : A + W * κ' < t ∧ t < A + W * (κ' + 1)) : κ = κ' := by
  rcases lt_trichotomy κ κ' with hl | rfl | hl
  · have : W * (κ + 1) ≤ W * κ' := mul_le_mul_of_nonneg_left (by omega) hW.le
    linarith
  · rfl
  · have : W * (κ' + 1) ≤ W * κ := mul_le_mul_of_nonneg_left (by omega) hW.le
    linarith

/-- **The lattice cells of the representative open cells inject into the torus** `D(a, b, 2m)`:
for the open cells `κ`, `0 ≤ κᵢ < 2Nᵢ`, of the diagonal frame with doubled offsets `O` and doubled
width `2H` (`eq:slab-cells`, QED3.tex 31a47c5 L2018–2023), `a = N₀ H`, `b = N₁ H`, `m = N₂ H`, two
cells `σ ∈ Q_κ`, `σ' ∈ Q_κ'` with the same torus image are equal and `κ = κ'` (the representatives
span `2a`, `2b`, `2m` in `ℓ₋`, `ℓ₊`, `x₂`, the periods of `D(a, b, 2m)`; L2066–2072). -/
theorem eq_of_mk_site_eq_of_mem_cellsIn_realCell_diagFrame {a b m H : ℕ} {N : Fin 3 → ℕ}
    (hH : 0 < H) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) (O : Fin 3 → ℤ)
    {κ κ' : ∀ i, Fin (2 * N i)} {k : ℕ} {σ σ' : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hσ : σ ∈ cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) k)
    (hσ' : σ' ∈ cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ' i : ℕ) : ℤ)) k)
    (h1 : QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) σ.site =
      QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) σ'.site)
    (h2 : σ.dirs = σ'.dirs) : κ = κ' ∧ σ = σ' := by
  have hγ := (QuotientAddGroup.eq).1 h1
  obtain ⟨d0, d1, d2⟩ := mem_diagTorus.1 hγ
  have hb0 (κ₁ : ∀ i, Fin (2 * N i)) (τ : CubicalCell (Fin 3 → ℤ) (Fin 3) k)
      (hτ : τ ∈ cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ₁ i : ℕ) : ℤ)) k)
      (i : Fin 3) :
      O i < 2 * dotInt (diagFrame i) τ.site ∧
        2 * dotInt (diagFrame i) τ.site < O i + 2 * (2 * (N i * H : ℕ) : ℤ) := by
    have e := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hτ i
    have hκ : ((κ₁ i : ℕ) : ℤ) + 1 ≤ 2 * (N i : ℤ) := by have := (κ₁ i).isLt; omega
    have q1 : (0 : ℤ) ≤ 2 * H * ((κ₁ i : ℕ) : ℤ) := by positivity
    have q2 : 2 * (H : ℤ) * (((κ₁ i : ℕ) : ℤ) + 1) ≤ 2 * H * (2 * N i) :=
      mul_le_mul_of_nonneg_left hκ (by positivity)
    push_cast
    constructor <;> nlinarith [e.1, e.2]
  have e0 := hb0 κ σ hσ 0
  have e0' := hb0 κ' σ' hσ' 0
  have e1 := hb0 κ σ hσ 1
  have e1' := hb0 κ' σ' hσ' 1
  have e2 := hb0 κ σ hσ 2
  have e2' := hb0 κ' σ' hσ' 2
  rw [dotInt_diagFrame_zero] at e0 e0'
  rw [dotInt_diagFrame_one] at e1 e1'
  rw [dotInt_diagFrame_two] at e2 e2'
  have q0 := eq_of_two_mul_mem_Ioo_of_dvd (M := 2 * (N 0 * H : ℕ)) e0 e0' (by
    rw [← ha]; convert d0 using 1; simp only [Pi.add_apply, Pi.neg_apply]; ring)
  have q1 := eq_of_two_mul_mem_Ioo_of_dvd (M := 2 * (N 1 * H : ℕ)) e1 e1' (by
    rw [← hb]; convert d1 using 1; simp only [Pi.add_apply, Pi.neg_apply]; ring)
  have q2 := eq_of_two_mul_mem_Ioo_of_dvd (M := 2 * (N 2 * H : ℕ)) e2 e2' (by
    rw [← hm]; convert d2 using 1
    · push_cast; ring
    · simp only [Pi.add_apply, Pi.neg_apply]; ring)
  have hs : σ.site = σ'.site := diagFrame_separates _ _ fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, dotInt_diagFrame_zero]; linarith
    · simp only [Fin.mk_one, dotInt_diagFrame_one]; linarith
    · simp only [Fin.reduceFinMk, dotInt_diagFrame_two]; linarith
  have hσσ : σ = σ' := CubicalCell.ext hs h2
  subst hσσ
  exact ⟨funext fun i ↦ Fin.ext (by
    have := eq_of_mem_Ioo_mul (by positivity : (0 : ℤ) < 2 * H)
      (lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hσ i)
      (lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hσ' i)
    exact_mod_cast this), rfl⟩

/-- **The lattice cells of the representative open cells inject into the torus** (the form of
`tendsto_chamberFunctional_prod_quotRead_curvatureTrunc`): `(κ, σ) ↦ [σ]` is injective on the
cells `σ` of the representative open cells `κ`. -/
theorem injOn_torusCell_cellsIn_realCell_diagFrame {a b m H : ℕ} {N : Fin 3 → ℕ}
    (hH : 0 < H) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) (O : Fin 3 → ℤ)
    {k : ℕ} :
    Set.InjOn (fun x : (_ : ∀ i, Fin (2 * N i)) × CubicalCell (Fin 3 → ℤ) (Fin 3) k ↦
      (⟨QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) x.2.site, x.2.dirs⟩ :
        CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k))
      {x | x.2 ∈ cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((x.1 i : ℕ) : ℤ)) k} := by
  rintro ⟨κ, σ⟩ hσ ⟨κ', σ'⟩ hσ' h
  simp only [CubicalCell.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ :=
    eq_of_mk_site_eq_of_mem_cellsIn_realCell_diagFrame hH ha hb hm O hσ hσ' h.1 h.2
  rfl

end Representatives

/-! ### Distinct open cells of the frame of `D(a, b, 2m)` are disjoint -/

section Disjoint

/-- `j h + i = j' h + i'` with `i, i' < h` forces `j = j'`. -/
theorem _root_.Nat.eq_of_mul_add_eq_mul_add {h j j' i i' : ℕ} (hi : i < h) (hi' : i' < h)
    (e : j * h + i = j' * h + i') : j = j' := by
  rcases lt_trichotomy j j' with hl | hl | hl
  · have := Nat.mul_le_mul_right h (show j + 1 ≤ j' from hl)
    rw [add_mul, one_mul] at this
    omega
  · exact hl
  · have := Nat.mul_le_mul_right h (show j' + 1 ≤ j from hl)
    rw [add_mul, one_mul] at this
    omega

/-- Two residues `j h + i`, `j' h + i'` (`i, i' < h`, `j, j' < 2N`) agree in `ZMod (2 N h)` only
for `j = j'`. -/
theorem _root_.Nat.eq_of_natCast_mul_add_eq {h N j j' i i' : ℕ} (hi : i < h) (hi' : i' < h)
    (hj : j < 2 * N) (hj' : j' < 2 * N)
    (e : ((j * h + i : ℕ) : ZMod (2 * (N * h))) = ((j' * h + i' : ℕ) : ZMod (2 * (N * h)))) :
    j = j' := by
  have hlt (j i : ℕ) (hi : i < h) (hj : j < 2 * N) : j * h + i < 2 * (N * h) := by
    have := Nat.mul_le_mul_right h (show j + 1 ≤ 2 * N from hj)
    rw [add_mul, one_mul] at this
    rw [← mul_assoc]
    omega
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt j i hi hj),
    Nat.mod_eq_of_lt (hlt j' i' hi' hj')] at e
  exact Nat.eq_of_mul_add_eq_mul_add hi hi' e

end Disjoint

end AbelianGauge

namespace LatticeGauge

section SlabDisjoint

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ μ : Fin (n + 1)} {m : ℕ}

open Classical in
/-- Distinct open diagonal slabs `j, j' < 2N` (`m = N h`) have no common cell. -/
theorem eq_of_mem_diagSlabCells (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {h N j j' : ℕ}
    (hm : m = N * h) (hj : j < 2 * N) (hj' : j' < 2 * N) {k : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k}
    (hc : c ∈ diagSlabCells hdvd h j) (hc' : c ∈ diagSlabCells hdvd h j') : j = j' := by
  obtain ⟨i, -, hi, e⟩ := hc
  obtain ⟨i', -, hi', e'⟩ := hc'
  rw [e] at e'
  subst hm
  simp only [add_assoc] at e'
  exact Nat.eq_of_natCast_mul_add_eq (by omega) (by omega) hj hj' e'

open Classical in
/-- Distinct open antidiagonal slabs `j, j' < 2N` (`m = N h`) have no common cell. -/
theorem eq_of_mem_antidiagSlabCells (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) {h N j j' : ℕ}
    (hm : m = N * h) (hj : j < 2 * N) (hj' : j' < 2 * N) {k : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k}
    (hc : c ∈ antidiagSlabCells hadd h j) (hc' : c ∈ antidiagSlabCells hadd h j') : j = j' := by
  obtain ⟨i, -, hi, e⟩ := hc
  obtain ⟨i', -, hi', e'⟩ := hc'
  rw [e] at e'
  subst hm
  exact Nat.eq_of_natCast_mul_add_eq (by omega) (by omega) hj hj' e'

open Classical in
/-- Distinct coordinate link slabs `j, j' < 2N` (`m = N h`) have no common cell. -/
theorem eq_of_mem_axisLinkSlabCells (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ) {h N j j' : ℕ}
    (hm : m = N * h) (hj : j < 2 * N) (hj' : j' < 2 * N) {k : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k}
    (hc : c ∈ axisLinkSlabCells hdvd h j) (hc' : c ∈ axisLinkSlabCells hdvd h j') : j = j' := by
  obtain ⟨i, hi, e⟩ := hc
  obtain ⟨i', hi', e'⟩ := hc'
  rw [e] at e'
  subst hm
  exact Nat.eq_of_natCast_mul_add_eq (by omega) (by omega) hj hj' e'

end SlabDisjoint

end LatticeGauge

namespace AbelianGauge

section CellDisjoint

open LatticeGauge

variable {a b m : ℕ} {g N : Fin 3 → ℕ}

/-- **Distinct open cells of the frame of `D(a, b, 2m)` have no common cell**
(`a = N₀ · 2g₀`, `b = N₁ · 2g₁`, `m = N₂ g₂`, `0 ≤ κᵢ < 2Nᵢ`). -/
theorem disjoint_diagTorusCellCells (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) {κ κ' : ∀ i, Fin (2 * N i)} (h : κ ≠ κ') {k : ℕ} :
    Disjoint (diagTorusCellCells a b m g (κ 0) (κ 1) (κ 2) (k := k))
      (diagTorusCellCells a b m g (κ' 0) (κ' 1) (κ' 2)) := by
  refine Set.disjoint_left.2 fun c hc hc' ↦ h (funext fun i ↦ Fin.ext ?_)
  fin_cases i
  · exact eq_of_mem_diagSlabCells _ ha (κ 0).isLt (κ' 0).isLt hc.1.1 hc'.1.1
  · exact eq_of_mem_antidiagSlabCells _ hb (κ 1).isLt (κ' 1).isLt hc.1.2 hc'.1.2
  · exact eq_of_mem_axisLinkSlabCells _ hm (κ 2).isLt (κ' 2).isLt hc.2 hc'.2

end CellDisjoint


end AbelianGauge

/-! ### The growth bounds and the scalar factors under translations and reflections -/

namespace AffineSignedPerm

section Growth

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **Translating a set of cells reindexes the sums over it.** -/
theorem sum_indicator_shiftCells [Fintype X] {k : ℕ} (a : X)
    (W : Set (CubicalCell X (Fin (n + 1)) k)) (f : CubicalCell X (Fin (n + 1)) k → ℝ) :
    ∑ σ, W.indicator (fun σ ↦ f ⟨σ.site + a, σ.dirs⟩) σ =
      ∑ σ, (shiftCells a W).indicator f σ := by
  refine Fintype.sum_equiv ⟨fun σ ↦ ⟨σ.site + a, σ.dirs⟩, fun σ ↦ ⟨σ.site - a, σ.dirs⟩,
    fun σ ↦ by cases σ; simp, fun σ ↦ by cases σ; simp⟩ _ _ fun σ ↦ ?_
  obtain ⟨x, I⟩ := σ
  change W.indicator _ ⟨x, I⟩ = (shiftCells a W).indicator f ⟨x + a, I⟩
  by_cases h : (⟨x, I⟩ : CubicalCell X (Fin (n + 1)) k) ∈ W
  · have h' : (⟨x + a, I⟩ : CubicalCell X (Fin (n + 1)) k) ∈ shiftCells a W := by
      simpa [shiftCells] using h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : (⟨x + a, I⟩ : CubicalCell X (Fin (n + 1)) k) ∉ shiftCells a W := by
      simpa [shiftCells] using h
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **Reflecting a set of cells reindexes the sums over it.** -/
theorem sum_indicator_cellMap_preimage [Fintype X] {k : ℕ}
    (θ : CubicalCochain.LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (W : Set (CubicalCell X (Fin (n + 1)) k)) (f : CubicalCell X (Fin (n + 1)) k → ℝ) :
    ∑ σ, W.indicator (fun σ ↦ f (θ.cellMap σ)) σ = ∑ σ, (θ.cellMap ⁻¹' W).indicator f σ := by
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ θ.cellMap_cellMap) _ _ fun σ ↦ ?_
  change W.indicator _ σ = (θ.cellMap ⁻¹' W).indicator f (θ.cellMap σ)
  by_cases h : σ ∈ W
  · have h' : θ.cellMap σ ∈ θ.cellMap ⁻¹' W := by rwa [Set.mem_preimage, θ.cellMap_cellMap]
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : θ.cellMap σ ∉ θ.cellMap ⁻¹' W := by rwa [Set.mem_preimage, θ.cellMap_cellMap]
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

omit [AddCommGroup X] [DecidableEq X] [DecidableEq s] in
/-- **Relabeling the sites does not increase the coefficient norm.** -/
theorem weightedCoeffNorm_map_siteRelabel_le
    (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1)))
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (map (siteRelabel P) x) ≤
      weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) x :=
  weightedCoeffNorm_map_le (fun _ ↦ zero_le_one) (fun i ↦ by
    rw [Pi.basisFun_apply, siteRelabel, LinearEquiv.coe_coe, relabel_single, ← Pi.basisFun_apply,
      weightedCoeffNorm_ι_basis]) x

omit [AddCommGroup X] [DecidableEq X] [DecidableEq s] in
/-- A real multiple `t x`, `|t| ≤ 1`, has at most the coefficient norm of `x`. -/
theorem weightedCoeffNorm_le_of_eq_smul
    {x y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)} {t : ℝ}
    (h : x = ((t : ℝ) : ℂ) • y) (ht : |t| ≤ 1) :
    weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) x ≤
      weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) y := by
  rw [h]
  refine (weightedCoeffNorm_smul_le (fun _ ↦ zero_le_one) _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (weightedCoeffNorm_nonneg (fun _ ↦ zero_le_one) _) ht

omit [DecidableEq X] [DecidableEq s] in
/-- **The growth bound of a translated insertion**: if `‖Y(c)‖₁ ≤ C e^{k ∑_{σ ∈ W} F_σ(c)²}`,
then `‖(T_a Y)(c)‖₁ ≤ C e^{k ∑_{σ ∈ W + a} F_σ(c)²}`. -/
theorem weightedCoeffNorm_shiftAut_le {W : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {C k : ℝ}
    {Y : ConfigEven s p r}
    (hY : ∀ c, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (Y c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) ≤
        C * Real.exp (k * ∑ σ, W.indicator
          (fun σ ↦ AbelianGauge.fieldStrength _ r 1 c σ ^ 2) σ))
    (a : X) (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (shiftAut a Y c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) ≤
        C * Real.exp (k * ∑ σ, (shiftCells a W).indicator
          (fun σ ↦ AbelianGauge.fieldStrength _ r 1 c σ ^ 2) σ) := by
  have hF (σ : CubicalCell X (Fin (n + 1)) (1 + 1)) :
      AbelianGauge.fieldStrength _ r 1 (AbelianGauge.pullbackConfig
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r 1 c) σ =
        AbelianGauge.fieldStrength _ r 1 c ⟨σ.site + a, σ.dirs⟩ :=
    congrFun (congrArg Prod.snd (AbelianGauge.cellData_pullbackConfig_translate a c)) σ
  have e : (shiftAut a Y c :
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
      map (siteRelabel (siteShift a)) (Y _).1 := rfl
  rw [e]
  refine (weightedCoeffNorm_map_siteRelabel_le _ _).trans ((hY _).trans_eq ?_)
  simp only [hF]
  rw [sum_indicator_shiftCells a W (fun σ ↦ AbelianGauge.fieldStrength _ r 1 c σ ^ 2)]

/-- **The growth bound of a reflected insertion**: if `‖Y(c)‖₁ ≤ C e^{k ∑_{σ ∈ W} F_σ(c)²}`, then
`‖(Θ Y)(c)‖₁ ≤ K_θ C e^{k ∑_{σ ∈ θ⁻¹ W} F_σ(c)²}`, `K_θ` the sum of the coefficient norms of the
reflected basis monomials. -/
theorem weightedCoeffNorm_reflectAut_le
    (θ : CubicalCochain.LatticeReflection fun μ ↦ p (Pi.single μ 1)) {m : Fin (n + 1) → ℤ}
    (hn : m ⬝ᵥ m ∣ 2) {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {W : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {C k : ℝ} {Y : ConfigEven s p r}
    (hY : ∀ c, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (Y c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) ≤
        C * Real.exp (k * ∑ σ, W.indicator
          (fun σ ↦ AbelianGauge.fieldStrength _ r 1 c σ ^ 2) σ))
    (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (θ.reflectAut hn (r := r) hγ hγγ Y c :
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) ≤
      (∑ T, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
        (θ.grassmannReflect m γ ((Pi.basisFun ℂ _).ExteriorAlgebra T))) * C *
        Real.exp (k * ∑ σ, (θ.cellMap ⁻¹' W).indicator
          (fun σ ↦ AbelianGauge.fieldStrength _ r 1 c σ ^ 2) σ) := by
  have hE : ∀ x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ),
      θ.grassmannReflect m γ x = ∑ T, (starRingEnd ℂ) ((Pi.basisFun ℂ _).ExteriorAlgebra.repr x T) •
        θ.grassmannReflect m γ ((Pi.basisFun ℂ _).ExteriorAlgebra T) := by
    intro x
    conv_lhs => rw [← (Pi.basisFun ℂ _).ExteriorAlgebra.sum_repr x]
    simp only [CubicalCochain.LatticeReflection.grassmannReflect, map_sum, mapSemilinear_smul,
      map_smul]
  have hF (σ : CubicalCell X (Fin (n + 1)) (1 + 1)) :
      AbelianGauge.fieldStrength _ r 1 (AbelianGauge.reflect θ r 1 c) σ ^ 2 =
        AbelianGauge.fieldStrength _ r 1 c (θ.cellMap σ) ^ 2 := by
    have h := congrFun (congrArg Prod.snd (AbelianGauge.cellData_reflect θ c)) σ
    simp only [AbelianGauge.cellData, AbelianGauge.reflData] at h
    rw [h, mul_pow, sq (orientation (R := ℝ) _ _ _), orientation_mul_orientation, one_mul]
  have e : (θ.reflectAut hn (r := r) hγ hγγ Y c :
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
      θ.grassmannReflect m γ (Y (AbelianGauge.reflect θ r 1 c)).1 := rfl
  rw [e]
  refine (weightedCoeffNorm_le_of_expansion (fun z ↦ (Complex.norm_conj z).le) hE _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hY _).trans_eq ?_)
    (Finset.sum_nonneg fun T _ ↦ weightedCoeffNorm_nonneg (fun _ ↦ zero_le_one) _)
  simp only [hF]
  rw [sum_indicator_cellMap_preimage θ W (fun σ ↦ AbelianGauge.fieldStrength _ r 1 c σ ^ 2)]

end Growth

section GrowthIns

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

variable (p) in
/-- **An even insertion of growth `e^{k ∑_{σ ∈ W} F_σ²}`**: its coefficient norm is at most
`C e^{k ∑_{σ ∈ W} F_σ(c)²}` at every configuration, the class of the box factors of the source's
`𝒜(Q)` ([QED3, eq:slab-box-growth], QED3.tex 31a47c5 L1484–1487, `k = 1/2 - ε`). -/
def IsGrowthIns (W : Set (CubicalCell X (Fin (n + 1)) (1 + 1))) (k : ℝ) (Y : ConfigEven s p r) :
    Prop :=
  ∃ C, 0 ≤ C ∧ ∀ c, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
    (Y c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) ≤
      C * Real.exp (k * ∑ σ, W.indicator (fun σ ↦ AbelianGauge.fieldStrength _ r 1 c σ ^ 2) σ)

omit [DecidableEq X] [DecidableEq s] in
/-- An insertion of growth on `W` has growth on every larger set (for `k ≥ 0`). -/
theorem IsGrowthIns.mono {W W' : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {k : ℝ}
    {Y : ConfigEven s p r} (h : IsGrowthIns p W k Y) (hk : 0 ≤ k) (hW : W ⊆ W') :
    IsGrowthIns p W' k Y := by
  obtain ⟨C, hC, hY⟩ := h
  refine ⟨C, hC, fun c ↦ (hY c).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ Set.indicator_le_indicator_of_subset
      hW (fun _ ↦ sq_nonneg _) σ) hk)) hC)⟩

omit [DecidableEq X] [DecidableEq s] in
/-- An insertion of growth with exponent `k` has growth with every larger exponent. -/
theorem IsGrowthIns.mono_exp {W : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {k k' : ℝ}
    {Y : ConfigEven s p r} (h : IsGrowthIns p W k Y) (hk : k ≤ k') : IsGrowthIns p W k' Y := by
  obtain ⟨C, hC, hY⟩ := h
  refine ⟨C, hC, fun c ↦ (hY c).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg fun σ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) σ))) hC)⟩

omit [DecidableEq X] [DecidableEq s] in
/-- **Translation of an insertion of growth**: `T_a` moves the set of plaquettes by `a`. -/
theorem IsGrowthIns.shiftAut {W : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {k : ℝ}
    {Y : ConfigEven s p r} (h : IsGrowthIns p W k Y) (a : X) :
    IsGrowthIns p (shiftCells a W) k (shiftAut a Y) := by
  obtain ⟨C, hC, hY⟩ := h
  exact ⟨C, hC, weightedCoeffNorm_shiftAut_le hY a⟩

/-- **Reflection of an insertion of growth**: `Θ` moves the set of plaquettes by the reflection. -/
theorem IsGrowthIns.reflectAut (θ : CubicalCochain.LatticeReflection fun μ ↦ p (Pi.single μ 1))
    {m : Fin (n + 1) → ℤ} (hn : m ⬝ᵥ m ∣ 2) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {W : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {k : ℝ} {Y : ConfigEven s p r}
    (h : IsGrowthIns p W k Y) :
    IsGrowthIns p (θ.cellMap ⁻¹' W) k (θ.reflectAut hn (r := r) hγ hγγ Y) := by
  obtain ⟨C, hC, hY⟩ := h
  exact ⟨_, mul_nonneg (Finset.sum_nonneg fun T _ ↦ weightedCoeffNorm_nonneg
    (fun _ ↦ zero_le_one) _) hC, weightedCoeffNorm_reflectAut_le θ hn hγ hγγ hY⟩

end GrowthIns

section Pullback

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **Induction over the source's copies**: a property of the elements of a group closed under
products, true at `1`, `T`, `T⁻¹` and `Θ`, holds at every copy `slabCopy T Θ j i`. -/
theorem _root_.MeasureTheory.GibbsMeasure.slabCopy_induction {G : Type*} [Group G]
    (P : G → Prop) (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x * y)) {T Θ : G} (hT : P T)
    (hT' : P T⁻¹) (hΘ : P Θ) (j i : ℕ) : P (MeasureTheory.GibbsMeasure.slabCopy T Θ j i) := by
  let S : Submonoid G := ⟨⟨{g | P g}, fun {x y} hx hy ↦ hmul x y hx hy⟩, h1⟩
  change MeasureTheory.GibbsMeasure.slabCopy T Θ j i ∈ S
  unfold MeasureTheory.GibbsMeasure.slabCopy
  split_ifs
  · exact mul_mem (pow_mem (show T⁻¹ ∈ S from hT') _) (pow_mem (show T ∈ S from hT) _)
  · exact mul_mem (mul_mem (pow_mem (show T⁻¹ ∈ S from hT') _) (show Θ ∈ S from hΘ))
      (pow_mem (show T ∈ S from hT) _)

variable (p r) in
/-- **A map of the insertions acting by a pullback on the scalar factors**: there is a map `φ` of
the configurations with `f (t · Y) = (t ∘ φ) · f Y` for real functions `t` (pointwise). -/
def IsScalarPullback (f : ConfigEven s p r → ConfigEven s p r) : Prop :=
  ∃ φ : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
    ∀ (Y Y' : ConfigEven s p r)
      (t : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ),
      (∀ c, (Y' c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
        ((t c : ℝ) : ℂ) • (Y c : ExteriorAlgebra ℂ _)) →
      ∀ c, (f Y' c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
        ((t (φ c) : ℝ) : ℂ) • (f Y c : ExteriorAlgebra ℂ _)

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem isScalarPullback_id : IsScalarPullback p r (id : ConfigEven s p r → ConfigEven s p r) :=
  ⟨id, fun _ _ _ h c ↦ h c⟩

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem IsScalarPullback.comp {f g : ConfigEven s p r → ConfigEven s p r}
    (hf : IsScalarPullback p r f) (hg : IsScalarPullback p r g) :
    IsScalarPullback p r (g ∘ f) := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨ψ, hψ⟩ := hg
  exact ⟨φ ∘ ψ, fun Y Y' t h c ↦ hψ _ _ _ (hφ Y Y' t h) c⟩

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- The translations act by a pullback on the scalar factors. -/
theorem isScalarPullback_shiftFun (a : X) :
    IsScalarPullback p r (shiftFun (s := s) a) :=
  ⟨AbelianGauge.pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r 1,
    fun Y Y' t h c ↦ by
      change map (siteRelabel (siteShift a)) (Y' _).1 = _ • map (siteRelabel (siteShift a)) (Y _).1
      rw [h, map_smul]⟩

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- The reflections act by a pullback on the scalar factors (the real scalars are fixed by the
antilinear reflection). -/
theorem isScalarPullback_reflectFun
    (θ : CubicalCochain.LatticeReflection fun μ ↦ p (Pi.single μ 1)) (m : Fin (n + 1) → ℤ)
    (γ : Fin (n + 1) → Matrix s s ℂ) :
    IsScalarPullback p r (θ.reflectFun m γ) :=
  ⟨AbelianGauge.reflect θ r 1, fun Y Y' t h c ↦ by
    change θ.grassmannReflect m γ (Y' _).1 = _ • θ.grassmannReflect m γ (Y _).1
    rw [h, CubicalCochain.LatticeReflection.grassmannReflect,
      CubicalCochain.LatticeReflection.grassmannReflect, mapSemilinear_smul, map_smul,
      Complex.conj_ofReal]⟩

omit [DecidableEq X] [DecidableEq s] in
/-- The coefficients of a local insertion are measurable functions of the configuration. -/
theorem IsLocalIns.measurable_repr {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    {Y : ConfigEven s p r} (h : IsLocalIns R₁ R₂ U Y)
    (S : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :
    Measurable fun c ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (Y c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) S := by
  obtain ⟨Φ, hΦ, -, -, -, hm, -⟩ := h
  simp only [hΦ]
  exact (hm S).comp AbelianGauge.measurable_cellData

end Pullback

end AffineSignedPerm

/-! ### The growth on the cells of the frame of `D(a, b, 2m)` under the frame moves -/

namespace AbelianGauge

open LatticeGauge MirrorHeight

section FrameGrowth

variable (a b m : ℕ) (g : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  {η : ℝ}

variable (s r) in
/-- **An insertion of growth `e^{η ∑ F²}` on the open cell `(j₀, j₁, j₂)`** of the diagonal frame
of `D(a, b, 2m)` (`IsGrowthIns` on the cells `diagTorusCellCells`; the growth class of the
source's cell integrands, `exists_isGrowthIns_shiftAut_quotRead`). -/
def DiagTorusCellGrowth (η : ℝ) (j₀ j₁ j₂ : ℕ)
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) : Prop :=
  IsGrowthIns _ (diagTorusCellCells a b m g j₀ j₁ j₂) η G

omit [DecidableEq s] in
open Classical in
/-- **The translation up by one diagonal slab** moves the growth on the cell `(j₀, j₁, j₂)` to the
cell `(j₀ + 1, j₁, j₂)`. -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_shiftAut₀ (hη : 0 ≤ η) {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η j₀ j₁ j₂ G) :
    DiagTorusCellGrowth a b m g s r η (j₀ + 1) j₁ j₂
      (shiftAut (QuotientAddGroup.mk' _ (diagStep (τ := 0) (σ := 1) (g 0))) G) := by
  have h0 : (diagStep (n := 2) (τ := 0) (σ := 1) (g 0) : Fin 3 → ℤ) 0 +
      diagStep (n := 2) (τ := 0) (σ := 1) (g 0) 1 = 0 := by simp [diagStep]
  have h2 : (diagStep (n := 2) (τ := 0) (σ := 1) (g 0) : Fin 3 → ℤ) 2 = 0 := by simp [diagStep]
  refine (IsGrowthIns.shiftAut hG _).mono hη fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCells_of_shift _ (by decide) 1 j₀ (by rw [one_smul]; exact hA),
    mem_antidiagSlabCells_of_shift_eq _ _ h0 hB⟩, mem_axisLinkSlabCells_of_shift_eq _ _ h2 hC⟩

omit [DecidableEq s] in
open Classical in
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_of_add₀ (hη : 0 ≤ η) {N : ℕ}
    (ha : a = N * (2 * g 0)) {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η (j₀ + 2 * N) j₁ j₂ G) :
    DiagTorusCellGrowth a b m g s r η j₀ j₁ j₂ G :=
  IsGrowthIns.mono hG hη fun _ hc ↦ ⟨⟨mem_diagSlabCells_of_add _ ha hc.1.1, hc.1.2⟩, hc.2⟩

open Classical in
/-- **The diagonal reflection** moves the growth on the cell `(0, j₁, j₂)` to `(2N - 1, j₁, j₂)`. -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_diagReflectAut [NeZero a] (hη : 0 ≤ η)
    {N : ℕ} (ha : a = N * (2 * g 0)) (hN : 0 < N) {j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η 0 j₁ j₂ G) :
    DiagTorusCellGrowth a b m g s r η (2 * N - 1) j₁ j₂
      (diagReflectAut (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ G) := by
  refine (IsGrowthIns.reflectAut (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
      0).toChamberSplit.refl (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
      0).toChamberSplit.normal_dvd hγ hγγ hG).mono hη fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCells_of_reflect (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide)
      (smul_diagonal_mem_diagTorus a b (2 * m)) ha (by omega) hA,
    mem_antidiagSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
      (dvd_sub_of_mem_diagTorus a b (2 * m)) _ hB⟩,
    mem_axisLinkSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
      (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide) (by decide) _ hC⟩

omit [DecidableEq s] in
open Classical in
/-- **The translation up by one coordinate link slab** moves the growth on the cell
`(j₀, j₁, j₂)` to `(j₀, j₁, j₂ + 1)`. -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_shiftAut₂ (hη : 0 ≤ η) {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η j₀ j₁ j₂ G) :
    DiagTorusCellGrowth a b m g s r η j₀ j₁ (j₂ + 1)
      (shiftAut (QuotientAddGroup.mk' _ (LatticeGauge.axisStep 2 (g 2))) G) := by
  have h0 : (LatticeGauge.axisStep (n := 2) 2 (g 2) : Fin 3 → ℤ) 0 -
      LatticeGauge.axisStep (n := 2) 2 (g 2) 1 = 0 := by
    simp [LatticeGauge.axisStep]
  have h1 : (LatticeGauge.axisStep (n := 2) 2 (g 2) : Fin 3 → ℤ) 0 +
      LatticeGauge.axisStep (n := 2) 2 (g 2) 1 = 0 := by
    simp [LatticeGauge.axisStep]
  refine (IsGrowthIns.shiftAut hG _).mono hη fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCells_of_shift_eq _ _ h0 hA, mem_antidiagSlabCells_of_shift_eq _ _ h1 hB⟩,
    mem_axisLinkSlabCells_of_shift _ 1 j₂ (by rw [one_smul]; exact hC)⟩

omit [DecidableEq s] in
open Classical in
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_of_add₂ (hη : 0 ≤ η) {N : ℕ}
    (hm : m = N * g 2) {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η j₀ j₁ (j₂ + 2 * N) G) :
    DiagTorusCellGrowth a b m g s r η j₀ j₁ j₂ G :=
  IsGrowthIns.mono hG hη fun _ hc ↦ ⟨hc.1, mem_axisLinkSlabCells_of_add _ hm hc.2⟩

open Classical in
/-- **The coordinate link reflection** moves the growth on the cell `(j₀, j₁, 0)` to
`(j₀, j₁, 2N - 1)`. -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_axisLinkReflectAut [NeZero m]
    (hη : 0 ≤ η) {N : ℕ} (hm : m = N * g 2) (hN : 0 < N) {j₀ j₁ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η j₀ j₁ 0 G) :
    DiagTorusCellGrowth a b m g s r η j₀ j₁ (2 * N - 1)
      (axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ G) := by
  refine (IsGrowthIns.reflectAut (axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl
      (axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m)) (dvd_two_of_mem_diagTorus a b (2 * m))
        (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd hγ hγγ hG).mono hη
    fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
      (by decide) (by decide) _ hA,
    mem_antidiagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
      (by decide) (by decide) _ hB⟩,
    mem_axisLinkSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm (by omega) hC⟩

omit [DecidableEq s] in
open Classical in
/-- **The translation up by one antidiagonal slab** moves the growth on the cell `(j₀, j₁, j₂)`
to `(j₀, j₁ + 1, j₂)`. -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_antidiagShiftAut_inv (hη : 0 ≤ η)
    {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η j₀ j₁ j₂ G) :
    DiagTorusCellGrowth a b m g s r η j₀ (j₁ + 1) j₂
      ((antidiagShiftAut a b (2 * m) s r (g 1))⁻¹ G) := by
  have h0 : (((g 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 0 -
      (((g 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 1 = 0 := by simp
  have h2 : (((g 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 2 = 0 := by simp
  rw [antidiagShiftAut, inv_inv]
  refine (IsGrowthIns.shiftAut hG _).mono hη fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCells_of_shift_eq _ _ h0 hA,
    mem_antidiagSlabCells_of_shift _ (by decide) j₁ hB⟩,
    mem_axisLinkSlabCells_of_shift_eq _ _ h2 hC⟩

omit [DecidableEq s] in
open Classical in
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_of_add₁ (hη : 0 ≤ η) {N : ℕ}
    (hb : b = N * (2 * g 1)) {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η j₀ (j₁ + 2 * N) j₂ G) :
    DiagTorusCellGrowth a b m g s r η j₀ j₁ j₂ G :=
  IsGrowthIns.mono hG hη fun _ hc ↦ ⟨⟨hc.1.1, mem_antidiagSlabCells_of_add _ hb hc.1.2⟩, hc.2⟩

end FrameGrowth

section QuarterFrameGrowth

variable (a b m : ℕ) (g : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  {η : ℝ}

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] in
open Classical in
/-- **The antidiagonal mirror carries the cells of the cell `(j₀, 0, j₂)` into the cell
`(j₀, 2N₁ - 1, j₂)`**: through the quarter turn (`antidiagRefl_trans_quarterTurn`), the diagonal
mirror of `D(b, a, 2m)` (`mem_diagSlabCells_of_reflect`). -/
theorem mem_diagTorusCellCells_of_antidiagRefl [NeZero b] {N₀ N₁ : ℕ} (ha : a = N₀ * (2 * g 0))
    (hb : b = N₁ * (2 * g 1)) (hN₁ : 0 < N₁) {j₀ j₂ : ℕ} (hj₀ : j₀ + 1 ≤ 2 * N₀) {k : ℕ}
    {c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k}
    (hc : (antidiagRefl a b (2 * m)).cellMap c ∈ diagTorusCellCells a b m g j₀ 0 j₂) :
    c ∈ diagTorusCellCells a b m g j₀ (2 * N₁ - 1) j₂ := by
  have e := congrArg (fun φ ↦ LatticeIsometry.cellMap φ c)
    (antidiagRefl_trans_quarterTurn a b (2 * m))
  simp only [LatticeIsometry.cellMap_trans, LatticeReflection.toLatticeIsometry_cellMap] at e
  have hj : 2 * N₀ - 1 - (2 * N₀ - 1 - j₀) = j₀ := by omega
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  have hA' := (cellMap_quarterTurn_mem_antidiagSlabCells_iff a b (2 * m) ha
    (j := 2 * N₀ - 1 - j₀) (by omega) _).2 (by rwa [hj])
  have hB' := (cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ _).2 hB
  have hC' := (cellMap_quarterTurn_mem_axisLinkSlabCells_iff a b m _ _ _).2 hC
  rw [e] at hA' hB' hC'
  have h1 := mem_diagSlabCells_of_reflect (dvd_sub_of_mem_diagTorus b a (2 * m)) (by decide)
    (smul_diagonal_mem_diagTorus b a (2 * m)) hb (by omega) hB'
  have h2 := mem_antidiagSlabCells_of_diagReflect (by decide)
    (smul_diagonal_mem_diagTorus b a (2 * m)) (dvd_sub_of_mem_diagTorus b a (2 * m)) _ hA'
  have h3 := mem_axisLinkSlabCells_of_diagReflect (by decide)
    (smul_diagonal_mem_diagTorus b a (2 * m)) (dvd_sub_of_mem_diagTorus b a (2 * m))
    (by decide) (by decide) _ hC'
  rw [Nat.sub_zero] at h1
  have h2' := (cellMap_quarterTurn_mem_antidiagSlabCells_iff a b (2 * m) ha
    (j := 2 * N₀ - 1 - j₀) (by omega) _).1 h2
  rw [hj] at h2'
  exact ⟨⟨h2', (cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ _).1 h1⟩,
    (cellMap_quarterTurn_mem_axisLinkSlabCells_iff a b m _ _ _).1 h3⟩

open Classical in
/-- **The antidiagonal reflection** moves the growth on the cell `(j₀, 0, j₂)` to
`(j₀, 2N₁ - 1, j₂)`. -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorus_antidiagReflectAut [NeZero b]
    (hη : 0 ≤ η) {N₀ N₁ : ℕ} (ha : a = N₀ * (2 * g 0)) (hb : b = N₁ * (2 * g 1)) (hN₁ : 0 < N₁)
    {j₀ j₂ : ℕ} (hj₀ : j₀ + 1 ≤ 2 * N₀)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η j₀ 0 j₂ G) :
    DiagTorusCellGrowth a b m g s r η j₀ (2 * N₁ - 1) j₂
      (antidiagReflectAut a b (2 * m) s hγ hγγ r G) :=
  (IsGrowthIns.reflectAut (antidiagRefl a b (2 * m)) antidiagNormal_dvd hγ hγγ hG).mono hη
    fun _ hc ↦ mem_diagTorusCellCells_of_antidiagRefl a b m g ha hb hN₁ hj₀ hc

end QuarterFrameGrowth

section AssemblyGrowth

open MeasureTheory.GibbsMeasure (slabMove slabCopy cellMove slabMove_mapsTo
  slabCopy_eq_slabMove_mul_slabMove_self)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)] {η : ℝ}

open Classical in
/-- **The frame moves carry the growth on the cells**: the slab moves of the direction `i` carry
an insertion of growth on a cell of the layer `j` to one of growth on the cell of the layer `k`
(`diagTorusCellLocal_slabMove` for the growth class). -/
theorem isGrowthIns_diagTorus_slabMove (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) (hη : 0 ≤ η) (i : Fin 3) (κ : ∀ i, Fin (2 * N i)) (j k : Fin (2 * N i))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hx : DiagTorusCellGrowth a b m g s r η (Function.update κ i j 0)
      (Function.update κ i j 1) (Function.update κ i j 2) x) :
    DiagTorusCellGrowth a b m g s r η (Function.update κ i k 0) (Function.update κ i k 1)
      (Function.update κ i k 2) (slabMove (N i) (diagTorusFrameShift a b m g s r i)
        (diagTorusFrameReflect a b m s r hγ hγγ i) j k x) := by
  fin_cases i
  · simp only [Fin.zero_eta, Function.update_self,
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)] at hx ⊢
    exact slabMove_mapsTo
      (Q := fun n y ↦ DiagTorusCellGrowth a b m g s r η n (κ 1) (κ 2) y)
      (diagShiftAut_pow (smul_diagonal_mem_diagTorus a b (2 * m)) ha)
      (fun n y hy ↦ IsGrowthIns.diagTorus_shiftAut₀ a b m g hη hy)
      (fun y hy ↦ IsGrowthIns.diagTorus_diagReflectAut a b m g hγ hγγ hη ha (NeZero.pos _) hy)
      (fun n y hy ↦ IsGrowthIns.diagTorus_of_add₀ a b m g hη ha hy) j k hx
  · simp only [Fin.mk_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)] at hx ⊢
    have hT : antidiagShiftAut a b (2 * m) s r (g 1) ^ (2 * N 1) = 1 :=
      antidiagShiftAut_pow a b (2 * m) r hb
    exact slabMove_mapsTo
      (Q := fun n y ↦ DiagTorusCellGrowth a b m g s r η (κ 0) n (κ 2) y) hT
      (fun n y hy ↦ IsGrowthIns.diagTorus_antidiagShiftAut_inv a b m g hη hy)
      (fun y hy ↦ IsGrowthIns.diagTorus_antidiagReflectAut a b m g hγ hγγ hη ha hb
        (NeZero.pos _) (κ 0).isLt hy)
      (fun n y hy ↦ IsGrowthIns.diagTorus_of_add₁ a b m g hη hb hy) j k hx
  · simp only [Fin.reduceFinMk, Function.update_self,
      Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)] at hx ⊢
    exact slabMove_mapsTo
      (Q := fun n y ↦ DiagTorusCellGrowth a b m g s r η (κ 0) (κ 1) n y)
      (axisShiftAut_pow (smul_axis_mem_diagTorus a b m) hm)
      (fun n y hy ↦ IsGrowthIns.diagTorus_shiftAut₂ a b m g hη hy)
      (fun y hy ↦ IsGrowthIns.diagTorus_axisLinkReflectAut a b m g hγ hγγ hη hm
        (NeZero.pos _) hy)
      (fun n y hy ↦ IsGrowthIns.diagTorus_of_add₂ a b m g hη hm hy) j k hx

open Classical in
/-- **The source's copies of the frame of `D(a, b, 2m)` carry the growth on the cells**: the copy
`slabCopy Tᵢ Θᵢ j k` (QED3.tex 31a47c5 L2025–2030) moves an insertion of growth on the cell of the
layer `j` to one of growth on the cell of the layer `k`. -/
theorem isGrowthIns_diagTorus_slabCopy (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) (hη : 0 ≤ η) (i : Fin 3) (κ : ∀ i, Fin (2 * N i)) (j k : Fin (2 * N i))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hx : DiagTorusCellGrowth a b m g s r η (Function.update κ i j 0)
      (Function.update κ i j 1) (Function.update κ i j 2) x) :
    DiagTorusCellGrowth a b m g s r η (Function.update κ i k 0) (Function.update κ i k 1)
      (Function.update κ i k 2) (slabCopy (diagTorusFrameShift a b m g s r i)
        (diagTorusFrameReflect a b m s r hγ hγγ i) j k x) := by
  rw [slabCopy_eq_slabMove_mul_slabMove_self (diagTorusFrameReflect_mul_self a b m r hγ hγγ i)
    (diagTorusFrameReflect_mul_shift_mul_reflect a b m g r hγ hγγ i), MulAut.mul_apply]
  exact isGrowthIns_diagTorus_slabMove a b m g N r hγ hγγ ha hb hm hη i κ j k _
    (isGrowthIns_diagTorus_slabMove a b m g N r hγ hγγ ha hb hm hη i κ j j x hx)

open Classical in
/-- **The source's copies carry the growth on the cells**: if `G` has growth on the open cell `κ₀`
of `D(a, b, 2m)`, its copy `G^{[κ]}` (`cellMove`) has growth on the open cell `κ`. -/
theorem isGrowthIns_diagTorus_cellMove_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (hη : 0 ≤ η) {κ₀ : ∀ i, Fin (2 * N i)}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowth a b m g s r η (κ₀ 0) (κ₀ 1) (κ₀ 2) G)
    (κ : ∀ i, Fin (2 * N i)) :
    DiagTorusCellGrowth a b m g s r η (κ 0) (κ 1) (κ 2) (cellMove (fun c u v x ↦
      slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
        κ₀ G κ) := by
  have step (i : Fin 3) (K : ∀ i, Fin (2 * N i)) (k : Fin (2 * N i))
      (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
      (hx : DiagTorusCellGrowth a b m g s r η (K 0) (K 1) (K 2) x) :
      DiagTorusCellGrowth a b m g s r η (Function.update K i k 0)
        (Function.update K i k 1) (Function.update K i k 2)
        (slabCopy (diagTorusFrameShift a b m g s r i)
          (diagTorusFrameReflect a b m s r hγ hγγ i) (K i) k x) :=
    isGrowthIns_diagTorus_slabCopy a b m g N r hγ hγγ ha hb hm hη i K (K i) k x
      (by simpa only [Function.update_eq_self] using hx)
  exact MeasureTheory.GibbsMeasure.cellMove_induction (N := fun i ↦ 2 * N i)
    (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
      (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
    (fun K ↦ DiagTorusCellGrowth a b m g s r η (K 0) (K 1) (K 2)) step κ₀ G hG κ

omit [∀ i, NeZero (N i)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The source's copies act by a pullback on the scalar factors**: for each copy `G ↦ G^{[κ]}`
of `D(a, b, 2m)` there is a map `φ` of the configurations with `(t · G)^{[κ]} = (t ∘ φ) G^{[κ]}`
(the copies are words in translations and reflections). -/
theorem isScalarPullback_cellMove_slabCopy (κ₀ κ : ∀ i, Fin (2 * N i)) :
    IsScalarPullback _ r (fun x : ConfigEven s (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ))) r ↦ cellMove (fun c u v x ↦
      slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
        κ₀ x κ) := by
  have hstep (i : Fin 3) (u v : ℕ) : IsScalarPullback _ r ⇑(slabCopy
      (diagTorusFrameShift a b m g s r i) (diagTorusFrameReflect a b m s r hγ hγγ i) u v) := by
    refine MeasureTheory.GibbsMeasure.slabCopy_induction
      (G := type_of% (diagTorusFrameShift a b m g s r i)) (fun e ↦ IsScalarPullback _ r ⇑e)
      isScalarPullback_id (fun x y hx hy ↦ hy.comp hx) ?_ ?_ ?_ u v <;> fin_cases i
    · exact isScalarPullback_shiftFun _
    · exact isScalarPullback_shiftFun _
    · exact isScalarPullback_shiftFun _
    · exact isScalarPullback_shiftFun _
    · exact isScalarPullback_shiftFun _
    · exact isScalarPullback_shiftFun _
    · exact isScalarPullback_reflectFun _ _ _
    · exact isScalarPullback_reflectFun _ _ _
    · exact isScalarPullback_reflectFun _ _ _
  have e : (fun x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r ↦
      cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
        (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ x κ) =
      ⇑(slabCopy (diagTorusFrameShift a b m g s r 2) (diagTorusFrameReflect a b m s r hγ hγγ 2)
        (κ₀ 2) (κ 2)) ∘ ⇑(slabCopy (diagTorusFrameShift a b m g s r 1)
          (diagTorusFrameReflect a b m s r hγ hγγ 1) (κ₀ 1) (κ 1)) ∘
        ⇑(slabCopy (diagTorusFrameShift a b m g s r 0) (diagTorusFrameReflect a b m s r hγ hγγ 0)
          (κ₀ 0) (κ 0)) := by
    funext x
    rfl
  rw [e]
  exact ((hstep 0 _ _).comp (hstep 1 _ _)).comp (hstep 2 _ _)

end AssemblyGrowth

/-! ### The source's class: growth of the cell integrands and the limit of the folds -/

section SourceGrowth

variable {a b m : ℕ} {g N : Fin 3 → ℕ} {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
/-- The lattice cells of one representative open cell inject into the torus. -/
theorem injOn_cellsIn_realCell_diagFrame {H : ℕ} (hH : 0 < H) (ha : a = N 0 * H)
    (hb : b = N 1 * H) (hm : m = N 2 * H) (O : Fin 3 → ℤ) (κ : ∀ i, Fin (2 * N i)) {k : ℕ} :
    Set.InjOn (fun σ : CubicalCell (Fin 3 → ℤ) (Fin 3) k ↦
      (⟨QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) σ.site, σ.dirs⟩ :
        CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k))
      (cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) k) := by
  intro σ hσ σ' hσ' h
  simp only [CubicalCell.mk.injEq] at h
  exact (eq_of_mk_site_eq_of_mem_cellsIn_realCell_diagFrame hH ha hb hm O hσ hσ' h.1 h.2).2

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The torus image of an open cell, translated, lies in the open cell of the frame**: for
`O + 2 ℓ(v) = (0, 0, -1)`, the torus images of the cells of `Q_κ` moved by `v` are cells of the
open cell `κ` of the frame of `D(a, b, 2m)`. -/
theorem shiftCells_image_cellsIn_subset_diagTorusCellCells {H : ℕ} (h0 : 2 * g 0 = H)
    (h1 : 2 * g 1 = H) (h2 : g 2 = H) (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * dotInt (diagFrame i) v = ![0, 0, -1] i) (κ : ∀ i, Fin (2 * N i))
    {k : ℕ} :
    shiftCells (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
      ((fun σ : CubicalCell (Fin 3 → ℤ) (Fin 3) k ↦
        (⟨QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) σ.site, σ.dirs⟩ :
          CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k)) ''
        cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) k) ⊆
      diagTorusCellCells a b m g (κ 0) (κ 1) (κ 2) := by
  intro τ hτ
  obtain ⟨σ, hσ, e⟩ := hτ
  have hτ' : τ = RandomField.torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      k ⟨σ.site + v, σ.dirs⟩ := by
    obtain ⟨x, I⟩ := τ
    simp only [CubicalCell.mk.injEq] at e
    simp only [RandomField.torusCell, CubicalCell.mk.injEq]
    refine ⟨?_, e.2.symm⟩
    rw [map_add, e.1, sub_add_cancel]
  rw [hτ']
  exact torusCell_mem_diagTorusCellCells h0 h1 h2 ha hb hm (j := fun i ↦ (κ i : ℕ))
    (fun _ ↦ Int.cast_natCast _) (add_site_mem_frameCell_of_mem_boxCells hO _ _
      (cellsIn_realCell_subset_boxCells diagFrame O _ _ _ hσ))

omit [DecidableEq s] in
/-- **The cell integrands of the source's class have growth on their cell** ([QED3,
eq:slab-box-growth], QED3.tex 31a47c5 L1484–1487, through eq:slab-admissible-product
L1552–1565): for `F ∈ 𝒜_Γ(Q_κ)`, `Q_κ` the open cell `κ` of the diagonal frame with doubled
offsets `O` and doubled width `2H`, and `v` with `O + 2 ℓ(v) = (0, 0, -1)`, the evaluation `ι F`
on `D(a, b, 2m)`, translated by `v`, has growth `e^{(1/2 - ε) ∑ F_σ²}` on the plaquettes of the
open cell `κ` of the frame of `D(a, b, 2m)`, for one `ε ∈ (0, 1/2]`. -/
theorem exists_isGrowthIns_shiftAut_quotRead {H : ℕ} (hH : 0 < H) (h0 : 2 * g 0 = H)
    (h1 : 2 * g 1 = H) (h2 : g 2 = H) (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * dotInt (diagFrame i) v = ![0, 0, -1] i) (κ : ∀ i, Fin (2 * N i))
    {Γ : AddSubgroup (Fin 3 → ℤ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r Γ (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
        (∀ c, (Y c : ExteriorAlgebra ℂ _) =
          quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r F c) →
        DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (κ 0) (κ 1) (κ 2)
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v) Y) := by
  have hfin : (cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ))
      (1 + 1)).Finite := (finite_boxCells diagFrame_separates _ _ _).subset
    (cellsIn_realCell_subset_boxCells diagFrame O _ _ _)
  obtain ⟨C, ε, hC, hε, hε', hb'⟩ := exists_weightedCoeffNorm_quotRead_le_of_mem_admissible hF
    hfin (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
  have hπ := injOn_cellsIn_realCell_diagFrame (a := a) (b := b) (m := m) hH (by rw [ha, h0])
    (by rw [hb, h1]) (by rw [hm, h2]) O κ (k := 1 + 1)
  refine ⟨ε, hε, hε', fun Y hY ↦ ?_⟩
  refine IsGrowthIns.mono (IsGrowthIns.shiftAut ⟨C, hC, fun c ↦ ?_⟩ _) (by linarith)
    (shiftCells_image_cellsIn_subset_diagTorusCellCells h0 h1 h2 ha hb hm hO κ)
  rw [hY]
  exact (hb' c).trans_eq (congrArg (fun t ↦ C * Real.exp ((1 / 2 - ε) * t))
    (finsum_mem_comp_eq_sum_indicator_image hfin hπ (fun τ ↦ fieldStrength _ r 1 c τ ^ 2)))

end SourceGrowth

section FoldLimit

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
/-- **The folds of the truncations converge to the fold** (dominated convergence through the
source's copies): if `X_R = t_R · X₀` with `|t_R| ≤ 1`, `t_R → 1` eventually at every
configuration, the `X_R` local in the open cell `κ₀` of `D(a, b, 2m)` and `X₀` of growth
`e^{(1/2 - ε) ∑ F²}` on it, then `Z_τ[Fold_{κ₀} X_R] → Z_τ[Fold_{κ₀} X₀]` (the copies act on the
scalar factors by a pullback, `isScalarPullback_cellMove_slabCopy`, and carry the growth to the
copies' cells, `isGrowthIns_diagTorus_cellMove_slabCopy`, which are disjoint). -/
theorem tendsto_chamberFunctional_prod_cellMove_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 1 → Circle)
    (hr : 0 < r) {κ₀ : ∀ i, Fin (2 * N i)}
    {X : ℕ → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    {X₀ : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R, DiagTorusCellLocal a b m g s r (κ₀ 0) (κ₀ 1) (κ₀ 2) (X R)) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2)
    (hX₀ : DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (κ₀ 0) (κ₀ 1) (κ₀ 2) X₀)
    {t : ℕ → Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R c, (X R c).1 = ((t R c : ℝ) : ℂ) • (X₀ c).1)
    (ht1 : ∀ R c, |t R c| ≤ 1) (htl : ∀ c, ∀ᶠ R in atTop, t R c = 1) :
    Tendsto (fun R ↦ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w
        ρ M τ r (fun q ↦ ((∏ κ', cellMove (fun c u v x ↦
          slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ (X R) κ') q : _))) atTop
      (𝓝 (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M τ r
        (fun q ↦ ((∏ κ', cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ X₀ κ') q : _)))) := by
  choose φ hφ using fun κ' ↦ by
    have h := isScalarPullback_cellMove_slabCopy a b m g N r hγ hγγ κ₀ κ'
    unfold IsScalarPullback at h
    exact h
  have hη : 0 ≤ 1 / 2 - ε := by linarith
  choose C hC hCb using fun κ' ↦ by
    have h := isGrowthIns_diagTorus_cellMove_slabCopy a b m g N r hγ hγγ ha hb hm hη hX₀ κ'
    unfold DiagTorusCellGrowth IsGrowthIns at h
    exact h
  refine tendsto_chamberFunctional_prod_of_growth _ γ w ρ M τ hr
    (W := fun κ' ↦ diagTorusCellCells a b m g (κ' 0) (κ' 1) (κ' 2)) (C := ∑ κ', C κ') (ε := ε)
    (Eventually.of_forall fun R κ' S ↦ ?_) (fun κ' κ'' h ↦ disjoint_diagTorusCellCells ha hb hm h)
    (Finset.sum_nonneg fun κ' _ ↦ hC κ') hε hε' (Eventually.of_forall fun R κ' c ↦ ?_)
    fun c κ' ↦ ?_
  · exact (diagTorusCellLocal_cellMove_slabCopy a b m g N r hγ hγγ ha hb hm (hX R)
      κ').measurable_repr S
  · exact (weightedCoeffNorm_le_of_eq_smul (hφ κ' X₀ (X R) (t R) (ht R) c) (ht1 _ _)).trans
      ((hCb κ' c).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j)
        (Finset.mem_univ κ')) (Real.exp_pos _).le))
  · filter_upwards [htl (φ κ' c)] with R hR
    exact Subtype.ext ((hφ κ' X₀ (X R) (t R) (ht R) c).trans
      (by rw [hR, Complex.ofReal_one, one_smul]))

end FoldLimit

section TruncQuot

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

omit [DecidableEq s] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
/-- **The truncation as a scalar factor** on `ℤ³ ⧸ Γ`: `ι F^{(R)} = 1{|F_σ| ≤ R, σ ∈ U^{(2)}} · ι F`
with a real factor in `[0, 1]`, equal to `1` for large `R` at every configuration. -/
theorem exists_quotRead_curvatureTrunc_eq_smul_quotient {U : Set (Fin 3 → ℝ)}
    (hU : (cellsIn U (1 + 1)).Finite)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    ∃ t : ℕ → Configuration (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) r 1 → ℝ,
      (∀ (R : ℕ) c, quotRead (QuotientAddGroup.mk' Γ) r
          (curvatureTrunc (cellsIn U (1 + 1)) (R : ℝ) F) c =
        ((t R c : ℝ) : ℂ) • quotRead (QuotientAddGroup.mk' Γ) r F c) ∧
      (∀ (R : ℕ) c, |t R c| ≤ 1) ∧ ∀ c, ∀ᶠ R in atTop, t R c = 1 := by
  classical
  refine ⟨fun R ↦ {c | ∀ σ ∈ cellsIn U (1 + 1), |fieldStrength _ r 1 c
      ⟨QuotientAddGroup.mk' Γ σ.site, σ.dirs⟩| ≤ (R : ℝ)}.indicator 1,
    fun R c ↦ ?_, fun R c ↦ ?_, fun c ↦ ?_⟩
  · dsimp only
    rw [quotRead_curvatureTrunc]
    by_cases h : c ∈ {c : Configuration (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) r 1 |
        ∀ σ ∈ cellsIn U (1 + 1), |fieldStrength _ r 1 c
          ⟨QuotientAddGroup.mk' Γ σ.site, σ.dirs⟩| ≤ (R : ℝ)}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, Complex.ofReal_one,
        one_smul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Complex.ofReal_zero, zero_smul]
  · dsimp only
    by_cases h : c ∈ {c : Configuration (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) r 1 |
        ∀ σ ∈ cellsIn U (1 + 1), |fieldStrength _ r 1 c
          ⟨QuotientAddGroup.mk' Γ σ.site, σ.dirs⟩| ≤ (R : ℝ)}
    · rw [Set.indicator_of_mem h, Pi.one_apply, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact zero_le_one
  · filter_upwards [eventually_ge_atTop ⌈∑ σ ∈ hU.toFinset, |fieldStrength _ r 1 c
      ⟨QuotientAddGroup.mk' Γ σ.site, σ.dirs⟩|⌉₊] with R hR
    have hc : c ∈ {c : Configuration (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) r 1 |
        ∀ σ ∈ cellsIn U (1 + 1), |fieldStrength _ r 1 c
          ⟨QuotientAddGroup.mk' Γ σ.site, σ.dirs⟩| ≤ (R : ℝ)} := fun σ hσ ↦
      (Finset.single_le_sum (f := fun σ ↦ |fieldStrength _ r 1 c
        ⟨QuotientAddGroup.mk' Γ σ.site, σ.dirs⟩|)
        (fun _ _ ↦ abs_nonneg _) (hU.mem_toFinset.2 hσ)).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast hR))
    exact Set.indicator_of_mem hc 1

end TruncQuot

section SourceChessboard

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `D(a, b, 2m)` for the cell integrands of growth with local
truncations** (reduction of [QED3, eq:slab-chessboard-rectangular], QED3.tex 31a47c5
L2047–2052, beyond the bounded class; the class of the source's `𝒜(Q_κ)` and of its copies): if
each `G_κ` is the limit of a family `X_{R,κ} = t_{R,κ} · G_κ` (`|t_{R,κ}| ≤ 1`, `t_{R,κ} = 1` for
large `R` at every configuration) of insertions local in the cells moved by `v`
(`DiagTorusCellLocal` of `T_{-v} X_{R,κ}`), and `T_{-v} G_κ` has growth `e^{(1/2 - ε) ∑ F²}` on the
open cell `κ` (`DiagTorusCellGrowth`), then

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^v_κ G_κ]^{1/N}` in `ℂ`,  `N = ∏_i 2Nᵢ`,

on the background `τ_{-v}^* τ_D`, `Z[Fold^v_κ G_κ] ≥ 0`: the limit `R → ∞` of
`norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy` at `X_R` (dominated convergence on
both sides, `tendsto_chamberFunctional_prod_of_growth`,
`tendsto_chamberFunctional_prod_cellMove_slabCopy`). NOT the source statement in the cells (the
offsets of `norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy`, Divergences
LP1-GRASSMANN-SLAB (ii)). -/
theorem norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth
    (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ}
    {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (v : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
            (slabCopy (diagTorusFrameShift a b m g s r c)
              (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have hη : 0 ≤ 1 / 2 - ε := by linarith
  have hinv (Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) Y) = Y := by
    rw [map_neg, shiftAut_neg, MulAut.apply_inv_self]
  choose C hC hCb using fun κ ↦ by
    have h := IsGrowthIns.shiftAut (hG κ)
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
    rw [hinv] at h
    unfold IsGrowthIns at h
    exact h
  have hL := tendsto_chamberFunctional_prod_of_growth
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
    (pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
      (diagTorusBackground a b (2 * m) 1 1 1)) hr (Y := X) (Y₀ := G)
    (W := fun κ ↦ shiftCells (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
      (diagTorusCellCells a b m g (κ 0) (κ 1) (κ 2)))
    (C := ∑ κ, C κ) (ε := ε) (l := atTop) (Eventually.of_forall fun R κ S ↦ by
      have h := IsLocalIns.shiftAut (hX R κ)
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
      rw [hinv] at h
      exact h.measurable_repr S)
    (fun κ κ' h ↦ Set.disjoint_left.2 fun c h1 h2 ↦ Set.disjoint_left.1
      (disjoint_diagTorusCellCells (k := 1 + 1) ha hb hm h) h1 h2)
    (Finset.sum_nonneg fun κ _ ↦ hC κ) hε hε' (Eventually.of_forall fun R κ c ↦
      (weightedCoeffNorm_le_of_eq_smul (ht R κ c) (ht1 R κ c)).trans ((hCb κ c).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j)
          (Finset.mem_univ κ)) (Real.exp_pos _).le)))
    fun c κ ↦ (htl κ c).mono fun R hR ↦
      Subtype.ext (by rw [ht R κ c, hR, Complex.ofReal_one, one_smul])
  have hRHS (κ : ∀ i, Fin (2 * N i)) : Tendsto (fun R : ℕ ↦ chamberFunctional
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
        (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
      (fun c u u' x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
        (slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
      κ (X R κ) κ') q : _))) atTop (𝓝 (chamberFunctional
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
        (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
      (fun c u u' x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
        (slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
      κ (G κ) κ') q : _)))) := by
    obtain ⟨φ, hφ⟩ := isScalarPullback_shiftFun (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))
    have key := tendsto_chamberFunctional_prod_cellMove_slabCopy a b m g N r hγ hγγ ha hb hm w ρ
      M (diagTorusBackground a b (2 * m) 1 1 1) hr (κ₀ := κ)
      (X := fun R ↦ shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))
        (X R κ))
      (X₀ := shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (G κ))
      (fun R ↦ hX R κ) hε hε' (hG κ) (t := fun R c ↦ t R κ (φ c))
      (fun R c ↦ hφ (G κ) (X R κ) (t R κ) (ht R κ) c) (fun R c ↦ ht1 R κ (φ c))
      (fun c ↦ htl κ (φ c))
    rw [chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr v (G κ) κ]
    exact key.congr fun R ↦
      (chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr v (X R κ) κ).symm
  have hnn (R : ℕ) (κ : ∀ i, Fin (2 * N i)) :=
    chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg a b m g N r hγ hγγ ha hb
      hm hw hρ M hr v (X R) (hX R) κ
  have hN : 0 < (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)).re := by
    have h : (0 : ℝ) < ((∏ i, (2 * N i) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ ↦ by have := NeZero.pos (N i); omega
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  refine le_of_tendsto_of_tendsto' ((Complex.continuous_ofReal.tendsto _).comp hL.norm)
    (tendsto_finsetProd _ fun κ _ ↦ ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl
      (Complex.nonneg_iff.1 (ge_of_tendsto' (hRHS κ) fun R ↦ hnn R κ)).1) hN).tendsto.comp
        (hRHS κ))) fun R ↦ ?_
  exact norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy a b m g N r hγ hγγ ha hb hm hw
    hρ M hr v (X R) (hX R)

open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `D(a, b, 2m)` at the source's class `𝒜(Q_κ)`** ([QED3]
`eq:slab-chessboard-rectangular`, QED3.tex 31a47c5 L2047–2052, with `‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}`
of `eq:slab-chessboard-norm` L2036–2041, on `D(a, b, 2m)` in the diagonal frame): for the open
cells `Q_κ` of the diagonal frame with doubled offsets `O = (0, 0, -1) + 2ℓ(v)` and doubled width
`2H` (`eq:slab-cells` L2018–2023, `2g₀ = 2g₁ = g₂ = H`), `a = N₀ · 2g₀`, `b = N₁ · 2g₁`,
`m = N₂ g₂`, and the cell integrands `G_κ = ι F_κ` of the source's class, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)`
(`eq:slab-admissible-product` L1552–1565, box factors of growth `eq:slab-box-growth`
L1484–1487),

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^v_κ G_κ]^{1/N}` in `ℂ`,  `N = ∏_i 2Nᵢ`,

on the background `τ_{-v}^* τ_D` of `D(a, b, 2m)`, with the copies `Fold^v` of the cells `Q_κ`
and `Z[Fold^v_κ G_κ] ≥ 0`: `norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth`
at the truncations `F_κ^{(R)}` (`diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc`,
`exists_quotRead_curvatureTrunc_eq_smul_quotient`) with the growth of `ι F_κ` on its cell
(`exists_isGrowthIns_shiftAut_quotRead`). The class is the source's. NOT the source statement in
the cells: covered are the offsets `o₋ ≡ o₊ (mod 2)`, `o₃ ∈ 1/2 + ℤ` with one even width `h = H`;
the others are owed (Divergences LP1-GRASSMANN-SLAB (ii)). -/
theorem norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_admissible
    (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {H : ℕ}
    (h0 : 2 * g 0 = H) (h1 : 2 * g 1 = H) (h2 : g 2 = H) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (v : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ i, O i = ![0, 0, -1] i + 2 * dotInt (diagFrame i) v)
    {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
            (slabCopy (diagTorusFrameShift a b m g s r c)
              (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have hH : 0 < H := by
    have h := NeZero.pos a
    rw [ha, h0] at h
    exact Nat.pos_of_ne_zero fun h' ↦ by simp [h'] at h
  have hfin (κ : ∀ i, Fin (2 * N i)) : (cellsIn (realCell diagFrame O (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells diagFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells diagFrame O _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      ∀ R κ c, (GR R κ c : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (curvatureTrunc (cellsIn (realCell diagFrame O (2 * (H : ℤ))
            fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)) R (F κ)) c :=
    ⟨fun R κ c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible (hfin κ) (hF κ) R) _ c⟩,
      fun _ _ _ ↦ rfl⟩
  have hO' (i : Fin 3) : O i + 2 * dotInt (diagFrame i) (-v) = ![0, 0, -1] i := by
    rw [hO i]
    simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  choose ε hε hε' hgr using fun κ ↦
    exists_isGrowthIns_shiftAut_quotRead hH h0 h1 h2 ha hb hm hO' κ (hF κ)
  obtain ⟨ε₀, hε₀, hε₀', hε₀κ⟩ := exists_pos_le_half_forall_le hε
  choose t ht ht1 htl using fun κ ↦ exists_quotRead_curvatureTrunc_eq_smul_quotient
    (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (r := r) (hfin κ) (F κ)
  exact norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth a b m g N r hγ hγγ ha
    hb hm hw hρ M hr v G (X := GR) (fun R κ ↦ diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc
      hr h0 h1 h2 ha hb hm hO' (j := fun i ↦ (κ i : ℕ)) (fun _ ↦ Int.cast_natCast _) (hF κ) R
      (hGR R κ)) hε₀ hε₀'
    (fun κ ↦ IsGrowthIns.mono_exp (hgr κ (G κ) (hG κ)) (by linarith [hε₀κ κ]))
    (t := fun R κ ↦ t κ R) (fun R κ c ↦ by rw [hGR, hG]; exact ht κ R c)
    (fun R κ c ↦ ht1 κ R c) (fun κ c ↦ htl κ c)

end SourceChessboard

end AbelianGauge
