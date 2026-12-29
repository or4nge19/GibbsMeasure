/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusChessboard

/-!
# The fold along `ℓ₊` with two layers of open cells per slab

[QED3] `eq:slab-chessboard-diagonal` at `𝕋 = D'(n/2, n, n)` (QED3.tex 31a47c5 L2068–2072, proof
L2081–2084, L2140–2143) for the cell width `h = 2`. The fold along `ℓ₊` of DiagonalPlusFold uses
standard slabs of height `H = 2j`, `j > 1`: the dual chain trace requires gaps `> 2` between the
levels (`chamberFunctional_slabTwist_eq_tsum_inner`, hypotheses `hgap`, `hg2`;
`dualSlabOp_reflect_of_gap`, `hgA`), and the seam gauge of a slab of height `2` would have to be
`1` and `-1` at the sites of height `1` (`planeSeamGauge_diagPlus_lower`,
`planeSeamGauge_diagPlus_upper`). The source's fold Hölder inequality allows any equal slab height
`h'` of admissible mirrors with `p = 2kh'` (`prop:slab-fold-holder`, L1940–1988). This file takes
`h' = 2h`: every slab of height `H = 2j` carries the two layers of open cells of width `j` between
its levels, and the reflected copies of a slab exchange its two layers.

* **The doubled translation** (`MeasureTheory.GibbsMeasure.slabCopy_sq_zero_mul_pow`,
  `antidiagShiftAut_two_mul`): the copy from the slab `0` to the slab `l` of the dihedral group of
  `T²`, composed with `T^{2n}`, is the copy of the dihedral group of `T` from the layer `2n + i` to
  the layer `2l + i'`, `i' = i` for even `l` and `1 - i` for odd `l`.
* **The slab insertions of two layers** (`exists_slabLayer_diagPlus_of_le`,
  `exists_slabLayers_diagPlus_pair`, `pairLayer`): open cells of width `j` inside the standard slab
  `[0, 2j]` along `ℓ₊` give one slab insertion; the slab `l` carries the layers `2l`, `2l + 1`.
* **The fold Hölder inequality with two layers per slab**
  (`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_pair`;
  `chamberFunctional_diagTorus_shiftAut_eq_gaugeAut_antidiagSeam`): for cells of width `j > 1`,
  `‖Z_{D'}[∏_κ ι_π F_κ]‖^{2K+2} ≤ ∏_n ‖Z_D[T_w ∏_l M_{n,l} L_n]‖`, `L_n` the slab `n` of two layers.
* **The arrays of copies along `ℓ₊`** (`norm_chamberFunctional_diagTorus_copyArray_le_of_growth`,
  `norm_chamberFunctional_diagTorus_copyArray_le`): any array whose entry at the cell `κ''` is the
  source's copy `S C(σ κ'' → κ''₁) S⁻¹ G_{κ''[1 ↦ σ κ'']}` is bounded by the chessboard of `D`; the
  entries are local with growth in their cells (`diagTorusCellLocal_shiftAut_conj_slabCopy`,
  `isGrowthIns_diagTorus_shiftAut_conj_slabCopy`, `isScalarPullback_conj_slabCopy`) and their
  folds are the folds of the integrands without a parity argument
  (`chamberFunctional_translate_prod_cellMove_conj_slabCopy`).
* **The arrays of the slabs of two layers** (`pairCopyEquiv`,
  `prod_plusCopy_pair_eq_prod_conj_slabCopy`, `norm_chamberFunctional_diagTorus_pairArray_le`):
  the copy `M_{n,l}` of the slab `n` carries its layer `i` to the layer `c(l, i)` as the source's
  copy from the layer `2n + i`; every cell is the source of `2K + 2` entries
  (`prod_prod_update_pairCopy_eq_prod_pow`).
* **[QED3, eq:slab-chessboard-diagonal] for every even height width**
  (`norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy_pair` at `D'(a, b, 2m)`, `N₁` odd,
  `h = 2j ≥ 2`; `norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy_of_pos` at the source torus
  `D'(n/2, n, n)`): this covers `h = 2`; every `h ≥ 2`, odd included, with the wall copies, is
  `norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy` (DiagonalPlusWallPairs). NOT the source
  statement in the cells (one offset `o = (-1, 1, -1/2)`, even `h`). The cubic companion is in
  `DiagonalMinusChessboard`; Divergences LP1-GRASSMANN-SLAB (ii).

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-trace` (L1832–1841), `prop:slab-fold-holder`
  (L1940–1988), `eq:slab-cells` (L2018–2023), `eq:slab-chessboard-norm` (L2036–2044),
  `thm:slab-chessboard` (L2045–2072), its proof (L2081–2084, L2140–2143).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Finset Matrix CubicalCochain CubicalCell ExteriorAlgebra
  AffineSignedPerm RandomField LatticeGauge

/-! ### The copies of the doubled translation -/

namespace MeasureTheory.GibbsMeasure

variable {G : Type*} [Group G] {T Θ : G}

/-- **The doubled translation keeps the dihedral relations**: `Θ T² Θ = T⁻²`. -/
theorem mul_sq_mul_eq_inv_sq (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) :
    Θ * T ^ 2 * Θ = (T ^ 2)⁻¹ := by
  calc Θ * T ^ 2 * Θ = Θ * T * (Θ * Θ) * T * Θ := by rw [hΘ, mul_one, pow_two, ← mul_assoc]
    _ = (Θ * T * Θ) * (Θ * T * Θ) := by simp only [mul_assoc]
    _ = (T ^ 2)⁻¹ := by rw [hΘT, pow_two, _root_.mul_inv_rev]

/-- **The copies of the doubled translation are copies of the translation** (the copies
`G^{[κ']}` of QED3.tex 31a47c5 L2025–2030 for slabs of two layers): the copy from the slab `0` to
the slab `l` of the dihedral group of `T²` and `Θ`, composed with `T^{2n}`, is the copy of the
dihedral group of `T` and `Θ` from the layer `2n + i` to the layer `2l + i'`, `i < 2`, `i' = i`
for even `l` and `i' = 1 - i` for odd `l` (`slabCopy_eq_zpow`). -/
theorem slabCopy_sq_zero_mul_pow (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (n l : ℕ) {i : ℕ}
    (hi : i < 2) :
    slabCopy (T ^ 2) Θ 0 l * (T ^ 2) ^ n =
      slabCopy T Θ (2 * n + i) (2 * l + if Even l then i else 1 - i) := by
  have e2 (k : ℤ) : (T ^ 2) ^ k = T ^ (2 * k) := by
    rw [_root_.zpow_mul]
    norm_cast
  have en : (T ^ 2) ^ n = T ^ (2 * (n : ℤ)) := by
    rw [← e2, _root_.zpow_natCast]
  rw [slabCopy_eq_zpow hΘ (mul_sq_mul_eq_inv_sq hΘ hΘT), slabCopy_eq_zpow hΘ hΘT, en]
  by_cases hl : Even l
  · have hp : Even (2 * n + i + (2 * l + i)) := ⟨n + l + i, by ring⟩
    rw [ite_eq_left (by simpa using hl), ite_eq_left hl, ite_eq_left hp, e2, ← _root_.zpow_add]
    congr 1
    push_cast
    ring
  · have hp : ¬Even (2 * n + i + (2 * l + (1 - i))) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨n + l, by omega⟩
    rw [ite_eq_right (by simpa using hl), ite_eq_right hl, ite_eq_right hp, e2,
      zpow_mul_mul_zpow_of_dihedral hΘ hΘT]
    congr 2
    have h1 : ((1 - i : ℕ) : ℤ) = 1 - i := by omega
    push_cast [h1]
    ring

end MeasureTheory.GibbsMeasure

namespace AbelianGauge

/-! ### The doubled antidiagonal translation -/

section DoubledShift

variable (a b c : ℕ) {s : Type*} [Fintype s] [DecidableEq s]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))] (r : ℝ)

omit [Fintype s] [DecidableEq s] in
open Classical in
/-- **The translation down by two antidiagonal slabs of width `2g` is the square of the
translation down by one**: `antidiagShiftAut (2g) = (antidiagShiftAut g)²`. -/
theorem antidiagShiftAut_two_mul (g : ℕ) :
    antidiagShiftAut a b c s r (2 * g) = antidiagShiftAut a b c s r g ^ 2 := by
  rw [antidiagShiftAut_eq_shiftAut, antidiagShiftAut_eq_shiftAut, pow_two, shiftAut_mul,
    ← map_add]
  congr 2
  push_cast
  rw [mul_smul, two_smul, neg_add]

end DoubledShift

/-! ### Open cells inside a slab along `ℓ₊` -/

section PlusLayerIn

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

/-- **The fermion sites of an open cell of the diagonal frame inside the doubled `ℓ₊`-range
`[2 (h(v) + o), 2 (h(v) + H)]`, read at `v`, have heights in `(o, H)`.** -/
theorem planeHeight_sub_of_mem_boxSites_diagPlus_of_le {s : Type*} {v : PlaneCylinder S}
    {A : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ} {o H : ℤ}
    (hA : 2 * (planeHeight hS v + o) ≤ A 1 + W * κ 1)
    (hW : A 1 + W * (κ 1 + 1) ≤ 2 * (planeHeight hS v + H))
    {x : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s}
    (hx : x ∈ boxSites (realCell diagFrame A W κ)) :
    o < planeHeight hS (planeCylinderHom S x.1.1 - v) ∧
      planeHeight hS (planeCylinderHom S x.1.1 - v) < H := by
  have hc : intVec x.1.1 ∈ realCell diagFrame A W κ := hx fun i ↦ by simp
  have h1 := hc 1
  rw [realDot_intVec, dotInt_diagFrame_one] at h1
  have h₁ : A 1 + W * κ 1 < 2 * (x.1.1 0 + x.1.1 1) := by exact_mod_cast h1.1
  have h₂ : 2 * (x.1.1 0 + x.1.1 1) < A 1 + W * (κ 1 + 1) := by exact_mod_cast h1.2
  rw [map_sub, planeHeight_planeCylinderHom_diagPlus]
  constructor <;> omega

/-- **The fermion sites of an open cell of the diagonal frame inside the doubled `ℓ₊`-range
`[2 (h(v) + o), 2 (h(v) + H)]`, read at `v`, lie in the standard block.** -/
theorem mem_stdChamberBlock_of_mem_boxSites_diagPlus_of_le {s : Type*} {v : PlaneCylinder S}
    {A : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ} {o H : ℤ}
    (hA : 2 * (planeHeight hS v + o) ≤ A 1 + W * κ 1)
    (hW : A 1 + W * (κ 1 + 1) ≤ 2 * (planeHeight hS v + H))
    {x : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s}
    (hx : x ∈ boxSites (realCell diagFrame A W κ)) :
    (planeCylinderHom S x.1.1 - v, x.1.2) ∈
      stdChamberBlock (planeHeight hS) diagPlusNormal o H := by
  obtain ⟨h₁, h₂⟩ := planeHeight_sub_of_mem_boxSites_diagPlus_of_le hS hA hW hx
  have hk := leadSign_inv_smul_eq_one_or diagPlusNormal_dvd_two x.1.2
  simp only [stdChamberBlock, chamberKey, Set.mem_ofPred_eq]
  rcases hk with hk | hk <;> rw [hk] <;> omega

/-- **A box inside the doubled `ℓ₊`-range of the slab lies in the box of the slab**: the box
`(lo, hi)` with `2 (h(v) + o) ≤ lo₁`, `hi₁ ≤ 2 (h(v) + H)` is contained in the box with the
`ℓ₊`-range `(2 (h(v) + o), 2 (h(v) + H))` and the same other ranges (`boxCells_mono`). -/
theorem boxCells_subset_update_diagPlus {lo hi : Fin 3 → ℤ} {v : PlaneCylinder S} {o H : ℤ}
    (hlo : 2 * (planeHeight hS v + o) ≤ lo 1) (hhi : hi 1 ≤ 2 * (planeHeight hS v + H)) (k : ℕ) :
    boxCells diagFrame lo hi k ⊆ boxCells diagFrame
      (Function.update lo 1 (2 * (planeHeight hS v + o)))
      (Function.update hi 1 (2 * (planeHeight hS v + H))) k := by
  refine boxCells_mono (fun μ ↦ ?_) fun μ ↦ ?_
  · by_cases hμ : μ = 1
    · subst hμ
      rwa [Function.update_self]
    · rw [Function.update_of_ne hμ]
  · by_cases hμ : μ = 1
    · subst hμ
      rwa [Function.update_self]
    · rw [Function.update_of_ne hμ]

/-- **The slab insertion of open cells of the diagonal frame inside a slab along `ℓ₊`** (the case
of `exists_slabLayer_of_mem_admissible` at open cells `Q_κ = realCell diagFrame O 2W κ` of width
`W > 0` whose doubled `ℓ₊`-ranges lie in `[2h(u), 2(h(u) + H)]`, read at `u` on the cylinder
along `ℓ₊` of a section `S ≤ D(a, b, c)`, in the standard slab `[0, H]`; for `W = H` the cells of
one layer, `exists_slabLayer_diagPlus`; a step of the proof of [QED3,
eq:slab-chessboard-diagonal] (QED3.tex 31a47c5 L2068–2072), "group the cell integrands into
layers" (L2081), with the slab height `h' = 2h` of `prop:slab-fold-holder` (L1940–1988); the
source statement is proved in `norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy_of_pos`):
for injective cells `κ_j` with the other frame heights in one period and `F_j ∈ 𝒜(Q_{κ_j})`,
there is a function `f` of the variables of the standard slab with fermion fields at heights in
`(0, H)`, measurable coefficients, `‖f(D)‖₁` times the slab weight at most `C` times a slab
Gaussian, which read at `u` on every torus of the cylinder with an injective placement of the
block, and placed there, is `∏_j ι_π F_j`. -/
theorem exists_slabLayer_diagPlus_of_le
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {H : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H)]
    {r : ℝ} [Fact (0 < r)] {a b c : ℤ} (hSΓ : S ≤ diagTorus a b c) {W : ℤ} (hW : 0 < W)
    (u : PlaneCylinder S) {O : Fin 3 → ℤ} {k' : ℕ} {κs : Fin k' → Fin 3 → ℤ}
    (hκs : Function.Injective κs) (hκlo : ∀ j, 2 * planeHeight hS u ≤ O 1 + 2 * W * κs j 1)
    (hκhi : ∀ j, O 1 + 2 * W * (κs j 1 + 1) ≤ 2 * (planeHeight hS u + H))
    (hκ₀ : ∀ j, 0 ≤ κs j 0 ∧ W * (κs j 0 + 1) ≤ 2 * a)
    (hκ₂ : ∀ j, 0 ≤ κs j 2 ∧ W * (κs j 2 + 1) ≤ c)
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * W) (κs j))) :
    ∃ f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (diagOfs ()) H →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs ()) H ×ₗ Fin 2 → ℂ),
      (∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagPlusNormal
          (Fin 2 ⊕ Fin 2) (diagOfs ()) H |
            diagOfs () < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H}) ∧
      (∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
        (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (f D) K) ∧
      (∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (v' : PlaneCylinder S) (o'' : ℤ) D,
        weightedCoeffNorm (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
          (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)) (fun _ ↦ 1) (f D) *
          slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
            v' o'' D ≤
          C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v' o'' D) ∧
      ∀ {T : Type} [AddCommGroup T] [Fintype T] (q : PlaneCylinder S →+ T)
        (π : (Fin 3 → ℤ) →+ T), (∀ x, q (planeCylinderHom S x) = π x) →
        (Function.Injective fun y : chainBlockSite (planeHeight hS) diagPlusNormal
          (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦ (chamberProj q u y.1.1, y.1.2)) →
        ∀ (A : CubicalCell T (Fin 3) 1 → ℝ) (z : cocycles ℤ (fun i ↦ π (Pi.single i 1)) (1 + 1)),
          ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
            chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj q u y.1.1, y.1.2)))
            (f (readSlab q (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 u (diagOfs ()) H
              (A, (z : CubicalCell T (Fin 3) (1 + 1) → ℤ)))) =
            (List.ofFn fun j ↦ quotRead π r (F j)
              ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1)).prod := by
  have hlo : ∀ j, 2 * (planeHeight hS u + diagOfs ()) ≤ O 1 + 2 * W * κs j 1 :=
    fun j ↦ by rw [show diagOfs () = 0 from rfl, add_zero]; exact hκlo j
  have hbox (j : Fin k') (k : ℕ) := boxCells_subset_update_diagPlus hS
    (lo := fun μ ↦ O μ + 2 * W * κs j μ) (hi := fun μ ↦ O μ + 2 * W * (κs j μ + 1)) (v := u)
    (o := diagOfs ()) (H := H) (hlo j) (hκhi j) k
  refine (exists_slabLayer_of_mem_admissible (δ := 0) hF (fun j j' hjj' ↦ disjoint_realCell
      (by omega) fun h ↦ hjj' (hκs h)) (planeCylinderHom S) u diagFrame_separates
      (lo := fun j μ ↦ O μ + 2 * W * κs j μ)
      (hi := fun j μ ↦ O μ + 2 * W * (κs j μ + 1)) (o := diagOfs ()) (H := H)
      (fun j ↦ cellsIn_realCell_subset_boxCells _ _ _ _ 1)
      (fun j ↦ cellsIn_realCell_subset_boxCells _ _ _ _ (1 + 1))
      (fun j b hb ↦ mem_slabWindowCells_of_mem_boxCells_diagPlus hS hfin
        (Function.update_self _ _ _) (Function.update_self _ _ _) (hbox j 1 hb))
      (fun j σ hσ ↦ mem_slabWindowCells_of_mem_boxCells_diagPlus hS hfin
        (Function.update_self _ _ _) (Function.update_self _ _ _) (hbox j (1 + 1) hσ))
      (fun j σ hσ ↦ mem_interiorCells_of_mem_boxCells_diagPlus hS hfin
        (Function.update_self _ _ _) (Function.update_self _ _ _)
        (hbox j (1 + 1) (cellsIn_realCell_subset_boxCells _ _ _ _ _ hσ))) ?_
      (P := fun y ↦ y.1 ∈ stdChamberBlock (planeHeight hS) diagPlusNormal (diagOfs ()) H)
      (fun j x hx ↦ mem_stdChamberBlock_of_mem_boxSites_diagPlus_of_le hS (hlo j)
        (hκhi j) hx)).elim
    fun f hf ↦ ⟨f, fun D ↦ supportAlg_mono (A := {y : chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H | ∃ j, ∃ x ∈ boxSites (s := Fin 2 ⊕ Fin 2)
        (realCell diagFrame O (2 * W) (κs j)),
          y.1 = ((planeCylinderHom S x.1.1 - u, x.1.2), x.2)})
      (fun y ⟨j, x, hx, hy⟩ ↦ by
        have h := planeHeight_sub_of_mem_boxSites_diagPlus_of_le hS (hlo j) (hκhi j) hx
        change diagOfs () < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H
        rw [hy]
        exact h) (hf.1 D), hf.2.1, hf.2.2.1, hf.2.2.2⟩
  intro σ hσ σ' hσ' h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hσ
  obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hσ'
  obtain ⟨h1, h2⟩ := CubicalCell.mk.inj h
  have b₀ : O 0 + 2 * W * κs j 0 < 2 * (σ.site 0 - σ.site 1) ∧
      2 * (σ.site 0 - σ.site 1) < O 0 + 2 * W * (κs j 0 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj (0 : Fin 3)
    rwa [dotInt_diagFrame_zero] at h
  have b₀' : O 0 + 2 * W * κs j' 0 < 2 * (σ'.site 0 - σ'.site 1) ∧
      2 * (σ'.site 0 - σ'.site 1) < O 0 + 2 * W * (κs j' 0 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj' (0 : Fin 3)
    rwa [dotInt_diagFrame_zero] at h
  have b₂ : O 2 + 2 * W * κs j 2 < 2 * σ.site 2 ∧
      2 * σ.site 2 < O 2 + 2 * W * (κs j 2 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj (2 : Fin 3)
    rwa [dotInt_diagFrame_two] at h
  have b₂' : O 2 + 2 * W * κs j' 2 < 2 * σ'.site 2 ∧
      2 * σ'.site 2 < O 2 + 2 * W * (κs j' 2 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj' (2 : Fin 3)
    rwa [dotInt_diagFrame_two] at h
  have m₀ := mul_nonneg hW.le (hκ₀ j).1
  have m₀' := mul_nonneg hW.le (hκ₀ j').1
  have m₂ := mul_nonneg hW.le (hκ₂ j).1
  have m₂' := mul_nonneg hW.le (hκ₂ j').1
  have u₀ := (hκ₀ j).2
  have u₀' := (hκ₀ j').2
  have u₂ := (hκ₂ j).2
  have u₂' := (hκ₂ j').2
  refine CubicalCell.ext (eq_of_planeCylinderHom_eq_diagPlus hS hSΓ (sub_left_inj.1 h1) ?_ ?_) h2
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

end PlusLayerIn

/-! ### The slabs of two layers of open cells along `ℓ₊` on `D(a, b, c)` -/

/-- **The layer `2l + i` of the slab `l`** of a slab of two layers (`i < 2`), among the
`2L + 2 = 2 (2K + 2)` layers of a brick: `finProdFinEquiv (l, i) = i + 2l`. -/
def pairLayer {K L : ℕ} (hL : L = 2 * K + 1) (l : Fin (2 * K + 2)) (i : Fin 2) :
    Fin (2 * L + 2) :=
  finCongr (by omega) (finProdFinEquiv (l, i))

theorem pairLayer_val {K L : ℕ} (hL : L = 2 * K + 1) (l : Fin (2 * K + 2)) (i : Fin 2) :
    (pairLayer hL l i : ℕ) = 2 * l + i := by
  simp only [pairLayer, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

/-- **The layers of the slabs of two layers enumerate the layers**: `(l, i) ↦ 2l + i`. -/
def pairLayerEquiv {K L : ℕ} (hL : L = 2 * K + 1) : Fin (2 * K + 2) × Fin 2 ≃ Fin (2 * L + 2) :=
  finProdFinEquiv.trans (finCongr (by omega))

theorem pairLayerEquiv_apply {K L : ℕ} (hL : L = 2 * K + 1) (p : Fin (2 * K + 2) × Fin 2) :
    pairLayerEquiv hL p = pairLayer hL p.1 p.2 := rfl

section PlusLayerPairs

variable {a b c : ℤ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus a b c ∧ diagPlusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hSec in
/-- **The slab insertions of two layers of open cells of the diagonal frame along `ℓ₊` on
`D(a, b, c)`** (the insertions `F_l` of the fold Hölder inequality along `ℓ₊` with the slab height
`h' = 2h` of [LP1] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1940–1988; a step of the proof of
[QED3, eq:slab-chessboard-diagonal] (L2068–2072), "group the cell integrands into layers" (L2081),
for the operation `D'(n/2, n, n) → D(n/2, n, n)` (L2133–2143)): for a base point `x₀`, the brick
`0 ≤ κ_μ < 2N_μ + 2`, `N₁ = 2K + 1`, of open cells `Q_κ = realCell diagFrame O 2j κ` of width `j`
(`O₁ = 2h(x₀)`, walls `x₁ + x₂ ≡ h(x₀) mod j`) with `(2N₀ + 2) j ≤ 2a`, `b = (2K + 2) j`,
`(2N₂ + 2) j ≤ c`, and `F_κ ∈ 𝒜(Q_κ)`, the standard slab `[0, H]`, `H = 2j`, read at `x₀ + l v`
(`v = j m`) carries the two layers `2l`, `2l + 1` (`pairLayer`): there are insertions `F_l` with
fermion fields at heights in `(0, H)`, measurable coefficients and one slab-Gaussian domination,
which read at `x₀ + l v` on every torus with an injective placement are the products of `ι_π F_κ`
over the layers `κ₁ = 2l + i`, and for every seam gauge `G` equal to `1` below `H` the even
product `∏_κ ι_π F_κ` on `D(a, b, c)` is the ordered product over the slabs of the `F_l`, gauged
by `G` on the last slab. -/
theorem exists_slabLayers_diagPlus_pair [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {j : ℤ} {v : PlaneCylinder S} {H : ℤ} (hv : v = j • planeCylinderHom S diagPlusNormal)
    (hH : H = planeHeight hS v + diagOfs ())
    [Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H)]
    {r : ℝ} [Fact (0 < r)] (hj : 0 < j) {N : Fin 3 → ℕ} {K : ℕ} (hN : N 1 = 2 * K + 1)
    (ha : (2 * N 0 + 2) * j ≤ 2 * a) (hb : b = (2 * K + 2) * j) (hc : (2 * N 2 + 2) * j ≤ c)
    (x₀ : PlaneCylinder S) {O : Fin 3 → ℤ} (ho : O 1 = 2 * planeHeight hS x₀)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * j) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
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
            (List.ofFn fun i ↦ quotRead π r (F (Fin.insertNth 1 (pairLayer hN l
              ((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
                Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1)
              ((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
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
  obtain ⟨κs, hκs⟩ : ∃ κs : Fin (2 * K + 2) → Fin (Fintype.card (Fin 2 × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2))) → ∀ μ, Fin (2 * N μ + 2), ∀ l i, κs l i =
        Fin.insertNth 1 (pairLayer hN l ((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
          Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1)
          ((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
            Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).2 := ⟨_, fun _ _ ↦ rfl⟩
  have hinj : ∀ l, Function.Injective fun i μ ↦ ((κs l i μ : ℕ) : ℤ) := fun l i i' h ↦ by
    have h' : κs l i = κs l i' := funext fun μ ↦ Fin.ext (Nat.cast_inj (R := ℤ).1 (congrFun h μ))
    rw [hκs, hκs] at h'
    obtain ⟨h₁, h₂⟩ := Fin.insertNth_injective2 h'
    have h₃ : (l, ((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1) =
        (l, ((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
          Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i').1) :=
      (pairLayerEquiv hN).injective h₁
    exact (Fintype.equivFin _).symm.injective (Prod.ext (congrArg Prod.snd h₃) h₂)
  have hrow : ∀ l i, ((κs l i 1 : ℕ) : ℤ) = 2 * (l : ℕ) +
      (((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1 : ℕ) := fun l i ↦ by
    rw [hκs, Fin.insertNth_apply_same, pairLayer_val]
    push_cast
    ring
  have hκlo : ∀ (l : Fin (2 * K + 2)) i, 2 * planeHeight hS (x₀ + (l : ℕ) • v) ≤
      O 1 + 2 * j * ((κs l i 1 : ℕ) : ℤ) := fun l i ↦ by
    rw [hrow, ho, map_add, map_nsmul, nsmul_eq_mul, hv2]
    have : (0 : ℤ) ≤ (((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1 : ℕ) := Int.natCast_nonneg _
    nlinarith
  have hκhi : ∀ (l : Fin (2 * K + 2)) i, O 1 + 2 * j * (((κs l i 1 : ℕ) : ℤ) + 1) ≤
      2 * (planeHeight hS (x₀ + (l : ℕ) • v) + H) := fun l i ↦ by
    rw [hrow, ho, map_add, map_nsmul, nsmul_eq_mul, hv2, hH2]
    have : (((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1 : ℤ) ≤ 1 := by
      have := (((Fintype.equivFin (Fin 2 × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i).1).isLt
      omega
    nlinarith
  have hbd : ∀ (μ : Fin 3) (κ : Fin (2 * N μ + 2)), 0 ≤ ((κ : ℕ) : ℤ) ∧
      j * (((κ : ℕ) : ℤ) + 1) ≤ (2 * N μ + 2) * j := fun μ κ ↦ by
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
    exists_slabLayer_diagPlus_of_le hS hfin hSΓ hj (x₀ + (l : ℕ) • v) (hinj l) (hκlo l)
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
        (((Equiv.prodAssoc _ _ _).symm.trans ((pairLayerEquiv hN).prodCongr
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

end PlusLayerPairs

/-! ### The fold Hölder inequality along `ℓ₊` with two layers per slab -/

section PlusPairHolder

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]

/-- **The translate `T_w` on the background of `D` is the seam gauge**: for
`w = (b - 1)(e₀ + e₁)`, `Z_{τ_D}[T_w Y] = Z_{τ_D}[g Y]`, `g = -1` on the levels
`x₀ + x₁ ≡ 0, 1 (mod 2b)` (`chamberFunctional_shiftAut`,
`diagTorusBackground_mul_gaugeLinkField_antidiagSeam`, `chamberFunctional_gaugeAut`). -/
theorem chamberFunctional_diagTorus_shiftAut_eq_gaugeAut_antidiagSeam [Fact (0 < r)]
    (hb : 1 ≤ b) (ea ec : ℤ) (Y : ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) r) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (diagTorusBackground a b c ea 1 ec) r
        (fun u ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))
          (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) Y) u : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (diagTorusBackground a b c ea 1 ec) r
        (fun u ↦ (gaugeAut (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) r
          (fun x ↦ if antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x = 0 ∨
            antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x = 1 then (-1 : Circle) else 1)
          Y u : ExteriorAlgebra ℂ _)) := by
  rw [chamberFunctional_shiftAut _ w ρ M _ Fact.out, ← chamberFunctional_gaugeAut,
    diagTorusBackground_mul_gaugeLinkField_antidiagSeam hb ea ec]

include hSec hfin in
/-- **The fold Hölder inequality along `ℓ₊` with two layers of open cells per slab, with the
arrays of copies on the background of `D`** (a step of the proof of [QED3,
eq:slab-chessboard-diagonal] (QED3.tex 31a47c5 L2068–2072): "group the cell integrands into layers
perpendicular to the first normal, and apply eq:slab-fold-holder. Its right side consists of the
arrays obtained by retaining one layer and reflecting it throughout the straightened torus"
(L2081–2084), for `D'(n/2, n, n) → D(n/2, n, n)` (L2140–2143), `γ_μ = diag(σ_μ, -σ_μ)` (L744), with
the slab height `h' = 2h` of `prop:slab-fold-holder` (L1940–1988)): for a point `x₀` of height `1`,
the brick `0 ≤ κ_μ < 2N_μ + 2`, `N₁ = 2K + 1`, of open cells `Q_κ = realCell diagFrame O 2j κ`
of width `j > 1` (`O₁ = 2h(x₀)`), `(2N₀ + 2) j ≤ 2a`, `b = (2K + 2) j`, `(2N₂ + 2) j ≤ c`, and
`F_κ ∈ 𝒜(Q_κ)`, on the slabs of height `H = 2j` of the layers `2l, 2l + 1`
(`exists_slabLayers_diagPlus_pair`):

  `‖Z_{D'}[∏_κ ι_π F_κ]‖^{2K+2} ≤ ∏_n ‖Z_D[T_w ∏_l M_{n,l} L_n]‖`,

`L_n = ∏_{i < 2} ∏_{κ₁ = 2n + i} ι_π F_κ` the slab `n`, `M_{n,l}` its copy on the slab `l`
(`coe_gaugeAut_plusCopy_apply_of_readSlab`), `w = (b - 1)(e₀ + e₁)`
(`chamberFunctional_diagTorus_shiftAut_eq_gaugeAut_antidiagSeam`); the Pauli fold Hölder
inequality `norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli` at the slab insertions. -/
theorem norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_pair
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] [Fact (0 < r)]
    {j : ℤ} (hj : 1 < j) {v : PlaneCylinder S} (hv : v = j • planeCylinderHom S diagPlusNormal)
    {H : ℤ} (hH : H = planeHeight hS v + diagOfs ()) (hoH : diagOfs () + H = 2 * j)
    (hHo : H + diagOfs () = 2 * j) {N : Fin 3 → ℕ} {K : ℕ} (hN : N 1 = 2 * K + 1)
    (ha : (2 * N 0 + 2) * j ≤ 2 * a) (hb : (b : ℤ) = (2 * K + 2) * j)
    (hc : (2 * N 2 + 2) * j ≤ c) (x₀ : PlaneCylinder S) (hx₀ : planeHeight hS x₀ = 1)
    {O : Fin 3 → ℤ} (ho : O 1 = 2 * planeHeight hS x₀) (ea ec : ℤ) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * j) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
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
            (fun u' ↦ ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
              ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) r
                (F (Fin.insertNth 1 (pairLayer hN n p.1) p.2)) u',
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
  refine (exists_slabLayers_diagPlus_pair hSec hS hfin rfl hH hj0 hN ha hb hc x₀ ho hF).elim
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

end PlusPairHolder

end AbelianGauge

/-- **A conjugate by `c` moved by `b` with `b c = a`, `a` commuting with `C`**:
`b (c C c⁻¹) = C b` when `a c⁻¹ = b`. -/
theorem MeasureTheory.GibbsMeasure.mul_conj_eq {G : Type*} [Group G] {a b c C : G}
    (hC : Commute a C) (hab : b * c = a) (hac : a * c⁻¹ = b) : b * (c * C * c⁻¹) = C * b := by
  calc b * (c * C * c⁻¹) = b * c * C * c⁻¹ := by simp only [mul_assoc]
    _ = C * (a * c⁻¹) := by rw [hab, hC.eq, mul_assoc C]
    _ = C * b := by rw [hac]

namespace AbelianGauge

open LatticeGauge

/-! ### The arrays of copies along `ℓ₊` -/

section CopyArray

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] in
open Classical in
/-- **The conjugated copies of the direction `ℓ₊` moved by `-e₁`**: with `S = T_{e₀}`,
`T_{-e₁} (S C S⁻¹) = C T_{-e₁}`, `C = slabCopy(T₊, Θ₊; j, l)` (the case `n = 0` of
`shiftAut_neg_single_one_mul_plusCopy` from any layer `j`). -/
theorem shiftAut_neg_single_one_mul_conj_slabCopy (j l : ℕ) :
    shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) *
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) j l *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹) =
      slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) j l *
        shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-(Pi.single 1 1 : Fin 3 → ℤ))) := by
  have hcomm (u u' : Fin 3 → ℤ) : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u))
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u')) := by
    change _ * _ = _ * _
    rw [shiftAut_mul, shiftAut_mul,
      add_comm (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)]
  have hT (u : Fin 3 → ℤ) : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u))
      (antidiagShiftAut a b (2 * m) s r (g 1)) := (hcomm u _).inv_right
  have hΘ : Commute (shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1 - Pi.single 1 1)))
      (antidiagReflectAut a b (2 * m) s hγ hγγ r) := by
    have h := antidiagReflectAut_mul_shiftAut (a := a) (b := b) (c := 2 * m) r hγ hγγ
      (Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ)
    have e : (![-(Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) 1,
        -(Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) 0,
        (Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) 2] : Fin 3 → ℤ) =
        Pi.single 0 1 - Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp
    rw [e] at h
    exact h.symm
  have hab : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) *
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (Pi.single 0 1 - Pi.single 1 1)) := by
    rw [shiftAut_mul, ← map_add, neg_add_eq_sub]
  have hac : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (Pi.single 0 1 - Pi.single 1 1)) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) := by
    rw [← shiftAut_neg, shiftAut_mul, ← map_neg, ← map_add]
    exact congrArg (fun u ↦ shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)) (by abel)
  exact MeasureTheory.GibbsMeasure.mul_conj_eq
    (G := type_of% (antidiagShiftAut a b (2 * m) s r (g 1)))
    (MeasureTheory.GibbsMeasure.commute_slabCopy (hT _) hΘ j l) hab hac

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] in
open Classical in
include hγ hγγ in
/-- **The conjugated copies `S C S⁻¹` of the direction `ℓ₊` act by a pullback on the scalar
factors** (words in translations and reflections; `slabCopy_induction`). -/
theorem isScalarPullback_conj_slabCopy (j l : ℕ) :
    IsScalarPullback _ r ⇑(shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) j l *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) := by
  have hC : IsScalarPullback _ r ⇑(slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
      (antidiagReflectAut a b (2 * m) s hγ hγγ r) j l) :=
    MeasureTheory.GibbsMeasure.slabCopy_induction
      (G := type_of% (antidiagShiftAut a b (2 * m) s r (g 1))) (fun e ↦ IsScalarPullback _ r ⇑e)
      isScalarPullback_id (fun x y hx hy ↦ hy.comp hx) (isScalarPullback_shiftFun _)
      (isScalarPullback_shiftFun _) (isScalarPullback_reflectFun _ _ _) j l
  exact ((isScalarPullback_shiftFun _).comp hC).comp (isScalarPullback_shiftFun _)

variable [∀ i, NeZero (N i)]

open Classical in
/-- **The conjugated copies of the direction `ℓ₊` carry the cell-local insertions**: if
`T_{-e₁} x` is local in the open cell `κ''[1 ↦ j]` of `D(a, b, 2m)`, then `T_{-e₁} (S C S⁻¹ x)`,
`C = slabCopy(T₊, Θ₊; j, κ''₁)`, is local in the open cell `κ''`
(`shiftAut_neg_single_one_mul_conj_slabCopy`, `diagTorusCellLocal_slabCopy`). -/
theorem diagTorusCellLocal_shiftAut_conj_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (κ'' : ∀ i, Fin (2 * N i))
    (j : Fin (2 * N 1))
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : DiagTorusCellLocal a b m g s r (Function.update κ'' 1 j 0) (Function.update κ'' 1 j 1)
      (Function.update κ'' 1 j 2) (shiftAut (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) x)) :
    DiagTorusCellLocal a b m g s r (κ'' 0) (κ'' 1) (κ'' 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) (j : ℕ) (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x)) := by
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) (j : ℕ) (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x) =
      slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1)
        (j : ℕ) (κ'' 1 : ℕ) (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-(Pi.single 1 1 : Fin 3 → ℤ))) x) :=
    DFunLike.congr_fun
      (shiftAut_neg_single_one_mul_conj_slabCopy a b m g r hγ hγγ (j : ℕ) (κ'' 1 : ℕ)) x
  rw [hM]
  have h3 := diagTorusCellLocal_slabCopy a b m g N r hγ hγγ ha hb hm 1 κ'' j (κ'' 1) _ hx
  simp only [Function.update_eq_self] at h3
  exact h3

open Classical in
/-- **The conjugated copies of the direction `ℓ₊` carry the growth on the cells** (the growth
form of `diagTorusCellLocal_shiftAut_conj_slabCopy`, `isGrowthIns_diagTorus_slabCopy`). -/
theorem isGrowthIns_diagTorus_shiftAut_conj_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {η : ℝ} (hη : 0 ≤ η)
    (κ'' : ∀ i, Fin (2 * N i)) (j : Fin (2 * N 1))
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : DiagTorusCellGrowth a b m g s r η (Function.update κ'' 1 j 0)
      (Function.update κ'' 1 j 1) (Function.update κ'' 1 j 2) (shiftAut (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) x)) :
    DiagTorusCellGrowth a b m g s r η (κ'' 0) (κ'' 1) (κ'' 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) (j : ℕ) (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x)) := by
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) (j : ℕ) (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x) =
      slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1)
        (j : ℕ) (κ'' 1 : ℕ) (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-(Pi.single 1 1 : Fin 3 → ℤ))) x) :=
    DFunLike.congr_fun
      (shiftAut_neg_single_one_mul_conj_slabCopy a b m g r hγ hγγ (j : ℕ) (κ'' 1 : ℕ)) x
  rw [hM]
  have h3 := isGrowthIns_diagTorus_slabCopy a b m g N r hγ hγγ ha hb hm hη 1 κ'' j (κ'' 1) _ hx
  simp only [Function.update_eq_self] at h3
  exact h3

omit [∀ i, NeZero (N i)] in
open Classical in
/-- **The fold of a conjugated copy of the direction `ℓ₊` is the fold of the original** (the
seminorm of a copy is the seminorm of the original, QED3.tex 31a47c5 L2025–2041, read in the
frame of the chessboard at `v = e₁`): for every `Y`,
`Z^{e₁}[Fold_{κ''} S C S⁻¹ Y] = Z^{e₁}[Fold_{κ''[1 ↦ j]} Y]` on `τ_{-e₁}^* τ_D`,
`C = slabCopy(T₊, Θ₊; j, κ''₁)` (`chamberFunctional_translate_prod_cellMove_slabCopy`,
`shiftAut_neg_single_one_mul_conj_slabCopy`,
`chamberFunctional_prod_cellMove_update_one_slabCopy`). -/
theorem chamberFunctional_translate_prod_cellMove_conj_slabCopy (w : Fin 4 → ℝ) (ρ M : ℝ)
    (hr : 0 < r) (κ'' : ∀ i, Fin (2 * N i)) (j : Fin (2 * N 1))
    (Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
          (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
            u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) κ''
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) (j : ℕ) (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) Y) κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
          (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
            u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) (Function.update κ'' 1 j) Y κ') q : _)) := by
  rw [chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr
      (Pi.single 1 1) _ κ'',
    chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr
      (Pi.single 1 1) Y (Function.update κ'' 1 j)]
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) (j : ℕ) (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) Y) =
      slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1)
        (j : ℕ) (κ'' 1 : ℕ) (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-(Pi.single 1 1 : Fin 3 → ℤ))) Y) :=
    DFunLike.congr_fun
      (shiftAut_neg_single_one_mul_conj_slabCopy a b m g r hγ hγγ (j : ℕ) (κ'' 1 : ℕ)) Y
  rw [hM]
  have hfold := chamberFunctional_prod_cellMove_update_one_slabCopy a b m g N r hγ hγγ w ρ M
    (diagTorusBackground a b (2 * m) 1 1 1) (Function.update κ'' 1 j) (κ'' 1)
    (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (-(Pi.single 1 1 : Fin 3 → ℤ))) Y)
  simp only [Function.update_idem, Function.update_eq_self, Function.update_self] at hfold
  exact hfold

open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of copies along `ℓ₊` on the growth class** (a step of the
proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5 L2081–2084: "apply the same
inequality to each such array"): for cell integrands `G_κ` with local truncations
`X_{R,κ} = t_{R,κ} G_κ` (`|t| ≤ 1`, `t → 1`) and growth `e^{(1/2 - ε) ∑ F²}` of `T_{-e₁} G_κ` in the
open cells moved by `e₁`, and any choice `σ` of a source layer for every cell, the array of the
copies `S C(σ κ'' → κ''₁) S⁻¹ G_{κ''[1 ↦ σ κ'']}` (`S = T_{e₀}`, `C = slabCopy(T₊, Θ₊)`), at `T_w`,
`w = (b - 1)(e₀ + e₁)`, on `τ_D`:

  `|Z_D[T_w ∏_{κ''} S C S⁻¹ G_{κ''[1 ↦ σ κ'']}]| ≤ ∏_{κ''} ‖G_{κ''[1 ↦ σ κ'']}‖_D` in `ℂ`,

`‖G‖_D = Z^{e₁}[Fold G]^{1/N}` on `τ_{-e₁}^* τ_D`
(`chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate`,
`norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth`,
`diagTorusCellLocal_shiftAut_conj_slabCopy`, `isGrowthIns_diagTorus_shiftAut_conj_slabCopy`,
`chamberFunctional_translate_prod_cellMove_conj_slabCopy`). -/
theorem norm_chamberFunctional_diagTorus_copyArray_le_of_growth (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (σ : (∀ i, Fin (2 * N i)) → Fin (2 * N 1))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r
          (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ κ'' : (∀ i, Fin (2 * N i)), (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) (σ κ'' : ℕ) (κ'' 1 : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (G (Function.update κ'' 1 (σ κ''))))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift a b m g s r c)
              (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) (Function.update κ'' 1 (σ κ''))
          (G (Function.update κ'' 1 (σ κ''))) κ') q : _)) ^
            (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  choose φ hφ using fun κ'' : (∀ i, Fin (2 * N i)) ↦ by
    have h := isScalarPullback_conj_slabCopy a b m g r hγ hγγ (σ κ'' : ℕ) (κ'' 1 : ℕ)
    unfold IsScalarPullback at h
    exact h
  have hsc (R : ℕ) (κ'' : ∀ i, Fin (2 * N i)) (c : Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1) :
      ((shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) (σ κ'' : ℕ) (κ'' 1 : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (X R (Function.update κ'' 1 (σ κ''))) c).1 =
      ((t R (Function.update κ'' 1 (σ κ'')) (φ κ'' c) : ℝ) : ℂ) •
        ((shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) (σ κ'' : ℕ) (κ'' 1 : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 (σ κ''))) c).1 :=
    hφ κ'' (G (Function.update κ'' 1 (σ κ''))) (X R (Function.update κ'' 1 (σ κ'')))
      (t R (Function.update κ'' 1 (σ κ''))) (ht R _) c
  rw [chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate a b m g N r ha hb w ρ M hr
      (fun κ'' ↦ (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) (σ κ'' : ℕ) (κ'' 1 : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 (σ κ''))))
      (X := fun R κ'' ↦ (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) (σ κ'' : ℕ) (κ'' 1 : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (X R (Function.update κ'' 1 (σ κ''))))
      (fun R κ'' ↦ diagTorusCellLocal_shiftAut_conj_slabCopy a b m g N r hγ hγγ ha hb hm κ''
        (σ κ'') (hX R _))
      (t := fun R κ'' c ↦ t R (Function.update κ'' 1 (σ κ'')) (φ κ'' c)) hsc
      (fun κ'' c ↦ htl _ _)]
  refine (norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth a b m g N r hγ
    hγγ ha hb hm hw hρ M hr (Pi.single 1 1)
    (fun κ'' ↦ (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) (σ κ'' : ℕ) (κ'' 1 : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 (σ κ''))))
    (X := fun R κ'' ↦ (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) (σ κ'' : ℕ) (κ'' 1 : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (X R (Function.update κ'' 1 (σ κ''))))
    (fun R κ'' ↦ diagTorusCellLocal_shiftAut_conj_slabCopy a b m g N r hγ hγγ ha hb hm κ''
      (σ κ'') (hX R _)) hε hε'
    (fun κ'' ↦ isGrowthIns_diagTorus_shiftAut_conj_slabCopy a b m g N r hγ hγγ ha hb hm
      (by linarith) κ'' (σ κ'') (hG _))
    (t := fun R κ'' c ↦ t R (Function.update κ'' 1 (σ κ'')) (φ κ'' c)) hsc
    (fun R κ'' c ↦ ht1 R _ _) (fun κ'' c ↦ htl _ _)).trans_eq
    (Finset.prod_congr rfl fun κ'' _ ↦ ?_)
  rw [chamberFunctional_translate_prod_cellMove_conj_slabCopy a b m g N r hγ hγγ w ρ M hr κ''
    (σ κ'') (G (Function.update κ'' 1 (σ κ'')))]

open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of copies along `ℓ₊` at the source's class** (a step of
the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5 L2081–2084): for the cell
integrands `G_κ = ι F_κ`, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)`, `Q_κ` the open cells of the diagonal frame with
doubled offsets `O = (-2, 2, -1)` and width `H` (`2g₀ = 2g₁ = g₂ = H`), and any choice `σ` of a
source layer for every cell, `|Z_D[T_w ∏_{κ''} S C S⁻¹ G_{κ''[1 ↦ σ κ'']}]| ≤
∏_{κ''} ‖G_{κ''[1 ↦ σ κ'']}‖_D` (`norm_chamberFunctional_diagTorus_copyArray_le_of_growth` at the
truncations `ι F_κ^{(R)}`, as in `norm_chamberFunctional_diagTorus_plusArray_le`). -/
theorem norm_chamberFunctional_diagTorus_copyArray_le
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {H : ℕ} (h0 : 2 * g 0 = H)
    (h1 : 2 * g 1 = H) (h2 : g 2 = H) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (σ : (∀ i, Fin (2 * N i)) → Fin (2 * N 1))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r
          (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ κ'' : (∀ i, Fin (2 * N i)), (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) (σ κ'' : ℕ) (κ'' 1 : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (G (Function.update κ'' 1 (σ κ''))))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift a b m g s r c)
              (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) (Function.update κ'' 1 (σ κ''))
          (G (Function.update κ'' 1 (σ κ''))) κ') q : _)) ^
            (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have hH : 0 < H := by
    have h := NeZero.pos a
    rw [ha, h0] at h
    exact Nat.pos_of_ne_zero fun h' ↦ by simp [h'] at h
  have hfin (κ : ∀ i, Fin (2 * N i)) : (cellsIn (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells diagFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells diagFrame _ _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      ∀ R κ c, (GR R κ c : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (curvatureTrunc (cellsIn (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ))
            fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)) R (F κ)) c :=
    ⟨fun R κ c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible (hfin κ) (hF κ) R) _ c⟩,
      fun _ _ _ ↦ rfl⟩
  choose ε hε hε' hgr using fun κ ↦ exists_isGrowthIns_shiftAut_quotRead hH h0 h1 h2 ha hb hm
    offset_add_two_mul_dotInt_diagFrame_neg_single_one κ (hF κ)
  obtain ⟨ε₀, hε₀, hε₀', hε₀κ⟩ := exists_pos_le_half_forall_le hε
  choose t ht ht1 htl using fun κ ↦ exists_quotRead_curvatureTrunc_eq_smul_quotient
    (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (r := r) (hfin κ) (F κ)
  exact norm_chamberFunctional_diagTorus_copyArray_le_of_growth a b m g N r hγ hγγ ha hb hm hw hρ
    M hr σ G (X := GR)
    (fun R κ ↦ diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc hr h0 h1 h2 ha hb hm
      offset_add_two_mul_dotInt_diagFrame_neg_single_one (j := fun i ↦ (κ i : ℕ))
      (fun _ ↦ Int.cast_natCast _) (hF κ) R (hGR R κ)) hε₀ hε₀'
    (fun κ ↦ IsGrowthIns.mono_exp (hgr κ (G κ) (hG κ)) (by linarith [hε₀κ κ]))
    (t := fun R κ ↦ t κ R) (fun R κ c ↦ by rw [hGR, hG]; exact ht κ R c)
    (fun R κ c ↦ ht1 κ R c) (fun κ c ↦ htl κ c)

end CopyArray

/-! ### The arrays of the slabs of two layers as arrays of copies -/

/-- **The layer of the slab `l` onto which the copies carry the layer `i` of a slab of two
layers**: `2l + i` for even `l`, `2l + 1 - i` for odd `l` (the reflected copies on the odd slabs
exchange the two layers; `pairCopyEquiv_val`). -/
def pairCopyEquiv {K L : ℕ} (hL : L = 2 * K + 1) : Fin (2 * K + 2) × Fin 2 ≃ Fin (2 * L + 2) :=
  (Equiv.prodShear (Equiv.refl _) fun l : Fin (2 * K + 2) ↦
    if Even (l : ℕ) then Equiv.refl (Fin 2) else Fin.revPerm).trans (pairLayerEquiv hL)

theorem pairCopyEquiv_val {K L : ℕ} (hL : L = 2 * K + 1) (l : Fin (2 * K + 2)) (i : Fin 2) :
    (pairCopyEquiv hL (l, i) : ℕ) = 2 * l + if Even (l : ℕ) then (i : ℕ) else 1 - i := by
  simp only [pairCopyEquiv, Equiv.trans_apply, Equiv.prodShear_apply, Equiv.refl_apply,
    pairLayerEquiv_apply, pairLayer_val]
  split_ifs with hl
  · rfl
  · rw [Fin.revPerm_apply, Fin.val_rev]
    omega

/-- **The cells of a brick enumerated by the slabs of two layers**:
`∏_κ f κ = ∏_n ∏_{(i, κ')} f(κ'[1 ↦ 2n + i])` (`pairLayerEquiv`, `Fin.insertNthEquiv`). -/
theorem prod_eq_prod_pairLayer {K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 = 2 * K + 1) {M : Type*}
    [CommMonoid M] (f : (∀ μ, Fin (2 * N μ + 2)) → M) :
    ∏ κ, f κ = ∏ n : Fin (2 * K + 2), ∏ p : (Fin 2 × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2)), f (Fin.insertNth 1 (pairLayer hN n p.1) p.2) :=
  (Fintype.prod_equiv (((Equiv.prodAssoc _ _ _).symm.trans ((pairLayerEquiv hN).prodCongr
    (Equiv.refl _))).trans (Fin.insertNthEquiv (fun μ : Fin 3 ↦ Fin (2 * N μ + 2)) 1))
      (fun q ↦ f (Fin.insertNth 1 (pairLayer hN q.1 q.2.1) q.2.2)) f
      fun _ ↦ rfl).symm.trans (Fintype.prod_prod_type' fun n (p : Fin 2 × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) ↦
          f (Fin.insertNth 1 (pairLayer hN n p.1) p.2))

/-- **The cells of a brick enumerated by the copies of the slabs of two layers**:
`∏_κ f κ = ∏_l ∏_{(i, κ')} f(κ'[1 ↦ c(l, i)])`, `c = pairCopyEquiv`. -/
theorem prod_eq_prod_pairCopy {K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 = 2 * K + 1) {M : Type*}
    [CommMonoid M] (f : (∀ μ, Fin (2 * N μ + 2)) → M) :
    ∏ κ, f κ = ∏ l : Fin (2 * K + 2), ∏ p : (Fin 2 × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
        f (Fin.insertNth 1 (pairCopyEquiv hN (l, p.1)) p.2) :=
  (Fintype.prod_equiv (((Equiv.prodAssoc _ _ _).symm.trans ((pairCopyEquiv hN).prodCongr
    (Equiv.refl _))).trans (Fin.insertNthEquiv (fun μ : Fin 3 ↦ Fin (2 * N μ + 2)) 1))
      (fun q ↦ f (Fin.insertNth 1 (pairCopyEquiv hN (q.1, q.2.1)) q.2.2)) f
      fun _ ↦ rfl).symm.trans (Fintype.prod_prod_type' fun l (p : Fin 2 × ∀ i : Fin 2,
        Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) ↦
          f (Fin.insertNth 1 (pairCopyEquiv hN (l, p.1)) p.2))

/-- **The exponents of the arrays of the slabs of two layers**: every cell is the source of
`2K + 2` entries, `∏_n ∏_{κ''} f(κ''[1 ↦ σ_n κ''₁]) = (∏_κ f κ)^{2K+2}`, `σ_n ρ = 2n + i` for
`ρ = c(l, i)` (`prod_eq_prod_pairCopy`, `prod_eq_prod_pairLayer`). -/
theorem prod_prod_update_pairCopy_eq_prod_pow {K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 = 2 * K + 1)
    {M : Type*} [CommMonoid M] (f : (∀ μ, Fin (2 * N μ + 2)) → M) :
    ∏ n : Fin (2 * K + 2), ∏ κ'' : (∀ μ, Fin (2 * N μ + 2)),
      f (Function.update κ'' 1 (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2)) =
        (∏ κ, f κ) ^ (2 * K + 2) := by
  have h1 (n : Fin (2 * K + 2)) : ∏ κ'' : (∀ μ, Fin (2 * N μ + 2)),
      f (Function.update κ'' 1 (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2)) =
        (∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
          f (Fin.insertNth 1 (pairLayer hN n p.1) p.2)) ^ (2 * K + 2) := by
    rw [prod_eq_prod_pairCopy hN]
    simp only [Fin.insertNth_apply_same, Equiv.symm_apply_apply, Fin.update_insertNth]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [h1]
  rw [Finset.prod_pow, ← prod_eq_prod_pairLayer hN]

/-- **The copies of a slab of two layers conjugated by a translation** (the group form of
`prod_plusCopy_pair_eq_prod_conj_slabCopy`): for `S` commuting with `T`,
`S C(T², Θ; 0, l) S⁻¹ (T²)ⁿ = S C(T, Θ; 2n + i, 2l + i') S⁻¹` (`slabCopy_sq_zero_mul_pow`). -/
theorem _root_.MeasureTheory.GibbsMeasure.mul_slabCopy_sq_mul_inv_mul_pow {G : Type*} [Group G]
    {S T Θ : G} (hST : Commute S T) (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (n l : ℕ) {i : ℕ}
    (hi : i < 2) :
    S * MeasureTheory.GibbsMeasure.slabCopy (T ^ 2) Θ 0 l * S⁻¹ * (T ^ 2) ^ n =
      S * MeasureTheory.GibbsMeasure.slabCopy T Θ (2 * n + i)
        (2 * l + if Even l then i else 1 - i) * S⁻¹ := by
  rw [← MeasureTheory.GibbsMeasure.slabCopy_sq_zero_mul_pow hΘ hΘT n l hi, mul_assoc (S * _),
    ((hST.pow_right 2).pow_right n).inv_left.eq, ← mul_assoc, mul_assoc S]

section PairArray

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

/-- **The copies of a slab of two layers with a slab translation equal to the square of the
layer translation**: `T₂ = T²` gives `S C(T₂, Θ; 0, l) S⁻¹ T₂ⁿ = S C(T, Θ; 2n + i, 2l + i') S⁻¹`
(`mul_slabCopy_sq_mul_inv_mul_pow`). -/
theorem _root_.MeasureTheory.GibbsMeasure.mul_slabCopy_of_eq_sq_mul_inv_mul_pow {G : Type*}
    [Group G] {S T T₂ Θ : G} (hT₂ : T₂ = T ^ 2) (hST : Commute S T) (hΘ : Θ * Θ = 1)
    (hΘT : Θ * T * Θ = T⁻¹) (n l : ℕ) {i : ℕ} (hi : i < 2) :
    S * MeasureTheory.GibbsMeasure.slabCopy T₂ Θ 0 l * S⁻¹ * T₂ ^ n =
      S * MeasureTheory.GibbsMeasure.slabCopy T Θ (2 * n + i)
        (2 * l + if Even l then i else 1 - i) * S⁻¹ := by
  subst hT₂
  exact MeasureTheory.GibbsMeasure.mul_slabCopy_sq_mul_inv_mul_pow hST hΘ hΘT n l hi

open Classical in
/-- **The copy of a slab of two layers on the slab `l` acts on its layer `i` as the copy of the
layer translation** from the layer `2n + i` to the layer `c(l, i)` (`pairCopyEquiv`): with
`S = T_{e₀}`, `T₊ = antidiagShiftAut g₁`, `antidiagShiftAut (2g₁) = T₊²`
(`antidiagShiftAut_two_mul`, `mul_slabCopy_of_eq_sq_mul_inv_mul_pow`). -/
theorem conj_slabCopy_two_mul_mul_pow_eq (g₁ : ℕ) {K L : ℕ} (hL : L = 2 * K + 1)
    (n l : Fin (2 * K + 2)) (i : Fin 2) :
    (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (2 * g₁))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r (2 * g₁) ^ (n : ℕ)
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) =
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r g₁)
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) (pairLayer hL n i : ℕ)
          (pairCopyEquiv hL (l, i) : ℕ) *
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
      (antidiagShiftAut a b (2 * m) s r g₁) := (hcomm' _ _).inv_right
  have hΘ : antidiagReflectAut a b (2 * m) s hγ hγγ r * antidiagReflectAut a b (2 * m) s hγ hγγ r
      = 1 := diagTorusFrameReflect_mul_self a b m r hγ hγγ 1
  have hΘT : antidiagReflectAut a b (2 * m) s hγ hγγ r * antidiagShiftAut a b (2 * m) s r g₁ *
      antidiagReflectAut a b (2 * m) s hγ hγγ r = (antidiagShiftAut a b (2 * m) s r g₁)⁻¹ :=
    diagTorusFrameReflect_mul_shift_mul_reflect a b m (fun _ ↦ g₁) r hγ hγγ 1
  rw [pairLayer_val, pairCopyEquiv_val]
  exact MeasureTheory.GibbsMeasure.mul_slabCopy_of_eq_sq_mul_inv_mul_pow
    (G := type_of% (antidiagShiftAut a b (2 * m) s r g₁))
    (antidiagShiftAut_two_mul a b (2 * m) (s := s) r g₁) hcomm hΘ hΘT (n : ℕ) (l : ℕ) i.isLt

/-- **The source cell of the entry `c(l, i)` of the array of the slab `n`** is `κ'[1 ↦ 2n + i]`
(`Fin.insertNth_apply_same`, `Equiv.symm_apply_apply`, `Fin.update_insertNth`). -/
theorem update_insertNth_pairCopy {K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 = 2 * K + 1)
    (n l : Fin (2 * K + 2)) (p : Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) :
    Function.update (Fin.insertNth 1 (pairCopyEquiv hN (l, p.1)) p.2 : ∀ μ, Fin (2 * N μ + 2)) 1
      (pairLayer hN n ((pairCopyEquiv hN).symm
        ((Fin.insertNth 1 (pairCopyEquiv hN (l, p.1)) p.2 : ∀ μ, Fin (2 * N μ + 2)) 1)).2) =
      Fin.insertNth 1 (pairLayer hN n p.1) p.2 := by
  rw [Fin.insertNth_apply_same, Equiv.symm_apply_apply, Fin.update_insertNth]

open Classical in
/-- **The array of a slab of two layers is an array of copies of the cells** (the arrays
"obtained by retaining one layer and reflecting it throughout the straightened torus", QED3.tex
31a47c5 L2082–2084, for the slabs of height `h' = 2h`): for the copies
`M_{n,l} = S C(T₊², Θ₊; 0, l) S⁻¹ T₊^{2n}` of the slab `n` (`plusCopy_eq_slabCopy` at the slab
translation `antidiagShiftAut (2g₁) = T₊²`), `T₊` the translation of the layers,

  `∏_l M_{n,l} ∏_{(i, κ')} G(κ'[1 ↦ 2n + i])`
  `  = ∏_{κ''} S C(T₊, Θ₊; σ_n κ''₁, κ''₁) S⁻¹ G(κ''[1 ↦ σ_n κ''₁])`,

`σ_n (c(l, i)) = 2n + i` the source layer of the layer `c(l, i)` (`pairCopyEquiv`;
`conj_slabCopy_two_mul_mul_pow_eq`, `prod_eq_prod_pairCopy`). -/
theorem prod_plusCopy_pair_eq_prod_conj_slabCopy (g₁ : ℕ) {K : ℕ} {N : Fin 3 → ℕ}
    (hN : N 1 = 2 * K + 1) (n : Fin (2 * K + 2))
    (G : (∀ μ, Fin (2 * N μ + 2)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    ∏ l : Fin (2 * K + 2), (shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (2 * g₁))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r (2 * g₁) ^ (n : ℕ)
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
        (fun u ↦ ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
          G (Fin.insertNth 1 (pairLayer hN n p.1) p.2) u) =
      ∏ κ'' : (∀ μ, Fin (2 * N μ + 2)),
        (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r g₁)
          (antidiagReflectAut a b (2 * m) s hγ hγγ r)
          (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2 : ℕ) (κ'' 1 : ℕ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2))) := by
  have e (Mx : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) :
      Mx (fun u ↦ ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
        G (Fin.insertNth 1 (pairLayer hN n p.1) p.2) u) =
        ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
          Mx (G (Fin.insertNth 1 (pairLayer hN n p.1) p.2)) :=
    (congrArg Mx (Finset.prod_fn Finset.univ fun p : (Fin 2 × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) ↦
        G (Fin.insertNth 1 (pairLayer hN n p.1) p.2)).symm).trans (map_prod Mx _ _)
  refine (Finset.prod_congr rfl fun l _ ↦ e _).trans
    (Eq.trans ?_ (prod_eq_prod_pairCopy hN _).symm)
  refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
  have h1 : ((Fin.insertNth 1 (pairCopyEquiv hN (l, p.1)) p.2 : ∀ μ, Fin (2 * N μ + 2)) 1 : ℕ) =
      (pairCopyEquiv hN (l, p.1) : ℕ) := by rw [Fin.insertNth_apply_same]
  have h2 : (pairLayer hN n ((pairCopyEquiv hN).symm
      ((Fin.insertNth 1 (pairCopyEquiv hN (l, p.1)) p.2 : ∀ μ, Fin (2 * N μ + 2)) 1)).2 : ℕ) =
      (pairLayer hN n p.1 : ℕ) := by rw [Fin.insertNth_apply_same, Equiv.symm_apply_apply]
  refine (DFunLike.congr_fun (conj_slabCopy_two_mul_mul_pow_eq a b m r hγ hγγ g₁ hN n l p.1)
    _).trans ?_
  rw [update_insertNth_pairCopy hN n l p, h1, h2]

open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of a slab of two layers at the source's class** (a step
of the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5 L2081–2084, "apply the same
inequality to each such array", for the slabs of height `h' = 2h`): for the cell integrands
`G_κ = ι F_κ`, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)`, `Q_κ` the open cells of the diagonal frame with doubled
offsets `O = (-2, 2, -1)` and width `H` (`2g₀ = 2g₁ = g₂ = H`), on the brick
`0 ≤ κ_μ < 2N_μ + 2`, `N₁ = 2K + 1`, and the array of the slab `n`,
`Y_n = ∏_l M_{n,l} ∏_{(i, κ')} G(κ'[1 ↦ 2n + i])` (the right side of
`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_pair` read through
`plusCopy_eq_slabCopy`), at `T_w` on `τ_D`:

  `|Z_D[T_w Y_n]| ≤ ∏_{κ''} ‖G_{κ''[1 ↦ σ_n κ''₁]}‖_D` in `ℂ`

(`prod_plusCopy_pair_eq_prod_conj_slabCopy`, `norm_chamberFunctional_diagTorus_copyArray_le`). -/
theorem norm_chamberFunctional_diagTorus_pairArray_le
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] {K : ℕ} {N : Fin 3 → ℕ}
    (hN : N 1 = 2 * K + 1) (ha : a = (N 0 + 1) * (2 * g 0)) (hb : b = (N 1 + 1) * (2 * g 1))
    (hm : m = (N 2 + 1) * g 2) {H : ℕ} (h0 : 2 * g 0 = H) (h1 : 2 * g 1 = H) (h2 : g 2 = H)
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {Γ : (∀ i, Fin (2 * N i + 2)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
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
              slabCopy (antidiagShiftAut a b (2 * m) s r (2 * g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹ *
              antidiagShiftAut a b (2 * m) s r (2 * g 1) ^ (n : ℕ)
                : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (fun u ↦ ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
                G (Fin.insertNth 1 (pairLayer hN n p.1) p.2) u))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i + 2)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift a b m g s r c)
              (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(Pi.single 1 1 : Fin 3 → ℤ))) x)))
          (Function.update κ'' 1 (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2))
          (G (Function.update κ'' 1 (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2))) κ')
            q : _)) ^ (1 / ((∏ i, (2 * N i + 2) : ℕ) : ℂ)) := by
  rw [prod_plusCopy_pair_eq_prod_conj_slabCopy a b m r hγ hγγ (g 1) hN n G]
  exact norm_chamberFunctional_diagTorus_copyArray_le a b m g (fun i ↦ N i + 1) r hγ hγγ ha hb hm
    h0 h1 h2 hw hρ M hr hF (fun κ'' ↦ pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2) G hG

end PairArray

/-! ### `eq:slab-chessboard-diagonal` at `D'(a, b, 2m)` through slabs of two layers -/

section PairChessboard

open MeasureTheory.GibbsMeasure (slabCopy cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

variable {a b m : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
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
/-- **The chessboard estimate of `D'(a, b, 2m)` by the seminorms of `D(a, b, 2m)` for every even
height width** ([QED3] `eq:slab-chessboard-diagonal`, QED3.tex 31a47c5 L2068–2072, at `𝕋 = D'`,
for the rectangular diagonal tori `a = (N₀ + 1) h`, `b = (N₁ + 1) h`, `2m = 2(N₂ + 1) h` of even
height width `h = 2j`, `j > 0`, `N₁` odd, with the spin matrices `γ_μ = diag(σ_μ, -σ_μ)` (L744);
proof L2081–2084, L2140–2143, with the slab height `h' = 2h` of `prop:slab-fold-holder`,
L1940–1988): for the cell integrands `G_κ = ι F_κ` of the source's class, `F_κ ∈ 𝒜(Q_κ)`
(`eq:slab-admissible-product` L1552–1565), `Q_κ` the open cells of the diagonal frame
(`eq:slab-cells` L2018–2023) with the offsets `o = (-1, 1, -1/2)` (doubled `(-2, 2, -1)`) and
width `h`, `0 ≤ κ_a < 2N_a + 2`,

  `|Z_{D'}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_D`,  `‖G‖_D = Z_D[Fold_D G]^{1/N}`, `N = ∏_a (2N_a + 2)`,

`Z_{D'}` on `τ_D(1, 0, 1)` (`χ(b e₊) = +1`), `Z_D` on `τ_{-e₁}^* τ_D(1, 1, 1)` with the copies
`Fold` of the cells (`eq:slab-chessboard-norm` L2036–2041). The fold along `ℓ₊` with two layers
per slab (`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_pair`, slab height
`2h > 2`, so `h = 2` is covered), its copies read as the source's copies
(`plusCopy_eq_slabCopy`, `prod_plusCopy_pair_eq_prod_conj_slabCopy`), the chessboard of `D` of
each array (`norm_chamberFunctional_diagTorus_pairArray_le`) and the exponents
(`prod_prod_update_pairCopy_eq_prod_pow`). NOT the source statement in the cells: one offset
`o = (-1, 1, -1/2)` and even `h`; odd `h ≥ 3` is
`norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_pair` (DiagonalPlusWallPairs); `h = 1`
and the other admissible offsets are owed (Divergences LP1-GRASSMANN-SLAB (ii)). -/
theorem norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy_pair [Fact (0 < r)] {j : ℕ}
    (hj : 0 < j) {N : Fin 3 → ℕ} {K : ℕ} (hN : N 1 = 2 * K + 1)
    (ha : a = (N 0 + 1) * (2 * j)) (hb : b = (N 1 + 1) * (2 * j))
    (hm : m = (N 2 + 1) * (2 * j)) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![-2, 2, -1] (2 * (2 * (j : ℤ))) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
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
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift a b m ![j, j, 2 * j] (Fin 2 ⊕ Fin 2) r c)
              (diagTorusFrameReflect a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) κ
          (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u,
            quotRead_mem_even (hF κ) _ _⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * N i + 2) : ℕ) : ℂ)) := by
  have hj' : (1 : ℤ) < ((2 * j : ℕ) : ℤ) := by push_cast; omega
  have hx₀ : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 := by
    rw [planeHeight_planeCylinderHom_diagPlus]
    simp
  have hH : 2 * ((2 * j : ℕ) : ℤ) =
      planeHeight hS (((2 * j : ℕ) : ℤ) • planeCylinderHom S diagPlusNormal) + diagOfs () := by
    rw [planeHeight_zsmul_diagPlusNormal]
    simp [diagOfs]
  have hoH : diagOfs () + 2 * ((2 * j : ℕ) : ℤ) = 2 * ((2 * j : ℕ) : ℤ) := by simp [diagOfs]
  have hHo : 2 * ((2 * j : ℕ) : ℤ) + diagOfs () = 2 * ((2 * j : ℕ) : ℤ) := by simp [diagOfs]
  have ha' : (2 * (N 0 : ℤ) + 2) * ((2 * j : ℕ) : ℤ) ≤ 2 * (a : ℤ) :=
    le_of_eq (by rw [ha]; push_cast; ring)
  have hb' : (b : ℤ) = (2 * (K : ℤ) + 2) * ((2 * j : ℕ) : ℤ) := by
    rw [hb, hN]
    push_cast
    ring
  have hc' : (2 * (N 2 : ℤ) + 2) * ((2 * j : ℕ) : ℤ) ≤ ((2 * m : ℕ) : ℤ) :=
    le_of_eq (by rw [hm]; push_cast; ring)
  have ho : (![-2, 2, -1] : Fin 3 → ℤ) 1 =
      2 * planeHeight hS (planeCylinderHom S (Pi.single 0 1)) := by
    rw [hx₀]; norm_num
  have hF' : ∀ κ : (∀ μ, Fin (2 * N μ + 2)), F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![-2, 2, -1] (2 * ((2 * j : ℕ) : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) :=
    fun κ ↦ by
      have e : ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) := by push_cast; ring
      rw [e]
      exact hF κ
  have hfold := norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_pair hSec hS hfin r
    w ρ M hj' rfl hH hoH hHo hN ha' hb' hc' (planeCylinderHom S (Pi.single 0 1)) hx₀ ho 1 1 hw hρ
    hF'
  have ha'' : a = (fun i ↦ N i + 1) 0 * (2 * (![j, j, 2 * j] : Fin 3 → ℕ) 0) := ha
  have hb'' : b = (fun i ↦ N i + 1) 1 * (2 * (![j, j, 2 * j] : Fin 3 → ℕ) 1) := hb
  have hm'' : m = (fun i ↦ N i + 1) 2 * (![j, j, 2 * j] : Fin 3 → ℕ) 2 := hm
  have hF'' : ∀ κ : (∀ i, Fin (2 * (fun i ↦ N i + 1) i)), F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![-2, 2, -1] (2 * ((2 * j : ℕ) : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) :=
    fun κ ↦ hF' κ
  have hnn (κ : ∀ μ, Fin (2 * N μ + 2)) :=
    chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg_of_admissible a b m
      ![j, j, 2 * j] (fun i ↦ N i + 1) r isHermitian_fromBlocks_pauli
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ha'' hb'' hm'' (H := 2 * j) rfl rfl rfl
      hw hρ M Fact.out hF'' (fun κ u ↦ ⟨quotRead (QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩)
    (fun _ _ ↦ rfl) κ
  refine Complex.ofReal_le_prod_cpow_one_div_of_pow_le (norm_nonneg _) hnn
    (by omega : 2 * K + 2 ≠ 0) ?_
  refine hfold.trans ((Finset.prod_le_prod₀ (fun n _ ↦ norm_nonneg _) fun n _ ↦ ?_).trans_eq
    (prod_prod_update_pairCopy_eq_prod_pow hN _))
  simp only [plusCopy_eq_slabCopy hSec hS r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (g := 2 * j)
    (v := ((2 * j : ℕ) : ℤ) • planeCylinderHom S diagPlusNormal) rfl]
  exact Complex.le_prod_rpow_re_of_ofReal_le_prod_cpow (fun κ'' ↦ hnn _)
    (norm_chamberFunctional_diagTorus_pairArray_le a b m ![j, j, 2 * j] r
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hN ha hb hm
      (H := 2 * j) rfl rfl rfl hw hρ M Fact.out hF' (fun κ u ↦ ⟨quotRead (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩)
      (fun _ _ ↦ rfl) n)

end PairChessboard

/-! ### `eq:slab-chessboard-diagonal` at the source torus `D'(n/2, n, n)` for every even `h` -/

section PairSource

open MeasureTheory.GibbsMeasure (slabCopy cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-diagonal] at `𝕋 = D'(n/2, n, n)` for every even height width**
(QED3.tex 31a47c5 L2068–2072, proof L2081–2084, L2140–2143; `γ_μ = diag(σ_μ, -σ_μ)`, L744): for
`n = 2m ∈ 2hℤ`, `m = (k + 1) h`, of even height width `h = 2j ≥ 2` (`n ≥ 8` for `h = 2` needs
`k ≥ 1`; the statement holds for every `k`), the cells `Q_κ` of the diagonal frame with the
offsets `o = (-1, 1, -1/2)` and width `h`, represented by `0 ≤ κ₁ < n/h`, `0 ≤ κ₂ < 2n/h`,
`0 ≤ κ₃ < n/h` (L2066–2067), and `G_κ = ι F_κ`, `F_κ ∈ 𝒜(Q_κ)`,

  `|Z_{D'(n/2, n, n)}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_{D(n/2, n, n)}`.

`norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy_pair` at `N = (k, 2k + 1, k)`
(`N₁ = 2k + 1` odd), with its hypotheses witnessed at `D(m, 2m, 2m)`: the section
`planeSection D (e₀ + e₁)` (`mem_planeSection`), the finite fibres of its heights
(`finite_planeHeight_preimage`). The case `h ≥ 4` is also
`norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy`. NOT the source statement in the cells
(one offset `o = (-1, 1, -1/2)` and even `h`; odd `h ≥ 3` is
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy`; `h = 1` and the other admissible offsets
owed). The cubic companion is in
`DiagonalMinusChessboard`. -/
theorem norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy_of_pos {m j k : ℕ} (hj : 0 < j)
    (hm : m = (k + 1) * (2 * j)) [NeZero m]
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
      (realCell diagFrame ![-2, 2, -1] (2 * (2 * (j : ℤ))) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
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
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift m (2 * m) m ![j, j, 2 * j] (Fin 2 ⊕ Fin 2) r c)
              (diagTorusFrameReflect m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) κ
          (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  have hSec : ∀ v, v ∈ planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      diagPlusNormal ↔ v ∈ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ) ∧
        diagPlusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  exact norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy_pair hSec
    (dotProduct_eq_zero_of_isSection hSec)
    (finite_planeHeight_preimage diagPlusNormal_dvd_two hSec) r hj (N := ![k, 2 * k + 1, k])
    (K := k) rfl (by exact hm)
    (by rw [hm]; change 2 * ((k + 1) * (2 * j)) = (2 * k + 1 + 1) * (2 * j); ring)
    (by exact hm) hw hρ M hF

end PairSource

end AbelianGauge
