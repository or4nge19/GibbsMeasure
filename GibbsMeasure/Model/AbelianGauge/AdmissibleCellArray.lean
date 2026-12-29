/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleTranslate
public import GibbsMeasure.Model.AbelianGauge.SlabChamberBosonicChessboard

/-!
# The open cells of the covering lattice and the cells of the thick slabs

The open cells `Q_κ` of [QED3, eq:slab-cells] in the coordinate frame, with integer offsets `o`
(site walls) and width `h = L + 1`, are the real open cells `realCell coordFrame (2 o) (2 h) κ'`
of the covering space `ℝⁿ⁺¹`. On `∏ᵢ ℤ/mᵢ`, `mᵢ = (2Nᵢ + 2) h`, with the thick slabs of the
decreasing enumerations `e` (`e (i + 1) + 1 = e i`, so `e i = e 0 - i`,
`apply_eq_apply_zero_sub`), the thick slab `J` of the direction `μ` is the image of the open cell
`κ'_μ = J.rev` when `o_μ ≡ e_μ 0 + 1`:

* `intCast_mem_thickInterior`: the integers strictly between the walls `o + h J.rev` and
  `o + h (J.rev + 1)` project to the interior times of the thick slab `J`;
* `cubicProjHom_mem_thickCell`: a lattice point of `Q_κ` projects into the open cell `κ`;
* `mem_cellPlaquettes_of_cellSet_subset`: a lattice cell contained in `Q_κ` projects to a cell of
  the open cell `κ` (`cellPlaquettes`, any dimension);
* `eq_of_cellSet_subset_of_proj_eq`: the projection is injective on the cells contained in `Q_κ`.

A box observable `G ∈ 𝒢(B)` has its coefficients on the finitely many generators of `𝒳(B)`
(`exists_finset_coverCoeff_eq_zero`, `eq_sum_coverCoeff_smul`), so its quotient `ι_p G(Â)`
lies in the subalgebra of the images of `𝒳(B)` (`coverQuot_mem_supportAlg_of_mem_boxObs`), has
measurable coefficients (`measurable_repr_coverQuot_of_mem_boxObs`) and the growth of `G`
(`exists_weightedCoeffNorm_coverQuot_le`, [QED3, eq:slab-box-growth]). An admissible product of
`U` is evaluated at any lift on the cells of `U` (`quotRead_eq_of_isLiftOn_cellsIn`), on every
quotient.

The admissible products of the open cells are cell arrays (`exists_isCellArray_of_mem_admissible`):
a family `F_κ ∈ 𝒜(Q_κ)` (`admissible s r ⊥ Q_κ`) is read on the configurations of `∏ᵢ ℤ/mᵢ`
(`quotRead`) by a cell array `G` (`IsCellArray`, the class of the chessboard estimate). The
generators (`exists_cellObs_smul_prod`) read the Borel lifts of the cell data on their boxes, and
the cell integrands are closed under `0`, `+` and scalars (`C` added, `ε` the minimum). Open
cells at **any integer offsets** `o'` are read along the translated covering map
(`exists_isCellArray_of_mem_admissible_translate`): for `w` with `o' + w ≡ e 0 + 1`, the translates
`τ_w F_κ ∈ 𝒜(Q_κ + w)` (`map_obsTranslate_admissible`; `image_add_realCell_coordFrame`) give a cell
array `G` with `G_κ = T_{p w} ι_p F_κ(τ_{p w}^* c)` (`quotRead_obsTranslate`).

After a first straightening in the direction `0` (for `D(a, 2a, c) → C(a, 4a, c)`, the
direction `x₁`), the remaining directions are the coordinate chessboard steps of the cell arrays
(`norm_pow_le_prod_cellMove_of_pow_le_prod_layerMove`): a comparison
`‖x‖^{2N₀ + 2} ≤ ∏_I ‖Z_𝕋[R₀^I G]‖` gives `‖x‖^N ≤ ∏_κ ‖Z_𝕋[Fold G_κ]‖`.
-/

@[expose] public section

open Module CubicalCochain CubicalCell Set ExteriorAlgebra

namespace CubicalCochain

/-- In the coordinate frame, `ℓ^a(x) = x_a`. -/
theorem realDot_coordFrame {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι) (x : ι → ℝ) :
    realDot (coordFrame a) x = x a := by
  simp [realDot, coordFrame, Pi.single_apply]

/-- **A translated open cell of the coordinate frame** is the open cell at the translated
offsets: `Q_κ(o) + w = Q_κ(o + w)`. -/
theorem image_add_realCell_coordFrame {ι : Type*} [Fintype ι] [LinearOrder ι] (o w : ι → ℤ)
    (W : ℤ) (κ : ι → ℤ) :
    (· + intVec w) '' realCell coordFrame (fun μ ↦ 2 * o μ) W κ =
      realCell coordFrame (fun μ ↦ 2 * (o + w) μ) W κ := by
  ext x
  rw [Set.image_add_right, Set.mem_preimage]
  refine forall_congr' fun a ↦ ?_
  rw [realDot_coordFrame, realDot_coordFrame]
  simp only [Pi.add_apply, Pi.neg_apply, intVec]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The lattice cells contained in a set are contained in every larger set. -/
theorem cellsIn_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {S S' : Set (ι → ℝ)} (h : S ⊆ S')
    (k : ℕ) : cellsIn S k ⊆ cellsIn S' k :=
  fun _ hc ↦ Set.Subset.trans hc h

/-- **The coboundary on a cell of a box reads the cochain on the box**: its faces are cells of the
box. -/
theorem coboundary_eq_of_eqOn_boxCells {ι : Type*} [LinearOrder ι] [Fintype ι] {α : Type*}
    {n : α → ι → ℤ} {lo hi : α → ℤ} {k : ℕ} {u u' : CubicalCell (ι → ℤ) ι k → ℝ}
    (h : ∀ b ∈ boxCells n lo hi k, u b = u' b)
    {σ : CubicalCell (ι → ℤ) ι (k + 1)} (hσ : σ ∈ boxCells n lo hi (k + 1)) :
    coboundary (fun i ↦ Pi.single i 1) k u σ = coboundary (fun i ↦ Pi.single i 1) k u' σ := by
  rw [coboundary_eq_sum_faces, coboundary_eq_sum_faces]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h _ (face_mem_boxCells hσ j true), h _ (face_mem_boxCells hσ j false)]

/-- **The coboundary on a cell is a measurable function of the cochain** (a finite combination of
its values on the faces; no finiteness of the lattice). -/
theorem measurable_coboundary_eval {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Finite ι]
    (e : ι → X) {k : ℕ} (σ : CubicalCell X ι (k + 1)) :
    Measurable fun u : CubicalCell X ι k → ℝ ↦ coboundary e k u σ := by
  have := Fintype.ofFinite ι
  simp only [coboundary_eq_sum_faces]
  exact Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))

end CubicalCochain

namespace ExteriorAlgebra

/-- **Measurable coefficients of a finite product.** -/
theorem measurable_repr_list_prod_ofFn {I : Type*} [LinearOrder I] [Finite I] {α : Type*}
    [MeasurableSpace α] {k : ℕ} (f : Fin k → α → ExteriorAlgebra ℂ (I → ℂ))
    (hf : ∀ j S, Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (f j a) S)
    (T : Finset I) :
    Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (List.ofFn fun j ↦ f j a).prod T := by
  induction k generalizing T with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact measurable_repr_mul (hf 0) (fun S ↦ ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ) S) T

end ExteriorAlgebra

namespace AbelianGauge

section Geometry

variable {k K L M : ℕ} {e : Fin (k + 2) ≃ ZMod M}

/-- **A decreasing enumeration of `ℤ/M`**: `e (i + 1) + 1 = e i` gives `e i = e 0 - i`. -/
theorem apply_eq_apply_zero_sub (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (i : Fin (k + 2)) : e i = e 0 - ((i : ℕ) : ZMod M) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h := he i.castSucc
    rw [finRotate_apply, Fin.coeSucc_eq_succ, ih, Fin.val_castSucc] at h
    rw [Fin.val_succ, Nat.cast_succ, ← sub_sub, ← h, add_sub_cancel_right]

/-- **The interior times of a thick slab are the integers strictly between its walls**: for a
decreasing enumeration `e` of `ℤ/M` and an integer `o ≡ e 0 + 1`, the integers strictly between
`o + (L + 1) J.rev` and `o + (L + 1) (J.rev + 1)` project to the interior times of the thick slab
`J` ([QED3, eq:slab-cells] in one coordinate direction). -/
theorem intCast_mem_thickInterior [NeZero M] (hk : k + 2 = (K + 2) * (L + 1))
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) {o : ℤ} (ho : (o : ZMod M) = e 0 + 1)
    (J : Fin (K + 2)) {t : ℤ} (h₁ : o + (L + 1) * ((J.rev : ℕ) : ℤ) < t)
    (h₂ : t < o + (L + 1) * (((J.rev : ℕ) : ℤ) + 1)) : (t : ZMod M) ∈ thickInterior hk e J := by
  have hM : k + 2 = M := by simpa using Fintype.card_congr e
  have hrev : ((J.rev : ℕ) : ℤ) + J + 1 = K + 2 := by
    rw [Fin.val_rev]
    have := J.isLt
    omega
  obtain ⟨q, hq⟩ : ∃ q : ℕ, o + (L + 1) * (((J.rev : ℕ) : ℤ) + 1) - 1 - t = q :=
    Int.eq_ofNat_of_zero_le (by linarith)
  have hqL : q < L := by
    have : (q : ℤ) < L := by linarith
    omega
  refine ⟨⟨q, by omega⟩, fun h ↦ ?_, ?_⟩
  · have := congrArg Fin.val h
    simp only [Fin.val_last] at this
    omega
  rw [apply_eq_apply_zero_sub he, val_thickSlab, eq_sub_of_add_eq ho.symm]
  have key : ((o - 1 - ((q + (L + 1) * (J : ℕ) : ℕ) : ℤ) : ℤ) : ZMod M) = (t : ZMod M) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨1, ?_⟩
    rw [← hM, hk]
    push_cast
    linear_combination (-1 : ℤ) * hq + ((L : ℤ) + 1) * hrev
  rw [← key]
  push_cast
  ring

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {k N : Fin (n + 1) → ℕ}
  (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L + 1)) {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)}
  {o : Fin (n + 1) → ℤ}

/-- **Offsets of the open cells exist** for every enumeration (witness of `o ≡ e 0 + 1`). -/
theorem exists_offsets_eq_add_one (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) :
    ∃ o : Fin (n + 1) → ℤ, ∀ μ, (o μ : ZMod (m μ)) = e μ 0 + 1 :=
  ⟨fun μ ↦ ((e μ 0).val : ℤ) + 1, fun μ ↦ by push_cast; rw [ZMod.natCast_zmod_val]⟩

/-- **A lattice point of the open cell `Q_κ` projects into the open cell `κ`** of the thick slabs
([QED3, eq:slab-cells], coordinate frame, offsets `o ≡ e 0 + 1`, width `L + 1`). -/
theorem cubicProjHom_mem_thickCell (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (ho : ∀ μ, (o μ : ZMod (m μ)) = e μ 0 + 1) {κ : ∀ μ, Fin (2 * N μ + 2)}
    {v : Fin (n + 1) → ℤ} (hv : intVec v ∈ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * (L + 1))
      fun μ ↦ (((κ μ).rev : ℕ) : ℤ)) :
    cubicProjHom m v ∈ thickCell hk e κ := fun μ ↦ by
  have h := hv μ
  rw [realDot_coordFrame] at h
  simp only [intVec] at h
  push_cast at h
  refine intCast_mem_thickInterior (hk μ) (he μ) (ho μ) (κ μ) ?_ ?_
  · exact_mod_cast (by linarith [h.1] : ((o μ : ℝ) + (L + 1) * (((κ μ).rev : ℕ) : ℝ)) <
      (v μ : ℝ))
  · exact_mod_cast (by linarith [h.2] : (v μ : ℝ) <
      (o μ : ℝ) + (L + 1) * ((((κ μ).rev : ℕ) : ℝ) + 1))

/-- **A lattice cell contained in the open cell `Q_κ` projects to a cell of the open cell `κ`**
(`cellPlaquettes`, any dimension; [QED3, eq:slab-cells]). -/
theorem mem_cellPlaquettes_of_cellSet_subset
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (ho : ∀ μ, (o μ : ZMod (m μ)) = e μ 0 + 1) {κ : ∀ μ, Fin (2 * N μ + 2)} {d : ℕ}
    {σ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) d}
    (hσ : cellSet σ ⊆ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * (L + 1))
      fun μ ↦ (((κ μ).rev : ℕ) : ℤ)) :
    (⟨cubicProjHom m σ.site, σ.dirs⟩ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) d) ∈
      cellPlaquettes hk e κ := by
  have hs := cubicProjHom_mem_thickCell hk he ho (hσ fun i ↦
    ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩)
  exact fun μ ↦ ⟨fun _ ↦ thickInterior_subset_stepTimes (hk μ) (e μ) (κ μ) (hs μ),
    fun _ ↦ hs μ⟩

/-- **The projection is injective on the lattice cells contained in an open cell** `Q_κ`: two
points of `Q_κ` differ by less than the width `L + 1 ≤ mᵢ` in every coordinate. -/
theorem eq_of_cellSet_subset_of_proj_eq (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L + 1))
    (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) {A : Fin (n + 1) → ℤ} {κ' : Fin (n + 1) → ℤ} {d : ℕ}
    {σ σ' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) d}
    (hσ : cellSet σ ⊆ realCell coordFrame A (2 * (L + 1)) κ')
    (hσ' : cellSet σ' ⊆ realCell coordFrame A (2 * (L + 1)) κ')
    (h : (⟨cubicProjHom m σ.site, σ.dirs⟩ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) d) =
      ⟨cubicProjHom m σ'.site, σ'.dirs⟩) : σ = σ' := by
  have hpt : ∀ τ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) d, intVec τ.site ∈ cellSet τ :=
    fun τ i ↦ ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩
  obtain ⟨hsite, hdirs⟩ := CubicalCell.mk.inj h
  refine CubicalCell.ext (funext fun μ ↦ ?_) hdirs
  have h₁ := hσ (hpt σ) μ
  have h₂ := hσ' (hpt σ') μ
  rw [realDot_coordFrame] at h₁ h₂
  simp only [intVec] at h₁ h₂
  have hd : ((m μ : ℕ) : ℤ) ∣ σ'.site μ - σ.site μ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hsite μ)
  have hM : k μ + 2 = m μ := by simpa using Fintype.card_congr (e μ)
  have hlt : |σ'.site μ - σ.site μ| < ((m μ : ℕ) : ℤ) := by
    rw [← hM, hk μ, abs_lt]
    push_cast
    push_cast at h₁ h₂
    have b₁ : σ'.site μ - σ.site μ < L + 1 := by
      exact_mod_cast (by linarith [h₁.1, h₂.2] :
        (σ'.site μ : ℝ) - (σ.site μ : ℝ) < (L : ℝ) + 1)
    have b₂ : σ.site μ - σ'.site μ < L + 1 := by
      exact_mod_cast (by linarith [h₁.2, h₂.1] :
        (σ.site μ : ℝ) - (σ'.site μ : ℝ) < (L : ℝ) + 1)
    have hc : ((L : ℤ) + 1) ≤ (2 * (N μ : ℤ) + 2) * ((L : ℤ) + 1) :=
      le_mul_of_one_le_left (by positivity) (by linarith [Int.natCast_nonneg (N μ)])
    constructor <;> linarith
  exact (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

/-- **The field of disjoint boxes of an open cell is dominated by the field of the cell**: for
pairwise disjoint boxes `B_j ⊆ Q_κ`, `∑_j ∑_{σ ∈ B_j^{(2)}} β(π σ)² ≤ ∑_{Q_κ} β²` (`cellFieldSq`).
A step of the proof of "The lift construction puts open-slab local products in this class" after
[QED3] eq:slab-integrand-growth (QED3.tex 31a47c5 L1678): it turns the box bounds
eq:slab-box-growth (L1484–1487) of the factors into one bound on the cell; not either display. -/
theorem sum_finsum_cellsIn_le_cellFieldSq
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (ho : ∀ μ, (o μ : ZMod (m μ)) = e μ 0 + 1) {κ : ∀ μ, Fin (2 * N μ + 2)} {k' : ℕ}
    {y : Fin k' → Fin (n + 1) → ℝ} {ρ : Fin k' → ℝ}
    (hBU : ∀ j, cube (y j) (ρ j) ⊆ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * (L + 1))
      fun μ ↦ (((κ μ).rev : ℕ) : ℤ))
    (hdisj : Pairwise fun j j' ↦ Disjoint (cube (y j) (ρ j)) (cube (y j') (ρ j')))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    ∑ j, ∑ᶠ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1),
      β ⟨cubicProjHom m σ.site, σ.dirs⟩ ^ 2 ≤ cellFieldSq hk e κ β := by
  classical
  have hfin : ∀ j, (cellsIn (cube (y j) (ρ j)) (1 + 1)).Finite := fun j ↦ by
    rw [cellsIn_cube_eq_boxCells]
    exact finite_boxCells_coordFrame _ _ _
  have hpt : ∀ τ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1), intVec τ.site ∈ cellSet τ :=
    fun τ i ↦ ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩
  have hmem : ∀ x ∈ Finset.univ.sigma fun j ↦ (hfin j).toFinset,
      (⟨cubicProjHom m x.2.site, x.2.dirs⟩ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2) ∈
        cellPlaquettes hk e κ := fun x hx ↦
    mem_cellPlaquettes_of_cellSet_subset hk he ho (((hfin x.1).mem_toFinset.1
      (Finset.mem_sigma.1 hx).2).trans (hBU x.1))
  have hinj : Set.InjOn (fun x : (_ : Fin k') × CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)
      ↦ (⟨cubicProjHom m x.2.site, x.2.dirs⟩ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2))
      (Finset.univ.sigma fun j ↦ (hfin j).toFinset) := fun x hx x' hx' h ↦ by
    have h₁ := (hfin x.1).mem_toFinset.1 (Finset.mem_sigma.1 hx).2
    have h₂ := (hfin x'.1).mem_toFinset.1 (Finset.mem_sigma.1 hx').2
    have h₃ : x.2 = x'.2 := eq_of_cellSet_subset_of_proj_eq hk e (h₁.trans (hBU x.1))
      (h₂.trans (hBU x'.1)) h
    have h₄ : x.1 = x'.1 := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (h₁ (hpt x.2)) (h₃ ▸ h₂ (hpt x'.2))
    exact Sigma.ext h₄ (heq_of_eq h₃)
  calc ∑ j, ∑ᶠ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1), β ⟨cubicProjHom m σ.site, σ.dirs⟩ ^ 2
      = ∑ x ∈ Finset.univ.sigma fun j ↦ (hfin j).toFinset,
          β ⟨cubicProjHom m x.2.site, x.2.dirs⟩ ^ 2 := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun j _ ↦ finsum_mem_eq_finite_toFinset_sum _ (hfin j)
    _ = ∑ t ∈ (Finset.univ.sigma fun j ↦ (hfin j).toFinset).image fun x ↦
          (⟨cubicProjHom m x.2.site, x.2.dirs⟩ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2),
          (cellPlaquettes hk e κ).indicator (fun σ ↦ β σ ^ 2) t := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun x hx ↦
          (Set.indicator_of_mem (hmem x hx) (fun σ ↦ β σ ^ 2)).symm
    _ ≤ cellFieldSq hk e κ β :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t

end Geometry

/-! ### The coefficients of a box observable on a quotient -/

section CoverQuot

variable {n : ℕ} {s : Type*} [Fintype s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

omit [Fintype s] in
/-- **A box observable has its coefficients on finitely many generators**: those at the fermion
sites `𝒳(B)` of the box `B = y + [-ρ, ρ]ⁿ⁺¹`. -/
theorem exists_finset_coverCoeff_eq_zero [Finite s] {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ) :
    ∃ S : Finset (CoverGen n s), (∀ g ∈ S, (ofLex g).1 ∈ boxSites (cube y ρ)) ∧
      ∀ Â Ψ, ¬ Ψ ⊆ S → coverCoeff Ψ (G Â) = 0 := by
  have hV : (Set.pi univ fun μ ↦ Icc ⌈y μ - ρ⌉ ⌊y μ + ρ⌋).Finite :=
    Set.Finite.pi fun μ ↦ Set.finite_Icc _ _
  have hsite : (boxSites (s := s) (cube y ρ)).Finite := by
    refine ((hV.prod finite_univ).prod finite_univ).subset fun x hx ↦ ?_
    refine ⟨⟨fun μ _ ↦ ?_, mem_univ _⟩, mem_univ _⟩
    have h := abs_le.1 (hx (fun i ↦ by rw [sub_self, abs_zero]; norm_num :
      intVec x.1.1 ∈ cube (intVec x.1.1) (1 / 2)) μ)
    simp only [intVec] at h
    exact ⟨Int.ceil_le.2 (by linarith [h.1]), Int.le_floor.2 (by linarith [h.2])⟩
  have hgen : {g : CoverGen n s | (ofLex g).1 ∈ boxSites (cube y ρ)}.Finite :=
    ((hsite.prod (finite_univ (α := Fin 2))).preimage ofLex.injective.injOn).subset
      fun g hg ↦ ⟨hg, mem_univ _⟩
  refine ⟨hgen.toFinset, fun g hg ↦ hgen.mem_toFinset.1 hg, fun Â Ψ hΨ ↦ hG.2.1 Â Ψ ?_⟩
  obtain ⟨g, hg, hgS⟩ := Finset.not_subset.1 hΨ
  exact ⟨g, hg, fun h ↦ hgS (hgen.mem_toFinset.2 h)⟩

omit [Fintype s] in
/-- **The expansion in the ordered monomials of finitely many generators**: if the coefficients of
`x` vanish off the subsets of `S`, then `x = ∑_{Ψ ⊆ S} a_Ψ(x) Ψ`. -/
theorem eq_sum_coverCoeff_smul {S : Finset (CoverGen n s)}
    {x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hx : ∀ Ψ, ¬ Ψ ⊆ S → coverCoeff Ψ x = 0) :
    x = ∑ Ψ ∈ S.powerset, coverCoeff Ψ x •
      (Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ := by
  conv_lhs => rw [← Basis.linearCombination_repr
    (Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra x]
  rw [Finsupp.linearCombination_apply]
  refine Finsupp.sum_of_support_subset _ (fun Ψ hΨ ↦ Finset.mem_powerset.2 ?_) _
    fun _ _ ↦ zero_smul _ _
  by_contra h
  exact Finsupp.mem_support_iff.1 hΨ (hx Ψ h)

variable {X : Type*} [AddCommGroup X] [Fintype X]

/-- **The quotient of a monomial of generators over `A` lies in the subalgebra of `A`.** -/
theorem coverQuot_basis_mem_supportAlg (p : (Fin (n + 1) → ℤ) →+ X)
    {A : Set ((X × SignedPerm (Fin (n + 1))) × s)} {Ψ : Finset (CoverGen n s)}
    (hΨ : ∀ g ∈ Ψ, ((p (ofLex g).1.1.1, (ofLex g).1.1.2), (ofLex g).1.2) ∈ A) :
    coverQuot p ((Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ) ∈
      supportAlg ℂ A := by
  rw [ExteriorAlgebra.basis_apply, coverQuot, map_apply_ιMulti, ιMulti_apply]
  refine Subalgebra.list_prod_mem _ fun y hy ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  refine ι_mem_supportAlg (mem_supportSpan.2 fun q hq ↦ ?_)
  have hmem : (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm Ψ).2) i ∈
      Ψ := Finset.orderEmbOfFin_mem _ _ i
  simp only [Function.comp_apply, LinearMap.comp_apply, Finsupp.coe_basisSingleOne,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LinearEquiv.coe_coe,
    Finsupp.linearEquivFunOnFinite_apply]
  refine Finsupp.single_apply_eq_zero.2 fun h ↦ absurd ?_ hq
  subst h
  exact hΨ _ hmem

/-- **The quotient of a box observable lies in the subalgebra of the images of its sites.** -/
theorem coverQuot_mem_supportAlg_of_mem_boxObs {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ)
    (p : (Fin (n + 1) → ℤ) →+ X) {A : Set ((X × SignedPerm (Fin (n + 1))) × s)}
    (hA : ∀ x ∈ boxSites (s := s) (cube y ρ), ((p x.1.1, x.1.2), x.2) ∈ A)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverQuot p (G Â) ∈ supportAlg ℂ A := by
  obtain ⟨S, hS, h0⟩ := exists_finset_coverCoeff_eq_zero hG
  rw [eq_sum_coverCoeff_smul (h0 Â), map_sum]
  refine Subalgebra.sum_mem _ fun Ψ hΨ ↦ ?_
  rw [map_smul]
  exact Subalgebra.smul_mem _ (coverQuot_basis_mem_supportAlg p fun g hg ↦
    hA _ (hS g (Finset.mem_powerset.1 hΨ hg))) _

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The coefficients of the quotient of a box observable are measurable.** -/
theorem measurable_repr_coverQuot_of_mem_boxObs {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ)
    (p : (Fin (n + 1) → ℤ) →+ X) (T : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :
    Measurable fun Â ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (coverQuot p (G Â)) T := by
  obtain ⟨S, -, h0⟩ := exists_finset_coverCoeff_eq_zero hG
  have h (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (coverQuot p (G Â)) T =
        ∑ Ψ ∈ S.powerset, coverCoeff Ψ (G Â) * (Pi.basisFun ℂ _).ExteriorAlgebra.repr
          (coverQuot p ((Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ))
          T := by
    conv_lhs => rw [eq_sum_coverCoeff_smul (h0 Â)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  simp only [h]
  exact Finset.measurable_sum _ fun Ψ _ ↦ (hG.2.2.1 Ψ).mul_const _

/-- **The growth of the quotient of a box observable** ([QED3, eq:slab-box-growth]):
`‖ι_p G(Â)‖₁ ≤ K e^{(1/2 - ε) ∑_{B^{(2)}} (dÂ)²}`, with the `ε` of `G`. -/
theorem exists_weightedCoeffNorm_coverQuot_le {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ)
    (p : (Fin (n + 1) → ℤ) →+ X) :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ Â, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (coverQuot p (G Â)) ≤ K * Real.exp ((1 / 2 - ε) * ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1),
        coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2) := by
  obtain ⟨S, -, h0⟩ := exists_finset_coverCoeff_eq_zero hG
  obtain ⟨-, -, -, -, C, ε, hC, hε, hb⟩ := hG
  have hw : (0 : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℝ) ≤ fun _ ↦ 1 :=
    fun _ ↦ zero_le_one
  refine ⟨C * ∑ Ψ ∈ S.powerset, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
    (coverQuot p ((Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ)), ε,
    mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ weightedCoeffNorm_nonneg hw _), hε, fun Â ↦ ?_⟩
  rw [eq_sum_coverCoeff_smul (h0 Â), map_sum, Finset.mul_sum, Finset.sum_mul]
  refine (weightedCoeffNorm_sum_le hw _ _).trans (Finset.sum_le_sum fun Ψ _ ↦ ?_)
  rw [map_smul]
  refine (weightedCoeffNorm_smul_le hw _ _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hb Â Ψ) (weightedCoeffNorm_nonneg hw _)

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The evaluation of an admissible product of `U` is its value at a lift on the cells of `U`**
([QED3, §subsec:slab-local]: `F ∈ 𝒜(U)` reads the configuration through the links and the
plaquettes of `U`): for every lift `Â` of `c` on `U^{(1)}`, `U^{(2)}`,
`quotRead p r F c = ι_p(F(Â))`, `ι_p = coverQuot p`. -/
theorem quotRead_eq_of_isLiftOn_cellsIn {r : ℝ} (hr : r ≠ 0)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (p : (Fin (n + 1) → ℤ) →+ X) {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hÂ : IsLiftOn p c (cellsIn U 1) (cellsIn U (1 + 1)) Â) :
    quotRead p r F c = coverQuot p (F Â) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨k, y, ρ, G, Φ, P, hB, -, hG, hP, hΦ, -, -, rfl⟩ := hF
    rw [quotRead_smul_prod_eq hr p (fun j ↦ (Submodule.mem_inf.1 (hG j)).1) Φ (Ã := fun _ ↦ Â)
      fun j ↦ hÂ.mono (cellsIn_mono (hB j) 1) (cellsIn_mono (hB j) (1 + 1)), map_smul,
      map_list_prod, List.map_ofFn]
    exact congrArg₂ _ (hΦ _ _ fun σ hσ ↦ (hÂ.2 σ (hP σ hσ)).symm) rfl
  | zero => rw [map_zero, Pi.zero_apply, Pi.zero_apply, map_zero]
  | add F F' _ _ h h' =>
    rw [map_add, Pi.add_apply, h, h', Pi.add_apply, map_add]
  | smul a F _ h =>
    rw [map_smul, Pi.smul_apply, h, Pi.smul_apply, map_smul]

end CoverQuot

/-! ### The admissible products of an open cell are cell integrands -/

section CellArray

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N : Fin (n + 1) → ℕ} {L : ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L + 1))
  {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)} {o : Fin (n + 1) → ℤ}
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

omit [DecidableEq s] in
/-- **An admissible product of an open cell is a cell integrand** ([QED3, §subsec:slab-local],
`𝒜(Q_κ)` in the class of `eq:slab-integrand-growth` on the open cell `κ`): for pairwise disjoint
boxes `B_j ⊆ Q_κ`, `G_j ∈ 𝒢^{ev}(B_j)` and a bounded Borel `Φ` of the curvature at plaquettes of
`Q_κ`, the product `Â ↦ Φ(dÂ) ∏_j G_j(Â)` read on `∏ᵢ ℤ/mᵢ` (`quotRead`) is the value at the
configuration data of an even function `g` of the cell data (link phases, field strength) of the
open cell `κ`, with fermion fields in the cell, measurable coefficients and growth
`C e^{(1/2 - ε) ∑_{Q_κ} F²}`. The witness reads the Borel lifts `Ã_j` of the cell data on the
boxes (`boxDataLift`) when they carry the field on the boxes, and is `0` otherwise. -/
theorem exists_cellObs_smul_prod (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (ho : ∀ μ, (o μ : ZMod (m μ)) = e μ 0 + 1) {r : ℝ} (hr : 0 < r) (κ : ∀ μ, Fin (2 * N μ + 2))
    {k' : ℕ} {y : Fin k' → Fin (n + 1) → ℝ} {ρ : Fin k' → ℝ}
    {G : Fin k' → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    {Φ : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) → ℂ}
    {P : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))}
    (hBU : ∀ j, cube (y j) (ρ j) ⊆ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * (L + 1))
      fun μ ↦ (((κ μ).rev : ℕ) : ℤ))
    (hdisj : Pairwise fun j j' ↦ Disjoint (cube (y j) (ρ j)) (cube (y j') (ρ j')))
    (hG : ∀ j, G j ∈ boxObsEven s r (y j) (ρ j))
    (hP : ∀ σ ∈ P, cellSet σ ⊆ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * (L + 1))
      fun μ ↦ (((κ μ).rev : ℕ) : ℤ))
    (hΦ : ∀ F F', (∀ σ ∈ P, F σ = F' σ) → Φ F = Φ F') (hm : Measurable Φ)
    (hb : ∃ K, ∀ F, ‖Φ F‖ ≤ K) :
    ∃ g : CubicData m r → CubicEven m s,
      (∀ d, (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ∈ cellAlg s hk e κ) ∧
      (∀ d d', (∀ b ∈ cellPlaquettes hk e κ, d.1 b = d'.1 b) →
        (∀ σ ∈ cellPlaquettes hk e κ, d.2 σ = d'.2 σ) → g d = g d') ∧
      (∀ T, Measurable fun d ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr
        (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) T) ∧
      (∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ d, weightedCoeffNorm (Pi.basisFun ℂ _)
        (fun _ ↦ 1) (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ≤
          C * Real.exp ((1 / 2 - ε) * cellFieldSq hk e κ d.2)) ∧
      ∀ c : Configuration (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1,
        (g (phase _ r 1 c, fieldStrength _ r 1 c) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
          quotRead (cubicProjHom m) r (fun Â ↦ Φ (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
            (List.ofFn fun j ↦ G j Â).prod) c := by
  classical
  have : Fact (0 < r) := ⟨hr⟩
  have hw : (0 : CubicGen m s → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
  have hfin : ∀ j, (cellsIn (cube (y j) (ρ j)) (1 + 1)).Finite := fun j ↦ by
    rw [cellsIn_cube_eq_boxCells]
    exact finite_boxCells_coordFrame _ _ _
  have hcell : ∀ j {d'' : ℕ} (b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) d''),
      b ∈ boxCells coordFrame (fun μ ↦ 2 * ⌈y j μ - ρ j⌉ - 1) (fun μ ↦ 2 * ⌊y j μ + ρ j⌋ + 1) d'' →
      (⟨cubicProjHom m b.site, b.dirs⟩ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) d'') ∈
        cellPlaquettes hk e κ := fun j _ b hb ↦ by
    rw [← cellsIn_cube_eq_boxCells] at hb
    exact mem_cellPlaquettes_of_cellSet_subset hk he ho (hb.trans (hBU j))
  have hGo : ∀ j, G j ∈ boxObs s r (y j) (ρ j) := fun j ↦ (Submodule.mem_inf.1 (hG j)).1
  have hGe : ∀ j Â, G j Â ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ)) :=
    fun j Â ↦ Submodule.mem_pi.1 (Submodule.mem_inf.1 (hG j)).2 Â (mem_univ _)
  obtain ⟨Ã, hÃ⟩ : ∃ Ã : Fin k' → CubicData m r → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ,
      ∀ j d, Ã j d = boxDataLift r (cubicProjHom m) coordFrame (fun μ ↦ 2 * ⌈y j μ - ρ j⌉ - 1)
        (fun μ ↦ 2 * ⌊y j μ + ρ j⌋ + 1) d := ⟨_, fun _ _ ↦ rfl⟩
  have hÃm : ∀ j, Measurable (Ã j) := fun j ↦ by
    rw [show Ã j = _ from funext (hÃ j)]
    exact measurable_boxDataLift _ coordFrame_separates _ _
  have hÃeq : ∀ j (d d' : CubicData m r), (∀ b ∈ cellPlaquettes hk e κ, d.1 b = d'.1 b) →
      (∀ σ ∈ cellPlaquettes hk e κ, d.2 σ = d'.2 σ) → ∀ b ∈ boxCells coordFrame
        (fun μ ↦ 2 * ⌈y j μ - ρ j⌉ - 1) (fun μ ↦ 2 * ⌊y j μ + ρ j⌋ + 1) 1,
        Ã j d b = Ã j d' b := fun j d d' hd₁ hd₂ b hb ↦ by
    rw [hÃ, hÃ]
    exact boxDataLift_eq_of_eqOn _ _ _ _ (fun b' hb' ↦ hd₁ _ (hcell j b' hb'))
      (fun σ hσ ↦ hd₂ _ (hcell j σ hσ)) hb
  have hÃlift : ∀ j (c : Configuration (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1),
      IsLiftOn (cubicProjHom m) c (cellsIn (cube (y j) (ρ j)) 1)
        (cellsIn (cube (y j) (ρ j)) (1 + 1)) (Ã j (phase _ r 1 c, fieldStrength _ r 1 c)) :=
    fun j c ↦ by
      rw [hÃ]
      exact (isLiftOn_boxDataLift (fun x i ↦ map_add _ x _) _ _ _ c).mono (subset_univ _)
        (cellsIn_cube_eq_boxCells _ _ _).subset
  obtain ⟨cons, hcons⟩ : ∃ cons : CubicData m r → Prop, ∀ d, cons d ↔ ∀ j,
      ∀ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1),
        coboundary (fun i ↦ Pi.single i 1) 1 (Ã j d) σ = d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩ :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : CubicData m r → ExteriorAlgebra ℂ (CubicGen m s → ℂ), ∀ d, V d =
      Φ (fun σ ↦ d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩) •
        (List.ofFn fun j ↦ coverQuot (s := s) (cubicProjHom m) (G j (Ã j d))).prod :=
    ⟨_, fun _ ↦ rfl⟩
  have hVev : ∀ d, V d ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CubicGen m s → ℂ)) :=
    fun d ↦ by
      rw [hV]
      refine Subalgebra.smul_mem _ (list_prod_mem fun x hx ↦ ?_) _
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact map_mem_even _ (hGe j _)
  refine ⟨fun d ↦ if cons d then ⟨V d, hVev d⟩ else 0, fun d ↦ ?_, fun d d' hd₁ hd₂ ↦ ?_,
    fun T ↦ ?_, ?_, fun c ↦ ?_⟩
  · dsimp only
    by_cases hc : cons d
    · rw [ite_eq_left hc]
      change V d ∈ cellAlg s hk e κ
      rw [hV]
      refine Subalgebra.smul_mem _ (list_prod_mem fun x hx ↦ ?_) _
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact coverQuot_mem_supportAlg_of_mem_boxObs (hGo j) _
        (A := {c | c.1.1 ∈ thickCell hk e κ}) (fun x hx ↦ cubicProjHom_mem_thickCell hk he ho
          ((hBU j) (hx (fun i ↦ by rw [sub_self, abs_zero]; norm_num :
            intVec x.1.1 ∈ cube (intVec x.1.1) (1 / 2))))) _
    · rw [ite_eq_right hc]
      exact (cellAlg s hk e κ).zero_mem
  · have hÃ' : ∀ j, ∀ b ∈ boxCells coordFrame (fun μ ↦ 2 * ⌈y j μ - ρ j⌉ - 1)
        (fun μ ↦ 2 * ⌊y j μ + ρ j⌋ + 1) 1, Ã j d b = Ã j d' b := fun j ↦ hÃeq j d d' hd₁ hd₂
    have hc : cons d ↔ cons d' := by
      rw [hcons, hcons]
      refine forall_congr' fun j ↦ forall₂_congr fun σ hσ ↦ ?_
      rw [cellsIn_cube_eq_boxCells] at hσ
      rw [coboundary_eq_of_eqOn_boxCells (hÃ' j) hσ, hd₂ _ (hcell j σ hσ)]
    have hGj : ∀ j, G j (Ã j d) = G j (Ã j d') := fun j ↦ (hGo j).1 _ _ fun b hb ↦
      hÃ' j b (by rwa [cellsIn_cube_eq_boxCells] at hb)
    have hΦd : Φ (fun σ ↦ d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩) =
        Φ (fun σ ↦ d'.2 ⟨cubicProjHom m σ.site, σ.dirs⟩) := hΦ _ _ fun σ hσ ↦
      hd₂ _ (mem_cellPlaquettes_of_cellSet_subset hk he ho (hP σ hσ))
    have hVV : V d = V d' := by
      rw [hV, hV, hΦd]
      simp only [hGj]
    dsimp only
    by_cases h : cons d
    · rw [ite_eq_left h, ite_eq_left (hc.1 h)]
      exact Subtype.ext hVV
    · rw [ite_eq_right h, ite_eq_right (mt hc.2 h)]
  · have hSm : MeasurableSet {d | cons d} := by
      have h : {d | cons d} = ⋂ j, ⋂ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1),
          {d : CubicData m r | coboundary (fun i ↦ Pi.single i 1) 1 (Ã j d) σ =
            d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩} := by
        ext d
        simp [hcons]
      rw [h]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.biInter (hfin j).countable fun σ _ ↦
        measurableSet_eq_fun ((measurable_coboundary_eval _ σ).comp (hÃm j))
          ((measurable_pi_apply _).comp measurable_snd)
    have hVm : Measurable fun d ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr (V d) T := by
      simp only [hV, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact (hm.comp (measurable_pi_iff.2 fun σ ↦ (measurable_pi_apply _).comp measurable_snd)).mul
        (measurable_repr_list_prod_ofFn _ (fun j S ↦
          (measurable_repr_coverQuot_of_mem_boxObs (hGo j) _ S).comp (hÃm j)) T)
    have heq : (fun d ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr
        ((if cons d then ⟨V d, hVev d⟩ else 0 : CubicEven m s) :
          ExteriorAlgebra ℂ (CubicGen m s → ℂ)) T) = fun d ↦
        if cons d then (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr (V d) T else 0 :=
      funext fun d ↦ by split_ifs <;> simp
    dsimp only
    rw [heq]
    exact Measurable.ite hSm hVm measurable_const
  · choose K ε hK hε hbound using fun j ↦ exists_weightedCoeffNorm_coverQuot_le (hGo j)
      (cubicProjHom m)
    obtain ⟨KΦ, hKΦ⟩ := hb
    obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
        (Fin.cons (1 / 2) ε : Fin (k' + 1) → ℝ) := ⟨_, rfl⟩
    have hε₀pos : 0 < ε₀ := by
      rw [hε₀]
      refine (Finset.lt_inf'_iff _).2 fun i _ ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simpa using hε j
    have hε₀half : ε₀ ≤ 1 / 2 :=
      hε₀ ▸ (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (Fin.cons_zero _ _)
    have hε₀j : ∀ j, ε₀ ≤ ε j := fun j ↦
      hε₀ ▸ (Finset.inf'_le _ (Finset.mem_univ j.succ)).trans_eq (Fin.cons_succ _ _ _)
    have hC0 : 0 ≤ max KΦ 0 * (∏ j, K j) :=
      mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun j _ ↦ hK j)
    refine ⟨max KΦ 0 * (∏ j, K j), ε₀, hC0, hε₀pos, hε₀half, fun d ↦ ?_⟩
    dsimp only
    by_cases hc : cons d
    swap
    · rw [ite_eq_right hc]
      simp only [ZeroMemClass.coe_zero, weightedCoeffNorm_zero]
      exact mul_nonneg hC0 (Real.exp_pos _).le
    rw [ite_eq_left hc]
    change weightedCoeffNorm _ _ (V d) ≤ _
    have hc' := (hcons d).1 hc
    have hS0 : ∀ j, 0 ≤ ∑ᶠ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1),
        d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩ ^ 2 := fun j ↦
      finsum_nonneg fun σ ↦ finsum_nonneg fun _ ↦ sq_nonneg _
    have hSj : ∀ j, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
        (coverQuot (s := s) (cubicProjHom m) (G j (Ã j d))) ≤
          K j * Real.exp ((1 / 2 - ε₀) * ∑ᶠ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1),
            d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩ ^ 2) := fun j ↦ by
      refine (hbound j (Ã j d)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hK j))
      have h : ∑ᶠ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1),
          coboundary (fun i ↦ Pi.single i 1) 1 (Ã j d) σ ^ 2 =
            ∑ᶠ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1), d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩ ^ 2 :=
        finsum_mem_congr rfl fun σ hσ ↦ by rw [hc' j σ hσ]
      rw [h]
      exact mul_le_mul_of_nonneg_right (by linarith [hε₀j j]) (hS0 j)
    rw [hV]
    calc _ ≤ ‖Φ (fun σ ↦ d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩)‖ *
          weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
            (List.ofFn fun j ↦ coverQuot (s := s) (cubicProjHom m) (G j (Ã j d))).prod :=
          weightedCoeffNorm_smul_le hw _ _
      _ ≤ max KΦ 0 * ∏ j, (K j * Real.exp ((1 / 2 - ε₀) *
          ∑ᶠ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1), d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩ ^ 2)) := by
          refine mul_le_mul ((hKΦ _).trans (le_max_left _ _)) ?_ (weightedCoeffNorm_nonneg hw _)
            (le_max_right _ _)
          refine (weightedCoeffNorm_list_prod_le hw _).trans ?_
          rw [List.map_ofFn, List.prod_ofFn]
          exact Finset.prod_le_prod₀ (fun j _ ↦ weightedCoeffNorm_nonneg hw _) fun j _ ↦ hSj j
      _ = max KΦ 0 * (∏ j, K j) * Real.exp ((1 / 2 - ε₀) * ∑ j,
          ∑ᶠ σ ∈ cellsIn (cube (y j) (ρ j)) (1 + 1), d.2 ⟨cubicProjHom m σ.site, σ.dirs⟩ ^ 2) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, mul_assoc]
      _ ≤ max KΦ 0 * (∏ j, K j) * Real.exp ((1 / 2 - ε₀) * cellFieldSq hk e κ d.2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (sum_finsum_cellsIn_le_cellFieldSq hk he ho hBU hdisj d.2) (by linarith))) hC0
  · have hc : cons (phase _ r 1 c, fieldStrength _ r 1 c) :=
      (hcons _).2 fun j σ hσ ↦ (hÃlift j c).2 σ hσ
    dsimp only
    rw [ite_eq_left hc]
    change V _ = _
    rw [hV, quotRead_smul_prod_eq hr.ne' (cubicProjHom m) hGo Φ (fun j ↦ hÃlift j c)]

omit [DecidableEq s] in
/-- **The admissible products of the open cells are cell arrays** ([QED3, §subsec:slab-local]:
`G_κ ∈ 𝒜(Q_κ)` of Theorem `thm:slab-chessboard` lies in the class of `eq:slab-integrand-growth`
on the open cells, consumed by the chessboard estimate `norm_cellFieldFunctional_pow_le_prod_*`):
on `∏ᵢ ℤ/mᵢ`, `mᵢ = (2Nᵢ + 2)(L + 1)`, with the thick slabs of decreasing enumerations `e` and
the open cells `Q_κ = realCell coordFrame (2 o) (2 (L + 1)) κ.rev` of the cover (`o ≡ e 0 + 1`),
every family `F_κ ∈ 𝒜(Q_κ)` is read on the configurations (`quotRead`) by a cell array `G`:
`G_κ(A mod r, F) = F_κ` evaluated at the configuration. -/
theorem exists_isCellArray_of_mem_admissible
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (ho : ∀ μ, (o μ : ZMod (m μ)) = e μ 0 + 1) {r : ℝ} (hr : 0 < r)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r ⊥ (realCell coordFrame (fun μ ↦ 2 * o μ) (2 * (L + 1))
      fun μ ↦ (((κ μ).rev : ℕ) : ℤ))) :
    ∃ G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s, IsCellArray s hk e G ∧
      ∀ κ (c : Configuration (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1),
        (G κ (phase _ r 1 c, fieldStrength _ r 1 c) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
          quotRead (cubicProjHom m) r (F κ) c := by
  have hw : (0 : CubicGen m s → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
  have key : ∀ κ, ∃ g : CubicData m r → CubicEven m s,
        (∀ d, (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ∈ cellAlg s hk e κ) ∧
        (∀ d d', (∀ b ∈ cellPlaquettes hk e κ, d.1 b = d'.1 b) →
          (∀ σ ∈ cellPlaquettes hk e κ, d.2 σ = d'.2 σ) → g d = g d') ∧
        (∀ T, Measurable fun d ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr
          (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) T) ∧
        (∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ d, weightedCoeffNorm (Pi.basisFun ℂ _)
          (fun _ ↦ 1) (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ≤
            C * Real.exp ((1 / 2 - ε) * cellFieldSq hk e κ d.2)) ∧
        ∀ c : Configuration (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1,
          (g (phase _ r 1 c, fieldStrength _ r 1 c) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
            quotRead (cubicProjHom m) r (F κ) c := fun κ ↦ by
    refine Submodule.span_induction (p := fun FF _ ↦ ∃ g : CubicData m r → CubicEven m s,
        (∀ d, (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ∈ cellAlg s hk e κ) ∧
        (∀ d d', (∀ b ∈ cellPlaquettes hk e κ, d.1 b = d'.1 b) →
          (∀ σ ∈ cellPlaquettes hk e κ, d.2 σ = d'.2 σ) → g d = g d') ∧
        (∀ T, Measurable fun d ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr
          (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) T) ∧
        (∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ d, weightedCoeffNorm (Pi.basisFun ℂ _)
          (fun _ ↦ 1) (g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ≤
            C * Real.exp ((1 / 2 - ε) * cellFieldSq hk e κ d.2)) ∧
        ∀ c : Configuration (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1,
          (g (phase _ r 1 c, fieldStrength _ r 1 c) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
            quotRead (cubicProjHom m) r FF c) ?_ ?_ ?_ ?_ (hF κ)
    · rintro _ ⟨k', y, ρ, G, Φ, P, hBU, hE, hG, hP, hΦ, hm, hb, rfl⟩
      exact exists_cellObs_smul_prod hk he ho hr κ hBU hE.pairwise_disjoint hG hP hΦ hm hb
    · refine ⟨0, fun d ↦ (cellAlg s hk e κ).zero_mem, fun _ _ _ _ ↦ rfl, fun T ↦ ?_,
        ⟨0, 1 / 2, le_rfl, one_half_pos, le_rfl, fun d ↦ ?_⟩, fun c ↦ ?_⟩
      · simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, Finsupp.coe_zero]
        exact measurable_const
      · simp [weightedCoeffNorm_zero]
      · simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero]
    · rintro F₁ F₂ _ _ ⟨g₁, h₁a, h₁b, h₁c, ⟨C₁, ε₁, hC₁, hε₁, hε₁', h₁d⟩, h₁e⟩
        ⟨g₂, h₂a, h₂b, h₂c, ⟨C₂, ε₂, hC₂, hε₂, hε₂', h₂d⟩, h₂e⟩
      refine ⟨g₁ + g₂, fun d ↦ add_mem (h₁a d) (h₂a d), fun d d' hd₁ hd₂ ↦ ?_, fun T ↦ ?_,
        ⟨C₁ + C₂, min ε₁ ε₂, add_nonneg hC₁ hC₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hε₁',
          fun d ↦ ?_⟩, fun c ↦ ?_⟩
      · simp only [Pi.add_apply, h₁b d d' hd₁ hd₂, h₂b d d' hd₁ hd₂]
      · simp only [Pi.add_apply, Subalgebra.coe_add, map_add, Finsupp.coe_add]
        exact (h₁c T).add (h₂c T)
      · have hS := cellFieldSq_nonneg hk e κ d.2
        have hexp : ∀ ε', min ε₁ ε₂ ≤ ε' → Real.exp ((1 / 2 - ε') * cellFieldSq hk e κ d.2) ≤
            Real.exp ((1 / 2 - min ε₁ ε₂) * cellFieldSq hk e κ d.2) := fun ε' h ↦
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hS)
        simp only [Pi.add_apply, Subalgebra.coe_add]
        refine (weightedCoeffNorm_add_le hw _ _).trans ?_
        rw [add_mul]
        exact add_le_add ((h₁d d).trans (mul_le_mul_of_nonneg_left (hexp ε₁ (min_le_left _ _))
          hC₁)) ((h₂d d).trans (mul_le_mul_of_nonneg_left (hexp ε₂ (min_le_right _ _)) hC₂))
      · simp only [Pi.add_apply, Subalgebra.coe_add, h₁e c, h₂e c, map_add]
    · rintro a F' _ ⟨g', ha, hb, hc, ⟨C', ε', hC', hε', hε'', hd⟩, he'⟩
      refine ⟨a • g', fun d ↦ Subalgebra.smul_mem _ (ha d) a, fun d d' hd₁ hd₂ ↦ ?_, fun T ↦ ?_,
        ⟨‖a‖ * C', ε', mul_nonneg (norm_nonneg _) hC', hε', hε'', fun d ↦ ?_⟩, fun c ↦ ?_⟩
      · simp only [Pi.smul_apply, hb d d' hd₁ hd₂]
      · simp only [Pi.smul_apply, Subalgebra.coe_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact (hc T).const_mul a
      · simp only [Pi.smul_apply, Subalgebra.coe_smul]
        rw [weightedCoeffNorm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hd d) (norm_nonneg a)
      · simp only [Pi.smul_apply, Subalgebra.coe_smul, he' c, map_smul]
  choose g hg₁ hg₂ hg₃ hg₄ hg₅ using key
  choose C ε hC hε hε' hb using hg₄
  have hne : (Finset.univ : Finset (∀ μ, Fin (2 * N μ + 2))).Nonempty :=
    ⟨fun μ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨g, ⟨hg₁, hg₂, hg₃, ⟨∑ κ, C κ, Finset.univ.inf' hne ε, Finset.sum_nonneg fun κ _ ↦ hC κ,
    (Finset.lt_inf'_iff _).2 fun κ _ ↦ hε κ,
    (Finset.inf'_le _ (Finset.mem_univ (fun μ ↦ ⟨0, by omega⟩))).trans (hε' _), fun κ d ↦ ?_⟩⟩,
    hg₅⟩
  have hS := cellFieldSq_nonneg hk e κ d.2
  have hκ := Finset.inf'_le ε (Finset.mem_univ κ)
  exact (hb κ d).trans (mul_le_mul (Finset.single_le_sum (fun κ _ ↦ hC κ) (Finset.mem_univ κ))
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hS)) (Real.exp_pos _).le
    (Finset.sum_nonneg fun κ _ ↦ hC κ))

omit [DecidableEq s] in
/-- **The admissible products of the open cells at any integer offsets are cell arrays along the
translated covering map** ([QED3, §subsec:slab-local]; corollary of
`exists_isCellArray_of_mem_admissible` and the translation covariance): for the open cells
`Q'_κ = realCell coordFrame (2 o') (2 (L + 1)) κ.rev` at integer offsets `o'` and a lattice
vector `w` with `o' + w ≡ e 0 + 1` (one exists, `exists_offsets_eq_add_one`), every family
`F_κ ∈ 𝒜(Q'_κ)` is read by a cell array `G` through the translation by `p w`:
`G_κ(A mod r, F) = T_{p w} ι_p F_κ(τ_{p w}^* c)`. -/
theorem exists_isCellArray_of_mem_admissible_translate
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i) {o' w : Fin (n + 1) → ℤ}
    (hw : ∀ μ, ((o' μ + w μ : ℤ) : ZMod (m μ)) = e μ 0 + 1) {r : ℝ} (hr : 0 < r)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r ⊥ (realCell coordFrame (fun μ ↦ 2 * o' μ) (2 * (L + 1))
      fun μ ↦ (((κ μ).rev : ℕ) : ℤ))) :
    ∃ G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s, IsCellArray s hk e G ∧
      ∀ κ (c : Configuration (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1),
        (G κ (phase _ r 1 c, fieldStrength _ r 1 c) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
          map (AffineSignedPerm.siteRelabel (AffineSignedPerm.siteShift (cubicProjHom m w)))
            (quotRead (cubicProjHom m) r (F κ) (pullbackConfig (LatticeIsometry.translate
              (fun μ ↦ cubicProjHom m (Pi.single μ 1)) (cubicProjHom m w)) r 1 c)) := by
  obtain ⟨G, hG, hGF⟩ := exists_isCellArray_of_mem_admissible hk he (o := o' + w) hw hr
    (F := fun κ ↦ obsTranslate w (F κ)) fun κ ↦ by
      rw [← image_add_realCell_coordFrame]
      exact obsTranslate_mem_admissible (hF κ) w
  exact ⟨G, hG, fun κ c ↦ (hGF κ c).trans (quotRead_obsTranslate hr.ne' (hF κ) _ w c)⟩

end CellArray

/-! ### The chessboard estimate after a first straightening -/

section Straightening

open MeasureTheory AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Fin (n + 1) → Matrix s s ℂ)
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

/-- **The chessboard estimate after a first straightening** (the directions `x₂, …` of the proof
of [QED3, thm:slab-chessboard], the iteration `GibbsMeasure.norm_pow_prod_le_prod_cellMove` with a
first functional `x` of a torus straightened in the direction `0`): if a value `x` (the partition
function of the cell integrands on the torus before the first straightening, such as
`Z_{D(a,2a,c)}[∏_κ G_κ]`) satisfies the comparison in the direction `0` with the layer arrays of a
cell array `G` on `∏ᵢ ℤ/mᵢ`, `‖x‖^{2N₀ + 2} ≤ ∏_I ‖Z_𝕋[R₀^I G]‖`, then
`‖x‖^N ≤ ∏_κ ‖Z_𝕋[Fold G_κ]‖`, `N = ∏_μ (2N_μ + 2)`. -/
theorem norm_pow_le_prod_cellMove_of_pow_le_prod_layerMove {r : ℝ} (hr : 0 < r)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = Matrix.diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}
    (hG : IsCellArray s hk e G) {x : ℂ}
    (hx : ‖x‖ ^ (2 * N 0 + 2) ≤ ∏ I, ‖cellFieldFunctional s γ w ρ M r
      (GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') 0 I G)‖) :
    ‖x‖ ^ ∏ μ, (2 * N μ + 2) ≤
      ∏ κ, ‖cellFieldFunctional s γ w ρ M r
        (GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ (G κ))‖ := by
  classical
  have h := GibbsMeasure.norm_pow_prod_le_prod_cellMove (fieldCellMoves hk e ev S S')
    (IsCellArray s hk e)
    (fun a G' ↦ if a = 0 ∧ G' = G then x else cellFieldFunctional s γ w ρ M r G')
    (fun μ I _ hG ↦ hG.layerMove hk e ev S S' he μ I) (fun μ G' hG' ↦ ?_) G hG
  · simpa only [and_self, ite_true, Fin.last_pos.ne', false_and, ite_false] using h
  · simp only [Fin.succ_ne_zero, false_and, ite_false]
    by_cases h0 : μ = 0 ∧ G' = G
    · obtain ⟨rfl, rfl⟩ := h0
      simpa only [Fin.castSucc_zero, and_self, ite_true] using hx
    · rw [ite_eq_right fun h ↦ h0 ⟨Fin.castSucc_eq_zero_iff.1 h.1, h.2⟩]
      exact norm_cellFieldFunctional_pow_le_prod_layerMove hk e ev S S' μ hr he he' hγ hγγ hγ0
        hev hw0 hρ M hSS' hS hG'

end Straightening

end AbelianGauge
