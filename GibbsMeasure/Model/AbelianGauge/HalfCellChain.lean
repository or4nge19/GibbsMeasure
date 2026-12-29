/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberChainTrace
public import GibbsMeasure.Model.AbelianGauge.HalfCellTorus
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.AxisCylinder
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.CoordinateReflection

/-!
# The functional of the half-cell torus as a chain trace along a coordinate direction

The rectangular torus `∏ ν, ℤ/(K ν p)` unrolled along the direction `μ` is the cylinder
`ℤ × ∏_{ν ≠ μ} ℤ/(K ν p)` (`CubicalCochain.AxisCylinder`) with the doubled height `2 x_μ`. Its
alternating chain of width `p` (`CubicalCochain.axisChain`: the points `(⌊j/2⌋ p, 0)`, the classes
`j mod 2` with the offsets `0` and `p`) cuts the torus at the walls `x_μ = j p / 2` of the cells of
width `p / 2`: site planes for even `j`, link planes for odd `j` and odd `p`. Its `2 K μ` slabs are
the columns of cells `κ` with `κ μ = l`.

* **The chain hypotheses hold** (`axisChain_gap`, `sum_abs_axisHeight_single`, …): the cylinder
  projects onto the torus with kernel the multiples of the closing vector, the height has finite
  fibres, the levels are `p ≥ 3` apart (the chamber sites of a key or a block are finitely many:
  `AffineSignedPerm.finite_keySite`, `AffineSignedPerm.finite_chainBlockSite`).
* **The copies of base-cell observables factor over the slabs** (`prod_halfCellCopy_torusField`):
  the copy in the cell `κ` reads the field strength of the slab `κ μ` on the cylinder plaquettes
  `halfCellCyl κ σ` of the base-cell plaquettes `σ` (`halfCellField`), which lie in the window of
  the slab (`halfCellCyl_mem_slabWindowCells`) and are distinct (`halfCellCyl_inj`).
* **The insertions are dominated by a slab Gaussian** (`abs_halfSlabInsertion_mul_slabWeight_le`):
  observables of growth `e^{(1/2 - ε) ∑ F²}` reach the collars only next to the link planes, at
  heights `p ± 1`, where the split `halfTheta ε` puts the weight `1/2 - ε/2` on their side
  (`exp_mul_slabWeight_le_slabGauss`).
* **The bridge** (`halfTorusFunctional_eq_integral_trace`, `halfTorusFunctional_eq_tsum_inner`):
  `Z_K[∏_κ O_κ^{(κ)}] = ∫ tr (G_{L+1}(D_{L+1}) ⋯ G₀(D₀)) = ∑ᵢ ⟪b i, 𝔖[G_{L+1}] ⋯ 𝔖[G₀] b i⟫`, the
  slab integrands `G_l = halfChainIntegrand l` of the chain with the insertions
  `Y_l = ∏_{κ μ = l} O_κ (halfCellField l κ ·)` (`AbelianGauge.chainSlabIntegrand`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*, §3.1.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The axis cylinder of a rectangular torus as a chain cylinder -/

section Axis

variable {n : ℕ} (N : Fin (n + 1) → ℕ) (μ : Fin (n + 1))

/-- The lattice projects onto the torus through the axis cylinder. -/
theorem axisProj_comp_axisCylinderHom :
    (axisProj N μ).comp (axisCylinderHom N μ) = cubicProjHom N :=
  AddMonoidHom.ext fun v ↦ axisProj_axisCylinderHom N μ v

/-- The height of the axis cylinder is the doubled height along the normal `e_μ`. -/
theorem axisHeight_axisCylinderHom_eq (v : Fin (n + 1) → ℤ) :
    axisHeight N μ (axisCylinderHom N μ v) =
      2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ v) := by
  simp

/-- The steps of the axis cylinder change the height by at most `2` in total. -/
theorem sum_abs_axisHeight_single :
    ∑ i, |axisHeight N μ (axisCylinderHom N μ (Pi.single i 1))| ≤ 1 + 1 := by
  rw [Finset.sum_eq_single μ (fun i _ hi ↦ by
    simp [Pi.single_apply, Ne.symm hi]) (by simp)]
  simp

/-- The heights of the steps of the axis cylinder: `2` along `μ`, `0` across. -/
theorem axisHeight_single (i : Fin (n + 1)) :
    axisHeight N μ (axisCylinderHom N μ (Pi.single i 1)) = if i = μ then 2 else 0 := by
  rw [axisHeight_axisCylinderHom]
  by_cases hi : i = μ
  · subst hi
    simp
  · simp [hi, Ne.symm hi]

/-- The lowest height of a cell of the axis cylinder is the height of its site. -/
theorem heightMin_axis {k : ℕ} (c : CubicalCell (AxisCylinder N μ) (Fin (n + 1)) k) :
    c.heightMin (axisHeight N μ) (fun i ↦ axisCylinderHom N μ (Pi.single i 1)) =
      2 * c.site.1 := by
  simp only [heightMin, axisHeight_single]
  rw [Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp, add_zero, axisHeight_apply]

/-- The highest height of a cell of the axis cylinder: `2` above its site along `μ`. -/
theorem heightMax_axis {k : ℕ} (c : CubicalCell (AxisCylinder N μ) (Fin (n + 1)) k) :
    c.heightMax (axisHeight N μ) (fun i ↦ axisCylinderHom N μ (Pi.single i 1)) =
      2 * c.site.1 + if μ ∈ (c.dirs : Finset (Fin (n + 1))) then 2 else 0 := by
  simp only [heightMax, axisHeight_single]
  rw [Finset.sum_congr rfl fun i _ ↦ (show max 0 (if i = μ then (2 : ℤ) else 0) =
    if i = μ then 2 else 0 by split_ifs <;> simp), Finset.sum_ite_eq', axisHeight_apply]

variable {p L : ℕ}

/-- The alternating chain of `L + 2` slabs closes on the torus of side `N μ = (L + 2) / 2 · p`. -/
theorem axisChain_last_sub_zero_of (hN : N μ = (L + 2) / 2 * p) :
    axisChain N μ p (Fin.last (L + 2)) - axisChain N μ p (0 : Fin (L + 2 + 1)) =
      axisCylinderHom N μ (Pi.single μ (N μ : ℤ)) := by
  rw [axisChain, axisChain, ← map_sub, Fin.val_last, Fin.val_zero, Nat.zero_div, zero_mul,
    Nat.cast_zero, Pi.single_zero, sub_zero, hN]

theorem axisChainClass_last_of_even (hL : Even (L + 2)) :
    axisChainClass (Fin.last (L + 2)) = axisChainClass (0 : Fin (L + 2 + 1)) := by
  ext
  simp [axisChainClass, Nat.even_iff.1 hL]

/-- The levels of the alternating chain are more than `2` apart for `p ≥ 3`. -/
theorem axisChain_gap (hp : 3 ≤ p) (j : Fin (L + 2)) :
    axisHeight N μ (axisChain N μ p j.castSucc) +
        axisChainOffset p (axisChainClass j.castSucc) + 2 * 1 <
      axisHeight N μ (axisChain N μ p j.succ) + axisChainOffset p (axisChainClass j.succ) := by
  rw [axisChain_level, axisChain_level]
  simp only [Fin.val_castSucc, Fin.val_succ]
  push_cast
  nlinarith

end Axis

/-! ### The copies of base-cell observables along the chain -/

section HalfTorus

variable (p : ℕ) (K : Fin 3 → ℕ) (μ : Fin 3)

/-- **The integer wall map of the cell `κ`**: `x_ν ↦ x_ν + i p` for `κ ν = 2 i` and
`x_ν ↦ (i + 1) p - x_ν` for `κ ν = 2 i + 1`. -/
def halfWallInt (κ : ∀ ν, Fin (2 * K ν)) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun ν ↦ if Even (κ ν : ℕ) then x ν + ((κ ν / 2 * p : ℕ) : ℤ)
    else (((κ ν / 2 + 1) * p : ℕ) : ℤ) - x ν

/-- The wall map of the torus is the integer wall map read on the torus. -/
theorem halfWall_toFun_cubicProjHom (κ : ∀ ν, Fin (2 * K ν)) (x : Fin 3 → ℤ) :
    (halfWall p K κ).toFun (cubicProjHom (fun ν ↦ K ν * p) x) =
      cubicProjHom (fun ν ↦ K ν * p) (halfWallInt p K κ x) := by
  funext ν
  change halfWallCoord p K ν (κ ν) _ = _
  simp only [halfWallCoord, cubicProjHom_apply, halfWallInt]
  split_ifs <;> simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]

/-- **The cylinder plaquette of a plaquette of the base cell in the cell `κ`**: the image under
the integer wall map, read on the axis cylinder. -/
def halfCellCyl (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :
    CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) 2 :=
  ⟨axisCylinderHom (fun ν ↦ K ν * p) μ (halfWallInt p K κ σ.site -
      ∑ i ∈ (σ.dirs : Finset (Fin 3)) with (halfWall p K κ).sign i = -1, Pi.single i 1),
    σ.dirs⟩

/-- **The torus plaquette of the cylinder plaquette of `σ` is the plaquette that the copy in the
cell `κ` reads.** -/
theorem cellProj_halfCellCyl (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :
    cellProj (axisProj (fun ν ↦ K ν * p) μ) (halfCellCyl p K μ κ σ) =
      ⟨(halfWall p K κ).toFun (cubicProjHom (fun ν ↦ K ν * p) σ.site) -
          ∑ i ∈ (σ.dirs : Finset (Fin 3)) with (halfWall p K κ).sign i = -1,
            (fun ν ↦ (Pi.single ν 1 : ∀ i, ZMod (K i * p))) ((halfWall p K κ).dirs i),
        Set.powersetCard.map 2 (halfWall p K κ).dirs.toEmbedding σ.dirs⟩ := by
  refine CubicalCell.ext ?_ ?_
  · simp only [cellProj_site, halfCellCyl]
    rw [show ∀ v, axisProj (fun ν ↦ K ν * p) μ (axisCylinderHom (fun ν ↦ K ν * p) μ v) =
        cubicProjHom (fun ν ↦ K ν * p) v from fun v ↦ axisProj_axisCylinderHom _ _ v,
      map_sub, map_sum, halfWall_toFun_cubicProjHom]
    simp only [cubicProjHom_single]
    rfl
  · refine Subtype.ext ?_
    simp [halfCellCyl, halfWall]

/-- **The integer site of the cylinder plaquette of `σ` in the cell `κ`**: the image of the site
under the integer wall map, moved back along the reversed directions of `σ`. -/
def halfCellSite (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) : Fin 3 → ℤ :=
  halfWallInt p K κ σ.site -
    ∑ i ∈ (σ.dirs : Finset (Fin 3)) with (halfWall p K κ).sign i = -1, Pi.single i 1

theorem halfCellCyl_site (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :
    (halfCellCyl p K μ κ σ).site = axisCylinderHom (fun ν ↦ K ν * p) μ (halfCellSite p K κ σ) :=
  rfl

theorem halfCellCyl_dirs (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :
    (halfCellCyl p K μ κ σ).dirs = σ.dirs :=
  rfl

theorem halfCellSite_apply (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2)
    (ν : Fin 3) :
    halfCellSite p K κ σ ν = halfWallInt p K κ σ.site ν -
      if ν ∈ (σ.dirs : Finset (Fin 3)) ∧ ¬Even (κ ν : ℕ) then 1 else 0 := by
  have hsign : (halfWall p K κ).sign ν = if Even (κ ν : ℕ) then 1 else -1 := rfl
  have hne : ((1 : ℤˣ) = -1) ↔ False := by decide
  rw [halfCellSite, Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single]
  by_cases he : Even (κ ν : ℕ) <;> simp [Finset.mem_filter, hsign, he, hne]

/-- **The cylinder plaquette of `σ` lies in the cell `κ`**: along each direction `ν` its site `u`
has `κ_ν p ≤ 2 u_ν < (κ_ν + 1) p`, with room for the step along `ν ∈ σ` and strictly off the walls
for `ν ∉ σ`. -/
theorem halfCellSite_mem (κ : ∀ ν, Fin (2 * K ν)) {σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2}
    (hσ : σ ∈ baseCellPlaquettes p) (ν : Fin 3) :
    (((κ ν : ℕ) * p : ℕ) : ℤ) ≤ 2 * halfCellSite p K κ σ ν ∧
      2 * halfCellSite p K κ σ ν < ((((κ ν : ℕ) + 1) * p : ℕ) : ℤ) ∧
      (ν ∈ (σ.dirs : Finset (Fin 3)) →
        2 * halfCellSite p K κ σ ν + 2 ≤ ((((κ ν : ℕ) + 1) * p : ℕ) : ℤ)) ∧
      (ν ∉ (σ.dirs : Finset (Fin 3)) →
        (((κ ν : ℕ) * p : ℕ) : ℤ) < 2 * halfCellSite p K κ σ ν) := by
  obtain ⟨hin, hout⟩ := hσ ν
  rw [halfCellSite_apply]
  rcases Nat.even_or_odd' (κ ν : ℕ) with ⟨i, hi | hi⟩
  · have he : Even (κ ν : ℕ) := ⟨i, by omega⟩
    have h1 : (κ ν : ℕ) / 2 = i := by omega
    have hk : ((κ ν : ℕ) : ℤ) = 2 * i := by exact_mod_cast hi
    simp only [halfWallInt, he, ↓reduceIte, not_true_eq_false, and_false, sub_zero, h1]
    push_cast
    rw [hk]
    by_cases hd : ν ∈ (σ.dirs : Finset (Fin 3))
    · obtain ⟨h5, h6⟩ := hin hd
      exact ⟨by nlinarith, by nlinarith, fun _ ↦ by nlinarith, fun h ↦ absurd hd h⟩
    · obtain ⟨h5, h6⟩ := hout hd
      exact ⟨by nlinarith, by nlinarith, fun h ↦ absurd h hd, fun _ ↦ by nlinarith⟩
  · have he : ¬Even (κ ν : ℕ) := Nat.not_even_iff_odd.2 ⟨i, hi⟩
    have h1 : (κ ν : ℕ) / 2 = i := by omega
    have hk : ((κ ν : ℕ) : ℤ) = 2 * i + 1 := by exact_mod_cast hi
    simp only [halfWallInt, he, ↓reduceIte, not_false_eq_true, and_true, h1]
    by_cases hd : ν ∈ (σ.dirs : Finset (Fin 3))
    · obtain ⟨h5, h6⟩ := hin hd
      rw [ite_eq_left hd]
      push_cast
      rw [hk]
      exact ⟨by nlinarith, by nlinarith, fun _ ↦ by nlinarith, fun h ↦ absurd hd h⟩
    · obtain ⟨h5, h6⟩ := hout hd
      rw [ite_eq_right hd]
      push_cast
      rw [hk]
      exact ⟨by nlinarith, by nlinarith, fun h ↦ absurd h hd, fun _ ↦ by nlinarith⟩

/-- **The copies of the base cell read different cylinder plaquettes**: the cylinder plaquette of
a base-cell plaquette in a cell determines the cell and the plaquette. -/
theorem halfCellCyl_inj {κ κ' : ∀ ν, Fin (2 * K ν)} {σ σ' : CubicalCell (Fin 3 → ℤ) (Fin 3) 2}
    (hσ : σ ∈ baseCellPlaquettes p) (hσ' : σ' ∈ baseCellPlaquettes p)
    (h : halfCellCyl p K μ κ σ = halfCellCyl p K μ κ' σ') : κ = κ' ∧ σ = σ' := by
  have hd0 := congrArg CubicalCell.dirs h
  have hd : σ.dirs = σ'.dirs := hd0
  have hs := congrArg CubicalCell.site h
  rw [halfCellCyl_site, halfCellCyl_site, axisCylinderHom_apply, axisCylinderHom_apply,
    Prod.mk.injEq] at hs
  have hu : ∀ ν, halfCellSite p K κ σ ν = halfCellSite p K κ' σ' ν := by
    intro ν
    by_cases hν : ν = μ
    · subst hν
      exact hs.1
    · have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hs.2 ⟨ν, hν⟩)
      dsimp only at h1
      obtain ⟨b1, b2, -, -⟩ := halfCellSite_mem p K κ hσ ν
      obtain ⟨b1', b2', -, -⟩ := halfCellSite_mem p K κ' hσ' ν
      have hk : (((κ ν : ℕ) + 1) * p : ℕ) ≤ 2 * (K ν * p) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by have := (κ ν).2; omega)
      have hk' : (((κ' ν : ℕ) + 1) * p : ℕ) ≤ 2 * (K ν * p) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by have := (κ' ν).2; omega)
      have hk1 : ((((κ ν : ℕ) + 1) * p : ℕ) : ℤ) ≤ 2 * ((K ν * p : ℕ) : ℤ) := by exact_mod_cast hk
      have hk1' : ((((κ' ν : ℕ) + 1) * p : ℕ) : ℤ) ≤ 2 * ((K ν * p : ℕ) : ℤ) := by
        exact_mod_cast hk'
      have h0 : (0 : ℤ) ≤ (((κ ν : ℕ) * p : ℕ) : ℤ) := Int.natCast_nonneg _
      have h0' : (0 : ℤ) ≤ (((κ' ν : ℕ) * p : ℕ) : ℤ) := Int.natCast_nonneg _
      refine (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨?_, ?_⟩))).symm <;>
        linarith
  have hκ : ∀ ν, κ ν = κ' ν := by
    intro ν
    obtain ⟨b1, b2, -, -⟩ := halfCellSite_mem p K κ hσ ν
    obtain ⟨b1', b2', -, -⟩ := halfCellSite_mem p K κ' hσ' ν
    rw [hu ν] at b1 b2
    have e1 : (κ ν : ℕ) * p < ((κ' ν : ℕ) + 1) * p := by exact_mod_cast b1.trans_lt b2'
    have e2 : (κ' ν : ℕ) * p < ((κ ν : ℕ) + 1) * p := by exact_mod_cast b1'.trans_lt b2
    have := Nat.lt_of_mul_lt_mul_right e1
    have := Nat.lt_of_mul_lt_mul_right e2
    exact Fin.ext (by omega)
  have hsite : ∀ ν, σ.site ν = σ'.site ν := by
    intro ν
    have h := hu ν
    rw [halfCellSite_apply, halfCellSite_apply] at h
    simp only [halfWallInt] at h
    rw [← hκ ν, ← hd] at h
    split_ifs at h <;> omega
  exact ⟨funext hκ, CubicalCell.ext (funext hsite) hd⟩

/-- **The base-cell plaquettes as a finite set**: they lie in the box `[0, p]³`. -/
noncomputable def baseCellFinset : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :=
  Set.Finite.toFinset (s := baseCellPlaquettes p) <| by
    have hbox : (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (0 : ℤ) p).Finite :=
      Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    refine ((hbox.prod (Set.finite_univ (α := Set.powersetCard (Fin 3) 2))).image
      fun x ↦ (⟨x.1, x.2⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2)).subset fun σ hσ ↦ ?_
    refine ⟨(σ.site, σ.dirs), ⟨fun ν _ ↦ show σ.site ν ∈ Set.Icc (0 : ℤ) p from ?_,
      Set.mem_univ _⟩, rfl⟩
    obtain ⟨hin, hout⟩ := hσ ν
    by_cases hν : ν ∈ (σ.dirs : Finset (Fin 3))
    · have := hin hν
      exact ⟨by omega, by omega⟩
    · have := hout hν
      exact ⟨by omega, by omega⟩

theorem mem_baseCellFinset {σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2} :
    σ ∈ baseCellFinset p ↔ σ ∈ baseCellPlaquettes p :=
  Set.Finite.mem_toFinset _

theorem tsum_indicator_baseCellPlaquettes (f : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) :
    ∑' σ, (baseCellPlaquettes p).indicator f σ = ∑ σ ∈ baseCellFinset p, f σ := by
  rw [tsum_eq_sum (s := baseCellFinset p) fun σ hσ ↦
    Set.indicator_of_notMem (fun h ↦ hσ ((mem_baseCellFinset p).2 h)) f]
  exact Finset.sum_congr rfl fun σ hσ ↦ Set.indicator_of_mem ((mem_baseCellFinset p).1 hσ) f

/-- **The split of the collar Gaussians of the alternating chain next to the link walls**
(`2 x_μ` the height of a cylinder plaquette, `p` the link level of the standard collars):
`ε/2` on the collar plaquettes just below the link plane (top at height `p - 1`), `1/2 - ε/2` on
those just above it (bottom at height `p + 1`), `1/4` on all others. It is symmetric under the
reflections in the site planes (`θ = 1/4` there) and exchanged with `1/2 - θ` by the reflections
in the link planes. -/
noncomputable def halfTheta (ε : ℝ)
    (c : CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) (1 + 1)) : ℝ :=
  if 2 * c.site.1 + (if μ ∈ (c.dirs : Finset (Fin 3)) then 2 else 0) = (p : ℤ) - 1 then ε / 2
  else if 2 * c.site.1 = (p : ℤ) + 1 then 1 / 2 - ε / 2 else 1 / 4

theorem halfTheta_bounds {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (c : CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) (1 + 1)) :
    ε / 2 ≤ halfTheta p K μ ε c ∧ ε / 2 ≤ 1 / 2 - halfTheta p K μ ε c := by
  unfold halfTheta
  split_ifs <;> constructor <;> linarith

/-- **The cylinder plaquettes of the base cell in the cell `κ` lie in the window of the slab
`κ μ`** of the alternating chain: the cell `κ` is the slab `κ μ` between the walls
`x_μ = κ_μ p / 2` and `(κ_μ + 1) p / 2`, and the base-cell plaquettes avoid the walls. -/
theorem halfCellCyl_mem_slabWindowCells [∀ ν, NeZero (K ν * p)] {L : ℕ}
    (κ : ∀ ν, Fin (2 * K ν)) (l : Fin (L + 2)) (hl : (κ μ : ℕ) = l)
    {σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2} (hσ : σ ∈ baseCellPlaquettes p) :
    cellTranslate (-axisChain (fun ν ↦ K ν * p) μ p l.castSucc) (halfCellCyl p K μ κ σ) ∈
      slabWindowCells (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
        (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1
        (axisChainOffset p (axisChainClass l.castSucc))
        (axisHeight (fun ν ↦ K ν * p) μ (axisChain (fun ν ↦ K ν * p) μ p l.succ -
          axisChain (fun ν ↦ K ν * p) μ p l.castSucc) +
          axisChainOffset p (axisChainClass l.succ)) 2 := by
  classical
  rw [slabWindowCells, mem_windowCells]
  obtain ⟨hin, hout⟩ := hσ μ
  set D : Finset (Fin 3) := (σ.dirs : Finset (Fin 3))
  set c := cellTranslate (-axisChain (fun ν ↦ K ν * p) μ p l.castSucc) (halfCellCyl p K μ κ σ)
  have hsum : (∑ i ∈ D with (halfWall p K κ).sign i = -1, (Pi.single i (1 : ℤ) : Fin 3 → ℤ)) μ =
      if μ ∈ D ∧ (halfWall p K κ).sign μ = -1 then 1 else 0 := by
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp [Finset.mem_filter]
  have hsign : (halfWall p K κ).sign μ = if Even (κ μ : ℕ) then 1 else -1 := rfl
  have hsite : c.site.1 = halfWallInt p K κ σ.site μ -
      (if μ ∈ D ∧ (halfWall p K κ).sign μ = -1 then 1 else 0) - (((l : ℕ) / 2 * p : ℕ) : ℤ) := by
    simp only [c, cellTranslate_site, halfCellCyl, Prod.fst_add, Prod.fst_neg, axisChain,
      axisCylinderHom_apply, Pi.sub_apply, Pi.single_eq_same, Fin.val_castSucc]
    rw [← hsum]
    rfl
  have hmin := heightMin_axis (fun ν ↦ K ν * p) μ c
  have hmax : c.heightMax (axisHeight (fun ν ↦ K ν * p) μ)
      (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1)) =
        2 * c.site.1 + if μ ∈ D then 2 else 0 := heightMax_axis (fun ν ↦ K ν * p) μ c
  have hlev : axisHeight (fun ν ↦ K ν * p) μ (axisChain (fun ν ↦ K ν * p) μ p l.succ -
      axisChain (fun ν ↦ K ν * p) μ p l.castSucc) =
        2 * ((((l : ℕ) + 1) / 2 * p : ℕ) : ℤ) - 2 * (((l : ℕ) / 2 * p : ℕ) : ℤ) := by
    rw [map_sub, axisHeight_axisChain, axisHeight_axisChain]
    simp
  have hoff : ∀ j : Fin (L + 2 + 1), axisChainOffset p (axisChainClass j) =
      (((j : ℕ) % 2 : ℕ) : ℤ) * p := fun j ↦ rfl
  have hne : ((1 : ℤˣ) = -1) ↔ False := by decide
  simp only [heightWindow, Set.mem_ofPred_eq]
  rw [hmin, hmax, hlev, hoff, hoff, hsite]
  simp only [Fin.val_castSucc, Fin.val_succ, halfWallInt, hsign, ← hl]
  rcases Nat.even_or_odd (κ μ : ℕ) with ⟨i, hi⟩ | ⟨i, hi⟩
  · have he : Even (κ μ : ℕ) := ⟨i, hi⟩
    have h1 : (κ μ : ℕ) / 2 = i := by omega
    have h2 : ((κ μ : ℕ) + 1) / 2 = i := by omega
    have h3 : (κ μ : ℕ) % 2 = 0 := by omega
    have h4 : ((κ μ : ℕ) + 1) % 2 = 1 := by omega
    simp only [he, ↓reduceIte, h1, h2, h3, h4, hne, and_false]
    by_cases hd : μ ∈ D
    · obtain ⟨h5, h6⟩ := hin hd
      simp only [hd, ↓reduceIte]
      push_cast
      constructor <;> nlinarith
    · obtain ⟨h5, h6⟩ := hout hd
      simp only [hd, ↓reduceIte]
      push_cast
      constructor <;> nlinarith
  · have he : ¬Even (κ μ : ℕ) := Nat.not_even_iff_odd.2 ⟨i, hi⟩
    have h1 : (κ μ : ℕ) / 2 = i := by omega
    have h2 : ((κ μ : ℕ) + 1) / 2 = i + 1 := by omega
    have h3 : (κ μ : ℕ) % 2 = 1 := by omega
    have h4 : ((κ μ : ℕ) + 1) % 2 = 0 := by omega
    simp only [he, ↓reduceIte, h1, h2, h3, h4, and_true]
    by_cases hd : μ ∈ D
    · obtain ⟨h5, h6⟩ := hin hd
      simp only [hd, ↓reduceIte]
      push_cast
      constructor <;> nlinarith
    · obtain ⟨h5, h6⟩ := hout hd
      simp only [hd, ↓reduceIte]
      push_cast
      constructor <;> nlinarith

end HalfTorus

/-! ### The factorization over the slabs and the bridge -/

section Copies

variable (p : ℕ) (K : Fin 3 → ℕ) [∀ ν, NeZero (K ν * p)] (μ : Fin 3) {L : ℕ} (r : ℝ)

/-- The variables of the slab `l` of the alternating chain of the torus `∏ ν, ℤ/(K ν p)` along
`μ`. -/
abbrev HalfSlabVar (l : Fin (L + 2)) : Type :=
  ChainSlabVar (axisCylinderHom (fun ν ↦ K ν * p) μ) (axisChainOffset p)
    (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 (axisChain (fun ν ↦ K ν * p) μ p)
    axisChainClass l

/-- **The field of the copy in the cell `κ` read from the variables of its slab**: on the base-cell
plaquette `σ`, the field strength of the slab variables on the cylinder plaquette of `σ`, with the
orientation of the wall map. -/
noncomputable def halfCellField (l : Fin (L + 2)) (κ : ∀ ν, Fin (2 * K ν))
    (D : HalfSlabVar p K μ l) : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ := fun σ ↦
  orientation (R := ℝ) (halfWall p K κ).dirs (halfWall p K κ).sign (σ.dirs : Finset (Fin 3)) *
    slabField (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
      (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r D
      (cellTranslate (-axisChain (fun ν ↦ K ν * p) μ p l.castSucc) (halfCellCyl p K μ κ σ))

/-- **The insertion of the slab `l`**: the product of the copies of the observables of the cells
`κ` with `κ μ = l`, read from the variables of the slab. -/
noncomputable def halfSlabInsertion
    (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (l : Fin (L + 2))
    (D : HalfSlabVar p K μ l) : ℝ :=
  ∏ κ ∈ Finset.univ.filter (fun κ : ∀ ν, Fin (2 * K ν) ↦ (κ μ : ℕ) = l),
    O κ (halfCellField p K μ r l κ D)

/-- **The copies of base-cell observables factor over the slabs of the alternating chain**:
`∏_κ O_κ^{(κ)}(F(x)) = ∏_l Y_l(D_l)`, `D_l` the slab `l` read on the torus. -/
theorem prod_halfCellCopy_torusField (hL : 2 * K μ = L + 2)
    (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ κ, IsHalfCellObservable p (O κ))
    (x : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 1 → ℝ) ×
      (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) (1 + 1) → ℤ)) :
    ∏ κ, halfCellCopy p K κ (O κ) (torusField r (fun i ↦
        ((axisProj (fun ν ↦ K ν * p) μ).comp (axisCylinderHom (fun ν ↦ K ν * p) μ))
          (Pi.single i 1)) x) =
      ∏ l : Fin (L + 2), halfSlabInsertion p K μ r O l
        (chainSlab (axisCylinderHom (fun ν ↦ K ν * p) μ) (axisProj (fun ν ↦ K ν * p) μ)
          (axisChain (fun ν ↦ K ν * p) μ p) (fun j ↦ axisChainOffset p (axisChainClass j))
          (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 l x) := by
  classical
  have hK : ∀ κ : ∀ ν, Fin (2 * K ν), (κ μ : ℕ) < L + 2 := fun κ ↦ hL ▸ (κ μ).2
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun κ : ∀ ν, Fin (2 * K ν) ↦ (⟨κ μ, hK κ⟩ : Fin (L + 2)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  unfold halfSlabInsertion
  rw [show (Finset.univ.filter fun κ : ∀ ν, Fin (2 * K ν) ↦ (⟨κ μ, hK κ⟩ : Fin (L + 2)) = l) =
    Finset.univ.filter fun κ : ∀ ν, Fin (2 * K ν) ↦ (κ μ : ℕ) = l from by
      ext κ
      simp [Fin.ext_iff]]
  refine Finset.prod_congr rfl fun κ hκ ↦ ?_
  have hl : (κ μ : ℕ) = l := (Finset.mem_filter.1 hκ).2
  refine (hO κ).eq_of_eqOn _ _ fun σ hσ ↦ ?_
  rw [RandomField.periodicExtension_apply, pullback_apply]
  simp only [halfCellField]
  congr 1
  rw [slabField_readSlab (π := axisProj (fun ν ↦ K ν * p) μ)
      (e := fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
      (e' := fun i ↦ ((axisProj (fun ν ↦ K ν * p) μ).comp
      (axisCylinderHom (fun ν ↦ K ν * p) μ)) (Pi.single i 1)) (fun _ ↦ rfl) _ x
      (halfCellCyl_mem_slabWindowCells p K μ κ l hl hσ),
    cellTranslate_cellTranslate, neg_add_cancel, cellTranslate_zero, cellProj_halfCellCyl]

/-- The product of the copies of base-cell observables is measurable. -/
theorem measurable_prod_halfCellCopy
    (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ κ, IsHalfCellObservable p (O κ)) :
    Measurable fun F : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ ↦
      ∏ κ, halfCellCopy p K κ (O κ) F := by
  refine Finset.measurable_prod _ fun κ _ ↦ ?_
  unfold halfCellCopy
  refine (hO κ).measurable.comp (Measurable.of_eval fun σ ↦ ?_)
  exact ((continuous_apply _).comp (LinearMap.continuous_of_finiteDimensional
    (pullback (R := ℝ) (halfWall p K κ).toFun (halfWall p K κ).dirs (halfWall p K κ).sign
      (fun μ ↦ (Pi.single μ 1 : ∀ i, ZMod (K i * p))) 2))).measurable

/-- The insertions of the slabs are measurable. -/
theorem measurable_halfSlabInsertion
    (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ κ, IsHalfCellObservable p (O κ)) (l : Fin (L + 2)) :
    Measurable (halfSlabInsertion p K μ r O l) := by
  refine Finset.measurable_prod _ fun κ _ ↦
    (hO κ).measurable.comp (Measurable.of_eval fun σ ↦ ?_)
  simp only [halfCellField]
  exact measurable_from_prod_countable_left fun z ↦
    (continuous_const.mul (continuous_slabField (r := r) z _)).measurable

/-- **The cylinder plaquettes read by the copies of the slab `l`**, in the coordinates of the
slab. -/
noncomputable def halfSlabCells (l : Fin (L + 2)) :
    Finset (CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) 2) :=
  ((Finset.univ.filter fun κ : ∀ ν, Fin (2 * K ν) ↦ (κ μ : ℕ) = l) ×ˢ baseCellFinset p).image
    fun x ↦ cellTranslate (-axisChain (fun ν ↦ K ν * p) μ p l.castSucc) (halfCellCyl p K μ x.1 x.2)

omit [∀ ν, NeZero (K ν * p)] in
/-- **The heights of the plaquettes read by the slab `l`**: in the coordinates of the slab, the
height `2 x_μ` lies between the lower level `o_l = (l mod 2) p` and `o_l + p`, with room for the
step along `μ`, strictly above `o_l` for plaquettes across `μ`. -/
theorem halfSlabCells_site {l : Fin (L + 2)}
    {c : CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) 2}
    (hc : c ∈ halfSlabCells p K μ l) :
    ((((l : ℕ) % 2 * p : ℕ)) : ℤ) ≤ 2 * c.site.1 ∧
      2 * c.site.1 < (((l : ℕ) % 2 * p : ℕ) : ℤ) + p ∧
      (μ ∈ (c.dirs : Finset (Fin 3)) → 2 * c.site.1 + 2 ≤ (((l : ℕ) % 2 * p : ℕ) : ℤ) + p) ∧
      (μ ∉ (c.dirs : Finset (Fin 3)) → ((((l : ℕ) % 2 * p : ℕ)) : ℤ) < 2 * c.site.1) := by
  obtain ⟨⟨κ, σ⟩, hx, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hκ, hσ⟩ := Finset.mem_product.1 hx
  have hl : (κ μ : ℕ) = l := (Finset.mem_filter.1 hκ).2
  dsimp only
  have hsite : (cellTranslate (-axisChain (fun ν ↦ K ν * p) μ p l.castSucc)
      (halfCellCyl p K μ κ σ)).site.1 = halfCellSite p K κ σ μ - (((l : ℕ) / 2 * p : ℕ) : ℤ) := by
    simp only [cellTranslate_site, halfCellCyl_site, axisChain, axisCylinderHom_apply,
      Prod.fst_add, Prod.fst_neg, Pi.single_eq_same, Fin.val_castSucc]
    ring
  have hdm : (((l : ℕ) % 2 * p : ℕ) : ℤ) + 2 * (((l : ℕ) / 2 * p : ℕ) : ℤ) =
      (((κ μ : ℕ) * p : ℕ) : ℤ) := by
    rw [hl]
    exact_mod_cast (show (l : ℕ) % 2 * p + 2 * ((l : ℕ) / 2 * p) = (l : ℕ) * p by
      rw [← mul_assoc, ← add_mul, Nat.mod_add_div])
  have hdm' : ((((κ μ : ℕ) + 1) * p : ℕ) : ℤ) = (((κ μ : ℕ) * p : ℕ) : ℤ) + p := by
    push_cast
    ring
  obtain ⟨b1, b2, b3, b4⟩ := halfCellSite_mem p K κ ((mem_baseCellFinset p).1 hσ) μ
  rw [cellTranslate_dirs, halfCellCyl_dirs, hsite]
  exact ⟨by linarith, by linarith, fun h ↦ by linarith [b3 h], fun h ↦ by linarith [b4 h]⟩

/-- **The insertion of a slab grows on the plaquettes its copies read**: if the observables grow
like `C_κ e^{(1/2 - ε) ∑_{base} F²}`, then
`|Y_l(D)| ≤ ∏_κ max(C_κ, 1) · e^{(1/2 - ε) ∑_{c ∈ halfSlabCells l} F(c)²}`; the copies of
different cells read different plaquettes (`halfCellCyl_inj`). -/
theorem abs_halfSlabInsertion_le {ε : ℝ}
    (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    {C : (∀ ν, Fin (2 * K ν)) → ℝ} (hC0 : ∀ κ, 0 ≤ C κ)
    (hC : ∀ κ F, |O κ F| ≤ C κ * Real.exp ((1 / 2 - ε) *
      ∑' σ, (baseCellPlaquettes p).indicator (F · ^ 2) σ))
    (l : Fin (L + 2)) (D : HalfSlabVar p K μ l) :
    |halfSlabInsertion p K μ r O l D| ≤ (∏ κ, max (C κ) 1) *
      Real.exp ((1 / 2 - ε) * ∑ c ∈ halfSlabCells p K μ l,
        slabField (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
          (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r D c ^ 2) := by
  classical
  have hsq : ∀ κ σ, halfCellField p K μ r l κ D σ ^ 2 =
      slabField (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
        (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r D
        (cellTranslate (-axisChain (fun ν ↦ K ν * p) μ p l.castSucc)
          (halfCellCyl p K μ κ σ)) ^ 2 := fun κ σ ↦ by
    simp only [halfCellField]
    rw [mul_pow, sq (orientation (R := ℝ) _ _ _), orientation_mul_orientation, one_mul]
  have hsum : ∑ κ ∈ Finset.univ.filter (fun κ : ∀ ν, Fin (2 * K ν) ↦ (κ μ : ℕ) = l),
      ∑' σ, (baseCellPlaquettes p).indicator (fun σ ↦ halfCellField p K μ r l κ D σ ^ 2) σ =
      ∑ c ∈ halfSlabCells p K μ l,
        slabField (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
          (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r D c ^ 2 := by
    rw [halfSlabCells, Finset.sum_image, Finset.sum_product]
    · refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [tsum_indicator_baseCellPlaquettes]
      exact Finset.sum_congr rfl fun σ _ ↦ hsq κ σ
    · intro x hx y hy hxy
      have h := congrArg (cellTranslate (axisChain (fun ν ↦ K ν * p) μ p l.castSucc)) hxy
      simp only [cellTranslate_cellTranslate_neg] at h
      obtain ⟨h1, h2⟩ := halfCellCyl_inj p K μ
        ((mem_baseCellFinset p).1 (Finset.mem_product.1 (Finset.mem_coe.1 hx)).2)
        ((mem_baseCellFinset p).1 (Finset.mem_product.1 (Finset.mem_coe.1 hy)).2) h
      exact Prod.ext h1 h2
  have hS : |halfSlabInsertion p K μ r O l D| ≤
      ∏ κ ∈ Finset.univ.filter (fun κ : ∀ ν, Fin (2 * K ν) ↦ (κ μ : ℕ) = l),
        C κ * Real.exp ((1 / 2 - ε) * ∑' σ,
          (baseCellPlaquettes p).indicator (fun σ ↦ halfCellField p K μ r l κ D σ ^ 2) σ) := by
    rw [halfSlabInsertion, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun κ _ ↦ abs_nonneg _) fun κ _ ↦ hC κ _
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, hsum] at hS
  refine hS.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (Finset.prod_le_prod₀ (fun κ _ ↦ hC0 κ) fun κ _ ↦ le_max_left _ _).trans
    (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun κ _ ↦ (hC0 κ).trans (le_max_left _ _)) fun κ _ _ ↦ le_max_right _ _)

theorem axisChainOffset_axisChainClass (j : Fin (L + 2 + 1)) :
    axisChainOffset p (axisChainClass j) = (((j : ℕ) % 2 * p : ℕ) : ℤ) := by
  rw [Nat.cast_mul]
  rfl

/-- **The split is large enough on the lower collar of a slab**: the plaquettes of the lower
collar read by the copies sit just above a link plane (height `p + 1`), where `θ = 1/2 - ε/2`. -/
theorem halfTheta_lower {ε : ℝ} (hε2 : ε ≤ 1 / 2) {l : Fin (L + 2)}
    {c : CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) (1 + 1)}
    (hc : c ∈ collarCells (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
      (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1
      (axisChainOffset p (axisChainClass l.castSucc)) (1 + 1)) :
    ε / 2 + (if c ∈ halfSlabCells p K μ l then 1 / 2 - ε else 0) ≤ halfTheta p K μ ε c := by
  have hb := halfTheta_bounds p K μ hε2 c
  split_ifs with hA
  · obtain ⟨b1, b2, b3, b4⟩ := halfSlabCells_site p K μ hA
    rw [mem_collarCells, collar, heightWindow, Set.mem_ofPred_eq, heightMin_axis,
      heightMax_axis, axisChainOffset_axisChainClass, Fin.val_castSucc] at hc
    have ho : (((l : ℕ) % 2 * p : ℕ) : ℤ) = 0 ∨ (((l : ℕ) % 2 * p : ℕ) : ℤ) = p := by
      rcases Nat.mod_two_eq_zero_or_one (l : ℕ) with h | h <;> simp [h]
    have hd : μ ∉ (c.dirs : Finset (Fin 3)) := fun hd ↦ by
      have := b3 hd
      simp only [hd, ↓reduceIte] at hc
      omega
    have ht : 2 * c.site.1 = (p : ℤ) + 1 := by
      have := b4 hd
      simp only [hd, ↓reduceIte] at hc
      omega
    unfold halfTheta
    rw [ite_eq_right hd, add_zero, ite_eq_right (show ¬(2 * c.site.1 = (p : ℤ) - 1) by omega),
      ite_eq_left ht]
    linarith
  · linarith [hb.1]

/-- **The split is small enough on the upper collar of a slab**: the plaquettes of the upper
collar read by the copies sit just below a link plane (height `p - 1`), where `θ = ε/2`. -/
theorem halfTheta_upper (hL : 2 * K μ = L + 2) {ε : ℝ} (hε2 : ε ≤ 1 / 2) {l : Fin (L + 2)}
    {c : CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) (1 + 1)}
    (hc : c ∈ collarCells (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
      (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1
      (axisChainOffset p (axisChainClass (finRotate (L + 2) l).castSucc)) (1 + 1)) :
    ε / 2 + (if cellTranslate (axisChain (fun ν ↦ K ν * p) μ p l.succ -
        axisChain (fun ν ↦ K ν * p) μ p l.castSucc) c ∈ halfSlabCells p K μ l
      then 1 / 2 - ε else 0) ≤ 1 / 2 - halfTheta p K μ ε c := by
  have hb := halfTheta_bounds p K μ hε2 c
  split_ifs with hA
  · obtain ⟨b1, b2, b3, b4⟩ := halfSlabCells_site p K μ hA
    rw [← apply_succ_eq_apply_castSucc_finRotate
      (axisChainClass_last_of_even (L := L) ⟨K μ, by omega⟩) l] at hc
    rw [mem_collarCells, collar, heightWindow, Set.mem_ofPred_eq, heightMin_axis,
      heightMax_axis, axisChainOffset_axisChainClass, Fin.val_succ] at hc
    simp only [cellTranslate_site, cellTranslate_dirs, Prod.fst_add, Prod.fst_sub, axisChain,
      axisCylinderHom_apply, Pi.single_eq_same, Fin.val_succ, Fin.val_castSucc] at b1 b2 b3 b4
    have hdm : (((l : ℕ) % 2 * p : ℕ) : ℤ) + 2 * (((l : ℕ) / 2 * p : ℕ) : ℤ) + p =
        ((((l : ℕ) + 1) % 2 * p : ℕ) : ℤ) + 2 * ((((l : ℕ) + 1) / 2 * p : ℕ) : ℤ) := by
      exact_mod_cast (show (l : ℕ) % 2 * p + 2 * ((l : ℕ) / 2 * p) + p =
          ((l : ℕ) + 1) % 2 * p + 2 * (((l : ℕ) + 1) / 2 * p) by
        rw [← mul_assoc, ← add_mul, Nat.mod_add_div, ← mul_assoc, ← add_mul, Nat.mod_add_div,
          add_mul, one_mul])
    have ho : ((((l : ℕ) % 2 * p : ℕ) : ℤ) = 0 ∧ ((((l : ℕ) + 1) % 2 * p : ℕ) : ℤ) = p) ∨
        ((((l : ℕ) % 2 * p : ℕ) : ℤ) = p ∧ ((((l : ℕ) + 1) % 2 * p : ℕ) : ℤ) = 0) := by
      rcases Nat.mod_two_eq_zero_or_one (l : ℕ) with h | h
      · have h' : ((l : ℕ) + 1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : ((l : ℕ) + 1) % 2 = 0 := by omega
        simp [h, h']
    have hd : μ ∉ (c.dirs : Finset (Fin 3)) := fun hd ↦ by
      have := b3 hd
      simp only [hd, ↓reduceIte] at hc
      omega
    have ht : 2 * c.site.1 + (if μ ∈ (c.dirs : Finset (Fin 3)) then 2 else 0) = (p : ℤ) - 1 := by
      have := b4 hd
      simp only [hd, ↓reduceIte] at hc ⊢
      omega
    unfold halfTheta
    rw [ite_eq_left ht]
    linarith
  · linarith [hb.2]

/-- **The insertions of the slabs are dominated by a slab Gaussian** with the split `halfTheta ε`:
`|Y_l| w_θ ≤ ∏_κ max(C_κ, 1) · e^{-(ε/2) F²}` on every slab, the hypothesis of the trace formula
of the chamber functional (`integral_photonFermionWeight_eq_tsum_inner`). -/
theorem abs_halfSlabInsertion_mul_slabWeight_le (hL : 2 * K μ = L + 2) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    {C : (∀ ν, Fin (2 * K ν)) → ℝ} (hC0 : ∀ κ, 0 ≤ C κ)
    (hC : ∀ κ F, |O κ F| ≤ C κ * Real.exp ((1 / 2 - ε) *
      ∑' σ, (baseCellPlaquettes p).indicator (F · ^ 2) σ))
    (l : Fin (L + 2)) (D : HalfSlabVar p K μ l) :
    |halfSlabInsertion p K μ r O l D| *
        slabWeight (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
          (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r (halfTheta p K μ ε)
          (axisChain (fun ν ↦ K ν * p) μ p l.succ - axisChain (fun ν ↦ K ν * p) μ p l.castSucc)
          (axisChainOffset p (axisChainClass (finRotate (L + 2) l).castSucc)) D ≤
      (∏ κ, max (C κ) 1) *
        slabGauss (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
          (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r (ε / 2)
          (axisChain (fun ν ↦ K ν * p) μ p l.succ - axisChain (fun ν ↦ K ν * p) μ p l.castSucc)
          (axisChainOffset p (axisChainClass (finRotate (L + 2) l).castSucc)) D := by
  have hq : axisChainClass (Fin.last (L + 2)) = axisChainClass (0 : Fin (L + 2 + 1)) :=
    axisChainClass_last_of_even ⟨K μ, by omega⟩
  have hH : axisChainOffset p (axisChainClass (finRotate (L + 2) l).castSucc) +
      axisHeight (fun ν ↦ K ν * p) μ (axisChain (fun ν ↦ K ν * p) μ p l.succ -
        axisChain (fun ν ↦ K ν * p) μ p l.castSucc) =
      axisHeight (fun ν ↦ K ν * p) μ (axisChain (fun ν ↦ K ν * p) μ p l.succ -
        axisChain (fun ν ↦ K ν * p) μ p l.castSucc) +
        axisChainOffset p (axisChainClass l.succ) := by
    have := chainHeight_add_eq (h := axisHeight (fun ν ↦ K ν * p) μ)
      (s := axisChain (fun ν ↦ K ν * p) μ p) (axisChainOffset p) hq l
    simp only [chainHeight] at this
    omega
  refine (mul_le_mul_of_nonneg_right (abs_halfSlabInsertion_le p K μ r O hC0 hC l D)
    (slabWeight_nonneg _ D)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun κ _ ↦ (hC0 κ).trans (le_max_left _ _))
  refine exp_mul_slabWeight_le_slabGauss (by norm_num)
    (sum_abs_axisHeight_single (fun ν ↦ K ν * p) μ) (by linarith) (by linarith) hH
    (fun c hc ↦ ?_) (fun c hc ↦ halfTheta_lower p K μ hε2 hc)
    (fun c hc ↦ halfTheta_upper p K μ hL hε2 hc) D
  obtain ⟨⟨κ, σ⟩, hx, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hκ, hσ⟩ := Finset.mem_product.1 hx
  exact halfCellCyl_mem_slabWindowCells p K μ κ l (Finset.mem_filter.1 hκ).2
    ((mem_baseCellFinset p).1 hσ)

end Copies

/-! ### The functional of the half-cell torus as a chain trace -/

section Bridge

variable (p : ℕ) (K : Fin 3 → ℕ) [∀ ν, NeZero (K ν * p)] (μ : Fin 3) {L : ℕ} (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((AxisCylinder (fun ν ↦ K ν * p) μ × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (axisHeight (fun ν ↦ K ν * p) μ) (Pi.single μ (1 : ℤ))
    (Fin 2 ⊕ Fin 2) k)]
  [∀ j : Fin (L + 2), Fintype (chainBlockSite (axisHeight (fun ν ↦ K ν * p) μ)
    (Pi.single μ (1 : ℤ)) (Fin 2 ⊕ Fin 2) (axisChainOffset p (axisChainClass j.castSucc))
    (chainHeight (h := axisHeight (fun ν ↦ K ν * p) μ) (axisChain (fun ν ↦ K ν * p) μ p) j +
      axisChainOffset p (axisChainClass j.succ)))]

omit [LinearOrder ((AxisCylinder (fun ν ↦ K ν * p) μ × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (axisHeight (fun ν ↦ K ν * p) μ) (Pi.single μ (1 : ℤ))
    (Fin 2 ⊕ Fin 2) k)] in
/-- The functional of the half-cell torus read through the axis cylinder along `μ`. -/
theorem halfTorusFunctional_eq_axis (G : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ) :
    halfTorusFunctional p K w ρ M r G =
      ∫ c, photonFermionWeight ((axisProj (fun ν ↦ K ν * p) μ).comp
          (axisCylinderHom (fun ν ↦ K ν * p) μ)) pauli w ρ M
          (cubicBackground (fun ν ↦ K ν * p) 1) c * G (fieldStrength _ r 1 c) := by
  rw [halfTorusFunctional]
  generalize hP : (axisProj (fun ν ↦ K ν * p) μ).comp (axisCylinderHom (fun ν ↦ K ν * p) μ) = P
  rw [axisProj_comp_axisCylinderHom] at hP
  subst hP
  rfl

/-- **The slab integrand of the alternating chain of the half-cell torus** ([LP1]
`eq:slab-kernel`): the chain slab integrand (`AbelianGauge.chainSlabIntegrand`) of the axis
cylinder along `μ` with the doubled Pauli spins `diag(σ, -σ)`, the antiperiodic background, the
collar split `θ` and the insertions `Y_l = ∏_{κ_μ = l} O_κ(halfCellField l κ ·)`
(`halfSlabInsertion`): `G_l(D) = (w_θ(D) Y_l(D)) • 𝔉_l(D)ᵀ`, read in the coordinates of the
slab `l` (the cylinder translated by `-s_l`). -/
noncomputable def halfChainIntegrand (hp : 3 ≤ p) (hL : 2 * K μ = L + 2)
    (θ : CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) (1 + 1) → ℝ)
    (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (l : Fin (L + 2)) :=
  chainSlabIntegrand (axisHeight (fun ν ↦ K ν * p) μ) (Pi.single μ (1 : ℤ))
    (axisCylinderHom (fun ν ↦ K ν * p) μ) (axisProj (fun ν ↦ K ν * p) μ)
    (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r (axisChainOffset p)
    (s := axisChain (fun ν ↦ K ν * p) μ p) (q := axisChainClass)
    (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν)) w ρ M (cubicBackground (fun ν ↦ K ν * p) 1)
    (axisChainClass_last_of_even ⟨K μ, by omega⟩)
    (chainGap_two (axisChainOffset p) le_rfl (axisChain_gap (fun ν ↦ K ν * p) μ hp)) θ
    (fun l D ↦ algebraMap ℂ _ (halfSlabInsertion p K μ r O l D : ℂ)) l

/-- **The functional of the half-cell torus is the integral of the trace of the slab integrands
of the alternating chain** ([LP1] `eq:slab-trace`, [VT] §3.1): for `p ≥ 3`, `2 K_μ = L + 2` slabs
and base-cell observables `O_κ`,
`Z_K[∏_κ O_κ^{(κ)}] = ∫ tr (G_{L+1}(D_{L+1}) ⋯ G₀(D₀)) dx` (`halfChainIntegrand`, any split `θ`),
`D_l` the slab `l` read on the torus variables `x = (A, z)` under `∏ λ_{(0, r]} ⊗ ∏ count`. -/
theorem halfTorusFunctional_eq_integral_trace (hp : 3 ≤ p) (hL : 2 * K μ = L + 2)
    (θ : CubicalCell (AxisCylinder (fun ν ↦ K ν * p) μ) (Fin 3) (1 + 1) → ℝ)
    (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ κ, IsHalfCellObservable p (O κ)) :
    ((halfTorusFunctional p K w ρ M r fun F ↦ ∏ κ, halfCellCopy p K κ (O κ) F : ℝ) : ℂ) =
      ∫ x, trace (List.ofFn fun l : Fin (L + 2) ↦ halfChainIntegrand p K μ r w ρ M hp hL θ O l.rev
          (readSlab (axisProj (fun ν ↦ K ν * p) μ)
            (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
            (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1
            (axisChain (fun ν ↦ K ν * p) μ p l.rev.castSucc)
            (axisChainOffset p (axisChainClass l.rev.castSucc))
            (axisHeight (fun ν ↦ K ν * p) μ (axisChain (fun ν ↦ K ν * p) μ p l.rev.succ -
              axisChain (fun ν ↦ K ν * p) μ p l.rev.castSucc) +
              axisChainOffset p (axisChainClass l.rev.succ)) x)).prod
        ∂((Measure.pi fun _ : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 1 ↦ boxReal r 0).prod
          (Measure.pi fun _ : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) (1 + 1) ↦
            (Measure.count : Measure ℤ))) := by
  classical
  let : LinearOrder (((∀ i, ZMod (K i * p)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hN : (fun ν ↦ K ν * p) μ = (L + 2) / 2 * p := by
    rw [show (L + 2) / 2 = K μ by omega]
  rw [halfTorusFunctional_eq_axis p K μ r w ρ M]
  exact integral_photonFermionWeight_eq_integral_trace
    (axisCylinderHom (fun ν ↦ K ν * p) μ) (axisProj (fun ν ↦ K ν * p) μ)
    (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r (axisChainOffset p) pauli w ρ M
    (cubicBackground (fun ν ↦ K ν * p) 1)
    (dotProduct_single_self_dvd_two μ) (axisHeight_axisCylinderHom_eq (fun ν ↦ K ν * p) μ) le_rfl
    (sum_abs_axisHeight_single (fun ν ↦ K ν * p) μ)
    (surjective_axisProj (fun ν ↦ K ν * p) μ)
    (fun x hx ↦ by
      obtain ⟨k, hk⟩ := exists_eq_zsmul_of_axisProj_eq_zero (fun ν ↦ K ν * p) μ x hx
      exact ⟨k, by rw [axisChain_last_sub_zero_of (fun ν ↦ K ν * p) μ hN, hk]⟩)
    (by
      rw [axisChain_last_sub_zero_of (fun ν ↦ K ν * p) μ hN]
      exact axisProj_axisCylinderHom_single_self (fun ν ↦ K ν * p) μ)
    (axisChainClass_last_of_even ⟨K μ, by omega⟩) (axisChain_gap (fun ν ↦ K ν * p) μ hp)
    isHermitian_pauli θ
    (halfSlabInsertion p K μ r O) (measurable_prod_halfCellCopy p K O hO)
    (prod_halfCellCopy_torusField p K μ r hL O hO)

/-- **Witness of a common growth exponent**: finitely many base-cell observables grow with one
exponent `1/2 - ε`, `0 < ε ≤ 1/2`, the smallest of theirs. -/
theorem exists_halfCellObservable_growth
    {O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ κ, IsHalfCellObservable p (O κ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ κ, ∃ C, 0 ≤ C ∧ ∀ F, |O κ F| ≤ C * Real.exp ((1 / 2 - ε) *
      ∑' σ, (baseCellPlaquettes p).indicator (F · ^ 2) σ) := by
  choose C ε hC0 hε hε2 hC using fun κ ↦ (hO κ).growth
  have hne : (Finset.univ : Finset (∀ ν, Fin (2 * K ν))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨fun ν ↦ ⟨0, by
      have := NeZero.ne (K ν * p)
      have : K ν ≠ 0 := fun h ↦ this (by rw [h, zero_mul])
      omega⟩⟩
  obtain ⟨κ₀, -, hκ₀⟩ := Finset.exists_min_image Finset.univ ε hne
  refine ⟨ε κ₀, hε κ₀, hε2 κ₀, fun κ ↦ ⟨C κ, hC0 κ, fun F ↦ (hC κ F).trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (by linarith [hκ₀ κ (Finset.mem_univ _)]) ?_)) (hC0 κ)
  exact tsum_nonneg fun σ ↦ Set.indicator_nonneg (fun σ _ ↦ sq_nonneg _) σ

/-- **The functional of the half-cell torus is the trace of the product of the slab operators of
the alternating chain** ([LP1] `eq:slab-trace`, [VT] §3.1, (FB)): for `r > 0`, `p ≥ 3`,
`2 K_μ = L + 2` slabs and base-cell observables `O_κ` of growth `C_κ e^{(1/2 - ε) ∑ F²}`
(`exists_halfCellObservable_growth`), with the split `halfTheta ε` of the collar Gaussians next
to the link walls, in every countable Hilbert basis `b` of the collar space,
`Z_K[∏_κ O_κ^{(κ)}] = ∑ᵢ ⟪b i, 𝔖[G_{L+1}] ⋯ 𝔖[G₀] b i⟫`, `𝔖[G_l]` the transfer operator of the
slab kernel of `halfChainIntegrand l` (`CubicalCochain.sigmaSlabKernel`). -/
theorem halfTorusFunctional_eq_tsum_inner (hr : 0 < r) (hp : 3 ≤ p) (hL : 2 * K μ = L + 2)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ κ, IsHalfCellObservable p (O κ))
    (hOε : ∀ κ, ∃ C, 0 ≤ C ∧ ∀ F, |O κ F| ≤ C * Real.exp ((1 / 2 - ε) *
      ∑' σ, (baseCellPlaquettes p).indicator (F · ^ 2) σ))
    [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (axisHeight (fun ν ↦ K ν * p) μ)
      (Pi.single μ (1 : ℤ)) (Fin 2 ⊕ Fin 2) (axisChainOffset p c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (axisHeight (fun ν ↦ K ν * p) μ)
      (Pi.single μ (1 : ℤ)) (Fin 2 ⊕ Fin 2) (axisChainOffset p c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure
      (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
      (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 1 (axisChainOffset p) (boxReal r 0)
      (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
          (axisHeight (fun ν ↦ K ν * p) μ) (Pi.single μ (1 : ℤ)) (Fin 2 ⊕ Fin 2)
          (axisChainOffset p c) ×ₗ Fin 2)))))) :
    ((halfTorusFunctional p K w ρ M r fun F ↦ ∏ κ, halfCellCopy p K κ (O κ) F : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
          (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 1 (boxReal r 0) Measure.count
          (axisChainOffset p (axisChainClass l.rev.castSucc))
          (axisHeight (fun ν ↦ K ν * p) μ (axisChain (fun ν ↦ K ν * p) μ p l.rev.succ -
            axisChain (fun ν ↦ K ν * p) μ p l.rev.castSucc) +
            axisChainOffset p (axisChainClass l.rev.succ)))
        (sigmaCollarMeasure (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
          (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 1 (axisChainOffset p)
          (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ axisCylinderHom (fun ν ↦ K ν * p) μ (Pi.single i 1))
          (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1
          (axisChain (fun ν ↦ K ν * p) μ p l.rev.succ -
            axisChain (fun ν ↦ K ν * p) μ p l.rev.castSucc)
          (axisChainClass l.rev.castSucc) (axisChainClass (finRotate (L + 2) l.rev).castSucc)
          (halfChainIntegrand p K μ r w ρ M hp hL (halfTheta p K μ ε) O l.rev))).prod
        (b i)⟫_ℂ := by
  classical
  let : LinearOrder (((∀ i, ZMod (K i * p)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  choose C hC0 hC using hOε
  have hN : (fun ν ↦ K ν * p) μ = (L + 2) / 2 * p := by
    rw [show (L + 2) / 2 = K μ by omega]
  rw [halfTorusFunctional_eq_axis p K μ r w ρ M]
  exact integral_photonFermionWeight_eq_tsum_inner
    (axisCylinderHom (fun ν ↦ K ν * p) μ) (axisProj (fun ν ↦ K ν * p) μ)
    (finite_axisHeight_preimage (fun ν ↦ K ν * p) μ) 1 r (axisChainOffset p) pauli w ρ M
    (cubicBackground (fun ν ↦ K ν * p) 1)
    hr (dotProduct_single_self_dvd_two μ) (axisHeight_axisCylinderHom_eq (fun ν ↦ K ν * p) μ) le_rfl
    (sum_abs_axisHeight_single (fun ν ↦ K ν * p) μ)
    (surjective_axisProj (fun ν ↦ K ν * p) μ)
    (fun x hx ↦ by
      obtain ⟨k, hk⟩ := exists_eq_zsmul_of_axisProj_eq_zero (fun ν ↦ K ν * p) μ x hx
      exact ⟨k, by rw [axisChain_last_sub_zero_of (fun ν ↦ K ν * p) μ hN, hk]⟩)
    (by
      rw [axisChain_last_sub_zero_of (fun ν ↦ K ν * p) μ hN]
      exact axisProj_axisCylinderHom_single_self (fun ν ↦ K ν * p) μ)
    (axisChainClass_last_of_even ⟨K μ, by omega⟩) (axisChain_gap (fun ν ↦ K ν * p) μ hp)
    isHermitian_pauli
    (halfTheta p K μ ε) (measurable_halfSlabInsertion p K μ r O hO) (half_pos hε)
    (Finset.prod_nonneg fun κ _ ↦ (hC0 κ).trans (le_max_left _ _))
    (abs_halfSlabInsertion_mul_slabWeight_le p K μ r hL hε hε2 O hC0 hC)
    (measurable_prod_halfCellCopy p K O hO) (prod_halfCellCopy_torusField p K μ r hL O hO) b

end Bridge

end AbelianGauge
