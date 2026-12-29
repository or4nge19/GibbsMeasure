/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisSlabInsertion
public import GibbsMeasure.Model.AbelianGauge.AxisLinkHolder
public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusDictionary

/-!
# The slab insertions of the open cells of `D(a, 2a, c)` between link planes of `x₁`

The proof of [QED3, eq:slab-chessboard-coordinate] (QED3.tex 31a47c5 L2074, proof L2080–2154)
groups the cell integrands into layers perpendicular to `x₁` and applies the fold Hölder
inequality (`eq:slab-fold-holder`). At the half-integer offsets `o₀ ∈ ½ + ℤ` of `x₁` (doubled
offset `O'₀` odd) the walls `x₁ = o₀ + h j` are link planes, and the fold is the one between link
planes (`AxisLinkHolder`). This file supplies the layer insertions of the open cells and that
fold Hölder inequality on `D(a, 2a, c)`, at the walls `x₁ = j t + ½` (`O'₀ = 1`, width
`h = t > 1`); the site walls `O'₀ = 0` are `AxisSlabInsertion`.

* **The cells between link planes read on the cylinder**
  (`mem_interiorCells_of_mem_boxCells_axisLink`, `mem_slabWindowCells_of_mem_boxCells_axisLink`,
  `planeHeight_sub_of_mem_boxSites_axisLink`, `mem_stdChamberBlock_of_mem_boxSites_axisLink`): a
  cell of doubled `x₁`-range `(h(v) + 1, h(v) + 2t + 1)`, read at `v`, lies in the window and
  the interior of the standard link slab `[1, 2t + 1]` (half-width `0`), and its fermion sites in
  the standard link block.
* `exists_slabLayer_diagTorus_axisLink`, `exists_slabLayers_diagTorus_axisLink`: the slab
  insertions of the layers of the open cells `Q_κ = realCell coordFrame O' 2h κ` (`O'₀ = 1`), with
  uniform constants, read on every torus of the cylinder with an injective placement, and their
  ordered product over the layers on `D(a, 2a, c)`.
* `exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli`: the fold Hölder inequality
  between link planes from `D(a, 2a, c)` to `C(a, 4a, c)` for Grassmann insertions in the Pauli
  frame (`norm_chamberFunctional_axisLinkTwist_pow_le_pauli` at the axis-gauged background of
  `D(a, 2a, c)`), with the seam gauge `G` of the last slab and its reading of the background.

These are steps of the proof of eq:slab-chessboard-coordinate at the half-integer offsets of
`x₁`; the source statement there is
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_odd` (AxisLinkChessboard).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L2015–2154.
-/

@[expose] public section

open Module CubicalCochain CubicalCell Set ExteriorAlgebra

namespace AbelianGauge

/-! ### The cells between link planes read on the cylinder along `e₁` -/

section AxisLinkCells

open AffineSignedPerm

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)

/-- **A cell of a box of doubled `x₁`-range `(h(v) + 1, h(v) + 2t + 1)`, read at `v`, lies in the
interior of the standard link slab** `[1, 2t + 1]` of half-width `0`: its heights are even, in
`[2, 2t]`. -/
theorem mem_interiorCells_of_mem_boxCells_axisLink
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    {t : ℤ} {v : PlaneCylinder S} {lo hi : Fin 3 → ℤ} (hlo : lo 0 = planeHeight hS v + 1)
    (hhi : hi 0 = planeHeight hS v + planeHeight hS (axisStep (S := S) t) + 1) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k} (hc : c ∈ boxCells coordFrame lo hi k) :
    (⟨planeCylinderHom S c.site - v, c.dirs⟩ : CubicalCell (PlaneCylinder S) (Fin 3) k) ∈
      interiorCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
        (planeHeight hS (axisStep (S := S) t) + 1) k := by
  rw [mem_interiorCells]
  have h₁ := (mem_boxCells_coordFrame_iff.1 hc) 0
  have hmin := heightMin_planeCylinderHom_axis hS c v
  have hmax := heightMax_planeCylinderHom_axis hS c v
  obtain ⟨u, hu⟩ := even_planeHeight_axis hS v
  rw [planeHeight_axisStep] at hhi ⊢
  simp only [slabWindow, collar, heightWindow, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq]
  split_ifs at h₁ hmax <;> omega

/-- **A cell of a box of doubled `x₁`-range `(h(v) + 1, h(v) + 2t + 1)`, read at `v`, lies in the
window of the standard link slab** (`mem_interiorCells_of_mem_boxCells_axisLink`). -/
theorem mem_slabWindowCells_of_mem_boxCells_axisLink
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    {t : ℤ} {v : PlaneCylinder S} {lo hi : Fin 3 → ℤ} (hlo : lo 0 = planeHeight hS v + 1)
    (hhi : hi 0 = planeHeight hS v + planeHeight hS (axisStep (S := S) t) + 1) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k} (hc : c ∈ boxCells coordFrame lo hi k) :
    (⟨planeCylinderHom S c.site - v, c.dirs⟩ : CubicalCell (PlaneCylinder S) (Fin 3) k) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
        (planeHeight hS (axisStep (S := S) t) + 1) k := by
  have h := (mem_interiorCells hfin).1
    (mem_interiorCells_of_mem_boxCells_axisLink hS hfin hlo hhi hc)
  rw [slabWindowCells, mem_windowCells]
  exact heightWindow_mono (by omega) (by omega) h.1

/-- **The fermion sites of an open cell of doubled `x₁`-range `(h(v) + 1, h(v) + 2t + 1)`, read
at `v`, have heights in `(1, 2t + 1)`.** -/
theorem planeHeight_sub_of_mem_boxSites_axisLink {s : Type*} {t : ℤ} {v : PlaneCylinder S}
    {A : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ} (hA : A 0 + W * κ 0 = planeHeight hS v + 1)
    (hW : W = planeHeight hS (axisStep (S := S) t))
    {x : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s}
    (hx : x ∈ boxSites (realCell coordFrame A W κ)) :
    1 < planeHeight hS (planeCylinderHom S x.1.1 - v) ∧
      planeHeight hS (planeCylinderHom S x.1.1 - v) <
        planeHeight hS (axisStep (S := S) t) + 1 := by
  have hc : intVec x.1.1 ∈ realCell coordFrame A W κ := hx fun i ↦ by simp
  have h0 := hc 0
  rw [realDot_coordFrame] at h0
  simp only [intVec] at h0
  have h₁ : A 0 + W * κ 0 < 2 * x.1.1 0 := by exact_mod_cast h0.1
  have h₂ : 2 * x.1.1 0 < A 0 + W * (κ 0 + 1) := by exact_mod_cast h0.2
  rw [mul_add, mul_one, ← add_assoc, hA, hW] at h₂
  rw [hA] at h₁
  have e : planeHeight hS (planeCylinderHom S x.1.1 - v) = 2 * x.1.1 0 - planeHeight hS v := by
    rw [map_sub, planeHeight_axis_mk]
  rw [e]
  constructor <;> omega

/-- **The fermion sites of an open cell of doubled `x₁`-range `(h(v) + 1, h(v) + 2t + 1)`, read
at `v`, lie in the standard link block** `2 < 2 h ± 1 < 4t + 2` (`h` even in `[2, 2t]`). -/
theorem mem_stdChamberBlock_of_mem_boxSites_axisLink {s : Type*} {t : ℤ} {v : PlaneCylinder S}
    {A : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ} (hA : A 0 + W * κ 0 = planeHeight hS v + 1)
    (hW : W = planeHeight hS (axisStep (S := S) t))
    {x : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s}
    (hx : x ∈ boxSites (realCell coordFrame A W κ)) :
    (planeCylinderHom S x.1.1 - v, x.1.2) ∈
      stdChamberBlock (planeHeight hS) axisNormal 1 (planeHeight hS (axisStep (S := S) t) + 1) := by
  obtain ⟨h₁, h₂⟩ := planeHeight_sub_of_mem_boxSites_axisLink hS hA hW hx
  obtain ⟨u, hu⟩ := even_planeHeight_axis hS (planeCylinderHom S x.1.1 - v)
  obtain ⟨u', hu'⟩ := even_planeHeight_axis hS (axisStep (S := S) t)
  have hk := leadSign_inv_smul_eq_one_or axisNormal_dvd_two x.1.2
  simp only [stdChamberBlock, chamberKey, Set.mem_ofPred_eq]
  rcases hk with hk | hk <;> rw [hk] <;> omega

end AxisLinkCells

/-! ### The layers of open cells of `D(a, 2a, c)` between link planes -/

section DiagLinkLayer

open AffineSignedPerm

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hSec in
/-- **The slab insertion of a layer of open cells of `D(a, 2a, c)` between link planes**
(`exists_slabLayer_of_mem_admissible` at the open cells
`Q_κ = realCell coordFrame O' 2h κ` at the doubled offsets `O'` with `O'₀ = 1` (walls
`x₁ = j h + ½`; `O'₁, O'₂` any) of width `h = t = L + 1 > 1`, `a = (2N₀ + 2) h`,
`4a = (2N₁ + 2) h`, `c = (2N₂ + 2) h`, read on the cylinder of `D(a, 2a, c)` along `e₁` on the
standard link slab `[1, 2t + 1]`; a step of the proof of [QED3, eq:slab-chessboard-coordinate],
"group the cell integrands into layers perpendicular to the first normal" (QED3.tex 31a47c5 L2081),
at the half-integer offsets of `x₁`; the site walls are `exists_slabLayer_diagTorus_axis`): for a
layer `l`, injective cells `κ_j` with `κ_j 0 = l` and `F_j ∈ 𝒜(Q_{κ_j})`, there is a function `f`
of the variables of the standard link slab with values in the Grassmann algebra of the standard
link block with
* fermion fields at sites of heights in `(1, 2t + 1)`;
* measurable coefficients;
* `‖f(D)‖₁` times the slab weight of the split `θ = 1/4` at most `C` times a slab Gaussian;
* read at `l t e₁` on every torus `T : Type` of the cylinder (`q ∘ p = π`) on which the
  placement of the standard link block is injective, and placed there, equal to `∏_j ι_π F_j`
  (`quotRead`); in particular on `D(a, 2a, c)`. -/
theorem exists_slabLayer_diagTorus_axisLink
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1))]
    {r : ℝ} [Fact (0 < r)] (ht1 : 1 < t) {N : Fin 3 → ℕ} {L : ℕ} (ht : t = L + 1)
    (ha : (a : ℤ) = (2 * N 0 + 2) * t) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * t)
    (hc : (c : ℤ) = (2 * N 2 + 2) * t) {O' : Fin 3 → ℤ} (ho : O' 0 = 1)
    (l : Fin (2 * N 0 + 2)) {k' : ℕ} {κs : Fin k' → ∀ μ, Fin (2 * N μ + 2)}
    (hκs : Function.Injective κs) (hκl : ∀ j, κs j 0 = l)
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell coordFrame O'
      (2 * (L + 1)) fun μ ↦ ((κs j μ : ℕ) : ℤ))) :
    ∃ f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
        (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ),
      (∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) |
            1 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < 2 * t + 1}) ∧
      (∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
          Fin 2)).ExteriorAlgebra.repr (f D) K) ∧
      (∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (v' : PlaneCylinder S) (o'' : ℤ) D,
        weightedCoeffNorm (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2))
            (fun _ ↦ 1) (f D) *
          slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
            v' o'' D ≤
          C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v' o'' D) ∧
      (∀ {T : Type} [AddCommGroup T] [Fintype T] (q : PlaneCylinder S →+ T)
        (π : (Fin 3 → ℤ) →+ T), (∀ x, q (planeCylinderHom S x) = π x) →
        (Function.Injective fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
            (chamberProj q ((l : ℕ) • axisStep t) y.1.1, y.1.2)) →
        ∀ (A : CubicalCell T (Fin 3) 1 → ℝ) (z : cocycles ℤ (fun i ↦ π (Pi.single i 1)) (1 + 1)),
          ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
            chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
              (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj q ((l : ℕ) • axisStep t) y.1.1, y.1.2)))
            (f (readSlab q (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1)
              (A, (z : CubicalCell T (Fin 3) (1 + 1) → ℤ)))) =
            (List.ofFn fun j ↦ quotRead π r (F j)
              ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1)).prod) ∧
      ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Fin 3) 1 →
          ℝ)
        (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          (c : ℤ))) (Pi.single i 1)) (1 + 1)),
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
          chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦
            (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) y.1.1, y.1.2)))
          (f (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
            (planeHeight hS (axisStep (S := S) t) + 1)
            (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))
              (Fin 3) (1 + 1) → ℤ)))) =
          (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) (c : ℤ))) r (F j) ((A, z) : Configuration (fun i ↦
              (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
                (Pi.single i 1)) r 1)).prod := by
  have hSΓ := le_of_isSection hSec
  have hSec' := isSection_coordTorus_of_isSection_diagTorus hSec
  have hL0 : (0 : ℤ) ≤ (L : ℤ) + 1 := by positivity
  have hW : 2 * ((L : ℤ) + 1) = planeHeight hS (axisStep (S := S) t) := by
    rw [planeHeight_axisStep, ht]
  have hlo : ∀ j, O' 0 + 2 * ((L : ℤ) + 1) * ((κs j 0 : ℕ) : ℤ) =
      planeHeight hS ((l : ℕ) • axisStep (S := S) t) + 1 := fun j ↦ by
    rw [map_nsmul, planeHeight_axisStep, hκl j, ho, ht, nsmul_eq_mul]
    ring
  have hhi : ∀ j, O' 0 + 2 * ((L : ℤ) + 1) * (((κs j 0 : ℕ) : ℤ) + 1) =
      planeHeight hS ((l : ℕ) • axisStep (S := S) t) + planeHeight hS (axisStep (S := S) t) + 1 :=
    fun j ↦ by rw [← hW]; linear_combination hlo j
  have hd : planeHeight hS (planeCylinderHom S ![0, -(a : ℤ), 0]) = 0 := by
    rw [planeHeight_axis_mk]
    simp
  have hgd : planeCylinderHom S ![(a : ℤ), -a, 0] =
      (2 * N 0 + 2) • axisStep t + planeCylinderHom S ![0, -(a : ℤ), 0] := by
    rw [nsmul_axisStep, axisStep, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  have hcl := closing_diagTorus_axis (a : ℤ) (c : ℤ)
  rw [← diagTorus_natCast_two_mul a c] at hcl
  have hq := injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2) (planeProj hSΓ)
    ((l : ℕ) • axisStep t) (injOn_chamberProj_axisTwistChain hS hSΓ
      (fun v hv h0 ↦ (hSec v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩) ht1 (N 0) ha hd
      hgd hcl.1 (fun γ hγ ↦ by
        have h := hcl.2 γ hγ
        rw [axisNormal_dotProduct, axisNormal_dotProduct] at h
        simpa using h) 1 l)
  have hb : ∀ j, ∀ τ ∈ cellsIn (realCell coordFrame O' (2 * (L + 1))
      fun μ ↦ ((κs j μ : ℕ) : ℤ)) (1 + 1), ∀ μ, O' μ < 2 * τ.site μ ∧
        2 * τ.site μ < O' μ + 2 * ((L : ℤ) + 1) * (2 * N μ + 2) := fun j τ hτ μ ↦ by
    obtain ⟨h1, h2⟩ := lt_two_mul_site_of_mem_cellsIn_realCell hτ μ
    have hr0 : (0 : ℤ) ≤ ((κs j μ : ℕ) : ℤ) := Int.natCast_nonneg _
    have hr1 : ((κs j μ : ℕ) : ℤ) + 1 ≤ 2 * N μ + 2 := by
      have := (κs j μ).isLt
      omega
    exact ⟨by nlinarith [mul_nonneg hL0 hr0], by nlinarith [mul_le_mul_of_nonneg_left hr1 hL0]⟩
  have h4a : ((L : ℤ) + 1) * (2 * N 1 + 2) = 4 * a := by rw [ha', ← ht]; ring
  have hcc : ((L : ℤ) + 1) * (2 * N 2 + 2) = c := by rw [hc, ← ht]; ring
  refine (exists_slabLayer_of_mem_admissible (δ := 0) hF (fun j j' hjj' ↦ disjoint_realCell
      (by positivity) fun h ↦ hjj' (hκs (funext fun μ ↦ Fin.ext
        (by exact_mod_cast congrFun h μ)))) (planeCylinderHom S) ((l : ℕ) • axisStep t)
      coordFrame_separates (lo := fun j μ ↦ O' μ + 2 * ((L : ℤ) + 1) * ((κs j μ : ℕ) : ℤ))
      (hi := fun j μ ↦ O' μ + 2 * ((L : ℤ) + 1) * (((κs j μ : ℕ) : ℤ) + 1))
      (o := 1) (H := planeHeight hS (axisStep (S := S) t) + 1)
      (fun j ↦ cellsIn_realCell_subset_boxCells _ _ _ _ 1)
      (fun j ↦ cellsIn_realCell_subset_boxCells _ _ _ _ (1 + 1))
      (fun j b hb ↦ mem_slabWindowCells_of_mem_boxCells_axisLink hS hfin (hlo j) (hhi j) hb)
      (fun j σ hσ ↦ mem_slabWindowCells_of_mem_boxCells_axisLink hS hfin (hlo j) (hhi j) hσ)
      (fun j σ hσ ↦ mem_interiorCells_of_mem_boxCells_axisLink hS hfin (hlo j) (hhi j)
        (cellsIn_realCell_subset_boxCells _ _ _ _ _ hσ)) ?_
      (P := fun y ↦ y.1 ∈ stdChamberBlock (planeHeight hS) axisNormal 1
        (planeHeight hS (axisStep (S := S) t) + 1))
      (fun j x hx ↦ mem_stdChamberBlock_of_mem_boxSites_axisLink hS (hlo j) hW hx)).elim
    fun f hf ↦ ⟨f, fun D ↦ supportAlg_mono (A := {y : chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) | ∃ j, ∃ x ∈
        boxSites (s := Fin 2 ⊕ Fin 2) (realCell coordFrame O' (2 * (L + 1))
          fun μ ↦ ((κs j μ : ℕ) : ℤ)),
        y.1 = ((planeCylinderHom S x.1.1 - (l : ℕ) • axisStep t, x.1.2), x.2)})
      (fun y ⟨j, x, hx, hy⟩ ↦ by
        have h := planeHeight_sub_of_mem_boxSites_axisLink hS (hlo j) hW hx
        rw [planeHeight_axisStep] at h
        change 1 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < 2 * t + 1
        rw [hy]
        exact h) (hf.1 D), hf.2.1, hf.2.2.1, hf.2.2.2,
      hf.2.2.2 (planeProj hSΓ) _ (fun x ↦ planeProj_planeCylinderHom hSΓ x) hq⟩
  intro σ hσ σ' hσ' h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hσ
  obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hσ'
  obtain ⟨h1, h2⟩ := CubicalCell.mk.inj h
  have b := hb j σ hj
  have b' := hb j' σ' hj'
  refine CubicalCell.ext (eq_of_planeCylinderHom_eq_axis hSec' (sub_left_inj.1 h1) ?_ ?_) h2
  · change |σ.site 1 - σ'.site 1| < 4 * (a : ℤ)
    have := b 1
    have := b' 1
    rw [abs_lt]
    constructor <;> linarith
  · change |σ.site 2 - σ'.site 2| < (c : ℤ)
    have := b 2
    have := b' 2
    rw [abs_lt]
    constructor <;> linarith

include hSec in
/-- **The placement of the standard link block on `D(a, 2a, c)` at `l t e₁` is injective**
(`a = (2N₀ + 2) t`, `t > 1`; `injOn_chamberProj_axisTwistChain` at the block `[1, 2t + 1]`). -/
theorem injective_chamberProj_diagTorus_axisLink {t : ℤ} (ht1 : 1 < t) {N₀ : ℕ}
    (ha : (a : ℤ) = (2 * N₀ + 2) * t) (l : Fin (2 * N₀ + 2)) :
    Function.Injective fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
      (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) y.1.1, y.1.2) := by
  have hd : planeHeight hS (planeCylinderHom S ![0, -(a : ℤ), 0]) = 0 := by
    rw [planeHeight_axis_mk]
    simp
  have hgd : planeCylinderHom S ![(a : ℤ), -a, 0] =
      (2 * N₀ + 2) • axisStep t + planeCylinderHom S ![0, -(a : ℤ), 0] := by
    rw [nsmul_axisStep, axisStep, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  have hcl := closing_diagTorus_axis (a : ℤ) (c : ℤ)
  rw [← diagTorus_natCast_two_mul a c] at hcl
  exact injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2) (planeProj (le_of_isSection hSec))
    ((l : ℕ) • axisStep t) (injOn_chamberProj_axisTwistChain hS (le_of_isSection hSec)
      (fun v hv h0 ↦ (hSec v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩) ht1 N₀ ha hd
      hgd hcl.1 (fun γ hγ ↦ by
        have h := hcl.2 γ hγ
        rw [axisNormal_dotProduct, axisNormal_dotProduct] at h
        simpa using h) 1 l)

include hSec in
/-- **The placement of the standard link block on `C(a, 4a, c)` at `l t e₁` is injective**
(`a = (2N₀ + 2) t`, `t > 1`; `injOn_chamberProj_axisTwistChain` with the closing vector `a e₁`):
the injectivity hypothesis of the read-out of `exists_slabLayers_diagTorus_axisLink` on the
straightened torus. -/
theorem injective_chamberProj_coordTorus_axisLink {t : ℤ} (ht1 : 1 < t) {N₀ : ℕ}
    (ha : (a : ℤ) = (2 * N₀ + 2) * t) (l : Fin (2 * N₀ + 2)) :
    Function.Injective fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
      (chamberProj (planeProj (le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)))
        ((l : ℕ) • axisStep t) y.1.1, y.1.2) := by
  have hSec' := isSection_coordTorus_of_isSection_diagTorus hSec
  have hcl := closing_coordTorus_axis (a : ℤ) (c : ℤ)
  exact injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2) (planeProj (le_of_isSection hSec'))
    ((l : ℕ) • axisStep t) (injOn_chamberProj_axisTwistChain hS (le_of_isSection hSec')
      (fun v hv h0 ↦ (hSec' v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩) ht1 N₀ ha
      (d := 0) (map_zero _) (g := ![(a : ℤ), 0, 0]) (by
        rw [add_zero, nsmul_axisStep, axisStep]
        congr 1
        funext i
        fin_cases i <;> simp [ha]) hcl.1 (fun γ hγ ↦ by
        have h := hcl.2 γ hγ
        rw [axisNormal_dotProduct, axisNormal_dotProduct] at h
        simpa using h) 1 l)

include hSec in
/-- **The layer insertions of the open cells of `D(a, 2a, c)` between link planes** (the
insertions `F_l`, `hFm`, `hF` and `hΦ` of
`exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli` for `Z_D[∏_κ G_κ]`; a step of the
proof of [QED3, eq:slab-chessboard-coordinate] at walls `x₁ = j h + ½`, `h > 1`): for
`F_κ ∈ 𝒜(Q_κ)`, `Q_κ = realCell coordFrame O' 2h κ`, `O'₀ = 1`, there
are insertions `F_l` of the standard link slab with fermion fields at heights in `(1, 2t + 1)`
and measurable coefficients, each coefficient times the slab weight at most `C_F` times one slab
Gaussian `e^{-κ ∑ F²}`; read at `l t e₁` on every torus of the cylinder with an injective
placement of the standard link block, `F_l` is the product of `ι_π F_κ` over the layer `κ₀ = l`;
and for every sign `G` of the cylinder and every gauge `g` of `D(a, 2a, c)` equal to `G⁻¹` on the
placed last link block and to `1` on the placed other link blocks, the gauge transformation by
`g` of the even product `∏_κ ι_π F_κ` on `D(a, 2a, c)` is the ordered product over the layers `l`
of `F_l` read at `l t e₁` and placed there, gauged by `G` on the last layer
(`coe_gaugeAut_apply_of_extendByZero`). -/
theorem exists_slabLayers_diagTorus_axisLink
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1))]
    {r : ℝ} [Fact (0 < r)] (ht1 : 1 < t) {N : Fin 3 → ℕ} {L : ℕ} (ht : t = L + 1)
    (ha : (a : ℤ) = (2 * N 0 + 2) * t) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * t)
    (hc : (c : ℤ) = (2 * N 2 + 2) * t) {O' : Fin 3 → ℤ} (ho : O' 0 = 1)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell coordFrame O'
      (2 * (L + 1)) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ∃ Fl : Fin (2 * N 0 + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
        ℝ ℤ 1 1 (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ),
      (∀ l D, Fl l D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) |
          1 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < 2 * t + 1}) ∧
      (∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
          Fin 2)).ExteriorAlgebra.repr (Fl l D) K) ∧
      (∃ κ CF : ℝ, 0 < κ ∧ 0 ≤ CF ∧ ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
          Fin 2)).ExteriorAlgebra.repr (Fl l D) K‖ *
          slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
            (axisStep t) 1 D ≤
          CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1
            D) ∧
      (∀ (l : Fin (2 * N 0 + 2)) {T : Type} [AddCommGroup T] [Fintype T]
        (q : PlaneCylinder S →+ T) (π : (Fin 3 → ℤ) →+ T),
        (∀ x, q (planeCylinderHom S x) = π x) →
        (Function.Injective fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
            (chamberProj q ((l : ℕ) • axisStep t) y.1.1, y.1.2)) →
        ∀ (A : CubicalCell T (Fin 3) 1 → ℝ) (z : cocycles ℤ (fun i ↦ π (Pi.single i 1)) (1 + 1)),
          ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
            chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
              (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj q ((l : ℕ) • axisStep t) y.1.1, y.1.2)))
            (Fl l (readSlab q (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1)
              (A, (z : CubicalCell T (Fin 3) (1 + 1) → ℤ)))) =
            (List.ofFn fun j ↦ quotRead π r (F (Fin.cons l
              ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)))
              ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1)).prod) ∧
      ∀ (g : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) → Circle)
        (G : PlaneCylinder S → Circle), (∀ x, G x * G x = 1) →
        (∀ (l : Fin (2 * N 0 + 2)) (y : chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1)),
          (g (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) y.1.1).1)⁻¹ =
            if l = Fin.last (2 * N 0 + 1) then G y.1.1.1 else 1) →
      ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Fin 3) 1 →
          ℝ)
        (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          (c : ℤ))) (Pi.single i 1)) (1 + 1)),
        (gaugeAut (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          (c : ℤ))) r g (∏ κ, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) (c : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ u⟩ :
              ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus (a : ℤ)
                ((2 * a : ℕ) : ℤ) (c : ℤ))) r))
            ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
              ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        (List.ofFn fun l : Fin (2 * N 0 + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) y.1.1,
                y.1.2)))
          ((if l = Fin.last (2 * N 0 + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (Matrix.diagonal fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G y.1.1.1 : ℂ))
              (Matrix.diagonal fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G y.1.1.1 : ℂ))) (Fl l D)
            else Fl l)
            (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
                (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod := by
  obtain ⟨κs, hκs⟩ : ∃ κs : Fin (2 * N 0 + 2) → Fin (Fintype.card (∀ i : Fin 2,
      Fin (2 * N i.succ + 2))) → ∀ μ, Fin (2 * N μ + 2), ∀ l j, κs l j =
        Fin.cons l ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hinj : ∀ l, Function.Injective (κs l) := fun l j j' h ↦ by
    rw [hκs, hκs] at h
    exact (Fintype.equivFin _).symm.injective (Fin.cons_right_injective _ h)
  have hκl : ∀ l j, κs l j 0 = l := fun l j ↦ by rw [hκs, Fin.cons_zero]
  choose f hfS hfm hfC hfT hfΦ using fun l ↦ exists_slabLayer_diagTorus_axisLink hSec hS hfin
    ht1 ht ha ha' hc ho l (hinj l) (hκl l) (F := fun j ↦ F (κs l j)) fun j ↦ hF _
  choose C κ hC hκ hfg using hfC
  refine ⟨f, hfS, hfm, ⟨Finset.univ.inf' Finset.univ_nonempty κ, ∑ l, C l,
    (Finset.lt_inf'_iff _).2 fun l _ ↦ hκ l, Finset.sum_nonneg fun l _ ↦ hC l,
      fun l D K ↦ ?_⟩, @fun l T _ _ q π hqp hq A z ↦ ?_, fun g G hG hg A z ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_right (norm_repr_le_weightedCoeffNorm _ _)
      (slabWeight_nonneg _ D)).trans ((hfg l _ _ D).trans (mul_le_mul
        (Finset.single_le_sum (fun l _ ↦ hC l) (Finset.mem_univ l))
        (slabGauss_le_slabGauss (Finset.inf'_le _ (Finset.mem_univ l)) _ _ D)
        (slabGauss_nonneg _ D) (Finset.sum_nonneg fun l _ ↦ hC l)))
  · rw [hfT l q π hqp hq A z]
    simp only [hκs]
  · have hreg : ∀ X : (∀ μ, Fin (2 * N μ + 2)) → ConfigEven (Fin 2 ⊕ Fin 2)
        (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) r,
        ∏ κ', X κ' = ∏ l, ∏ j, X (κs l j) := fun X ↦
      ((Fintype.prod_equiv ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _).symm).trans
        (Fin.consEquiv fun μ : Fin 3 ↦ Fin (2 * N μ + 2))) (fun p ↦ X (κs p.1 p.2)) X
          fun p ↦ by rw [hκs]; rfl).symm).trans
            (Fintype.prod_prod_type' fun l j ↦ X (κs l j))
    rw [hreg, map_prod, Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
    refine congrArg List.prod (List.ofFn_inj.2 (funext fun l ↦ ?_))
    have hlay : ((∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
        ((2 * a : ℕ) : ℤ) (c : ℤ))) r (F (κs l j)) u, quotRead_mem_even (hF _) _ u⟩ :
          ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) (c : ℤ))) r)) ((A, z) : Configuration (fun i ↦
              (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
                (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
          chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦
            (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) y.1.1, y.1.2)))
          (f l (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
            (planeHeight hS (axisStep (S := S) t) + 1) (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸
              diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℤ)))) := by
      rw [Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
      exact (hfΦ l A z).symm
    rw [coe_gaugeAut_apply_of_extendByZero
      (injective_chamberProj_diagTorus_axisLink hSec hS ht1 ha l) g hlay]
    have hd : (fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (g (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) y.1.1).1)⁻¹) =
        fun y ↦ if l = Fin.last (2 * N 0 + 1) then G y.1.1.1 else 1 := funext fun y ↦ hg l y
    split_ifs with hl
    · refine congrArg _ (congrArg (fun φ ↦ ExteriorAlgebra.map φ _) ?_)
      refine (congrArg diagSubst hd).trans ?_
      simp only [hl, ↓reduceIte]
      convert diagSubst_eq_pairMap_of_mul_self (d := fun y : chainBlockSite (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦ G y.1.1.1)
        fun y ↦ hG _
    · refine congrArg _ ?_
      have h1 : diagSubst (fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
            (g (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t)
              y.1.1).1)⁻¹) = LinearMap.id := by
        rw [hd, diagSubst_eq_pairMap_of_mul_self fun y ↦ by simp [hl]]
        simp only [hl, ↓reduceIte, Circle.coe_one, Matrix.diagonal_one, pairMap_one_one]
      rw [h1, ExteriorAlgebra.map_id, AlgHom.id_apply]

end DiagLinkLayer

/-! ### The straightening `D(a, 2a, c) → C(a, 4a, c)` between link planes for Grassmann
insertions -/

section DiagLinkHolder

open AffineSignedPerm LatticeGauge Matrix

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) {t : ℤ} (ht1 : 1 < t) (k : ℕ)
  (ha : (a : ℤ) = (2 * k + 2) * t)

include hSec ht1 ha in
/-- **The straightening `D(a, 2a, c) → C(a, 4a, c)` between link planes for Grassmann insertions
in the Pauli frame** (the direction `x₁` in the proof of [QED3, eq:slab-chessboard-coordinate],
QED3.tex 31a47c5 L2080–2154, at the walls `x₁ = j t + ½`, `a = (2k + 2) t`, `t > 1`, at the spin
matrices `γ_μ = diag(σ_μ, -σ_μ)` (L744); the site walls are
`exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli`, the photon case
`abs_integral_photonFermionWeight_diagTorus_axisLink_pow_le`): the fold Hölder inequality
`eq:slab-fold-holder` from `D(a, 2a, c)` (periods `a e₋, 2a e₊, c e₃`, all of character `-1`, the
background `diagTorusBackground` in the axis gauge `diagTorusAxisGauge`) to `C(a, 4a, c)` (periods
`a e₁, 4a e₂, c e₃`, all of character `-1`) along `x₁`. There is a seam gauge `G = ±1`, equal to
`1` below the height `2t`, reading the background of `D(a, 2a, c)` on the window of the last link
slab as `τ_S · dG` (`exists_readLinkField_diagTorusAxis_last`), such that for Grassmann
insertions `F_l` of the standard link slab dominated by a slab Gaussian, observables `Ψ_l` of
`C(a, 4a, c)` placing the folds of `F_l` by the reflection `Θ` of `eq:reg-grassmann-reflection`
(`slabReflectIns` at `γ_{e₁}`), and every observable `Φ` of `D(a, 2a, c)` placing `F_l` on the
link slab at `l t e₁` (gauged by `G` on the last slab), `‖Z_D[Φ]‖^{2k+2} ≤ ∏_l ‖Z_C[Ψ_l]‖`
(`norm_chamberFunctional_axisLinkTwist_pow_le_pauli`). -/
theorem exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli [NeZero a]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      1 (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {Ψ : Fin (2 * k + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
        SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ l (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) (1 + 1)),
      Ψ l ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) a.1.1,
                  a.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisLinkHeight_oH hS) (axisLinkHeight_oH hS)) (F l) m D)
            else axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisLinkHeight_oH hS) (axisLinkHeight_oH hS)) (F l) m)
            (readSlab (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((m : ℕ) • axisStep t) 1
                (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod) :
    ∃ G : PlaneCylinder S → Circle, (∀ x, G x = 1 ∨ G x = -1) ∧
      (∀ x, planeHeight hS x < 2 * t → G x = 1) ∧
      (∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
          (planeHeight hS (axisStep (S := S) t) + 1) 1,
        readLinkField (planeProj (le_of_isSection hSec)) ((2 * k + 1) • axisStep (S := S) t)
            (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField (QuotientAddGroup.mk'
              (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (diagTorusAxisGauge a c)) b =
          (readLinkField (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) 0
              (axisCoordSeam 1 (coordTorus_dvd_one a c) *
                axisCoordSeam 2 (coordTorus_dvd_two a c)) *
            gaugeLinkField (planeCylinderHom S) G) b) ∧
      ∀ Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1 →
          ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
        (∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))
            (Fin 3) 1 → ℝ)
          (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) (1 + 1)),
          Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1) =
          (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
            (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
              axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
                (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) a.1.1,
                  a.1.2)))
            ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
                (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                  (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G z.1.1.1 : ℂ))
                (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                  (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G z.1.1.1 : ℂ))) (F l D)
              else F l)
              (readSlab (planeProj (le_of_isSection hSec))
                (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
                  (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
            (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField (QuotientAddGroup.mk'
              (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (diagTorusAxisGauge a c)) r Φ‖ ^
            (2 * k + 2) ≤
          ∏ l : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (fun μ ↦ fromBlocks (pauli μ) 0 0
              (-pauli μ)) w ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) *
                axisCoordSeam 2 (coordTorus_dvd_two a c) *
                  axisCoordSeam 0 (coordTorus_dvd_zero a c)) r (Ψ l)‖ := by
  have hSΓ := le_of_isSection hSec
  have hSΛ := le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hD := diagTorus_natCast_two_mul a c
  -- the gauged background of `D(a, 2a, c)` on the window of the last link slab
  obtain ⟨G, hG, hGlow, hlast⟩ := exists_readLinkField_diagTorusAxis_last hS hSΓ hSΛ
    (coordTorus_dvd_one a c) (coordTorus_dvd_two a c) (hfin := hfin) (δ := 0) (o := 1)
    (H := planeHeight hS (axisStep (S := S) t) + 1)
    (nsmul_axisStep (2 * k + 1) t) (by positivity) (by push_cast; linarith) (by norm_num)
    (by rw [planeHeight_axisStep hS]; omega)
  refine ⟨G, hG, hGlow, hlast, fun Φ hΦ ↦ ?_⟩
  -- the gauged background of `D(a, 2a, c)` is trivial on the links cut by the link planes
  have hcut : ∀ j : ℕ, j < 2 * k + 2 → ∀ b ∈ cutCells
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΓ) (j • axisStep t) (diagTorusBackground a (2 * a) c 1 1 1 *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          (diagTorusAxisGauge a c)) b = 1 := fun j hj b hb ↦ by
    have hw0 : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 2 1 :=
      mem_slabWindowCells_of_mem_heightWindow le_rfl (mem_cutCells.1 hb).1
    have hjt := mul_le_mul_of_nonneg_right (show (j : ℤ) ≤ 2 * k + 1 by omega) ht0.le
    have h1 := readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) (nsmul_axisStep j t)
      (by have := mul_nonneg (Int.natCast_nonneg j) ht0.le; omega) (by nlinarith) hw0
    rwa [readLinkField_axisCoordSeam_mul_of_mem_cutCells hS hSΛ _ _ hb] at h1
  -- the closing vector `a e₋ = a e₁ - a e₂`, read `a e₁ + d` on the cylinder
  have hd : planeHeight hS (planeCylinderHom S ![0, -(a : ℤ), 0]) = 0 := by
    rw [planeHeight_axis_mk]
    simp
  have hgd : planeCylinderHom S ![(a : ℤ), -a, 0] =
      (2 * k + 2) • axisStep t + planeCylinderHom S ![0, -(a : ℤ), 0] := by
    rw [nsmul_axisStep, axisStep, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  have hcl := closing_diagTorus_axis (a : ℤ) (c : ℤ)
  rw [← hD] at hcl
  exact norm_chamberFunctional_axisLinkTwist_pow_le_pauli hS hSΓ hSΛ hfin r w ρ M ht1 k ha hd hgd
    _ _ hG hGlow
    (fun j hj b hb ↦ readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) (nsmul_axisStep j t)
      (by have := mul_nonneg (Int.natCast_nonneg j) ht0.le; omega)
      (by
        rw [planeHeight_axisStep hS]
        have h' : ((j : ℤ) + 1) * t + 1 ≤ a := hj
        nlinarith) hb) hlast hcut
    (fun v hv h0 ↦ (hSec v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩)
    (fun v hv h0 ↦ (isSection_coordTorus_of_isSection_diagTorus hSec v).2
      ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩)
    hr hw hρ hcl.1
    (fun γ hγ ↦ by
      have h := hcl.2 γ hγ
      rw [axisNormal_dotProduct, axisNormal_dotProduct] at h
      simpa using h) (coordTorus_dvd_zero a c)
    (closing_coordTorus_axis (a : ℤ) (c : ℤ)).1
    (readLinkField_axisCoordSeam_mul_cellTranslate hSΛ _ _)
    (reflectLinkField_planeRefl_axisNormal_axisCoordSeam_mul hS hSΛ _ _)
    (fun b hb ↦ readLinkField_axisCoordSeam_mul_of_mem_cutCells hS hSΛ _ _ hb) hFm hκ hCF hF hΦ hΨ

end DiagLinkHolder

end AbelianGauge
