/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabLocalInsertion
public import GibbsMeasure.Model.AbelianGauge.ReplacementTorus
public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusFold
public import GibbsMeasure.Model.AbelianGauge.DiagonalDualFold

/-!
# The placement of the open cells in the slab windows of the diagonal one-step folds

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4462–4480, L4496–4515): the cell observables `G_κ` are supported in the open cells `Q_κ`, and
the slab `j` of the fold in direction `a` contains the cells with `κ_a = j` (`lem:one-step`,
L4402: "Cut at `o_a + jh`"). In the carrier a slab is a window of a plane cylinder read on the
torus at a position `s` (`readSlab`); this file places the cells of `ℤ³` in those windows, so that
the local slab insertions `slabLocalIns` (A2a) apply verbatim:

* `AbelianGauge.exists_place_slabWindowCells`: every torus cell read in the window of a slab has a
  placement in the window read there as itself (a choice of lifts; no injectivity is needed);
* `AbelianGauge.exists_place_prod_slabLocalIns_readSlab`: hence a product of local observables,
  each read in the window of its slab, is the product over the slabs of their slab insertions
  (`prod_slabLocalIns_readSlab` with the chosen placements) — the hypothesis `hYG` of the folds;
* `AbelianGauge.heightMin_cellProj_planeCylinderHom`, `…heightMax…`: the heights of the cylinder
  cell of a cell of `ℤᵈ` are the values `cellMin`, `cellMax` of the weight `(2 / m·m) m`;
* `AbelianGauge.cellTranslate_cellProj_mem_slabWindowCells`: a cell of `ℤᵈ` whose heights lie in
  the window `[o, H]` above the position `s` is, translated by `-s`, a cell of the window;
* `AbelianGauge.cellProj_cellTranslate_cellTranslate_neg_cellProj`: read at `s`, it is the torus
  cell of the original cell;
* `AbelianGauge.cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell`: THE PLACEMENT of the
  diagonal families: an open cell of the diagonal frame with origin `A a = 2` (walls at `1 + hℤ`,
  `h = 2j`, the mirrors of the folds along `ℓ₋` (`a = 0`) and `ℓ₊` (`a = 1`) from `e₀`) of index
  `κ a = l` lies in the window `[o, H]` (`o ≤ 1`, `2j - 1 ≤ H`) of the slab `e₀ + l j m`;
* witnesses at the printed scale `h = 18` for both families, and the first two placements as the
  hypothesis of `exists_place_prod_slabLocalIns_readSlab`.
-/

@[expose] public section

open CubicalCochain CubicalCell Matrix

namespace AbelianGauge

section Place

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] [Fintype ι] {h : X →+ ℤ} (e : ι → X)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ)

/-- **Placements of the torus cells read in a slab** ([LP1] `prop:fold-any-side`, L4462–4480):
for every slab position `s` and window `[o, H]` there is a map `place` such that every torus cell
`σ` read in the window (`σ = π (c + s)` for a window cell `c`) is placed in the window and read
there as `σ`. -/
theorem exists_place_slabWindowCells {k : ℕ} (π : X →+ T) (s : X) (o H : ℤ) :
    ∃ place : CubicalCell T ι k → CubicalCell X ι k, ∀ σ,
      (∃ c ∈ slabWindowCells e hfin δ o H k, cellProj π (cellTranslate s c) = σ) →
        place σ ∈ slabWindowCells e hfin δ o H k ∧
          cellProj π (cellTranslate s (place σ)) = σ := by
  classical
  refine ⟨fun σ ↦ if hσ : ∃ c ∈ slabWindowCells e hfin δ o H k,
      cellProj π (cellTranslate s c) = σ then hσ.choose else ⟨0, σ.dirs⟩, fun σ hσ ↦ ?_⟩
  dsimp only
  split_ifs
  exact hσ.choose_spec

variable [LinearOrder ι] (r : ℝ)

/-- **A product of local observables read in the slabs of a chain is a product of slab
insertions** ([LP1] `prop:fold-any-side`, L4462–4480; the hypothesis `hYG` of the one-step folds):
for slabs `l` at `s l` with windows `[o l, H l]`, observables `Φ κ` depending on the plaquettes
`U κ` and a slab `L κ` for every `κ` such that every plaquette of `U κ` is read in the window of
`L κ`, there are placements with
`∏_κ Φ κ (F_p) = ∏_l slabLocalIns (∏_{L κ = l} Φ κ) (readSlab (s l) p)` for all torus variables
`p` (`exists_place_slabWindowCells`, `prod_slabLocalIns_readSlab`). -/
theorem exists_place_prod_slabLocalIns_readSlab {k : ℕ} {π : X →+ T} {e' : ι → T}
    (hπe : ∀ i, π (e i) = e' i) {Λ K : Type*} [Fintype Λ] [Fintype K] [DecidableEq Λ]
    (s : Λ → X) (o H : Λ → ℤ) (L : K → Λ) {U : K → Set (CubicalCell T ι (k + 1))}
    {Φ : K → (CubicalCell T ι (k + 1) → ℝ) → ℝ}
    (hΦ : ∀ κ (F F' : CubicalCell T ι (k + 1) → ℝ), (∀ σ ∈ U κ, F σ = F' σ) → Φ κ F = Φ κ F')
    (hU : ∀ κ, ∀ σ ∈ U κ, ∃ c ∈ slabWindowCells e hfin δ (o (L κ)) (H (L κ)) (k + 1),
      cellProj π (cellTranslate (s (L κ)) c) = σ) :
    ∃ place : Λ → CubicalCell T ι (k + 1) → CubicalCell X ι (k + 1),
      ∀ p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ),
        ∏ κ, Φ κ (torusField r e' p) =
          ∏ l, slabLocalIns e hfin δ r (o := o l) (H := H l) (place l)
            (fun F ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = l), Φ κ F)
            (readSlab π e hfin δ (s l) (o l) (H l) p) := by
  choose place hplace using fun l ↦
    exists_place_slabWindowCells e hfin δ (k := k + 1) π (s l) (o l) (H l)
  exact ⟨place, fun p ↦ prod_slabLocalIns_readSlab e hfin δ r hπe s o H L hΦ place
    (fun κ σ hσ ↦ (hplace (L κ) σ (hU κ σ hσ)).1) (fun κ σ hσ ↦ (hplace (L κ) σ (hU κ σ hσ)).2)
    p⟩

end Place

section Cylinder

variable {d k : ℕ} {m : Fin d → ℤ} {S : AddSubgroup (Fin d → ℤ)} (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)

/-- **The least height of the cylinder cell of a cell of `ℤᵈ`** is `cellMin` of the weight
`(2 / m·m) m` (`planeHeight_planeCylinderHom`). -/
theorem heightMin_cellProj_planeCylinderHom (c : CubicalCell (Fin d → ℤ) (Fin d) k) :
    (cellProj (planeCylinderHom S) c).heightMin (planeHeight hS)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      cellMin (fun i ↦ 2 / (m ⬝ᵥ m) * m i) c := by
  simp only [heightMin, cellMin, cellProj_site, cellProj_dirs, planeHeight_planeCylinderHom,
    dotProduct_single, mul_one]
  congr 1
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

/-- **The greatest height of the cylinder cell of a cell of `ℤᵈ`** is `cellMax` of the weight
`(2 / m·m) m`. -/
theorem heightMax_cellProj_planeCylinderHom (c : CubicalCell (Fin d → ℤ) (Fin d) k) :
    (cellProj (planeCylinderHom S) c).heightMax (planeHeight hS)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      cellMax (fun i ↦ 2 / (m ⬝ᵥ m) * m i) c := by
  simp only [heightMax, cellMax, cellProj_site, cellProj_dirs, planeHeight_planeCylinderHom,
    dotProduct_single, mul_one]
  congr 1
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

/-- **A cell of `ℤᵈ` between the heights `o` and `H` above `s` lies, translated by `-s`, in the
window `[o, H]` of the slab at `s`** (`heightMin_translate`, `heightMax_translate`). -/
theorem cellTranslate_cellProj_mem_slabWindowCells
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (s : PlaneCylinder S) {o H : ℤ}
    {c : CubicalCell (Fin d → ℤ) (Fin d) k}
    (hlo : o + planeHeight hS s ≤ cellMin (fun i ↦ 2 / (m ⬝ᵥ m) * m i) c)
    (hhi : cellMax (fun i ↦ 2 / (m ⬝ᵥ m) * m i) c ≤ H + planeHeight hS s) :
    cellTranslate (-s) (cellProj (planeCylinderHom S) c) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H k := by
  have h1 : (cellTranslate (-s) (cellProj (planeCylinderHom S) c)).heightMin (planeHeight hS)
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
        cellMin (fun i ↦ 2 / (m ⬝ᵥ m) * m i) c - planeHeight hS s := by
    rw [← heightMin_cellProj_planeCylinderHom hS c, sub_eq_add_neg, ← map_neg]
    exact heightMin_translate _ _ _ _
  have h2 : (cellTranslate (-s) (cellProj (planeCylinderHom S) c)).heightMax (planeHeight hS)
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
        cellMax (fun i ↦ 2 / (m ⬝ᵥ m) * m i) c - planeHeight hS s := by
    rw [← heightMax_cellProj_planeCylinderHom hS c, sub_eq_add_neg, ← map_neg]
    exact heightMax_translate _ _ _ _
  rw [slabWindowCells, mem_windowCells]
  simp only [heightWindow, Set.mem_ofPred_eq, h1, h2]
  exact ⟨by omega, by omega⟩

/-- **Read at `s`, the placed cell is the torus cell of the original cell**:
`π (-s + c̄ + s) = [c]` (`cellTranslate_cellTranslate_neg`, `planeProj_planeCylinderHom`). -/
theorem cellProj_cellTranslate_cellTranslate_neg_cellProj {Γ : AddSubgroup (Fin d → ℤ)}
    (hSΓ : S ≤ Γ) (s : PlaneCylinder S) (c : CubicalCell (Fin d → ℤ) (Fin d) k) :
    cellProj (planeProj hSΓ) (cellTranslate s (cellTranslate (-s)
        (cellProj (planeCylinderHom S) c))) = cellProj (QuotientAddGroup.mk' Γ) c := by
  rw [cellTranslate_cellTranslate_neg]
  rfl

end Cylinder

section Diagonal

variable {S : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℤ} (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

/-- **The placement of the open cells along a diagonal family** ([LP1] `prop:fold-any-side`,
L4496–4515 with `lem:one-step` L4402): let `m = diagFrame a` be a diagonal normal (`m·m = 2`,
`m₀ = 1`), `j` the step of the slabs (height `2j = h`) and `A a = 2` (the walls `1 + hℤ` of the
chain from `e₀`). Every cell of the open cell `κ` of the frame `(diagFrame, A, W = 4j)` with
`κ a = l` lies, translated by `-(e₀ + l j m)`, in the window `[o, H]` of the slab `l` whenever
`o ≤ 1` and `2j - 1 ≤ H` (its heights above the slab are in `[1, 2j - 1]`). -/
theorem cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell (a : Fin 3)
    (hm : diagFrame a = m) (hmm : m ⬝ᵥ m = 2) (hm0 : m 0 = 1) {A : Fin 3 → ℤ} (hA : A a = 2)
    {W j : ℤ} (hW : W = 4 * j) (l : ℕ) {o H : ℤ} (ho : o ≤ 1) (hH : 2 * j - 1 ≤ H)
    {κ : Fin 3 → ℤ} (hκ : κ a = l) {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ frameCell diagFrame A W κ k) :
    cellTranslate (-(planeCylinderHom S (Pi.single 0 1) + l • (j • planeCylinderHom S m)))
        (cellProj (planeCylinderHom S) c) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H k := by
  have hw : (fun i ↦ 2 / (m ⬝ᵥ m) * m i) = diagFrame a := by
    funext i
    rw [hmm, show (2 : ℤ) / 2 = 1 from rfl, one_mul, hm]
  have h0 : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 := by
    norm_num [planeHeight_planeCylinderHom, dotProduct_single, hm0, hmm]
  have h1' : planeHeight hS (planeCylinderHom S m) = 2 := by
    norm_num [planeHeight_planeCylinderHom, hmm]
  have hs : planeHeight hS (planeCylinderHom S (Pi.single 0 1) + l • (j • planeCylinderHom S m)) =
      1 + 2 * ((l : ℤ) * j) := by
    rw [map_add, map_nsmul, map_zsmul, h0, h1', nsmul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨h1, h2⟩ := hc a
  dsimp only at h1 h2
  have e1 : W * κ a = 4 * ((l : ℤ) * j) := by
    rw [hW, hκ]
    ring
  have e2 : W * (κ a + 1) = 4 * ((l : ℤ) * j) + 4 * j := by
    rw [hW, hκ]
    ring
  rw [hA, e1] at h1
  rw [hA, e2] at h2
  refine cellTranslate_cellProj_mem_slabWindowCells hS hfin _ ?_ ?_
  · rw [hw, hs]
    generalize (l : ℤ) * j = P at *
    omega
  · rw [hw, hs]
    generalize (l : ℤ) * j = P at *
    omega

/-- **Every plaquette of an open cell is read in its slab**: under the hypotheses of
`cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell`, the torus cell `[c]` of `c` is
read in the window of the slab at `e₀ + l j m` (the hypothesis `hU` of
`exists_place_prod_slabLocalIns_readSlab`). -/
theorem exists_mem_slabWindowCells_cellProj_eq_of_mem_frameCell {Γ : AddSubgroup (Fin 3 → ℤ)}
    (hSΓ : S ≤ Γ) (a : Fin 3) (hm : diagFrame a = m) (hmm : m ⬝ᵥ m = 2) (hm0 : m 0 = 1)
    {A : Fin 3 → ℤ} (hA : A a = 2) {W j : ℤ} (hW : W = 4 * j) (l : ℕ) {o H : ℤ} (ho : o ≤ 1)
    (hH : 2 * j - 1 ≤ H) {κ : Fin 3 → ℤ} (hκ : κ a = l) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k} (hc : c ∈ frameCell diagFrame A W κ k) :
    ∃ c' ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H k,
      cellProj (planeProj hSΓ) (cellTranslate (planeCylinderHom S (Pi.single 0 1) +
        l • (j • planeCylinderHom S m)) c') = cellProj (QuotientAddGroup.mk' Γ) c :=
  ⟨_, cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell hS hfin a hm hmm hm0 hA hW l ho
    hH hκ hc, cellProj_cellTranslate_cellTranslate_neg_cellProj hSΓ _ c⟩

end Diagonal

/-! ### Witnesses at the printed scale -/

section Witness

/-- **The placement of the first family at the printed scale** (`h = 18`, `j = 9`, the fold along
`ℓ₋` with mirrors `x₀ - x₁ ∈ 1 + 18ℤ`, the frame `(2, 2, 1)` of width `18`): every cell of the
open cell `κ` with `κ₀ = l` lies in the window `[0, 18]` of the slab `e₀ + 9 l m₋`. -/
theorem cellTranslate_cellProj_mem_slabWindowCells_diagMinus_eighteen
    {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (l : ℕ) {κ : Fin 3 → ℤ} (hκ : κ 0 = l)
    {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ frameCell diagFrame ![2, 2, 1] 36 κ k) :
    cellTranslate (-(planeCylinderHom S (Pi.single 0 1) + l • ((9 : ℤ) • planeCylinderHom S
        diagMinusNormal))) (cellProj (planeCylinderHom S) c) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 18 k :=
  cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell hS hfin 0
    (by funext i; fin_cases i <;> rfl) diagMinusNormal_dotProduct_self rfl rfl (by norm_num) l
    (by norm_num) (by norm_num) hκ hc

/-- **The placement of the second family at the printed scale** (`h = 18`, `j = 9`, the fold
along `ℓ₊` with mirrors `x₀ + x₁ ∈ 1 + 18ℤ`): every cell of the open cell `κ` of the frame
`(2, 2, 1)` of width `18` with `κ₁ = l` lies in the window `[0, 18]` of the slab
`e₀ + 9 l m₊`. -/
theorem cellTranslate_cellProj_mem_slabWindowCells_diagPlus_eighteen
    {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (l : ℕ) {κ : Fin 3 → ℤ} (hκ : κ 1 = l)
    {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ frameCell diagFrame ![2, 2, 1] 36 κ k) :
    cellTranslate (-(planeCylinderHom S (Pi.single 0 1) + l • ((9 : ℤ) • planeCylinderHom S
        diagPlusNormal))) (cellProj (planeCylinderHom S) c) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 18 k :=
  cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell hS hfin 1
    (by funext i; fin_cases i <;> rfl) diagPlusNormal_dotProduct_self rfl rfl (by norm_num) l
    (by norm_num) (by norm_num) hκ hc

end Witness

end AbelianGauge
