/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusHolder
public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusFold

/-!
# The two-class chain along `ℓ₋` with Grassmann insertions

The operation `C(n) → D'(n/2, n, n)` along `ℓ₋` of [QED3] `eq:slab-three-untwistings`
(QED3.tex 31a47c5 L2133–2141) cuts the cubic torus into two slabs between `ℓ₋` mirrors through
sites; for `n/2 = 2b + ε` odd (`ε = 1`) the second slab starts at the offset `ε`
(the two-class chain of DiagonalMinusHolder, `twoClassOfs ε`). DiagonalMinusHolder proves the
fold Hölder inequality for the insertion `1`; this file states the per-slab facts of [QED3]
`prop:slab-fold-holder` (L1950–1988) for Grassmann insertions, as instances of the dual slab
operator at prescribed data (`dualSlabOp`, DualChainStep), toward
`eq:slab-chessboard-diagonal` at `𝕋 = C(n, n, n)` (completed in `DiagonalMinusChessboard`).

* **The reflection rule** (`dualSlabOp_diagMinus_reflect`; [QED3] `eq:slab-operator-rules`,
  QED3.tex 31a47c5 L1826–1831, third line, `𝔖[Θ G] = 𝔖[G]⋆`): the slab from the level `0`
  (class `0`) to the level `2b + ε` (class `1`, step `b m`) and the slab from `ε` (class `1`) to
  `2b + 2ε` (class `0`, step `(b + ε) m`) are exchanged by the reflection in the plane `b + ε`;
  for a background invariant under it and a Grassmann insertion `G` of the first slab dominated by
  the slab Gaussian, the slab operator of the reflected insertion `Θ G` on the second slab is the
  adjoint of that of `G` (the instance of `dualSlabOp_reflect_of_gap`; the symmetric slab Fock
  matrices `symSlabFock_diagMinus` at the insertions `G`, `Θ G`).
* **The reverse reflection rule** (`dualSlabOp_diagMinus_reflect_reverse`): an insertion `G` of
  the second slab, reflected onto the first, has `𝔖₀[Θ G] = 𝔖₁[G]⋆` (`dualSlabOp_reflect_of_gap`
  from the class `1`; the Fock matrices `symSlabFock_diagMinus_reverse`; no plaquette lies in an
  `ℓ₋` level, `collarCells_zero_two_diagMinus`).
* **The closing slabs** (`dualSlabOp_diagMinus_closing`, `dualSlabOp_diagMinus_shear`): in the
  background `τ' · dg`, `g` the seam gauge from `H₁ - 1` on (`planeSeamGauge_diagMinus_upper`,
  `_lower`), with the closing parity and the gauged insertion, the second slab of `D'(n/2, n, n)`
  is the slab in `τ'` with the matrix `1`, and the sheared slab of `C(n)` (step `(b + ε) m + d`,
  `d = (n/2) e₊`) is `U` times it, `U = diag(-g) V_d` unitary (`dualSlabOp_shear_eq_comp_of_gap`).
* **The trace formula** (`chamberFunctional_diagMinus_eq_tsum_inner`; reduction of [QED3]
  `eq:slab-trace`, L1836–1841): `Z_𝕋[Φ] = Tr (𝔖₁[G₁] 𝔖₀[G₀])` on every torus of the cross-section
  closed by `(2b + ε) m + d`, for insertions `G₀`, `G₁` of the two slabs placed by `Φ`.
* **The fold traces of `D'(n/2, n, n)`**
  (`chamberFunctional_diagTorus_diagMinus_fold_eq_tsum_inner`,
  `chamberFunctional_diagTorus_diagMinus_fold_reverse_eq_tsum_inner`; the reads of the background
  `readLinkField_diagTorusBackground_diagMinus`): `Z_{D'}[fold F₀] = Tr (𝔖₀⋆ 𝔖₀)`,
  `Z_{D'}[fold F₁] = Tr (𝔖₁ 𝔖₁⋆)`; **the trace of `C(n)`**
  (`exists_chamberFunctional_cubicTorus_diagMinus_eq_tsum_inner`): `Z_{C(n)}[Φ] = Tr (U 𝔖₁ 𝔖₀)` in
  the background of `C(n)` gauged to the diagonal seam (`cubicBackground_mul_cubicDiagGauge`).
* **The fold Hölder inequality across `ℓ₋` with Grassmann insertions**
  (`norm_chamberFunctional_cubicTorus_diagMinus_sq_le`; reduction of the second line of [QED3]
  `prop:slab-fold-holder` for `C(n) → D'(n/2, n, n)`, NOT the source statement):
  `‖Z_{C(n)}[Φ]‖² ≤ ‖Z_{D'}[Ψ₀]‖ ‖Z_{D'}[Ψ₁]‖` for the folds `Ψ₀`, `Ψ₁` of the two slab
  insertions (`ContinuousLinearMap.norm_tsum_inner_unitary_comp_mul_sq_le`; the bounds of the
  reflected insertions `ExteriorAlgebra.exists_norm_repr_semilinearMap_comp_mul_le`). Owed toward
  `eq:slab-chessboard-diagonal` at `𝕋 = C(n, n, n)` (Divergences LP1-GRASSMANN-SLAB): the cells of
  the diagonal frame on `C(n)` read along `ℓ₋` with the gauge of `C(n)` to its source background,
  the dictionary of the folds to the wall copies of `D'`, and the assembly.
* **The open cells of the diagonal frame read along `ℓ₋`** (the placement of the cell integrands
  of [QED3] `thm:slab-chessboard`, L2081–2128, in the slabs along `ℓ₋`): the height along `ℓ₋` is
  the first frame height `x₁ - x₂` (`planeHeight_planeCylinderHom_diagMinus_eq_dotInt_diagFrame`);
  the cells of a box of doubled `ℓ₋`-range inside `[2 (h(v) + o), 2 (h(v) + H)]`, read at `v`, lie
  in the interior and the window of the slab `[o, H]`
  (`mem_interiorCells_of_mem_boxCells_diagMinus`, `mem_slabWindowCells_of_mem_boxCells_diagMinus`),
  their fermion sites at heights in `(o, H)` in the block of the slab
  (`planeHeight_sub_of_mem_boxSites_diagMinus`, `mem_stdChamberBlock_of_mem_boxSites_diagMinus`);
  the cylinder along `ℓ₋` of `S ≤ D(a, b, c)` is injective on windows with `|Δ(x₁ + x₂)| < 2b`,
  `|Δx₃| < c` (`eq_of_planeCylinderHom_eq_diagMinus`).
* **The slab insertion of the open cells in a slab along `ℓ₋`** (`exists_slabLayer_diagMinus`; a
  step of the proof of `eq:slab-chessboard-diagonal`, L2081, owed as a statement): the open cells
  whose `ℓ₋`-ranges lie in the slab `[o, H]` (several layers) give one function of the slab
  variables, measurable and dominated, equal on every torus with an injective placement of the
  block to the product of their `ι_π F_j` (`exists_slabLayer_of_mem_admissible`); the placements of
  the blocks of the two slabs along the two-class chain are injective on every torus of the
  cross-section (`injOn_chamberProj_diagMinus`).
* **The slab insertions of a brick of open cells in the two slabs along `ℓ₋`**
  (`exists_slabLayers_diagMinus`; the insertions `F₀`, `F₁` of the fold Hölder inequality for
  `Z[∏_κ G_κ]`, a step of the proof of `eq:slab-chessboard-diagonal`, owed as a statement): for the
  brick `0 ≤ κ_μ < 2N_μ + 2` of open cells of width `W` with walls `x₁ - x₂ ≡ h(x₀) mod W` and
  `2b + ε = (N₀ + 1) W`, the slab `[0, 2b + ε]` at `x₀` carries the layers `κ₀ ≤ N₀` and the slab
  `[ε, 2b + 2ε]` at `x₀ + b m` the layers `κ₀ = N₀ + 1 + i` (`halfLayer`), with measurable
  coefficients and one domination in the forms of
  `norm_chamberFunctional_cubicTorus_diagMinus_sq_le`, and placed on every torus with injective
  placements they are the even products of the cells of their slabs; the even product over the
  brick is the product over the two slabs (`prod_eq_prod_halfLayer`).

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-operator-rules` (L1826–1831), `eq:slab-trace`
  (L1836–1841), `prop:slab-fold-holder` (L1950–1988), `eq:slab-three-untwistings` (L2133–2141).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

/-! ### The reflection rule of the two-class chain along `ℓ₋` -/

section MinusSlab

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {ε : ℤ}
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  {b : ℤ} {v v' : PlaneCylinder S} {H H' : ℤ}

/-- **The reflection rule of the two-class chain along `ℓ₋`** (the case of [QED3]
`eq:slab-operator-rules`, QED3.tex 31a47c5 L1826–1831, third line, `𝔖[Θ G] = 𝔖[G]⋆`, for the two
slabs of a chain along `e₁ - e₂` with the steps `v = b m`, `v' = (b + ε) m`, `b ≥ 2`,
`ε ∈ {0, 1}` (`n/2 = 2b + ε`), and the levels at the offsets `0`, `ε`): for a background `τ'`
invariant under the reflection in the plane `b + ε` and a Grassmann insertion `G` of the first
slab with measurable coefficients
dominated by the slab Gaussian, the slab operator of the second slab with the reflected insertion
`Θ G` (`slabReflectIns` at the reflected variables, spin matrix `diag(j_σ)` of the normal in its
eigenframe) is the adjoint of the slab operator of `G` (`dualSlabOp_reflect_of_gap`). The cells
of the level `0` are carried to the closing level with orientation `1`
(`cellMap_diagMinusChain_of_mem_collarCells`), those of the shared level `ε` to themselves
(`cellMap_diagMinusChain_cellTranslate_of_mem_collarCells`), no cube lies in a level
(`collarCells_zero_three_diagMinus`), the symmetric slab Fock matrices are adjoint
(`symSlabFock_diagMinus`) and the Gram vectors of both levels are exchanged
(`upperGram_eq_lowerGram_diagMinusChain`, `lowerGram_eq_upperGram_diagMinusChain`). -/
theorem dualSlabOp_diagMinus_reflect (hr : 0 < r) (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hv : v = b • planeCylinderHom S diagMinusNormal)
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal)
    (hH : H = planeHeight hS v + twoClassOfs ε 1) (hg : twoClassOfs ε 0 < H)
    (hH' : H' = planeHeight hS v' + twoClassOfs ε 0) (hg' : twoClassOfs ε 1 < H')
    (hoH : twoClassOfs ε 0 + H' = 2 * (b + ε)) (hHo : H + twoClassOfs ε 1 = 2 * (b + ε))
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 0)
      H → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 0) H ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 0) H ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v
          (twoClassOfs ε 1) D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v
          (twoClassOfs ε 1) D) :
    dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0 v' hH' hg' τ'
        (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
        (fun _ ↦ 1 / 4)
        (fun D ↦ slabReflectIns diagMinusNormal_dvd_two
          (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
          (diagonal (normalSign diagMinusNormal)) hoH ((add_comm _ H).trans hHo)
          (G (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
            (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))) =
      ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
        (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1 v hH
        hg τ' (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
        (fun _ ↦ 1 / 4) G) := by
  subst hH
  have hv2 : planeHeight hS v = 2 * b := by rw [hv]; exact planeHeight_zsmul_diagMinusNormal hS b
  refine dualSlabOp_reflect_of_gap (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M
    (twoClassOfs ε) (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε))
    diagMinusNormal_dvd_two hr 0 1 (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) rfl hg hH' hg' hoH hHo
    (by change (0 : ℤ) + 2 < planeHeight hS v + ε; omega)
    (by change ε + 2 < planeHeight hS v + 0; omega)
    (fun k x hx ↦ cellMap_diagMinusChain_of_mem_collarCells hS hv' k x hx)
    (fun k x hx ↦ cellMap_diagMinusChain_cellTranslate_of_mem_collarCells hS hv k x hx)
    (collarCells_zero_three_diagMinus hS 0) (collarCells_zero_three_diagMinus hS ε)
    τ' τ' (planeRoot hS w ρ M (twoClassOfs ε) 0) (planeSign hS w ρ M (twoClassOfs ε) 1) 1 hGm hκ
    hCG hG _ (fun D ↦ ?_)
    (fun c D η ↦ upperGram_eq_lowerGram_diagMinusChain hS r hv hoH hHo c D η)
    (fun c D η ↦ lowerGram_eq_upperGram_diagMinusChain hS r hv' hH' hoH hHo c D η)
  rw [Matrix.mul_one, Matrix.mul_one]
  exact symSlabFock_diagMinus hS hfin r w ρ M hr.ne' hv hv' rfl hg hH' hg' hoH hHo τ' τ' τ' hτ'
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) D _ _ rfl

end MinusSlab

/-! ### The reverse reflection rule of the two-class chain along `ℓ₋` -/

section MinusCollar

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}

/-- **No plaquette lies in an `ℓ₋` level**: the cells in a level have their directions in the
mirror, which contains only `e₃`, and a plaquette has two directions. -/
theorem collarCells_zero_two_diagMinus (o : ℤ) :
    collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o 2 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have h := (of_mem_collarCells_zero diagMinusNormal_dvd_two hS hc).2
  have hcard : (c.dirs : Finset (Fin 3)).card = 2 := Set.powersetCard.card_eq c.dirs
  by_cases h0 : (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3))
  · exact absurd (h 0 h0) (by decide)
  by_cases h1 : (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3))
  · exact absurd (h 1 h1) (by decide)
  have hsub : (c.dirs : Finset (Fin 3)) ⊆ {2} := fun i hi ↦ by
    fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1
    · exact Finset.mem_singleton_self _
  have := Finset.card_le_card hsub
  rw [hcard, Finset.card_singleton] at this
  omega

end MinusCollar

section MinusReverseFock

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]

/-- **[LP1] `eq:slab-matrix-adjoint` from the second slab of a chain along `ℓ₋` to the first**
(the slabs of `symSlabFock_diagMinus` with their roles exchanged): for a Grassmann insertion `x`
of the slab from `ε` to `H' = h v'` (`v' = (b + ε) m`) and its reflection `x' = Θ x` in the
plane `b + ε` (`slabReflectIns`) in the slab from `0` to `H = h v + ε` (`v = b m`), with the
background `τ'` on both windows, the symmetric slab Fock matrices `β 𝔑[x'] α` of the first slab
and `β 𝔑[x] α` of the second at the reflected variables are adjoint
(`symSlabFock_reflectLinkField_of_levels` from the level `ε`). -/
theorem symSlabFock_diagMinus_reverse (hr : r ≠ 0) {ε b : ℤ} {v v' : PlaneCylinder S}
    (hv : v = b • planeCylinderHom S diagMinusNormal)
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal)
    {H H' : ℤ} (hH : H = planeHeight hS v + ε) (hgap : 0 < H) (hH' : H' = planeHeight hS v' + 0)
    (hgap' : ε < H') (hoH : ε + H = 2 * (b + ε)) (hHo : H' + 0 = 2 * (b + ε))
    (τ' u u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (hu : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1,
      u c = τ' c)
    (hu' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε H' 1,
      u' c = τ' c)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 0 H)
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε H' ×ₗ
      Fin 2 → ℂ))
    (x' : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 H ×ₗ
      Fin 2 → ℂ))
    (hx : x' = slabReflectIns diagMinusNormal_dvd_two
      (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
      (diagonal (normalSign diagMinusNormal)) hoH ((add_comm 0 H').trans hHo) x) :
    fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -normalSign diagMinusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagMinusNormal (slabBlockMatrix (planeHeight hS)
          diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u D) 0 H) x' v hH hgap *
        fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
            (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) =
      (fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2 ↦
          -normalSign diagMinusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagMinusNormal (slabBlockMatrix (planeHeight hS)
          diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u'
              (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
                (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)) ε H')
          x v' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
            (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  subst hv hv'
  have hΘv : ∀ (k : ℤ) (x : PlaneCylinder S),
      (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun
          (x + k • planeCylinderHom S diagMinusNormal) =
        (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun x -
          k • planeCylinderHom S diagMinusNormal := fun k x ↦ by
    rw [planeSlabRefl, LatticeReflection.translate_toFun, LatticeReflection.translate_toFun,
      planeRefl_add_zsmul_normal]
    abel
  have hfix : ∀ x, planeHeight hS x = 0 → (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun
      x - (b + ε) • planeCylinderHom S diagMinusNormal = x := fun x hx ↦ by
    rw [planeSlabRefl, LatticeReflection.translate_toFun, planeRefl_toFun_eq_sub, hx, zero_smul,
      sub_zero, add_sub_cancel_right]
  have hfix' : ∀ x, planeHeight hS x = ε → (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun
      x - b • planeCylinderHom S diagMinusNormal = x := fun x hx ↦ by
    rw [planeSlabRefl, LatticeReflection.translate_toFun, planeRefl_toFun_eq_sub, hx, add_zsmul]
    abel
  have hε : ∃ x, planeHeight hS x = ε := ⟨ε • planeCylinderHom S (Pi.single 0 1), by
    rw [map_zsmul, planeHeight_single_diagMinus, smul_eq_mul]
    simp [diagMinusNormal]⟩
  rw [slabBlockMatrix_congr (normalGamma diagMinusNormal) w ρ M diagMinusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u D)
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ' D) fun c hc ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu c (mem_slabWindowCells_of_mem_heightWindow le_rfl hc)]]
  rw [slabBlockMatrix_congr (normalGamma diagMinusNormal) w ρ M diagMinusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u'
      (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)) fun c hc ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu' c (mem_slabWindowCells_of_mem_heightWindow le_rfl hc)]]
  rw [slabBlockMatrix_congr (normalGamma diagMinusNormal) w ρ M diagMinusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r τ' D)
    (u' := reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      (slabLinkField (planeCylinderHom S) hfin 0 r τ'
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)))
      fun c hc ↦ slabLinkField_slabMirrorVar hS hfin r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hr τ' hτ' hoH hHo D
        (mem_slabWindowCells_of_mem_heightWindow le_rfl hc)]
  exact symSlabFock_reflectLinkField_of_levels diagMinusNormal_dvd_two
    (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
    (isHermitian_normalGamma diagMinusNormal) (normalGamma_mul_add diagMinusNormal)
    (spinMatrix_normalGamma diagMinusNormal) w ρ M (normalSign_eq_one_or diagMinusNormal_dvd_two)
    (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH ((add_comm 0 H').trans hHo)
    (hΘv (b + ε)) (hΘv b) hε ⟨0, map_zero _⟩ hfix' hfix hH' hgap' hH hgap
    (slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    x x' hx

end MinusReverseFock

section MinusSlabReverse

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {ε : ℤ}
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  {b : ℤ} {v v' : PlaneCylinder S} {H H' : ℤ}

/-- **The reverse reflection rule of the two-class chain along `ℓ₋`** (the case of [QED3]
`eq:slab-operator-rules`, QED3.tex 31a47c5 L1826–1831, third line, `𝔖[Θ G] = 𝔖[G]⋆`, for the
second slab of a chain along `e₁ - e₂` reflected onto the first: the steps `v = b m`,
`v' = (b + ε) m`, `b ≥ 2`, `ε ≥ 0`, the levels at the offsets `0`, `ε`): for a background `τ'`
invariant under the reflection in the plane `b + ε` and a Grassmann insertion `G` of the second
slab (from the level `ε`, class `1`, to the closing level, class `0`) with measurable
coefficients dominated by the slab Gaussian, the slab operator of the first slab with the
reflected insertion `Θ G` is the adjoint of the slab operator of `G` (`dualSlabOp_reflect_of_gap`
from the class `1`). The cells of the level `ε` are carried to their translates by `v`, those of
the level `0` read through `v'` to themselves (`cellMap_planeSlabRefl_of_mem_collarCells`), the
symmetric slab Fock matrices are adjoint (`symSlabFock_diagMinus_reverse`) and the Gram vectors
are exchanged (`lowerGram_eq_upperGram_diagMinusChain`, `upperGram_eq_lowerGram_diagMinusChain`
at the reflected variables, `slabMirrorVar_slabMirrorVar`). -/
theorem dualSlabOp_diagMinus_reflect_reverse (hr : 0 < r) (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (hv : v = b • planeCylinderHom S diagMinusNormal)
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal)
    (hH : H = planeHeight hS v + twoClassOfs ε 1) (hg : twoClassOfs ε 0 < H)
    (hH' : H' = planeHeight hS v' + twoClassOfs ε 0) (hg' : twoClassOfs ε 1 < H')
    (hoH : twoClassOfs ε 1 + H = 2 * (b + ε)) (hHo : H' + twoClassOfs ε 0 = 2 * (b + ε))
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 1)
      H' → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H' ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H' ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 1) H' ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v'
          (twoClassOfs ε 0) D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v'
          (twoClassOfs ε 0) D) :
    dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1 v hH hg τ'
        (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
        (fun _ ↦ 1 / 4)
        (fun D ↦ slabReflectIns diagMinusNormal_dvd_two
          (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
          (diagonal (normalSign diagMinusNormal)) hoH ((add_comm _ H').trans hHo)
          (G (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
            (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))) =
      ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
        (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0 v'
        hH' hg' τ' (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
        (fun _ ↦ 1 / 4) G) := by
  subst hH hH'
  have hv2 : planeHeight hS v' = 2 * (b + ε) := by
    rw [hv']; exact planeHeight_zsmul_diagMinusNormal hS (b + ε)
  have hHo' : planeHeight hS v + ε + ε = 2 * (b + ε) := (add_comm _ _).trans hoH
  refine dualSlabOp_reflect_of_gap (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M
    (twoClassOfs ε) (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε))
    diagMinusNormal_dvd_two hr 1 0 (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) rfl hg' rfl hg hoH hHo
    (by change ε + 2 < planeHeight hS v' + 0; omega)
    (by change (0 : ℤ) + 2 < planeHeight hS v' + ε; omega)
    (fun k x hx ↦ ?_) (fun k x hx ↦ ?_)
    (collarCells_zero_three_diagMinus hS ε) (collarCells_zero_three_diagMinus hS 0)
    τ' τ' (planeRoot hS w ρ M (twoClassOfs ε) 1) (planeSign hS w ρ M (twoClassOfs ε) 0) 1 hGm hκ
    hCG hG _ (fun D ↦ ?_) (fun c D η ↦ ?_) (fun c D η ↦ ?_)
  · have h := cellMap_planeSlabRefl_of_mem_collarCells diagMinusNormal_dvd_two hS (b + ε)
      (o := ε) hx
    rwa [add_sub_cancel_right, ← hv] at h
  · have h := cellMap_planeSlabRefl_of_mem_collarCells diagMinusNormal_dvd_two hS (b + ε)
      (o := 0) hx
    refine ⟨?_, h.2⟩
    rw [hv', cellMap_planeSlabRefl_cellTranslate, h.1, sub_zero, cellTranslate_neg_cellTranslate]
  · rw [Matrix.mul_one, Matrix.mul_one]
    exact symSlabFock_diagMinus_reverse hS hfin r w ρ M hr.ne' hv hv' rfl hg rfl hg' hoH hHo τ' τ'
      τ' hτ' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) D _ _ rfl
  · have h := lowerGram_eq_upperGram_diagMinusChain hS r hv' rfl ((add_comm 0 _).trans hHo)
      ((add_comm _ ε).trans hoH) c (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
        r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D) η
    exact (h.trans (congrArg (fun D' ↦ upperGram (fun i ↦ planeCylinderHom S (Pi.single i 1))
      hfin r c D' η) (slabMirrorVar_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS
        (b + ε)) r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo
          D))).symm
  · have h := upperGram_eq_lowerGram_diagMinusChain hS r hv ((add_comm 0 _).trans hHo) hHo' c
      (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D) η
    exact (h.trans (congrArg (fun D' ↦ lowerGram (fun i ↦ planeCylinderHom S (Pi.single i 1))
      hfin r v ε c D' η) (slabMirrorVar_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS
        (b + ε)) r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo
          D))).symm

end MinusSlabReverse

/-! ### The closing slab of the two-class chain along `ℓ₋` with Grassmann insertions -/

section MinusSeam

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) {b ε : ℤ}
  {v' : PlaneCylinder S} {H' : ℤ}

/-- **The seam gauge from the height `H' - 1` on is `-1` at the upper crossing sites** of the
second slab of the two-class chain along `ℓ₋` (step `v' = (b + ε) m`, closing level `0`: the sites
of key `-1`, at the heights `-1, 0`, translated by `v'` to the heights `H' - 1, H'`). -/
theorem planeSeamGauge_diagMinus_upper (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal)
    (hH' : H' = planeHeight hS v' + 0)
    (z : keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (2 * 0 - 1)) :
    planeSeamGauge hS (H' - 1) (z.1.1.1 + v') = -1 := by
  have hk := two_mul_planeHeight_of_chamberKey hS diagMinusNormal_dvd_two z.1.1
  rw [z.2] at hk
  have hv2 : planeHeight hS v' = 2 * (b + ε) := by
    rw [hv']; exact planeHeight_zsmul_diagMinusNormal hS (b + ε)
  unfold planeSeamGauge
  rw [map_add, hv2, hH', hv2, ite_eq_left_iff]
  intro hc
  exact absurd (by omega) hc

/-- **The seam gauge from the height `H' - 1` on is `1` at the lower crossing sites** of the
second slab of the two-class chain along `ℓ₋` (`b ≥ 2`, `ε ≥ 0`; the sites of key `2ε + 1`, at the
heights `ε, ε + 1`). -/
theorem planeSeamGauge_diagMinus_lower (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal) (hH' : H' = planeHeight hS v' + 0)
    (z : keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (2 * ε + 1)) :
    planeSeamGauge hS (H' - 1) z.1.1.1 = 1 := by
  have hk := two_mul_planeHeight_of_chamberKey hS diagMinusNormal_dvd_two z.1.1
  rw [z.2] at hk
  have hv2 : planeHeight hS v' = 2 * (b + ε) := by
    rw [hv']; exact planeHeight_zsmul_diagMinusNormal hS (b + ε)
  unfold planeSeamGauge
  rw [hH', hv2, ite_eq_right_iff]
  intro hc
  exact absurd hc (by omega)

end MinusSeam

section MinusClosing

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {ε : ℤ}
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  {b : ℤ} {v' : PlaneCylinder S} {H' : ℤ}

/-- **The closing slab of the two-class chain along `ℓ₋` is the second slab** (the closing of
`D'(n/2, n, n)`, closing vector `(n/2) e₋` along the normal): in the background `τ' · dg`, `g` the
seam gauge from the height `H' - 1` on, with the closing parity on the upper Fock states, the dual
slab operator of the second slab (step `v' = (b + ε) m`, class `1` to class `0`) with the insertion
`G'` (`G` with every generator multiplied by `g` at its photon site) is that of `τ'` with the
matrix `1` and the insertion `G`: `g` is trivial at the lower crossing sites
(`planeSeamGauge_diagMinus_lower`) and `-1` at the upper ones (`planeSeamGauge_diagMinus_upper`),
where `diag(-g) = 1` cancels the parity (`dualSlabKernel_mul_gaugeLinkField_fockParity`). -/
theorem dualSlabOp_diagMinus_closing (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal)
    (hH' : H' = planeHeight hS v' + twoClassOfs ε 0) (hg' : twoClassOfs ε 1 < H')
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (G G' : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 1) H' → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
        (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H' ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H' ↦ (planeSeamGauge hS (H' - 1) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H' ↦ (planeSeamGauge hS (H' - 1) z.1.1.1 : ℂ))) (G D)) :
    dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0 v' hH' hg'
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H' - 1)))
        (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) fockParity
        (fun _ ↦ 1 / 4) G' =
      dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0 v' hH' hg' τ'
        (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
        (fun _ ↦ 1 / 4) G := by
  have hhigh (q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) ×ₗ
      Fin 2) :
      -((planeSeamGauge hS (H' - 1) ((ofLex (ofLex q).1).1.1.1.1 + v') : Circle) : ℂ) = 1 := by
    rw [planeSeamGauge_diagMinus_upper hS hv' hH' (ofLex (ofLex q).1).1, Circle.coe_neg,
      Circle.coe_one, neg_neg]
  unfold dualSlabOp
  rw [dualSlabKernel_mul_gaugeLinkField_fockParity (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) diagMinusNormal_dvd_two 1 0 v' hH' hg' τ'
    (planeSeamGauge_eq_one_or hS (H' - 1)) (planeSeamGauge_diagMinus_lower hS hb hε hv' hH')
    (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0)
    (fun _ ↦ 1 / 4) G G' hG]
  simp only [hhigh, fockWeight_one]

/-- **The sheared closing slab of the two-class chain along `ℓ₋` with Grassmann insertions** (the
closing of `C(n)`, closing vector `n e₁ = (n/2) e₋ + d`, `d = (n/2) e₊` of height `0`): in the
background `τ' · dg`, `g` the seam gauge from the height `H' - 1` on, with the closing parity and
the insertion `G'` (`G` with every generator multiplied by `g`), the dual slab operator of the
slab of step `v' + d` (class `1` to class `0`) is `diag(-g) V_d 𝔖[G]`, `𝔖[G]` the slab operator of
the second slab in `τ'` (`dualSlabOp_shear_eq_comp_of_gap`; the weights `√|c|` of the level `0`
are invariant under the translation of its modes, `planeRoot_modeRelabel`). -/
theorem dualSlabOp_diagMinus_shear (hr : 0 < r) (hb : 2 ≤ b) (hε : 0 ≤ ε)
    {d : PlaneCylinder S} (hd : planeHeight hS d = 0)
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal)
    (hH' : H' = planeHeight hS v' + twoClassOfs ε 0)
    (hH'' : H' = planeHeight hS (v' + d) + twoClassOfs ε 0) (hg' : twoClassOfs ε 1 < H')
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    {G G' : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 1) H' → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
        (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H' ×ₗ Fin 2 → ℂ)}
    (hGG' : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H' ↦ (planeSeamGauge hS (H' - 1) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H' ↦ (planeSeamGauge hS (H' - 1) z.1.1.1 : ℂ))) (G D))
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H' ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 1) H' ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v'
          (twoClassOfs ε 0) D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v'
          (twoClassOfs ε 0) D) :
    dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0 (v' + d) hH'' hg'
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H' - 1)))
        (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) fockParity
        (fun _ ↦ 1 / 4) G' =
      dualClosingOp (m := diagMinusNormal) (Sp := Fin 2 ⊕ Fin 2) (planeCylinderHom S) hfin r
          (twoClassOfs ε) hd v' (planeSeamGauge hS (H' - 1)) ∘L
        dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0 v' hH' hg' τ'
          (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
          (fun _ ↦ 1 / 4) G := by
  have hv2 : planeHeight hS v' = 2 * (b + ε) := by
    rw [hv']; exact planeHeight_zsmul_diagMinusNormal hS (b + ε)
  exact dualSlabOp_shear_eq_comp_of_gap (planeCylinderHom S) hfin r (normalGamma diagMinusNormal)
    w ρ M (twoClassOfs ε) hd diagMinusNormal_dvd_two hr (c := 1) (c' := 0) v' hH' hH'' hg'
    (by rw [hH', hv2]; change ε + 2 < 2 * (b + ε) + 0; omega)
    (by rw [hv2]; change (0 : ℤ) + 2 < 2 * (b + ε) + ε; omega) τ'
    (planeSeamGauge_eq_one_or hS (H' - 1)) (planeSeamGauge_diagMinus_lower hS hb hε hv' hH')
    (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε))
    (fun q ↦ planeRoot_modeRelabel hS w ρ M diagMinusNormal_dvd_two hd () q) (fun _ ↦ 1 / 4)
    (fun _ ↦ rfl) hGG' hGm hκ hCG hG

end MinusClosing

/-! ### The trace formula of the two-class chain along `ℓ₋` with Grassmann insertions -/

section MinusTrace

open scoped InnerProductSpace

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  (x₀ : PlaneCylinder S) {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε) {d : PlaneCylinder S}
  (hd : planeHeight hS d = 0) (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

include hb hε hd in
/-- **The trace formula along the two-class chain `ℓ₋` with Grassmann insertions** (reduction of
[QED3] `eq:slab-trace`, QED3.tex 31a47c5 L1836–1841, on a torus of the operation
`C(n) → D'(n/2, n, n)` along `ℓ₋`, L2133–2141, to insertions `G₀`, `G₁` of the two slabs of the
chain `x₀, x₀ + b m, x₀ + (2b + ε) m + d`; the cubic source corollary is in
`DiagonalMinusChessboard`): for a torus `𝕋 = ℤ³ / Γ` of cross-section `S` along `e₁ - e₂` closed
by a
period `g` of minimal height, `[g] = (2b + ε) m + d` on the cylinder (`d` of height `0`), whose
background reads `u₀` on the window of the first slab and `u₁` on that of the second, `w ≥ 0`,
`|ρ| ≤ 1`, insertions `G₀`, `G₁` with measurable coefficients dominated by the slab Gaussians and
an observable `Φ` placing `G₀` on the first slab and `G₁` on the second, in the eigenframe of the
normal, `Z_𝕋[Φ] = Tr (𝔖₁[G₁] 𝔖₀[G₀])` in every countable Hilbert basis of the dual mirror space,
`𝔖₁` with the closing parity (`chamberFunctional_eq_tsum_inner_dual_of_step`). -/
theorem chamberFunctional_diagMinus_eq_tsum_inner
    (hΓS : ∀ v ∈ Γ, diagMinusNormal ⬝ᵥ v = 0 → v ∈ S) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) {g : Fin 3 → ℤ} (hg : g ∈ Γ)
    (hgΓ : ∀ γ ∈ Γ, diagMinusNormal ⬝ᵥ g ∣ diagMinusNormal ⬝ᵥ γ)
    (hgd : planeCylinderHom S g = (2 * b + ε) • planeCylinderHom S diagMinusNormal + d)
    {v₁ : PlaneCylinder S} (hv₁ : v₁ = (b + ε) • planeCylinderHom S diagMinusNormal + d)
    {H₀ H₁ : ℤ}
    (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hg₀ : twoClassOfs ε 0 < H₀)
    (hH₁ : H₁ = planeHeight hS v₁ + twoClassOfs ε 0) (hg₁ : twoClassOfs ε 1 < H₁)
    (u₀ u₁ : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hu₀ : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      (twoClassOfs ε 0) H₀ 1, readLinkField (planeProj hSΓ) x₀ τ c = u₀ c)
    (hu₁ : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      (twoClassOfs ε 1) H₁ 1, readLinkField (planeProj hSΓ)
        (x₀ + b • planeCylinderHom S diagMinusNormal) τ c = u₁ c)
    {G₀ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 0)
      H₀ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 0) H₀ ×ₗ Fin 2 → ℂ)}
    {G₁ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 1)
      H₁ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ×ₗ Fin 2 → ℂ)}
    (hG₀m : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G₀ D) K)
    (hG₁m : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G₁ D) K)
    {κ CG₀ CG₁ : ℝ} (hκ : 0 < κ) (hCG₀ : 0 ≤ CG₀) (hCG₁ : 0 ≤ CG₁)
    (hG₀ : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr (G₀ D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D ≤
        CG₀ * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D)
    (hG₁ : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr (G₁ D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v₁
          (twoClassOfs ε 0) D ≤
        CG₁ * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v₁
          (twoClassOfs ε 0) D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj hSΓ) x₀ y.1.1, y.1.2)))
          (G₀ (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 x₀
            (twoClassOfs ε 0) H₀ (A, z))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj hSΓ)
              (x₀ + b • planeCylinderHom S diagMinusNormal) y.1.1, y.1.2)))
          (G₁ (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (x₀ + b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) H₁ (A, z))))
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' Γ) (normalGamma diagMinusNormal) w ρ M τ r Φ =
      ∑' i, ⟪B i, (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0 v₁ hH₁ hg₁ u₁
          (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0)
          fockParity (fun _ ↦ 1 / 4) G₁ *
        dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀ u₀
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) G₀) (B i)⟫_ℂ := by
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ diagMinusNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 hv.2⟩
  have hlast : diagMinusChain x₀ b ε d (Fin.last (0 + 2)) - diagMinusChain x₀ b ε d 0 =
      planeCylinderHom S g := by
    rw [diagMinusChain_last_sub, hgd]
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (diagMinusChain x₀ b ε d
      (Fin.last (0 + 2)) - diagMinusChain x₀ b ε d 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (diagMinusChain x₀ b ε d (Fin.last (0 + 2)) -
      diagMinusChain x₀ b ε d 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  -- the slab data of the chain
  let vs : Fin (0 + 2) → PlaneCylinder S := ![b • planeCylinderHom S diagMinusNormal, v₁]
  let Hs : Fin (0 + 2) → ℤ := ![H₀, H₁]
  have hvs : ∀ l : Fin (0 + 2), diagMinusChain x₀ b ε d l.succ -
      diagMinusChain x₀ b ε d l.castSucc = vs l := fun l ↦ by
    fin_cases l
    · exact diagMinusChain_one_sub x₀ b ε d
    · exact (diagMinusChain_two_sub x₀ b ε d).trans hv₁.symm
  have hHs : ∀ l : Fin (0 + 2), Hs l = planeHeight hS (vs l) +
      twoClassOfs ε (twoClass (finRotate (0 + 2) l).castSucc) := fun l ↦ by
    fin_cases l
    · exact hH₀
    · exact hH₁
  have hHg : ∀ l : Fin (0 + 2), twoClassOfs ε (twoClass l.castSucc) < Hs l := fun l ↦ by
    fin_cases l
    · exact hg₀
    · exact hg₁
  let mot : Fin (0 + 2) → Type _ := fun l ↦ SlabCellVar
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε (twoClass l.castSucc)) (Hs l) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε (twoClass l.castSucc))
          (Hs l) ×ₗ Fin 2 → ℂ)
  let G : (l : Fin (0 + 2)) → mot l :=
    Fin.cons (α := mot) G₀ (Fin.cons (α := fun j : Fin (0 + 1) ↦ mot j.succ) G₁ fun i ↦ Fin.elim0 i)
  have key := chamberFunctional_eq_tsum_inner_dual_of_step (planeCylinderHom S) (planeProj hSΓ)
    hfin r (twoClassOfs ε) (q := twoClass) (normalGamma diagMinusNormal) w ρ M τ
    (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε)) hr
    diagMinusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagMinusNormal_dvd_two) (surjective_planeProj _) hker hπ
    rfl (diagMinusChain_gap x₀ hb hε hd) (fun l ↦ slabCross_diagMinus hS w ρ M hw hρ ε _ _ _)
    (fun _ ↦ 1 / 4) vs Hs hvs hHs hHg ![u₀, u₁]
    (fun l ↦ by
      fin_cases l
      · exact hu₀
      · exact hu₁)
    (G := G)
    (fun l ↦ by
      fin_cases l
      · exact hG₀m
      · exact hG₁m)
    hκ (add_nonneg hCG₀ hCG₁)
    (fun l D K ↦ by
      fin_cases l
      · exact (hG₀ D K).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCG₁)
          (slabGauss_nonneg (r := r) κ (v := b • planeCylinderHom S diagMinusNormal)
            (o' := twoClassOfs ε 1) D))
      · exact (hG₁ D K).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCG₀)
          (slabGauss_nonneg (r := r) κ (v := v₁) (o' := twoClassOfs ε 0) D)))
    (Φ := Φ) (fun A z ↦ (hΦ A z).trans (by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
        List.prod_nil, mul_one]
      rfl)) B
  refine key.trans (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪B i, T (B i)⟫_ℂ) ?_)
  refine (congrArg List.prod List.ofFn_succ).trans (List.prod_cons.trans ?_)
  refine congrArg₂ (· * ·) rfl ?_
  refine (congrArg List.prod List.ofFn_succ).trans (List.prod_cons.trans ?_)
  exact (congrArg _ (congrArg List.prod List.ofFn_zero)).trans (mul_one _)

end MinusTrace

/-! ### The Hölder step of two slabs closed by a unitary -/

section TwoSlabHolder

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The cycle of two Hilbert–Schmidt slab operators closed by a unitary** (the Hölder step of
[QED3] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988, for a chain of two slabs):
`|tr (U T₁ T₀)|² ≤ |tr (T₀⋆ T₀)| |tr (T₁ T₁⋆)|` in every Hilbert basis
(`ContinuousLinearMap.norm_tsum_inner_unitary_mul_prod_ofFn_pow_le` at `N = 1`, the cyclicity
`ContinuousLinearMap.tsum_inner_comp_apply_comm` of the trace of `T₁ T₁⋆`). -/
theorem _root_.ContinuousLinearMap.norm_tsum_inner_unitary_comp_mul_sq_le {ι : Type*}
    (B : HilbertBasis ι ℂ E) {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) {T₀ T₁ : E →L[ℂ] E}
    (h₀ : ∑' i, ‖T₀ (B i)‖ₑ ^ 2 ≠ ⊤) (h₁ : ∑' i, ‖T₁ (B i)‖ₑ ^ 2 ≠ ⊤) :
    ‖∑' i, ⟪B i, ((U ∘L T₁) * T₀) (B i)⟫_ℂ‖ ^ 2 ≤
      ‖∑' i, ⟪B i, (ContinuousLinearMap.adjoint T₀ * T₀) (B i)⟫_ℂ‖ *
        ‖∑' i, ⟪B i, (T₁ * ContinuousLinearMap.adjoint T₁) (B i)⟫_ℂ‖ := by
  have key := ContinuousLinearMap.norm_tsum_inner_unitary_mul_prod_ofFn_pow_le B ⟨U, hU⟩ 1
    ![T₁, T₀] (fun j ↦ by
      fin_cases j
      · exact h₁
      · exact h₀)
  have hprod : (List.ofFn ![T₁, T₀]).prod = T₁ * T₀ := by
    simp [List.ofFn_succ]
  have ha : ∑' i, ‖ContinuousLinearMap.adjoint T₁ (B i)‖ₑ ^ 2 ≠ ⊤ := by
    rw [← ContinuousLinearMap.tsum_enorm_apply_sq_eq_adjoint T₁ B B]
    exact h₁
  have hcyc : ∑' i, ⟪B i, (T₁ * ContinuousLinearMap.adjoint T₁) (B i)⟫_ℂ =
      ∑' i, ⟪B i, (ContinuousLinearMap.adjoint T₁ * T₁) (B i)⟫_ℂ :=
    ContinuousLinearMap.tsum_inner_comp_apply_comm B B h₁ ha
  have e : (U ∘L T₁) * T₀ = ((⟨U, hU⟩ : unitary (E →L[ℂ] E)) : E →L[ℂ] E) *
      (List.ofFn ![T₁, T₀]).prod := by
    rw [hprod]
    exact mul_assoc U T₁ T₀
  rw [e, hcyc]
  exact key.trans_eq (by simp [Fin.prod_univ_succ, mul_comm])

end TwoSlabHolder

/-! ### Weighted bounds through a mirror -/

section MirrorBound

/-- **Weighted coefficient bounds pass through a change of variables and a semilinear map**: if
`‖(G D)_S‖ W D ≤ C_G Γ D` and the variables `μ` carry the weights `W', Γ'` to `W, Γ`, then
`‖(f (G (μ D)))_K‖ W' D ≤ C Γ' D` for some `C ≥ 0`
(`ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le`; for the reflected insertions
`Θ (G ∘ μ)` of a mirror slab, `μ = slabMirrorVar`, `slabWeight_slabMirrorVar`,
`slabGauss_slabMirrorVar`). -/
theorem _root_.ExteriorAlgebra.exists_norm_repr_semilinearMap_comp_mul_le {V V' I J : Type*}
    [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (f : ExteriorAlgebra ℂ (I → ℂ) →ₛₗ[σ] ExteriorAlgebra ℂ (J → ℂ)) {μ : V' → V}
    {W Γ : V → ℝ} {W' Γ' : V' → ℝ} (hW0 : ∀ D, 0 ≤ W D) (hW : ∀ D, W (μ D) = W' D)
    (hΓ : ∀ D, Γ (μ D) = Γ' D) {G : V → ExteriorAlgebra ℂ (I → ℂ)} {CG : ℝ} (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (G D) K‖ * W D ≤ CG * Γ D) :
    ∃ C, 0 ≤ C ∧ ∀ D K,
      ‖(Pi.basisFun ℂ J).ExteriorAlgebra.repr (f (G (μ D))) K‖ * W' D ≤ C * Γ' D := by
  obtain ⟨Cf, hCf0, hCf⟩ := ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le f
  refine ⟨Cf * CG, mul_nonneg hCf0 hCG, fun D K ↦ ?_⟩
  have h := hCf (G (μ D)) (hW0 (μ D)) (fun S ↦ hG (μ D) S) K
  rw [hW, hΓ, ← mul_assoc] at h
  exact h

end MirrorBound

/-! ### The reads of the background of `D'(n/2, n, n)` on the two slabs along `ℓ₋` -/

section MinusReads

variable {n k : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (k : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) {b ε : ℤ} {H₀ H₁ : ℤ}
  (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
  (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)

include hSec in
/-- **The common cross-section of `D'(k, n, n)` and `C(n)` along `ℓ₋` lies in `C(n)`** (`n = 2k`;
the witness of the hypothesis `S ≤ C(n)` of `norm_chamberFunctional_cubicTorus_diagMinus_sq_le`):
`D'(k, n, n) ∩ {x₁ = x₂}` and `C(n) ∩ {x₁ = x₂}` are both `⟨n e₊, n e₃⟩`
(`isSection_diagTorus_diagMinus`). -/
theorem le_cubicTorus_of_isSection_diagTorus_diagMinus (hn : n = 2 * k) :
    S ≤ cubicTorus (n : ℤ) := by
  have hnk : (n : ℤ) = 2 * (k : ℤ) := by rw [hn]; push_cast; ring
  refine le_of_isSection (m := diagMinusNormal) (fun v ↦ ?_)
  have h1 := isSection_diagTorus_diagMinus (k : ℤ) v
  rw [mem_planeSection, ← hnk] at h1
  exact (hSec v).trans h1.symm

include hSec hH₀ hH₁ in
/-- **The reads of the background of `D'(k, n, n)` on the two slabs along `ℓ₋`** (`k = 2b + ε`,
`b ≥ 2`, `ε ≥ 0`): from `[e₁]` the background of the characters `-1`, `+1`, `-1` on `k e₋`,
`n e₊`, `n e₃` reads the transverse seam `τ'` on the window of the first slab and `τ' · dg` on
that of the second, `g` the seam gauge from the height `H₁ - 1` on
(`readLinkField_diagCoordSeam_diagMinus_low`, `_high`). -/
theorem readLinkField_diagTorusBackground_diagMinus (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (hk : (k : ℤ) = 2 * b + ε) :
    (∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
        (twoClassOfs ε 0) H₀ 1,
      readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
          (diagTorusBackground k n n 1 0 1) c =
        readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) c) ∧
    ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
        (twoClassOfs ε 1) H₁ 1,
      readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1) +
          b • planeCylinderHom S diagMinusNormal) (diagTorusBackground k n n 1 0 1) c =
        (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) *
            gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H₁ - 1))) c := by
  have hSΓ := le_of_isSection hSec
  have hv2 := planeHeight_zsmul_diagMinusNormal hS b
  have hv2' := planeHeight_zsmul_diagMinusNormal hS (b + ε)
  have hH₀' : H₀ = 2 * b + ε := hH₀.trans (by rw [hv2]; rfl)
  have hH₁' : H₁ = 2 * (b + ε) := hH₁.trans (by rw [hv2']; exact add_zero _)
  have hτD : diagTorusBackground k n n 1 0 1 =
      diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus k n n) *
        axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n) := by
    simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
  have htrD : readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1) +
      b • planeCylinderHom S diagMinusNormal) (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) =
      readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) := by
    rw [← map_zsmul]
    exact readLinkField_add_planeCylinderHom hSΓ
      (fun x ν ↦ axisCoordSeam_linkEquiv_add _ x (by simp [diagMinusNormal]) ν) _
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hτD]
    change readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1))
        (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus k n n)) c *
      readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) c = _
    rw [readLinkField_diagCoordSeam_diagMinus_low hS hSΓ _ (by omega) hc, one_mul]
  · rw [hτD]
    change readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1) +
        b • planeCylinderHom S diagMinusNormal) (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus k n n))
          c *
      readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1) +
        b • planeCylinderHom S diagMinusNormal) (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n))
          c = _
    rw [htrD, readLinkField_diagCoordSeam_diagMinus_high hS hSΓ _ (by omega) hε (by omega) hc]
    exact mul_comm _ _

end MinusReads

/-! ### The fold traces of `D'(n/2, n, n)` along `ℓ₋` with Grassmann insertions -/

section MinusFoldTrace

open scoped InnerProductSpace

variable {n k : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (k : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq (PlaneCylinder S)]
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ j, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) j)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  {b ε : ℤ} {H₀ H₁ : ℤ}
  (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
  (hg₀ : twoClassOfs ε 0 < H₀)
  (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
  (hg₁ : twoClassOfs ε 1 < H₁)
  (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε)) (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε))
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

include hSec hH₁ hg₁ in
/-- **The folded partition function of `D'(k, n, n)` along `ℓ₋` for an insertion of the first
slab is a Schatten norm** (reduction of the first line of [QED3] `prop:slab-fold-holder`,
QED3.tex 31a47c5 L1950–1988, on the straightened torus `D'(n/2, n, n)` of the operation
`C(n) → D'(n/2, n, n)` along `ℓ₋`, L2133–2141, to an insertion `G` of the first slab of the
two-class chain `[e₁] + (0, b m, (2b + ε) m)`, `n = 2k`, `k = 2b + ε`, `b ≥ 2`, `ε ∈ {0, 1}`;
the cubic source corollary is in `DiagonalMinusChessboard`): for `w ≥ 0`, `|ρ| ≤ 1`, an insertion
`G` with measurable coefficients dominated by the slab Gaussian and an observable `Ψ` placing `G`
on the first slab and its reflection `Θ (G ∘ μ)` in the plane `b + ε` on the second (the seam gauge
from `H₁ - 1` on its generators), in the eigenframe of the normal, `Z_{D'}[Ψ] = Tr (𝔖[G]⋆ 𝔖[G])`
in every countable Hilbert basis of the dual mirror space
(`chamberFunctional_diagMinus_eq_tsum_inner`, `dualSlabOp_diagMinus_closing`,
`dualSlabOp_diagMinus_reflect`). -/
theorem chamberFunctional_diagTorus_diagMinus_fold_eq_tsum_inner (hn : n = 2 * k) (hb : 2 ≤ b)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hk : (k : ℤ) = 2 * b + ε) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 0)
      H₀ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 0) H₀ ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D)
    {Ψ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ))) (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (G (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (slabReflectIns diagMinusNormal_dvd_two
              (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
              (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
              (diagonal (normalSign diagMinusNormal)) hoH ((add_comm _ H₀).trans hHo)
              (G (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
                (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo
                (readSlab (planeProj (le_of_isSection hSec))
                  (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
                  (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
                  (twoClassOfs ε 1) H₁ (A, z)))))))
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (normalGamma diagMinusNormal) w ρ M (diagTorusBackground k n n 1 0 1) r Ψ =
      ∑' i, ⟪B i, (ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) G) *
        dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) G) (B i)⟫_ℂ := by
  have hSΓ := le_of_isSection hSec
  have hnk : (n : ℤ) = 2 * (k : ℤ) := by rw [hn]; push_cast; ring
  have hv2 := planeHeight_zsmul_diagMinusNormal hS b
  have hH₀' : H₀ = 2 * b + ε := hH₀.trans (by rw [hv2]; rfl)
  have hτ' := reflectLinkField_planeSlabRefl_axisCoordSeam_diagMinus hS hSΓ
    (dvd_two_of_mem_diagTorus k n n) (b + ε) (planeCylinderHom S (Pi.single 0 1))
  have hreads := readLinkField_diagTorusBackground_diagMinus hSec hS hfin hH₀ hH₁ hb hε hk
  have hclD := closing_diagTorus_diagMinus (k : ℤ)
  rw [← hnk] at hclD
  have hgD : planeCylinderHom S ![(k : ℤ), -k, 0] =
      (2 * b + ε) • planeCylinderHom S diagMinusNormal + 0 := by
    rw [add_zero, ← map_zsmul]
    congr 1
    funext i
    fin_cases i <;> simp [diagMinusNormal] <;> omega
  -- the bounds of the reflected insertion `g · Θ (G ∘ μ)` of the second slab
  refine (exists_semilinearMap_eq_slabReflectIns diagMinusNormal_dvd_two
    (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
    (diagonal (normalSign diagMinusNormal)) hoH ((add_comm _ H₀).trans hHo)).elim fun fΘ hfΘ ↦ ?_
  have hW : ∀ D, slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
      (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1)
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D) =
      slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
        ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D := fun D ↦
    slabWeight_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) le_rfl hH₀ hH₁ hoH hHo
      (by rw [hv2]; change (0 : ℤ) ≤ 2 * b + ε; omega)
      (fun c hc ↦ by simp [collarCells_zero_two_diagMinus hS] at hc)
      (fun c hc ↦ by simp [collarCells_zero_two_diagMinus hS] at hc)
      (collarCells_zero_three_diagMinus hS _) (collarCells_zero_three_diagMinus hS _) D
  have hΓ : ∀ D, slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
      (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1)
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D) =
      slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
        ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D := fun D ↦
    slabGauss_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) le_rfl κ hoH hHo
      (collarCells_zero_two_diagMinus hS _) (collarCells_zero_two_diagMinus hS _) D
  refine (ExteriorAlgebra.exists_norm_repr_semilinearMap_comp_mul_le fΘ
    (fun D ↦ slabWeight_nonneg (r := r) _ D) hW hΓ hCG hG).elim fun C₁ hC₁ ↦ ?_
  refine (ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
    (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))).toLinearMap).elim
    fun C₂ hC₂ ↦ ?_
  have key := chamberFunctional_diagMinus_eq_tsum_inner hS hSΓ hfin r w ρ M
    (planeCylinderHom S (Pi.single 0 1)) hb hε (map_zero (planeHeight hS))
    (diagTorusBackground k n n 1 0 1) (fun v hv h0 ↦ (hSec v).2 ⟨hv, h0⟩) hr hw hρ hclD.1
    hclD.2 hgD (add_zero _).symm hH₀ hg₀ hH₁ hg₁ _ _ hreads.1 hreads.2 (G₀ := G)
    (G₁ := fun D ↦ ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
      (slabReflectIns diagMinusNormal_dvd_two
        (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
        (diagonal (normalSign diagMinusNormal)) hoH ((add_comm _ H₀).trans hHo)
        (G (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))))
    hGm (fun K ↦ by
      have h := ExteriorAlgebra.measurable_repr_semilinearMap measurable_id
        (ExteriorAlgebra.map (pairMap
          (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
          (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))).toLinearMap
        (fun S' ↦ ExteriorAlgebra.measurable_repr_semilinearMap Complex.continuous_conj.measurable
          fΘ (fun S'' ↦ (hGm S'').comp (measurable_slabMirrorVar
            (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
            (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo)) S') K
      rw [hfΘ] at h
      exact h)
    hκ hCG (mul_nonneg hC₂.1 hC₁.1) hG (fun D K ↦ by
      have h := hC₂.2 (fΘ (G (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)))
        (slabWeight_nonneg (r := r) _ D) (fun S' ↦ hC₁.2 D S') K
      rw [hfΘ, ← mul_assoc] at h
      exact h) hΨ B
  let 𝔖₀ := dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
    (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
    (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
      (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)))
    (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
    (fun _ ↦ 1 / 4) G
  refine key.trans (congrArg (fun T ↦ ∑' i, ⟪B i, (T * 𝔖₀) (B i)⟫_ℂ) ?_)
  exact (dualSlabOp_diagMinus_closing hS hfin r w ρ M hb hε rfl hH₁ hg₁ _ _ _ fun _ ↦ rfl).trans
    (dualSlabOp_diagMinus_reflect hS hfin r w ρ M hr hb hε hε1 rfl rfl hH₀ hg₀ hH₁ hg₁ hoH hHo
      _ hτ' hGm hκ hCG hG)

include hSec hH₀ hg₀ in
/-- **The folded partition function of `D'(k, n, n)` along `ℓ₋` for an insertion of the second
slab is a Schatten norm** (reduction of the first line of [QED3] `prop:slab-fold-holder`,
QED3.tex 31a47c5 L1950–1988, on the straightened torus `D'(n/2, n, n)` of the operation
`C(n) → D'(n/2, n, n)` along `ℓ₋`, L2133–2141, to an insertion `G` of the second slab of the
two-class chain `[e₁] + (0, b m, (2b + ε) m)`, `n = 2k`, `k = 2b + ε`, `b ≥ 2`, `ε ≥ 0`; the
cubic source corollary is in `DiagonalMinusChessboard`): for `w ≥ 0`, `|ρ| ≤ 1`, an insertion
`G` with measurable coefficients dominated by the slab Gaussian and an observable `Ψ` placing its
reflection `Θ (G ∘ μ)` in the plane `b + ε` on the first slab and `G` on the second (the seam
gauge from `H₁ - 1` on its generators), in the eigenframe of the normal,
`Z_{D'}[Ψ] = Tr (𝔖[G] 𝔖[G]⋆)` in every countable Hilbert basis of the dual mirror space
(`chamberFunctional_diagMinus_eq_tsum_inner`, `dualSlabOp_diagMinus_closing`,
`dualSlabOp_diagMinus_reflect_reverse`). -/
theorem chamberFunctional_diagTorus_diagMinus_fold_reverse_eq_tsum_inner (hn : n = 2 * k)
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hk : (k : ℤ) = 2 * b + ε) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 1)
      H₁ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D)
    {Ψ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ))) (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (slabReflectIns diagMinusNormal_dvd_two
            (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
            (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
            (diagonal (normalSign diagMinusNormal)) ((add_comm _ H₀).trans hHo) hoH
            (G (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
              (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
              ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH)
              (readSlab (planeProj (le_of_isSection hSec))
                (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
                (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (G (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
              (twoClassOfs ε 1) H₁ (A, z)))))
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (normalGamma diagMinusNormal) w ρ M (diagTorusBackground k n n 1 0 1) r Ψ =
      ∑' i, ⟪B i, (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0
          ((b + ε) • planeCylinderHom S diagMinusNormal) hH₁ hg₁
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
          (fun _ ↦ 1 / 4) G *
        ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0
          ((b + ε) • planeCylinderHom S diagMinusNormal) hH₁ hg₁
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
          (fun _ ↦ 1 / 4) G)) (B i)⟫_ℂ := by
  have hSΓ := le_of_isSection hSec
  have hnk : (n : ℤ) = 2 * (k : ℤ) := by rw [hn]; push_cast; ring
  have hv2' := planeHeight_zsmul_diagMinusNormal hS (b + ε)
  have hH₁' : H₁ = 2 * (b + ε) := hH₁.trans (by rw [hv2']; exact add_zero _)
  have hτ' := reflectLinkField_planeSlabRefl_axisCoordSeam_diagMinus hS hSΓ
    (dvd_two_of_mem_diagTorus k n n) (b + ε) (planeCylinderHom S (Pi.single 0 1))
  have hreads := readLinkField_diagTorusBackground_diagMinus hSec hS hfin hH₀ hH₁ hb hε hk
  have hclD := closing_diagTorus_diagMinus (k : ℤ)
  rw [← hnk] at hclD
  have hgD : planeCylinderHom S ![(k : ℤ), -k, 0] =
      (2 * b + ε) • planeCylinderHom S diagMinusNormal + 0 := by
    rw [add_zero, ← map_zsmul]
    congr 1
    funext i
    fin_cases i <;> simp [diagMinusNormal] <;> omega
  -- the bounds of the reflected insertion `Θ (G ∘ μ)` of the first slab
  refine (exists_semilinearMap_eq_slabReflectIns diagMinusNormal_dvd_two
    (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
    (diagonal (normalSign diagMinusNormal)) ((add_comm _ H₀).trans hHo) hoH).elim
    fun fΘ hfΘ ↦ ?_
  have hW : ∀ D, slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
      ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0)
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
          ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH) D) =
      slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
        (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D := fun D ↦
    slabWeight_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) le_rfl hH₁ hH₀
      ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH)
      (by rw [hv2']; change ε ≤ 2 * (b + ε) + 0; omega)
      (fun c hc ↦ by simp [collarCells_zero_two_diagMinus hS] at hc)
      (fun c hc ↦ by simp [collarCells_zero_two_diagMinus hS] at hc)
      (collarCells_zero_three_diagMinus hS _) (collarCells_zero_three_diagMinus hS _) D
  have hΓ : ∀ D, slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
      ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0)
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
          ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH) D) =
      slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
        (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D := fun D ↦
    slabGauss_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) le_rfl κ
      ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH)
      (collarCells_zero_two_diagMinus hS _) (collarCells_zero_two_diagMinus hS _) D
  refine (ExteriorAlgebra.exists_norm_repr_semilinearMap_comp_mul_le fΘ
    (fun D ↦ slabWeight_nonneg (r := r) _ D) hW hΓ hCG hG).elim fun C₁ hC₁ ↦ ?_
  rw [hfΘ] at hC₁
  -- the bounds of the gauged insertion of the second slab
  refine (ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
    (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))).toLinearMap).elim
    fun C₂ hC₂ ↦ ?_
  have key := chamberFunctional_diagMinus_eq_tsum_inner hS hSΓ hfin r w ρ M
    (planeCylinderHom S (Pi.single 0 1)) hb hε (map_zero (planeHeight hS))
    (diagTorusBackground k n n 1 0 1) (fun v hv h0 ↦ (hSec v).2 ⟨hv, h0⟩) hr hw hρ hclD.1
    hclD.2 hgD (add_zero _).symm hH₀ hg₀ hH₁ hg₁ _ _ hreads.1 hreads.2
    (G₀ := fun D ↦ slabReflectIns diagMinusNormal_dvd_two
      (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
      (diagonal (normalSign diagMinusNormal)) ((add_comm _ H₀).trans hHo) hoH
      (G (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
        ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH) D)))
    (G₁ := fun D ↦ ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))) (G D))
    (fun K ↦ by
      have h := ExteriorAlgebra.measurable_repr_semilinearMap Complex.continuous_conj.measurable fΘ
        (fun S'' ↦ (hGm S'').comp (measurable_slabMirrorVar
          (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
          ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH))) K
      rw [hfΘ] at h
      exact h)
    (fun K ↦ ExteriorAlgebra.measurable_repr_semilinearMap measurable_id
      (ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
          (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
          (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))).toLinearMap
      hGm K)
    hκ hC₁.1 (mul_nonneg hC₂.1 hCG) (fun D K ↦ by exact hC₁.2 D K)
    (fun D K ↦ by
      have h := hC₂.2 (G D) (slabWeight_nonneg (r := r) _ D) (fun S' ↦ hG D S') K
      rw [← mul_assoc] at h
      exact h) hΨ B
  refine key.trans (congrArg₂ (fun T T' ↦ ∑' i, ⟪B i, (T * T') (B i)⟫_ℂ)
    (dualSlabOp_diagMinus_closing hS hfin r w ρ M hb hε rfl hH₁ hg₁ _ _ _ fun _ ↦ rfl) ?_)
  exact dualSlabOp_diagMinus_reflect_reverse hS hfin r w ρ M hr hb hε rfl rfl hH₀ hg₀ hH₁ hg₁
    ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH) _ hτ' hGm hκ hCG hG

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))] in
include hSec in
/-- **The trace formula of `C(n)` along `ℓ₋` with Grassmann insertions** (reduction of [QED3]
`eq:slab-trace`, QED3.tex 31a47c5 L1836–1841, on the torus `C(n)` of the operation
`C(n) → D'(n/2, n, n)` along `ℓ₋`, L2133–2141, whose closing vector `n e₁ = (n/2) e₋ + d`,
`d = (n/2) e₊`, is sheared, to insertions `F₀`, `F₁` of the two slabs of the two-class chain
`[e₁] + (0, b m, (2b + ε) m + d)`, `n = 2k`, `k = 2b + ε`, `b ≥ 2`, `ε ≥ 0`; the cubic source
corollary is in `DiagonalMinusChessboard`): in the background of `C(n)` gauged to the diagonal seam
(`cubicBackground_mul_cubicDiagGauge`), for `w ≥ 0`, `|ρ| ≤ 1`, insertions with measurable
coefficients dominated by the slab Gaussians and an observable `Φ` placing `F₀` on the first slab
and `F₁` on the second (the seam gauge from `H₁ - 1` on its generators), in the eigenframe of the
normal, `Z_{C(n)}[Φ] = Tr (U 𝔖₁[F₁] 𝔖₀[F₀])` in every countable Hilbert basis of the dual mirror
space, `U` unitary (`dualClosingOp`, the translation by `d` with the weights `-g`), `𝔖₀`, `𝔖₁` the
slab operators of `D'(n/2, n, n)` (`chamberFunctional_diagMinus_eq_tsum_inner`,
`dualSlabOp_diagMinus_shear`). -/
theorem exists_chamberFunctional_cubicTorus_diagMinus_eq_tsum_inner
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (hSΛ : S ≤ cubicTorus (n : ℤ)) (hn : n = 2 * k) (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (hk : (k : ℤ) = 2 * b + ε) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {F₀ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 0)
      H₀ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 0) H₀ ×ₗ Fin 2 → ℂ)}
    {F₁ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 1)
      H₁ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ×ₗ Fin 2 → ℂ)}
    (hF₀m : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (F₀ D) K)
    (hF₁m : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (F₁ D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF₀ : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr (F₀ D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D)
    (hF₁ : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr (F₁ D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1))
        (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj hSΛ)
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (F₀ (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj hSΛ)
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (F₁ (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
              (twoClassOfs ε 1) H₁ (A, z)))))
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    ∃ U ∈ unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
        (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
          (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))) →L[ℂ]
        Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
          (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
            (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))))),
      chamberFunctional (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (normalGamma diagMinusNormal) w
          ρ M (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2)) r
          Φ =
        ∑' i, ⟪B i, ((U ∘L dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
            (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 1 0
            ((b + ε) • planeCylinderHom S diagMinusNormal) hH₁ hg₁
            (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
              (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)))
            (planeSign hS w ρ M (twoClassOfs ε) 1) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
            (fun _ ↦ 1 / 4) F₁) *
          dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
            (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
            (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
            (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
              (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)))
            (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
            (fun _ ↦ 1 / 4) F₀) (B i)⟫_ℂ := by
  have : NeZero n := ⟨by omega⟩
  have hSΓ := le_of_isSection hSec
  have hnk : (n : ℤ) = 2 * (k : ℤ) := by rw [hn]; push_cast; ring
  have hSecC : ∀ v, v ∈ S ↔ v ∈ cubicTorus (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 := fun v ↦ by
    have h1 := isSection_diagTorus_diagMinus (k : ℤ) v
    rw [mem_planeSection, ← hnk] at h1
    exact (hSec v).trans h1.symm
  have hv2 := planeHeight_zsmul_diagMinusNormal hS b
  have hv2' := planeHeight_zsmul_diagMinusNormal hS (b + ε)
  have hH₀' : H₀ = 2 * b + ε := hH₀.trans (by rw [hv2]; rfl)
  have hH₁' : H₁ = 2 * (b + ε) := hH₁.trans (by rw [hv2']; exact add_zero _)
  -- the shear `d = (n/2) e₊` and the closing vector `n e₁`
  have hd : planeHeight hS (planeCylinderHom S ![(k : ℤ), k, 0]) = 0 := by
    rw [planeHeight_planeCylinderHom_diagMinus]
    simp
  have hH₁'' : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal +
      planeCylinderHom S ![(k : ℤ), k, 0]) + twoClassOfs ε 0 := by
    rw [map_add, hd, add_zero]
    exact hH₁
  have hclC := closing_cubicTorus_diagMinus (k : ℤ)
  rw [← hnk] at hclC
  have hgC : planeCylinderHom S ![(n : ℤ), 0, 0] =
      (2 * b + ε) • planeCylinderHom S diagMinusNormal + planeCylinderHom S ![(k : ℤ), k, 0] := by
    rw [← map_zsmul, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [diagMinusNormal] <;> omega
  -- the transverse seam and the reads of the gauged background of `C(n)`
  have hτ'C : readLinkField (planeProj hSΛ) (planeCylinderHom S (Pi.single 0 1))
      (axisCoordSeam 2 (cubicTorus_dvd n 2)) = readLinkField (planeProj hSΓ)
        (planeCylinderHom S (Pi.single 0 1)) (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) :=
    readLinkField_axisCoordSeam_eq hSΛ hSΓ _ _ _
  have htrC : readLinkField (planeProj hSΛ) (planeCylinderHom S (Pi.single 0 1) +
      b • planeCylinderHom S diagMinusNormal) (axisCoordSeam 2 (cubicTorus_dvd n 2)) =
      readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) := by
    rw [← map_zsmul, ← hτ'C]
    exact readLinkField_add_planeCylinderHom hSΛ
      (fun x ν ↦ axisCoordSeam_linkEquiv_add _ x (by simp [diagMinusNormal]) ν) _
  have hu₀ : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      (twoClassOfs ε 0) H₀ 1, readLinkField (planeProj hSΛ) (planeCylinderHom S (Pi.single 0 1))
        (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2)) c =
      readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) c := fun c hc ↦ by
    change readLinkField (planeProj hSΛ) (planeCylinderHom S (Pi.single 0 1))
        (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn)) c *
      readLinkField (planeProj hSΛ) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (cubicTorus_dvd n 2)) c = _
    rw [hτ'C, readLinkField_diagCoordSeam_diagMinus_low hS hSΛ _ (by omega) hc, one_mul]
  have hu₁ : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      (twoClassOfs ε 1) H₁ 1, readLinkField (planeProj hSΛ) (planeCylinderHom S (Pi.single 0 1) +
        b • planeCylinderHom S diagMinusNormal)
        (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2)) c =
      (readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) *
          gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H₁ - 1))) c := fun c hc ↦ by
    change readLinkField (planeProj hSΛ) (planeCylinderHom S (Pi.single 0 1) +
        b • planeCylinderHom S diagMinusNormal) (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn)) c *
      readLinkField (planeProj hSΛ) (planeCylinderHom S (Pi.single 0 1) +
        b • planeCylinderHom S diagMinusNormal) (axisCoordSeam 2 (cubicTorus_dvd n 2)) c = _
    rw [htrC, readLinkField_diagCoordSeam_diagMinus_high hS hSΛ _ (by omega) hε (by omega) hc]
    exact mul_comm _ _
  -- the bounds of the gauged insertion of the sheared slab
  refine (ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
    (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))).toLinearMap).elim
    fun C₂ hC₂ ↦ ?_
  have key := chamberFunctional_diagMinus_eq_tsum_inner hS hSΛ hfin r w ρ M
    (planeCylinderHom S (Pi.single 0 1)) hb hε hd
    (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2))
    (fun v hv h0 ↦ (hSecC v).2 ⟨hv, h0⟩) hr hw hρ hclC.1 hclC.2 hgC rfl hH₀ hg₀ hH₁'' hg₁ _ _
    hu₀ hu₁ (G₀ := F₀)
    (G₁ := fun D ↦ ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))) (F₁ D))
    hF₀m (fun K ↦ ExteriorAlgebra.measurable_repr_semilinearMap measurable_id
      (ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
          (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
          (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))).toLinearMap
      hF₁m K)
    hκ hCF (mul_nonneg hC₂.1 hCF) hF₀
    (fun D K ↦ by
      rw [slabWeight_add_step hd r (fun _ ↦ 1 / 4) (fun _ ↦ rfl), slabGauss_add_step hd]
      have h := hC₂.2 (F₁ D) (slabWeight_nonneg (r := r) _ D) (fun S' ↦ hF₁ D S') K
      rw [← mul_assoc] at h
      exact h) hΦ B
  refine ⟨_, dualClosingOp_mem_unitary (m := diagMinusNormal) (Sp := Fin 2 ⊕ Fin 2)
    (planeCylinderHom S) hfin r (twoClassOfs ε) hd ((b + ε) • planeCylinderHom S diagMinusNormal)
    (planeSeamGauge hS (H₁ - 1)), key.trans ?_⟩
  exact congrArg (fun T ↦ ∑' i, ⟪B i, (T * dualSlabOp (planeHeight hS) diagMinusNormal
      (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
      (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
      (readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)))
      (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
      (fun _ ↦ 1 / 4) F₀) (B i)⟫_ℂ)
    (dualSlabOp_diagMinus_shear hS hfin r w ρ M hr hb hε hd rfl hH₁ hH₁'' hg₁ _
      (fun _ ↦ rfl) hF₁m hκ hCF hF₁)

omit [∀ j, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) j)]
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))] in
include hSec hH₀ hg₀ hH₁ hg₁ in
/-- **The fold Hölder inequality across `ℓ₋` for `C(n) → D'(n/2, n, n)` with Grassmann
insertions** (reduction of the second line of [QED3] `prop:slab-fold-holder`, QED3.tex 31a47c5
L1950–1988, for the operation `C(n) → D'(n/2, n, n)` along `ℓ₋` of `eq:slab-three-untwistings`,
L2133–2141, to insertions `F₀`, `F₁` of the two slabs of the two-class chain
`[e₁] + (0, b m, (2b + ε) m + d)`, `n = 2k`, `k = 2b + ε`, `b ≥ 2`, `ε ∈ {0, 1}`, in the
eigenframe of the normal, with the background of `C(n)` gauged to the diagonal seam; the cubic
source corollary is in `DiagonalMinusChessboard`): for `w ≥ 0`, `|ρ| ≤ 1`, insertions with
measurable coefficients dominated by
the slab Gaussians, an observable `Φ` of `C(n)` placing `F₀` on the first slab and `F₁` on the
second, and observables `Ψ₀`, `Ψ₁` of `D'(n/2, n, n)` placing the folds of `F₀` and of `F₁`
(the reflection `Θ (F ∘ μ)` in the plane `b + ε` on the other slab; the seam gauge from `H₁ - 1`
on the generators of the second slab), `‖Z_{C(n)}[Φ]‖² ≤ ‖Z_{D'}[Ψ₀]‖ ‖Z_{D'}[Ψ₁]‖`
(`exists_chamberFunctional_cubicTorus_diagMinus_eq_tsum_inner`,
`chamberFunctional_diagTorus_diagMinus_fold_eq_tsum_inner`,
`chamberFunctional_diagTorus_diagMinus_fold_reverse_eq_tsum_inner`,
`ContinuousLinearMap.norm_tsum_inner_unitary_comp_mul_sq_le`). -/
theorem norm_chamberFunctional_cubicTorus_diagMinus_sq_le
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (hSΛ : S ≤ cubicTorus (n : ℤ)) (hn : n = 2 * k) (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hk : (k : ℤ) = 2 * b + ε) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {F₀ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 0)
      H₀ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 0) H₀ ×ₗ Fin 2 → ℂ)}
    {F₁ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 1)
      H₁ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ×ₗ Fin 2 → ℂ)}
    (hF₀m : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (F₀ D) K)
    (hF₁m : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (F₁ D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF₀ : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr (F₀ D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D)
    (hF₁ : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr (F₁ D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1))
        (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj hSΛ)
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (F₀ (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj hSΛ)
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (F₁ (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
              (twoClassOfs ε 1) H₁ (A, z)))))
    {Ψ₀ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ₀ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ₀ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ))) (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (F₀ (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (slabReflectIns diagMinusNormal_dvd_two
              (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
              (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
              (diagonal (normalSign diagMinusNormal)) hoH ((add_comm _ H₀).trans hHo)
              (F₀ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
                (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo
                (readSlab (planeProj (le_of_isSection hSec))
                  (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
                  (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
                  (twoClassOfs ε 1) H₁ (A, z)))))))
    {Ψ₁ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ₁ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ₁ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ))) (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (slabReflectIns diagMinusNormal_dvd_two
            (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
            (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
            (diagonal (normalSign diagMinusNormal)) ((add_comm _ H₀).trans hHo) hoH
            (F₁ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
              (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
              ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH)
              (readSlab (planeProj (le_of_isSection hSec))
                (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
                (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (F₁ (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
              (twoClassOfs ε 1) H₁ (A, z))))) :
    ‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (normalGamma diagMinusNormal) w
        ρ M (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2)) r
        Φ‖ ^ 2 ≤
      ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          (normalGamma diagMinusNormal) w ρ M (diagTorusBackground k n n 1 0 1) r Ψ₀‖ *
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          (normalGamma diagMinusNormal) w ρ M (diagTorusBackground k n n 1 0 1) r Ψ₁‖ := by
  let _ (t : ℤ) : Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) t) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagMinusNormal_dvd_two hfin t
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hv2 := planeHeight_zsmul_diagMinusNormal hS b
  have hv2' := planeHeight_zsmul_diagMinusNormal hS (b + ε)
  have hH₀' : H₀ = 2 * b + ε := hH₀.trans (by rw [hv2]; rfl)
  have hH₁' : H₁ = 2 * (b + ε) := hH₁.trans (by rw [hv2']; exact add_zero _)
  refine (exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r (twoClassOfs ε)
    (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs ε c) ×ₗ Fin 2))).elim fun _ h ↦ h.elim fun _ hB ↦ hB.elim fun B ↦ ?_
  refine (exists_chamberFunctional_cubicTorus_diagMinus_eq_tsum_inner hSec hS hfin r w ρ M hH₀
    hg₀ hH₁ hg₁ hSΛ hn hb hε hk hr hw hρ hF₀m hF₁m hκ hCF hF₀ hF₁ hΦ B).elim fun U hU ↦ ?_
  have h0 := chamberFunctional_diagTorus_diagMinus_fold_eq_tsum_inner hSec hS hfin r w ρ M hH₀ hg₀
    hH₁ hg₁ hoH hHo hn hb hε hε1 hk hr hw hρ hF₀m hκ hCF hF₀ hΨ₀ B
  have h1 := chamberFunctional_diagTorus_diagMinus_fold_reverse_eq_tsum_inner hSec hS hfin r w ρ M
    hH₀ hg₀ hH₁ hg₁ hoH hHo hn hb hε hk hr hw hρ hF₁m hκ hCF hF₁ hΨ₁ B
  have hHS₀ := tsum_enorm_dualSlabOp_apply_sq_ne_top (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) (planeRoot hS w ρ M (twoClassOfs ε))
    (planeSign hS w ρ M (twoClassOfs ε)) diagMinusNormal_dvd_two hr _ hH₀ hg₀
    (by change (0 : ℤ) + 2 < H₀; omega) (by rw [hv2]; change ε + 2 < 2 * b + 0; omega)
    (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
      (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n))) (fun _ ↦ 1 / 4) hF₀m hκ hCF hF₀ B
  have hHS₁ := tsum_enorm_dualSlabOp_apply_sq_ne_top (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) (planeRoot hS w ρ M (twoClassOfs ε))
    (planeSign hS w ρ M (twoClassOfs ε)) diagMinusNormal_dvd_two hr _ hH₁ hg₁
    (by change ε + 2 < H₁; omega) (by rw [hv2']; change (0 : ℤ) + 2 < 2 * (b + ε) + ε; omega)
    (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
      (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n))) (fun _ ↦ 1 / 4) hF₁m hκ hCF hF₁ B
  have key := ContinuousLinearMap.norm_tsum_inner_unitary_comp_mul_sq_le B hU.1 hHS₀ hHS₁
  refine (congrArg (fun x : ℂ ↦ ‖x‖ ^ 2) hU.2).trans_le (key.trans_eq ?_)
  exact congrArg₂ (fun x y : ℂ ↦ ‖x‖ * ‖y‖) h0.symm h1.symm

end MinusFoldTrace

/-! ### The cells and sites of an open cell of the diagonal frame read along `ℓ₋` -/

section MinusCells

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- **The height along `ℓ₋` is the first height of the diagonal frame**: `x₁ - x₂`. -/
theorem planeHeight_planeCylinderHom_diagMinus_eq_dotInt_diagFrame (x : Fin 3 → ℤ) :
    planeHeight hS (planeCylinderHom S x) = dotInt (diagFrame 0) x :=
  (planeHeight_planeCylinderHom_diagMinus hS x).trans (dotInt_diagFrame_zero x).symm

/-- **A cell of a box of the diagonal frame of doubled `ℓ₋`-range inside
`[2 (h(v) + o), 2 (h(v) + H)]`, read at `v`, lies in the interior of the slab `[o, H]` along
`ℓ₋`** (half-width `0`; the instance of `mem_interiorCells_of_mem_slabCells`). -/
theorem mem_interiorCells_of_mem_boxCells_diagMinus
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) {v : PlaneCylinder S} {o H : ℤ}
    {lo hi : Fin 3 → ℤ} (hlo : 2 * (planeHeight hS v + o) ≤ lo 0)
    (hhi : hi 0 ≤ 2 * (planeHeight hS v + H)) {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ boxCells diagFrame lo hi k) :
    (⟨planeCylinderHom S c.site - v, c.dirs⟩ : CubicalCell (PlaneCylinder S) (Fin 3) k) ∈
      interiorCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H k := by
  have h := hc 0
  exact mem_interiorCells_of_mem_slabCells hS hfin
    (planeHeight_planeCylinderHom_diagMinus_eq_dotInt_diagFrame hS)
      ⟨hlo.trans_lt h.1, h.2.trans_le hhi⟩

/-- **A cell of a box of the diagonal frame of doubled `ℓ₋`-range inside
`[2 (h(v) + o), 2 (h(v) + H)]`, read at `v`, lies in the window of the slab `[o, H]` along
`ℓ₋`** (the instance of `mem_slabWindowCells_of_mem_slabCells`). -/
theorem mem_slabWindowCells_of_mem_boxCells_diagMinus
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) {v : PlaneCylinder S} {o H : ℤ}
    {lo hi : Fin 3 → ℤ} (hlo : 2 * (planeHeight hS v + o) ≤ lo 0)
    (hhi : hi 0 ≤ 2 * (planeHeight hS v + H)) {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ boxCells diagFrame lo hi k) :
    (⟨planeCylinderHom S c.site - v, c.dirs⟩ : CubicalCell (PlaneCylinder S) (Fin 3) k) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H k := by
  have h := hc 0
  exact mem_slabWindowCells_of_mem_slabCells hS hfin
    (planeHeight_planeCylinderHom_diagMinus_eq_dotInt_diagFrame hS)
      ⟨hlo.trans_lt h.1, h.2.trans_le hhi⟩

/-- **The fermion sites of an open cell of the diagonal frame of doubled `ℓ₋`-range inside
`[2 (h(v) + o), 2 (h(v) + H)]`, read at `v`, have heights in `(o, H)`.** -/
theorem planeHeight_sub_of_mem_boxSites_diagMinus {s : Type*} {v : PlaneCylinder S}
    {A : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ} {o H : ℤ}
    (hA : 2 * (planeHeight hS v + o) ≤ A 0 + W * κ 0)
    (hW : A 0 + W * (κ 0 + 1) ≤ 2 * (planeHeight hS v + H))
    {x : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s}
    (hx : x ∈ boxSites (realCell diagFrame A W κ)) :
    o < planeHeight hS (planeCylinderHom S x.1.1 - v) ∧
      planeHeight hS (planeCylinderHom S x.1.1 - v) < H := by
  have hc : intVec x.1.1 ∈ realCell diagFrame A W κ := hx fun i ↦ by simp
  have h0 := hc 0
  rw [realDot_intVec, dotInt_diagFrame_zero] at h0
  have h₁ : A 0 + W * κ 0 < 2 * (x.1.1 0 - x.1.1 1) := by exact_mod_cast h0.1
  have h₂ : 2 * (x.1.1 0 - x.1.1 1) < A 0 + W * (κ 0 + 1) := by exact_mod_cast h0.2
  rw [map_sub, planeHeight_planeCylinderHom_diagMinus]
  constructor <;> omega

/-- **The fermion sites of an open cell of the diagonal frame of doubled `ℓ₋`-range inside
`[2 (h(v) + o), 2 (h(v) + H)]`, read at `v`, lie in the standard block** `2o < 2h ± 1 < 2H`. -/
theorem mem_stdChamberBlock_of_mem_boxSites_diagMinus {s : Type*} {v : PlaneCylinder S}
    {A : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ} {o H : ℤ}
    (hA : 2 * (planeHeight hS v + o) ≤ A 0 + W * κ 0)
    (hW : A 0 + W * (κ 0 + 1) ≤ 2 * (planeHeight hS v + H))
    {x : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s}
    (hx : x ∈ boxSites (realCell diagFrame A W κ)) :
    (planeCylinderHom S x.1.1 - v, x.1.2) ∈
      stdChamberBlock (planeHeight hS) diagMinusNormal o H := by
  obtain ⟨h₁, h₂⟩ := planeHeight_sub_of_mem_boxSites_diagMinus hS hA hW hx
  have hk := leadSign_inv_smul_eq_one_or diagMinusNormal_dvd_two x.1.2
  simp only [stdChamberBlock, chamberKey, Set.mem_ofPred_eq]
  rcases hk with hk | hk <;> rw [hk] <;> omega

include hS in
/-- **The cylinder along `ℓ₋` of a section of `D(a, b, c)` is injective on windows shorter than
the periods**: for `S ≤ D(a, b, c)` inside the plane `x₁ - x₂ = 0`, two lattice points with the
same image, `|Δ(x₁ + x₂)| < 2b` and `|Δx₃| < c`, are equal (the instance of
`eq_of_planeCylinderHom_eq_frame` at the diagonal frame; for the common cross-section
`⟨n e₊, n e₃⟩` of `C(n)` and `D'(n/2, n, n)`, `b = c = n`). -/
theorem eq_of_planeCylinderHom_eq_diagMinus {a b c : ℤ} (hSΓ : S ≤ diagTorus a b c)
    {x y : Fin 3 → ℤ} (hxy : planeCylinderHom S x = planeCylinderHom S y)
    (h₁ : |x 0 + x 1 - (y 0 + y 1)| < 2 * b) (h₂ : |x 2 - y 2| < c) : x = y := by
  refine eq_of_planeCylinderHom_eq_frame diagFrame_separates (M := ![2 * a, 2 * b, c]) hSΓ
    (a₀ := 0) (fun v hv ↦ ?_) hxy fun μ hμ ↦ ?_
  · rw [dotInt_diagFrame_zero, ← diagMinusNormal_dotProduct v]
    exact hS v hv
  · fin_cases μ
    · exact absurd rfl hμ
    · change |dotInt (diagFrame 1) x - dotInt (diagFrame 1) y| < 2 * b
      rw [dotInt_diagFrame_one, dotInt_diagFrame_one]
      exact h₁
    · change |dotInt (diagFrame 2) x - dotInt (diagFrame 2) y| < c
      rw [dotInt_diagFrame_two, dotInt_diagFrame_two]
      exact h₂

end MinusCells

/-! ### The slab insertion of the open cells of the diagonal frame in a slab along `ℓ₋` -/

section MinusLayer

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

/-- **The slab insertion of the open cells of the diagonal frame in a slab along `ℓ₋`** (the case
of `exists_slabLayer_of_mem_admissible` at the open cells `Q_κ = realCell diagFrame O 2W κ` of
doubled offsets `O` and width `W > 0` in every frame height, whose `ℓ₋`-ranges lie in the slab
`[o, H]` read at a point `u` of the cylinder along `ℓ₋` of a section `S ≤ D(a, b, c)` (several
layers `κ₀` of cells in one slab); a step of the proof of [QED3, eq:slab-chessboard-diagonal]
(QED3.tex 31a47c5 L2068–2072), "group the cell integrands into layers perpendicular to the first
normal" (L2081), along the normal `ℓ₋` of the operation `C(n) → D'(n/2, n, n)` (L2133–2141);
the cubic source corollary is in `DiagonalMinusChessboard`): for injective cells `κ_j` with
`2 (h(u) + o) ≤ O₀ + 2W κ_{j,0}`, `O₀ + 2W (κ_{j,0} + 1) ≤ 2 (h(u) + H)`, whose other frame heights
lie in one period (`0 ≤ κ_{j,1}`, `W (κ_{j,1} + 1) ≤ 2b`, `0 ≤ κ_{j,2}`, `W (κ_{j,2} + 1) ≤ c`) and
`F_j ∈ 𝒜(Q_{κ_j})`, there is a function `f` of the variables of the slab with values in the
Grassmann algebra of its block with
* fermion fields at sites of heights in `(o, H)` (off the walls of the slab);
* measurable coefficients;
* `‖f(D)‖₁` times the slab weight of the split `θ = 1/4` at most `C` times a slab Gaussian;
* read at `u` on every torus `T : Type` of the cylinder (`q ∘ p = π`) on which the placement of
  the block is injective, and placed there, equal to `∏_j ι_π F_j` (`quotRead`). -/
theorem exists_slabLayer_diagMinus
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {o H : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
    {r : ℝ} [Fact (0 < r)] {a b c : ℤ} (hSΓ : S ≤ diagTorus a b c) {W : ℤ} (hW : 0 < W)
    (u : PlaneCylinder S) {O : Fin 3 → ℤ} {k' : ℕ} {κs : Fin k' → Fin 3 → ℤ}
    (hκs : Function.Injective κs)
    (hκlo : ∀ j, 2 * (planeHeight hS u + o) ≤ O 0 + 2 * W * κs j 0)
    (hκhi : ∀ j, O 0 + 2 * W * (κs j 0 + 1) ≤ 2 * (planeHeight hS u + H))
    (hκ₁ : ∀ j, 0 ≤ κs j 1 ∧ W * (κs j 1 + 1) ≤ 2 * b)
    (hκ₂ : ∀ j, 0 ≤ κs j 2 ∧ W * (κs j 2 + 1) ≤ c)
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * W) (κs j))) :
    ∃ f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H ×ₗ
          Fin 2 → ℂ),
      (∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) o H | o < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H}) ∧
      (∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
        (Fin 2 ⊕ Fin 2) o H ×ₗ Fin 2)).ExteriorAlgebra.repr (f D) K) ∧
      (∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (v' : PlaneCylinder S) (o'' : ℤ) D,
        weightedCoeffNorm (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) o H ×ₗ Fin 2)) (fun _ ↦ 1) (f D) *
          slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
            v' o'' D ≤
          C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v' o'' D) ∧
      ∀ {T : Type} [AddCommGroup T] [Fintype T] (q : PlaneCylinder S →+ T)
        (π : (Fin 3 → ℤ) →+ T), (∀ x, q (planeCylinderHom S x) = π x) →
        (Function.Injective fun y : chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) o H ↦ (chamberProj q u y.1.1, y.1.2)) →
        ∀ (A : CubicalCell T (Fin 3) 1 → ℝ) (z : cocycles ℤ (fun i ↦ π (Pi.single i 1)) (1 + 1)),
          ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
            chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H ↦
              (chamberProj q u y.1.1, y.1.2)))
            (f (readSlab q (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 u o H
              (A, (z : CubicalCell T (Fin 3) (1 + 1) → ℤ)))) =
            (List.ofFn fun j ↦ quotRead π r (F j)
              ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1)).prod := by
  refine (exists_slabLayer_of_mem_admissible (δ := 0) hF (fun j j' hjj' ↦ disjoint_realCell
      (by omega) fun h ↦ hjj' (hκs h)) (planeCylinderHom S) u diagFrame_separates
      (lo := fun j μ ↦ O μ + 2 * W * κs j μ)
      (hi := fun j μ ↦ O μ + 2 * W * (κs j μ + 1)) (o := o) (H := H)
      (fun j ↦ cellsIn_realCell_subset_boxCells _ _ _ _ 1)
      (fun j ↦ cellsIn_realCell_subset_boxCells _ _ _ _ (1 + 1))
      (fun j b hb ↦ mem_slabWindowCells_of_mem_boxCells_diagMinus hS hfin (hκlo j) (hκhi j) hb)
      (fun j σ hσ ↦ mem_slabWindowCells_of_mem_boxCells_diagMinus hS hfin (hκlo j) (hκhi j) hσ)
      (fun j σ hσ ↦ mem_interiorCells_of_mem_boxCells_diagMinus hS hfin (hκlo j) (hκhi j)
        (cellsIn_realCell_subset_boxCells _ _ _ _ _ hσ)) ?_
      (P := fun y ↦ y.1 ∈ stdChamberBlock (planeHeight hS) diagMinusNormal o H)
      (fun j x hx ↦ mem_stdChamberBlock_of_mem_boxSites_diagMinus hS (hκlo j) (hκhi j) hx)).elim
    fun f hf ↦ ⟨f, fun D ↦ supportAlg_mono (A := {y : chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) o H | ∃ j, ∃ x ∈ boxSites (s := Fin 2 ⊕ Fin 2)
        (realCell diagFrame O (2 * W) (κs j)),
          y.1 = ((planeCylinderHom S x.1.1 - u, x.1.2), x.2)})
      (fun y ⟨j, x, hx, hy⟩ ↦ by
        have h := planeHeight_sub_of_mem_boxSites_diagMinus hS (hκlo j) (hκhi j) hx
        change o < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H
        rw [hy]
        exact h) (hf.1 D), hf.2.1, hf.2.2.1, hf.2.2.2⟩
  intro σ hσ σ' hσ' h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hσ
  obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hσ'
  obtain ⟨h1, h2⟩ := CubicalCell.mk.inj h
  have b₁ : O 1 + 2 * W * κs j 1 < 2 * (σ.site 0 + σ.site 1) ∧
      2 * (σ.site 0 + σ.site 1) < O 1 + 2 * W * (κs j 1 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj (1 : Fin 3)
    rwa [dotInt_diagFrame_one] at h
  have b₁' : O 1 + 2 * W * κs j' 1 < 2 * (σ'.site 0 + σ'.site 1) ∧
      2 * (σ'.site 0 + σ'.site 1) < O 1 + 2 * W * (κs j' 1 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj' (1 : Fin 3)
    rwa [dotInt_diagFrame_one] at h
  have b₂ : O 2 + 2 * W * κs j 2 < 2 * σ.site 2 ∧
      2 * σ.site 2 < O 2 + 2 * W * (κs j 2 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj (2 : Fin 3)
    rwa [dotInt_diagFrame_two] at h
  have b₂' : O 2 + 2 * W * κs j' 2 < 2 * σ'.site 2 ∧
      2 * σ'.site 2 < O 2 + 2 * W * (κs j' 2 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj' (2 : Fin 3)
    rwa [dotInt_diagFrame_two] at h
  have m₁ := mul_nonneg hW.le (hκ₁ j).1
  have m₁' := mul_nonneg hW.le (hκ₁ j').1
  have m₂ := mul_nonneg hW.le (hκ₂ j).1
  have m₂' := mul_nonneg hW.le (hκ₂ j').1
  have u₁ := (hκ₁ j).2
  have u₁' := (hκ₁ j').2
  have u₂ := (hκ₂ j).2
  have u₂' := (hκ₂ j').2
  refine CubicalCell.ext (eq_of_planeCylinderHom_eq_diagMinus hS hSΓ (sub_left_inj.1 h1) ?_ ?_) h2
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

end MinusLayer

/-! ### The placements of the two slabs of the chain along `ℓ₋` are injective -/

section MinusInj

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (x₀ : PlaneCylinder S) {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε) {d : PlaneCylinder S}
  (hd : planeHeight hS d = 0)

include hb hε hd in
/-- **The placements of the blocks of the two slabs of the chain along `ℓ₋` are injective** (the
witness for the injective placements of `exists_slabLayer_diagMinus` on a torus `𝕋 = ℤ³ / Γ` of
cross-section `S` along `e₁ - e₂` closed by a period `g` of minimal height,
`[g] = (2b + ε) m + d` on the cylinder; `AffineSignedPerm.injOn_chamberProj_stdChamberBlock` along
the two-class chain `x₀, x₀ + b m, x₀ + (2b + ε) m + d` at the offsets `0`, `ε`, `0`). -/
theorem injOn_chamberProj_diagMinus (hΓS : ∀ v ∈ Γ, diagMinusNormal ⬝ᵥ v = 0 → v ∈ S)
    {g : Fin 3 → ℤ} (hg : g ∈ Γ) (hgΓ : ∀ γ ∈ Γ, diagMinusNormal ⬝ᵥ g ∣ diagMinusNormal ⬝ᵥ γ)
    (hgd : planeCylinderHom S g = (2 * b + ε) • planeCylinderHom S diagMinusNormal + d)
    (l : Fin (0 + 2)) :
    Set.InjOn (chamberProj (planeProj hSΓ) (diagMinusChain x₀ b ε d l.castSucc))
      (stdChamberBlock (planeHeight hS) diagMinusNormal (twoClassOfs ε (twoClass l.castSucc))
        (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) l +
          twoClassOfs ε (twoClass l.succ))) := by
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ diagMinusNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 hv.2⟩
  have hlast : diagMinusChain x₀ b ε d (Fin.last (0 + 2)) - diagMinusChain x₀ b ε d 0 =
      planeCylinderHom S g := by
    rw [diagMinusChain_last_sub, hgd]
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (diagMinusChain x₀ b ε d
      (Fin.last (0 + 2)) - diagMinusChain x₀ b ε d 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (diagMinusChain x₀ b ε d (Fin.last (0 + 2)) -
      diagMinusChain x₀ b ε d 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hP : 0 < planeHeight hS (diagMinusChain x₀ b ε d (Fin.last (0 + 2)) -
      diagMinusChain x₀ b ε d 0) := by
    rw [diagMinusChain_last_sub, map_add, hd, add_zero, planeHeight_zsmul_diagMinusNormal]
    omega
  have hmono : StrictMono fun i ↦ planeHeight hS (diagMinusChain x₀ b ε d i) +
      twoClassOfs ε (twoClass i) := by
    have h1 : planeHeight hS (diagMinusChain x₀ b ε d 1) =
        planeHeight hS x₀ + 2 * b := by
      change planeHeight hS (x₀ + b • planeCylinderHom S diagMinusNormal) = _
      rw [map_add, planeHeight_zsmul_diagMinusNormal]
    have h2 : planeHeight hS (diagMinusChain x₀ b ε d 2) =
        planeHeight hS x₀ + 2 * (2 * b + ε) := by
      change planeHeight hS (x₀ + (2 * b + ε) • planeCylinderHom S diagMinusNormal + d) = _
      rw [map_add, map_add, hd, add_zero, planeHeight_zsmul_diagMinusNormal]
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i
    · change planeHeight hS x₀ + 0 < planeHeight hS (diagMinusChain x₀ b ε d 1) + ε
      rw [h1]
      omega
    · change planeHeight hS (diagMinusChain x₀ b ε d 1) + ε <
        planeHeight hS (diagMinusChain x₀ b ε d 2) + 0
      rw [h1, h2]
      omega
  exact injOn_chamberProj_stdChamberBlock (planeProj hSΓ) (diagMinusChain x₀ b ε d)
    (fun i ↦ twoClassOfs ε (twoClass i)) diagMinusNormal_dvd_two (surjective_planeProj _) hker hπ
    hP rfl hmono l

end MinusInj

/-! ### The open cells of the diagonal frame in the two slabs along `ℓ₋` -/

/-- **The layer `(L + 1) l + i` of the slab `l`** of two slabs of `L + 1` layers (`i ≤ L`), among
the `2L + 2` layers of a brick: `finProdFinEquiv (l, i) = i + (L + 1) l` (the two-slab case of
`multiLayer` with any number of layers per slab). -/
def halfLayer {L : ℕ} (l : Fin 2) (i : Fin (L + 1)) : Fin (2 * L + 2) :=
  finCongr (by ring) (finProdFinEquiv (l, i))

theorem halfLayer_val {L : ℕ} (l : Fin 2) (i : Fin (L + 1)) :
    (halfLayer l i : ℕ) = (L + 1) * l + i := by
  simp only [halfLayer, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

/-- **The layers of the two slabs enumerate the layers**: `(l, i) ↦ (L + 1) l + i`. -/
def halfLayerEquiv {L : ℕ} : Fin 2 × Fin (L + 1) ≃ Fin (2 * L + 2) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem halfLayerEquiv_apply {L : ℕ} (q : Fin 2 × Fin (L + 1)) :
    halfLayerEquiv q = halfLayer q.1 q.2 := rfl

/-- **The cells of a brick enumerated by the two slabs along the direction `μ`**:
`∏_κ f κ = ∏_l ∏_{(i, κ')} f(κ'[μ ↦ (N_μ + 1) l + i])` (`halfLayerEquiv`,
`Fin.insertNthEquiv`). -/
theorem prod_eq_prod_halfLayer (μ : Fin 3) {N : Fin 3 → ℕ} {M : Type*} [CommMonoid M]
    (f : (∀ ν, Fin (2 * N ν + 2)) → M) :
    ∏ κ, f κ = ∏ l : Fin 2, ∏ x : (Fin (N μ + 1) × ∀ i : Fin 2,
      Fin (2 * N (μ.succAbove i) + 2)), f (Fin.insertNth μ (halfLayer l x.1) x.2) :=
  (Fintype.prod_equiv (((Equiv.prodAssoc _ _ _).symm.trans (halfLayerEquiv.prodCongr
    (Equiv.refl _))).trans (Fin.insertNthEquiv (fun ν : Fin 3 ↦ Fin (2 * N ν + 2)) μ))
      (fun q ↦ f (Fin.insertNth μ (halfLayer q.1 q.2.1) q.2.2)) f
      fun _ ↦ rfl).symm.trans (Fintype.prod_prod_type' fun l (x : Fin (N μ + 1) × ∀ i : Fin 2,
        Fin (2 * N (μ.succAbove i) + 2)) ↦ f (Fin.insertNth μ (halfLayer l x.1) x.2))

section MinusLayers

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

/-- **The slab insertions of the open cells of the diagonal frame in the two slabs along `ℓ₋`**
(the insertions `F₀`, `F₁` of the fold Hölder inequality across `ℓ₋` for `Z[∏_κ G_κ]`,
`norm_chamberFunctional_cubicTorus_diagMinus_sq_le`; a step of the proof of
[QED3, eq:slab-chessboard-diagonal] (QED3.tex 31a47c5 L2068–2072), "group the cell integrands into
layers perpendicular to the first normal" (L2081), for the operation `C(n) → D'(n/2, n, n)` along
`ℓ₋` (L2133–2141); the cubic source corollary is in `DiagonalMinusChessboard`): for a base
point `x₀`, the brick `0 ≤ κ_μ < 2N_μ + 2` of open cells `Q_κ = realCell diagFrame O 2W κ` of
width `W` with walls `x₁ - x₂ ≡ h(x₀) mod W` (`O₀ = 2h(x₀)`; any `O₁`, `O₂`), the two slabs of
`N₀ + 1` layers each, `2b + ε = (N₀ + 1) W` (the slab `[0, 2b + ε]` read at `x₀` and the slab
`[ε, 2b + 2ε]` read at `x₀ + b m` of the two-class chain), `(2N₁ + 2) W ≤ 2p`,
`(2N₂ + 2) W ≤ c` for a section `S ≤ D(a, p, c)`, and `F_κ ∈ 𝒜(Q_κ)`, there are insertions `F₀`,
`F₁` of the two slabs with fermion fields off the walls of the slab, measurable coefficients and
one domination of the weighted coefficient norm (which bounds every coefficient,
`norm_repr_le_weightedCoeffNorm`) by the slab Gaussians in the forms of the fold Hölder
inequality (the slab weight at `b m`, resp. `(b + ε) m`, of the other class), such that on
every torus of the cylinder with an injective placement of the block, `F_l` read at its base point
and placed there is the even product of `ι_π F_κ` over the layers `κ₀ = (N₀ + 1) l + i`
(`halfLayer`; `exists_slabLayer_diagMinus` on each slab). The even product of all `ι_π F_κ` is
the product of the two slab products (`prod_eq_prod_halfLayer`). -/
theorem exists_slabLayers_diagMinus
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
    {b ε H₀ H₁ : ℤ} {r : ℝ} [Fact (0 < r)] {a p c : ℤ} (hSΓ : S ≤ diagTorus a p c) {W : ℕ}
    (hW : 0 < W) {N : Fin 3 → ℕ} (hH₀ : H₀ = 2 * b + ε) (hH₁ : H₁ = 2 * b + 2 * ε)
    (hN₀ : 2 * b + ε = (N 0 + 1) * (W : ℤ)) (hN₁ : (2 * N 1 + 2) * (W : ℤ) ≤ 2 * p)
    (hN₂ : (2 * N 2 + 2) * (W : ℤ) ≤ c) (x₀ : PlaneCylinder S) {O : Fin 3 → ℤ}
    (ho : O 0 = 2 * planeHeight hS x₀)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (W : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ∃ (F₀ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (twoClassOfs ε 0) H₀ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS)
          diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2 → ℂ))
      (F₁ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (twoClassOfs ε 1) H₁ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS)
          diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2 → ℂ)),
      (∀ D, F₀ D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ |
            twoClassOfs ε 0 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H₀}) ∧
      (∀ D, F₁ D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ |
            twoClassOfs ε 1 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H₁}) ∧
      (∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
        (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr (F₀ D) K) ∧
      (∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
        (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr (F₁ D) K) ∧
      (∃ κ CF : ℝ, 0 < κ ∧ 0 ≤ CF ∧
        (∀ D, weightedCoeffNorm (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)) (fun _ ↦ 1) (F₀ D) *
            slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
              (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D ≤
            CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
              (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D) ∧
        ∀ D, weightedCoeffNorm (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)) (fun _ ↦ 1) (F₁ D) *
            slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
              ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D ≤
            CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
              ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D) ∧
      (∀ {T : Type} [AddCommGroup T] [Fintype T] (q : PlaneCylinder S →+ T)
        (π : (Fin 3 → ℤ) →+ T), (∀ x, q (planeCylinderHom S x) = π x) →
        (Function.Injective fun y : chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ↦ (chamberProj q x₀ y.1.1, y.1.2)) →
        ∀ (A : CubicalCell T (Fin 3) 1 → ℝ) (z : cocycles ℤ (fun i ↦ π (Pi.single i 1)) (1 + 1)),
          ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
            chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
              H₀ ↦ (chamberProj q x₀ y.1.1, y.1.2)))
            (F₀ (readSlab q (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 x₀
              (twoClassOfs ε 0) H₀ (A, (z : CubicalCell T (Fin 3) (1 + 1) → ℤ)))) =
            ((∏ x : (Fin (N 0 + 1) × ∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
              ⟨quotRead π r (F (Fin.insertNth 0 (halfLayer 0 x.1) x.2))
                ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1),
                quotRead_mem_even (hF _) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
                  ((((T × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))) :
              ExteriorAlgebra ℂ _)) ∧
      (∀ {T : Type} [AddCommGroup T] [Fintype T] (q : PlaneCylinder S →+ T)
        (π : (Fin 3 → ℤ) →+ T), (∀ x, q (planeCylinderHom S x) = π x) →
        (Function.Injective fun y : chainBlockSite (planeHeight hS) diagMinusNormal
          (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ↦
            (chamberProj q (x₀ + b • planeCylinderHom S diagMinusNormal) y.1.1, y.1.2)) →
        ∀ (A : CubicalCell T (Fin 3) 1 → ℝ) (z : cocycles ℤ (fun i ↦ π (Pi.single i 1)) (1 + 1)),
          ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
            chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
              H₁ ↦ (chamberProj q (x₀ + b • planeCylinderHom S diagMinusNormal) y.1.1, y.1.2)))
            (F₁ (readSlab q (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (x₀ + b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) H₁
                (A, (z : CubicalCell T (Fin 3) (1 + 1) → ℤ)))) =
            ((∏ x : (Fin (N 0 + 1) × ∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
              ⟨quotRead π r (F (Fin.insertNth 0 (halfLayer 1 x.1) x.2))
                ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1),
                quotRead_mem_even (hF _) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
                  ((((T × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))) :
              ExteriorAlgebra ℂ _)) := by
  have hW0 : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hW
  obtain ⟨κs, hκs⟩ : ∃ κs : Fin 2 → Fin (Fintype.card (Fin (N 0 + 1) × ∀ i : Fin 2,
      Fin (2 * N ((0 : Fin 3).succAbove i) + 2))) → ∀ μ, Fin (2 * N μ + 2), ∀ l i, κs l i =
        Fin.insertNth 0 (halfLayer l ((Fintype.equivFin (Fin (N 0 + 1) × ∀ i : Fin 2,
          Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm i).1)
            ((Fintype.equivFin (Fin (N 0 + 1) × ∀ i : Fin 2,
              Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm i).2 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin (Fintype.card (Fin (N 0 + 1) × ∀ i : Fin 2,
      Fin (2 * N ((0 : Fin 3).succAbove i) + 2))) → ℤ, ∀ i, α i =
        ((((Fintype.equivFin (Fin (N 0 + 1) × ∀ i : Fin 2,
          Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm i).1 : ℕ) : ℤ) := ⟨_, fun _ ↦ rfl⟩
  have hinj : ∀ l, Function.Injective fun i μ ↦ ((κs l i μ : ℕ) : ℤ) := fun l i i' h ↦ by
    have h' : κs l i = κs l i' := funext fun μ ↦ Fin.ext (Nat.cast_inj (R := ℤ).1 (congrFun h μ))
    rw [hκs, hκs] at h'
    have h2 : ((halfLayer l ((Fintype.equivFin (Fin (N 0 + 1) × ∀ i : Fin 2,
        Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm i).1, ((Fintype.equivFin
          (Fin (N 0 + 1) × ∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm i).2) :
          Fin (2 * N 0 + 2) × ∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)) =
        (halfLayer l ((Fintype.equivFin (Fin (N 0 + 1) × ∀ i : Fin 2,
          Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm i').1, ((Fintype.equivFin
            (Fin (N 0 + 1) × ∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm i').2) :=
      (Fin.insertNthEquiv (fun μ : Fin 3 ↦ Fin (2 * N μ + 2)) 0).injective h'
    have h3 := halfLayerEquiv.injective (Prod.mk.inj h2).1
    exact (Fintype.equivFin _).symm.injective (Prod.ext (Prod.mk.inj h3).2 (Prod.mk.inj h2).2)
  have hval : ∀ l i, ((κs l i 0 : ℕ) : ℤ) = (N 0 + 1) * ((l : ℕ) : ℤ) + α i := fun l i ↦ by
    rw [hκs, Fin.insertNth_apply_same, halfLayer_val, hα]
    push_cast
    ring
  have hlt : ∀ i, 0 ≤ α i ∧ α i + 1 ≤ N 0 + 1 := fun i ↦ by
    have := (((Fintype.equivFin (Fin (N 0 + 1) × ∀ i : Fin 2,
      Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm i).1).isLt
    rw [hα]
    omega
  have hbd : ∀ (μ : Fin 3) (κ : Fin (2 * N μ + 2)), 0 ≤ ((κ : ℕ) : ℤ) ∧
      (W : ℤ) * (((κ : ℕ) : ℤ) + 1) ≤ (2 * N μ + 2) * W := fun μ κ ↦ by
    have hκ : ((κ : ℕ) : ℤ) + 1 ≤ 2 * N μ + 2 := by have := κ.isLt; omega
    exact ⟨Int.natCast_nonneg _, by nlinarith⟩
  have hWα : ∀ i, 0 ≤ (W : ℤ) * α i ∧ (W : ℤ) * (α i + 1) ≤ (W : ℤ) * (N 0 + 1) := fun i ↦
    ⟨mul_nonneg hW0.le (hlt i).1, mul_le_mul_of_nonneg_left (hlt i).2 hW0.le⟩
  have hx₁ : planeHeight hS (x₀ + b • planeCylinderHom S diagMinusNormal) =
      planeHeight hS x₀ + 2 * b := by
    rw [map_add, planeHeight_zsmul_diagMinusNormal]
  have hlo0 : ∀ i, 2 * (planeHeight hS x₀ + twoClassOfs ε 0) ≤
      O 0 + 2 * (W : ℤ) * ((κs 0 i 0 : ℕ) : ℤ) := fun i ↦ by
    rw [hval, ho]
    simp only [twoClassOfs, Matrix.cons_val_zero, Fin.val_zero, Nat.cast_zero, mul_zero,
      zero_add, add_zero]
    linarith [(hWα i).1]
  have hhi0 : ∀ i, O 0 + 2 * (W : ℤ) * (((κs 0 i 0 : ℕ) : ℤ) + 1) ≤
      2 * (planeHeight hS x₀ + H₀) := fun i ↦ by
    rw [hval, ho, hH₀]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
    linarith [(hWα i).2]
  have hlo1 : ∀ i, 2 * (planeHeight hS (x₀ + b • planeCylinderHom S diagMinusNormal) +
      twoClassOfs ε 1) ≤ O 0 + 2 * (W : ℤ) * ((κs 1 i 0 : ℕ) : ℤ) := fun i ↦ by
    rw [hval, ho, hx₁]
    simp only [twoClassOfs, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_one,
      Nat.cast_one, mul_one]
    linarith [(hWα i).1]
  have hhi1 : ∀ i, O 0 + 2 * (W : ℤ) * (((κs 1 i 0 : ℕ) : ℤ) + 1) ≤
      2 * (planeHeight hS (x₀ + b • planeCylinderHom S diagMinusNormal) + H₁) := fun i ↦ by
    rw [hval, ho, hx₁, hH₁]
    simp only [Fin.val_one, Nat.cast_one, mul_one]
    linarith [(hWα i).2]
  have hlist : ∀ (l : Fin 2) {T : Type} [AddCommGroup T] [Fintype T] (π : (Fin 3 → ℤ) →+ T)
      (c : Configuration (fun i ↦ π (Pi.single i 1)) r 1),
      (List.ofFn fun j ↦ quotRead π r (F (κs l j)) c).prod =
        ((∏ x : (Fin (N 0 + 1) × ∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
          ⟨quotRead π r (F (Fin.insertNth 0 (halfLayer l x.1) x.2)) c,
            quotRead_mem_even (hF _) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
              ((((T × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))) :
          ExteriorAlgebra ℂ _) := by
    intro l T _ _ π c
    have key := Fintype.prod_equiv (Fintype.equivFin (Fin (N 0 + 1) × ∀ i : Fin 2,
      Fin (2 * N ((0 : Fin 3).succAbove i) + 2))).symm
      (fun j ↦ (⟨quotRead π r (F (κs l j)) c, quotRead_mem_even (hF _) _ _⟩ :
        CliffordAlgebra.even (0 : QuadraticForm ℂ
          ((((T × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))))
      (fun x ↦ (⟨quotRead π r (F (Fin.insertNth 0 (halfLayer l x.1) x.2)) c,
        quotRead_mem_even (hF _) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
          ((((T × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))))
      fun j ↦ Subtype.ext (by rw [hκs])
    rw [← key, coe_prod_univ_eq_prod_ofFn]
  refine (exists_slabLayer_diagMinus hS hfin (o := twoClassOfs ε 0) (H := H₀) hSΓ hW0 x₀
    (hinj 0) (hlo0) (hhi0) (fun i ↦ ⟨(hbd 1 _).1, (hbd 1 _).2.trans hN₁⟩)
    (fun i ↦ ⟨(hbd 2 _).1, (hbd 2 _).2.trans hN₂⟩) (F := fun i ↦ F (κs 0 i))
    fun i ↦ hF _).elim fun f₀ hf₀ ↦ ?_
  refine (exists_slabLayer_diagMinus hS hfin (o := twoClassOfs ε 1) (H := H₁) hSΓ hW0
    (x₀ + b • planeCylinderHom S diagMinusNormal) (hinj 1) (hlo1) (hhi1)
    (fun i ↦ ⟨(hbd 1 _).1, (hbd 1 _).2.trans hN₁⟩)
    (fun i ↦ ⟨(hbd 2 _).1, (hbd 2 _).2.trans hN₂⟩) (F := fun i ↦ F (κs 1 i))
    fun i ↦ hF _).elim fun f₁ hf₁ ↦ ?_
  refine hf₀.2.2.1.elim fun C₀ h₀ ↦ h₀.elim fun κ₀ hκ₀ ↦ ?_
  refine hf₁.2.2.1.elim fun C₁ h₁ ↦ h₁.elim fun κ₁ hκ₁ ↦ ?_
  refine ⟨f₀, f₁, hf₀.1, hf₁.1, hf₀.2.1, hf₁.2.1, ⟨min κ₀ κ₁, C₀ + C₁, lt_min hκ₀.2.1 hκ₁.2.1,
    add_nonneg hκ₀.1 hκ₁.1, fun D ↦ ?_, fun D ↦ ?_⟩, ?_, ?_⟩
  · exact (hκ₀.2.2 _ _ D).trans (mul_le_mul (le_add_of_nonneg_right hκ₁.1)
      (slabGauss_le_slabGauss (min_le_left _ _) _ _ D) (slabGauss_nonneg _ D)
      (add_nonneg hκ₀.1 hκ₁.1))
  · exact (hκ₁.2.2 _ _ D).trans (mul_le_mul (le_add_of_nonneg_left hκ₀.1)
      (slabGauss_le_slabGauss (min_le_right _ _) _ _ D) (slabGauss_nonneg _ D)
      (add_nonneg hκ₀.1 hκ₁.1))
  · intro T _ _ q π hqπ hq A z
    rw [hf₀.2.2.2 q π hqπ hq A z]
    exact hlist 0 π _
  · intro T _ _ q π hqπ hq A z
    rw [hf₁.2.2.2 q π hqπ hq A z]
    exact hlist 1 π _

end MinusLayers

end AbelianGauge
