/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalDualHolder
public import GibbsMeasure.Model.AbelianGauge.AxisLinkHolder
public import GibbsMeasure.Model.AbelianGauge.AxisSlabInsertion

/-!
# The standard slab of a chain along `ℓ₊` with Grassmann insertions

On the cylinder `ℤ³ ⧸ S` of a cross-section along the diagonal normal `m = e₁ + e₂` (the mirror
family `ℓ₊`, every level a mirror through sites, one class with offset `0`), the standard slab of
step `v = j m` runs from the level `0` to the level `H = 2j`; the reflection in its upper level,
read from the base point of the slab above, is the reflection `planeSlabRefl j` in the plane `j`
(`h (θ x) = 2j - h x`). This file states the per-slab facts of [LP1] `prop:slab-fold-holder`
(QED3.tex 31a47c5 L1950–1988) for this slab, as instances of the dual slab operator at prescribed
data (`dualSlabOp`, DualChainStep) along any normal.

* **The reflection rule** (`dualSlabOp_diagPlus_reflect`; [LP1] `eq:slab-operator-rules`, QED3.tex
  31a47c5 L1826–1831, third line, `𝔖[Θ G] = 𝔖[G]⋆`): for a background invariant under the
  reflection in the plane `j` and a Grassmann insertion `G` of any parity dominated by the slab
  Gaussian, the slab operator of the reflected insertion `Θ G` (`slabReflectIns` at the reflected
  variables, the spin signs `-j_σ` of the normal in its eigenframe) is the adjoint of that of `G`
  (the instance of `dualSlabOp_reflect_of_gap`).
* **The closing slab** (`dualSlabOp_diagPlus_closing`): the background `τ' · dg`, `g` the seam
  gauge from the height `H - 1` on, with the closing parity, and the insertion with every generator
  multiplied by `g` at its photon site give the standard slab operator (the instance of
  `dualSlabKernel_mul_gaugeLinkField_fockParity`: `g = 1` at the lower crossing sites, the heights
  `0, 1`, and `g = -1` at the upper ones, the heights `2j - 1, 2j`, where it cancels the parity).
* **The open cells of the diagonal frame read along `ℓ₊`** (the placement of the cell integrands of
  [LP1] `thm:slab-chessboard` in the standard slab, QED3.tex 31a47c5 L2081–2128): the height along
  `ℓ₊` is the frame height `x₁ + x₂` (`planeHeight_planeCylinderHom_eq_dotInt_diagFrame`), so the
  cells of a diagonal box of doubled `ℓ₊`-range `(2 (h(v) + o), 2 (h(v) + H))`, read at `v`, lie in
  the interior and the window of the slab `[o, H]` of half-width `0`
  (`mem_interiorCells_of_mem_boxCells_diagPlus`, `mem_slabWindowCells_of_mem_boxCells_diagPlus`),
  and the fermion sites of such an open cell have heights in `(o, H)` and lie in the standard block
  (`planeHeight_sub_of_mem_boxSites_diagPlus`, `mem_stdChamberBlock_of_mem_boxSites_diagPlus`).
  The cylinder along `ℓ₊` of a section `S ≤ D(a, b, c)` is injective on windows with
  `|Δ(x₁ - x₂)| < 2a`, `|Δx₃| < c` (`eq_of_planeCylinderHom_eq_diagPlus`).
* **The slab insertion of a layer along `ℓ₊`** (`exists_slabLayer_diagPlus`; a step of the proof of
  [LP1] `eq:slab-chessboard-diagonal`, QED3.tex 31a47c5 L2081, "group the cell integrands into
  layers", owed as a statement with Divergences LP1-GRASSMANN-SLAB): the open cells
  `realCell diagFrame O 2H κ` (doubled offsets `O`) of one layer `κ₁ = l`, read at a point of
  height `O₁/2 + H l`,
  give one function of the variables of the standard slab `[0, H]` with fermion fields at heights
  in `(0, H)`, measurable coefficients, dominated by the slab Gaussian after the slab weight, and,
  read on a torus of the cylinder with an injective placement of the block, the product of the
  `ι_π F_j` (the instance of `exists_slabLayer_of_mem_admissible`).
* **The layers on `D(a, b, c)`** (`exists_slabLayers_diagPlus`): for a brick of open cells of width
  `H = 2j` with walls `x₁ + x₂ ≡ h(x₀) mod H`, `b = (2N₁ + 2) j`, the layer insertions `F_l` with
  uniform constants, whose ordered product over the layers read at `x₀ + l j m` and placed on
  `D(a, b, c)`, gauged on the last layer by a seam gauge equal to `1` below `H`, is the even
  product `∏_κ ι_π F_κ`; the placements of the standard block along the straight `ℓ₊` chain are
  injective (`injOn_chamberProj_diagPlus`).
* **The fold Hölder inequality along `ℓ₊` for `D'(a, b, c) → D(a, b, c)`**
  (`norm_chamberFunctional_diagTorus_diagPlus_pow_le`; reduction of the second line of [LP1]
  `prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988, for the operation `D'(n/2, n, n) →
  D(n/2, n, n)` along `ℓ₊`, L2140–2143, to insertions of the standard slab, in the eigenframe of
  the normal; owed as a source statement, Divergences LP1-GRASSMANN-SLAB): the straight chain of
  `2k + 2` standard slabs from `x₀` closes on `b e₊`, `b = (2k + 2) j`
  (`planeProj_diagPlus_chain`); `Z_{D'}[Φ] = Tr (U 𝔖[F_{2k+1}] ⋯ 𝔖[F_0])`, `U` the unitary
  closing operator (`chamberFunctional_diagTorus_diagPlus_twist_eq_tsum_inner`); from a point of
  height `1`, `Z_D[Ψ] = Tr ((𝔖[G]⋆ 𝔖[G])^{k+1})` for the fold `Ψ` of `G`
  (`chamberFunctional_diagTorus_diagPlus_fold_eq_tsum_inner`); hence
  `‖Z_{D'}[Φ]‖^{2k+2} ≤ ∏_l ‖Z_D[Ψ_l]‖`. The fold insertions of a measurable dominated insertion
  are measurable and dominated with one constant (`measurable_repr_slabFoldIns`,
  `exists_norm_repr_slabFoldIns_mul_le`, generic), no plaquette lies in an `ℓ₊` level
  (`collarCells_zero_two_diagPlus`), and the weights of a level of sites are invariant under the
  translation of the modes along the mirrors (`planeRoot_modeRelabel`).
* **The layers of open cells** (`exists_layers_norm_chamberFunctional_diagTorus_diagPlus_pow_le`;
  "group the cell integrands into layers … and apply eq:slab-fold-holder", QED3.tex 31a47c5
  L2081–2082, along `ℓ₊`): for a brick of open cells of width `H = 2j` with walls
  `x₁ + x₂ ≡ 1 mod H` and `F_κ ∈ 𝒜(Q_κ)`, the layer insertions `F_l` of
  `exists_slabLayers_diagPlus` satisfy `‖Z_{D'}[∏_κ ι_π F_κ]‖^{2N₁+2} ≤ ∏_l ‖Z_D[Ψ_l]‖` for every
  family of observables `Ψ_l` of `D` placing the fold of `F_l`.
* **The same in the Pauli frame** (`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli`,
  `exists_layers_norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli`): with the source's spin
  matrices `γ_μ = diag(σ_μ, -σ_μ)` (QED3.tex 31a47c5 L744) and the folds by the reflection `Θ` of
  `eq:reg-grassmann-reflection` (L1136) at `γ_{m̂}`. The rotation `ℓ_{V ⊕ V}` of the spinor
  generators, `V` the eigenframe of `σ · m̂`, carries `Z_γ` to `Z` in the eigenframe
  (`chamberFunctional_normalGamma`), acts block by block, commutes with the seam gauge and carries
  `Θ` to the reflection of the diagonal signs (`diagonal_normalSign_eq`).
* **The translations read on the slabs** (`readSlab_pullbackRep_translate`,
  `coe_shiftAut_apply_of_readSlab`; the translation half of the dictionary between the folds along
  `ℓ₊` and the source's copies `G^{[κ']}`, QED3.tex 31a47c5 L2025–2030): the translate
  `shiftAut (q u) G` of an insertion placing `f` of the slab at `v` places `f` of the slab at
  `v + u` at `v + u`.
* **The reflections read on the slabs** (`coe_reflectAut_apply_of_readSlab`; the reflection half of
  the same dictionary, with [LP1] `eq:reg-grassmann-reflection`, QED3.tex 31a47c5 L1136): for a
  reflection `θ` of the cylinder and a compatible reflection `θ'` of the torus
  (`q (θ x + v') = θ' (q (x + v))`), the reflection `θ'.reflectAut G` of an insertion placing `f` of
  the slab at `v` places `Θ_J (f ∘ μ)` of the slab at `v'` at `v'`, `μ` the reflected variables
  (`slabMirrorVar_readSlab`) and `Θ_J = slabReflectIns` at `J = γ_{m̂}`: the Grassmann reflection
  of the torus restricts to that of the block (`grassmannReflect_map_extendByZero_chamberProj`,
  `grassmannReflection_comp_extendByZero_chamberProj`), with no grade sign.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`; QED3.tex
  31a47c5), §4.3, `eq:slab-operator-rules`, `prop:slab-fold-holder`, `eq:slab-three-untwistings`
  (the operation `D'(n/2, n, n) → D(n/2, n, n)` along `ℓ₊`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

/-! ### The seam gauge at the crossing sites of the standard slab along `ℓ₊` -/

section PlusSeam

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) {j : ℤ}
  {v : PlaneCylinder S} {H : ℤ}

/-- **The seam gauge from the height `H - 1` on is `-1` at the upper crossing sites** of the
standard `ℓ₊` slab of step `v = j m` (the sites of key `-1`, at the heights `-1, 0`, translated by
`v` to the heights `2j - 1, 2j`). -/
theorem planeSeamGauge_diagPlus_upper (hv : v = j • planeCylinderHom S diagPlusNormal)
    (hH : H = planeHeight hS v + diagOfs ())
    (z : keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (2 * diagOfs () - 1)) :
    planeSeamGauge hS (H - 1) (z.1.1.1 + v) = -1 := by
  have hk := two_mul_planeHeight_of_chamberKey hS diagPlusNormal_dvd_two z.1.1
  rw [z.2] at hk
  have hv2 : planeHeight hS v = 2 * j := by rw [hv]; exact planeHeight_zsmul_diagPlusNormal hS j
  unfold planeSeamGauge
  rw [map_add, hv2, hH, hv2]
  simp only [diagOfs] at hk ⊢
  rw [ite_eq_left_iff]
  intro hc
  exact absurd (by omega) hc

/-- **The seam gauge from the height `H - 1` on is `1` at the lower crossing sites** of the
standard `ℓ₊` slab of step `v = j m`, `j > 1` (the sites of key `1`, at the heights `0, 1`). -/
theorem planeSeamGauge_diagPlus_lower (hj : 1 < j) (hv : v = j • planeCylinderHom S diagPlusNormal)
    (hH : H = planeHeight hS v + diagOfs ())
    (z : keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (2 * diagOfs () + 1)) :
    planeSeamGauge hS (H - 1) z.1.1.1 = 1 := by
  have hk := two_mul_planeHeight_of_chamberKey hS diagPlusNormal_dvd_two z.1.1
  rw [z.2] at hk
  have hv2 : planeHeight hS v = 2 * j := by rw [hv]; exact planeHeight_zsmul_diagPlusNormal hS j
  unfold planeSeamGauge
  rw [hH, hv2]
  simp only [diagOfs] at hk ⊢
  rw [ite_eq_right_iff]
  intro hc
  exact absurd hc (by omega)

end PlusSeam

/-! ### The standard slab along `ℓ₊` -/

section PlusSlab

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  {j : ℤ} {v : PlaneCylinder S} {H : ℤ}

/-- **The reflection rule of the standard `ℓ₊` slab** (the case of [LP1] `eq:slab-operator-rules`,
QED3.tex 31a47c5 L1826–1831, third line, `𝔖[Θ G] = 𝔖[G]⋆`, for the slab of step `v = j m` from the
level `0` to the level `H = 2j`, `j > 1`): for a background `τ'` invariant under the reflection in
the plane `j` and a Grassmann insertion `G` with measurable coefficients dominated by the slab
Gaussian, the slab operator of the reflected insertion `Θ G` (`slabReflectIns` at the reflected
variables, spin matrix `diag(j_σ)` of the normal in its eigenframe) is the adjoint of the slab
operator of `G` (`dualSlabOp_reflect_of_gap`). The cells of a level are carried to the other level
with orientation `1` (`cellMap_diagPlusChain_of_mem_collarCells`), no cube lies in a level
(`collarCells_zero_three_diagPlus`), the symmetric slab Fock matrices are adjoint
(`symSlabFock_diagPlus`) and the Gram vectors of both levels are exchanged
(`upperGram_eq_lowerGram_diagPlusChain`, `lowerGram_eq_upperGram_diagPlusChain`). -/
theorem dualSlabOp_diagPlus_reflect (hr : 0 < r) (hj : 1 < j)
    (hv : v = j • planeCylinderHom S diagPlusNormal) (hH : H = planeHeight hS v + diagOfs ())
    (hg : diagOfs () < H) (hoH : diagOfs () + H = 2 * j) (hHo : H + diagOfs () = 2 * j)
    [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j) τ' = τ')
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (diagOfs ()) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
      (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v
          (diagOfs ()) D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v (diagOfs ()) D) :
    dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r
        (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg τ' (planeSign hS w ρ M diagOfs ())
        (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4)
        (fun D ↦ slabReflectIns diagPlusNormal_dvd_two
          (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
          (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
          (diagonal (normalSign diagPlusNormal)) hoH hoH
          (G (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
            (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D))) =
      ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S)
        hfin r (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg τ'
        (planeSign hS w ρ M diagOfs ()) (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4) G) := by
  subst hv hH
  have hH2 := planeHeight_zsmul_diagPlusNormal hS j
  refine dualSlabOp_reflect_of_gap (planeCylinderHom S) hfin r (normalGamma diagPlusNormal) w ρ M
    diagOfs (planeRoot hS w ρ M diagOfs) (planeSign hS w ρ M diagOfs) diagPlusNormal_dvd_two hr
    () () (planeSlabRefl diagPlusNormal_dvd_two hS j)
    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) rfl hg rfl hg hoH hHo
    (by change (0 : ℤ) + 2 < _ + 0; omega) (by change (0 : ℤ) + 2 < _ + 0; omega)
    (fun k x hx ↦ cellMap_diagPlusChain_of_mem_collarCells hS rfl k x hx)
    (fun k x hx ↦ cellMap_diagPlusChain_cellTranslate_of_mem_collarCells hS rfl k x hx)
    (collarCells_zero_three_diagPlus hS 0) (collarCells_zero_three_diagPlus hS 0) τ' τ'
    (planeRoot hS w ρ M diagOfs ()) (planeSign hS w ρ M diagOfs ()) 1 hGm hκ hCG hG _
    (fun D ↦ ?_)
    (fun c D η ↦ upperGram_eq_lowerGram_diagPlusChain hS r (by omega) rfl hoH hHo c D η)
    (fun c D η ↦ lowerGram_eq_upperGram_diagPlusChain hS r (by omega) rfl hoH hHo c D η)
  rw [Matrix.mul_one, Matrix.mul_one]
  exact symSlabFock_diagPlus hS hfin r w ρ M hr.ne' rfl rfl rfl hg rfl hg hoH hHo τ' τ' τ' hτ'
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) D _ _ rfl

/-- **The closing slab of a chain along `ℓ₊` is the standard `ℓ₊` slab**: in the background
`τ' · dg`, `g` the seam gauge from the height `H - 1` on (`H = 2j`, `j > 1`), with the closing
parity on the upper Fock states, the dual slab operator of the standard slab with the insertion
`G'` (`G` with every generator multiplied by `g` at its photon site) is that of `τ'` with the
matrix `1` and the insertion `G`: `g` is trivial at the lower crossing sites
(`planeSeamGauge_diagPlus_lower`) and `-1` at the upper ones (`planeSeamGauge_diagPlus_upper`),
where `diag(-g) = 1` cancels the parity (`dualSlabKernel_mul_gaugeLinkField_fockParity`). -/
theorem dualSlabOp_diagPlus_closing (hj : 1 < j) (hv : v = j • planeCylinderHom S diagPlusNormal)
    (hH : H = planeHeight hS v + diagOfs ()) (hg : diagOfs () < H)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (G G' : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (diagOfs ())
      H → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) z.1.1.1 : ℂ))) (G D)) :
    dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r
        (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H - 1)))
        (planeSign hS w ρ M diagOfs ()) (planeRoot hS w ρ M diagOfs ()) fockParity
        (fun _ ↦ 1 / 4) G' =
      dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r
        (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg τ'
        (planeSign hS w ρ M diagOfs ()) (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4) G := by
  have hhigh (q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) ×ₗ
      Fin 2) :
      -((planeSeamGauge hS (H - 1) ((ofLex (ofLex q).1).1.1.1.1 + v) : Circle) : ℂ) = 1 := by
    rw [planeSeamGauge_diagPlus_upper hS hv hH (ofLex (ofLex q).1).1, Circle.coe_neg,
      Circle.coe_one, neg_neg]
  unfold dualSlabOp
  rw [dualSlabKernel_mul_gaugeLinkField_fockParity (planeCylinderHom S) hfin r
    (normalGamma diagPlusNormal) w ρ M diagOfs diagPlusNormal_dvd_two () () v hH hg τ'
    (planeSeamGauge_eq_one_or hS (H - 1)) (planeSeamGauge_diagPlus_lower hS hj hv hH)
    (planeSign hS w ρ M diagOfs ()) (planeRoot hS w ρ M diagOfs ()) (fun _ ↦ 1 / 4) G G' hG]
  simp only [hhigh, fockWeight_one]

end PlusSlab

/-! ### The cells and sites of an open cell of the diagonal frame read along `ℓ₊` -/

section PlusCells

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)

/-- **The height along `ℓ₊` is the second height of the diagonal frame**: `x₁ + x₂`. -/
theorem planeHeight_planeCylinderHom_eq_dotInt_diagFrame (x : Fin 3 → ℤ) :
    planeHeight hS (planeCylinderHom S x) = dotInt (diagFrame 1) x :=
  (planeHeight_planeCylinderHom_diagPlus hS x).trans (dotInt_diagFrame_one x).symm

/-- **A cell of a box of the diagonal frame of doubled `ℓ₊`-range `(2 (h(v) + o), 2 (h(v) + H))`,
read at `v`, lies in the interior of the slab `[o, H]` along `ℓ₊`** (half-width `0`; the instance
of `mem_interiorCells_of_mem_slabCells`). -/
theorem mem_interiorCells_of_mem_boxCells_diagPlus
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) {v : PlaneCylinder S} {o H : ℤ}
    {lo hi : Fin 3 → ℤ} (hlo : lo 1 = 2 * (planeHeight hS v + o))
    (hhi : hi 1 = 2 * (planeHeight hS v + H)) {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ boxCells diagFrame lo hi k) :
    (⟨planeCylinderHom S c.site - v, c.dirs⟩ : CubicalCell (PlaneCylinder S) (Fin 3) k) ∈
      interiorCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H k := by
  have h := hc 1
  rw [hlo, hhi] at h
  exact mem_interiorCells_of_mem_slabCells hS hfin
    (planeHeight_planeCylinderHom_eq_dotInt_diagFrame hS) h

/-- **A cell of a box of the diagonal frame of doubled `ℓ₊`-range `(2 (h(v) + o), 2 (h(v) + H))`,
read at `v`, lies in the window of the slab `[o, H]` along `ℓ₊`** (the instance of
`mem_slabWindowCells_of_mem_slabCells`). -/
theorem mem_slabWindowCells_of_mem_boxCells_diagPlus
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) {v : PlaneCylinder S} {o H : ℤ}
    {lo hi : Fin 3 → ℤ} (hlo : lo 1 = 2 * (planeHeight hS v + o))
    (hhi : hi 1 = 2 * (planeHeight hS v + H)) {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ boxCells diagFrame lo hi k) :
    (⟨planeCylinderHom S c.site - v, c.dirs⟩ : CubicalCell (PlaneCylinder S) (Fin 3) k) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H k := by
  have h := hc 1
  rw [hlo, hhi] at h
  exact mem_slabWindowCells_of_mem_slabCells hS hfin
    (planeHeight_planeCylinderHom_eq_dotInt_diagFrame hS) h

/-- **The fermion sites of an open cell of the diagonal frame of doubled `ℓ₊`-range
`(2 (h(v) + o), 2 (h(v) + H))`, read at `v`, have heights in `(o, H)`.** -/
theorem planeHeight_sub_of_mem_boxSites_diagPlus {s : Type*} {v : PlaneCylinder S}
    {A : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ} {o H : ℤ}
    (hA : A 1 + W * κ 1 = 2 * (planeHeight hS v + o))
    (hW : A 1 + W * (κ 1 + 1) = 2 * (planeHeight hS v + H))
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

/-- **The fermion sites of an open cell of the diagonal frame of doubled `ℓ₊`-range
`(2 (h(v) + o), 2 (h(v) + H))`, read at `v`, lie in the standard block** `2o < 2h ± 1 < 2H`. -/
theorem mem_stdChamberBlock_of_mem_boxSites_diagPlus {s : Type*} {v : PlaneCylinder S}
    {A : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ} {o H : ℤ}
    (hA : A 1 + W * κ 1 = 2 * (planeHeight hS v + o))
    (hW : A 1 + W * (κ 1 + 1) = 2 * (planeHeight hS v + H))
    {x : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s}
    (hx : x ∈ boxSites (realCell diagFrame A W κ)) :
    (planeCylinderHom S x.1.1 - v, x.1.2) ∈
      stdChamberBlock (planeHeight hS) diagPlusNormal o H := by
  obtain ⟨h₁, h₂⟩ := planeHeight_sub_of_mem_boxSites_diagPlus hS hA hW hx
  have hk := leadSign_inv_smul_eq_one_or diagPlusNormal_dvd_two x.1.2
  simp only [stdChamberBlock, chamberKey, Set.mem_ofPred_eq]
  rcases hk with hk | hk <;> rw [hk] <;> omega

include hS in
/-- **The cylinder along `ℓ₊` of a section of `D(a, b, c)` is injective on windows shorter than
the periods**: for `S ≤ D(a, b, c)` inside the plane `x₁ + x₂ = 0`, two lattice points with the
same image, `|Δ(x₁ - x₂)| < 2a` and `|Δx₃| < c`, are equal (the instance of
`eq_of_planeCylinderHom_eq_frame` at the diagonal frame, `D(a, b, c)` its rectangular torus of
height periods `(2a, 2b, c)`). -/
theorem eq_of_planeCylinderHom_eq_diagPlus {a b c : ℤ} (hSΓ : S ≤ diagTorus a b c)
    {x y : Fin 3 → ℤ} (hxy : planeCylinderHom S x = planeCylinderHom S y)
    (h₀ : |x 0 - x 1 - (y 0 - y 1)| < 2 * a) (h₂ : |x 2 - y 2| < c) : x = y := by
  refine eq_of_planeCylinderHom_eq_frame diagFrame_separates (M := ![2 * a, 2 * b, c]) hSΓ
    (a₀ := 1) (fun v hv ↦ ?_) hxy fun μ hμ ↦ ?_
  · rw [dotInt_diagFrame_one, ← diagPlusNormal_dotProduct v]
    exact hS v hv
  · fin_cases μ
    · change |dotInt (diagFrame 0) x - dotInt (diagFrame 0) y| < 2 * a
      rw [dotInt_diagFrame_zero, dotInt_diagFrame_zero]
      exact h₀
    · exact absurd rfl hμ
    · change |dotInt (diagFrame 2) x - dotInt (diagFrame 2) y| < c
      rw [dotInt_diagFrame_two, dotInt_diagFrame_two]
      exact h₂

end PlusCells

/-! ### The slab insertion of a layer of open cells of the diagonal frame along `ℓ₊` -/

section PlusLayer

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

/-- **The slab insertion of a layer of open cells of the diagonal frame along `ℓ₊`** (the case of
`exists_slabLayer_of_mem_admissible` at the open cells `Q_κ = realCell diagFrame O 2H κ` of doubled
offsets `O` and width `H > 0` in every frame height, the layer of `κ₁ = l` read at a point `u` of
height `O₁/2 + H l` on the cylinder along `ℓ₊` of a section `S ≤ D(a, b, c)`, in the standard slab
`[0, H]` of half-width `0`; a step of the proof of [QED3, eq:slab-chessboard-diagonal] (QED3.tex
31a47c5 L2068–2072), "group the cell integrands into layers perpendicular to the first normal"
(L2081), along the normal `ℓ₊` of the operation `D'(n/2, n, n) → D(n/2, n, n)` (L2133–2143); the
source statement is owed, Divergences LP1-GRASSMANN-SLAB): for injective cells `κ_j` of the layer
whose other frame heights lie in one period (`0 ≤ κ_{j,0}`, `H (κ_{j,0} + 1) ≤ 2a`, `0 ≤ κ_{j,2}`,
`H (κ_{j,2} + 1) ≤ c`) and `F_j ∈ 𝒜(Q_{κ_j})`, there is a function `f` of the variables of the
standard slab with values in the Grassmann algebra of the standard block with
* fermion fields at sites of heights in `(0, H)` (off the walls of the standard slab);
* measurable coefficients;
* `‖f(D)‖₁` times the slab weight of the split `θ = 1/4` at most `C` times a slab Gaussian;
* read at `u` on every torus `T : Type` of the cylinder (`q ∘ p = π`) on which the placement of
  the standard block is injective, and placed there, equal to `∏_j ι_π F_j` (`quotRead`). -/
theorem exists_slabLayer_diagPlus
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {H : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H)]
    {r : ℝ} [Fact (0 < r)] {a b c : ℤ} (hSΓ : S ≤ diagTorus a b c) (hH : 0 < H)
    (u : PlaneCylinder S) {O : Fin 3 → ℤ} {k' : ℕ} {κs : Fin k' → Fin 3 → ℤ}
    (hκs : Function.Injective κs) (hκu : ∀ j, O 1 + 2 * H * κs j 1 = 2 * planeHeight hS u)
    (hκ₀ : ∀ j, 0 ≤ κs j 0 ∧ H * (κs j 0 + 1) ≤ 2 * a)
    (hκ₂ : ∀ j, 0 ≤ κs j 2 ∧ H * (κs j 2 + 1) ≤ c)
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * H) (κs j))) :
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
  have hlo : ∀ j, O 1 + 2 * H * κs j 1 = 2 * (planeHeight hS u + diagOfs ()) :=
    fun j ↦ by rw [show diagOfs () = 0 from rfl, add_zero]; exact hκu j
  have hhi : ∀ j, O 1 + 2 * H * (κs j 1 + 1) = 2 * (planeHeight hS u + H) :=
    fun j ↦ by linear_combination hκu j
  refine (exists_slabLayer_of_mem_admissible (δ := 0) hF (fun j j' hjj' ↦ disjoint_realCell
      (by omega) fun h ↦ hjj' (hκs h)) (planeCylinderHom S) u diagFrame_separates
      (lo := fun j μ ↦ O μ + 2 * H * κs j μ)
      (hi := fun j μ ↦ O μ + 2 * H * (κs j μ + 1)) (o := diagOfs ()) (H := H)
      (fun j ↦ cellsIn_realCell_subset_boxCells _ _ _ _ 1)
      (fun j ↦ cellsIn_realCell_subset_boxCells _ _ _ _ (1 + 1))
      (fun j b hb ↦ mem_slabWindowCells_of_mem_boxCells_diagPlus hS hfin (hlo j) (hhi j) hb)
      (fun j σ hσ ↦ mem_slabWindowCells_of_mem_boxCells_diagPlus hS hfin (hlo j) (hhi j) hσ)
      (fun j σ hσ ↦ mem_interiorCells_of_mem_boxCells_diagPlus hS hfin (hlo j) (hhi j)
        (cellsIn_realCell_subset_boxCells _ _ _ _ _ hσ)) ?_
      (P := fun y ↦ y.1 ∈ stdChamberBlock (planeHeight hS) diagPlusNormal (diagOfs ()) H)
      (fun j x hx ↦ mem_stdChamberBlock_of_mem_boxSites_diagPlus hS (hlo j) (hhi j) hx)).elim
    fun f hf ↦ ⟨f, fun D ↦ supportAlg_mono (A := {y : chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H | ∃ j, ∃ x ∈ boxSites (s := Fin 2 ⊕ Fin 2)
        (realCell diagFrame O (2 * H) (κs j)),
          y.1 = ((planeCylinderHom S x.1.1 - u, x.1.2), x.2)})
      (fun y ⟨j, x, hx, hy⟩ ↦ by
        have h := planeHeight_sub_of_mem_boxSites_diagPlus hS (hlo j) (hhi j) hx
        change diagOfs () < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H
        rw [hy]
        exact h) (hf.1 D), hf.2.1, hf.2.2.1, hf.2.2.2⟩
  intro σ hσ σ' hσ' h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hσ
  obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hσ'
  obtain ⟨h1, h2⟩ := CubicalCell.mk.inj h
  have b₀ : O 0 + 2 * H * κs j 0 < 2 * (σ.site 0 - σ.site 1) ∧
      2 * (σ.site 0 - σ.site 1) < O 0 + 2 * H * (κs j 0 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj (0 : Fin 3)
    rwa [dotInt_diagFrame_zero] at h
  have b₀' : O 0 + 2 * H * κs j' 0 < 2 * (σ'.site 0 - σ'.site 1) ∧
      2 * (σ'.site 0 - σ'.site 1) < O 0 + 2 * H * (κs j' 0 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj' (0 : Fin 3)
    rwa [dotInt_diagFrame_zero] at h
  have b₂ : O 2 + 2 * H * κs j 2 < 2 * σ.site 2 ∧
      2 * σ.site 2 < O 2 + 2 * H * (κs j 2 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj (2 : Fin 3)
    rwa [dotInt_diagFrame_two] at h
  have b₂' : O 2 + 2 * H * κs j' 2 < 2 * σ'.site 2 ∧
      2 * σ'.site 2 < O 2 + 2 * H * (κs j' 2 + 1) := by
    have h := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hj' (2 : Fin 3)
    rwa [dotInt_diagFrame_two] at h
  have m₀ := mul_nonneg hH.le (hκ₀ j).1
  have m₀' := mul_nonneg hH.le (hκ₀ j').1
  have m₂ := mul_nonneg hH.le (hκ₂ j).1
  have m₂' := mul_nonneg hH.le (hκ₂ j').1
  have u₀ := (hκ₀ j).2
  have u₀' := (hκ₀ j').2
  have u₂ := (hκ₂ j).2
  have u₂' := (hκ₂ j').2
  refine CubicalCell.ext (eq_of_planeCylinderHom_eq_diagPlus hS hSΓ (sub_left_inj.1 h1) ?_ ?_) h2
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

end PlusLayer

/-! ### The layers of open cells of the diagonal frame along `ℓ₊` on `D(a, b, c)` -/

section PlusLayers

variable {a b c : ℤ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus a b c ∧ diagPlusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hSec in
/-- **The placements of the standard slab along the straight `ℓ₊` chain of `D(a, b, c)` are
injective**: for `b = (N + 1) j`, `j > 0`, and a base point `x₀`, the projection to `D(a, b, c)`
of the slab `l` (`chamberProj` at `x₀ + l j m`, `m = e₁ + e₂`) is injective on the chamber sites of
the standard slab `[0, 2j]` (`AffineSignedPerm.injOn_chamberProj_stdChamberBlock` along the chain
`l ↦ x₀ + l j m`, closed by the period `b m` of `D(a, b, c)`). -/
theorem injOn_chamberProj_diagPlus (x₀ : PlaneCylinder S) {j : ℤ} (hj : 0 < j) {N : ℕ}
    (hb : b = (N + 1) * j) (l : Fin (N + 1)) :
    Set.InjOn (chamberProj (planeProj (le_of_isSection hSec))
        (x₀ + (l : ℕ) • (j • planeCylinderHom S diagPlusNormal)))
      (stdChamberBlock (planeHeight hS) diagPlusNormal (diagOfs ())
        (planeHeight hS (j • planeCylinderHom S diagPlusNormal) + diagOfs ())) := by
  have hv2 : planeHeight hS (j • planeCylinderHom S diagPlusNormal) = 2 * j :=
    planeHeight_zsmul_diagPlusNormal hS j
  have hb0 : 0 < b := by rw [hb]; positivity
  have hg : b • diagPlusNormal ∈ diagTorus a b c :=
    mem_diagTorus.2 ⟨⟨0, by simp [diagPlusNormal]⟩, ⟨1, by simp [diagPlusNormal]; ring⟩,
      ⟨0, by simp [diagPlusNormal]⟩⟩
  have hgΓ : ∀ γ ∈ diagTorus a b c,
      diagPlusNormal ⬝ᵥ (b • diagPlusNormal) ∣ diagPlusNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [dotProduct_smul, diagPlusNormal_dotProduct_self, diagPlusNormal_dotProduct, smul_eq_mul,
      mul_comm]
    exact (mem_diagTorus.1 hγ).2.1
  obtain ⟨s, hs⟩ : ∃ s : Fin (N + 1 + 1) → PlaneCylinder S,
      ∀ i, s i = x₀ + (i : ℕ) • (j • planeCylinderHom S diagPlusNormal) := ⟨_, fun _ ↦ rfl⟩
  have hlast : s (Fin.last (N + 1)) - s 0 = planeCylinderHom S (b • diagPlusNormal) := by
    rw [hs, hs, add_sub_add_left_eq_sub, Fin.val_last, Fin.val_zero, zero_smul, sub_zero,
      map_zsmul, hb, mul_smul, ← Nat.cast_succ, natCast_zsmul]
  have hker : ∀ x, planeProj (le_of_isSection hSec) x = 0 → ∃ k : ℤ,
      x = k • (s (Fin.last (N + 1)) - s 0) := fun x hx ↦ by
    rw [hlast]
    exact exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
  have hπ : planeProj (le_of_isSection hSec) (s (Fin.last (N + 1)) - s 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hP : 0 < planeHeight hS (s (Fin.last (N + 1)) - s 0) := by
    rw [hlast, planeHeight_planeCylinderHom_diagPlus]
    simp only [diagPlusNormal, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one]
    omega
  have hmono : StrictMono fun i ↦ planeHeight hS (s i) + diagOfs () := by
    intro i i' hii'
    simp only [hs, map_add, map_nsmul, hv2, nsmul_eq_mul, diagOfs]
    have : ((i : ℕ) : ℤ) < ((i' : ℕ) : ℤ) := by exact_mod_cast hii'
    nlinarith
  have key := injOn_chamberProj_stdChamberBlock (planeProj (le_of_isSection hSec)) s
    (fun _ ↦ diagOfs ()) diagPlusNormal_dvd_two (surjective_planeProj _) hker hπ hP rfl hmono l
  have hH : chainHeight (h := planeHeight hS) s l =
      planeHeight hS (j • planeCylinderHom S diagPlusNormal) := by
    simp only [chainHeight, hs, Fin.val_succ, Fin.val_castSucc, succ_nsmul,
      add_sub_add_left_eq_sub, add_sub_cancel_left]
  rw [hH, hs, Fin.val_castSucc] at key
  exact key

include hSec in
/-- **The layer insertions of the open cells of the diagonal frame along `ℓ₊` on `D(a, b, c)`**
(the insertions `F_l` of the fold Hölder inequality along `ℓ₊` for `Z[∏_κ G_κ]`; a step of the
proof of [QED3, eq:slab-chessboard-diagonal] (QED3.tex 31a47c5 L2068–2072), "group the cell
integrands into layers perpendicular to the first normal" (L2081), along the normal `ℓ₊` of the
operation `D'(n/2, n, n) → D(n/2, n, n)` (L2133–2143), at walls `x₁ + x₂ ≡ h(x₀) mod H`,
`H = 2j`; the source statement is owed, Divergences LP1-GRASSMANN-SLAB): for a base point `x₀`
and the brick `0 ≤ κ_μ < 2N_μ + 2` of open cells `Q_κ = realCell diagFrame O 2H κ` of doubled
offsets `O` (`O₁ = 2h(x₀)`; any `O₀`, `O₂`, so the offsets of `ℓ₋` in `ℤ` and of `x₃` in `½ℤ`) with
`(2N₀ + 2) H ≤ 2a`, `b = (2N₁ + 2) j`, `(2N₂ + 2) H ≤ c`, and `F_κ ∈ 𝒜(Q_κ)`, there are
insertions `F_l` of the standard slab `[0, H]` along `ℓ₊` with fermion fields at heights in
`(0, H)` and measurable coefficients, each coefficient times the slab weight at most `C_F` times one
slab Gaussian `e^{-κ ∑ F²}`; read at `x₀ + l v` (`v = j m`) on every torus of the cylinder with an
injective placement of the standard block, `F_l` is the product of `ι_π F_κ` over the layer
`κ₁ = l`; and for every seam gauge `G` equal to `1` below the height `H` the even product
`∏_κ ι_π F_κ` on `D(a, b, c)` is the ordered product over the layers `l` of `F_l` read at
`x₀ + l v` and placed there (`injOn_chamberProj_diagPlus`), gauged by `G` on the last layer. -/
theorem exists_slabLayers_diagPlus [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {j : ℤ} {v : PlaneCylinder S} {H : ℤ} (hv : v = j • planeCylinderHom S diagPlusNormal)
    (hH : H = planeHeight hS v + diagOfs ())
    [Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H)]
    {r : ℝ} [Fact (0 < r)] (hj : 0 < j) {N : Fin 3 → ℕ} (ha : (2 * N 0 + 2) * H ≤ 2 * a)
    (hb : b = (2 * N 1 + 2) * j) (hc : (2 * N 2 + 2) * H ≤ c) (x₀ : PlaneCylinder S)
    {O : Fin 3 → ℤ} (ho : O 1 = 2 * planeHeight hS x₀)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * H) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ∃ Fl : Fin (2 * N 1 + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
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
      (∀ (l : Fin (2 * N 1 + 2)) {T : Type} [AddCommGroup T] [Fintype T]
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
            (List.ofFn fun i ↦ quotRead π r (F (Fin.insertNth 1 l
              ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm
                i))) ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1)).prod) ∧
      ∀ G : PlaneCylinder S → Circle, (∀ x, planeHeight hS x < H → G x = 1) →
      ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → ℝ)
        (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus a b c)) (Pi.single i 1))
          (1 + 1)),
        ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b c)) r (F κ)
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus a b c))
            (Pi.single i 1)) r 1), quotRead_mem_even (hF κ) _ _⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ (((((Fin 3 → ℤ) ⧸ diagTorus a b c) ×
                SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _) =
        (List.ofFn fun l : Fin (2 * N 1 + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
          ((if l = Fin.last (2 * N 1 + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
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
  have hH0 : 0 < H := by omega
  obtain ⟨κs, hκs⟩ : ∃ κs : Fin (2 * N 1 + 2) → Fin (Fintype.card (∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2))) → ∀ μ, Fin (2 * N μ + 2), ∀ l i, κs l i =
        Fin.insertNth 1 l ((Fintype.equivFin (∀ i : Fin 2,
          Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm i) := ⟨_, fun _ _ ↦ rfl⟩
  have hinj : ∀ l, Function.Injective fun i μ ↦ ((κs l i μ : ℕ) : ℤ) := fun l i i' h ↦ by
    have h' : κs l i = κs l i' := funext fun μ ↦ Fin.ext (Nat.cast_inj (R := ℤ).1 (congrFun h μ))
    rw [hκs, hκs] at h'
    exact (Fintype.equivFin _).symm.injective (Fin.insertNth_right_injective _ h')
  have hκu : ∀ l i, O 1 + 2 * H * ((κs l i 1 : ℕ) : ℤ) =
      2 * planeHeight hS (x₀ + (l : ℕ) • v) :=
    fun l i ↦ by
      rw [hκs, Fin.insertNth_apply_same, ho, map_add, map_nsmul, nsmul_eq_mul, hH2, hv2]
      ring
  have hbd : ∀ (μ : Fin 3) (κ : Fin (2 * N μ + 2)), 0 ≤ ((κ : ℕ) : ℤ) ∧
      H * (((κ : ℕ) : ℤ) + 1) ≤ (2 * N μ + 2) * H := fun μ κ ↦ by
    have hκ : ((κ : ℕ) : ℤ) + 1 ≤ 2 * N μ + 2 := by have := κ.isLt; omega
    exact ⟨Int.natCast_nonneg _, by nlinarith⟩
  have hb' : b = ((2 * N 1 + 1 : ℕ) + 1) * j := by rw [hb]; push_cast; ring
  have hq : ∀ l : Fin (2 * N 1 + 2), Function.Injective fun y : chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
        (chamberProj (planeProj hSΓ) (x₀ + (l : ℕ) • v) y.1.1, y.1.2) := fun l ↦ by
    subst hv hH
    exact injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2) (planeProj hSΓ) _
      (injOn_chamberProj_diagPlus hSec hS x₀ hj hb' l)
  choose f hfS hfm hfC hfT using fun l : Fin (2 * N 1 + 2) ↦
    exists_slabLayer_diagPlus hS hfin hSΓ hH0 (x₀ + (l : ℕ) • v) (hinj l) (hκu l)
    (fun i ↦ ⟨(hbd 0 _).1, (hbd 0 _).2.trans ha⟩) (fun i ↦ ⟨(hbd 2 _).1, (hbd 2 _).2.trans hc⟩)
    (F := fun i ↦ F (κs l i)) fun i ↦ hF _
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
        (Fin.insertNthEquiv (fun μ : Fin 3 ↦ Fin (2 * N μ + 2)) 1)) (fun p ↦ X (κs p.1 p.2)) X
          fun p ↦ by rw [hκs]; rfl).symm).trans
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

end PlusLayers

/-! ### The weights of a level of sites and the fold insertions -/

section PlusFoldIns

variable {S : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℤ} (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)
  [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)

/-- **The weights `√|c|` of the crossing modes of a level of sites through a mirror are invariant
under the translation of the modes along the mirrors** (`d` of height `0`; the hypothesis `hα` of
`chamberFunctional_slabTwist_eq_tsum_inner` at the levels of sites,
`AffineSignedPerm.slabCross_level_modeRelabel`). -/
theorem planeRoot_modeRelabel (hm : m ⬝ᵥ m ∣ 2) {d : PlaneCylinder S} (hd : planeHeight hS d = 0)
    (o : Unit) (q : chainMode (planeHeight hS) m (Fin 2 ⊕ Fin 2) (diagOfs o) ×ₗ Fin 2) :
    planeRoot hS w ρ M diagOfs o (modeRelabel (chainModeTranslate (planeHeight hS) m
      (Fin 2 ⊕ Fin 2) hd (diagOfs o)) q) = planeRoot hS w ρ M diagOfs o q := by
  change (√‖slabCross (planeHeight hS) m (planeCylinderHom S) (normalGamma m) w ρ M
    (fun _ ↦ 1) 0 (modeRelabel (chainModeTranslate (planeHeight hS) m (Fin 2 ⊕ Fin 2) hd
      (diagOfs o)) q)‖ : ℂ) = (√‖slabCross (planeHeight hS) m (planeCylinderHom S)
        (normalGamma m) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)
  rw [slabCross_level_modeRelabel hd hm (planeHeight_planeCylinderHom hS)
    QuotientAddGroup.mk_surjective (signedPerm_planeRefl hm hS) ⟨0, map_zero _⟩
    (planeRefl_of_planeHeight_eq_zero hm hS) (spinMatrix_normalGamma m) w ρ M]

end PlusFoldIns

/-! ### The bounds of the fold insertions -/

section FoldInsBound

variable {V I : Type*} [Finite I] [LinearOrder I]

/-- **The coefficients of the fold insertions are measurable** if those of `G` are, for a
measurable mirror `μ` and a conjugate-linear reflection `Θ` of the values
(`ExteriorAlgebra.measurable_repr_semilinearMap`). -/
theorem measurable_repr_slabFoldIns [MeasurableSpace V] {μ : V → V} (hμ : Measurable μ)
    {Θ : ExteriorAlgebra ℂ (I → ℂ) → ExteriorAlgebra ℂ (I → ℂ)}
    (hΘ : ∃ f : ExteriorAlgebra ℂ (I → ℂ) →ₛₗ[starRingEnd ℂ] ExteriorAlgebra ℂ (I → ℂ), ⇑f = Θ)
    {G : V → ExteriorAlgebra ℂ (I → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (G D) K) (l : ℕ)
    (K : Finset I) :
    Measurable fun D ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (slabFoldIns μ Θ G l D) K := by
  obtain ⟨f, rfl⟩ := hΘ
  unfold slabFoldIns
  split_ifs
  · exact hGm K
  · exact ExteriorAlgebra.measurable_repr_semilinearMap Complex.continuous_conj.measurable f
      (x := fun D ↦ G (μ D)) (fun S ↦ (hGm S).comp hμ) K

/-- **The fold insertions are dominated with one constant for all slabs** if `G` is, also after a
linear map `g` of the values: for a mirror `μ` preserving the weight `W ≥ 0` and the bound
`Γ ≥ 0` and a conjugate-linear reflection `Θ`, `‖(fold G)_K‖ W ≤ C Γ` and `‖(g (fold G))_K‖ W ≤
C Γ` (`ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le`). -/
theorem exists_norm_repr_slabFoldIns_mul_le {μ : V → V} {W Γ : V → ℝ} (hW0 : ∀ D, 0 ≤ W D)
    (hΓ0 : ∀ D, 0 ≤ Γ D) (hW : ∀ D, W (μ D) = W D) (hΓ : ∀ D, Γ (μ D) = Γ D)
    {Θ : ExteriorAlgebra ℂ (I → ℂ) → ExteriorAlgebra ℂ (I → ℂ)}
    (hΘ : ∃ f : ExteriorAlgebra ℂ (I → ℂ) →ₛₗ[starRingEnd ℂ] ExteriorAlgebra ℂ (I → ℂ), ⇑f = Θ)
    (g : ExteriorAlgebra ℂ (I → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (I → ℂ))
    {G : V → ExteriorAlgebra ℂ (I → ℂ)} {CG : ℝ} (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (G D) K‖ * W D ≤ CG * Γ D) :
    ∃ C, 0 ≤ C ∧ ∀ (l : ℕ) D K,
      ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (slabFoldIns μ Θ G l D) K‖ * W D ≤ C * Γ D ∧
      ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (g (slabFoldIns μ Θ G l D)) K‖ * W D ≤
        C * Γ D := by
  obtain ⟨f, rfl⟩ := hΘ
  obtain ⟨Cf, hCf0, hCf⟩ := ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le f
  obtain ⟨Cg, hCg0, hCg⟩ := ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le g
  have hC1 : 0 ≤ CG + Cf * CG := add_nonneg hCG (mul_nonneg hCf0 hCG)
  have hF : ∀ (l : ℕ) D K, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (slabFoldIns μ f G l D) K‖ *
      W D ≤ (CG + Cf * CG) * Γ D := fun l D K ↦ by
    unfold slabFoldIns
    split_ifs
    · exact (hG D K).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hCf0 hCG)) (hΓ0 D))
    · have h := hCf (G (μ D)) (hW0 (μ D)) (fun S ↦ hG (μ D) S) K
      rw [hW, hΓ] at h
      refine h.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCG) (hΓ0 D)
  refine ⟨(CG + Cf * CG) + Cg * (CG + Cf * CG), add_nonneg hC1 (mul_nonneg hCg0 hC1),
    fun l D K ↦ ⟨(hF l D K).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hCg0 hC1)) (hΓ0 D)), ?_⟩⟩
  refine (hCg _ (hW0 D) (fun S ↦ hF l D S) K).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1) (hΓ0 D)

end FoldInsBound

/-! ### No plaquette lies in an `ℓ₊` level -/

section PlusCollar

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}

/-- **No plaquette lies in an `ℓ₊` level**: the cells in a level have their directions in the
mirror, which contains only `e₃`, and a plaquette has two directions. -/
theorem collarCells_zero_two_diagPlus (o : ℤ) :
    collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o 2 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have h := (of_mem_collarCells_zero diagPlusNormal_dvd_two hS hc).2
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

end PlusCollar

/-! ### The straight chain along `ℓ₊` on `D(a, b, c)` -/

section PlusChain

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  {j : ℤ} {k : ℕ} (hb : (b : ℤ) = (2 * k + 2) * j) (x₀ : PlaneCylinder S)
  {v : PlaneCylinder S} (hv : v = j • planeCylinderHom S diagPlusNormal)

include hSec hb hv in
/-- **The straight `ℓ₊` chain of `2k + 2` slabs closes on `D(a, b, c)`**, `b = (2k + 2) j`: the
chain `x₀ + l v`, `v = j m`, ends at `x₀ + [b e₊]`, whose projection is `0`, and the kernel of the
projection is generated by it (`exists_eq_zsmul_of_planeProj_eq_zero`). -/
theorem planeProj_diagPlus_chain :
    (∀ y, planeProj (le_of_isSection hSec) y = 0 → ∃ n : ℤ, y = n •
      ((x₀ + ((Fin.last (2 * k + 2) : Fin (2 * k + 2 + 1)) : ℕ) • v) -
        (x₀ + ((0 : Fin (2 * k + 2 + 1)) : ℕ) • v))) ∧
      planeProj (le_of_isSection hSec)
        ((x₀ + ((Fin.last (2 * k + 2) : Fin (2 * k + 2 + 1)) : ℕ) • v) -
          (x₀ + ((0 : Fin (2 * k + 2 + 1)) : ℕ) • v)) = 0 := by
  have hcl := closing_diagTorus_diagPlus (a : ℤ) (b : ℤ) (c : ℤ)
  have hlast : (x₀ + ((Fin.last (2 * k + 2) : Fin (2 * k + 2 + 1)) : ℕ) • v) -
      (x₀ + ((0 : Fin (2 * k + 2 + 1)) : ℕ) • v) = planeCylinderHom S ![(b : ℤ), b, 0] := by
    rw [Fin.val_last, Fin.val_zero, zero_smul, add_zero, add_sub_cancel_left, hv, ← map_zsmul,
      ← map_nsmul]
    congr 1
    funext i
    fin_cases i <;> simp [diagPlusNormal, hb]
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hcl.1 hcl.2 y hy
    exact ⟨n, by rw [hlast, hn]⟩
  · rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hcl.1

end PlusChain

/-! ### The fold Hölder inequality along `ℓ₊` for `D'(a, b, c) → D(a, b, c)` -/

section PlusHolder

open scoped InnerProductSpace

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  {j : ℤ} (hj : 1 < j) {k : ℕ} (hb : (b : ℤ) = (2 * k + 2) * j) (x₀ : PlaneCylinder S)
  {v : PlaneCylinder S} (hv : v = j • planeCylinderHom S diagPlusNormal) {H : ℤ}
  (hH : H = planeHeight hS v + diagOfs ()) (hg : diagOfs () < H) (ea ec : ℤ)

include hSec hj hb hv in
/-- **The trace formula of `D'(a, b, c)` along `ℓ₊`** (reduction of [LP1] `eq:slab-trace`,
QED3.tex 31a47c5 L1836–1841, on the torus `𝕋 = D'(a, b, c)` of the operation
`D'(n/2, n, n) → D(n/2, n, n)` along `ℓ₊`, L2140–2143, whose closing vector `b e₊` points along
the normal, to insertions `F_l` of the standard slab; the source statement is owed, Divergences
LP1-GRASSMANN-SLAB): on the cylinder of the cross-section `S` of `D(a, b, c)` along `ℓ₊`,
`b = (2k + 2) j`, `j > 1`, the straight chain `x₀ + l v`, `v = j m`, of `2k + 2` standard slabs
of height `H = 2j` closes on `b e₊` (`planeProj_diagPlus_chain`), and the background of the
characters `(-1)^{ea}`, `+1`, `(-1)^{ec}` on `a e₋`, `b e₊`, `c e₃` reads `τ'` (its read from `x₀`)
on every slab (`diagTorusBackground_zero_linkEquiv_add`). For `w ≥ 0`, `|ρ| ≤ 1`, insertions `F_l`
with measurable coefficients dominated by a slab Gaussian and an observable `Φ` placing `F_l` on
the slab `l`, in the eigenframe of the normal, `Z_{D'}[Φ] = Tr (U 𝔖[F_{2k+1}] ⋯ 𝔖[F_0])` in every
countable Hilbert basis of the dual mirror space, `U` the unitary closing operator at the shear
`d = 0` and the gauge `g = 1` (`dualClosingOp`; `chamberFunctional_slabTwist_eq_tsum_inner`). -/
theorem chamberFunctional_diagTorus_diagPlus_twist_eq_tsum_inner (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (diagOfs ()) H → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
        (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v
          (diagOfs ()) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v (diagOfs ()) D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ))) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
          (F l (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ()) H
              (A, z)))).prod)
    {ι' : Type*} [Countable ι'] (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma
      (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs)).prod (Measure.count :
        Measure (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs c) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (normalGamma diagPlusNormal) w ρ M (diagTorusBackground a b c ea 0 ec) r Φ =
      ∑' i, ⟪B i, (dualClosingOp (m := diagPlusNormal) (Sp := Fin 2 ⊕ Fin 2)
        (planeCylinderHom S) hfin r diagOfs (map_zero (planeHeight hS)) v 1 *
        (List.ofFn fun l : Fin (2 * k + 2) ↦ dualSlabOp (planeHeight hS) diagPlusNormal
          (planeCylinderHom S) hfin r (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg
          (readLinkField (planeProj (le_of_isSection hSec)) x₀
            (diagTorusBackground a b c ea 0 ec)) (planeSign hS w ρ M diagOfs ())
          (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4) (F l.rev)).prod) (B i)⟫_ℂ := by
  have hSΓ := le_of_isSection hSec
  have hv2 : planeHeight hS v = 2 * j := by rw [hv]; exact planeHeight_zsmul_diagPlusNormal hS j
  have hH2 : H = 2 * j := by rw [hH, hv2]; simp only [diagOfs, add_zero]
  have hch := planeProj_diagPlus_chain hSec hb x₀ hv
  -- the background of `D'` reads the same on every slab
  have hτ : ∀ n : ℕ, readLinkField (planeProj hSΓ) (x₀ + n • v)
      (diagTorusBackground a b c ea 0 ec) =
        readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) := fun n ↦ by
    have e : n • v = planeCylinderHom S (((n : ℤ) * j) • diagPlusNormal) := by
      rw [hv, map_zsmul, mul_smul, natCast_zsmul]
    rw [e]
    exact readLinkField_add_planeCylinderHom hSΓ
      (fun x ν ↦ diagTorusBackground_zero_linkEquiv_add ea ec x _ ν) x₀
  have hgap : ∀ i : Fin (2 * k + 2), planeHeight hS (x₀ + ((i.castSucc : Fin (2 * k + 2 + 1)) :
      ℕ) • v) + diagOfs () + 2 < planeHeight hS (x₀ + ((i.succ : Fin (2 * k + 2 + 1)) : ℕ) • v) +
        diagOfs () := fun i ↦ by
    simp only [map_add, map_nsmul, hv2, Fin.val_succ, Fin.val_castSucc, nsmul_eq_mul, diagOfs]
    push_cast
    nlinarith
  have hstep : ∀ l : Fin (2 * k + 2), (x₀ + ((l.succ : Fin (2 * k + 2 + 1)) : ℕ) • v) -
      (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v) =
        v + if l = Fin.last (2 * k + 1) then (0 : PlaneCylinder S) else 0 := fun l ↦ by
    rw [ite_self, add_zero, Fin.val_succ, Fin.val_castSucc, succ_nsmul, add_sub_add_left_eq_sub,
      add_sub_cancel_left]
  have hone : ∀ x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2 → ℂ), ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs ()) H ↦ (((1 : PlaneCylinder S → Circle) z.1.1.1 : Circle) : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs ()) H ↦ (((1 : PlaneCylinder S → Circle) z.1.1.1 : Circle) : ℂ))) x = x :=
    fun x ↦ by
      have h1 : (diagonal fun z : chainBlockSite (planeHeight hS) diagPlusNormal
          (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦ (((1 : PlaneCylinder S → Circle) z.1.1.1 : Circle) :
            ℂ)) = 1 := by
        rw [← diagonal_one]
        congr 1
      rw [h1, pairMap_one_one, ExteriorAlgebra.map_id, AlgHom.id_apply]
  refine chamberFunctional_slabTwist_eq_tsum_inner (planeCylinderHom S) (planeProj hSΓ) hfin r
    diagOfs (normalGamma diagPlusNormal) w ρ M (diagTorusBackground a b c ea 0 ec)
    (planeRoot hS w ρ M diagOfs) (planeSign hS w ρ M diagOfs) (map_zero (planeHeight hS)) hr
    diagPlusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagPlusNormal_dvd_two) (surjective_planeProj _)
    (k := k) (s := fun i : Fin (2 * k + 2 + 1) ↦ x₀ + (i : ℕ) • v) hch.1 hch.2 () hgap
    (fun l ↦ slabCross_diagPlus hS w ρ M hw hρ _ _ ())
    (fun q ↦ planeRoot_modeRelabel hS w ρ M diagPlusNormal_dvd_two (map_zero _) () q)
    (fun _ ↦ 1 / 4) (fun _ ↦ rfl) (v := v) (H := H) hstep hH hg
    (by rw [hH2]; change (0 : ℤ) + 2 < 2 * j; omega)
    (readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec)) (g := 1)
    (fun _ ↦ Or.inl rfl) (fun _ ↦ rfl)
    (fun l ℓ _ ↦ by rw [gaugeLinkField_one, mul_one, ite_self, hτ]) hFm hκ hCF hF
    (fun A z ↦ (hΦ A z).trans (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_)))) B
  split_ifs
  · exact (congrArg (ExteriorAlgebra.map _) (hone _)).symm
  · rfl

include hSec hj hb hv in
/-- **The folded partition function of `D(a, b, c)` along `ℓ₊` is a Schatten norm** (reduction of
the first line of [LP1] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988, on the straightened
torus `𝕋⁰ = D(a, b, c)` of the operation `D'(n/2, n, n) → D(n/2, n, n)` along `ℓ₊`, L2140–2143, to
an insertion `G` of the standard slab; the source statement is owed, Divergences
LP1-GRASSMANN-SLAB): on the chain `x₀ + l v` of `planeProj_diagPlus_chain` from a point `x₀` of
height `1`, the background of the characters `(-1)^{ea}`, `-1`, `(-1)^{ec}` on `a e₋`, `b e₊`,
`c e₃` reads `τ'` (the read from `x₀` of the background with `+1` on `b e₊`) on the slabs below
the last one and `τ' · dg` on the last one, `g` the seam gauge from the height `H - 1`
(`readLinkField_antidiagCoordSeam_diagPlus_low`, `_high`). For `w ≥ 0`, `|ρ| ≤ 1`, an insertion
`G` of the standard slab with measurable coefficients dominated by the slab Gaussian and an
observable `Ψ` placing the fold insertions of `G` (`slabFoldIns`: the reflected variables
`slabMirrorVar` and the Grassmann reflection `slabReflectIns` in the plane `j`), the seam gauge
multiplying the generators of the last one, in the eigenframe of the normal,
`Z_D[Ψ] = Tr ((𝔖[G]⋆ 𝔖[G])^{k+1})` in every countable Hilbert basis of the dual mirror space
(`chamberFunctional_slabFold_eq_tsum_inner`, `dualSlabOp_diagPlus_reflect`,
`dualSlabOp_diagPlus_closing`). -/
theorem chamberFunctional_diagTorus_diagPlus_fold_eq_tsum_inner (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hx₀ : planeHeight hS x₀ = 1)
    (hoH : diagOfs () + H = 2 * j) (hHo : H + diagOfs () = 2 * j)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (diagOfs ()) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v
          (diagOfs ()) D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v (diagOfs ()) D)
    {Ψ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ))) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
              (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))
              (slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                (slabReflectIns diagPlusNormal_dvd_two
                  (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                  (diagonal (normalSign diagPlusNormal)) hoH hoH) G l D)
            else slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                (slabReflectIns diagPlusNormal_dvd_two
                  (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                  (diagonal (normalSign diagPlusNormal)) hoH hoH) G l)
            (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ())
                H (A, z)))).prod)
    {ι' : Type*} [Countable ι'] (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma
      (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs)).prod (Measure.count :
        Measure (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs c) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (normalGamma diagPlusNormal) w ρ M (diagTorusBackground a b c ea 1 ec) r Ψ =
      ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagPlusNormal
          (planeCylinderHom S) hfin r (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg
          (readLinkField (planeProj (le_of_isSection hSec)) x₀
            (diagTorusBackground a b c ea 0 ec)) (planeSign hS w ρ M diagOfs ())
          (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4) G) *
        dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r
          (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg
          (readLinkField (planeProj (le_of_isSection hSec)) x₀
            (diagTorusBackground a b c ea 0 ec)) (planeSign hS w ρ M diagOfs ())
          (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4) G) ^ (k + 1)) (B i)⟫_ℂ := by
  have hSΓ := le_of_isSection hSec
  have hv2 : planeHeight hS v = 2 * j := by rw [hv]; exact planeHeight_zsmul_diagPlusNormal hS j
  have hH2 : H = 2 * j := by rw [hH, hv2]; simp only [diagOfs, add_zero]
  have hch := planeProj_diagPlus_chain hSec hb x₀ hv
  -- the transverse background `τ'` and its symmetries
  have hsplit : readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) =
      readLinkField (planeProj hSΓ) x₀ (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c)) ^ ea *
        readLinkField (planeProj hSΓ) x₀
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c)) ^ ec := by
    funext ℓ
    simp only [readLinkField, diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero, mul_one]
  have hτr : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j)
      (readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec)) =
        readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) := by
    rw [hsplit, reflectLinkField_mul, reflectLinkField_zpow, reflectLinkField_zpow,
      reflectLinkField_planeSlabRefl_diagCoordSeam, reflectLinkField_planeSlabRefl_axisCoordSeam]
  have hτ : ∀ n : ℕ, readLinkField (planeProj hSΓ) (x₀ + n • v)
      (diagTorusBackground a b c ea 0 ec) =
        readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) := fun n ↦ by
    have e : n • v = planeCylinderHom S (((n : ℤ) * j) • diagPlusNormal) := by
      rw [hv, map_zsmul, mul_smul, natCast_zsmul]
    rw [e]
    exact readLinkField_add_planeCylinderHom hSΓ
      (fun x ν ↦ diagTorusBackground_zero_linkEquiv_add ea ec x _ ν) x₀
  have hxl : ∀ n : ℕ, planeHeight hS (x₀ + n • v) = 2 * j * n + 1 := fun n ↦ by
    rw [map_add, map_nsmul, hv2, hx₀, nsmul_eq_mul]
    ring
  -- the reads of `D` on the windows of the slabs
  have hu : ∀ l : Fin (2 * k + 2), ∀ ℓ ∈ slabWindowCells
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (diagOfs ()) H 1,
      readLinkField (planeProj hSΓ) (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v)
        (diagTorusBackground a b c ea 1 ec) ℓ =
      (if l = Fin.last (2 * k + 1) then
        readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) *
          gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H - 1))
        else readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec)) ℓ :=
    fun l ℓ hℓ ↦ by
      rw [hH2] at hℓ
      rw [diagTorusBackground_one_eq_mul]
      change readLinkField (planeProj hSΓ) (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v)
          (diagTorusBackground a b c ea 0 ec) ℓ *
        readLinkField (planeProj hSΓ) (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v)
          (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) ℓ = _
      rw [hτ]
      split_ifs with hl
      · rw [readLinkField_antidiagCoordSeam_diagPlus_high hS hSΓ hj.le (K := 2 * k + 2)
          (by omega) hb (by rw [hxl, hl, Fin.val_castSucc, Fin.val_last]; push_cast; ring) hℓ,
          hH2]
        rfl
      · rw [readLinkField_antidiagCoordSeam_diagPlus_low hS hSΓ hj.le (K := 2 * k + 2)
          (l := ((l : ℕ) : ℤ)) (by positivity) (by have := Fin.val_lt_last hl; omega) hb
          (by rw [hxl, Fin.val_castSucc]) hℓ, mul_one]
  have hgap : ∀ i : Fin (2 * k + 2), planeHeight hS (x₀ + ((i.castSucc : Fin (2 * k + 2 + 1)) :
      ℕ) • v) + diagOfs () + 2 < planeHeight hS (x₀ + ((i.succ : Fin (2 * k + 2 + 1)) : ℕ) • v) +
        diagOfs () := fun i ↦ by
    simp only [map_add, map_nsmul, hv2, Fin.val_succ, Fin.val_castSucc, nsmul_eq_mul, diagOfs]
    push_cast
    nlinarith
  have hstep : ∀ l : Fin (2 * k + 2), (x₀ + ((l.succ : Fin (2 * k + 2 + 1)) : ℕ) • v) -
      (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v) = v := fun l ↦ by
    rw [Fin.val_succ, Fin.val_castSucc, succ_nsmul, add_sub_add_left_eq_sub, add_sub_cancel_left]
  -- the fold insertions: measurable and dominated
  have hθ := planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j
  have hΘ := exists_semilinearMap_eq_slabReflectIns diagPlusNormal_dvd_two
    (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j) hθ (Fin 2 ⊕ Fin 2)
    (diagonal (normalSign diagPlusNormal)) hoH hoH
  have hμ := measurable_slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ
    (e := fun i ↦ planeCylinderHom S (Pi.single i 1)) (hfin := hfin) (δ := 0) (k := 1) hoH hHo
  have hempty := collarCells_zero_two_diagPlus hS (hfin := hfin)
  have hW : ∀ D, slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) v (diagOfs ())
        (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ hoH hHo D) =
      slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v
        (diagOfs ()) D := fun D ↦
    slabWeight_slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ le_rfl
      (v := v) (v' := v) hH hH hoH hHo (by rw [hv2]; change (0 : ℤ) ≤ 2 * j + 0; omega)
      (fun c hc ↦ by rw [hempty] at hc; simp at hc) (fun c hc ↦ by rw [hempty] at hc; simp at hc)
      (collarCells_zero_three_diagPlus hS _) (collarCells_zero_three_diagPlus hS _) D
  have hGa : ∀ D, slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v
      (diagOfs ()) (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ hoH hHo D) =
      slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v (diagOfs ()) D :=
    fun D ↦ slabGauss_slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ le_rfl κ
      (v := v) (v' := v) hoH hHo (hempty _) (hempty _) D
  refine (exists_norm_repr_slabFoldIns_mul_le (fun D ↦ slabWeight_nonneg (r := r) _ D)
    (fun D ↦ slabGauss_nonneg (r := r) κ D) hW hGa hΘ (ExteriorAlgebra.map (pairMap
      (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
      (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))).toLinearMap
    hCG hG).elim fun C hC ↦ ?_
  exact chamberFunctional_slabFold_eq_tsum_inner (planeCylinderHom S) (planeProj hSΓ) hfin r
    diagOfs (normalGamma diagPlusNormal) w ρ M (diagTorusBackground a b c ea 1 ec)
    (planeRoot hS w ρ M diagOfs) (planeSign hS w ρ M diagOfs) hr diagPlusNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagPlusNormal_dvd_two) (surjective_planeProj _)
    (k := k) (s := fun i : Fin (2 * k + 2 + 1) ↦ x₀ + (i : ℕ) • v) hch.1 hch.2 () hgap
    (fun l ↦ slabCross_diagPlus hS w ρ M hw hρ _ _ ()) (fun _ ↦ 1 / 4) (v := v) (H := H) hstep
    hH hg (readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec))
    (readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) *
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H - 1))) hu
    (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ hoH hHo)
    (slabReflectIns diagPlusNormal_dvd_two (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
      hθ (Fin 2 ⊕ Fin 2) (diagonal (normalSign diagPlusNormal)) hoH hoH)
    (ExteriorAlgebra.map (pairMap
      (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
      (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))) G
    (dualSlabOp_diagPlus_reflect hS hfin r w ρ M hr hj hv hH hg hoH hHo _ hτr hGm hκ hCG hG)
    (dualSlabOp_diagPlus_closing hS hfin r w ρ M hj hv hH hg _ _ _ fun _ ↦ rfl)
    (fun l : Fin (2 * k + 2) ↦ if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map
        (pairMap (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
        (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))
        (slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ hoH hHo)
          (slabReflectIns diagPlusNormal_dvd_two (signedPerm_planeSlabRefl diagPlusNormal_dvd_two
            hS j) hθ (Fin 2 ⊕ Fin 2) (diagonal (normalSign diagPlusNormal)) hoH hoH) G l D)
      else slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ hoH hHo)
          (slabReflectIns diagPlusNormal_dvd_two (signedPerm_planeSlabRefl diagPlusNormal_dvd_two
            hS j) hθ (Fin 2 ⊕ Fin 2) (diagonal (normalSign diagPlusNormal)) hoH hoH) G l)
    (fun _ ↦ rfl)
    (fun l K ↦ by
      by_cases hl : l = Fin.last (2 * k + 1)
      · rw [ite_eq_left hl]
        exact ExteriorAlgebra.measurable_repr_semilinearMap measurable_id (ExteriorAlgebra.map
          (pairMap (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal
            (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
          (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
            (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))).toLinearMap
          (measurable_repr_slabFoldIns hμ hΘ hGm l) K
      · rw [ite_eq_right hl]
        exact measurable_repr_slabFoldIns hμ hΘ hGm l K)
    hκ hC.1
    (fun l D K ↦ by
      by_cases hl : l = Fin.last (2 * k + 1)
      · rw [ite_eq_left hl]
        exact (hC.2 l D K).2
      · rw [ite_eq_right hl]
        exact (hC.2 l D K).1)
    hΨ B

omit [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))] in
include hSec hj hb hv hH in
/-- **The fold Hölder inequality along `ℓ₊` for `D'(a, b, c) → D(a, b, c)`** (reduction of the
second line of [LP1] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988, for the operation
`D'(n/2, n, n) → D(n/2, n, n)` along `ℓ₊` of `eq:slab-three-untwistings`, L2133–2143, to
insertions `F_l` of the standard slab, in the eigenframe of the normal; the source statement is
owed, Divergences LP1-GRASSMANN-SLAB): on the chain `x₀ + l v` from a point of height `1`,
`v = j m`, `j > 1`, `b = (2k + 2) j`, for `w ≥ 0`, `|ρ| ≤ 1`, insertions `F_l` of the standard
slab with measurable coefficients dominated by a slab Gaussian, an observable `Φ` of `D'` placing
`F_l` on the slab `l` and observables `Ψ_l` of `D` placing the fold of `F_l`, the seam gauge from
`H - 1` on the generators of its last insertion, `‖Z_{D'}[Φ]‖^{2k+2} ≤ ∏_l ‖Z_D[Ψ_l]‖`
(`chamberFunctional_diagTorus_diagPlus_twist_eq_tsum_inner`,
`chamberFunctional_diagTorus_diagPlus_fold_eq_tsum_inner`,
`norm_pow_le_prod_of_eq_tsum_inner_dualSlabOp`). -/
theorem norm_chamberFunctional_diagTorus_diagPlus_pow_le (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hx₀ : planeHeight hS x₀ = 1)
    (hoH : diagOfs () + H = 2 * j) (hHo : H + diagOfs () = 2 * j)
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (diagOfs ()) H → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
        (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v
          (diagOfs ()) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v (diagOfs ()) D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ))) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
          (F l (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ()) H
              (A, z)))).prod)
    {Ψ : Fin (2 * k + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ
        (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ (n : Fin (2 * k + 2))
      (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ n ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ))) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
              (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))
              (slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                (slabReflectIns diagPlusNormal_dvd_two
                  (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                  (diagonal (normalSign diagPlusNormal)) hoH hoH) (F n) l D)
            else slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                (slabReflectIns diagPlusNormal_dvd_two
                  (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                  (diagonal (normalSign diagPlusNormal)) hoH hoH) (F n) l)
            (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ())
                H (A, z)))).prod) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (normalGamma diagPlusNormal) w ρ M (diagTorusBackground a b c ea 0 ec) r Φ‖ ^
          (2 * k + 2) ≤
      ∏ n : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (normalGamma diagPlusNormal) w ρ M
          (diagTorusBackground a b c ea 1 ec) r (Ψ n)‖ := by
  have hv2 : planeHeight hS v = 2 * j := by rw [hv]; exact planeHeight_zsmul_diagPlusNormal hS j
  have hH2 : H = 2 * j := by rw [hH, hv2]; simp only [diagOfs, add_zero]
  have hg : diagOfs () < H := by rw [hH2]; change (0 : ℤ) < 2 * j; omega
  let _ (t : ℤ) : Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) t) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagPlusNormal_dvd_two hfin t
    Fintype.ofFinite _
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the dual mirror space
  let _ : MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  refine (exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r diagOfs
    (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
      (diagOfs c) ×ₗ Fin 2))).elim fun _ h ↦ h.elim fun _ hB ↦ hB.elim fun B ↦ ?_
  exact norm_pow_le_prod_of_eq_tsum_inner_dualSlabOp (planeCylinderHom S) hfin r
    (normalGamma diagPlusNormal) w ρ M diagOfs (planeRoot hS w ρ M diagOfs)
    (planeSign hS w ρ M diagOfs) (map_zero (planeHeight hS)) diagPlusNormal_dvd_two hr () v hH hg
    (by rw [hH2]; change (0 : ℤ) + 2 < 2 * j; omega)
    (readLinkField (planeProj (le_of_isSection hSec)) x₀ (diagTorusBackground a b c ea 0 ec)) 1
    (fun _ ↦ 1 / 4) hFm hκ hCF hF B
    (chamberFunctional_diagTorus_diagPlus_twist_eq_tsum_inner hSec hS hfin r w ρ M hj hb x₀ hv
      hH hg ea ec hr hw hρ hFm hκ hCF hF hΦ B)
    fun n ↦ chamberFunctional_diagTorus_diagPlus_fold_eq_tsum_inner hSec hS hfin r w ρ M hj hb x₀
      hv hH hg ea ec hr hw hρ hx₀ hoH hHo (hFm n) hκ hCF (hF n) (hΨ n) B

omit [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))] in
open scoped Kronecker in
include hSec hj hb hv hH in
/-- **The fold Hölder inequality along `ℓ₊` for `D'(a, b, c) → D(a, b, c)` in the Pauli frame**
(reduction of the second line of [LP1] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988, for
the operation `D'(n/2, n, n) → D(n/2, n, n)` along `ℓ₊` of `eq:slab-three-untwistings`,
L2133–2143, to insertions `F_l` of the standard slab, with the source's spin matrices
`γ_μ = diag(σ_μ, -σ_μ)` (L744) and the reflection `Θ` of `eq:reg-grassmann-reflection` (L1136) at
`γ_{m̂}`; the source statement is owed, Divergences LP1-GRASSMANN-SLAB): with the data of
`norm_chamberFunctional_diagTorus_diagPlus_pow_le` and observables `Ψ_l` of `D` placing the folds
of `F_l` by `Θ` (`slabReflectIns` at `γ_{m̂}`), `‖Z_{D'}[Φ]‖^{2k+2} ≤ ∏_l ‖Z_D[Ψ_l]‖`. The rotation
`ℓ_{V ⊕ V}` of the spinor generators, `V` the eigenframe of `σ · m̂`
(`chamberFunctional_normalGamma`), carries both sides to the eigenframe block by block
(`ExteriorAlgebra.map_pairMap_one_kronecker_map_extendByZero`, `injOn_chamberProj_diagPlus`),
commutes with the seam gauge
(`ExteriorAlgebra.map_pairMap_one_kronecker_map_pairMap_diagonal`) and carries `Θ` to the
reflection of the diagonal signs (`diagonal_normalSign_eq`, `slabReflectIns_map_pairMap`). -/
theorem norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hx₀ : planeHeight hS x₀ = 1)
    (hoH : diagOfs () + H = 2 * j) (hHo : H + diagOfs () = 2 * j)
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (diagOfs ()) H → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
        (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v
          (diagOfs ()) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ v (diagOfs ()) D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ))) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
          (F l (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ()) H
              (A, z)))).prod)
    {Ψ : Fin (2 * k + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ
        (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ (n : Fin (2 * k + 2))
      (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ n ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ))) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
              (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1, y.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
              (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))
              (slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                (slabReflectIns diagPlusNormal_dvd_two
                  (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                  (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                    (unitNormal diagPlusNormal)) hoH hoH) (F n) l D)
            else slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                (slabReflectIns diagPlusNormal_dvd_two
                  (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                  (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                    (unitNormal diagPlusNormal)) hoH hoH) (F n) l)
            (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ())
                H (A, z)))).prod) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (diagTorusBackground a b c ea 0 ec) r
          Φ‖ ^ (2 * k + 2) ≤
      ∏ n : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground a b c ea 1 ec) r (Ψ n)‖ := by
  -- the placements of the slabs are injective
  have hinj : ∀ l : Fin (2 * k + 2), Set.InjOn (chamberProj (planeProj (le_of_isSection hSec))
      (x₀ + (l : ℕ) • v)) (stdChamberBlock (planeHeight hS) diagPlusNormal (diagOfs ()) H) :=
    fun l ↦ by
      subst hv hH
      exact injOn_chamberProj_diagPlus hSec hS x₀ (by omega) (N := 2 * k + 1)
        (by rw [hb]; push_cast; ring) l
  -- the rotation carries the reflection at `γ_{m̂}` to the reflection of the diagonal signs
  have hΘ : ∀ x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs ()) H ×ₗ Fin 2 → ℂ),
      slabReflectIns diagPlusNormal_dvd_two (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
        (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
        (diagonal (normalSign diagPlusNormal)) hoH hoH (ExteriorAlgebra.map (pairMap
          (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
            (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
              Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val)
          (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
            star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
              Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val)) x) =
        ExteriorAlgebra.map (pairMap
          (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
            (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
              Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val)
          (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
            star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
              Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val))
          (slabReflectIns diagPlusNormal_dvd_two
            (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
            (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
            (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (unitNormal diagPlusNormal)) hoH hoH x) := fun x ↦ by
    rw [diagonal_normalSign_eq]
    exact slabReflectIns_map_pairMap _ _ _ _ _ _ _ _ x
  -- the rotation of the spinor generators carries both functionals to the eigenframe
  rw [← chamberFunctional_normalGamma diagPlusNormal _ w ρ M (diagTorusBackground a b c ea 0 ec) r
      Φ, Finset.prod_congr rfl fun n _ ↦ congrArg norm (chamberFunctional_normalGamma
      diagPlusNormal _ w ρ M (diagTorusBackground a b c ea 1 ec) r (Ψ n)).symm]
  refine (exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H)
            (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H) ℂ))
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H)
            (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H)
              ℂ)))).toLinearMap).elim fun C hC ↦ ?_
  -- the eigenframe theorem for the rotated insertions `ℓ_{V ⊕ V} F_l`
  refine norm_chamberFunctional_diagTorus_diagPlus_pow_le hSec hS hfin r w ρ M hj hb x₀ hv hH ea
    ec hr hw hρ hx₀ hoH hHo
    (F := fun l D ↦ ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val)) (F l D))
    (fun l K ↦ measurable_repr_semilinearMap measurable_id (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagPlusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val
            Subtype.val))).toLinearMap (hFm l) K)
    hκ (mul_nonneg hC.1 hCF) (fun l D K ↦ (hC.2 (F l D) (slabWeight_nonneg (r := r) _ D) (hF l D)
      K).trans_eq (mul_assoc _ _ _).symm) (fun A z ↦ ?_) (fun n A z ↦ ?_)
  · -- the rotation acts block by block
    refine (congrArg _ (hΦ A z)).trans ?_
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
    rw [Function.comp_apply, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero (hinj l)]
  · -- commutes with the seam gauge, and carries the fold by `Θ` to the fold by the signs
    refine (congrArg _ (hΨ n A z)).trans ?_
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
    rw [Function.comp_apply, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero (hinj l)]
    refine congrArg _ ?_
    have h := comp_slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
      (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo) _
      (fun x ↦ (hΘ x).symm) (F n) l
    split_ifs
    · exact (map_pairMap_one_kronecker_map_pairMap_diagonal (fun z z' h ↦ by rw [h]) _ _
        _).trans (congrArg _ (congrFun h _))
    · exact congrFun h _

end PlusHolder

/-! ### The fold Hölder inequality along `ℓ₊` for the layers of open cells -/

section PlusLayersHolder

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]

include hSec in
/-- **The fold Hölder inequality along `ℓ₊` for the layers of open cells of `D'(a, b, c)`** (a step
of the proof of [QED3, eq:slab-chessboard-diagonal] (QED3.tex 31a47c5 L2068–2072), "group the cell
integrands into layers perpendicular to the first normal, and apply eq:slab-fold-holder"
(L2081–2082), for the normal `ℓ₊` of the operation `D'(n/2, n, n) → D(n/2, n, n)` (L2140–2143), in
the eigenframe of the normal; reduction, the source statement is owed, Divergences
LP1-GRASSMANN-SLAB): for a point `x₀` of height `1`, the brick `0 ≤ κ_μ < 2N_μ + 2` of open cells
`Q_κ = realCell diagFrame O 2H κ` of width `H = 2j`, `j > 1`, doubled offsets `O`, walls
`x₁ + x₂ ≡ 1 mod H` (`O₁ = 2h(x₀)`), `(2N₀ + 2) H ≤ 2a`, `b = (2N₁ + 2) j`, `(2N₂ + 2) H ≤ c`, and
`F_κ ∈ 𝒜(Q_κ)`, the layer insertions `F_l` of `exists_slabLayers_diagPlus` (support in the heights
`(0, H)`, measurable coefficients, one slab-Gaussian domination, the read-out on every torus with an
injective placement) satisfy, for `w ≥ 0`, `|ρ| ≤ 1`, the characters `(-1)^{ea}`, `(-1)^{ec}` on
`a e₋`, `c e₃` and every family of observables `Ψ_l` of `D` placing the fold of `F_l`,
`‖Z_{D'}[∏_κ ι_π F_κ]‖^{2N₁+2} ≤ ∏_l ‖Z_D[Ψ_l]‖`
(`norm_chamberFunctional_diagTorus_diagPlus_pow_le`). -/
theorem exists_layers_norm_chamberFunctional_diagTorus_diagPlus_pow_le
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] [Fact (0 < r)]
    {j : ℤ} (hj : 1 < j) {v : PlaneCylinder S} (hv : v = j • planeCylinderHom S diagPlusNormal)
    {H : ℤ} (hH : H = planeHeight hS v + diagOfs ()) (hoH : diagOfs () + H = 2 * j)
    (hHo : H + diagOfs () = 2 * j) {N : Fin 3 → ℕ} (ha : (2 * N 0 + 2) * H ≤ 2 * a)
    (hb : (b : ℤ) = (2 * N 1 + 2) * j) (hc : (2 * N 2 + 2) * H ≤ c) (x₀ : PlaneCylinder S)
    (hx₀ : planeHeight hS x₀ = 1) {O : Fin 3 → ℤ} (ho : O 1 = 2 * planeHeight hS x₀) (ea ec : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * H) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ∃ Fl : Fin (2 * N 1 + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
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
      (∀ (l : Fin (2 * N 1 + 2)) {T : Type} [AddCommGroup T] [Fintype T]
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
            (List.ofFn fun i ↦ quotRead π r (F (Fin.insertNth 1 l
              ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm
                i))) ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1)).prod) ∧
      ∀ Ψ : Fin (2 * N 1 + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ
          (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
      (∀ (n : Fin (2 * N 1 + 2))
        (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
        (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
          (Pi.single μ 1)) (1 + 1)),
        Ψ n ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          (c : ℤ))) (Pi.single μ 1)) r 1) =
          (List.ofFn fun l : Fin (2 * N 1 + 2) ↦ ExteriorAlgebra.map
            (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
              diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
                (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1,
                  y.1.2)))
            ((if l = Fin.last (2 * N 1 + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
                (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                  (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
                (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                  (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))
                (slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                  (slabReflectIns diagPlusNormal_dvd_two
                    (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                    (diagonal (normalSign diagPlusNormal)) hoH hoH) (Fl n) l D)
              else slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                  (slabReflectIns diagPlusNormal_dvd_two
                    (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                    (diagonal (normalSign diagPlusNormal)) hoH hoH) (Fl n) l)
              (readSlab (planeProj (le_of_isSection hSec))
                (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v)
                  (diagOfs ()) H (A, z)))).prod) →
      ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
          (normalGamma diagPlusNormal) w ρ M (diagTorusBackground a b c ea 0 ec) r
          (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) r
            (F κ) u, quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
              (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _))‖ ^ (2 * N 1 + 2) ≤
        ∏ n : Fin (2 * N 1 + 2), ‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (normalGamma diagPlusNormal) w ρ M
            (diagTorusBackground a b c ea 1 ec) r (Ψ n)‖ := by
  have hj0 : (0 : ℤ) < j := by omega
  refine (exists_slabLayers_diagPlus hSec hS hfin hv hH hj0 ha hb hc x₀ ho hF).elim
    fun Fl hFl ↦ ⟨Fl, hFl.1, hFl.2.1, hFl.2.2.1, hFl.2.2.2.1, fun Ψ hΨ ↦ ?_⟩
  refine hFl.2.2.1.elim fun κ h ↦ h.elim fun CF hCF ↦ ?_
  refine norm_chamberFunctional_diagTorus_diagPlus_pow_le hSec hS hfin r w ρ M hj hb x₀ hv hH ea ec
    Fact.out hw hρ hx₀ hoH hHo hFl.2.1 hCF.1 hCF.2.1 hCF.2.2 (fun A z ↦
      (hFl.2.2.2.2 1 (fun _ _ ↦ rfl) A z).trans
        (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_)))) hΨ
  split_ifs
  · refine congrArg _ ?_
    convert map_pairMap_diagonal_eq_self_of_mem_supportAlg (A := {y : chainBlockSite
      (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H |
        diagOfs () < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H})
      (g := fun y ↦ (((1 : PlaneCylinder S → Circle) y.1.1.1 : Circle) : ℂ))
      (fun _ _ ↦ Circle.coe_one) (hFl.1 l _)
  · rfl

include hSec in
/-- **The fold Hölder inequality along `ℓ₊` for the layers of open cells of `D'(a, b, c)` in the
Pauli frame** (a step of the proof of [QED3, eq:slab-chessboard-diagonal] (QED3.tex 31a47c5
L2068–2072), "group the cell integrands into layers perpendicular to the first normal, and apply
eq:slab-fold-holder" (L2081–2082), for the normal `ℓ₊` of the operation
`D'(n/2, n, n) → D(n/2, n, n)` (L2140–2143), with the source's spin matrices `γ_μ = diag(σ_μ, -σ_μ)`
(L744) and the reflection `Θ` of `eq:reg-grassmann-reflection` (L1136) at `γ_{m̂}`; reduction, the
source statement is owed, Divergences LP1-GRASSMANN-SLAB): for a point `x₀` of height `1`, the brick
`0 ≤ κ_μ < 2N_μ + 2` of open cells `Q_κ = realCell diagFrame O 2H κ` of width `H = 2j`, `j > 1`,
doubled offsets `O`, walls `x₁ + x₂ ≡ 1 mod H` (`O₁ = 2h(x₀)`), `(2N₀ + 2) H ≤ 2a`,
`b = (2N₁ + 2) j`, `(2N₂ + 2) H ≤ c`, and `F_κ ∈ 𝒜(Q_κ)`, the layer insertions `F_l` of
`exists_slabLayers_diagPlus` (support in the heights `(0, H)`, measurable coefficients, one
slab-Gaussian domination, the read-out on every torus with an injective placement) satisfy, for
`w ≥ 0`, `|ρ| ≤ 1`, the characters `(-1)^{ea}`, `(-1)^{ec}` on `a e₋`, `c e₃` and every family of
observables `Ψ_l` of `D` placing the fold of `F_l` by `Θ`,
`‖Z_{D'}[∏_κ ι_π F_κ]‖^{2N₁+2} ≤ ∏_l ‖Z_D[Ψ_l]‖`, `Z` at `γ`
(`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli`). -/
theorem exists_layers_norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] [Fact (0 < r)]
    {j : ℤ} (hj : 1 < j) {v : PlaneCylinder S} (hv : v = j • planeCylinderHom S diagPlusNormal)
    {H : ℤ} (hH : H = planeHeight hS v + diagOfs ()) (hoH : diagOfs () + H = 2 * j)
    (hHo : H + diagOfs () = 2 * j) {N : Fin 3 → ℕ} (ha : (2 * N 0 + 2) * H ≤ 2 * a)
    (hb : (b : ℤ) = (2 * N 1 + 2) * j) (hc : (2 * N 2 + 2) * H ≤ c) (x₀ : PlaneCylinder S)
    (hx₀ : planeHeight hS x₀ = 1) {O : Fin 3 → ℤ} (ho : O 1 = 2 * planeHeight hS x₀) (ea ec : ℤ)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * H) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ∃ Fl : Fin (2 * N 1 + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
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
      (∀ (l : Fin (2 * N 1 + 2)) {T : Type} [AddCommGroup T] [Fintype T]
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
            (List.ofFn fun i ↦ quotRead π r (F (Fin.insertNth 1 l
              ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2))).symm
                i))) ((A, z) : Configuration (fun i ↦ π (Pi.single i 1)) r 1)).prod) ∧
      ∀ Ψ : Fin (2 * N 1 + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ
          (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
      (∀ (n : Fin (2 * N 1 + 2))
        (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
        (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
          (Pi.single μ 1)) (1 + 1)),
        Ψ n ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          (c : ℤ))) (Pi.single μ 1)) r 1) =
          (List.ofFn fun l : Fin (2 * N 1 + 2) ↦ ExteriorAlgebra.map
            (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
              diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H ↦
                (chamberProj (planeProj (le_of_isSection hSec)) (x₀ + (l : ℕ) • v) y.1.1,
                  y.1.2)))
            ((if l = Fin.last (2 * N 1 + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
                (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                  (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
                (diagonal fun y : chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
                  (diagOfs ()) H ↦ (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ)))
                (slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                  (slabReflectIns diagPlusNormal_dvd_two
                    (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                    (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                      (unitNormal diagPlusNormal)) hoH hoH) (Fl n) l D)
              else slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                  (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo)
                  (slabReflectIns diagPlusNormal_dvd_two
                    (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
                    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
                    (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                      (unitNormal diagPlusNormal)) hoH hoH) (Fl n) l)
              (readSlab (planeProj (le_of_isSection hSec))
                (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (x₀ + (l : ℕ) • v)
                  (diagOfs ()) H (A, z)))).prod) →
      ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (diagTorusBackground a b c ea 0 ec) r
          (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) r
            (F κ) u, quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
              (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _))‖ ^ (2 * N 1 + 2) ≤
        ∏ n : Fin (2 * N 1 + 2), ‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
            (diagTorusBackground a b c ea 1 ec) r (Ψ n)‖ := by
  have hj0 : (0 : ℤ) < j := by omega
  refine (exists_slabLayers_diagPlus hSec hS hfin hv hH hj0 ha hb hc x₀ ho hF).elim
    fun Fl hFl ↦ ⟨Fl, hFl.1, hFl.2.1, hFl.2.2.1, hFl.2.2.2.1, fun Ψ hΨ ↦ ?_⟩
  refine hFl.2.2.1.elim fun κ h ↦ h.elim fun CF hCF ↦ ?_
  refine norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli hSec hS hfin r w ρ M hj hb x₀ hv hH
    ea ec Fact.out hw hρ hx₀ hoH hHo hFl.2.1 hCF.1 hCF.2.1 hCF.2.2 (fun A z ↦
      (hFl.2.2.2.2 1 (fun _ _ ↦ rfl) A z).trans
        (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_)))) hΨ
  split_ifs
  · refine congrArg _ ?_
    convert map_pairMap_diagonal_eq_self_of_mem_supportAlg (A := {y : chainBlockSite
      (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs ()) H |
        diagOfs () < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H})
      (g := fun y ↦ (((1 : PlaneCylinder S → Circle) y.1.1.1 : Circle) : ℂ))
      (fun _ _ ↦ Circle.coe_one) (hFl.1 l _)
  · rfl

end PlusLayersHolder

/-! ### The translations of the insertions read on the slabs -/

section PlusDictionary

open AffineSignedPerm

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] [Fintype T] {s : Type*}
  {p : (Fin (n + 1) → ℤ) →+ T} {r : ℝ} (q : X →+ T)
  {h : X →+ ℤ} {e : Fin (n + 1) → X} (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ)

omit [Fintype T] in
/-- **The slab of a translated configuration**: the slab at `v` of the representative of
`τ_{q u}^* (A, z)` (`pullbackRep` of the translation by `q u` of the torus) is the slab at `v + u`
of `(A, z)` (`readSlab_add`, `pullback_translate`). -/
theorem readSlab_pullbackRep_translate (v u : X) (o H : ℤ)
    (c : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × cocycles ℤ (fun i ↦ p (Pi.single i 1)) (1 + 1)) :
    readSlab q e hfin δ v o H
        ((pullbackRep (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (q u)) 1 c).1,
          ((pullbackRep (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (q u)) 1 c).2 :
            CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) =
      readSlab q e hfin δ (v + u) o H (c.1, (c.2 : CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) := by
  rw [readSlab_add]
  congr 1
  refine Prod.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_) <;>
  · simp only [pullbackRep_apply, Function.comp_apply]
    exact pullback_translate _ _ b

/-- **The translation of a placed slab insertion is the insertion placed on the translated slab**
(the translation half of the source's copies `G^{[κ']}`, QED3.tex 31a47c5 L2025–2030, read on
the slabs of a chain): for an insertion `G` of the torus whose value at `(A, z)` is `f` of the
slab at `v` placed at `v` by an injective placement, its translate `shiftAut (q u) G` is `f` of
the slab at `v + u` placed at `v + u` (`readSlab_pullbackRep_translate`,
`extendByZero_chamberProj_add`). -/
theorem coe_shiftAut_apply_of_readSlab {P : (X × SignedPerm (Fin (n + 1))) × s → Prop}
    [LinearOrder {z // P z}] [LinearOrder ((T × SignedPerm (Fin (n + 1))) × s)] (v u : X)
    (hq : Function.Injective fun a : {z // P z} ↦ (chamberProj q v a.1.1, a.1.2)) {o H : ℤ}
    {f : SlabCellVar e hfin δ ℝ ℤ 1 o H → ExteriorAlgebra ℂ ({z // P z} ×ₗ Fin 2 → ℂ)}
    {G : ConfigEven s p r}
    (hG : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ p (Pi.single i 1)) (1 + 1)),
      (G ((A, z) : Configuration (fun i ↦ p (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun a : {z // P z} ↦ (chamberProj q v a.1.1, a.1.2)))
          (f (readSlab q e hfin δ v o H (A, (z : CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)))))
    (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ p (Pi.single i 1)) (1 + 1)) :
    (shiftAut (q u) G ((A, z) : Configuration (fun i ↦ p (Pi.single i 1)) r 1) :
        ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun a : {z // P z} ↦ (chamberProj q (v + u) a.1.1, a.1.2)))
        (f (readSlab q e hfin δ (v + u) o H
          (A, (z : CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)))) := by
  have h1 := hG
    (pullbackRep (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (q u)) 1 (A, z)).1
    (pullbackRep (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (q u)) 1 (A, z)).2
  rw [readSlab_pullbackRep_translate q hfin δ v u o H (A, z)] at h1
  refine (congrArg (ExteriorAlgebra.map (siteRelabel (siteShift (q u)))) h1).trans ?_
  rw [extendByZero_chamberProj_add q v u hq, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

end PlusDictionary

/-! ### The reflections of the insertions read on the slabs -/

section PlusReflectRead

open scoped Kronecker

/-- **A sum against a column of `1 ⊗ K` on a block of sites with spins** is the sum over the
spins at the site of the column. -/
theorem sum_submatrix_one_kronecker_smul {R Y s V : Type*} [CommRing R] [DecidableEq Y]
    [Fintype s] [AddCommMonoid V] [Module R V] {B : Set Y} [Fintype {z : Y × s // z.1 ∈ B}]
    (K : Matrix s s R) (F : Y × s → V) (y : {z : Y × s // z.1 ∈ B}) :
    ∑ k : {z : Y × s // z.1 ∈ B},
        (((1 : Matrix Y Y R) ⊗ₖ K).submatrix Subtype.val Subtype.val) k y • F k.1 =
      ∑ β, K β y.1.2 • F (y.1.1, β) := by
  refine (Fintype.sum_of_injective (fun β ↦ (⟨(y.1.1, β), y.2⟩ : {z : Y × s // z.1 ∈ B}))
    (fun β β' h ↦ congrArg (fun z : {z : Y × s // z.1 ∈ B} ↦ z.1.2) h) _ _ (fun k hk ↦ ?_)
    (fun β ↦ ?_)).symm
  · have hne : k.1.1 ≠ y.1.1 := fun h ↦ hk ⟨k.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩
    rw [submatrix_apply, kroneckerMap_apply, one_apply_ne hne, zero_mul, zero_smul]
  · rw [submatrix_apply, kroneckerMap_apply, one_apply_eq, one_mul]

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [DecidableEq X] [AddCommGroup T] [DecidableEq T]
  [Fintype T] {pc : (Fin (n + 1) → ℤ) →+ X} {p : (Fin (n + 1) → ℤ) →+ T} {q : X →+ T}
  {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
  {θ : LatticeReflection fun μ ↦ pc (Pi.single μ 1)}
  (hθ : θ.signedPerm = SignedPerm.reflection m hm) {c : ℤ} (hθh : ∀ x, h (θ.toFun x) = c - h x)
  {θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1)} {v v' : X}
  (hθθ' : ∀ x, chamberReflect θ' (chamberProj q v x) = chamberProj q v' (chamberReflect θ x))
  {a b a' b' : ℤ}

omit [DecidableEq X] [DecidableEq T] [Fintype T] in
include hm hθ hθh hθθ' in
/-- **The placement of the reflected block is injective** when that of the block is: the
reflections intertwine the placements, `θ' ∘ chamberProj q v = chamberProj q v' ∘ θ`, and `θ`
carries the block `[a', b']` onto the block `[a, b]` (`chamberReflect_mem_stdChamberBlock`). -/
theorem injOn_chamberProj_of_chamberReflect (ha : a + b' = c) (hb : a' + b = c)
    (hq : Set.InjOn (chamberProj q v) (stdChamberBlock h m a b)) :
    Set.InjOn (chamberProj q v') (stdChamberBlock h m a' b') := by
  intro x hx y hy hxy
  have h1 := hθθ' (chamberReflect θ x)
  have h2 := hθθ' (chamberReflect θ y)
  rw [chamberReflect_chamberReflect] at h1 h2
  exact (chamberReflect_involutive θ).injective
    (hq (chamberReflect_mem_stdChamberBlock hm hθ hθh ha hb hx)
      (chamberReflect_mem_stdChamberBlock hm hθ hθh ha hb hy)
      ((chamberReflect_involutive θ').injective (h1.trans (hxy.trans h2.symm))))

variable (Sp : Type*) [Fintype Sp] [DecidableEq Sp]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [Finite (chainBlockSite h m Sp a b)] [Fintype (chainBlockSite h m Sp a' b')]

include hθθ' in
/-- **The Grassmann reflection of the torus on a placed block** (generator form of
`grassmannReflect_map_extendByZero_chamberProj`): for reflections `θ` of the cylinder and `θ'` of
the torus intertwining the placements at `v` and `v'`, the Grassmann reflection
`Θ₀ ψ_α(y) = -∑_β J_{βα} ψ̄_β(θ' y)`, `Θ₀ ψ̄_α(y) = -∑_β J_{αβ} ψ_β(θ' y)` of a placed generator of
the block `[a, b]` is the reflected generator `ℓ_{-J} (θ (pairConj ·))` of the block `[a', b']`
placed at `v'` (`slabReflectIns` before the reversal). -/
theorem grassmannReflection_comp_extendByZero_chamberProj (ha : a + b' = c) (hb : a' + b = c)
    (hq : Set.InjOn (chamberProj q v) (stdChamberBlock h m a b)) (J : Matrix Sp Sp ℂ) :
    (grassmannReflection (chamberReflect θ') J).comp
        (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite h m Sp a b ↦
          (chamberProj q v y.1.1, y.1.2))) =
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite h m Sp a' b' ↦
          (chamberProj q v' y.1.1, y.1.2)) ∘ₗ
        pairMap (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (-Jᵀ)).submatrix
          Subtype.val Subtype.val)
          (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (-J)).submatrix Subtype.val
            Subtype.val) ∘ₗ
        (relabel (R := ℂ) (chainBlockReflect hm hθ hθh Sp ha hb).symm).toLinearMap).comp
        pairConj := by
  have hg := injective_chamberProj_of_injOn (s := Sp) q v hq
  have hg' := injective_chamberProj_of_injOn (s := Sp) q v'
    (injOn_chamberProj_of_chamberReflect hm hθ hθh hθθ' ha hb hq)
  have := Fintype.ofFinite (chainBlockSite h m Sp a b)
  refine (Pi.basisFun ℂ _).ext fun k ↦ ?_
  obtain ⟨⟨y, i⟩, rfl⟩ := toLex.surjective k
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    extendByZero_single (lexMap_injective hg), grassmannReflection_single, pairConj_single]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ofLex_toLex, star_one, relabel_single]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [show Fin.rev (0 : Fin 2) = 1 from rfl, pairMap_single_one, map_sum]
    simp only [map_smul, extendByZero_single (lexMap_injective hg'), lexMap, ofLex_toLex]
    rw [sum_submatrix_one_kronecker_smul (-J)
      (fun z ↦ (Pi.single (toLex ((chamberProj q v' z.1, z.2), (1 : Fin 2))) 1 :
        ((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ))]
    simp only [reflImage, ofLex_toLex, fieldPsiBar, hθθ', ite_true, Matrix.neg_apply, neg_smul,
      Finset.sum_neg_distrib]
    rfl
  · rw [show Fin.rev (1 : Fin 2) = 0 from rfl, pairMap_single_zero, map_sum]
    simp only [map_smul, extendByZero_single (lexMap_injective hg'), lexMap, ofLex_toLex]
    rw [sum_submatrix_one_kronecker_smul (-Jᵀ)
      (fun z ↦ (Pi.single (toLex ((chamberProj q v' z.1, z.2), (0 : Fin 2))) 1 :
        ((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ))]
    simp only [reflImage, ofLex_toLex, one_ne_zero, ite_false, fieldPsi, hθθ', Matrix.neg_apply,
      transpose_apply, neg_smul, Finset.sum_neg_distrib]
    rfl

include hθθ' in
/-- **The Grassmann reflection of the torus on a placed block is the reflection of the block**
([LP1] `eq:reg-grassmann-reflection`, QED3.tex 31a47c5 L1136, on the image of one block): for a
reflection `θ` of the cylinder (linear part the reflection in `m`, `h ∘ θ = c - h`) and a
reflection `θ'` of the torus intertwining the placements at `v` and `v'`
(`θ' ∘ chamberProj q v = chamberProj q v' ∘ θ`), `Θ (ι_v x) = ι_{v'} (Θ_J x)`, with
`Θ = θ'.grassmannReflect m γ` and `Θ_J = slabReflectIns` at `J = γ_{m̂}` from the block `[a, b]`
to the block `[a', b']` (`grassmannReflection_comp_extendByZero_chamberProj`); no grade sign. -/
theorem grassmannReflect_map_extendByZero_chamberProj (ha : a + b' = c) (hb : a' + b = c)
    (hq : Set.InjOn (chamberProj q v) (stdChamberBlock h m a b))
    (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ)) :
    θ'.grassmannReflect m γ (map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun y : chainBlockSite h m Sp a b ↦ (chamberProj q v y.1.1, y.1.2))) x) =
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun y : chainBlockSite h m Sp a' b' ↦ (chamberProj q v' y.1.1, y.1.2)))
        (slabReflectIns hm hθ hθh Sp (spinMatrix γ (unitNormal m)) ha hb x) := by
  have key := congrArg (fun f ↦ mapSemilinear f x)
    (grassmannReflection_comp_extendByZero_chamberProj hm hθ hθh hθθ' Sp ha hb hq
      (spinMatrix γ (unitNormal m)))
  simp only [← mapSemilinear_comp, RingHom.comp_apply, mapSemilinear_eq_map] at key
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_comp_map, AlgHom.comp_apply] at key
  rw [LatticeReflection.grassmannReflect, slabReflectIns, map_reverse, map_reverse, map_reverse]
  exact congrArg CliffordAlgebra.reverse key

end PlusReflectRead

section PlusReflectSlab

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [DecidableEq X] [AddCommGroup T] [DecidableEq T]
  [Fintype T] {pc : (Fin (n + 1) → ℤ) →+ X} {p : (Fin (n + 1) → ℤ) →+ T} {q : X →+ T}
  {θ : LatticeReflection fun μ ↦ pc (Pi.single μ 1)}
  {θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1)} {v v' : X}
  (hdirs : θ.dirs = θ'.dirs) (hsign : θ.sign = θ'.sign)
  (hss : ∀ x, q (θ.toFun x + v') = θ'.toFun (q (x + v)))

omit [DecidableEq X] [DecidableEq T] [Fintype T] in
include hdirs hsign hss in
/-- **Compatible reflections intertwine the placements of the chamber sites**: for a torus
reflection `θ'` with the directions and signs of `θ` and `q (θ x + v') = θ' (q (x + v))`,
`θ' ∘ chamberProj q v = chamberProj q v' ∘ θ` on the chamber sites. -/
theorem chamberReflect_chamberProj_of_add (x : X × SignedPerm (Fin (n + 1))) :
    chamberReflect θ' (chamberProj q v x) = chamberProj q v' (chamberReflect θ x) := by
  refine Prod.ext (hss x.1).symm ?_
  simp only [chamberReflect_snd, chamberProj, LatticeReflection.signedPerm, hdirs, hsign]

variable {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
  (hθ : θ.signedPerm = SignedPerm.reflection m hm) {a₀ : ℤ}
  (hθh : ∀ x, h (θ.toFun x) = 2 * a₀ - h x) (Sp : Type*) [Fintype Sp] [DecidableEq Sp]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] {a b a' b' : ℤ}
  [Finite (chainBlockSite h m Sp a b)] [Fintype (chainBlockSite h m Sp a' b')]
  (r : ℝ) {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ}
  {γ : Fin (n + 1) → Matrix Sp Sp ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

include hdirs hsign hss in
/-- **The reflection of a placed slab insertion is the reflected insertion placed on the mirror
slab** (the reflection half of the source's copies `G^{[κ']}`, QED3.tex 31a47c5 L2025–2030, read
on the slabs of a chain; [LP1] `eq:reg-grassmann-reflection` L1136): for a reflection `θ` of the
cylinder (`h ∘ θ = 2a₀ - h`, linear part the reflection in `m`) and a compatible reflection `θ'`
of the torus (`q (θ x + v') = θ' (q (x + v))`, same directions and signs), if `G` is `f` of the
slab at `v` (window `[o, H]`) placed at `v` (block `[a, b]`, placement injective), then its
reflection `Θ G` (`θ'.reflectAut`) is `Θ_J (f ∘ μ)` of the slab at `v'` (window `[o', H']`) placed
at `v'` (block `[a', b']`): `μ = slabMirrorVar θ` the reflected variables
(`slabMirrorVar_readSlab`, `mk_reflectRep_add_integerShift`), `Θ_J = slabReflectIns` at
`J = γ_{m̂}` (`grassmannReflect_map_extendByZero_chamberProj`). -/
theorem coe_reflectAut_apply_of_readSlab (he : ∀ i, q (pc (Pi.single i 1)) = p (Pi.single i 1))
    {o H o' H' : ℤ} (hoH : o + H' = 2 * a₀) (hHo : H + o' = 2 * a₀) (ha : a + b' = 2 * a₀)
    (hb : a' + b = 2 * a₀) (hq : Set.InjOn (chamberProj q v) (stdChamberBlock h m a b))
    {f : SlabCellVar (fun i ↦ pc (Pi.single i 1)) hfin δ ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ)}
    {G : ConfigEven Sp p r}
    (hG : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ p (Pi.single i 1)) (1 + 1)),
      (G ((A, z) : Configuration (fun i ↦ p (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite h m Sp a b ↦ (chamberProj q v y.1.1, y.1.2)))
          (f (readSlab q (fun i ↦ pc (Pi.single i 1)) hfin δ v o H
            (A, (z : CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)))))
    (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ p (Pi.single i 1)) (1 + 1)) :
    (θ'.reflectAut hm hγ hγγ G ((A, z) : Configuration (fun i ↦ p (Pi.single i 1)) r 1) :
        ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite h m Sp a' b' ↦ (chamberProj q v' y.1.1, y.1.2)))
        (slabReflectIns hm hθ hθh Sp (spinMatrix γ (unitNormal m)) ha hb
          (f (slabMirrorVar θ r hθh hoH hHo (readSlab q (fun i ↦ pc (Pi.single i 1)) hfin δ v'
            o' H' (A, (z : CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)))))) := by
  have hrep := mk_reflectRep_add_integerShift (r := r) θ'
    (fun b ↦ if cellSign θ' b = -1 then (1 : ℤ) else 0) (A, z)
  have h1 := hG (reflectRep θ' 1 (A, z) + integerShift (fun i ↦ p (Pi.single i 1)) r 1
      fun b ↦ if cellSign θ' b = -1 then 1 else 0).1
    (reflectRep θ' 1 (A, z) + integerShift (fun i ↦ p (Pi.single i 1)) r 1
      fun b ↦ if cellSign θ' b = -1 then 1 else 0).2
  rw [← slabMirrorVar_readSlab θ θ' he hdirs hsign hss r hθh hoH hHo (A, z)] at h1
  refine (congrArg (fun c ↦ θ'.grassmannReflect m γ (G c : ExteriorAlgebra ℂ _))
    hrep.symm).trans ((congrArg (θ'.grassmannReflect m γ) h1).trans ?_)
  exact grassmannReflect_map_extendByZero_chamberProj hm hθ hθh
    (chamberReflect_chamberProj_of_add hdirs hsign hss) Sp ha hb hq γ _

end PlusReflectSlab

end AbelianGauge
