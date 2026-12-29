/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellTranslate
public import GibbsMeasure.Model.AbelianGauge.ReferenceCellCopy
public import GibbsMeasure.Mathlib.Data.Finsupp.MapDomainSemiconj

/-!
# Every cell copy and every lattice placement of the probe is a lattice image of the first copy

QED3.tex 31a47c5 l.17144–17153: "For `c ∈ C_* = {0, …, 2L-1}³`, write `â_c` for its cell copy.
In physical coordinates the wall map carrying the first cell to cell `c` acts in coordinate `μ`
by translation through `2i ℓ_c` if `c_μ = 2i`, and by reflection `y_μ ↦ (2i+2)ℓ_c - y_μ` if
`c_μ = 2i+1`"; the placements `v ∈ ηℤ³` of l.17133–17138; and the step of the proof of
prop:interacting-one-cell l.18236–18238 "The lattice symmetries carrying one cell probe to another
preserve the fine determinant". On the torus `(ℤ/n)³` (every `n`; cells of side `p η / 2`,
`ℓ_c = p η / 2`) the periodized source of the copy in the cell `c` of the probe placed at
`v + η w` (`w ∈ ℤ³`) is `connectionAct g` of the periodized source of the copy in the first cell of
the probe placed at `v`, for the affine signed permutation `g = g_c * τ_w`: `τ_w = blockSymm 1 1 w`
the translation by `w`, and `g_c = blockSymm 1 ⟨s_c, 1⟩ t_c` with `(s_c)_μ = (-1)^{c_μ}`
(`halfWallCoverSign`) and `(t_c)_μ = i p` for `c_μ = 2i`, `(i + 1) p` for `c_μ = 2i + 1`, that is
`x_μ ↦ x_μ + i p`, resp. `x_μ ↦ (i + 1) p - x_μ`: the lattice form of the wall map,
`(2i + 2) ℓ_c = (i + 1) p η`. The copies in the cells with an odd index are covered (reflections).

* `cubicProjHom_smul`: the affine signed permutations commute with the projection onto the torus.
* `periodizedSource_eq_connectionAct_of_probeSource`: a lattice symmetry of the covering source
  descends to the periodized source on every torus.
* `probeSource_reflectForm_link`: the covering source of a reflected two-form on one link.
* `cellProbe_wallLayer_eq_connectionAct`: one wall layer, a translation or a reflection.
* `blockSymm_wallLayers_mul`: the three layers compose to the wall symmetry `g_c` of the cell.
* `cellProbe_eq_connectionAct_wallSymm`: the copy in every cell is `g_c` of the first copy.
* `cellProbe_add_latticePoint_eq_connectionAct`: the copy in every cell at the placement `v + η w`
  is `g_c τ_w` of the first copy at the placement `v`.

## References

* QED3.tex 31a47c5: l.17133–17153, l.18200–18201, l.18236–18238.
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- **The affine signed permutations commute with the projection onto the torus**:
`π (g • x) = g • π x` for `π : ℤ³ → (ℤ/n)³`. -/
theorem cubicProjHom_smul {n : ℕ} (g : AffineSignedPerm (Fin 3)) (x : Fin 3 → ℤ) :
    cubicProjHom (fun _ : Fin 3 ↦ n) (g • x) = g • cubicProjHom (fun _ : Fin 3 ↦ n) x := by
  have h := SignedPerm.comp_smul (Int.castAddHom (ZMod n)) g.right x
  simp only [Int.coe_castAddHom] at h
  rw [AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, map_add]
  congr 1

/-- **A lattice symmetry of the covering source descends to the periodized source.** If on every
link `⟨x, ν⟩` of `ℤ³` the covering source of `γ'` is the covering source of `γ` moved by an affine
signed permutation `g` (the formula of `connectionAct g`: the sign `ε_ν = g.right.left ν` and the
lower end point `g⁻¹ x` or `g⁻¹ (x + e_ν)` of the preimage link), then on every torus `(ℤ/n)³`
and for every complex factor `a`, `a · (periodized source of γ') = connectionAct g (a · (periodized
source of γ))`. Proof: the periodization is the pushforward along the projection of the cells,
which the lattice symmetry semiconjugates (`Finsupp.mapDomain_apply_eq_mul_of_semiconj`). -/
theorem periodizedSource_eq_connectionAct_of_probeSource {n : ℕ} {η : ℝ}
    {γ γ' : Fin 3 → Fin 3 → ProbeSpace → ℝ} (g : AffineSignedPerm (Fin 3))
    (h : ∀ (x : ProbeLattice) (ν : Fin 3), probeSource η γ' (CubicalCell.linkEquiv (x, ν)) =
      ((g.right.left ν : ℤ) : ℝ) * probeSource η γ (CubicalCell.linkEquiv
        (if g.right.left ν = 1 then g⁻¹ • x else g⁻¹ • (x + Pi.single ν 1), g.right.right⁻¹ ν)))
    (a : ℂ) :
    (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ a * (periodizedSource (fun _ ↦ n) η γ'
        (LatticeLink.equivCubicalCell l) : ℂ)) =
      connectionAct g (fun l ↦ a * (periodizedSource (fun _ ↦ n) η γ
        (LatticeLink.equivCubicalCell l) : ℂ)) := by
  classical
  let Lz := linkMap (fun μ ↦ (Pi.single μ 1 : ProbeLattice)) (MulAction.toPerm g) g.right.right
    fun i ↦ g.right.left (g.right.right i)
  let Ln := linkMap (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod n)) (MulAction.toPerm g)
    g.right.right fun i ↦ g.right.left (g.right.right i)
  let Φ : CubicalCell ProbeLattice (Fin 3) 1 ≃ CubicalCell ProbeLattice (Fin 3) 1 :=
    LatticeLink.equivCubicalCell.symm.trans (Lz.symm.trans LatticeLink.equivCubicalCell)
  let Φ' : CubicalCell (Fin 3 → ZMod n) (Fin 3) 1 ≃ CubicalCell (Fin 3 → ZMod n) (Fin 3) 1 :=
    LatticeLink.equivCubicalCell.symm.trans (Ln.symm.trans LatticeLink.equivCubicalCell)
  let s : CubicalCell (Fin 3 → ZMod n) (Fin 3) 1 → ℝ := fun c ↦
    ((g.right.left (LatticeLink.equivCubicalCell.symm c).dir : ℤ) : ℝ)
  have hσ : ∀ ν, g.right.right (g.right.right.symm ν) = ν := fun ν ↦ Equiv.apply_symm_apply _ _
  have hLz : ∀ (x : ProbeLattice) (ν : Fin 3), Lz.symm ⟨x, ν⟩ =
      ⟨if g.right.left ν = 1 then g⁻¹ • x else g⁻¹ • (x + Pi.single ν 1), g.right.right⁻¹ ν⟩ := by
    intro x ν
    simp only [Lz, linkMap, Equiv.coe_fn_symm_mk, hσ, MulAction.toPerm_symm_apply]
    split_ifs <;> rfl
  have hLn : ∀ (y : Fin 3 → ZMod n) (ν : Fin 3), Ln.symm ⟨y, ν⟩ =
      ⟨if g.right.left ν = 1 then g⁻¹ • y else g⁻¹ • (y + Pi.single ν 1), g.right.right⁻¹ ν⟩ := by
    intro y ν
    simp only [Ln, linkMap, Equiv.coe_fn_symm_mk, hσ, MulAction.toPerm_symm_apply]
    split_ifs <;> rfl
  have hπl : ∀ l : LatticeLink ProbeLattice (Fin 3),
      RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 (LatticeLink.equivCubicalCell l) =
        LatticeLink.equivCubicalCell (⟨cubicProjHom (fun _ ↦ n) l.site, l.dir⟩ :
          LatticeLink (Fin 3 → ZMod n) (Fin 3)) := fun _ ↦ rfl
  have hL : ∀ l : LatticeLink ProbeLattice (Fin 3),
      (⟨cubicProjHom (fun _ ↦ n) (Lz.symm l).site, (Lz.symm l).dir⟩ :
        LatticeLink (Fin 3 → ZMod n) (Fin 3)) =
        Ln.symm ⟨cubicProjHom (fun _ ↦ n) l.site, l.dir⟩ := by
    rintro ⟨x, ν⟩
    rw [hLz, hLn]
    split_ifs
    · simp only [cubicProjHom_smul]
    · simp only [cubicProjHom_smul, map_add, cubicProjHom_single]
  have hcomm : ∀ c, RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 (Φ c) =
      Φ' (RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 c) := by
    intro c
    obtain ⟨l, rfl⟩ := LatticeLink.equivCubicalCell.surjective c
    simp only [Φ, Φ', Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hπl, hπl, Equiv.symm_apply_apply, hL]
  have hf0 : ∀ c, probeSource η γ' c =
      s (RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 c) * probeSource η γ (Φ c) := by
    intro c
    obtain ⟨⟨x, ν⟩, rfl⟩ := LatticeLink.equivCubicalCell.surjective c
    simp only [s, Φ, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hπl, Equiv.symm_apply_apply, hLz]
    exact h x ν
  have hP : ∀ c, periodizedSource (fun _ ↦ n) η γ' c =
      s c * periodizedSource (fun _ ↦ n) η γ (Φ' c) := by
    by_cases hfin : (Function.support (probeSource η γ)).Finite
    · have hfin' : (Function.support (probeSource η γ')).Finite := by
        refine (hfin.preimage Φ.injective.injOn).subset fun c hc ↦ ?_
        rw [Function.mem_support, hf0] at hc
        exact right_ne_zero_of_mul hc
      have e1 : periodizedSource (fun _ ↦ n) η γ' = (Finsupp.ofSupportFinite _ hfin').mapDomain
          (RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1) := by
        rw [periodizedSource, dite_eq_left hfin']
      have e2 : periodizedSource (fun _ ↦ n) η γ = (Finsupp.ofSupportFinite _ hfin).mapDomain
          (RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1) := by
        rw [periodizedSource, dite_eq_left hfin]
      intro c
      rw [e1, e2]
      exact Finsupp.mapDomain_apply_eq_mul_of_semiconj (f := Finsupp.ofSupportFinite _ hfin)
        (f' := Finsupp.ofSupportFinite _ hfin') Φ Φ' hcomm s (fun c ↦ hf0 c) c
    · have hfin' : ¬ (Function.support (probeSource η γ')).Finite := fun h' ↦ hfin <| by
        refine (h'.image Φ).subset fun c hc ↦ ⟨Φ.symm c, ?_, Φ.apply_symm_apply c⟩
        rw [Function.mem_support, hf0, Φ.apply_symm_apply]
        exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hc
      have e1 : periodizedSource (fun _ ↦ n) η γ' = 0 := by
        rw [periodizedSource, dite_eq_right hfin']
      have e2 : periodizedSource (fun _ ↦ n) η γ = 0 := by
        rw [periodizedSource, dite_eq_right hfin]
      intro c
      rw [e1, e2, Finsupp.coe_zero, Pi.zero_apply, Pi.zero_apply, mul_zero]
  funext l
  simp only [connectionAct, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hP]
  have hs : s (LatticeLink.equivCubicalCell l) = ((g.right.left l.dir : ℤ) : ℝ) := by
    simp only [s, Equiv.symm_apply_apply]
  have hΦ : Φ' (LatticeLink.equivCubicalCell l) = LatticeLink.equivCubicalCell
      ((linkMap (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod n)) (MulAction.toPerm g) g.right.right
        fun i ↦ g.right.left (g.right.right i)).symm l) := by
    simp only [Φ', Ln, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hs, hΦ]
  push_cast
  ring

/-- **The covering source of a reflected two-form on one link**: for the reflection
`x_μ ↦ a - x_μ` of `ℤ³` (the plane `y_μ = η a / 2`), the covering source of the reflected form on
the link `⟨x, ν⟩` is `s_ν` times that of the form on the link `⟨R x - δ_{νμ} e_μ, ν⟩`,
`R x = x` with `x_μ ↦ a - x_μ` and `s_ν = reflSign μ ν` (a link along `μ` is reversed). -/
theorem probeSource_reflectForm_link (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (μ : Fin 3)
    (a : ℤ) (x : ProbeLattice) (ν : Fin 3) :
    probeSource η (reflectForm μ (η * a) β) (CubicalCell.linkEquiv (x, ν)) =
      reflSign μ ν * probeSource η β (CubicalCell.linkEquiv
        (Function.update x μ (a - x μ) - (if ν = μ then Pi.single μ 1 else 0), ν)) := by
  rw [probeSource_link, probeSource_link, probePotential_reflectForm, cubeAverage_const_mul,
    cubeAverage_comp_reflectPoint]
  have hc := reflectPoint_cellCentre η μ a x {ν}
  rw [Finset.sum_singleton] at hc
  have hs : (LatticeReflection.coordinatePlane μ a).toFun x -
      ∑ i ∈ ({ν} : Finset (Fin 3)) with
        (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign i = -1,
        unitStep (Fin 3) ((LatticeReflection.coordinatePlane (ι := Fin 3) μ a).dirs i) =
      Function.update x μ (a - x μ) - (if ν = μ then Pi.single μ 1 else 0) := by
    rw [filter_coordinatePlane_sign, LatticeReflection.coordinatePlane_apply]
    by_cases hν : ν = μ
    · rw [ite_eq_left hν, hν, Finset.filter_singleton, ite_eq_left rfl, Finset.sum_singleton]
      rfl
    · rw [ite_eq_right hν, Finset.filter_singleton, ite_eq_right hν, Finset.sum_empty]
  rw [hc, hs]
  ring

/-- **One wall layer moves the periodized source by a lattice symmetry** (QED3.tex 31a47c5
l.17151–17153 in one coordinate): on `(ℤ/n)³`, for every complex factor `a`,
`a · (periodized source of W_μ γ) = connectionAct λ (a · (periodized source of γ))`, `W_μ` the
wall layer of the cell `c` in the direction `μ` for cells of side `p η / 2`, and
`λ = blockSymm 1 ⟨s, 1⟩ (t e_μ)`: `x_μ ↦ x_μ + i p` (`s = 1`, `t = i p`) for `c_μ = 2i`,
`x_μ ↦ (i + 1) p - x_μ` (`s_μ = -1`, `t = (i + 1) p`) for `c_μ = 2i + 1`. -/
theorem cellProbe_wallLayer_eq_connectionAct {n : ℕ} (p : ℕ) (η : ℝ) (c : Fin 3 → ℕ)
    (μ : Fin 3) (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ) (a : ℂ) :
    (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ a * (periodizedSource (fun _ ↦ n) η
        (wallLayer p (η / 2) c μ γ) (LatticeLink.equivCubicalCell l) : ℂ)) =
      connectionAct (blockSymm 1 ⟨halfWallLayerSign μ (c μ), 1⟩ (Pi.single μ
          (if Even (c μ) then ((c μ / 2 * p : ℕ) : ℤ) else (((c μ / 2 + 1) * p : ℕ) : ℤ))))
        (fun l ↦ a * (periodizedSource (fun _ ↦ n) η γ (LatticeLink.equivCubicalCell l) : ℂ)) := by
  by_cases hJ : Even (c μ)
  · have hr : (⟨halfWallLayerSign μ (c μ), 1⟩ : SignedPerm (Fin 3)) = 1 :=
      SemidirectProduct.ext (funext fun i ↦ by simp [halfWallLayerSign, hJ]) rfl
    have ht : latticePoint (η / 2) (Pi.single μ ((c μ * p : ℕ) : ℤ)) =
        latticePoint η (Pi.single μ ((c μ / 2 * p : ℕ) : ℤ)) := by
      obtain ⟨j, hj⟩ := hJ
      funext i
      by_cases hi : i = μ
      · subst hi
        simp only [latticePoint, Pi.single_eq_same, hj]
        rw [show (j + j) / 2 = j by omega]
        push_cast
        ring
      · simp [latticePoint, hi]
    rw [ite_eq_left hJ, hr]
    funext l
    rw [connectionAct_blockSymm_one_one_apply, wallLayer, ite_eq_left hJ, ht,
      periodizedSource_translateForm_equivCubicalCell]
  · rw [ite_eq_right hJ]
    set t : ℤ := (((c μ / 2 + 1) * p : ℕ) : ℤ) with ht
    set g : AffineSignedPerm (Fin 3) := blockSymm 1 ⟨halfWallLayerSign μ (c μ), 1⟩
      (Pi.single μ t) with hg
    have hr : η / 2 * (((c μ + 1) * p : ℕ) : ℤ) = η * t := by
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 hJ
      simp only [ht, hj, show (2 * j + 1) / 2 = j by omega]
      push_cast
      ring
    have hwl : wallLayer p (η / 2) c μ γ = reflectForm μ (η * t) γ := by
      rw [wallLayer, ite_eq_right hJ, hr]
    have hginv : ∀ y : ProbeLattice, g⁻¹ • y = Function.update y μ (t - y μ) := by
      intro y
      rw [inv_smul_eq_iff]
      funext i
      rw [hg, blockSymm_one_smul_apply]
      have hσ1 : (⟨halfWallLayerSign μ (c μ), 1⟩ : SignedPerm (Fin 3)).right⁻¹ i = i := rfl
      rw [hσ1]
      by_cases hi : i = μ
      · rw [hi]
        simp [halfWallLayerSign, hJ]
      · simp [halfWallLayerSign, hi]
    have hleft : g.right.left = halfWallLayerSign μ (c μ) := rfl
    have hright : g.right.right = 1 := rfl
    rw [hwl]
    refine periodizedSource_eq_connectionAct_of_probeSource g (fun x ν ↦ ?_) a
    rw [probeSource_reflectForm_link, hleft, hright, inv_one, Equiv.Perm.coe_one, id]
    by_cases hν : ν = μ
    · have h1 : halfWallLayerSign μ (c μ) ν = -1 := by simp [halfWallLayerSign, hν, hJ]
      rw [h1, ite_eq_right (Int.units_ne_iff_eq_neg.2 rfl), hginv, ite_eq_left hν]
      congr 1
      · simp [reflSign, hν]
      · congr 3
        funext i
        by_cases hi : i = μ
        · rw [hi, hν]
          simp only [Pi.sub_apply, Function.update_self, Pi.add_apply, Pi.single_eq_same]
          ring
        · simp [hi, hν]
    · have h1 : halfWallLayerSign μ (c μ) ν = 1 := by simp [halfWallLayerSign, hν]
      rw [h1, ite_eq_left rfl, hginv, ite_eq_right hν, sub_zero]
      simp [reflSign, hν]

/-- **The three wall layers compose to the wall symmetry of the cell**:
`λ_2(c_2) λ_1(c_1) λ_0(c_0) = blockSymm 1 ⟨s_c, 1⟩ t_c`, `(s_c)_μ = (-1)^{c_μ}`
(`halfWallCoverSign`), `(t_c)_μ = i p` for `c_μ = 2i` and `(i + 1) p` for `c_μ = 2i + 1`. -/
theorem blockSymm_wallLayers_mul (p : ℕ) (c : Fin 3 → ℕ) :
    blockSymm 1 ⟨halfWallLayerSign 2 (c 2), 1⟩ (Pi.single 2
        (if Even (c 2) then ((c 2 / 2 * p : ℕ) : ℤ) else (((c 2 / 2 + 1) * p : ℕ) : ℤ))) *
      (blockSymm 1 ⟨halfWallLayerSign 1 (c 1), 1⟩ (Pi.single 1
          (if Even (c 1) then ((c 1 / 2 * p : ℕ) : ℤ) else (((c 1 / 2 + 1) * p : ℕ) : ℤ))) *
        blockSymm 1 ⟨halfWallLayerSign 0 (c 0), 1⟩ (Pi.single 0
          (if Even (c 0) then ((c 0 / 2 * p : ℕ) : ℤ) else (((c 0 / 2 + 1) * p : ℕ) : ℤ)))) =
      blockSymm 1 ⟨halfWallCoverSign c, 1⟩ (fun μ ↦
        if Even (c μ) then ((c μ / 2 * p : ℕ) : ℤ) else (((c μ / 2 + 1) * p : ℕ) : ℤ)) := by
  refine AffineSignedPerm.ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  rw [mul_smul, mul_smul]
  fin_cases i <;>
    simp [blockSymm_one_smul_apply, halfWallLayerSign, halfWallCoverSign] <;>
    split_ifs <;> simp_all [← Nat.not_even_iff_odd]

/-- **The copy of the placed probe in every cell is a lattice image of the copy in the first
cell** (QED3.tex 31a47c5 l.17147–17153, odd indices included): on `(ℤ/n)³` (every `n`), for cells
of side `p η / 2` and every complex factor `a`,
`a · (periodized source of â_c) = connectionAct g_c (a · (periodized source of â_0))`,
`g_c = blockSymm 1 ⟨s_c, 1⟩ t_c` the wall symmetry: `x_μ ↦ x_μ + i p` for `c_μ = 2i` and
`x_μ ↦ (i + 1) p - x_μ` for `c_μ = 2i + 1`. -/
theorem cellProbe_eq_connectionAct_wallSymm {n : ℕ} (p : ℕ) (η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (c : Fin 3 → ℕ) (a : ℂ) :
    (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ a * (periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℂ)) =
      connectionAct (blockSymm 1 ⟨halfWallCoverSign c, 1⟩ (fun μ ↦
          if Even (c μ) then ((c μ / 2 * p : ℕ) : ℤ) else (((c μ / 2 + 1) * p : ℕ) : ℤ)))
        (fun l ↦ a * (periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0)
          (LatticeLink.equivCubicalCell l) : ℂ)) := by
  rw [← blockSymm_wallLayers_mul, connectionAct_mul, connectionAct_mul, referenceCellForm_zero,
    ← cellProbe_wallLayer_eq_connectionAct p η c 0 (translateForm v β) a,
    ← cellProbe_wallLayer_eq_connectionAct p η c 1 _ a,
    ← cellProbe_wallLayer_eq_connectionAct p η c 2 _ a]
  rfl

/-- **The copy in every cell of the probe at another lattice placement is a lattice image of the
first copy** (QED3.tex 31a47c5 l.17133–17153; the print's placements lie in `ηℤ³`): on `(ℤ/n)³`,
for every `w ∈ ℤ³`, cell `c` and complex factor `a`,
`a · (periodized source of â_c at v + η w) = connectionAct (g_c τ_w) (a · (periodized source of
â_0 at v))`, `τ_w = blockSymm 1 1 w` the translation by `w` and `g_c` the wall symmetry of
`cellProbe_eq_connectionAct_wallSymm`. -/
theorem cellProbe_add_latticePoint_eq_connectionAct {n : ℕ} (p : ℕ) (η : ℝ) (v : ProbeSpace)
    (w : ProbeLattice) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (c : Fin 3 → ℕ) (a : ℂ) :
    (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ a * (periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l) : ℂ)) =
      connectionAct (blockSymm 1 ⟨halfWallCoverSign c, 1⟩ (fun μ ↦
          if Even (c μ) then ((c μ / 2 * p : ℕ) : ℤ) else (((c μ / 2 + 1) * p : ℕ) : ℤ)) *
          blockSymm 1 1 w)
        (fun l ↦ a * (periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0)
          (LatticeLink.equivCubicalCell l) : ℂ)) := by
  rw [cellProbe_eq_connectionAct_wallSymm p η (v + latticePoint η w) β c a, connectionAct_mul]
  congr 1
  funext l
  rw [connectionAct_blockSymm_one_one_apply, referenceCellForm_zero, referenceCellForm_zero,
    add_comm v, ← translateForm_translateForm, periodizedSource_translateForm_equivCubicalCell]

end AbelianGauge
