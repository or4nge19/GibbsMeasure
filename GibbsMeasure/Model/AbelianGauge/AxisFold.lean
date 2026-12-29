/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.PlaneChainFold
public import GibbsMeasure.Model.AbelianGauge.DiagonalMirror
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceStep
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Group.List.Alternate

/-!
# The fold of a site-plane slab along a coordinate direction

Let `𝕋⁰ = ℤ³ / Γ` be a torus with a cross-section `S = Γ ∩ {x₁ = 0}` and the straight closing
vector `a e₁`, `a = 2 (k + 1) t`, cut along the straight chain `s_j = j t e₁` of site planes
(`axisStepChain`) into `2 (k + 1)` slabs of height `2 t`, and carrying the background
`τ_S · σ₁`, `σ₁` the seam of `x₁ mod a` (`axisCoordSeam`, the character `χ⁰(a e₁) = -1` of
[LP1] `eq:slab-straight-vector`) and `τ_S` a background whose pullback `τ'` to the cylinder is
invariant under the translations along `e₁` and under `x₁ ↦ -x₁`. For an insertion `Y` of the
standard slab `[0, 2 t]`, the fold places `Y` on the even slabs and its reflection `Y ∘ Θ` on the
odd ones (`axisFoldIns`; for a Grassmann insertion `G`, `Θ (G ∘ mirror)` with `Θ =
axisSlabReflIns`, and `𝔖[fold G] = 𝔖[G]` or `𝔖[G]⋆`, `axisSlabOp_axisFoldIns`).

**The fold identity** (`integral_photonFermionWeight_axisFold_eq`, [LP1]
`prop:slab-fold-holder`, first line, along `x₁`):
`Z_{𝕋⁰}[fold Y] = Tr ((𝔖[Y]⋆ 𝔖[Y])^{k+1}) = ‖𝔖[Y]‖_{2(k+1)}^{2(k+1)}`, `𝔖[Y]` the slab operator
of the standard slab with the symmetric crossing weights (`axisSlabOp`).

**The Grassmann fold identity** (`chamberFunctional_axisFold_eq`): the same for a Grassmann
insertion `G` of any parity, `Z_{𝕋⁰}[fold G] = Tr ((𝔖[G]⋆ 𝔖[G])^{k+1})`, the fold carrying the
seam gauge on the generators of the top site layer of its last slab (as
`chamberFunctional_axisLinkFold_eq` at link planes); the insertions of the chain are those of the
standard slab read at the chain heights (`chamberFunctional_eq_integral_trace_of_height`).

The proof:

* the chamber functional of `𝕋⁰` in the Hadamard frame is the integral of the trace of the chain
  slab integrands (`integral_photonFermionWeight_eq_integral_trace`);
* the full crossing weights split symmetrically (`trace_chainFock_eq_trace_chainSymFock` with
  the witness `slabCross_level_eq_mul`);
* the background read at the slab `j` is `τ'` on its window for `j < 2k + 1`
  (`readLinkField_axisCoordSeam_of_lt`), and `τ' · dg` on the last one, `g = -1` above the
  height `2 t` (`readLinkField_axisCoordSeam_last`): the seam is a gauge transformation of the
  last slab, which moves the closing parity onto its upper level
  (`slabFock_mul_gaugeLinkField_eq_mul_fockParity`), where it cancels the closing parity of the
  chain. Every slab integrand is then the standard symmetric integrand (`axisSymIntegrand`);
* the chain trace formula with the standard step (`integral_trace_readSlab_eq_tsum_inner_sigma_
  of_step`) and the reflection rule `𝔖[Y ∘ Θ] = 𝔖[Y]⋆`
  (`transferOp_axisSymIntegrand_axisSlabMirror`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `eq:slab-straight-vector`, `prop:slab-fold-holder`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The straight chain along `e₁` -/

section Chain

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)

/-- **The straight chain of steps `t e₁`** on the cylinder: `s_j = j t e₁`. -/
abbrev axisStepChain (t : ℤ) (N : ℕ) : Fin (N + 1) → PlaneCylinder S :=
  fun j ↦ (j : ℕ) • axisStep t

theorem nsmul_axisStep (j : ℕ) (t : ℤ) :
    j • axisStep (S := S) t = axisStep ((j : ℤ) * t) := by
  rw [axisStep, axisStep, ← map_nsmul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

theorem axisStepChain_succ_sub (t : ℤ) {N : ℕ} (j : Fin N) :
    axisStepChain (S := S) t N j.succ - axisStepChain t N j.castSucc = axisStep t := by
  simp only [axisStepChain, Fin.val_succ, Fin.val_castSucc, succ_nsmul, add_sub_cancel_left]

theorem axisStepChain_last_sub (t : ℤ) (N : ℕ) :
    axisStepChain (S := S) t N (Fin.last N) - axisStepChain t N 0 =
      planeCylinderHom S ![(N : ℤ) * t, 0, 0] := by
  rw [axisStepChain, axisStepChain, Fin.val_last, Fin.val_zero, zero_smul, sub_zero,
    nsmul_axisStep, axisStep]
  congr 1
  funext i
  fin_cases i <;> simp

theorem planeHeight_axisStepChain (t : ℤ) {N : ℕ} (j : Fin (N + 1)) :
    planeHeight hS (axisStepChain (S := S) t N j) = 2 * ((j : ℕ) * t) := by
  rw [axisStepChain, nsmul_axisStep, planeHeight_axisStep]

theorem planeHeight_axisStepChain_gap {t : ℤ} (ht1 : 1 < t) {N : ℕ} (j : Fin N) :
    planeHeight hS (axisStepChain (S := S) t N j.castSucc) + (fun _ : Unit ↦ (0 : ℤ)) () +
        2 * 1 < planeHeight hS (axisStepChain t N j.succ) + (fun _ : Unit ↦ (0 : ℤ)) () := by
  rw [planeHeight_axisStepChain, planeHeight_axisStepChain, Fin.val_succ, Fin.val_castSucc]
  push_cast
  nlinarith

/-- The levels of the straight chain with one class of offset `0` are more than `2` apart. -/
theorem axisStepChain_gap {t : ℤ} (ht1 : 1 < t) (L : ℕ) (j : Fin (L + 2)) :
    planeHeight hS (axisStepChain (S := S) t (L + 2) j.castSucc) +
        (fun _ : Unit ↦ (0 : ℤ)) ((fun _ : Fin (L + 2 + 1) ↦ ()) j.castSucc) + 2 <
      planeHeight hS (axisStepChain t (L + 2) j.succ) +
        (fun _ : Unit ↦ (0 : ℤ)) ((fun _ : Fin (L + 2 + 1) ↦ ()) j.succ) := by
  have := planeHeight_axisStepChain_gap hS ht1 j
  simp only at this ⊢
  omega

/-- Every height of the cylinder of a cross-section along `e₁` is even. -/
theorem exists_planeHeight_eq_two_mul (x : PlaneCylinder S) :
    ∃ y : ℤ, planeHeight hS x = 2 * y := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨z 0, planeHeight_axis_mk hS z⟩

end Chain

/-! ### The cells of a cylinder along `e₁` -/

section Cells

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)

theorem planeHeight_single_axis (i : Fin 3) :
    planeHeight hS (planeCylinderHom S (Pi.single i 1)) = if i = 0 then 2 else 0 := by
  rw [planeHeight_axis_mk]
  fin_cases i <;> simp

theorem heightMin_plane_axis {n : ℕ} (c : CubicalCell (PlaneCylinder S) (Fin 3) n) :
    c.heightMin (planeHeight hS) (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      planeHeight hS c.site := by
  rw [CubicalCell.heightMin]
  simp only [planeHeight_single_axis hS]
  rw [Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp, add_zero]

theorem heightMax_plane_axis {n : ℕ} (c : CubicalCell (PlaneCylinder S) (Fin 3) n) :
    c.heightMax (planeHeight hS) (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      planeHeight hS c.site + if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 2 else 0 := by
  rw [CubicalCell.heightMax]
  simp only [planeHeight_single_axis hS]
  congr 1
  have hm : ∀ x : Fin 3, max 0 (if x = 0 then (2 : ℤ) else 0) = if x = 0 then 2 else 0 :=
    fun x ↦ by split_ifs <;> simp
  simp only [hm, Finset.sum_ite_eq']

/-- **A link along `e₁` in the window `[o - δ, H + δ]` of a slab** starts at a height at least
`o - δ` and ends at a height at most `H + δ`. -/
theorem planeHeight_le_of_mem_slabWindowCells {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {δ o H : ℤ} {x : PlaneCylinder S}
    (hb : linkEquiv (x, (0 : Fin 3)) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o H 1) :
    o - δ ≤ planeHeight hS x ∧ planeHeight hS x + 2 ≤ H + δ := by
  have hb' := (mem_windowCells hfin).1 hb
  have h0 : (0 : Fin 3) ∈ ((linkEquiv (x, (0 : Fin 3))).dirs : Finset (Fin 3)) := by simp
  refine ⟨?_, ?_⟩
  · have := hb'.1
    rwa [heightMin_plane_axis] at this
  · have := hb'.2
    simp only [heightMax_plane_axis, h0, ↓reduceIte] at this
    exact this

end Cells

/-! ### The background of the straightened torus read along the chain -/

section Background

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)

include hS in
/-- A cross-section along `e₁` lies in the plane `x₁ = 0`. -/
theorem apply_zero_eq_zero_of_axisNormal : ∀ v ∈ S, v 0 = 0 := fun v hv ↦ by
  have := hS v hv
  rwa [axisNormal_dotProduct] at this

/-- **The first coordinate of the torus point under a cylinder point** is half its height. -/
theorem axisCoord_planeProj {a : ℕ} (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0) (x : PlaneCylinder S) :
    axisCoord 0 hΓa (planeProj hSΓ x) =
      ((planeHeight hS x / 2 : ℤ) : ZMod a) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change axisCoord 0 hΓa (y : (Fin 3 → ℤ) ⧸ Γ) = _
    rw [axisCoord_mk, show (y : PlaneCylinder S) = planeCylinderHom S y from rfl,
      planeHeight_axis_mk, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- **The seam of `x₁ mod a` read on the cylinder at `v`**, on the link `x → x + e_ν`. -/
theorem readLinkField_axisCoordSeam_linkEquiv {a : ℕ} (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (v x : PlaneCylinder S) (ν : Fin 3) :
    readLinkField (planeProj hSΓ) v (axisCoordSeam 0 hΓa)
        (linkEquiv (x, ν)) =
      if ν = 0 ∧ (a : ℤ) ∣ planeHeight hS (x + v) / 2 + 1
      then -1 else 1 := by
  change axisCoordSeam 0 hΓa (linkEquiv (planeProj hSΓ (x + v), ν)) = _
  have key : axisCoord 0 hΓa (planeProj hSΓ (x + v)) = -1 ↔
      (a : ℤ) ∣ planeHeight hS (x + v) / 2 + 1 := by
    rw [axisCoord_planeProj hS hSΓ, eq_neg_iff_add_eq_zero, ← Int.cast_one, ← Int.cast_add,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [axisCoordSeam_linkEquiv]
  simp only [key]

variable {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}

/-- **The seam of `x₁ mod a` is trivial on the window `[o - δ, H + δ]` of a slab at `B e₁`** whose
links along `e₁` run in `0 ≤ x₁ < a` (`-1 ≤ o - δ + 2B`, `H + δ + 2B < 2a`). -/
theorem readLinkField_axisCoordSeam_of_lt {a : ℕ} (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    {v : PlaneCylinder S} {B δ o H : ℤ} (hv : v = axisStep B) (hlo : -1 ≤ o - δ + 2 * B)
    (hhi : H + δ + 2 * B < 2 * a) {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o H 1) :
    readLinkField (planeProj hSΓ) v (axisCoordSeam 0 hΓa) b = 1 := by
  subst hv
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [readLinkField_axisCoordSeam_linkEquiv hS hSΓ, ite_eq_right_iff]
  rintro ⟨rfl, hdvd⟩
  exfalso
  have hx := planeHeight_le_of_mem_slabWindowCells hS hb
  obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS x
  rw [hy] at hx
  rw [map_add, planeHeight_axisStep hS, hy, show 2 * y + 2 * B = 2 * (y + B) by ring,
    Int.mul_ediv_cancel_left _ two_ne_zero] at hdvd
  have hpos : 0 < y + B + 1 := by omega
  have hlt : y + B + 1 < a := by omega
  exact absurd (Int.le_of_dvd hpos hdvd) (not_le.2 hlt)

/-- **On the window `[o - δ, H + δ]` of a slab at `B e₁`, `B + t = a`, the seam of `x₁ mod a` is
the gauge of `-1` above the height `2 t`**, when the links along `e₁` of the window run in
`0 ≤ x₁ - B ≤ t` (`-1 ≤ o - δ + 2B`, `H + δ ≤ 2t + 1`). -/
theorem readLinkField_axisCoordSeam_last {a : ℕ} (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    {v : PlaneCylinder S} {t B δ o H : ℤ} (hv : v = axisStep B) (hB : B + t = a)
    (hlo : -1 ≤ o - δ + 2 * B) (hhi : H + δ ≤ 2 * t + 1)
    {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o H 1) :
    readLinkField (planeProj hSΓ) v (axisCoordSeam 0 hΓa) b =
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t)) b := by
  subst hv
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [readLinkField_axisCoordSeam_linkEquiv hS hSΓ, gaugeLinkField_linkEquiv, planeSeamGauge,
    planeSeamGauge]
  simp only [map_add, planeHeight_single_axis hS, planeHeight_axisStep hS]
  obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS x
  rw [hy]
  by_cases hν : ν = 0
  · subst hν
    have hx := planeHeight_le_of_mem_slabWindowCells hS hb
    rw [hy] at hx
    rw [show 2 * y + 2 * B = 2 * (y + B) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    have hlow : ¬2 * t ≤ 2 * y := by omega
    simp only [true_and, ↓reduceIte, hlow, inv_one, one_mul]
    by_cases hy1 : y = t - 1
    · have hdvd : (a : ℤ) ∣ y + B + 1 := ⟨1, by rw [← hB, hy1]; ring⟩
      have hup : 2 * t ≤ 2 * y + 2 := by omega
      simp only [hdvd, hup, ↓reduceIte]
    · have hdvd : ¬(a : ℤ) ∣ y + B + 1 := fun hd ↦ by
        have hpos : 0 < y + B + 1 := by omega
        have h1 := Int.le_of_dvd hpos hd
        omega
      have hup : ¬2 * t ≤ 2 * y + 2 := by omega
      simp only [hdvd, hup, ↓reduceIte]
  · simp only [hν, false_and, ↓reduceIte, add_zero]
    split_ifs <;> simp

variable {hS} in
/-- **A background invariant under the translations along `e₁` is read the same at every point
`B e₁`.** -/
theorem readLinkField_nsmul_axisStep (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΓ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΓ) 0 τS b) {v : PlaneCylinder S} {B : ℤ} (hv : v = axisStep B)
    (b : CubicalCell (PlaneCylinder S) (Fin 3) 1) :
    readLinkField (planeProj hSΓ) v τS b = readLinkField (planeProj hSΓ) 0 τS b := by
  rw [← hτt B b, hv]
  simp only [readLinkField, cellTranslate_zero]

/-- **The background of the straightened torus on the window `[o - δ, H + δ]` of a slab at `B e₁`
whose links along `e₁` run in `0 ≤ x₁ < a`** is the pullback `τ'` of `τ_S`. -/
theorem readLinkField_axisFold_of_lt (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΓ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΓ) 0 τS b) {a : ℕ} (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    {v : PlaneCylinder S} {B δ o H : ℤ} (hv : v = axisStep B) (hlo : -1 ≤ o - δ + 2 * B)
    (hhi : H + δ + 2 * B < 2 * a) {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o H 1) :
    readLinkField (planeProj hSΓ) v (τS * axisCoordSeam 0 hΓa) b =
      readLinkField (planeProj hSΓ) 0 τS b := by
  change readLinkField (planeProj hSΓ) v τS b *
    readLinkField (planeProj hSΓ) v (axisCoordSeam 0 hΓa) b = _
  rw [readLinkField_axisCoordSeam_of_lt hS hSΓ hΓa hv hlo hhi hb, mul_one,
    readLinkField_nsmul_axisStep hSΓ τS hτt hv]

/-- **The background of the straightened torus on the window `[o - δ, H + δ]` of a slab at `B e₁`,
`B + t = a`,** is `τ' · dg`, `g = -1` above the height `2 t`, when the links along `e₁` of the
window run in `0 ≤ x₁ - B ≤ t`. -/
theorem readLinkField_axisFold_last (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΓ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΓ) 0 τS b) {a : ℕ} (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    {v : PlaneCylinder S} {t B δ o H : ℤ} (hv : v = axisStep B) (hB : B + t = a)
    (hlo : -1 ≤ o - δ + 2 * B) (hhi : H + δ ≤ 2 * t + 1)
    {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o H 1) :
    readLinkField (planeProj hSΓ) v (τS * axisCoordSeam 0 hΓa) b =
      (readLinkField (planeProj hSΓ) 0 τS *
        gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) b := by
  change readLinkField (planeProj hSΓ) v τS b *
    readLinkField (planeProj hSΓ) v (axisCoordSeam 0 hΓa) b = _
  rw [readLinkField_axisCoordSeam_last hS hSΓ hΓa hv hB hlo hhi hb,
    readLinkField_nsmul_axisStep hSΓ τS hτt hv]
  rfl

variable {hS} in
/-- **A background invariant under the translations along `e₁` and the reflection `x₁ ↦ -x₁`** is
invariant under the reflection of every slab of the straight chain. -/
theorem reflectLinkField_axisSlabRefl_of_translate
    {τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle}
    (hτt : ∀ (n : ℤ) b, τ' (cellTranslate (axisStep n) b) = τ' b)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS) τ' = τ') (t : ℤ) :
    reflectLinkField (axisSlabRefl hS t) τ' = τ' := by
  funext b
  have h1 := congrFun hτθ b
  simp only [reflectLinkField] at h1 ⊢
  rw [axisSlabRefl, LatticeReflection.translate_cellMap, LatticeReflection.translate_dirs,
    LatticeReflection.translate_sign]
  rw [← h1]
  congr 1
  exact hτt t _

end Background

/-! ### Backgrounds of the cross-section: the transverse seams -/

section Seams

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)

/-- **A transverse seam read on the cylinder**, on the link `y → y + e_ν`. -/
theorem readLinkField_axisCoordSeam_mk {μ : Fin 3} {m : ℕ} (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ)
    (y : Fin 3 → ℤ) (ν : Fin 3) :
    readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ) (linkEquiv ((y : PlaneCylinder S), ν)) =
      if ν = μ ∧ ((y μ : ℤ) : ZMod m) = -1 then -1 else 1 := by
  change axisCoordSeam μ hΓ (linkEquiv (((y + 0 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ), ν)) = _
  rw [axisCoordSeam_linkEquiv, axisCoord_mk, add_zero]

/-- **A seam is trivial on the links transverse to its direction.** -/
theorem readLinkField_axisCoordSeam_of_not_mem {μ : Fin 3} {m : ℕ}
    (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) {c : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hc : μ ∉ (c.dirs : Finset (Fin 3))) :
    readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ) c = 1 := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective c
  change axisCoordSeam μ hΓ (linkEquiv (planeProj hSΓ (x + 0), ν)) = 1
  have hν : ν ≠ μ := fun h ↦ hc (by subst h; simp)
  rw [axisCoordSeam_linkEquiv]
  simp [hν]

/-- **A seam is trivial on the links transverse to its direction**, at every site. -/
theorem readLinkField_axisCoordSeam_mk_of_not_mem {μ : Fin 3} {m : ℕ}
    (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) {d : Set.powersetCard (Fin 3) 1}
    (hd : μ ∉ (d : Finset (Fin 3))) (x : PlaneCylinder S) :
    readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ) ⟨x, d⟩ = 1 :=
  readLinkField_axisCoordSeam_of_not_mem hSΓ hΓ (c := ⟨x, d⟩) hd

/-- **A transverse seam is invariant under the translations along `e₁`.** -/
theorem readLinkField_axisCoordSeam_cellTranslate {μ : Fin 3} (hμ : μ ≠ 0) {m : ℕ}
    (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) (n : ℤ) (b : CubicalCell (PlaneCylinder S) (Fin 3) 1) :
    readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ) (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ) b := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ)
    (linkEquiv (((y + n • Pi.single 0 1 : Fin 3 → ℤ) : PlaneCylinder S), ν)) = _
  rw [readLinkField_axisCoordSeam_mk, readLinkField_axisCoordSeam_mk]
  simp [hμ]

/-- **A transverse seam is invariant under the reflection `x₁ ↦ -x₁` of the cylinder.** -/
theorem reflectLinkField_planeRefl_axisNormal_axisCoordSeam {μ : Fin 3} (hμ : μ ≠ 0) {m : ℕ}
    (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) :
    reflectLinkField (planeRefl axisNormal_dvd_two hS)
        (readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ)) =
      readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ) := by
  have hS0 := apply_zero_eq_zero_of_axisNormal hS
  rw [planeRefl_axisNormal_eq_axisSite hS (map_axisNeg_zero_eq hS0)]
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [reflectLinkField]
  have hcm := LatticeReflection.axisSite_cellMap (Γ := S) (μ := 0) (map_axisNeg_zero_eq hS0)
    (linkEquiv ((y : PlaneCylinder S), ν))
  have ho := LatticeReflection.axisSite_orientation (Γ := S) (μ := 0) (map_axisNeg_zero_eq hS0)
    ((linkEquiv ((y : PlaneCylinder S), ν)).dirs : Finset (Fin 3))
  change readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ)
      ((LatticeReflection.axisSite (Γ := S) 0 (map_axisNeg_zero_eq hS0)).cellMap
        (linkEquiv ((y : PlaneCylinder S), ν))) ^
      orientation (R := ℤ) (LatticeReflection.axisSite (Γ := S) 0 (map_axisNeg_zero_eq hS0)).dirs
        (LatticeReflection.axisSite (Γ := S) 0 (map_axisNeg_zero_eq hS0)).sign
        ((linkEquiv ((y : PlaneCylinder S), ν)).dirs : Finset (Fin 3)) = _
  rw [hcm, ho]
  by_cases hν : ν = 0
  · subst hν
    have hn : μ ∉ ((linkEquiv ((y : PlaneCylinder S), (0 : Fin 3))).dirs : Finset (Fin 3)) := by
      simp [hμ]
    rw [readLinkField_axisCoordSeam_of_not_mem hSΓ hΓ hn]
    simp only [readLinkField_axisCoordSeam_mk_of_not_mem hSΓ hΓ hn, _root_.one_zpow]
  · have h0 : (0 : Fin 3) ∉ ((linkEquiv ((y : PlaneCylinder S), ν)).dirs : Finset (Fin 3)) := by
      simp [Ne.symm hν]
    simp only [h0, ↓reduceIte, zpow_one]
    change readLinkField (planeProj hSΓ) 0 (axisCoordSeam μ hΓ)
      (linkEquiv (((axisNeg 0 y : Fin 3 → ℤ) : PlaneCylinder S), ν)) = _
    rw [readLinkField_axisCoordSeam_mk, readLinkField_axisCoordSeam_mk, axisNeg_apply,
      ite_eq_right hμ]

/-- **The transverse seams of the section are a background of the fold identity**: the pullback of
`σ₂ σ₃`, the seams of `x₂ mod m₂` and `x₃ mod m₃`, is invariant under the translations along `e₁`
(witness of `hτt`). -/
theorem readLinkField_axisCoordSeam_mul_cellTranslate {m₂ m₃ : ℕ}
    (h₂ : ∀ γ ∈ Γ, (m₂ : ℤ) ∣ γ 1) (h₃ : ∀ γ ∈ Γ, (m₃ : ℤ) ∣ γ 2) (n : ℤ)
    (b : CubicalCell (PlaneCylinder S) (Fin 3) 1) :
    readLinkField (planeProj hSΓ) 0 (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃)
        (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΓ) 0 (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃) b := by
  change readLinkField (planeProj hSΓ) 0 (axisCoordSeam 1 h₂) (cellTranslate (axisStep n) b) *
      readLinkField (planeProj hSΓ) 0 (axisCoordSeam 2 h₃) (cellTranslate (axisStep n) b) =
    readLinkField (planeProj hSΓ) 0 (axisCoordSeam 1 h₂) b *
      readLinkField (planeProj hSΓ) 0 (axisCoordSeam 2 h₃) b
  rw [readLinkField_axisCoordSeam_cellTranslate hSΓ (by decide),
    readLinkField_axisCoordSeam_cellTranslate hSΓ (by decide)]

/-- **The transverse seams of the section are invariant under `x₁ ↦ -x₁`** (witness of `hτθ`). -/
theorem reflectLinkField_planeRefl_axisNormal_axisCoordSeam_mul {m₂ m₃ : ℕ}
    (h₂ : ∀ γ ∈ Γ, (m₂ : ℤ) ∣ γ 1) (h₃ : ∀ γ ∈ Γ, (m₃ : ℤ) ∣ γ 2) :
    reflectLinkField (planeRefl axisNormal_dvd_two hS)
        (readLinkField (planeProj hSΓ) 0 (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃)) =
      readLinkField (planeProj hSΓ) 0 (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃) := by
  change reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΓ) 0 (axisCoordSeam 1 h₂) *
        readLinkField (planeProj hSΓ) 0 (axisCoordSeam 2 h₃)) = _
  rw [reflectLinkField_mul, reflectLinkField_planeRefl_axisNormal_axisCoordSeam hS hSΓ (by decide),
    reflectLinkField_planeRefl_axisNormal_axisCoordSeam hS hSΓ (by decide)]
  rfl

end Seams

/-! ### The slabs of the straight chain are the standard slab -/

section Slab

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht : 0 < t)

omit [DecidableEq (PlaneCylinder S)]
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)] in
/-- **The chamber sites of keys `± 1` sit at photon sites of height `0`**: the heights of the
cylinder along `e₁` are even. -/
theorem planeHeight_eq_zero_of_chamberKey {z : PlaneCylinder S × SignedPerm (Fin 3)}
    (hz : chamberKey (planeHeight hS) axisNormal z = 1 ∨
      chamberKey (planeHeight hS) axisNormal z = -1) :
    planeHeight hS z.1 = 0 := by
  obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS z.1
  rcases leadSign_inv_smul_eq_one_or axisNormal_dvd_two z.2 with hs | hs <;>
    simp only [chamberKey, hs, hy] at hz <;> omega

include ht in
/-- **A slab of step `v = t e₁` with the background `u = τ'` on the window of the standard slab**
has the symmetric slab Fock matrix of the standard slab, the slab variables and the Grassmann
insertion `x` of the open slab read on the standard slab (`slabVarCast`, `x'`). -/
theorem symSlabFock_of_step_eq {v : PlaneCylinder S} (hv : v = axisStep t)
    (hH : planeHeight hS v + 0 = planeHeight hS v + 0) (hgap : 0 < planeHeight hS v + 0)
    (u τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0
      (planeHeight hS (axisStep t) + 0) 1, u b = τ' b)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS v + 0))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS v + 0) ×ₗ Fin 2 → ℂ))
    (x' : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep t) + 0) ×ₗ Fin 2 → ℂ)) (hx : HEq x x') :
    fockWeight (siteCrossSign hS w ρ M) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 1 r u D)
          0 (planeHeight hS v + 0)) x v hH hgap * fockWeight (siteCrossRoot hS w ρ M) =
      axisSymFock hS hfin r w ρ M ht τ'
        (slabVarCast (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (by rw [hv]) D) x' := by
  subst hv
  obtain rfl := eq_of_heq hx
  rw [axisSymFock, slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 1 r u D)
    (u' := slabLinkField (planeCylinderHom S) hfin 1 r τ' D) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu b (mem_slabWindowCells_of_mem_heightWindow zero_le_one hb)]]
  rfl

include ht in
/-- **The last slab of the straight chain**: with the background `u = τ' · dg` on the window,
`g = -1` above the height `2 t`, the symmetric slab Fock matrix of the insertion `g x` (every
generator of `x` multiplied by `g` at its photon site) times the closing parity is the symmetric
slab Fock matrix of the standard slab in the background `τ'` with the insertion `x`, the slab
variables and the insertion read on the standard slab. -/
theorem symSlabFock_mul_fockParity_of_step_eq {v : PlaneCylinder S} (hv : v = axisStep t)
    (hH : planeHeight hS v + 0 = planeHeight hS v + 0) (hgap : 0 < planeHeight hS v + 0)
    (u τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0
      (planeHeight hS (axisStep t) + 0) 1,
        u b = (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) b)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS v + 0))
    (x' : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS v + 0) ×ₗ Fin 2 → ℂ))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep t) + 0) ×ₗ Fin 2 → ℂ))
    (hx : HEq x' (ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))) x)) :
    fockWeight (siteCrossSign hS w ρ M) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 1 r u D)
          0 (planeHeight hS v + 0)) x' v hH hgap * fockWeight (siteCrossRoot hS w ρ M) *
        fockParity =
      axisSymFock hS hfin r w ρ M ht τ'
        (slabVarCast (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (by rw [hv]) D) x := by
  subst hv
  obtain rfl := eq_of_heq hx
  have hP : (fockParity : Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      ×ₗ Fin 2)) _ ℂ) * (fockWeight (siteCrossRoot hS w ρ M) * fockParity) =
        fockWeight (siteCrossRoot hS w ρ M) := by
    rw [← fockWeight_neg_one, fockWeight_mul, fockWeight_mul]
    congr 1
    funext q
    simp
  have hlow : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * 0 + 1),
      planeSeamGauge hS (2 * t) z.1.1.1 = 1 := fun z ↦ by
    have h0 := planeHeight_eq_zero_of_chamberKey hS (z := z.1.1) (Or.inl (by rw [z.2]; rfl))
    rw [planeSeamGauge, h0]
    simp only [show ¬2 * t ≤ 0 by omega, ↓reduceIte]
  have hhigh : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * 0 - 1),
      planeSeamGauge hS (2 * t) (z.1.1.1 + axisStep t) = -1 := fun z ↦ by
    have h0 := planeHeight_eq_zero_of_chamberKey hS (z := z.1.1) (Or.inr (by rw [z.2]; rfl))
    rw [planeSeamGauge, map_add, h0, planeHeight_axisStep]
    simp only [show 2 * t ≤ 0 + 2 * t by omega, ↓reduceIte]
  rw [slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 1 r u D)
    (u' := slabLinkField (planeCylinderHom S) hfin 1 r τ' D *
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu b (mem_slabWindowCells_of_mem_heightWindow zero_le_one hb), Pi.mul_apply]
      exact mul_right_comm _ _ _,
    slabFock_mul_gaugeLinkField_eq_mul_fockParity frameGamma w ρ M (axisStep t) hH hgap _
      (planeSeamGauge_eq_one_or hS (2 * t)) hlow hhigh x _ rfl, axisSymFock]
  simp only [Matrix.mul_assoc, hP]
  rfl

end Slab

/-! ### The fold insertions and the slab operator of the standard slab -/

section Ins

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) {t : ℤ}

/-- **The insertions of the fold of `G`** along the straight chain: `G` on the even slabs and its
reflection `Θ (G ∘ mirror)` (`axisSlabMirror`) on the odd ones, `Θ` the reflection of the values
(`axisSlabReflIns` on Grassmann insertions, the identity on real photon insertions). -/
noncomputable def axisFoldIns {E : Type*} (Θ : E → E)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → E) (l : ℕ) :
    SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → E :=
  if Even l then G else fun D ↦ Θ (G (axisSlabMirror hS hfin r D))

/-- **The fold insertions on the slabs of the straight chain**, read on the standard slab through
`slabVarCast`. -/
noncomputable def axisChainIns {E : Type*} (Θ : E → E)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → E) (N : ℕ) (l : Fin N)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStepChain t N l.succ - axisStepChain t N l.castSucc) + 0)) : E :=
  axisFoldIns hS hfin r Θ G l (slabVarCast _ hfin 1
    (congrArg (fun v ↦ planeHeight hS v + 0) (axisStepChain_succ_sub t l)) D)

/-- **The slab weight of a slab of step `t e₁` is the slab weight of the standard slab.** -/
theorem slabWeight_slabVarCast {v : PlaneCylinder S} (hv : v = axisStep t)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS v + 0)) :
    slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r θ v 0 D =
      slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r θ (axisStep t) 0
        (slabVarCast _ hfin 1 (congrArg (fun v ↦ planeHeight hS v + 0) hv) D) := by
  subst hv
  rfl

end Ins

section Op

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  {t : ℤ} (ht : 0 < t)
  [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
    (planeHeight hS (axisStep (S := S) t) + 0))]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]

/-- **The slab operator of the standard site-plane slab** of height `2 t` along `e₁`, in the
background `τ'`, of the Grassmann insertion `G`, with the symmetric crossing weights:
`𝔖[G]` on `L²(Z ⊗ count)`, `Z` the collar variables of the site plane ([LP1] `eq:slab-kernel`).
A real insertion `Y` is the scalar insertion `algebraMap ∘ Y`. -/
noncomputable def axisSlabOp (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
    Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
      (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) (Measure.count : Measure ℤ)).prod
          (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
            (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))) :=
  transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
      (boxReal r 0) Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
    (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
      (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) Measure.count)
    (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) () ()
      (axisSymIntegrand hS hfin r w ρ M ht τ' G))

/-- **The slab operators of the fold insertions**: `𝔖[G]` on the even slabs and `𝔖[G]⋆` on the
odd ones ([LP1] `eq:slab-operator-rules`). -/
theorem axisSlabOp_axisFoldIns (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] (l : ℕ) :
    axisSlabOp hS hfin r w ρ M ht τ' (axisFoldIns hS hfin r (axisSlabReflIns hS) G l) =
      if Even l then axisSlabOp hS hfin r w ρ M ht τ' G
      else ContinuousLinearMap.adjoint (axisSlabOp hS hfin r w ρ M ht τ' G) := by
  unfold axisFoldIns
  split_ifs
  · rfl
  · exact transferOp_axisSymIntegrand_axisSlabMirror hS hfin r w ρ M ht hr ht1 τ' hτ' hGm hκ hCG hG

omit [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] in
/-- **The fold of a scalar insertion is the scalar insertion of the fold**: `Θ` fixes real
scalars (`axisSlabReflIns_algebraMap`). -/
theorem axisFoldIns_algebraMap
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ℝ) (l : ℕ) :
    axisFoldIns hS hfin r (axisSlabReflIns hS) (fun D ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) (Y D : ℂ)) l =
      fun D ↦ algebraMap ℂ _ ((axisFoldIns hS hfin r id Y l D : ℝ) : ℂ) := by
  unfold axisFoldIns
  split_ifs
  · rfl
  · exact funext fun D ↦ (axisSlabReflIns_algebraMap hS _).trans (by rw [Complex.conj_ofReal]; rfl)

/-- **The slab operators of the fold insertions of a real insertion `Y`**: `𝔖[Y]` on the even
slabs and `𝔖[Y]⋆` on the odd ones. -/
theorem axisSlabOp_axisFoldIns_algebraMap (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ℝ} (hYm : Measurable Y) {κ CY : ℝ}
    (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] (l : ℕ) :
    axisSlabOp hS hfin r w ρ M ht τ'
        (fun D ↦ algebraMap ℂ _ ((axisFoldIns hS hfin r id Y l D : ℝ) : ℂ)) =
      if Even l then axisSlabOp hS hfin r w ρ M ht τ' (fun D ↦ algebraMap ℂ _ (Y D : ℂ))
      else ContinuousLinearMap.adjoint
        (axisSlabOp hS hfin r w ρ M ht τ' (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) :=
  (congrArg (axisSlabOp hS hfin r w ρ M ht τ') (axisFoldIns_algebraMap hS hfin r Y l)).symm.trans
    (axisSlabOp_axisFoldIns hS hfin r w ρ M ht hr ht1 τ' hτ'
      (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ))
      (fun K ↦ ExteriorAlgebra.measurable_repr_algebraMap
        (Complex.measurable_ofReal.comp hYm) K) hκ hCY
      (fun D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
        (slabWeight_nonneg (r := r) _ D) (hY D) K) l)

omit [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] in
/-- **The coefficients of the Grassmann fold insertions are measurable** if those of `G` are (the
reflection `Θ` is conjugate-linear, `exists_semilinearMap_eq_slabReflectIns`). -/
theorem measurable_repr_axisFoldIns
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K) (l : ℕ)
    (K : Finset (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)) :
    Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (axisFoldIns hS hfin r (axisSlabReflIns hS) G l D) K := by
  unfold axisFoldIns
  split_ifs
  · exact hGm K
  · obtain ⟨f, hf⟩ := exists_semilinearMap_eq_slabReflectIns axisNormal_dvd_two
      (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
      (diagonal frameSign) (axisStep_add_eq hS) (axisStep_add_eq hS)
    have h := ExteriorAlgebra.measurable_repr_semilinearMap Complex.continuous_conj.measurable f
      (x := fun D ↦ G (axisSlabMirror hS hfin r D))
      (fun S ↦ (hGm S).comp (measurable_slabMirrorVar _ r _ _ _)) K
    rw [hf] at h
    exact h

omit [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] in
/-- **The coefficients of the seam-gauged fold insertions are measurable** if those of `G` are
(the seam gauge `g = planeSeamGauge (2 t)` on the generators is linear). -/
theorem measurable_repr_map_axisFoldIns
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K) (l : ℕ)
    (K : Finset (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)) :
    Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
            (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
            (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
      (axisFoldIns hS hfin r (axisSlabReflIns hS) G l D)) K :=
  ExteriorAlgebra.measurable_repr_semilinearMap measurable_id
    (ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep (S := S) t) + 0) ↦
          (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep (S := S) t) + 0) ↦
          (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))).toLinearMap
    (measurable_repr_axisFoldIns hS hfin r hGm l) K

omit [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] in
/-- **The kernel of the reflected insertion is measurable.** -/
theorem measurable_axisSymIntegrand_axisFoldIns_slabAssemble (hr : r ≠ 0) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K) (l : ℕ)
    (I I' : Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :
    Measurable fun q : (CollarCellVar (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 × InteriorCellVar (fun i ↦ planeCylinderHom S
        (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 (planeHeight hS (axisStep (S := S) t) + 0)) ×
          CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 ↦
      axisSymIntegrand hS hfin r w ρ M ht τ'
        (axisFoldIns hS hfin r (axisSlabReflIns hS) G l)
        (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) 0 0
          (planeHeight hS (axisStep (S := S) t) + 0) q.1.1 q.1.2 q.2) I I' := by
  unfold axisFoldIns
  split_ifs
  · exact measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ' hGm I I'
  · have hm := (measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ' hGm I' I).comp
      ((measurable_snd.prodMk ((mirrorInteriorEquiv (axisSlabRefl hS t) r
        (planeHeight_axisSlabRefl hS) (axisStep_add_eq hS)
          ((add_comm _ _).trans (axisStep_add_eq hS))).measurable.comp
          measurable_fst.snd)).prodMk measurable_fst.fst)
    convert Complex.continuous_conj.measurable.comp hm using 1
    funext q
    simp only [Function.comp_apply]
    rw [axisSymIntegrand_axisSlabMirror hS hfin r w ρ M ht hr τ' hτ' G,
      axisSlabMirror_slabAssemble hS hfin r ht1, conjTranspose_apply, Complex.star_def]

/-- **The kernel of the reflected insertion is Hilbert–Schmidt** when that of `G` is: the
reflection exchanges the collars and preserves the interior measure. -/
theorem lintegral_axisSymIntegrand_axisFoldIns_sq_ne_top (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] (l : ℕ) :
    ∫⁻ p, (∫⁻ z, ‖axisSymIntegrand hS hfin r w ρ M ht τ'
        (axisFoldIns hS hfin r (axisSlabReflIns hS) G l)
        (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t)
          ((fun _ : Unit ↦ (0 : ℤ)) ()) ((fun _ : Unit ↦ (0 : ℤ)) ())
          (planeHeight hS (axisStep (S := S) t) + 0) p.2.1 z p.1.1) p.1.2 p.2.2‖ₑ
        ∂(interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())
            (planeHeight hS (axisStep (S := S) t) + 0))) ^ 2
      ∂(((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod
          (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
            (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))).prod
        ((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod Measure.count)) ≠ ⊤ := by
  have h := lintegral_axisSymIntegrand_sq_ne_top hS hfin r w ρ M ht hr ht1 τ' hκ hCG hG
  unfold axisFoldIns
  split_ifs
  · exact h
  · have hin : ∀ p : ((CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 ×
        Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
          ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) ×
        (CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 ×
        Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
          ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))),
        ∫⁻ z, ‖axisSymIntegrand hS hfin r w ρ M ht τ'
          (fun D ↦ axisSlabReflIns hS (G (axisSlabMirror hS hfin r D)))
          (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) 0 0
            (planeHeight hS (axisStep (S := S) t) + 0) p.2.1 z p.1.1) p.1.2 p.2.2‖ₑ
          ∂(interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
            Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0)) =
        ∫⁻ z, ‖axisSymIntegrand hS hfin r w ρ M ht τ' G
          (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) 0 0
            (planeHeight hS (axisStep (S := S) t) + 0) p.1.1 z p.2.1) p.2.2 p.1.2‖ₑ
          ∂(interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
            Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0)) := fun p ↦ by
      have hst : ∀ z : ℂ, ‖star z‖ₑ = ‖z‖ₑ := fun z ↦ by
        rw [Complex.star_def]
        exact RCLike.enorm_conj z
      simp only [axisSymIntegrand_axisSlabMirror hS hfin r w ρ M ht hr.ne' τ' hτ' G,
        axisSlabMirror_slabAssemble hS hfin r ht1, conjTranspose_apply, hst]
      exact (measurePreserving_axisMirrorInterior hS hfin r).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _) fun z ↦ ‖axisSymIntegrand hS hfin r w ρ M ht τ' G
          (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) 0 0
            (planeHeight hS (axisStep (S := S) t) + 0) p.1.1 z p.2.1) p.2.2 p.1.2‖ₑ
    simp only [hin]
    rw [← lintegral_prod_swap]
    exact h

end Op

/-! ### The fold identity -/

section Fold

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht1 : 1 < t) (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
  (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0) (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΓ) 0 τS (cellTranslate (axisStep n) b) =
    readLinkField (planeProj hSΓ) 0 τS b)

omit [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] in
include hτt ha in
/-- **The symmetric slab transfer matrices of the straight chain of the straightened torus are the
symmetric slab Fock matrix of the standard slab** in the background `τ'`, with the Grassmann
insertion `ξ` of the slab read on the standard slab as `x`: the seam of `x₁ mod a` lies in the
last slab, where it is the gauge transformation `g = planeSeamGauge (2 t)` that cancels the
closing parity, the insertion of the last slab being `g x`. -/
theorem chainSymFock_axisStepChain (l : Fin (2 * k + 2))
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStepChain t (2 * k + 2) l.succ -
        axisStepChain t (2 * k + 2) l.castSucc) + 0))
    (ξ : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStepChain t (2 * k + 2) l.succ -
        axisStepChain t (2 * k + 2) l.castSucc) + 0) ×ₗ Fin 2 → ℂ))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep t) + 0) ×ₗ Fin 2 → ℂ))
    (hξ : HEq ξ (if l = Fin.last (2 * k + 1) then ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))) x
      else x)) :
    chainSymFock (planeHeight hS) axisNormal (planeCylinderHom S) (planeProj hSΓ) hfin 1 r
        frameGamma w ρ M (τS * axisCoordSeam 0 hΓa) (ofs := fun _ : Unit ↦ (0 : ℤ))
        (fun _ ↦ siteCrossRoot hS w ρ M) (fun _ ↦ siteCrossSign hS w ρ M)
        (q := fun _ ↦ ()) rfl (axisStepChain_gap hS ht1 (2 * k)) l D ξ =
      Matrix.sigmaBlock () () (axisSymFock hS hfin r w ρ M (zero_lt_one.trans ht1)
        (readLinkField (planeProj hSΓ) 0 τS) (slabVarCast _ hfin 1
          (congrArg (fun v ↦ planeHeight hS v + 0) (axisStepChain_succ_sub t l)) D) x) := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  rw [chainSymFock]
  by_cases hl : l = Fin.last (2 * k + 1)
  · rw [ite_eq_left hl]
    rw [ite_eq_left hl] at hξ
    congr 1
    exact symSlabFock_mul_fockParity_of_step_eq hS hfin r w ρ M ht0
      (axisStepChain_succ_sub t l) _ _ _ (readLinkField (planeProj hSΓ) 0 τS)
      (fun b hb ↦ readLinkField_axisFold_last hS hSΓ τS hτt hΓa (nsmul_axisStep _ t)
        (by rw [ha, hl, Fin.val_castSucc, Fin.val_last]; push_cast; ring)
        (by have := mul_nonneg (Int.natCast_nonneg (l.castSucc : ℕ)) ht0.le; omega)
        (by rw [planeHeight_axisStep hS]; omega) hb) D ξ x hξ
  · rw [ite_eq_right hl, Matrix.mul_one]
    rw [ite_eq_right hl] at hξ
    congr 1
    have hl' : ((l : ℕ) : ℤ) + 1 ≤ 2 * k + 1 := by
      have := Fin.val_lt_last hl
      omega
    exact symSlabFock_of_step_eq hS hfin r w ρ M ht0 (axisStepChain_succ_sub t l) _ _ _
      (readLinkField (planeProj hSΓ) 0 τS)
      (fun b hb ↦ readLinkField_axisFold_of_lt hS hSΓ τS hτt hΓa (nsmul_axisStep _ t)
        (by have := mul_nonneg (Int.natCast_nonneg (l.castSucc : ℕ)) ht0.le; omega)
        (by rw [planeHeight_axisStep hS, ha, Fin.val_castSucc]; nlinarith) hb) D ξ x hξ

omit [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] in
include hτt ha in
/-- **The trace of the slab integrands of the straight chain of the straightened torus is the
trace of the standard symmetric slab integrands** (pointwise in the slab variables `D_l`, read on
the standard slab as `D'_l`), for Grassmann insertions `G_l` of the slabs of any parity read on
the standard slab as `F_l` (as `g F_l` on the last slab, `g = planeSeamGauge (2 t)` the seam
gauge). -/
theorem trace_chainSlabIntegrand_axisStepChain (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (G : (l : Fin (2 * k + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 0 (planeHeight hS (axisStepChain t (2 * k + 2) l.succ -
        axisStepChain t (2 * k + 2) l.castSucc) + 0) → ExteriorAlgebra ℂ (chainBlockSite
          (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStepChain t
            (2 * k + 2) l.succ - axisStepChain t (2 * k + 2) l.castSucc) + 0) ×ₗ Fin 2 → ℂ))
    (F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep t) + 0) → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep t) + 0) ×ₗ Fin 2 → ℂ))
    (D : (l : Fin (2 * k + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 0 (planeHeight hS (axisStepChain t (2 * k + 2) l.succ -
        axisStepChain t (2 * k + 2) l.castSucc) + 0))
    (D' : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 0 (planeHeight hS (axisStep t) + 0))
    (hD : ∀ l, slabVarCast _ hfin 1
      (congrArg (fun v ↦ planeHeight hS v + 0) (axisStepChain_succ_sub t l)) (D l) = D' l)
    (hG : ∀ l, HEq (G l (D l)) (if l = Fin.last (2 * k + 1) then ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
          (F l (D' l))
      else F l (D' l))) :
    trace (List.ofFn fun l : Fin (2 * k + 2) ↦ chainSlabIntegrand (planeHeight hS) axisNormal
        (planeCylinderHom S) (planeProj hSΓ) hfin 1 r (fun _ : Unit ↦ (0 : ℤ)) frameGamma w ρ M
        (τS * axisCoordSeam 0 hΓa) (q := fun _ ↦ ()) rfl (axisStepChain_gap hS ht1 (2 * k))
        (fun _ ↦ 1 / 4) G l.rev (D l.rev)).prod =
      trace (List.ofFn fun l : Fin (2 * k + 2) ↦ axisSymIntegrand hS hfin r w ρ M
        (zero_lt_one.trans ht1) (readLinkField (planeProj hSΓ) 0 τS) (F l.rev)
        (D' l.rev)).prod := by
  refine Matrix.trace_list_ofFn_rev_eq_of_transpose_smul
    (G := fun l ↦ chainSlabIntegrand (planeHeight hS) axisNormal
        (planeCylinderHom S) (planeProj hSΓ) hfin 1 r (fun _ : Unit ↦ (0 : ℤ)) frameGamma w ρ M
        (τS * axisCoordSeam 0 hΓa) (q := fun _ ↦ ()) rfl (axisStepChain_gap hS ht1 (2 * k))
        (fun _ ↦ 1 / 4) G l (D l))
    (G' := fun l ↦ axisSymIntegrand hS hfin r w ρ M (zero_lt_one.trans ht1)
      (readLinkField (planeProj hSΓ) 0 τS) (F l) (D' l))
    (c := fun l ↦ ((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStepChain t (2 * k + 2) l.succ -
        axisStepChain t (2 * k + 2) l.castSucc) 0 (D l) : ℝ) : ℂ))
    (F := fun l ↦ chainFock (planeHeight hS) axisNormal (planeCylinderHom S) (planeProj hSΓ) hfin
      1 r frameGamma w ρ M (τS * axisCoordSeam 0 hΓa) (ofs := fun _ : Unit ↦ (0 : ℤ))
      (q := fun _ ↦ ()) rfl (axisStepChain_gap hS ht1 (2 * k)) l (D l) (G l (D l)))
    (c' := fun l ↦ ((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 (D' l) : ℝ) : ℂ))
    (F' := fun l ↦ Matrix.sigmaBlock () () (axisSymFock hS hfin r w ρ M (zero_lt_one.trans ht1)
      (readLinkField (planeProj hSΓ) 0 τS) (D' l) (F l (D' l))))
    (fun l ↦ rfl) (fun l ↦ by rw [axisSymIntegrand, Matrix.sigmaBlock_smul]) ?_ ?_
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← hD l, ← slabWeight_slabVarCast hS hfin r (axisStepChain_succ_sub t l)]
  · rw [trace_chainFock_eq_trace_chainSymFock (planeCylinderHom S) (planeProj hSΓ) hfin 1 r
      (ξ := fun l ↦ G l (D l))
      frameGamma w ρ M (τS * axisCoordSeam 0 hΓa) (ofs := fun _ : Unit ↦ (0 : ℤ))
      (fun _ ↦ siteCrossRoot hS w ρ M) (fun _ ↦ siteCrossSign hS w ρ M) (q := fun _ ↦ ()) rfl
      (axisStepChain_gap hS ht1 (2 * k)) D fun l ↦ slabCross_level_eq_mul axisNormal_dvd_two
        (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
        (signedPerm_planeRefl axisNormal_dvd_two hS) ⟨0, map_zero _⟩
        (planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS)
        spinMatrix_pauliFrame_axisNormal w ρ M hw hρ pauli_two_diag_eq_one_or _ _]
    exact congrArg (fun f ↦ trace (List.ofFn f).prod) (funext fun l ↦ by
      rw [chainSymFock_axisStepChain hS hSΓ hfin r w ρ M ht1 k ha hΓa τS hτt l (D l) _ _ (hG l),
        hD l])

include hτt ha in
/-- **The folded partition function of the straightened torus as the integral of the trace of the
standard symmetric slab integrands** of the fold insertions (the first half of
`integral_photonFermionWeight_axisFold_eq`). -/
theorem integral_photonFermionWeight_axisFold_eq_integral_trace (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : ![(a : ℤ), 0, 0] ∈ Γ)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep t) + 0) → ℝ)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ} (hG : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), axisFoldIns hS hfin r id Y l
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          ((l : ℕ) • axisStep t) 0 (planeHeight hS (axisStep t) + 0) x)) :
    ((∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M (τS * axisCoordSeam 0 hΓa) c *
        G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∫ x, trace (List.ofFn fun l : Fin (2 * k + 2) ↦ axisSymIntegrand hS hfin r w ρ M
          (zero_lt_one.trans ht1) (readLinkField (planeProj hSΓ) 0 τS)
          (fun D ↦ algebraMap ℂ _ ((axisFoldIns hS hfin r id Y l.rev D : ℝ) : ℂ))
          (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
            (axisStepChain t (2 * k + 2) l.rev.castSucc) 0 (planeHeight hS (axisStep t) + 0)
            x)).prod
        ∂((Measure.pi fun _ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 ↦ boxReal r 0).prod
          (Measure.pi fun _ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) ↦
            (Measure.count : Measure ℤ))) := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hlast : axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0 = planeCylinderHom S ![(a : ℤ), 0, 0] := by
    rw [axisStepChain_last_sub, ha]
    push_cast
    rfl
  have hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ ![(a : ℤ), 0, 0] ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct]
    simpa using hΓa γ hγ
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisStepChain (S := S) t (2 * k + 2)
      (Fin.last (2 * k + 2)) - axisStepChain t (2 * k + 2) 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hP : 0 < planeHeight hS (axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0) := by
    have h2k : (0 : ℤ) < 2 * k + 2 := by positivity
    have ha0 : (0 : ℤ) < a := by rw [ha]; exact mul_pos h2k ht0
    rw [hlast, planeHeight_axis_mk]
    simp only [Matrix.cons_val_zero]
    omega
  have hpf : ∀ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1,
      photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M (τS * axisCoordSeam 0 hΓa) c =
        photonFermionWeight (QuotientAddGroup.mk' Γ) pauliFrame w ρ M
          (τS * axisCoordSeam 0 hΓa) c :=
    fun c ↦ (photonFermionWeight_pauliFrame _ _ _ _ _ c).symm
  simp only [hpf]
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hYGch : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), axisChainIns hS hfin r id Y (2 * k + 2) l
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          (axisStepChain t (2 * k + 2) l.castSucc) 0
          (planeHeight hS (axisStepChain t (2 * k + 2) l.succ -
            axisStepChain t (2 * k + 2) l.castSucc) + 0) x) := fun x ↦ by
    refine (hYG x).trans (Finset.prod_congr rfl fun l _ ↦ ?_)
    rw [axisChainIns, slabVarCast_readSlab]
    rfl
  refine (integral_photonFermionWeight_eq_integral_trace (planeCylinderHom S) (planeProj hSΓ)
    hfin 1 r (fun _ : Unit ↦ (0 : ℤ)) pauliFrame w ρ M (τS * axisCoordSeam 0 hΓa)
    (s := axisStepChain t (2 * k + 2)) (q := fun _ ↦ ()) axisNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v) le_rfl
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _) hker hπ rfl
    (planeHeight_axisStepChain_gap hS ht1) isHermitian_pauliFrame (fun _ ↦ 1 / 4)
    (axisChainIns hS hfin r id Y (2 * k + 2)) hG hYGch).trans ?_
  have hc : ∀ {H H' : ℤ} (_ : H = H') (c : ℂ), HEq (algebraMap ℂ (ExteriorAlgebra ℂ
      (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 H ×ₗ Fin 2 → ℂ)) c)
      (algebraMap ℂ (ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 H' ×ₗ Fin 2 → ℂ)) c) := by
    intro H H' h c
    subst h
    rfl
  exact (integral_congr_ae (ae_of_all _ fun x ↦ trace_chainSlabIntegrand_axisStepChain hS hSΓ
    hfin r w ρ M ht1 k ha hΓa τS hτt hw hρ
    (fun l D ↦ algebraMap ℂ _ ((axisChainIns hS hfin r id Y (2 * k + 2) l D : ℝ) : ℂ))
    (fun l D ↦ algebraMap ℂ _ ((axisFoldIns hS hfin r id Y l D : ℝ) : ℂ))
    (fun l ↦ readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisStepChain t (2 * k + 2) l.castSucc) 0 (planeHeight hS (axisStepChain t (2 * k + 2)
        l.succ - axisStepChain t (2 * k + 2) l.castSucc) + 0) x)
    (fun l ↦ readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisStepChain t (2 * k + 2) l.castSucc) 0 (planeHeight hS (axisStep t) + 0) x)
    (fun l ↦ slabVarCast_readSlab (planeProj hSΓ) _ hfin 1 _ _ x) fun l ↦ by
      rw [AlgHom.commutes, ite_self, axisChainIns, slabVarCast_readSlab]
      exact hc (congrArg (fun v ↦ planeHeight hS v + 0) (axisStepChain_succ_sub t l)) _))

include hτt ha in
/-- **The folded partition function of the straightened torus is the Schatten norm of the slab
operator** (the first line of [LP1] `prop:slab-fold-holder`, along `x₁` between site walls),
`Z_{𝕋⁰}[fold Y] = ‖𝔖[Y]‖_{2(k+1)}^{2(k+1)}`.
Let `𝕋⁰ = ℤ³ / Γ` have the cross-section `S = Γ ∩ {x₁ = 0}` and the straight closing vector
`a e₁`, `a = 2 (k + 1) t`, `t > 1`, and carry the background `τ_S · σ₁`, `σ₁` the seam of
`x₁ mod a` (the character `χ⁰(a e₁) = -1` of `eq:slab-straight-vector`), the pullback `τ'` of
`τ_S` to the cylinder invariant under the translations along `e₁` and the reflection `x₁ ↦ -x₁`.
For `w ≥ 0`, `|ρ| ≤ 1`, a measurable insertion `Y` of the standard slab `[0, 2 t]` dominated by
a slab Gaussian, and an observable `G` of the field strength reading the fold of `Y` (`Y` on the
slabs `2 j t ≤ 2 x₁ ≤ 2 (j + 1) t` of even `j`, its reflection `Y ∘ Θ` on the odd ones), in every
countable Hilbert basis of the collar space, `Z_{𝕋⁰}[G] = Tr ((𝔖[Y]⋆ 𝔖[Y])^{k+1})`. -/
theorem integral_photonFermionWeight_axisFold_eq (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : ![(a : ℤ), 0, 0] ∈ Γ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΓ) 0 τS) = readLinkField (planeProj hSΓ) 0 τS)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep t) + 0) → ℝ} (hYm : Measurable Y) {κ CY : ℝ} (hκ : 0 < κ)
    (hCY : 0 ≤ CY)
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ} (hG : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), axisFoldIns hS hfin r id Y l
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          ((l : ℕ) • axisStep t) 0 (planeHeight hS (axisStep t) + 0) x))
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0)
        (Measure.count : Measure ℤ)).prod (Measure.count : Measure (Σ _ : Unit,
          Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
            ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M (τS * axisCoordSeam 0 hΓa) c *
        G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (axisSlabOp hS hfin r w ρ M
          (zero_lt_one.trans ht1) (readLinkField (planeProj hSΓ) 0 τS)
            fun D ↦ algebraMap ℂ _ (Y D : ℂ)) *
        axisSlabOp hS hfin r w ρ M (zero_lt_one.trans ht1) (readLinkField (planeProj hSΓ) 0 τS)
          fun D ↦ algebraMap ℂ _ (Y D : ℂ)) ^ (k + 1)) (b i)⟫_ℂ := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hτ' := reflectLinkField_axisSlabRefl_of_translate hτt hτθ t
  have hlast : axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0 = planeCylinderHom S ![(a : ℤ), 0, 0] := by
    rw [axisStepChain_last_sub, ha]
    push_cast
    rfl
  have hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ ![(a : ℤ), 0, 0] ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct]
    simpa using hΓa γ hγ
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisStepChain (S := S) t (2 * k + 2)
      (Fin.last (2 * k + 2)) - axisStepChain t (2 * k + 2) 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hP : 0 < planeHeight hS (axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0) := by
    have h2k : (0 : ℤ) < 2 * k + 2 := by positivity
    have ha0 : (0 : ℤ) < a := by rw [ha]; exact mul_pos h2k ht0
    rw [hlast, planeHeight_axis_mk]
    simp only [Matrix.cons_val_zero]
    omega
  refine (integral_photonFermionWeight_axisFold_eq_integral_trace hS hSΓ hfin r w ρ M ht1 k ha
    hΓa τS hτt hΓS hw hρ hg Y hG hYG).trans ?_
  refine (integral_trace_readSlab_eq_tsum_inner_sigma_of_step (boxReal r 0) Measure.count
    (fun _ : Unit ↦ (0 : ℤ)) (s := axisStepChain t (2 * k + 2)) (o := fun _ ↦ ())
    (π := planeProj hSΓ) (δ := 1) (h := planeHeight hS)
    (e := fun i ↦ planeCylinderHom S (Pi.single i 1)) (hfin := hfin)
    (surjective_planeProj _) hker hπ hP zero_le_one
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) rfl
    (planeHeight_axisStepChain_gap hS ht1) (fun _ ↦ axisStep t)
    (fun _ ↦ planeHeight hS (axisStep t) + 0) (axisStepChain_succ_sub t) (fun _ ↦ rfl)
    (fun l ↦ axisSymIntegrand hS hfin r w ρ M ht0 (readLinkField (planeProj hSΓ) 0 τS)
      (fun D ↦ algebraMap ℂ _ ((axisFoldIns hS hfin r id Y l D : ℝ) : ℂ)))
    (fun l I I' ↦ by
      have h := measurable_axisSymIntegrand_axisFoldIns_slabAssemble hS hfin r w ρ M ht0
        hr.ne' ht1 _ hτ' (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ))
        (fun K ↦ ExteriorAlgebra.measurable_repr_algebraMap
          (Complex.measurable_ofReal.comp hYm) K) l I I'
      rwa [axisFoldIns_algebraMap] at h)
    ?h2 b).trans ?_
  case h2 =>
    intro l
    have h := lintegral_axisSymIntegrand_axisFoldIns_sq_ne_top hS hfin r w ρ M ht0 hr ht1
      (readLinkField (planeProj hSΓ) 0 τS) hτ' (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ)) hκ hCY
      (fun D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
        (slabWeight_nonneg (r := r) _ D) (hY D) K) (l : ℕ)
    rwa [axisFoldIns_algebraMap] at h
  have hprod : (List.ofFn fun l : Fin (2 * k + 2) ↦ axisSlabOp hS hfin r w ρ M ht0
      (readLinkField (planeProj hSΓ) 0 τS)
        (fun D ↦ algebraMap ℂ _
          ((axisFoldIns hS hfin r id Y (l.rev : ℕ) D : ℝ) : ℂ))).prod =
      (ContinuousLinearMap.adjoint (axisSlabOp hS hfin r w ρ M ht0
          (readLinkField (planeProj hSΓ) 0 τS) fun D ↦ algebraMap ℂ _ (Y D : ℂ)) *
        axisSlabOp hS hfin r w ρ M ht0 (readLinkField (planeProj hSΓ) 0 τS)
          fun D ↦ algebraMap ℂ _ (Y D : ℂ)) ^ (k + 1) := by
    rw [← List.prod_ofFn_rev_ite_even]
    exact congrArg List.prod (congrArg List.ofFn (funext fun l ↦
      axisSlabOp_axisFoldIns_algebraMap hS hfin r w ρ M ht0 hr ht1 _ hτ' hYm hκ hCY hY l.rev))
  refine (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ) ?_).trans
    (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ) hprod)
  refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
  unfold axisSlabOp
  rfl


include hτt ha in
/-- **The partition function of the straightened torus is the fold trace of the constant slab**
([LP1] `prop:slab-fold-holder`, first line, at the constant integrand, the input of
`eq:slab-partition-chain`): `Z_{𝕋⁰}[1] = Tr ((𝔖[1]⋆ 𝔖[1])^{k+1})`. The witness of the insertion
hypotheses of `integral_photonFermionWeight_axisFold_eq`. -/
theorem integral_photonFermionWeight_axisFold_one_eq (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : ![(a : ℤ), 0, 0] ∈ Γ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΓ) 0 τS) = readLinkField (planeProj hSΓ) 0 τS)
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0)
        (Measure.count : Measure ℤ)).prod (Measure.count : Measure (Σ _ : Unit,
          Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
            ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M (τS * axisCoordSeam 0 hΓa) c :
          ℝ) : ℂ) =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (axisSlabOp hS hfin r w ρ M
          (zero_lt_one.trans ht1) (readLinkField (planeProj hSΓ) 0 τS) fun _ ↦ 1) *
        axisSlabOp hS hfin r w ρ M (zero_lt_one.trans ht1) (readLinkField (planeProj hSΓ) 0 τS)
          fun _ ↦ 1) ^ (k + 1)) (b i)⟫_ℂ := by
  have h := integral_photonFermionWeight_axisFold_eq hS hSΓ hfin r w ρ M ht1 k ha hΓa τS hτt hΓS
    hr hw hρ hg hτθ (Y := fun _ ↦ 1) measurable_const (κ := 1 / 4) (CY := 1) (by norm_num)
    zero_le_one (fun D ↦ abs_one_mul_slabWeight_le _ _ _ _ _ _ D) (G := fun _ ↦ 1)
    measurable_const (fun x ↦ (Finset.prod_eq_one fun l _ ↦ by
      unfold axisFoldIns
      split_ifs <;> rfl).symm) b
  simpa only [mul_one, Complex.ofReal_one, map_one] using h

include hτt ha in
/-- **The folded partition function of a Grassmann insertion between site planes is the Schatten
norm of its slab operator** (the first line of [LP1] `prop:slab-fold-holder`, LPM1.tex:1856–1878,
for a Grassmann integrand `G` of any parity of the standard site slab, in the case of walls along
`x₁` at the site planes `x₁ = j t` and slabs of height `t > 1`; slabs of height `≤ 1` owed,
Divergences LP1-SHEAR): `Z_{𝕋⁰}[fold G] = ‖𝔖[G]‖_{2(k+1)}^{2(k+1)}`, in every countable Hilbert
basis of the collar space. The torus is that of `integral_photonFermionWeight_axisFold_eq` (the
photon case), the spin frame that of `e₁` (`pauliFrame`). The observable `Φ` places on the slab
`j` the fold insertion of `G` (`G` on the even slabs, `Θ G ∘ mirror`, `axisSlabReflIns`, on the
odd ones) and, on the last slab, multiplies its generators by the seam gauge
`g = planeSeamGauge (2 t)`, `-1` exactly on its top site layer `x₁ = a`: the source's `fold G`
read in the fundamental domain `0 ≤ x₁ < a` of the seam, as in
`chamberFunctional_axisLinkFold_eq`. -/
theorem chamberFunctional_axisFold_eq (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : ![(a : ℤ), 0, 0] ∈ Γ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΓ) 0 τS) = readLinkField (planeProj hSΓ) 0 τS)
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΓ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (axisSlabReflIns hS) G l D)
            else axisFoldIns hS hfin r (axisSlabReflIns hS) G l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              ((l : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod)
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0)
        (Measure.count : Measure ℤ)).prod (Measure.count : Measure (Σ _ : Unit,
          Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
            ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M (τS * axisCoordSeam 0 hΓa) r Φ =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (axisSlabOp hS hfin r w ρ M
          (zero_lt_one.trans ht1) (readLinkField (planeProj hSΓ) 0 τS) G) *
        axisSlabOp hS hfin r w ρ M (zero_lt_one.trans ht1) (readLinkField (planeProj hSΓ) 0 τS)
          G) ^ (k + 1)) (b i)⟫_ℂ := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hτ' := reflectLinkField_axisSlabRefl_of_translate hτt hτθ t
  have hlast : axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0 = planeCylinderHom S ![(a : ℤ), 0, 0] := by
    rw [axisStepChain_last_sub, ha]
    push_cast
    rfl
  have hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ ![(a : ℤ), 0, 0] ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct]
    simpa using hΓa γ hγ
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisStepChain (S := S) t (2 * k + 2)
      (Fin.last (2 * k + 2)) - axisStepChain t (2 * k + 2) 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hP : 0 < planeHeight hS (axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0) := by
    have h2k : (0 : ℤ) < 2 * k + 2 := by positivity
    have ha0 : (0 : ℤ) < a := by rw [ha]; exact mul_pos h2k ht0
    rw [hlast, planeHeight_axis_mk]
    simp only [Matrix.cons_val_zero]
    omega
  have hHl : ∀ l : Fin (2 * k + 2), planeHeight hS (axisStepChain (S := S) t (2 * k + 2) l.succ -
      axisStepChain t (2 * k + 2) l.castSucc) + 0 = planeHeight hS (axisStep (S := S) t) + 0 :=
    fun l ↦ congrArg (fun v ↦ planeHeight hS v + 0) (axisStepChain_succ_sub t l)
  have hbridge := chamberFunctional_eq_integral_trace_of_height (planeCylinderHom S)
    (planeProj hSΓ) hfin 1 r (fun _ : Unit ↦ (0 : ℤ)) frameGamma w ρ M
    (τS * axisCoordSeam 0 hΓa) (s := axisStepChain t (2 * k + 2)) (q := fun _ ↦ ())
    axisNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v) le_rfl
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _) hker hπ rfl
    (planeHeight_axisStepChain_gap hS ht1) (fun _ ↦ 1 / 4)
    (fun _ ↦ planeHeight hS (axisStep (S := S) t) + 0) hHl
    (G := fun l ↦ if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
        (axisFoldIns hS hfin r (axisSlabReflIns hS) G l D)
      else axisFoldIns hS hfin r (axisSlabReflIns hS) G l)
    (fun l K ↦ iteInduction (motive := fun
        (F : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
          (planeHeight hS (axisStep (S := S) t) + 0) →
            ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
              (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) ↦
        Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
            Fin 2)).ExteriorAlgebra.repr (F D) K)
      (fun _ ↦ measurable_repr_map_axisFoldIns hS hfin r hGm _ K)
      (fun _ ↦ measurable_repr_axisFoldIns hS hfin r hGm _ K))
    (G' := fun l D ↦ cast (congrArg (fun H ↦ ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) 0 H ×ₗ Fin 2 → ℂ)) (hHl l).symm)
      ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
        (axisFoldIns hS hfin r (axisSlabReflIns hS) G l D)
      else axisFoldIns hS hfin r (axisSlabReflIns hS) G l)
        (slabVarCast _ hfin 1 (hHl l) D)))
    (fun l D ↦ cast_heq _ _) hΦ
  refine Eq.trans ?_ (hbridge.trans ?_)
  · rfl
  refine (integral_congr_ae (ae_of_all _ fun x ↦ trace_chainSlabIntegrand_axisStepChain hS hSΓ
    hfin r w ρ M ht1 k ha hΓa τS hτt hw hρ _
    (fun l ↦ axisFoldIns hS hfin r (axisSlabReflIns hS) G l)
    (fun l ↦ readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisStepChain t (2 * k + 2) l.castSucc) 0 (planeHeight hS (axisStepChain t (2 * k + 2)
        l.succ - axisStepChain t (2 * k + 2) l.castSucc) + 0) x)
    (fun l ↦ readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisStepChain t (2 * k + 2) l.castSucc) 0 (planeHeight hS (axisStep t) + 0) x)
    (fun l ↦ slabVarCast_readSlab (planeProj hSΓ) _ hfin 1 _ _ x) fun l ↦ ?_)).trans ?_
  · refine (cast_heq _ _).trans (heq_of_eq ?_)
    rw [slabVarCast_readSlab]
    by_cases hl : l = Fin.last (2 * k + 1)
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl]
  refine (integral_trace_readSlab_eq_tsum_inner_sigma_of_step (boxReal r 0) Measure.count
    (fun _ : Unit ↦ (0 : ℤ)) (s := axisStepChain t (2 * k + 2)) (o := fun _ ↦ ())
    (π := planeProj hSΓ) (δ := 1) (h := planeHeight hS)
    (e := fun i ↦ planeCylinderHom S (Pi.single i 1)) (hfin := hfin)
    (surjective_planeProj _) hker hπ hP zero_le_one
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) rfl
    (planeHeight_axisStepChain_gap hS ht1) (fun _ ↦ axisStep t)
    (fun _ ↦ planeHeight hS (axisStep t) + 0) (axisStepChain_succ_sub t) (fun _ ↦ rfl)
    (fun l ↦ axisSymIntegrand hS hfin r w ρ M ht0 (readLinkField (planeProj hSΓ) 0 τS)
      (axisFoldIns hS hfin r (axisSlabReflIns hS) G l))
    (fun l I I' ↦ measurable_axisSymIntegrand_axisFoldIns_slabAssemble hS hfin r w ρ M ht0
      hr.ne' ht1 _ hτ' hGm l I I')
    ?h2 b).trans ?_
  case h2 =>
    exact fun l ↦ lintegral_axisSymIntegrand_axisFoldIns_sq_ne_top hS hfin r w ρ M ht0 hr ht1
      (readLinkField (planeProj hSΓ) 0 τS) hτ' hκ hCG hG (l : ℕ)
  have hprod : (List.ofFn fun l : Fin (2 * k + 2) ↦ axisSlabOp hS hfin r w ρ M ht0
      (readLinkField (planeProj hSΓ) 0 τS)
        (axisFoldIns hS hfin r (axisSlabReflIns hS) G (l.rev : ℕ))).prod =
      (ContinuousLinearMap.adjoint (axisSlabOp hS hfin r w ρ M ht0
          (readLinkField (planeProj hSΓ) 0 τS) G) *
        axisSlabOp hS hfin r w ρ M ht0 (readLinkField (planeProj hSΓ) 0 τS) G) ^ (k + 1) := by
    rw [← List.prod_ofFn_rev_ite_even]
    exact congrArg List.prod (congrArg List.ofFn (funext fun l ↦
      axisSlabOp_axisFoldIns hS hfin r w ρ M ht0 hr ht1 _ hτ' hGm hκ hCG hG l.rev))
  refine (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ) ?_).trans
    (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ) hprod)
  refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
  unfold axisSlabOp
  rfl

end Fold

end AbelianGauge
