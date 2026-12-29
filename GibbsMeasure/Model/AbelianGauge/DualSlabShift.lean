/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualChainStep
public import GibbsMeasure.Model.AbelianGauge.DualMirrorShift
public import GibbsMeasure.Model.ChamberDirac.ChamberChainShift

/-!
# CLASS-SHIFT, the Fock side: the dual slab entries of a slab whose upper level is re-based

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299: the boundary spaces and the slab operator depend on the level, not on how a chain
presents it. A slab of step `v` from the level `o` to the level `o'` (read at the base point plus
`v`) is the slab of step `v' = v - u` from `o` to `o'' = o' + h u`, for every `u` of any height.
`DualMirrorShift` carries the mirror side (the cells of the upper level and the Gram variables of
its cut cells, `dualMirrorShift`); here the Fock side:

* `AffineSignedPerm.crossSite_modeCongr_chainModeShift`, `…crossPartner…`,
  `AffineSignedPerm.crossCharge_modeCongr_chainModeShift`,
  `AffineSignedPerm.fockCharge_map_modeCongr_chainModeShift`: a Fock state of the level `o'`
  translated by `u` (`chainModeShift`) carries the charge read through the translation of the cut
  links.
* `dualSlabEntry_shift`: the dual slab entry of the slab of step `v` between the Fock states `I`,
  `I'` is the mode sign of the translation on `I'` times the entry of the slab of step `v'` between
  `I` and the translated state `Ψ(I')`, at the translated upper mirror variables
  (`slabAssemble_shift`, `slabWeight_shift`, `lowerGram_shift`, `slabFock_shift`), for crossing
  weights and diagonal matrices `diag(ε)` of the upper Fock states carried along (`1` and the
  closing parity `fockParity` among them).
* Witness (`dualSlabEntry_shift_diagMinus`): along `ℓ₋`, the upper level of offset `0` (class `0`)
  presented with the offset `ε` (class `1` of `twoClassOfs ε`, the presentation of the slab of
  `D'(k₁(h + s), n, n)`) at the step moved by `ε e₁`; the mode sign is `-1` on every pair of modes
  whose order the translation reverses (`modeCongrSign_chainModeShift_pair`).

The first fold of `prop:fold-any-side` (L4496–4503) at an odd side presents the upper level of the
exceptional slab of `C(n)` with the offset `0` and that of the slab of `D'(k₁(h + s), n, n)` with
the offset `1`; this file and `DualMirrorShift` identify the two slab integrands.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 `eq:slab-kernel`, `eq:slab-operator-rules`; archived `QED3/OLD/` §10.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AffineSignedPerm

section ChargeShift

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) {Sp : Type*} {u : X}

/-- The site of a crossing mode translated by `u` (any height) is the translated site. -/
theorem crossSite_modeCongr_chainModeShift {o' o'' : ℤ} (ho : o'' = o' + h u)
    (q : chainMode h m Sp o' ×ₗ Fin 2) :
    crossSite h m (modeCongr (chainModeShift h m Sp ho) q) =
      (((crossSite h m q).1.1 + u, (crossSite h m q).1.2), (crossSite h m q).2) := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  unfold crossSite
  by_cases hε : ε = 0 <;> simp [hε, modeCongr, chainModeShift, keySiteShift]

/-- The partner of a crossing mode translated by `u` (any height) is the translated partner. -/
theorem crossPartner_modeCongr_chainModeShift {o' o'' : ℤ}
    (ho : o'' = o' + h u) (q : chainMode h m Sp o' ×ₗ Fin 2) :
    crossPartner h m (modeCongr (chainModeShift h m Sp ho) q) =
      (((crossPartner h m q).1.1 + u, (crossPartner h m q).1.2), (crossPartner h m q).2) := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  unfold crossPartner
  by_cases hε : ε = 0 <;> simp [hε, modeCongr, chainModeShift, keySiteShift]

variable [DecidableEq X] (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite)

/-- **The charge of a crossing mode translated by `u`** (any height, from the level `o'` to
`o'' = o' + h u`) is its charge read through the translation of the cut links by `-u`. -/
theorem crossCharge_modeCongr_chainModeShift {o' o'' : ℤ} (ho : o'' = o' + h u)
    (q : chainMode h m Sp o' ×ₗ Fin 2) (b : cutCells (fun i ↦ p (Pi.single i 1)) hfin o'' 1) :
    crossCharge h m p hfin (modeCongr (chainModeShift h m Sp ho) q) b =
      crossCharge h m p hfin q ((cutCellShift (fun i ↦ p (Pi.single i 1)) hfin ho 1).symm b) := by
  unfold crossCharge
  rw [crossSite_modeCongr_chainModeShift ho, crossPartner_modeCongr_chainModeShift ho]
  have e1 : chamberNeighbor p ((crossSite h m q).1.1 + u, (crossSite h m q).1.2)
      (Fin.last (n + 1)) = ((crossPartner h m q).1.1 + u, (crossPartner h m q).1.2) ↔
      chamberNeighbor p (crossSite h m q).1 (Fin.last (n + 1)) = (crossPartner h m q).1 := by
    rw [chamberNeighbor_add_fst, Prod.ext_iff, Prod.ext_iff, add_left_inj]
  have e2 : bondLink p ((crossSite h m q).1.1 + u, (crossSite h m q).1.2) = b.1 ↔
      bondLink p (crossSite h m q).1 =
        ((cutCellShift (fun i ↦ p (Pi.single i 1)) hfin ho 1).symm b).1 := by
    rw [bondLink_add]
    change _ ↔ _ = cellTranslate (-u) b.1
    constructor
    · rintro hb
      rw [← hb, cellTranslate_neg_cellTranslate]
    · rintro hb
      rw [hb, cellTranslate_cellTranslate_neg]
  simp only [e1, e2]

/-- **The charge of a Fock state translated by `u`** (any height) is its charge read through the
translation of the cut links by `-u` (`crossCharge_modeCongr_chainModeShift`). -/
theorem fockCharge_map_modeCongr_chainModeShift {o' o'' : ℤ} (ho : o'' = o' + h u)
    (I : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    fockCharge h m p hfin (I.map (modeCongr (chainModeShift h m Sp ho)).toEmbedding) =
      fockCharge h m p hfin I ∘ (cutCellShift (fun i ↦ p (Pi.single i 1)) hfin ho 1).symm := by
  funext b
  simp only [fockCharge, Finset.sum_map, Finset.sum_apply, Function.comp_apply,
    Equiv.coe_toEmbedding, crossCharge_modeCongr_chainModeShift p hfin ho]

end ChargeShift

end AffineSignedPerm

namespace AbelianGauge

section EntryShift

open scoped ComplexConjugate

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {u : X}

omit [DecidableEq X] [DecidableEq Sp] in
/-- The diagonal weights around a matrix between two Fock spaces, entrywise. -/
theorem fockWeight_mul_mul_fockWeight_mul_fockWeight_apply {K K' : Type*} [LinearOrder K]
    [Fintype K] [LinearOrder K'] [Fintype K'] (β : K ×ₗ Fin 2 → ℂ)
    (B : Matrix (Finset (K ×ₗ Fin 2)) (Finset (K' ×ₗ Fin 2)) ℂ) (α ε : K' ×ₗ Fin 2 → ℂ)
    (J : Finset (K ×ₗ Fin 2)) (J' : Finset (K' ×ₗ Fin 2)) :
    (fockWeight β * B * fockWeight α * fockWeight ε) J J' =
      (∏ q ∈ J, β q) * B J J' * ((∏ q ∈ J', α q) * ∏ q ∈ J', ε q) := by
  simp only [fockWeight, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- **CLASS-SHIFT, the dual slab entries** ([LP1] `prop:unequal-slabs`, proof L4297–4299, for a
level presented with two offsets): the slab of step `v` from the level `o` to `o'` and the slab of
step `v' = v - u` from `o` to `o'' = o' + h u` (`u` of any height) have, between the Fock states
`I` and `I'`, the entries `𝔈_v(ξ, y, ξ'; I, I') = s(I') 𝔈_{v'}(ξ, y, τ_u ξ'; I, Ψ(I'))`: `Ψ` the
translation of the upper crossing modes by `u` (`chainModeShift`), `s(I') = ±1` its mode sign
(`modeCongrSign`), `τ_u ξ'` the upper mirror variables carried by the translation
(`collarShift`, `gramShift`), for upper crossing weights `α' ∘ Ψ = α`, diagonal matrices
`diag(ε)`, `diag(ε')` of the upper Fock states with `ε' ∘ Ψ = ε` (`1`; the closing parity
`fockParity = diag(-1)`), a split `θ` invariant under `u`, and every Grassmann insertion `G` of the
open slab (the two slabs have the same variables: `slabAssemble_shift`). -/
theorem dualSlabEntry_shift {o o' o'' H : ℤ} (v v' : X) (hv : v = v' + u) (hH : H = h v + o')
    (hH' : H = h v' + o'') (ho : o'' = o' + h u) (hgap : o < H)
    [Fintype (chainBlockSite h m Sp o H)] (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (α' : chainMode h m Sp o'' ×ₗ Fin 2 → ℂ)
    (hα : ∀ q, α' (modeCongr (chainModeShift h m Sp ho) q) = α q)
    (ε : chainMode h m Sp o' ×ₗ Fin 2 → ℂ) (ε' : chainMode h m Sp o'' ×ₗ Fin 2 → ℂ)
    (hε : ∀ q, ε' (modeCongr (chainModeShift h m Sp ho) q) = ε q)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (hθ : ∀ c, θ (cellTranslate u c) = θ c)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (ξ : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o 1)
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H)
    (ξ' : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o' 1)
    (I : Finset (chainMode h m Sp o ×ₗ Fin 2)) (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    dualSlabEntry h m p hfin r γ w ρ M v hH hgap τ β α (fockWeight ε) θ G ξ y ξ' I I' =
      ((modeCongrSign ℂ (chainModeShift h m Sp ho) I' : ℤ) : ℂ) *
        dualSlabEntry h m p hfin r γ w ρ M v' hH' hgap τ β α' (fockWeight ε') θ G ξ y
          (collarShift (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 ho ξ'.1,
            gramShift (fun i ↦ p (Pi.single i 1)) hfin ho 1 ξ'.2) I
          (I'.map (modeCongr (chainModeShift h m Sp ho)).toEmbedding) := by
  have hv' : v' = v - u := by rw [hv, add_sub_cancel_right]
  subst hv'
  unfold dualSlabEntry
  dsimp only
  rw [slabAssemble_shift v u o o' o'' H ho ξ.1 y ξ'.1]
  set D := slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 (v - u) o o'' H ξ.1 y
    (collarShift (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 ho ξ'.1)
  rw [slabWeight_shift r θ hθ v ho D, lowerGram_shift r v u ho (fockCharge h m p hfin I') D ξ'.2,
    ← fockCharge_map_modeCongr_chainModeShift p hfin ho,
    fockWeight_mul_mul_fockWeight_mul_fockWeight_apply,
    fockWeight_mul_mul_fockWeight_mul_fockWeight_apply,
    slabFock_shift _ _ v (v - u) hv hH hH' ho hgap, Finset.prod_map, Finset.prod_map]
  simp only [Equiv.coe_toEmbedding, hα, hε]
  ring

end EntryShift

/-! ### The witness along `ℓ₋`: the offsets `0` and `ε` -/

section Witness

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {Sp : Type*} [DecidableEq Sp] (γ : Fin 3 → Matrix Sp Sp ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal Sp k)]

/-- **CLASS-SHIFT, Fock side, at the exceptional slab of the first fold** ([LP1]
`prop:fold-any-side` L4496–4503, odd side: the exceptional slab of `C(n)` presents its upper level
with the offset `0` of the class `0`, the slab of `D'(k₁(h + s), n, n)` with the offset `ε` of the
class `1` of `twoClassOfs ε`): the slab of step `v' + ε e₁` to the offset `0` and the slab of step
`v'` to the offset `ε` have the same entries up to the mode sign of the translation by `ε e₁` and
the translation of the upper Fock states and mirror variables (`dualSlabEntry_shift` at the
height `planeHeight (ε e₁) = ε`, `twoClassOfs_one_eq_add_planeHeight`), with the upper weights
carried along and the split `1/4`. -/
theorem dualSlabEntry_shift_diagMinus (ε : ℤ) {o H : ℤ} (v' : PlaneCylinder S)
    (hH : H = planeHeight hS (v' + ε • planeCylinderHom S (Pi.single 0 1)) + twoClassOfs ε 0)
    (hH' : H = planeHeight hS v' + twoClassOfs ε 1) (hgap : o < H)
    [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H)]
    (τ : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (β : chainMode (planeHeight hS) diagMinusNormal Sp o ×ₗ Fin 2 → ℂ)
    (α' : chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 1) ×ₗ Fin 2 → ℂ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ×ₗ Fin 2 → ℂ))
    (ξ : CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 o ×
      GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o 1)
    (y : InteriorCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H)
    (ξ' : CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (twoClassOfs ε 0) ×
      GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin (twoClassOfs ε 0) 1)
    (I : Finset (chainMode (planeHeight hS) diagMinusNormal Sp o ×ₗ Fin 2))
    (I' : Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0) ×ₗ Fin 2)) :
    dualSlabEntry (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M
        (v' + ε • planeCylinderHom S (Pi.single 0 1)) hH hgap τ β
        (α' ∘ modeCongr (chainModeShift _ _ Sp (twoClassOfs_one_eq_add_planeHeight hS ε)))
        (fockWeight fun _ ↦ 1) (fun _ ↦ 1 / 4) G ξ y ξ' I I' =
      ((modeCongrSign ℂ (chainModeShift _ _ Sp (twoClassOfs_one_eq_add_planeHeight hS ε)) I' :
          ℤ) : ℂ) *
        dualSlabEntry (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M v' hH'
          hgap τ β α' (fockWeight fun _ ↦ 1) (fun _ ↦ 1 / 4) G ξ y
          (collarShift (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
              (twoClassOfs_one_eq_add_planeHeight hS ε) ξ'.1,
            gramShift (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin
              (twoClassOfs_one_eq_add_planeHeight hS ε) 1 ξ'.2) I
          (I'.map (modeCongr (chainModeShift _ _ Sp
            (twoClassOfs_one_eq_add_planeHeight hS ε))).toEmbedding) :=
  dualSlabEntry_shift (planeCylinderHom S) hfin r γ w ρ M
    (u := ε • planeCylinderHom S (Pi.single 0 1)) (o' := twoClassOfs ε 0) (o'' := twoClassOfs ε 1)
    (v' + ε • planeCylinderHom S (Pi.single 0 1)) v' rfl hH hH'
    (twoClassOfs_one_eq_add_planeHeight hS ε) hgap τ β
    (α' ∘ modeCongr (chainModeShift _ _ Sp (twoClassOfs_one_eq_add_planeHeight hS ε))) α'
    (fun _ ↦ rfl) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1 / 4) (fun _ ↦ rfl) G ξ y ξ' I I'

end Witness

end AbelianGauge
