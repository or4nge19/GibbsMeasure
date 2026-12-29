/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideArray
public import GibbsMeasure.Model.AbelianGauge.AdmissibleReflect

/-!
# Observables of the lattice field strength placed in the slabs of a plane cylinder

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4462–4480, L4534–4555): after each fold the cell observables are again functions
`e^{t O(g^* F̃)}` of the periodically extended field strength `F̃`, for affine signed permutations
`g` of `ℤ³` (translations and wall reflections). An observable `Ψ` of fields on `ℤ³` becomes a
slab insertion by the placement `c ↦ -s + [c]` of the cells of `ℤ³` in the slab at `s` of the
plane cylinder `ℤ³/S` (`slabLocalIns` over `T = ℤ³`). This insertion is a function of the slab
variables only, so ONE insertion is read on every torus `ℤ³/Γ`, `S ≤ Γ`:

* `AbelianGauge.slabLocalIns_cylinder_readSlab`: read at the slab `s + [d]`, the insertion of
  `Ψ` placed at `s` is `Ψ (τ_d^* F̃)` (`s + [d] = s`: `Ψ (F̃)`);
* `AbelianGauge.slabLocalIns_cylinder_mirror`: on the reflected variables of a slab
  (`slabMirrorVar`) the insertion is `Ψ` of the cell-wise reflected field
  (`slabField_slabMirrorVar`);
* `AbelianGauge.cylinder_mirror_readSlab`: the reflected field read at the slab `[s̃']` is
  `(τ_{s̃'} g τ_{-s̃})^* F̃`, `g` the lift to `ℤ³` of the slab reflection (`cellMap_cellEquiv`);
* `AbelianGauge.prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder`: the hypothesis `hYG` of the
  diagonal one-step folds for an array `∏_κ e^{t O(g_κ^* F̃)}` whose cells lie in the open cells
  of the frame `(diagFrame, A', 4j)`, `A' a = 2`, with this explicit placement;
* `AbelianGauge.abs_prod_exp_mul_le`: the uniform bound of the cell observables.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField

namespace AbelianGauge

section Bound

/-- **A product of exponentials of bounded terms is bounded**:
`|∏_{κ ∈ s} e^{t f κ}| ≤ e^{|t| B |ι'|}` when `|f κ| ≤ B`. -/
theorem abs_prod_exp_mul_le {ι' : Type*} [Fintype ι'] (s : Finset ι') {B : ℝ} (hB : 0 ≤ B)
    (t : ℝ) {f : ι' → ℝ} (hf : ∀ κ, |f κ| ≤ B) :
    |∏ κ ∈ s, Real.exp (t * f κ)| ≤ Real.exp (|t| * B * Fintype.card ι') := by
  rw [← Real.exp_sum, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  calc ∑ κ ∈ s, t * f κ ≤ ∑ _κ ∈ s, |t| * B :=
        Finset.sum_le_sum fun κ _ ↦ (le_abs_self _).trans ((abs_mul t (f κ)).trans_le
          (mul_le_mul_of_nonneg_left (hf κ) (abs_nonneg t)))
    _ = s.card * (|t| * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ |t| * B * Fintype.card ι' := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ s)
          (mul_nonneg (abs_nonneg t) hB)

end Bound

section Cylinder

variable {S Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℤ} (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (hSΓ : S ≤ Γ) (r : ℝ)

/-- **An observable of the lattice field placed in a slab, read at a translate of the slab**
([LP1] `prop:fold-any-side`, L4534–4555: the translated copies of the arrays): if `Ψ` depends only
on the cells of `U`, each placed by `c ↦ -s + [c]` in the window `[o, H]`, then read on `ℤ³/Γ` at
the slab `s' = s + [d]` the insertion is `Ψ (τ_d^* F̃)`, `F̃` the periodic extension of the torus
field strength (`slabField_readSlab`). -/
theorem slabLocalIns_cylinder_readSlab {U : Set (CubicalCell (Fin 3 → ℤ) (Fin 3) 2)}
    {Ψ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hΨ : ∀ G G' : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ, (∀ c ∈ U, G c = G' c) → Ψ G = Ψ G')
    (s s' : PlaneCylinder S) (d : Fin 3 → ℤ) (hs : s' = s + planeCylinderHom S d) {o H : ℤ}
    (hmem : ∀ c ∈ U, cellTranslate (-s) (cellProj (planeCylinderHom S) c) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H 2)
    (x : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ) ×
      (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℤ)) :
    slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (o := o) (H := H)
        (fun c ↦ cellTranslate (-s) (cellProj (planeCylinderHom S) c)) Ψ
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 s' o H x) =
      Ψ (fieldPull (translation d) 2 (periodicExtension (QuotientAddGroup.mk' Γ) 2
        (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1))
          x))) := by
  subst hs
  refine hΨ _ _ fun c hc ↦ (slabField_readSlab (fun _ ↦ rfl) _ x (hmem c hc)).trans ?_
  rw [fieldPull_translation_apply, cellEquiv_translation_apply, periodicExtension_apply]
  refine congrArg (torusField r _ x) (CubicalCell.ext ?_ rfl)
  simp only [cellProj_site, cellTranslate_site]
  rw [show planeCylinderHom S c.site + -s + (s + planeCylinderHom S d) =
    planeCylinderHom S (c.site + d) by rw [map_add]; abel]
  exact planeProj_planeCylinderHom hSΓ _

/-- **An observable of the lattice field placed in a slab and read there** is the observable of
the periodically extended torus field strength: `slabLocalIns Ψ (readSlab s' x) = Ψ (F̃)` for
`s' = s` (`slabLocalIns_cylinder_readSlab` without translation). -/
theorem slabLocalIns_cylinder_readSlab_self {U : Set (CubicalCell (Fin 3 → ℤ) (Fin 3) 2)}
    {Ψ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hΨ : ∀ G G' : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ, (∀ c ∈ U, G c = G' c) → Ψ G = Ψ G')
    (s s' : PlaneCylinder S) (hs : s' = s) {o H : ℤ}
    (hmem : ∀ c ∈ U, cellTranslate (-s) (cellProj (planeCylinderHom S) c) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H 2)
    (x : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ) ×
      (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℤ)) :
    slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (o := o) (H := H)
        (fun c ↦ cellTranslate (-s) (cellProj (planeCylinderHom S) c)) Ψ
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 s' o H x) =
      Ψ (periodicExtension (QuotientAddGroup.mk' Γ) 2
        (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1))
          x)) := by
  subst hs
  refine hΨ _ _ fun c hc ↦ (slabField_readSlab (fun _ ↦ rfl) _ x (hmem c hc)).trans ?_
  rw [periodicExtension_apply]
  refine congrArg (torusField r _ x) (CubicalCell.ext ?_ rfl)
  simp only [cellProj_site, cellTranslate_site, neg_add_cancel_right]
  exact planeProj_planeCylinderHom hSΓ _

/-- **The insertion on the reflected variables of a slab** ([LP1] `prop:fold-any-side`,
L4534–4555: the odd slabs of a fold carry the reflected copy): for a slab reflection `θ` (window
`[o, H]` onto `[o', H']`) and an observable `Ψ` local on `U`, placed in the window `[o, H]`,
`Ψ (c ↦ F_{θ* D}(-s + [c])) = Ψ (c ↦ s_θ(-s + [c]) F_D(θ(-s + [c])))` for all variables `D` of the
mirror window (`slabField_slabMirrorVar`). -/
theorem slabLocalIns_cylinder_mirror
    (θ : LatticeReflection fun i : Fin 3 ↦ planeCylinderHom S (Pi.single i 1)) {a : ℤ}
    (hθ : ∀ x, planeHeight hS (θ.toFun x) = 2 * a - planeHeight hS x) {o H o' H' : ℤ}
    (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a) {U : Set (CubicalCell (Fin 3 → ℤ) (Fin 3) 2)}
    {Ψ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hΨ : ∀ G G' : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ, (∀ c ∈ U, G c = G' c) → Ψ G = Ψ G')
    (s : PlaneCylinder S)
    (hmem : ∀ c ∈ U, cellTranslate (-s) (cellProj (planeCylinderHom S) c) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H 2)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' H') :
    Ψ (fun c ↦ slabField (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
        (slabMirrorVar θ r hθ hoH hHo D)
        (cellTranslate (-s) (cellProj (planeCylinderHom S) c))) =
      Ψ (fun c ↦ (cellSign θ (cellTranslate (-s) (cellProj (planeCylinderHom S) c)) : ℝ) *
        slabField (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r D
          (θ.cellMap (cellTranslate (-s) (cellProj (planeCylinderHom S) c)))) :=
  hΨ _ _ fun c hc ↦ slabField_slabMirrorVar θ r hθ hoH hHo D (hmem c hc)

/-- **The reflected field read on a torus is the pullback of `F̃` by an affine map of `ℤ³`**
([LP1] `prop:fold-any-side`, L4534–4555: the reflected copies of the cell observables are
`e^{t O(g^* F̃)}` for wall reflections `g`): let `g` lift the slab reflection `θ` to `ℤ³`
(`[g v] = θ [v]`, the same linear part). For an observable `Ψ` local on `U` whose placed cells
`-[s̃] + [c]` are carried by `θ` into the window `[o, H]`, the reflected field read at the slab
`[s̃']` is `Ψ ((τ_{s̃'} g τ_{-s̃})^* F̃)` (`cellMap_cellEquiv`, `slabField_readSlab`). -/
theorem cylinder_mirror_readSlab
    (θ : LatticeReflection fun i : Fin 3 ↦ planeCylinderHom S (Pi.single i 1))
    {g : AffineSignedPerm (Fin 3)}
    (hp : ∀ v, planeCylinderHom S (g • v) = θ.toFun (planeCylinderHom S v))
    (hR : g.right = θ.signedPerm) {U : Set (CubicalCell (Fin 3 → ℤ) (Fin 3) 2)}
    {Ψ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hΨ : ∀ G G' : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ, (∀ c ∈ U, G c = G' c) → Ψ G = Ψ G')
    (sc sc' : PlaneCylinder S) (s s' : Fin 3 → ℤ) (hs : sc = planeCylinderHom S s)
    (hs' : sc' = planeCylinderHom S s') {o H : ℤ}
    (hmem : ∀ c ∈ U, θ.cellMap (cellTranslate (-sc) (cellProj (planeCylinderHom S) c)) ∈
        slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H 2)
    (x : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ) ×
      (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℤ)) :
    Ψ (fun c ↦ (cellSign θ (cellTranslate (-sc) (cellProj (planeCylinderHom S) c)) : ℝ) *
        slabField (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
          (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            sc' o H x)
          (θ.cellMap (cellTranslate (-sc) (cellProj (planeCylinderHom S) c)))) =
      Ψ (fieldPull (translation s' * g * translation (-s)) 2
        (periodicExtension (QuotientAddGroup.mk' Γ) 2
          (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1))
            x))) := by
  subst hs hs'
  refine hΨ _ _ fun c hc ↦ ?_
  have e1 : cellTranslate (-planeCylinderHom S s) (cellProj (planeCylinderHom S) c) =
      ⟨planeCylinderHom S (cellEquiv (translation (-s)) 2 c).site,
        (cellEquiv (translation (-s)) 2 c).dirs⟩ := by
    rw [cellEquiv_translation_apply]
    exact CubicalCell.ext (by simp only [cellTranslate_site, cellProj_site, map_add, map_neg]) rfl
  have e2 := cellMap_cellEquiv (planeCylinderHom S) θ hp hR (cellEquiv (translation (-s)) 2 c)
  rw [slabField_readSlab (fun _ ↦ rfl) _ x (hmem c hc), fieldPull_mul, fieldPull_mul,
    fieldPull_translation_apply, fieldPull_apply, fieldPull_translation_apply,
    periodicExtension_apply, e1, ← e2, cellSign, θ.intCast_orientation,
    dirs_eq_of_right_eq (planeCylinderHom S) θ hR, signs_eq_of_right_eq (planeCylinderHom S) θ hR]
  refine congrArg _ (congrArg (torusField r _ x) (CubicalCell.ext ?_ ?_))
  · rw [cellEquiv_translation_apply s']
    simp only [cellProj_site, cellTranslate_site]
    rw [← map_add]
    exact planeProj_planeCylinderHom hSΓ _
  · rw [cellEquiv_translation_apply s']
    rfl

/-- **An array of cell observables read in the slabs of a diagonal fold, with the cylinder
placement** ([LP1] `prop:fold-any-side`, L4462–4480 and L4534–4555; the hypothesis `hYG` of the
one-step folds along `ℓ₋` (`a = 0`) and `ℓ₊` (`a = 1`), the explicit form of
`exists_place_prod_exp_fieldPull_eq_prod_slabLocalIns`): let `O` be a real character expression
and `g κ` affine signed permutations carrying every cell of its exponents into the open cell
`κf κ` of the frame `(diagFrame, A', 4j)` with `A' a = 2` and `κf κ a = L κ`. Then, read on
`ℤ³/Γ`, `∏_κ e^{t O(g_κ^* F̃)} = ∏_l slabLocalIns (∏_{L κ = l} e^{t O(g_κ^* ·)}) (readSlab s_l x)`
for the slabs `s_l = e₀ + l j m` of the one-step chain (windows `[o, H l]`, `o ≤ 1`,
`2j - 1 ≤ H l` on the regular slabs), each insertion placing the cells `c` of `ℤ³` at
`-s_l + [c]` (`slabLocalIns_cylinder_readSlab_self`,
`cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell`, `eq_of_lift_charMonoidHom`). -/
theorem prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder (a : Fin 3) (hm : diagFrame a = m)
    (hmm : m ⬝ᵥ m = 2) (hm0 : m 0 = 1) {A' : Fin 3 → ℤ} (hA : A' a = 2) {W j : ℤ}
    (hW : W = 4 * j) {K : ℕ} (g₀ : PlaneCylinder S) {o : ℤ} (ho : o ≤ 1)
    (H : Fin (2 * K + 2) → ℤ) (hH : ∀ l : Fin (2 * K + 1), 2 * j - 1 ≤ H l.castSucc)
    {ι' : Type*} [Fintype ι'] (L : ι' → Fin (2 * K + 1)) (κf : ι' → Fin 3 → ℤ)
    (hκ : ∀ κ, κf κ a = (L κ : ℕ)) (g : ι' → AffineSignedPerm (Fin 3))
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ κ, ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      cellEquiv (g κ) 2 c ∈ frameCell diagFrame A' W (κf κ) 2) (t : ℝ)
    (x : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ) ×
      (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℤ)) :
    ∏ κ, Real.exp (t * O (fieldPull (g κ) 2 (periodicExtension (QuotientAddGroup.mk' Γ) 2
        (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1))
          x)))) =
      ∏ l : Fin (2 * K + 2), slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
        (o := o) (H := H l)
        (fun c ↦ cellTranslate (-(planeCylinderHom S (Pi.single 0 1) +
          (l : ℕ) • (j • planeCylinderHom S m))) (cellProj (planeCylinderHom S) c))
        (fun G ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ (L κ).castSucc = l),
          Real.exp (t * O (fieldPull (g κ) 2 G)))
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          (oneStepChain (planeCylinderHom S (Pi.single 0 1)) (j • planeCylinderHom S m) g₀ K
            l.castSucc) o (H l) x) := by
  rw [← Finset.prod_fiberwise Finset.univ (fun κ ↦ (L κ).castSucc) fun κ ↦
    Real.exp (t * O (fieldPull (g κ) 2 (periodicExtension (QuotientAddGroup.mk' Γ) 2
      (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1)) x))))]
  refine Finset.prod_congr rfl fun l _ ↦ (slabLocalIns_cylinder_readSlab_self hS hfin hSΓ r
    (U := {c | ∃ κ, (L κ).castSucc = l ∧ ∃ β ∈ cO.coeff.support, ∃ c₀ ∈ β.support,
      c = cellEquiv (g κ) 2 c₀})
    (Ψ := fun G ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ (L κ).castSucc = l),
      Real.exp (t * O (fieldPull (g κ) 2 G))) ?_ _ _ (oneStepChain_castSucc _ _ _ _ l)
    (o := o) (H := H l) ?_ x).symm
  · intro G G' hG
    refine Finset.prod_congr rfl fun κ hκ ↦ congrArg (fun z ↦ Real.exp (t * z)) ?_
    refine eq_of_lift_charMonoidHom hO fun β hβ c₀ hc₀ ↦ ?_
    rw [fieldPull_apply, fieldPull_apply,
      hG _ ⟨κ, (Finset.mem_filter.1 hκ).2, β, hβ, c₀, hc₀, rfl⟩]
  · rintro c ⟨κ, hl, β, hβ, c₀, hc₀, rfl⟩
    subst hl
    exact cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell hS hfin a hm hmm hm0 hA hW
      ((L κ).castSucc : ℕ) ho (hH (L κ)) (by rw [Fin.val_castSucc]; exact hκ κ)
      (hsupp κ β hβ c₀ hc₀)

end Cylinder

end AbelianGauge
