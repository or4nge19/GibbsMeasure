/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabCellPlacement
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusTranslation

/-!
# The cell arrays of the any-side chessboard read in the slabs of a diagonal fold

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4462–4480, L4534–4555): the array `𝔊 = (G_κ)`, `G_κ = e^{t O^{τ_{v(κ)}}}`, is supported in the
open cells `Q_κ`; "the first fold can be applied because the first indices of `𝔊` lie in
`[0, 2k₁ - 2]`", and after each fold the reflected copies are again cell observables
`e^{t O(g^* F̃)}` of wall elements `g`. This file reads such an array in the slabs of a diagonal
one-step fold — the hypothesis `hYG` of the folds along `ℓ₋` and `ℓ₊`:

* `AbelianGauge.frameCell_eq_of_add_mul_eq`: the open cell `κ` of the origins `A` is the open cell
  `κ'` of `A'` when `A + W κ = A' + W κ'`;
* `AbelianGauge.mem_frameCell_translate_of_dotInt`: a cell of the open cell `0` of
  `(diagFrame, A, W)`, translated by `w` with `A + 2 n·w = A' + W κ`, lies in the open cell `κ` of
  `(diagFrame, A', W)`;
* `AbelianGauge.exists_place_prod_exp_fieldPull_eq_prod_slabLocalIns`: for a real character
  expression `O` and affine signed permutations `g κ` carrying its support into the open cells
  `κf κ` of the frame `A'` (`A' a = 2`, width `4j`) with `κf κ a = L κ`, the product
  `∏_κ e^{t O(g_κ^* F̃)}` read on the torus is the product over the slabs `e₀ + l j m` of their
  slab insertions (`exists_place_prod_slabLocalIns_readSlab`,
  `exists_mem_slabWindowCells_cellProj_eq_of_mem_frameCell`, `eq_of_lift_charMonoidHom`);
* `AbelianGauge.dotInt_diagFrame_anySideShift`: the heights of `v(κ) + e₀ + e₂`,
  `v(κ) = ∑_μ κ_μ diagFrameStep H μ`, are `2H κ_a + 1`;
* `AbelianGauge.exists_place_prod_exp_translateField_anySide_eq_prod_slabLocalIns`: THE HYPOTHESIS
  `hYG` OF THE FIRST FOLD for the array of `hchess` after the translation by `e₀ + e₂`: the cells
  `e^{t O(τ_{v(κ) + e₀ + e₂} F̃)}`, `κ ∈ 𝒦^reg`, read in the slabs `e₀ + l (h/2) m₋` of `C(n)`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField Matrix

namespace AbelianGauge

section Frame

/-- **Open cells under a change of origin**: `frameCell n A W κ = frameCell n A' W κ'` whenever
`A a + W κ a = A' a + W κ' a` for every frame direction. -/
theorem frameCell_eq_of_add_mul_eq {ι α : Type*} [Fintype ι] {n : α → ι → ℤ} {A A' : α → ℤ}
    {W : ℤ} {κ κ' : α → ℤ} (h : ∀ a, A a + W * κ a = A' a + W * κ' a) (k : ℕ) :
    frameCell n A W κ k = frameCell n A' W κ' k := by
  simp only [frameCell]
  congr 1 <;> funext a <;> linear_combination h a

/-- **A translated cell of the base cell is a cell of the shifted frame**: if
`A a + 2 n_a·w = A' a + W κ a` in the diagonal frame, the translate by `w` of a cell of the open
cell `0` of `(diagFrame, A, W)` lies in the open cell `κ` of `(diagFrame, A', W)`
(`mapsTo_cellEquiv_translation_frameCell`). -/
theorem mem_frameCell_translate_of_dotInt {A A' κ w : Fin 3 → ℤ} {W : ℤ}
    (hw : ∀ a, A a + 2 * dotInt (diagFrame a) w = A' a + W * κ a) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k} (hc : c ∈ frameCell diagFrame A W 0 k) :
    (⟨c.site + w, c.dirs⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) k) ∈
      frameCell diagFrame A' W κ k := by
  have h := mapsTo_cellEquiv_translation_frameCell (n := diagFrame) (A := A)
    (A' := fun a ↦ A a + 2 * dotInt (diagFrame a) w) (W := W) (v := w) (fun _ ↦ rfl) 0 k hc
  rw [cellEquiv_translation_apply, frameCell_eq_of_add_mul_eq (A' := A') (κ' := κ)
    (fun a ↦ by simp only [Pi.zero_apply, mul_zero, add_zero]; exact hw a)] at h
  exact h

end Frame

section Array

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℤ} (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

/-- **An array of cell observables read in the slabs of a diagonal fold** ([LP1]
`prop:fold-any-side`, L4462–4480 and L4534–4555; the hypothesis `hYG` of the one-step folds along
`ℓ₋` (`a = 0`) and `ℓ₊` (`a = 1`)): let `O` be a real character expression and `g κ` affine signed
permutations carrying every cell of its exponents into the open cell `κf κ` of the frame
`(diagFrame, A', 4j)` with `A' a = 2` (the walls `1 + hℤ`, `h = 2j`) and `κf κ a = L κ`. Then for
the slabs `e₀ + l j m` of the one-step chain (windows `[o, H l]`, `o ≤ 1`, `2j - 1 ≤ H l` on the
regular slabs) there are placements with
`∏_κ e^{t O(g_κ^* F̃)} = ∏_l slabLocalIns (∏_{L κ = l} e^{t O(g_κ^* ·~)}) (readSlab (e₀ + l j m) x)`
for all torus variables `x` (`F` their field strength on `ℤ³/Γ`). -/
theorem exists_place_prod_exp_fieldPull_eq_prod_slabLocalIns (hSΓ : S ≤ Γ) (a : Fin 3)
    (hm : diagFrame a = m) (hmm : m ⬝ᵥ m = 2) (hm0 : m 0 = 1) {A' : Fin 3 → ℤ} (hA : A' a = 2)
    {W j : ℤ} (hW : W = 4 * j) {K : ℕ} (g₀ : PlaneCylinder S) {o : ℤ} (ho : o ≤ 1)
    (H : Fin (2 * K + 2) → ℤ) (hH : ∀ l : Fin (2 * K + 1), 2 * j - 1 ≤ H l.castSucc)
    {ι' : Type*} [Fintype ι'] (L : ι' → Fin (2 * K + 1)) (κf : ι' → Fin 3 → ℤ)
    (hκ : ∀ κ, κf κ a = (L κ : ℕ)) (g : ι' → AffineSignedPerm (Fin 3))
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ κ, ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      cellEquiv (g κ) 2 c ∈ frameCell diagFrame A' W (κf κ) 2) (r t : ℝ) :
    ∃ place : Fin (2 * K + 2) → CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 2 →
        CubicalCell (PlaneCylinder S) (Fin 3) 2,
      ∀ x : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ) ×
          (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℤ),
        ∏ κ, Real.exp (t * O (fieldPull (g κ) 2 (periodicExtension (QuotientAddGroup.mk' Γ) 2
            (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1))
              x)))) =
          ∏ l, slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (o := o)
            (H := H l) (place l)
            (fun F ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ (L κ).castSucc = l),
              Real.exp (t * O (fieldPull (g κ) 2 (periodicExtension (QuotientAddGroup.mk' Γ) 2 F))))
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (oneStepChain (planeCylinderHom S (Pi.single 0 1)) (j • planeCylinderHom S m) g₀ K
                l.castSucc) o (H l) x) := by
  refine exists_place_prod_slabLocalIns_readSlab (fun i ↦ planeCylinderHom S (Pi.single i 1))
    hfin 0 r (π := planeProj hSΓ) (fun _ ↦ rfl)
    (fun l ↦ oneStepChain (planeCylinderHom S (Pi.single 0 1)) (j • planeCylinderHom S m) g₀ K
      l.castSucc) (fun _ ↦ o) H (fun κ ↦ (L κ).castSucc)
    (U := fun κ ↦ {σ | ∃ β ∈ cO.coeff.support, ∃ c ∈ β.support,
      σ = cellProj (QuotientAddGroup.mk' Γ) (cellEquiv (g κ) 2 c)})
    (Φ := fun κ F ↦ Real.exp (t * O (fieldPull (g κ) 2
      (periodicExtension (QuotientAddGroup.mk' Γ) 2 F)))) ?_ ?_
  · intro κ F F' hF
    have hO' : O (fieldPull (g κ) 2 (periodicExtension (QuotientAddGroup.mk' Γ) 2 F)) =
        O (fieldPull (g κ) 2 (periodicExtension (QuotientAddGroup.mk' Γ) 2 F')) :=
      eq_of_lift_charMonoidHom hO fun β hβ c hc ↦ by
        have e : periodicExtension (QuotientAddGroup.mk' Γ) 2 F (cellEquiv (g κ) 2 c) =
            periodicExtension (QuotientAddGroup.mk' Γ) 2 F' (cellEquiv (g κ) 2 c) :=
          hF _ ⟨β, hβ, c, hc, rfl⟩
        rw [fieldPull_apply, fieldPull_apply, e]
    exact congrArg (fun z ↦ Real.exp (t * z)) hO'
  · rintro κ σ ⟨β, hβ, c, hc, rfl⟩
    simp only [oneStepChain_castSucc, Fin.val_castSucc]
    exact exists_mem_slabWindowCells_cellProj_eq_of_mem_frameCell hS hfin hSΓ a hm hmm hm0 hA hW
      (L κ) ho (hH (L κ)) (hκ κ) (hsupp κ β hβ c hc)

end Array

section AnySide

/-- **The heights of the translates of the array of `hchess`**: for `w = ∑_μ κ_μ diagFrameStep H μ
+ e₀ + e₂`, `n_a·w = 2H κ_a + 1` in the diagonal frame. -/
theorem dotInt_diagFrame_anySideShift (H : ℕ) (κ : Fin 3 → ℤ) (a : Fin 3) :
    dotInt (diagFrame a) (∑ μ, κ μ • diagFrameStep H μ + (Pi.single 0 1 + Pi.single 2 1)) =
      2 * H * κ a + 1 := by
  fin_cases a <;>
    simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two, Fin.sum_univ_three,
      diagFrameStep] <;> ring

/-- **The hypothesis `hYG` of the first fold for the array of `hchess`** ([LP1]
`prop:fold-any-side`, L4462–4480 and L4534–4536: "the first fold can be applied because the first
indices of `𝔊` lie in `[0, 2k₁ - 2]`"): let `O` be a real character expression whose exponents
lie in the base cell `frameCell diagFrame (0, 0, -1) (2h) 0` (`h` even), and translate the array
by `e₀ + e₂`, `w_κ = v(κ) + e₀ + e₂`, `v(κ) = ∑_μ κ_μ diagFrameStep (h/2) μ`,
`κ ∈ 𝒦^reg = ∏_μ [0, 2 (k, 2k + 1, k)_μ]`. Then the cells `e^{t O(τ_{w_κ}* F̃)}` read on a torus
`ℤ³/Γ` are the slab insertions of the layers `κ₀ = l` in the slabs `e₀ + l (h/2) m₋` of the
one-step chain along `ℓ₋` (windows `[o, H l]`, `o ≤ 1`, `h - 1 ≤ H l` on the regular slabs)
(`exists_place_prod_exp_fieldPull_eq_prod_slabLocalIns` at `a = 0`, the frame `(2, 2, 1)`;
`mem_frameCell_translate_of_dotInt`, `dotInt_diagFrame_anySideShift`). -/
theorem exists_place_prod_exp_translation_anySide_eq_prod_slabLocalIns
    {Γ S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
    (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (hSΓ : S ≤ Γ) {h k : ℕ} (hh : Even h)
    (g₀ : PlaneCylinder S) {o : ℤ} (ho : o ≤ 1) (H : Fin (2 * k + 2) → ℤ)
    (hH : ∀ l : Fin (2 * k + 1), (h : ℤ) - 1 ≤ H l.castSucc)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (r t : ℝ) :
    ∃ place : Fin (2 * k + 2) → CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 2 →
        CubicalCell (PlaneCylinder S) (Fin 3) 2,
      ∀ x : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ) ×
          (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℤ),
        ∏ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
          Real.exp (t * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
            (Pi.single 0 1 + Pi.single 2 1))) 2 (periodicExtension (QuotientAddGroup.mk' Γ) 2
              (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1))
                x)))) =
          ∏ l, slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (o := o)
            (H := H l) (place l)
            (fun F ↦ ∏ κ ∈ Finset.univ.filter (fun κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] :
                Fin 3 → ℕ) μ + 1)) ↦ (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)).castSucc = l),
              Real.exp (t * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) •
                diagFrameStep (h / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                  (periodicExtension (QuotientAddGroup.mk' Γ) 2 F))))
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (oneStepChain (planeCylinderHom S (Pi.single 0 1))
                (((h / 2 : ℕ) : ℤ) • planeCylinderHom S diagMinusNormal) g₀ k l.castSucc) o
              (H l) x) := by
  have h2 : 2 * ((h / 2 : ℕ) : ℤ) = h := by exact_mod_cast Nat.two_mul_div_two_of_even hh
  refine exists_place_prod_exp_fieldPull_eq_prod_slabLocalIns hS hfin hSΓ 0
    (by funext i; fin_cases i <;> rfl) diagMinusNormal_dotProduct_self rfl (A' := ![2, 2, 1])
    rfl (W := 2 * (h : ℤ)) (j := ((h / 2 : ℕ) : ℤ)) (by rw [← h2]; ring) g₀ ho H
    (fun l ↦ by have := hH l; rw [← h2] at this; linarith)
    (ι' := ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1))
    (fun κ ↦ (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1))) (fun κ μ ↦ ((κ μ : ℕ) : ℤ)) (fun _ ↦ rfl)
    (fun κ ↦ translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
      (Pi.single 0 1 + Pi.single 2 1))) hO
    (fun κ β hβ c hc ↦ ?_) r t
  rw [cellEquiv_translation_apply]
  refine mem_frameCell_translate_of_dotInt (A := ![0, 0, -1]) (fun a ↦ ?_) (hsupp β hβ c hc)
  rw [dotInt_diagFrame_anySideShift, ← h2]
  fin_cases a <;> simp <;> ring

/-- **The hypothesis `hYG` of the first fold for the array of `hchess`, at the printed scale and
an odd side** (`h = 18`, `k = 1`, `m = 72`, `C(73)`: three regular slabs of height `18` along `ℓ₋`
from `e₀`, windows `[0, 18]`, the exceptional slab of height `19`): the instance of
`exists_place_prod_exp_translation_anySide_eq_prod_slabLocalIns` for every real character
expression supported in the base cell. -/
theorem exists_place_prod_exp_translation_anySide_seventyThree_eq_prod_slabLocalIns
    {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ cubicTorus ((73 : ℕ) : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    (g₀ : PlaneCylinder S) {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 0 2) (r t : ℝ) :
    ∃ place : Fin (2 * 1 + 2) → CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ)) (Fin 3) 2 →
        CubicalCell (PlaneCylinder S) (Fin 3) 2,
      ∀ x : (CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ)) (Fin 3) 1 → ℝ) ×
          (CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ)) (Fin 3) (1 + 1) → ℤ),
        ∏ κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)),
          Real.exp (t * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) •
            diagFrameStep (18 / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
              (periodicExtension (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ))) 2
                (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
                  (planeCylinderHom S)) (Pi.single i 1)) x)))) =
          ∏ l, slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (o := 0)
            (H := (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) l) (place l)
            (fun F ↦ ∏ κ ∈ Finset.univ.filter (fun κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] :
                Fin 3 → ℕ) μ + 1)) ↦ (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * 1 + 1)).castSucc = l),
              Real.exp (t * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) •
                diagFrameStep (18 / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                  (periodicExtension (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ))) 2 F))))
            (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (oneStepChain (planeCylinderHom S (Pi.single 0 1))
                (((18 / 2 : ℕ) : ℤ) • planeCylinderHom S diagMinusNormal) g₀ 1 l.castSucc) 0
              ((fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) l) x) :=
  exists_place_prod_exp_translation_anySide_eq_prod_slabLocalIns hS hfin (le_of_isSection hSec)
    (h := 18) (k := 1) ⟨9, rfl⟩ g₀ (o := 0) (by norm_num)
    (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18)
    (fun l ↦ by
      have := l.isLt
      rw [Fin.val_castSucc, ite_eq_right (show (l : ℕ) ≠ 3 by omega)]
      norm_num) hO hsupp r t

end AnySide

end AbelianGauge
