/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusTranslation

/-!
# The folded array under the translations of the lattice

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4556–4564): "Translation by `v(j)` permutes the cell walls, conjugates their reflected maps,
and preserves `D_m`. Thus it translates the full array of `e^{tO}` into that of `G_j`, and
translation invariance of the finite functional gives `Z_{D_m}[Fold G_j] = Z_{D_m}[e^{tO^fold}]`".
The carrier's three one-step folds reflect in the walls of the frame with doubled origins
`(2, 2, 1)`; the comparison `hchess` is stated with the frame `(0, 0, -1)`. A translation `τ_v`
moves the walls of the one onto those of the other when `A' ≡ A + 2 n·v` modulo the doubled width
(here `v = v(j) + e₀ + e₂`), and this file proves that the folded arrays, and then their partition
functions, agree:

* `AffineSignedPerm.wallGroup_add_mul`: moving the doubled origins by multiples of the doubled
  width does not change the wall group;
* `CubicalCochain.torusFold_torusPull_translation`: the folded array of `(n, A, W)` read on the
  translated torus field `τ_v* u` is the folded array of `(n, A', W)` of `O ∘ τ_v*` read on `u`,
  whenever `A' a ≡ A a + 2 n_a·v` modulo `W` (`torusConj`, `bijective_torusConj` of the array tilt
  and the wall-group inclusion);
* `CubicalCochain.measurable_torusFold`: the folded array of a measurable observable is measurable;
* `AbelianGauge.torusPull_translation_diagTorus`: on `D(a, b, c)` the torus pullback by `τ_v` is the
  pullback along `x ↦ x + v`;
* `AbelianGauge.integral_photonFermionWeight_diagTorus_exp_torusFold_translateField`: THE STEP OF
  L4556–4564: `Z_{D(a,b,c)}[e^{t (O ∘ τ_v)^fold_{A'}}] = Z_{D(a,b,c)}[e^{t O^fold_A}]`
  (`integral_photonFermionWeight_diagTorus_mul_comp_translate`);
* witness: `D_m = D(36, 72, 72)` at the printed scale `h = 18`, the frames `(2, 2, 1)` and
  `(0, 0, -1)` of width `18`, `v = v(1, 2, 1) + e₀ + e₂ = (28, 9, 19)`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AffineSignedPerm

section Shift

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}

/-- **The wall group depends on the doubled origins modulo the doubled width**:
`wallGroup n (A + W c) W = wallGroup n A W` (the translation indices change by `∓ (1 - ε) c`, which
is even). -/
theorem wallGroup_add_mul (c : α → ℤ) :
    wallGroup n (fun a ↦ A a + W * c a) W = wallGroup n A W := by
  have hev : ∀ ε : ℤˣ, Even (1 - (ε : ℤ)) := fun ε ↦ by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  ext g
  constructor
  · rintro ⟨ε, lam, h⟩
    refine ⟨ε, fun a ↦ lam a + (1 - ε a) * c a, h.isFrameIsometry, fun a ↦ ?_,
      fun a ↦ (h.even a).add ((hev (ε a)).mul_right _)⟩
    linear_combination h.height a
  · rintro ⟨ε, lam, h⟩
    refine ⟨ε, fun a ↦ lam a - (1 - ε a) * c a, h.isFrameIsometry, fun a ↦ ?_,
      fun a ↦ (h.even a).sub ((hev (ε a)).mul_right _)⟩
    linear_combination h.height a

end Shift

end AffineSignedPerm

namespace CubicalCochain

section Fold

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {W : ℤ} {p : α → ℤ}

/-- **The folded array of a translated torus field** ([LP1] `prop:fold-any-side`, L4556–4564,
"translation by `v(j)` permutes the cell walls, conjugates their reflected maps"): if
`A' a ≡ A a + 2 n_a·v` modulo `W` for every frame direction `a`, then
`O^fold_{(n,A,W)}(τ_v* u) = (O ∘ τ_v*)^fold_{(n,A',W)}(u)` (conjugation by `τ_v`,
`torusConj`/`bijective_torusConj`, then the inclusion of equal wall groups,
`wallGroup_add_mul`; `torusAct_torusPull_translation`, `periodicExtension_torusPull`). -/
theorem torusFold_torusPull_translation {A A' : α → ℤ} {v : ι → ℤ}
    (hA : ∀ a, ∃ e : ℤ, A' a = A a + 2 * dotInt (n a) v + W * e)
    [Fintype (torusWallGroup n A W p)] [Fintype (torusWallGroup n A' W p)] (k : ℕ)
    (O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    torusFold A W k O (torusPull (frameLattice n p) (translation v)
        (translation_right_smul_mem _ v) k u) =
      torusFold A' W k (fun F ↦ O (fieldPull (translation v) k F)) u := by
  choose e he using hA
  have hW : wallGroup n (fun a ↦ A a + 2 * dotInt (n a) v) W = wallGroup n A' W := by
    rw [show A' = fun a ↦ (A a + 2 * dotInt (n a) v) + W * e a from funext he]
    exact (wallGroup_add_mul (n := n) (W := W) (A := fun a ↦ A a + 2 * dotInt (n a) v) e).symm
  let i₁ : torusWallGroup n (fun a ↦ A a + 2 * dotInt (n a) v) W p →* torusWallGroup n A' W p :=
    QuotientGroup.map _ _ (Subgroup.inclusion hW.le) fun _ ht ↦ ht
  let i₂ : torusWallGroup n A' W p →* torusWallGroup n (fun a ↦ A a + 2 * dotInt (n a) v) W p :=
    QuotientGroup.map _ _ (Subgroup.inclusion hW.ge) fun _ ht ↦ ht
  have hi : Function.Bijective i₁ := Function.bijective_iff_has_inverse.2
    ⟨i₂, fun q ↦ by induction q using QuotientGroup.induction_on with | H g => rfl,
      fun q ↦ by induction q using QuotientGroup.induction_on with | H g => rfl⟩
  have hi₁ : ∀ q (u' : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ),
      torusAct k (i₁ q) u' = torusAct k q u' := fun q u' ↦ by
    induction q using QuotientGroup.induction_on with | H g => rfl
  unfold torusFold
  refine Fintype.sum_bijective
    (fun q ↦ i₁ (torusConj (A' := fun a ↦ A a + 2 * dotInt (n a) v) (W := W) (fun _ ↦ rfl) p q))
    (hi.comp (bijective_torusConj (A' := fun a ↦ A a + 2 * dotInt (n a) v) (W := W)
      (fun _ ↦ rfl) p)) _ _ fun q ↦ ?_
  rw [torusAct_torusPull_translation (A' := fun a ↦ A a + 2 * dotInt (n a) v) (fun _ ↦ rfl),
    periodicExtension_torusPull, hi₁]

variable {A : α → ℤ} [Fintype (torusWallGroup n A W p)]

/-- **The folded array of a measurable observable is measurable.** -/
theorem measurable_torusFold (k : ℕ) {O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ}
    (hO : Measurable O) : Measurable (torusFold (n := n) (p := p) A W k O) :=
  Finset.measurable_sum _ fun q _ ↦
    hO.comp ((measurable_periodicExtension _ k).comp (measurable_torusAct k q))

end Fold

end CubicalCochain

namespace AbelianGauge

open Matrix (pauli)

section Translate

variable {a b c : ℕ}

/-- **On `D(a, b, c)` the torus pullback by a translation is the pullback along `x ↦ x + v`**
(`periodicExtension_torusPull`, `fieldPull_translation_eq_translateField`,
`translateField_periodicExtension_diagTorus`). -/
theorem torusPull_translation_diagTorus (v : Fin 3 → ℤ)
    (F : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℝ) :
    torusPull (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (translation v)
        (translation_right_smul_mem _ v) 2 F =
      pullback (fun x ↦ x + QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) v)
        (Equiv.refl (Fin 3)) (fun _ ↦ 1) (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ)) (Pi.single μ 1)) (1 + 1) F := by
  refine periodicExtension_injective QuotientAddGroup.mk_surjective 2 ?_
  rw [periodicExtension_torusPull, fieldPull_translation_eq_translateField]
  exact translateField_periodicExtension_diagTorus v F

variable [NeZero a] [NeZero b] [NeZero c]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))] {r : ℝ}

/-- **The full fold of a translated observable has the partition function of the full fold**
([LP1] `prop:fold-any-side`, L4556–4564: `Z_{D_m}[Fold G_j] = Z_{D_m}[e^{t O^fold}]`): on
`D(a, b, c)`, if `A' i ≡ A i + 2 n_i·v` modulo `W` in the diagonal frame, then
`Z_{D(a,b,c)}[e^{t (O ∘ τ_v)^fold_{A'}}] = Z_{D(a,b,c)}[e^{t O^fold_A}]` for every measurable `O`,
every `t` and all `w`, `ρ`, `M` (`torusFold_torusPull_translation`,
`torusPull_translation_diagTorus`, `integral_photonFermionWeight_diagTorus_mul_comp_translate`). -/
theorem integral_photonFermionWeight_diagTorus_exp_torusFold_translateField (hr : 0 < r)
    (w : Fin 4 → ℝ) (ρ M : ℝ) {A A' : Fin 3 → ℤ} {W : ℤ} (v : Fin 3 → ℤ)
    (hA : ∀ i, ∃ e : ℤ, A' i = A i + 2 * dotInt (diagFrame i) v + W * e)
    [Fintype (torusWallGroup diagFrame A W ![2 * (a : ℤ), 2 * (b : ℤ), (c : ℤ)])]
    [Fintype (torusWallGroup diagFrame A' W ![2 * (a : ℤ), 2 * (b : ℤ), (c : ℤ)])]
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hO : Measurable O) (t : ℝ) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c 1 1 1) ω *
        Real.exp (t * torusFold A' W 2 (fun F ↦ O (translateField v 2 F))
          (fieldStrength _ r 1 ω)) =
      ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c 1 1 1) ω *
        Real.exp (t * torusFold A W 2 O (fieldStrength _ r 1 ω)) := by
  have key : ∀ F : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) →
      ℝ, torusFold A' W 2 (fun G ↦ O (translateField v 2 G)) F =
        torusFold A W 2 O (pullback (fun x ↦ x + QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          (c : ℤ)) v) (Equiv.refl (Fin 3)) (fun _ ↦ 1) (fun μ ↦ QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Pi.single μ 1)) (1 + 1) F) := fun F ↦ by
    have h1 := torusFold_torusPull_translation (n := diagFrame)
      (p := ![2 * (a : ℤ), 2 * (b : ℤ), (c : ℤ)]) hA 2 O F
    simp only [fieldPull_translation_eq_translateField] at h1
    rw [← torusPull_translation_diagTorus]
    exact h1.symm
  refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans
    (integral_photonFermionWeight_diagTorus_mul_comp_translate hr w ρ M v
      (G := fun F ↦ Real.exp (t * torusFold A W 2 O F))
      (Real.measurable_exp.comp (measurable_const.mul (measurable_torusFold 2 hO))))
  exact congrArg (HMul.hMul _) (congrArg (fun z ↦ Real.exp (t * z)) (key _))

end Translate

/-! ### The witness at the printed scale -/

section Witness

/-- **The step of L4556–4564 at the printed scale** (`m = 72`, `h = 18`, `D_m = D(36, 72, 72)`):
the full fold over the walls `(2, 2, 1)` of width `18` of the observable translated by
`v = v(1, 2, 1) + e₀ + e₂ = (28, 9, 19)` (heights `(19, 37, 19) ≡ (1, 1, 1)` modulo `18`) has the
partition function of the full fold over the walls `(0, 0, -1)` of `hchess`. -/
theorem integral_photonFermionWeight_diagTorus_seventyTwo_exp_torusFold_translateField
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] 36
      ![2 * ((36 : ℕ) : ℤ), 2 * ((72 : ℕ) : ℤ), ((72 : ℕ) : ℤ)])]
    [Fintype (torusWallGroup diagFrame ![2, 2, 1] 36
      ![2 * ((36 : ℕ) : ℤ), 2 * ((72 : ℕ) : ℤ), ((72 : ℕ) : ℤ)])]
    {r : ℝ} (hr : 0 < r) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hO : Measurable O) (t : ℝ) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
        ((72 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) pauli w ρ M
          (diagTorusBackground 36 72 72 1 1 1) ω *
        Real.exp (t * torusFold ![2, 2, 1] 36 2 (fun F ↦ O (translateField ![28, 9, 19] 2 F))
          (fieldStrength _ r 1 ω)) =
      ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
        ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
          (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) pauli
          w ρ M (diagTorusBackground 36 72 72 1 1 1) ω *
        Real.exp (t * torusFold ![0, 0, -1] 36 2 O (fieldStrength _ r 1 ω)) := by
  refine integral_photonFermionWeight_diagTorus_exp_torusFold_translateField (a := 36) (b := 72)
    (c := 72) hr w ρ M ![28, 9, 19] (fun i ↦ ?_) hO t
  fin_cases i
  · exact ⟨-1, by norm_num [dotInt, Fin.sum_univ_three, diagFrame, diagonalNormal]⟩
  · exact ⟨-2, by norm_num [dotInt, Fin.sum_univ_three, diagFrame, antidiagonalNormal]⟩
  · exact ⟨-1, by norm_num [dotInt, Fin.sum_univ_three, diagFrame]⟩

end Witness

end AbelianGauge
