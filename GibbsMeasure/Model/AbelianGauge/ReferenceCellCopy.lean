/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceCellResponse
public import GibbsMeasure.Model.AbelianGauge.HalfCellTorus
public import GibbsMeasure.Specification.RandomField.CochainSymmetry
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.IsometryTsum

/-!
# The cell copies of the placed probe are the wall copies of its observable

On the cubic torus `(ℤ/(Kp))³` with `2K` cells of width `p/2` per direction, the copy in the cell
`κ` of a base-cell observable (`halfCellCopy`, the pullback of the field along the wall map
`halfWall p K κ`, read on the covering lattice) of a function of the probe observable
`X̃₀(G) = ∑_σ (f^η)_{[η]}(σ) G(σ)` is the same function of the probe observable `X_κ` of the
cell `κ` (`halfCellCopy_probeObservable`, [VT] L482–498, “the reflection … fixes the coefficients
of these real Wick polynomials”; L539–548):

`halfCellCopy p K κ (W ∘ X̃₀) F = W (⟨d â_κ, F⟩)`.

The wall map lifts to the covering lattice `ℤ³` (`halfWallCover`, a composite of one translation or
reflection per coordinate, `halfWallLayer`) with the same directions and signs; the plaquette
sample of the copy is the pullback of the plaquette sample of the placed probe along each layer
(`pullback_halfWallLayer_plaquetteSample`, from `plaquetteSample_translateForm` and
`plaquetteSample_reflectForm`), the periodic extension intertwines the two pullbacks
(`RandomField.pullback_periodicExtension`), and a lattice isometry preserves the pairing
(`LatticeIsometry.tsum_pullback_mul_pullback`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §2.2, L482–548.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Finset

namespace AbelianGauge

open RandomField

/-! ### The wall layers on the covering lattice -/

/-- **The wall layer of the cell index `J` in the direction `μ`** on `ℤ³`: `x_μ ↦ x_μ + (J/2) p`
for even `J`, `x_μ ↦ (J/2 + 1) p - x_μ` for odd `J`. -/
def halfWallLayer (p : ℕ) (μ : Fin 3) (J : ℕ) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  Function.update x μ
    (if Even J then x μ + ((J / 2 * p : ℕ) : ℤ) else ((J / 2 + 1) * p : ℕ) - x μ)

/-- The signs of the wall layer: `-1` in the direction `μ` for odd `J`. -/
def halfWallLayerSign (μ : Fin 3) (J : ℕ) (i : Fin 3) : ℤˣ :=
  if i = μ ∧ ¬Even J then -1 else 1

theorem isCubical_halfWallLayer (p : ℕ) (μ : Fin 3) (J : ℕ) :
    IsCubical (halfWallLayer p μ J) (Equiv.refl _) (halfWallLayerSign μ J) := by
  intro x i
  funext j
  simp only [halfWallLayer, halfWallLayerSign, Function.update_apply, Pi.add_apply,
    Equiv.refl_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne j μ with rfl | hj
  · rcases eq_or_ne i j with rfl | hi
    · by_cases hJ : Even J <;> simp [hJ] <;> ring
    · simp [hi, hi.symm]
  · rcases eq_or_ne i j with rfl | hi
    · simp [hj]
    · simp [hj, hi.symm]

/-- **One wall layer moves the plaquette sample of the probe test by a pullback.** -/
theorem pullback_halfWallLayer_plaquetteSample (p : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (μ : Fin 3)
    (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    pullback (halfWallLayer p μ (c μ)) (Equiv.refl _) (halfWallLayerSign μ (c μ))
        (unitStep (Fin 3)) 2 (plaquetteSample η (probeTest η (wallLayer p (η / 2) c μ γ))) =
      plaquetteSample η (probeTest η γ) := by
  by_cases hJ : Even (c μ)
  · have hs : halfWallLayerSign μ (c μ) = fun _ ↦ 1 := by
      funext i; simp [halfWallLayerSign, hJ]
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
    rw [hs]
    funext σ
    rw [pullback_refl_one_apply, wallLayer, ite_eq_left hJ, ht, probeTest_translateForm,
      plaquetteSample_translateForm]
    congr 2
    funext i
    by_cases hi : i = μ
    · subst hi; simp [halfWallLayer, hJ]
    · simp [halfWallLayer, hi]
  · set a : ℤ := (((c μ / 2 + 1) * p : ℕ) : ℤ)
    have hφ : halfWallLayer p μ (c μ) = (LatticeReflection.coordinatePlane μ a).toFun := by
      funext x
      rw [LatticeReflection.coordinatePlane_apply, halfWallLayer, ite_eq_right hJ]
    have hs : halfWallLayerSign μ (c μ) = (LatticeReflection.coordinatePlane μ a).sign := by
      funext i
      simp [halfWallLayerSign, hJ, LatticeReflection.coordinatePlane]
    have hr : η / 2 * (((c μ + 1) * p : ℕ) : ℤ) = η * a := by
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 hJ
      simp only [a, hj, show (2 * j + 1) / 2 = j by omega]
      push_cast
      ring
    rw [hφ, hs, show (Equiv.refl (Fin 3)) = (LatticeReflection.coordinatePlane μ a).dirs from rfl,
      wallLayer, ite_eq_right hJ, hr, probeTest_reflectForm, plaquetteSample_reflectForm,
      LatticeReflection.pullback_pullback]

/-- **The covering lift of the wall map of the cell `κ`**: the composite of the wall layers of
the three directions. -/
def halfWallCoverFun (p : ℕ) (κ : Fin 3 → ℕ) : (Fin 3 → ℤ) → Fin 3 → ℤ :=
  halfWallLayer p 2 (κ 2) ∘ halfWallLayer p 1 (κ 1) ∘ halfWallLayer p 0 (κ 0)

/-- The signs of the covering lift: `-1` exactly in the directions of odd index. -/
def halfWallCoverSign (κ : Fin 3 → ℕ) (i : Fin 3) : ℤˣ := if Even (κ i) then 1 else -1

theorem halfWallCoverFun_apply (p : ℕ) (κ : Fin 3 → ℕ) (x : Fin 3 → ℤ) (μ : Fin 3) :
    halfWallCoverFun p κ x μ =
      if Even (κ μ) then x μ + ((κ μ / 2 * p : ℕ) : ℤ) else ((κ μ / 2 + 1) * p : ℕ) - x μ := by
  fin_cases μ <;> simp [halfWallCoverFun, halfWallLayer]

/-- **The plaquette sample of the copy in the cell `κ` pulls back to that of the placed probe.** -/
theorem pullback_halfWallCover_plaquetteSample (p : ℕ) (η : ℝ) (κ : Fin 3 → ℕ)
    (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    pullback (halfWallCoverFun p κ) (Equiv.refl _) (halfWallCoverSign κ) (unitStep (Fin 3)) 2
        (plaquetteSample η (probeTest η (wallForm p (η / 2) κ γ))) =
      plaquetteSample η (probeTest η γ) := by
  have h0 := pullback_halfWallLayer_plaquetteSample p η κ 0 γ
  have h1 := pullback_halfWallLayer_plaquetteSample p η κ 1 (wallLayer p (η / 2) κ 0 γ)
  have h2 := pullback_halfWallLayer_plaquetteSample p η κ 2
    (wallLayer p (η / 2) κ 1 (wallLayer p (η / 2) κ 0 γ))
  have c1 := isCubical_halfWallLayer p 1 (κ 1)
  have c2 := isCubical_halfWallLayer p 2 (κ 2)
  have key : ∀ u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ,
      pullback (halfWallCoverFun p κ) (Equiv.refl _) (halfWallCoverSign κ) (unitStep (Fin 3)) 2 u =
        pullback (halfWallLayer p 0 (κ 0)) (Equiv.refl _) (halfWallLayerSign 0 (κ 0))
          (unitStep (Fin 3)) 2 (pullback (halfWallLayer p 1 (κ 1)) (Equiv.refl _)
            (halfWallLayerSign 1 (κ 1)) (unitStep (Fin 3)) 2
              (pullback (halfWallLayer p 2 (κ 2)) (Equiv.refl _) (halfWallLayerSign 2 (κ 2))
                (unitStep (Fin 3)) 2 u)) := by
    intro u
    rw [CubicalCochain.pullback_pullback (e' := unitStep (Fin 3)) (e'' := unitStep (Fin 3)) c2,
      CubicalCochain.pullback_pullback (e' := unitStep (Fin 3)) (e'' := unitStep (Fin 3))
        (c1.comp c2)]
    congr 2
    all_goals first
      | rfl
      | exact Equiv.ext fun _ ↦ rfl
      | (funext i; fin_cases i <;> simp [halfWallCoverSign, halfWallLayerSign] <;>
          split_ifs <;> simp_all [← Nat.not_even_iff_odd])
  rw [key, wallForm, h2, h1, h0]

/-- **The covering lift of the wall map of the cell `κ`** as a lattice isometry of `ℤ³`. -/
def halfWallCover (p : ℕ) (κ : Fin 3 → ℕ) :
    LatticeIsometry (unitStep (Fin 3)) (unitStep (Fin 3)) where
  toFun := halfWallCoverFun p κ
  invFun x μ :=
    if Even (κ μ) then x μ - ((κ μ / 2 * p : ℕ) : ℤ) else ((κ μ / 2 + 1) * p : ℕ) - x μ
  left_inv x := funext fun μ ↦ by
    simp only [halfWallCoverFun_apply]
    split_ifs <;> ring
  right_inv x := funext fun μ ↦ by
    simp only [halfWallCoverFun_apply]
    split_ifs <;> ring
  dirs := Equiv.refl _
  sign := halfWallCoverSign κ
  map_add_step x i := by
    funext μ
    simp only [Pi.add_apply, halfWallCoverFun_apply, unitStep, Pi.single_apply, Equiv.refl_apply,
      Pi.smul_apply, smul_eq_mul, halfWallCoverSign]
    by_cases hμ : μ = i
    · subst hμ
      split_ifs <;> simp <;> ring
    · simp [hμ]

/-! ### The copies of the probe observable -/

variable (p K' : ℕ)

/-- The covering lift intertwines the torus projection with the wall map of the cell `κ`. -/
theorem cubicProjHom_halfWallCoverFun (κ : ∀ _ : Fin 3, Fin (2 * K')) (x : Fin 3 → ℤ) :
    cubicProjHom (fun _ : Fin 3 ↦ K' * p) (halfWallCoverFun p (fun i ↦ κ i) x) =
      (halfWall p (fun _ ↦ K') κ).toFun (cubicProjHom (fun _ : Fin 3 ↦ K' * p) x) := by
  funext μ
  rw [cubicProjHom_apply, halfWallCoverFun_apply]
  change _ = halfWallCoord p (fun _ ↦ K') μ (κ μ) _
  rw [halfWallCoord, cubicProjHom_apply]
  split_ifs <;> simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]

/-- **The copy in the cell `κ` of a function of the probe observable** ([VT] L482–548): for the
placed probe `β` of bounded support and any `W : ℝ → ℝ`,
`halfCellCopy p K κ (W ∘ X̃₀) F = W ⟨d â_κ, F⟩`, `X̃₀(G) = ∑_σ (f^η)_{[η]}(σ) G(σ)` the probe
observable of the base copy on the covering lattice. -/
theorem halfCellCopy_probeObservable {η : ℝ} (hη : 0 < η) (v : ProbeSpace)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (κ : ∀ _ : Fin 3, Fin (2 * K'))
    (W : ℝ → ℝ) (F : CubicalCell (∀ _ : Fin 3, ZMod (K' * p)) (Fin 3) 2 → ℝ) :
    halfCellCopy p (fun _ ↦ K') κ
        (fun G ↦ W (∑' σ, plaquetteSample η (probeTest η (translateForm v β)) σ * G σ)) F =
      W (pairing (referenceCellSample (K' * p) p η v β fun i ↦ κ i) F) := by
  classical
  set κ' : Fin 3 → ℕ := fun i ↦ κ i
  set proj := cubicProjHom (fun _ : Fin 3 ↦ K' * p)
  set sκ := plaquetteSample η (probeTest η (wallForm p (η / 2) κ' (translateForm v β)))
  have hp : ∀ (x : Fin 3 → ℤ) (i : Fin 3), proj (x + unitStep (Fin 3) i) =
      proj x + (Pi.single i 1 : ∀ _ : Fin 3, ZMod (K' * p)) := by
    intro x i
    rw [map_add]
    congr 1
    funext j
    simp only [proj, cubicProjHom_apply, unitStep, Pi.single_apply]
    split_ifs <;> simp
  have hext := RandomField.pullback_periodicExtension (k := 2) hp
    (g := halfWallCoverFun p κ') (gT := (halfWall p (fun _ ↦ K') κ).toFun)
    (σ := Equiv.refl _) (s := halfWallCoverSign κ') (cubicProjHom_halfWallCoverFun p K' κ) F
  have hs₀ := pullback_halfWallCover_plaquetteSample p η κ' (translateForm v β)
  dsimp only [halfCellCopy]
  congr 1
  change ∑' σ, plaquetteSample η (probeTest η (translateForm v β)) σ *
      periodicExtension proj 2 (pullback (halfWall p (fun _ ↦ K') κ).toFun (Equiv.refl _)
        (halfWallCoverSign κ') (fun μ ↦ (Pi.single μ 1 : ∀ _ : Fin 3, ZMod (K' * p))) 2 F) σ = _
  rw [← hext, ← hs₀]
  refine ((halfWallCover p κ').tsum_pullback_mul_pullback sκ (periodicExtension proj 2 F)).trans ?_
  have hfin := finite_support_plaquetteSample_referenceCellForm hsupp p hη v κ'
  rw [referenceCellSample, periodizedSample_eq hfin, RandomField.pairing,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), Finsupp.sum,
    tsum_eq_sum (s := (Finsupp.ofSupportFinite _ hfin).support)]
  · rfl
  · intro σ hσ
    rw [Finsupp.notMem_support_iff, Finsupp.ofSupportFinite_coe] at hσ
    change sκ σ * _ = 0
    rw [show sκ σ = 0 from hσ, zero_mul]

end AbelianGauge
