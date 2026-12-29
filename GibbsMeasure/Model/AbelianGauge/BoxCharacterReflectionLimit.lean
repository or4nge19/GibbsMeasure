/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxCharacterApprox
public import GibbsMeasure.Model.AbelianGauge.BoxCharacterReflection
public import GibbsMeasure.Model.AbelianGauge.DiagonalFiniteFoldComparison

/-!
# The coordinate link reflections preserve the iterated limits on the diagonal tori

QED3.tex 31a47c5:4074–4111 (eq:diag-character-reflection and the paragraph after it), at the
curvature characters: for the comparison laws `μ i k` of the antiperiodic diagonal tori
`D_i = D(nᵢ/2, nᵢ, nᵢ)` (seam background `τ_D`), tilted by `t_k ↓ 0` times the fold of a real
trigonometric polynomial `O` of an offset class, every iterated limit `ν₀` (volume first) is
invariant under every coordinate link reflection `x_j ↦ a - x_j`, `a` odd. This is the hypothesis
`hrefl` of `exists_mem_reflectionPositiveLaws_integral_le_of_refl` in its exact shape
(`measurePreserving_coordinateField_of_isIteratedLimit_diagTorus`).

* `chamberLaw_translate_diagTorusBackground`: the translated seam background `τ_v^* τ_D` is the
  seam background times a gauge, so the laws agree
  (`pullbackLinkField_translate_diagTorusBackground_eq`, `chamberLaw_mul_gaugeLinkField`).
* `exists_diagTorus_translate_presentations`: `exists_diagTorus_presentations` with the
  background named.
* `exists_halfSide_of_dvd`: half sides `k'ᵢ`, positive multiples of `h` for EVERY `i` and equal
  to `nᵢ/2` eventually (the instance families of the tori and their wall groups exist for all `i`).
* `eventually_integral_char_fieldPull_eq_tiltedValue_translate`:
  `∫ φ_β ∘ g* dμ i k = μᵢ^{t_k}(φ_β^g)` in the translated presentation.
* `exists_mem_reflectionPositiveLaws_integral_le_diagTorus`: lgt's `hdom`
  (`exists_mem_reflectionPositiveLaws_integral_le_of_refl`) with `hrefl` discharged;
  `exists_mirror_boxCurvatureChar_witness`: the hypothesis on `β` at `D = 1`, nonzero `β`.
* `eventually_eventually_norm_integral_char_coordinateField_sub_le`: the approximate reflection
  identity `happrox` of `IsIteratedLimit.measurePreserving_of_forall_char` (from
  `exists_norm_tiltedValue_mirror_boxCurvatureChar_sub_le` with the plane window at depth `D = 1`).

A REDUCTION at the curvature characters (`Ψ = 1`); the source statement at the full class `𝒫`
stays OPEN (Divergences C10-DIAG-CONSUMERS).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField

namespace AbelianGauge

open Matrix (fromBlocks pauli)

/-! ### The translated seam background -/

section Background

open Classical in
/-- **The translated seam background gives the law of the seam background**: on `D(a, 2a, 2a)`,
`τ_u^* τ_D = τ_D · d(diagTorusShiftGauge u)` (`pullbackLinkField_translate_diagTorusBackground_eq`)
and the law is gauge invariant in the background (`chamberLaw_mul_gaugeLinkField`). -/
theorem chamberLaw_translate_diagTorusBackground {s : Type*} [Fintype s] [DecidableEq s]
    (σ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M r : ℝ) (a : ℕ) [NeZero a]
    (u : Fin 3 → ℤ)
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))] :
    chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)))
        σ w ρ M (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) u))
          (diagTorusBackground a (2 * a) (2 * a) 1 1 1)) r =
      chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)))
        σ w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) r := by
  have : NeZero (2 * a) := ⟨by have := NeZero.ne a; omega⟩
  rw [pullbackLinkField_translate_diagTorusBackground_eq, chamberLaw_mul_gaugeLinkField]

/-- **The translated seam presentations of `D(k', 2k', 2k')` with the background named**
(`exists_diagTorus_presentations`): for half sides `k'ᵢ → ∞`, the translated seam backgrounds
`τ_v^* τ_D` (`v = (k'ᵢ, 0, k'ᵢ)`) have covering trivializations with the characters `-1`,
eventually `1` on every finite set of sites. -/
theorem exists_diagTorus_translate_presentations {k' : ℕ → ℕ}
    (hk : Filter.Tendsto k' Filter.atTop Filter.atTop) :
    ∃ bD : ℕ → (Fin 3 → ℤ) → Circle,
      (∀ᶠ i in Filter.atTop, ∀ y ν, pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
          ((2 * k' i : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ) ((2 * k' i : ℕ) : ℤ))
          ![(k' i : ℤ), 0, (k' i : ℤ)]))
        (diagTorusBackground (k' i) (2 * k' i) (2 * k' i) 1 1 1)
          (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
          (bD i y)⁻¹ * bD i (y + Pi.single ν 1)) ∧
      (∀ᶠ i in Filter.atTop, ∀ y,
        bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
        bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
        bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y) ∧
      ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1 := by
  refine ⟨fun i ↦ diagTorusTrivialization (k' i) (2 * k' i) (k' i) (-![(k' i : ℤ), 0, (k' i : ℤ)]),
    ?_, ?_, fun T ↦ ?_⟩
  · filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with i hi y ν
    have : NeZero (k' i) := ⟨by omega⟩
    have : NeZero (2 * k' i) := ⟨by omega⟩
    have e := pullbackLinkField_translate_diagTorusBackground_linkEquiv (k' i) (2 * k' i) (k' i)
      (-![(k' i : ℤ), 0, (k' i : ℤ)]) y ν
    rw [neg_neg] at e
    exact e
  · filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with i hi y
    have : NeZero (k' i) := ⟨by omega⟩
    have : NeZero (2 * k' i) := ⟨by omega⟩
    exact ⟨diagTorusTrivialization_add_diag _ _ _ _ y,
      diagTorusTrivialization_add_antidiag _ _ _ _ y, diagTorusTrivialization_add_axis _ _ _ _ y⟩
  · obtain ⟨R, hR⟩ := exists_natAbs_le T
    filter_upwards [hk.eventually (Filter.eventually_ge_atTop (2 * R + 1))] with i hi y hy
    exact diagTorusTrivialization_neg_eq_one_of_abs_le hi (hR y hy)

/-- **Half sides for every index**: for `nᵢ → ∞` with `4h ∣ nᵢ` eventually (`h > 0`), there are
`k'ᵢ`, a positive multiple of `h` for EVERY `i`, with `k'ᵢ = nᵢ/2` and `nᵢ = 2k'ᵢ` eventually. -/
theorem exists_halfSide_of_dvd {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {h : ℕ} (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) :
    ∃ k' : ℕ → ℕ, (∀ i, ∃ m, 0 < m ∧ k' i = h * m) ∧
      ∀ᶠ i in Filter.atTop, n i / 2 = k' i ∧ n i = 2 * k' i := by
  classical
  refine ⟨fun i ↦ if 4 * h ∣ n i ∧ 0 < n i then n i / 2 else h, fun i ↦ ?_, ?_⟩
  · by_cases hi : 4 * h ∣ n i ∧ 0 < n i
    · have e : (if 4 * h ∣ n i ∧ 0 < n i then n i / 2 else h) = n i / 2 :=
        ite_eq_left_of_eq_true _ _ (eq_true hi)
      obtain ⟨⟨m, hm⟩, hpos⟩ := hi
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm; omega
      refine ⟨2 * m, by omega, ?_⟩
      change (if 4 * h ∣ n i ∧ 0 < n i then n i / 2 else h) = h * (2 * m)
      rw [e, hm, show 4 * h * m = 2 * (h * (2 * m)) by ring, Nat.mul_div_cancel_left _ two_pos]
    · refine ⟨1, one_pos, ?_⟩
      change (if 4 * h ∣ n i ∧ 0 < n i then n i / 2 else h) = h * 1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hi), mul_one]
  · filter_upwards [h4, hn.eventually_gt_atTop 0] with i hi hpos
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, hpos⟩)]
    obtain ⟨m, hm⟩ := hi
    refine ⟨rfl, ?_⟩
    rw [hm, show 4 * h * m = 2 * (2 * h * m) by ring, Nat.mul_div_cancel_left _ two_pos]

end Background

/-! ### The character integrals of the comparison laws in the translated presentation -/

section Integral

open Classical in
/-- **The pulled-back character integrals of the comparison laws in the translated presentation**
(the laws `μ i k` of `hrefl`, seam background `τ_D` on `D(nᵢ/2, nᵢ, nᵢ)`): for half sides `k'ᵢ`
equal to `nᵢ/2` eventually, every lattice isometry `g`, every `(S, S')` and every finitely
supported `β` based in a box `B`, eventually in `i`, for every `k`,
`∫ φ_β ∘ g* dμ i k = μᵢ^{t k}(φ_β^g)` on `D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` in the translated background
`τ_v^* τ_D` (`chamberLaw_translate_diagTorusBackground`,
`eventually_integral_char_fieldPull_eq_tiltedValue_diagTorus`). -/
theorem eventually_integral_char_fieldPull_eq_tiltedValue_translate {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hk' : ∀ᶠ i in Filter.atTop, n i / 2 = k' i ∧ n i = 2 * k' i) {h : ℕ} {A : Fin 3 → ℤ}
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (t : ℕ → ℝ)
    (μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
    (hμ : ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t k * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)))
    [iQ : ∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [iW : ∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (g : AffineSignedPerm (Fin 3)) (S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {B : Finset (Fin 3 → ℤ)} {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ}
    (hβ : ∀ c ∈ β.support, c.site ∈ B) :
    ∀ᶠ i in Filter.atTop, ∀ k,
      ∫ F, RandomField.char β (fieldPull g 2 F)
          ∂(μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
        tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
              ((2 * k' i : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
              ((2 * k' i : ℕ) : ℤ)) ![(k' i : ℤ), 0, (k' i : ℤ)]))
            (diagTorusBackground (k' i) (2 * k' i) (2 * k' i) 1 1 1)) r
          (arrayTilt diagFrame A (2 * h)
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) (t k)
          (isometryPull r (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g S S'
            (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g) β)) := by
  filter_upwards [hμ, hk', eventually_integral_char_fieldPull_eq_tiltedValue_diagTorus (h := h)
    (A := A) hn (hk'.mono fun _ hi ↦ hi.2) hw hρ M hr cO hO (fun i ↦ pullbackLinkField
      (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
          ((2 * k' i : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
          ((2 * k' i : ℕ) : ℤ)) ![(k' i : ℤ), 0, (k' i : ℤ)]))
        (diagTorusBackground (k' i) (2 * k' i) (2 * k' i) 1 1 1)) g S S' hβ,
    hn.eventually_ge_atTop 2] with i hμi hki hint hn2 k
  have : NeZero (k' i) := ⟨by omega⟩
  rw [hki.1] at hμi
  obtain ⟨jQ, jW, hlaw⟩ := hμi
  rw [hlaw k, ← chamberLaw_translate_diagTorusBackground pauli w ρ M r (k' i)
    ![(k' i : ℤ), 0, (k' i : ℤ)]]
  obtain rfl : jQ = iQ i := Subsingleton.elim _ _
  obtain rfl : jW = iW i := Subsingleton.elim _ _
  exact hint (t k)

end Integral

/-! ### The approximate reflection identity in the ordered limit -/

section Limit

open Classical in
/-- **The approximate reflection identity of the comparison laws at a curvature character**
(QED3.tex 31a47c5:4076–4084, the hypothesis `happrox` of
`IsIteratedLimit.measurePreserving_of_forall_char` at `θ = coordinateField j (2t₀ + 1) 2`): for
the laws `μ i k` of `hrefl` (tilts `t k → 0`, `t k > 0`), every finitely supported `β` and every
`δ > 0`, eventually in `k`, eventually in `i`,
`‖∫ φ_β(θ F) dμ i k - ∫ φ_β(F) dμ i k‖ ≤ δ`. The plane window and the box of `β` at the cut
`t₀ + ½` and depth `D = 1` (`exists_planeWindow_box`), the translated presentations
(`exists_diagTorus_translate_presentations`), the character integrals as tilted values
(`eventually_integral_char_fieldPull_eq_tiltedValue_translate` at `θ_c` and at `1`), then
`exists_norm_tiltedValue_mirror_boxCurvatureChar_sub_le` at `η = δ/2` and `t k < t₁`,
`C t k < δ/2`. -/
theorem eventually_eventually_norm_integral_char_coordinateField_sub_le {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (hk' : ∀ᶠ i in Filter.atTop, n i / 2 = k' i ∧ n i = 2 * k' i)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) (t : ℕ → ℝ) (ht0 : ∀ k, 0 < t k)
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
    (hμ : ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted
                  fun F ↦ t k * torusFold ![0, 0, -1] (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)))
    (hk'pos : ∀ i, ∃ m, 0 < m ∧ k' i = h * m)
    (j : Fin 3) (t₀ : ℤ) (β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in Filter.atTop, ∀ᶠ i in Filter.atTop,
      ‖∫ F, RandomField.char β (coordinateField j (2 * t₀ + 1) 2 F)
          ∂(μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) -
        ∫ F, RandomField.char β F ∂(μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))‖ ≤
        δ := by
  have hQ : ∀ i, Finite ((Fin 3 → ℤ) ⧸ diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
      ((2 * k' i : ℕ) : ℤ)) := fun i ↦ by
    obtain ⟨m, hm, e⟩ := hk'pos i
    have : NeZero (2 * k' i * (2 * k' i) * (2 * k' i)) := ⟨by rw [e]; positivity⟩
    exact finite_quotient_of_cubicTorus_le (cubicTorus_le_diagTorus _ _ _)
  have hW : ∀ i, Finite (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) := fun i ↦ by
    obtain ⟨m, hm, e⟩ := hk'pos i
    exact finite_torusWallGroup_diagTorus (by simp) (by simp) (w := (h : ℤ))
      (by exact_mod_cast hh) (c := ![m, 2 * m, m]) (fun l ↦ by fin_cases l <;> simp <;> omega)
      (fun l ↦ by fin_cases l <;> simp [e] <;> ring)
  let _ : ∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) := fun i ↦
    @Fintype.ofFinite _ (hQ i)
  let _ : ∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) := fun i ↦
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : ∀ i, Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) := fun i ↦
    @Fintype.ofFinite _ (hW i)
  have hq : 0 < 2 * Real.pi / r := by positivity
  have hrq : r * (2 * Real.pi / r) = 2 * Real.pi := by field_simp
  have hk : Filter.Tendsto k' Filter.atTop Filter.atTop := Filter.tendsto_atTop.2 fun b ↦
    ((hn.eventually (Filter.eventually_ge_atTop (2 * b))).and hk').mono fun i hi ↦ by omega
  obtain ⟨bD, hτ, hbD, hb1⟩ := exists_diagTorus_translate_presentations hk
  obtain ⟨lo, d, N₂, B, hlo, hβ⟩ := exists_planeWindow_box β j t₀
    fun d N₂ ↦ 1 + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2 * (d + 1 + N₂) + 4
  obtain ⟨C, hC⟩ := exists_norm_tiltedValue_mirror_boxCurvatureChar_sub_le hn h8 h𝒟 hh heven h4
    hq hrq hw hρ M (hk'.mono fun _ hi ↦ hi.2) (A := ![0, 0, -1]) (by decide) (by decide)
    (by decide) cO O hO hsupp hOsupp hrOh (B := B) (fun i ↦ pullbackLinkField
      (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
          ((2 * k' i : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
          ((2 * k' i : ℕ) : ℤ)) ![(k' i : ℤ), 0, (k' i : ℤ)]))
        (diagTorusBackground (k' i) (2 * k' i) (2 * k' i) 1 1 1)) bD hτ hbD hb1 j lo d N₂ 1
    le_rfl (β := ⇑β) hβ
  have e : 2 * (lo + 1 + d) + 1 = 2 * t₀ + 1 := by
    rw [← hlo]
    push_cast
    ring
  rw [e] at hC
  obtain ⟨t₁, ht₁, -, hev⟩ := hC (δ / 2) (half_pos hδ)
  have hβB : ∀ c ∈ β.support, c.site ∈ B := fun c hc ↦
    (hβ c (Finsupp.mem_support_iff.1 hc)).2.2.mem
  have hθ := eventually_integral_char_fieldPull_eq_tiltedValue_translate hn hk' hw hρ M hr cO hO
    t μ hμ (mirrorReflection (Pi.single j 1) (by simp [dotProduct, Pi.single_apply])
      (2 * t₀ + 1)) (fromBlocks 0 1 1 0 * fromBlocks (pauli j) 0 0 (-pauli j))
    (fromBlocks (pauli j) 0 0 (-pauli j) * fromBlocks 0 1 1 0) hβB
  have h1 := eventually_integral_char_fieldPull_eq_tiltedValue_translate hn hk' hw hρ M hr cO hO
    t μ hμ 1 1 1 hβB
  filter_upwards [ht.eventually (gt_mem_nhds ht₁), (ht.const_mul C).eventually
    (gt_mem_nhds (by rw [mul_zero]; exact half_pos hδ))] with k hk1 hk2
  filter_upwards [hev, hθ, h1] with i hi hiθ hi1
  have eθ := (integral_congr_ae (μ := (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)))
    (Filter.Eventually.of_forall fun F ↦ congrArg (RandomField.char β)
      (coordinateField_eq_fieldPull_mirrorReflection j (2 * t₀ + 1) 2 F))).trans (hiθ k)
  have e1 := (integral_congr_ae (μ := (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)))
    (Filter.Eventually.of_forall fun F ↦ congrArg (RandomField.char β)
      (fieldPull_one 2 F).symm)).trans (hi1 k)
  exact (congrArg₂ (fun a b : ℂ ↦ ‖a - b‖) eθ e1).trans_le
    ((hi (t k) (ht0 k).le hk1).trans (by linarith))

end Limit

/-! ### `hrefl` -/

section Reflection

open Classical in
/-- **The coordinate link reflections preserve every iterated limit of the comparison laws**
(QED3.tex 31a47c5:4074–4111, eq:diag-character-reflection and its consequence, at the curvature
characters; the hypothesis `hrefl` of `exists_mem_reflectionPositiveLaws_integral_le_of_refl`, in
its exact shape): along sides `nᵢ → ∞` with `8 ∣ nᵢ` eventually and infinitely many eventual
divisors, for every width `h > 0` even with `4h ∣ nᵢ` eventually, every real trigonometric
polynomial `O` of the offset class `(0, 0, -1)` in a cube of radius `r_O`, `8 r_O + 8 < h`, every
strength sequence `t k ↓ 0`, `t k > 0`, every family `μ i k` equal eventually to the extended
tilted laws of `D(nᵢ/2, nᵢ, nᵢ)` (seam background `τ_D`), every iterated limit `ν₀` (volume first)
is invariant under `x_j ↦ a - x_j` for every direction `j` and odd `a`.
Proof: `IsIteratedLimit.measurePreserving_of_forall_char` with
`eventually_eventually_norm_integral_char_coordinateField_sub_le`, along half sides `k'ᵢ`
(`exists_halfSide_of_dvd`) for which the tori, their generator orders and their wall groups are
finite for EVERY `i`. A REDUCTION at the curvature characters (`Ψ = 1`): the source statement
eq:diag-character-reflection at the full class `𝒫` stays OPEN; the curvature characters suffice
for the invariance of the iterated limits (characters determine laws). -/
theorem measurePreserving_coordinateField_of_isIteratedLimit_diagTorus {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ᶠ i in Filter.atTop, 4 * h ∣ n i) →
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ (t : ℕ → ℝ), (∀ k, 0 < t k) → Filter.Tendsto t Filter.atTop (nhds 0) →
      ∀ μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
        (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
              ((2 * (n i / 2) : ℕ) : ℤ)])),
          ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
                (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                  (fieldStrength _ r 1)).tilted
                    fun F ↦ t k * torusFold ![0, 0, -1] (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
                ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
      ∀ ν₀, IsIteratedLimit Filter.atTop μ ν₀ → ∀ (j : Fin 3) (a : ℤ), Odd a →
        MeasurePreserving (coordinateField j a 2)
          (ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν₀ := by
  intro h cO O rO yO hh heven h4 hO hsupp hOsupp hrOh t ht0 ht μ hμ ν₀ hν₀ j a ha
  obtain ⟨t₀, rfl⟩ := ha
  obtain ⟨k', hk'pos, hk'⟩ := exists_halfSide_of_dvd hn h4
  exact hν₀.measurePreserving_of_forall_char (continuous_coordinateField j (2 * t₀ + 1) 2)
    fun β δ hδ ↦ eventually_eventually_norm_integral_char_coordinateField_sub_le hn h8 h𝒟 hh
      heven h4 hw hρ M hr hk' cO O hO hsupp hOsupp hrOh t ht0 ht μ hμ hk'pos j t₀ β hδ

open Classical in
/-- **[QED3, eq:diag-dominating-state] (lgt's `hdom`) with no remaining hypothesis**
(QED3.tex 31a47c5:4119–4164 at `c₀ = 0`): along divisible sides, for a weak limit `ν` of the cubic
chamber laws invariant under the lattice translations, every real trigonometric polynomial `O`
has a law `ν₀ ∈ reflectionPositiveLaws (1/2) θ P` (`θ` the diagonal reflection) with
`ν(O) ≤ ν₀(O)`: `exists_mem_reflectionPositiveLaws_integral_le_of_refl` with its hypothesis
`hrefl` discharged by `measurePreserving_coordinateField_of_isIteratedLimit_diagTorus` (the
invariance of the iterated limits under the coordinate link reflections, proved at the curvature
characters, which determine the laws). -/
theorem exists_mem_reflectionPositiveLaws_integral_le_diagTorus {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    {μC : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hμC : ∀ᶠ i in Filter.atTop, ∃ (_ : NeZero (n i / 2)),
      (μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
        chamberExtensionLaw w ρ M r (n i / 2))
    {ν : ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hν : Filter.Tendsto μC Filter.atTop (nhds ν))
    (hνtr : ∀ v : Fin 3 → ℤ, MeasurePreserving (translateField v 2)
      (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν) :
    ∀ O ∈ RandomField.realTrigPolynomial (CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      ∃ ν₀ ∈ RandomField.reflectionPositiveLaws (1 / 2)
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
          0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (halfSpaceCells (diagonalNormal 0 1) 0 2),
      ∫ F, O F ∂(ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
        ∫ F, O F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) :=
  exists_mem_reflectionPositiveLaws_integral_le_of_refl hn h8 h𝒟 hw hρ M hr hμC hν hνtr
    (measurePreserving_coordinateField_of_isIteratedLimit_diagTorus hn h8 h𝒟 hw hρ M hr)

end Reflection

/-! ### Witness -/

/-- **The hypothesis on `β` of `exists_norm_tiltedValue_mirror_boxCurvatureChar_sub_le` at depth
`D = 1` is met by a nonzero exponent at every cut**: for the unit exponent of the plaquette
`(0; 0, 1)` of `ℤ³`, every direction `μ` and every lower plane `t₀` of the cut `t₀ + ½`, the plane
window (`exists_planeWindow_box`) gives `lo, d, N₂, B` with `lo + 1 + d = t₀`. -/
theorem exists_mirror_boxCurvatureChar_witness (μ : Fin 3) (t₀ : ℤ) :
    ∃ (β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ) (lo : ℤ) (d N₂ : ℕ) (B : Finset (Fin 3 → ℤ)),
      β ≠ 0 ∧ lo + 1 + d = t₀ ∧ ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧
        σ.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
        IsInnerIn B (1 + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2 * (d + 1 + N₂) + 4) σ.site := by
  obtain ⟨lo, d, N₂, B, hlo, hβ⟩ := exists_planeWindow_box
    (Finsupp.single (plaquetteEquiv ((0 : Fin 3 → ℤ), ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩))
      (1 : ℝ)) μ t₀
    fun d N₂ ↦ 1 + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2 * (d + 1 + N₂) + 4
  refine ⟨_, lo, d, N₂, B, Finsupp.single_ne_zero.2 one_ne_zero, ?_, hβ⟩
  rw [← hlo]
  push_cast
  ring

end AbelianGauge
