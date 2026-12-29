/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateRectangularSource

/-!
# The source's folds of the coordinate tori under translations of the cells

The source's norm `‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}` ([QED3] `eq:slab-chessboard-norm`, QED3.tex
31a47c5 L2036–2044) does not depend on the chosen representatives of the cells (L2044). This file
proves the form of that statement used by the chessboard estimates of `C(a, 4a, c)`: on a
coordinate torus `ℤ³ ⧸ Γ`, for any covering presentation with the source's characters, the fold of
an insertion `F` of the cell `κ` (`κ₀ = j`) and the fold of its translate `τ_{-j h e₁} F` in the
cell with `κ₀ = 0` have one partition function.

* **Presentations constant up to a sign on the cells** (`coverTwist_liftRead_eq_quotRead_of_sign`,
  `chamberFunctional_prod_coverTwist_eq_quotRead_of_sign`): a covering trivialization equal to a
  constant sign on the fermion sites of each insertion reads the even admissible products by the
  unsigned `quotRead` (`coverTwist_mul_comp`, `map_gaugeSubst_eq_self_of_mem_even`).
* **The trivializations of the translated backgrounds on the cells**
  (`exists_coordTorusTrivialization_eq_sign_of_cell`): after a translation by whole cells the
  trivialization `coordTorusTrivialization (2m) (-(u + w))` is a constant sign on every cell of the
  brick.
* **The moves of the cover and the translations** (`mirrorReflection_single_mul_translation`,
  `translation_single_mul_mirrorReflection_single`, `coordCellMove_obsTranslate`,
  `coordCellMove_add_mul`, `coordCellMove_add_two_mul`): the source's moves `coordCellMove`
  (QED3.tex 31a47c5 L2025–2030) commute with the translations up to the translated walls, shift
  their indices with the offset, and differ by the period after a full turn.
* **The fold of the translate of a cell insertion**
  (`chamberFunctional_coordTorusQuot_fold_translate`): the statement above (translation
  covariance `chamberFunctional_shiftAut`, the rotation of the cells of `x₁`, `cellRotate`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L776–797, L1506–1507,
  L2015–2044.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

open MeasureTheory.GibbsMeasure (cellMove)

namespace AbelianGauge

/-! ### Presentations constant up to a sign on the cells -/

section SignPresentation

variable {n : ℕ} {s X : Type*} [AddCommGroup X] [Fintype X] [Fintype s] {r : ℝ}

/-- Every element of the Grassmann algebra lies in the subalgebra of all labels. -/
theorem mem_supportAlg_univ {κ : Type*} (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    x ∈ supportAlg ℂ (Set.univ : Set κ) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => exact Subalgebra.algebraMap_mem _ a
  | ι v => exact ι_mem_supportAlg (mem_supportSpan.2 fun q hq ↦ absurd (Set.mem_univ _) hq)
  | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb

/-- **Local evaluation in a presentation equal to a sign on the cell** ([QED3] QED3.tex 31a47c5
L1506–1507): if the trivialization `b` is a constant `ε = ±1` at the photon sites of the fermion
sites of `U`, the source's evaluation of `F ∈ 𝒜_Γ(U)` in the presentation `coverTwist p b` is the
unsigned `quotRead p r F` (`coverTwist_mul_comp` with the constant gauge `ε`,
`coverTwist_liftRead_eq_quotRead`, `map_gaugeSubst_eq_self_of_mem_even`). -/
theorem coverTwist_liftRead_eq_quotRead_of_sign
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    {b : (Fin (n + 1) → ℤ) → Circle} {ε : Circle} (hε : ε * ε = 1)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    (hb : ∀ v, cube (intVec v) (1 / 2) ⊆ U → b v = ε)
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    coverTwist p b (liftRead p F c) = quotRead p r F c := by
  have key := coverTwist_mul_comp (s := s) p (fun v ↦ b v * ε⁻¹) (fun _ ↦ ε) (liftRead p F c)
  have hb' : (fun v ↦ b v * ε⁻¹ * (fun _ : X ↦ ε) (p v)) = b :=
    funext fun v ↦ inv_mul_cancel_right _ _
  rw [hb'] at key
  rw [key, coverTwist_liftRead_eq_quotRead p (fun v hv ↦ by rw [hb v hv, mul_inv_cancel]) hF c]
  exact map_gaugeSubst_eq_self_of_mem_even (A := Set.univ) hε (fun _ _ ↦ rfl)
    (mem_supportAlg_univ _) (quotRead_mem_even hF p c)

variable [DecidableEq X] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The source's functional of a product of cell observables in any covering presentation is the
carrier's functional in a reference presentation equal to a sign on each cell** ([QED3]
eq:reg-functional, QED3.tex 31a47c5 L776–797, L1506–1507; the case `ε = 1` is
`chamberFunctional_prod_coverTwist_eq_quotRead`): if `(τ, b)` and `(τ₀, b₀)` are covering
presentations of one boundary character and `b₀` is a constant sign `εᵢ = ±1` on the fermion sites
of each `Uᵢ`, then for `Fᵢ ∈ 𝒜(Uᵢ)`
`Z_τ[∏ᵢ coverTwist p b (Fᵢ)] = Z_{τ₀}[∏ᵢ quotRead p r Fᵢ]`
(`exists_eq_mul_comp_of_ker`, `chamberFunctional_coverTwist_mul_gauge`,
`coverTwist_liftRead_eq_quotRead_of_sign`). -/
theorem chamberFunctional_prod_coverTwist_eq_quotRead_of_sign {p : (Fin (n + 1) → ℤ) →+ X}
    (hp : Function.Surjective p) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {τ τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle}
    {b b₀ : (Fin (n + 1) → ℤ) → Circle}
    (hτ : ∀ v μ, τ (linkEquiv (p v, μ)) = (b v)⁻¹ * b (v + Pi.single μ 1))
    (hτ₀ : ∀ v μ, τ₀ (linkEquiv (p v, μ)) = (b₀ v)⁻¹ * b₀ (v + Pi.single μ 1))
    (hper : ∀ v g, p g = 0 → (b (v + g))⁻¹ * b₀ (v + g) = (b v)⁻¹ * b₀ v)
    {ι : Type*} [Fintype ι] {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : ι → Set (Fin (n + 1) → ℝ)}
    {F : ι → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ i, F i ∈ admissible s r Γ (U i))
    (hb₀ : ∀ i, ∃ ε : Circle, ε * ε = 1 ∧ ∀ v, cube (intVec v) (1 / 2) ⊆ U i → b₀ v = ε) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ ((∏ i, ⟨coverTwist p b (liftRead p (F i) c),
        coverTwist_mem_even p b (apply_mem_even_of_mem_admissible (hF i) _)⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _)) =
      chamberFunctional p γ w ρ M τ₀ r (fun c ↦ ((∏ i, ⟨quotRead p r (F i) c,
        quotRead_mem_even (hF i) p c⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
          (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _)) := by
  obtain ⟨g, hg⟩ := exists_eq_mul_comp_of_ker hp b b₀ hper
  have hbg : b₀ = fun v ↦ b v * g (p v) := funext hg
  have hτg : τ₀ = τ * gaugeLinkField p g := by
    funext l
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
    obtain ⟨y, rfl⟩ := hp x
    rw [hτ₀, Pi.mul_apply, hτ, gaugeLinkField_linkEquiv, ← map_add, hg y,
      hg (y + Pi.single ν 1), mul_inv]
    ac_rfl
  let G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) := fun c ↦
    ((∏ i, ⟨liftRead p (F i) c, apply_mem_even_of_mem_admissible (hF i) _⟩ :
      CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ))) : ExteriorAlgebra ℂ _)
  have hG : ∀ (b' : (Fin (n + 1) → ℤ) → Circle) c, coverTwist p b' (G c) =
      ((∏ i, ⟨coverTwist p b' (liftRead p (F i) c),
        coverTwist_mem_even _ b' (apply_mem_even_of_mem_admissible (hF i) _)⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _) := fun b' c ↦
    algHom_coe_prod_even (coverTwist p b') _ _ _
  have hL := chamberFunctional_coverTwist_mul_gauge p γ w ρ M τ b g r G
  rw [← hbg, ← hτg] at hL
  simp only [hG] at hL
  rw [← hL]
  congr 1
  funext c
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Subtype.ext ?_
  obtain ⟨ε, hε, hbε⟩ := hb₀ i
  exact coverTwist_liftRead_eq_quotRead_of_sign p hε hbε (hF i) c

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **Translation covariance of a product of insertions reindexed by a permutation**: if
`G₁ i = T_a G₂ (e i)`, then `Z_τ[∏ᵢ G₁ i] = Z_{τ_a^* τ}[∏ᵢ G₂ i]` (`chamberFunctional_shiftAut`). -/
theorem chamberFunctional_prod_eq_shiftAut_equiv
    {p : (Fin (n + 1) → ℤ) →+ X} (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {ι : Type*}
    [Fintype ι] {G₁ G₂ : ι → ConfigEven s p r} (e : ι ≃ ι) (a : X)
    (h : ∀ i, G₁ i = shiftAut a (G₂ (e i))) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ ((∏ i, G₁ i) c : ExteriorAlgebra ℂ _)) =
      chamberFunctional p γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) τ) r
        (fun c ↦ ((∏ i, G₂ i) c : ExteriorAlgebra ℂ _)) := by
  have hG : ∏ i, G₁ i = shiftAut a (∏ i, G₂ i) := by
    rw [map_prod]
    exact Fintype.prod_equiv e _ _ h
  rw [hG]
  exact chamberFunctional_shiftAut γ w ρ M τ hr a _

end SignPresentation

/-! ### The trivializations of the translated backgrounds on the cells -/

section CellSign

/-- **The floor of a coordinate of a cell after a translation by whole cells**: if
`O + 2H κ < 2y < O + 2H(κ + 1)` with `O = c₀ + 2u`, `c₀ ∈ {0, -1}`, and `w = H q`, then
`⌊(y - u - w)/(2NH)⌋ = ⌊(κ - q)/(2N)⌋`. -/
theorem ediv_sub_eq_of_mem_cell {H N : ℕ} (hH : 0 < H) {c₀ O u y w q κ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = -1) (hO : O = c₀ + 2 * u) (h1 : O + 2 * (H : ℤ) * κ < 2 * y)
    (h2 : 2 * y < O + 2 * (H : ℤ) * (κ + 1)) (hw : w = H * q) :
    (y + -(u + w)) / ((2 * (N * H) : ℕ) : ℤ) = (κ - q) / ((2 * N : ℕ) : ℤ) := by
  have hH' : (0 : ℤ) < H := by exact_mod_cast hH
  have e1 : 2 * (H : ℤ) * κ = 2 * (H * κ) := by ring
  have e2 : 2 * (H : ℤ) * (κ + 1) = 2 * (H * κ) + 2 * H := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hlo : H * κ ≤ y - u := by rcases hc with rfl | rfl <;> omega
  have hhi : y - u < H * κ + H := by rcases hc with rfl | rfl <;> omega
  have hz : y + -(u + w) = (y - u - H * κ) + H * (κ - q) := by rw [hw]; ring
  have hρ : (y - u - H * κ) / (H : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hdiv : (y + -(u + w)) / (H : ℤ) = κ - q := by
    rw [hz, Int.add_mul_ediv_left _ _ hH'.ne', hρ, zero_add]
  rw [show ((2 * (N * H) : ℕ) : ℤ) = (H : ℤ) * ((2 * N : ℕ) : ℤ) by push_cast; ring,
    ← Int.ediv_ediv_of_nonneg hH'.le, hdiv]

/-- **After a translation by whole cells the trivialization of the coordinate torus is a sign on
each cell of the brick**: for the cells `0 ≤ κ_μ < 2N_μ` of width `H` (`m_μ = N_μ H`) at the doubled
offsets `O_μ = c₀ + 2u_μ` and `H ∣ w_μ`, `coordTorusTrivialization (2m) (-(u + w))` is a constant
`ε = ±1` on the fermion sites of the cell `κ` (`ediv_sub_eq_of_mem_cell`; `w = 0` is
`coordTorusTrivialization_eq_one_of_cell`). -/
theorem exists_coordTorusTrivialization_eq_sign_of_cell {m : Fin 3 → ℕ} {H : ℕ}
    {N : Fin 3 → ℕ} (hm : ∀ μ, m μ = N μ * H) {site : Fin 3 → Bool} {u O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * u μ) (κ : ∀ μ, Fin (2 * N μ))
    {w : Fin 3 → ℤ} (hw : ∀ μ, (H : ℤ) ∣ w μ) :
    ∃ ε : Circle, ε * ε = 1 ∧ ∀ y : Fin 3 → ℤ, cube (intVec y) (1 / 2) ⊆
        realCell coordFrame O (2 * (H : ℤ)) (fun μ ↦ ((κ μ : ℕ) : ℤ)) →
      coordTorusTrivialization (fun μ ↦ 2 * m μ) (-(u + w)) y = ε := by
  choose q hq using hw
  refine ⟨(-1) ^ ∑ μ, (((κ μ : ℕ) : ℤ) - q μ) / ((2 * N μ : ℕ) : ℤ), ?_, fun y hy ↦ ?_⟩
  · rw [← mul_zpow, show (-1 : Circle) * -1 = 1 by simp, _root_.one_zpow]
  have hc : intVec y ∈ realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ) :=
    hy fun i ↦ by simp
  rcases Nat.eq_zero_or_pos H with hH | hH
  · exfalso
    have h0 := hc 0
    rw [realDot_coordFrame] at h0
    rw [hH] at h0
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h0
    linarith [h0.1, h0.2]
  unfold coordTorusTrivialization
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have h0 := hc μ
  rw [realDot_coordFrame] at h0
  simp only [intVec] at h0
  have h1 : O μ + 2 * (H : ℤ) * ((κ μ : ℕ) : ℤ) < 2 * y μ := by exact_mod_cast h0.1
  have h2 : 2 * y μ < O μ + 2 * (H : ℤ) * (((κ μ : ℕ) : ℤ) + 1) := by exact_mod_cast h0.2
  have hc0 : (bif site μ then (0 : ℤ) else -1) = 0 ∨ (bif site μ then (0 : ℤ) else -1) = -1 := by
    cases site μ <;> simp
  rw [Pi.add_apply, Pi.neg_apply, Pi.add_apply]
  change (y μ + -(u μ + w μ)) / ((2 * m μ : ℕ) : ℤ) = _
  rw [hm μ]
  exact ediv_sub_eq_of_mem_cell hH hc0 (hO μ) h1 h2 (hq μ)

end CellSign

/-! ### The moves of the cover and the translations -/

section CoverMoves

variable {n : ℕ} {s : Type*} [Fintype s]

/-- **A cover reflection in a coordinate wall after a translation**: `g_c t_v = t_v g_{c - 2v_μ}`,
`g_c` the reflection `x_μ ↦ c - x_μ` (`mirrorReflection`). -/
theorem mirrorReflection_single_mul_translation (μ : Fin (n + 1)) (c : ℤ)
    (v : Fin (n + 1) → ℤ) :
    mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c * translation v =
      translation v *
        mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) (c - 2 * v μ) := by
  refine AffineSignedPerm.ext_smul (R := ℤ) fun x ↦ ?_
  rw [mul_smul, mul_smul, translation_smul_int, translation_smul_int,
    mirrorReflection_single_eq_ofIsometry, mirrorReflection_single_eq_ofIsometry, ofIsometry_smul,
    ofIsometry_smul]
  funext i
  simp only [isometry_apply, Pi.add_apply, signedPerm_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases hi : i = μ
  · subst hi
    simp
    ring
  · simp [hi]

/-- **A translation along the normal after a cover reflection in a coordinate wall**:
`t_{d e_μ} g_c = g_{c + d}`. -/
theorem translation_single_mul_mirrorReflection_single (μ : Fin (n + 1)) (c d : ℤ) :
    translation (Pi.single μ d) *
        mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c =
      mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) (c + d) := by
  refine AffineSignedPerm.ext_smul (R := ℤ) fun x ↦ ?_
  rw [mul_smul, translation_smul_int, mirrorReflection_single_eq_ofIsometry,
    mirrorReflection_single_eq_ofIsometry, ofIsometry_smul, ofIsometry_smul]
  funext i
  simp only [isometry_apply, Pi.add_apply, signedPerm_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases hi : i = μ
  · subst hi
    simp
    ring
  · simp [hi]

/-- **The source's moves commute with the translations up to the translated walls**:
`move^{O}_{μ, I → J} (τ_v F) = τ_v (move^{O - 2v_μ}_{μ, I → J} F)` (QED3.tex 31a47c5 L2025–2030;
`obsReflect_obsTranslate`, `obsReflect_translation_mul`,
`mirrorReflection_single_mul_translation`). -/
theorem coordCellMove_obsTranslate (γ : Fin (n + 1) → Matrix s s ℂ) (μ : Fin (n + 1))
    (O h : ℤ) (I J : ℕ) (v : Fin (n + 1) → ℤ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coordCellMove γ μ O h I J (obsTranslate v F) =
      obsTranslate v (coordCellMove γ μ (O - 2 * v μ) h I J F) := by
  unfold coordCellMove
  split_ifs
  · rw [obsTranslate_obsTranslate, obsTranslate_obsTranslate, add_comm v]
  · rw [obsReflect_obsTranslate, mirrorReflection_single_mul_translation,
      obsReflect_translation_mul]
    congr 3
    ring_nf

/-- **The moves of the cells of one direction at the offset moved by `j` cells** are the moves of
the indices shifted by `j`: `move^{O + 2hj}_{I → J} = move^{O}_{I + j → J + j}`. -/
theorem coordCellMove_add_mul (γ : Fin (n + 1) → Matrix s s ℂ) (μ : Fin (n + 1)) (O h : ℤ)
    (I J j : ℕ) :
    coordCellMove (s := s) γ μ (O + 2 * h * j) h I J = coordCellMove γ μ O h (I + j) (J + j) := by
  funext F
  unfold coordCellMove
  have hpar : Even (I + J) ↔ Even (I + j + (J + j)) := by
    rw [show I + j + (J + j) = I + J + 2 * j by ring]
    exact ⟨fun h ↦ h.add (even_two_mul j), fun h ↦ (Nat.even_add.1 h).2 (even_two_mul j)⟩
  have et : (((J + j : ℕ) : ℤ) - ((I + j : ℕ) : ℤ)) * h = ((J : ℤ) - I) * h := by push_cast; ring
  have er : O + h * (((I + j : ℕ) : ℤ) + ((J + j : ℕ) : ℤ) + 1) =
      O + 2 * h * j + h * ((I : ℤ) + J + 1) := by push_cast; ring
  by_cases he : Even (I + J)
  · rw [ite_eq_left he, ite_eq_left (hpar.1 he), et]
  · rw [ite_eq_right he, ite_eq_right fun h ↦ he (hpar.2 h), er]

/-- **The moves to a target turned once around the torus** differ by the period:
`move_{I → J + 2K} = τ_{2Kh e_μ} move_{I → J}` (`translation_single_mul_mirrorReflection_single`,
`obsReflect_translation_mul`). -/
theorem coordCellMove_add_two_mul (γ : Fin (n + 1) → Matrix s s ℂ) (μ : Fin (n + 1)) (O h : ℤ)
    (I J K : ℕ) (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coordCellMove γ μ O h I (J + 2 * K) F =
      obsTranslate (Pi.single μ (2 * (K : ℤ) * h)) (coordCellMove γ μ O h I J F) := by
  unfold coordCellMove
  have hpar : Even (I + J) ↔ Even (I + (J + 2 * K)) := by
    rw [← add_assoc]
    exact ⟨fun h ↦ h.add (even_two_mul K), fun h ↦ (Nat.even_add.1 h).2 (even_two_mul K)⟩
  have et : (((J + 2 * K : ℕ) : ℤ) - I) * h = ((J : ℤ) - I) * h + 2 * (K : ℤ) * h := by
    push_cast; ring
  have er : O + h * ((I : ℤ) + ((J + 2 * K : ℕ) : ℤ) + 1) =
      O + h * ((I : ℤ) + J + 1) + 2 * (K : ℤ) * h := by push_cast; ring
  by_cases he : Even (I + J)
  · rw [ite_eq_left he, ite_eq_left (hpar.1 he), obsTranslate_obsTranslate, ← Pi.single_add, et]
  · rw [ite_eq_right he, ite_eq_right fun h ↦ he (hpar.2 h), ← obsReflect_translation_mul,
      translation_single_mul_mirrorReflection_single, er]

end CoverMoves

/-! ### The fold of the translate of a cell insertion -/

section CellCopyTranslate

variable {s : Type*} [Fintype s]

/-- **The source's copy as its three moves** (`cellMove` in the order `x₁, x₂, x₃`). -/
theorem coordCellCopy_eq (γ : Fin 3 → Matrix s s ℂ) (O h : Fin 3 → ℤ) {K : Fin 3 → ℕ}
    (κ κ' : ∀ μ, Fin (K μ))
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    coordCellCopy γ O h κ κ' F = coordCellMove γ 2 (O 2) (h 2) (κ 2) (κ' 2)
      (coordCellMove γ 1 (O 1) (h 1) (κ 1) (κ' 1)
        (coordCellMove γ 0 (O 0) (h 0) (κ 0) (κ' 0) F)) := by
  simp only [coordCellCopy, cellMove, Fin.foldl_succ, Fin.foldl_zero]
  rfl

/-- **The rotation of the cells of `x₁`** by `c`: `κ ↦ κ + c e₁` on the brick (indices modulo
`K₀`). -/
def cellRotate {K : Fin 3 → ℕ} [NeZero (K 0)] (c : Fin (K 0)) :
    (∀ μ, Fin (K μ)) ≃ (∀ μ, Fin (K μ)) where
  toFun κ := Function.update κ 0 (κ 0 + c)
  invFun κ := Function.update κ 0 (κ 0 - c)
  left_inv κ := by
    funext μ
    by_cases hμ : μ = 0
    · subst hμ
      simp only [Function.update_self]
      exact add_sub_cancel_right _ _
    · simp [Function.update_of_ne hμ]
  right_inv κ := by
    funext μ
    by_cases hμ : μ = 0
    · subst hμ
      simp only [Function.update_self]
      exact sub_add_cancel _ _
    · simp [Function.update_of_ne hμ]

theorem cellRotate_apply_zero {K : Fin 3 → ℕ} [NeZero (K 0)] (c : Fin (K 0))
    (κ : ∀ μ, Fin (K μ)) : cellRotate c κ 0 = κ 0 + c := by
  simp [cellRotate]

theorem cellRotate_apply_of_ne {K : Fin 3 → ℕ} [NeZero (K 0)] (c : Fin (K 0))
    (κ : ∀ μ, Fin (K μ)) {μ : Fin 3} (hμ : μ ≠ 0) : cellRotate c κ μ = κ μ := by
  simp [cellRotate, Function.update_of_ne hμ]

variable [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] {r : ℝ}

omit [Fintype s] in
/-- **The translate of a cell insertion to the cell with `κ₀ = 0`**: `F ∈ 𝒜(Q_κ)` gives
`τ_{-κ₀ H e₁} F ∈ 𝒜(Q_{κ'})` for `κ'₀ = 0`, `κ'_μ = κ_μ`
(`image_add_realCell_coordFrame_single`). -/
theorem obsTranslate_single_mem_admissible_realCell {O : Fin 3 → ℤ} {H : ℤ} {K : Fin 3 → ℕ}
    {κ₀ κ : ∀ i, Fin (K i)} (h0 : (κ₀ 0 : ℕ) = 0) (h1 : κ₀ 1 = κ 1) (h2 : κ₀ 2 = κ 2) {j : ℕ}
    (hj : (κ 0 : ℕ) = j)
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * H) fun i ↦ ((κ i : ℕ) : ℤ))) :
    obsTranslate (Pi.single 0 (-(j : ℤ) * H)) F ∈
      admissible s r ⊥ (realCell coordFrame O (2 * H) fun i ↦ ((κ₀ i : ℕ) : ℤ)) := by
  subst hj
  have h := obsTranslate_mem_admissible hF (Pi.single 0 (-((κ 0 : ℕ) : ℤ) * H))
  rw [image_add_realCell_coordFrame_single] at h
  convert h using 3
  funext i
  fin_cases i
  · simp [h0]
  · simp [h1]
  · simp [h2]

/-- **The source's copies of the translate of a cell insertion are the translates of the rotated
copies** (QED3.tex 31a47c5 L2025–2030), as read on a quotient `p` with `p(2N₀H e₁) = 0`: for
`F ∈ 𝒜(Q_κ)` and the cell `κ'` with `κ'₀ = 0`, `κ'_μ = κ_μ`,
`ι_p (τ_v F)^{[κ'' ; κ']} = ι_p τ_v F^{[κ'' + κ₀ e₁ ; κ]}`, `v = -κ₀ H e₁`
(`coordCellMove_obsTranslate`, `coordCellMove_add_mul`, `coordCellMove_add_two_mul`,
`quotRead_obsTranslate`). -/
theorem quotRead_coordCellCopy_obsTranslate_single {X : Type*} [AddCommGroup X] [Fintype X]
    [LinearOrder ((X × SignedPerm (Fin 3)) × s)] (hr : r ≠ 0) (p : (Fin 3 → ℤ) →+ X)
    (γ : Fin 3 → Matrix s s ℂ) (O : Fin 3 → ℤ) {H : ℕ} {N : Fin 3 → ℕ} [NeZero (2 * N 0)]
    (hp : p (Pi.single 0 (2 * (N 0 : ℤ) * H)) = 0) {κ₀ κ : ∀ i, Fin (2 * N i)}
    (h0 : (κ₀ 0 : ℕ) = 0) (h1 : κ₀ 1 = κ 1) (h2 : κ₀ 2 = κ 2) {j : ℕ} (hj : (κ 0 : ℕ) = j)
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (κ'' : ∀ i, Fin (2 * N i)) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ₀ κ''
        (obsTranslate (Pi.single 0 (-(j : ℤ) * H)) F)) c =
      quotRead p r (obsTranslate (Pi.single 0 (-(j : ℤ) * H))
        (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ (cellRotate (κ 0) κ'') F)) c := by
  subst hj
  set v : Fin 3 → ℤ := Pi.single 0 (-((κ 0 : ℕ) : ℤ) * H) with hv
  have hv1 : v 1 = 0 := Pi.single_eq_of_ne (by decide) _
  have hv2 : v 2 = 0 := Pi.single_eq_of_ne (by decide) _
  have hO0 : O 0 - 2 * v 0 = O 0 + 2 * (H : ℤ) * ((κ 0 : ℕ) : ℤ) := by
    rw [hv, Pi.single_eq_same]
    ring
  -- the moves of `x₂, x₃` commute with the translations along `e₁`
  have hT : ∀ (v' : Fin 3 → ℤ), v' 1 = 0 → v' 2 = 0 → ∀ (a b c d : ℕ) Y,
      coordCellMove γ 2 (O 2) H a b (coordCellMove γ 1 (O 1) H c d (obsTranslate v' Y)) =
        obsTranslate v' (coordCellMove γ 2 (O 2) H a b (coordCellMove γ 1 (O 1) H c d Y)) := by
    intro v' h1' h2' a b c d Y
    rw [coordCellMove_obsTranslate, h1', mul_zero, sub_zero, coordCellMove_obsTranslate, h2',
      mul_zero, sub_zero]
  have hY := coordCellCopy_mem_admissible (γ := γ) O H κ (cellRotate (κ 0) κ'') hF
  rw [coordCellCopy_eq, coordCellCopy_eq, coordCellMove_obsTranslate, hO0, coordCellMove_add_mul,
    h0, zero_add, hT v hv1 hv2, h1, h2]
  rw [coordCellCopy_eq] at hY
  have hr1 : cellRotate (κ 0) κ'' 1 = κ'' 1 := cellRotate_apply_of_ne _ _ (by decide)
  have hr2 : cellRotate (κ 0) κ'' 2 = κ'' 2 := cellRotate_apply_of_ne _ _ (by decide)
  have hval : ((cellRotate (κ 0) κ'' 0 : Fin (2 * N 0)) : ℕ) =
      ((κ'' 0 : ℕ) + κ 0) % (2 * N 0) := by
    rw [cellRotate_apply_zero, Fin.val_add]
  rw [hr1, hr2] at hY ⊢
  rcases lt_or_ge ((κ'' 0 : ℕ) + κ 0) (2 * N 0) with hlt | hge
  · rw [hval, Nat.mod_eq_of_lt hlt]
  · have hsplit : (κ'' 0 : ℕ) + κ 0 = ((κ'' 0 : ℕ) + κ 0) % (2 * N 0) + 2 * N 0 := by
      have h1' := (κ'' 0).isLt
      have h2' := (κ 0).isLt
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsplit, coordCellMove_add_two_mul, ← hval,
      hT _ (Pi.single_eq_of_ne (by decide) _) (Pi.single_eq_of_ne (by decide) _),
      obsTranslate_obsTranslate, quotRead_obsTranslate hr hY p, quotRead_obsTranslate hr hY p,
      map_add, hp, zero_add]

end CellCopyTranslate

section FoldTranslate

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)
  (hmem : ∀ μ, ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈ Γ)
  (site : Fin 3 → Bool) {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ}
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

include hdvd hmem in
open Classical in
/-- **The source's fold of the translate of a cell insertion** ([QED3] `eq:slab-chessboard-norm`,
QED3.tex 31a47c5 L2036–2044, the independence of the representatives of the cells, L2044, along
`x₁`): on the coordinate torus `ℤ³ ⧸ Γ` (`Γ ⊆ 2mℤ³` coordinatewise, `2m_μ e_μ ∈ Γ`), for the
open cells of width `H` (`m_μ = N_μ H`) at the doubled offsets `O_μ = c₀ + 2u_μ`, any covering
presentation `(τ, β)` with the source's characters `-1`, `F ∈ 𝒜(Q_κ)` and the cell `κ'` with
`κ'₀ = 0`, `κ'_μ = κ_μ`,

  `Z_𝕋[Fold_𝕋 (τ_{-κ₀ H e₁} F)] = Z_𝕋[Fold_𝕋 F]`,

the folds over the cells of the brick through the source's copies `coordCellCopy` from `κ'` and
from `κ`. Proof: the left side is the carrier's functional on `τ_{-u}^* τ_C`
(`chamberFunctional_coordTorusQuot_coverTwist_eq`), its integrand is the translate by
`v = -κ₀ H e₁` of the product of the rotated copies of `F`
(`quotRead_coordCellCopy_obsTranslate_single`, `cellRotate`), translation covariance
(`chamberFunctional_shiftAut`) moves the background to `τ_{v-u}^* τ_C`, whose trivialization is a
sign on each cell of the brick (`exists_coordTorusTrivialization_eq_sign_of_cell`,
`chamberFunctional_prod_coverTwist_eq_quotRead_of_sign`). -/
theorem chamberFunctional_coordTorusQuot_fold_translate (hr : 0 < r) {H : ℕ} {N : Fin 3 → ℕ}
    [NeZero (2 * N 0)] (hm : ∀ μ, m μ = N μ * H) (w : Fin 4 → ℝ) (ρ M : ℝ) {u O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * u μ)
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' Γ y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y μ, β (y + ((2 * m μ : ℕ) : ℤ) • Pi.single μ 1) = -β y)
    {κ₀ κ : ∀ i, Fin (2 * N i)} (h0 : (κ₀ 0 : ℕ) = 0) (h1 : κ₀ 1 = κ 1) (h2 : κ₀ 2 = κ 2)
    {j : ℕ} (hj : (κ 0 : ℕ) = j)
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ))) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk' Γ) β
          (liftRead (QuotientAddGroup.mk' Γ) (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ₀ κ'
            (obsTranslate (Pi.single 0 (-(j : ℤ) * H)) F)) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H κ₀ κ'
              (obsTranslate_single_mem_admissible_realCell h0 h1 h2 hj hF)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk' Γ) β
          (liftRead (QuotientAddGroup.mk' Γ) (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ κ' F) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H κ κ' hF) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) := by
  subst hj
  have hF₀ := obsTranslate_single_mem_admissible_realCell h0 h1 h2 rfl hF
  set v : Fin 3 → ℤ := Pi.single 0 (-((κ 0 : ℕ) : ℤ) * H) with hv
  have hp : QuotientAddGroup.mk' Γ (Pi.single 0 (2 * (N 0 : ℤ) * H)) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have e : (Pi.single 0 (2 * (N 0 : ℤ) * H) : Fin 3 → ℤ) =
        ((2 * m 0 : ℕ) : ℤ) • Pi.single 0 1 := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp [hm 0]
        ring
      · simp [Pi.single_eq_of_ne hi]
    rw [e]
    exact hmem 0
  have hw : ∀ μ, (H : ℤ) ∣ (-v) μ := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      rw [Pi.neg_apply, hv, Pi.single_eq_same]
      exact ⟨(κ 0 : ℕ), by ring⟩
    · rw [Pi.neg_apply, hv, Pi.single_eq_of_ne hμ, neg_zero]
      exact dvd_zero _
  let G : (∀ i, Fin (2 * N i)) → ConfigEven s (QuotientAddGroup.mk' Γ) r := fun κ' q ↦
    ⟨quotRead (QuotientAddGroup.mk' Γ) r (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ κ' F) q,
      quotRead_mem_even (coordCellCopy_mem_admissible O H κ κ' hF) _ q⟩
  have hfac : ∀ κ' : (∀ i : Fin 3, Fin (2 * N i)), (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' Γ) r
      (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ₀ κ' (obsTranslate v F)) q,
      quotRead_mem_even (coordCellCopy_mem_admissible O H κ₀ κ' hF₀) _ q⟩ :
        ConfigEven s (QuotientAddGroup.mk' Γ) r) =
      shiftAut (QuotientAddGroup.mk' Γ v) (G (cellRotate (κ 0) κ')) := fun κ' ↦ funext fun q ↦
    Subtype.ext ((quotRead_coordCellCopy_obsTranslate_single hr.ne' _ γ O hp h0 h1 h2 rfl hF κ'
      q).trans (shiftAut_apply_eq_quotRead hr.ne' _ (coordCellCopy_mem_admissible O H κ _ hF)
        (fun _ ↦ rfl) v q).symm)
  have ha : QuotientAddGroup.mk' Γ v + QuotientAddGroup.mk' Γ (-u) =
      QuotientAddGroup.mk' Γ (-(u + -v)) := by
    rw [← map_add]
    congr 1
    abel
  have key := chamberFunctional_prod_eq_shiftAut_equiv hr γ w ρ M
    (pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
      (∏ ν, axisCoordSeam ν (hdvd ν))) (G₂ := G) (cellRotate (κ 0)) (QuotientAddGroup.mk' Γ v)
      hfac
  rw [← pullbackLinkField_translate_add, ha] at key
  simp only [Finset.prod_apply] at key
  refine (chamberFunctional_coordTorusQuot_coverTwist_eq hdvd site hm w ρ M hO
    (F := fun κ' ↦ coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ₀ κ' (obsTranslate v F))
    (fun κ' ↦ coordCellCopy_mem_admissible O H κ₀ κ' hF₀) hτ hβ).trans
    (key.trans (chamberFunctional_prod_coverTwist_eq_quotRead_of_sign
      (QuotientAddGroup.mk'_surjective Γ) γ w ρ M hτ
      (pullbackLinkField_translate_prod_axisCoordSeam_linkEquiv hdvd (-(u + -v)))
      (fun y g hg ↦ inv_mul_add_of_forall_dvd (L := fun μ ↦ 2 * m μ) hβ
        (coordTorusTrivialization_add_smul_single (-(u + -v))) y g
        fun μ ↦ hdvd μ g ((QuotientAddGroup.eq_zero_iff g).1 hg))
      (fun κ' ↦ coordCellCopy_mem_admissible O H κ κ' hF)
      (fun κ' ↦ exists_coordTorusTrivialization_eq_sign_of_cell hm hO κ' hw)).symm)

end FoldTranslate

end AbelianGauge
