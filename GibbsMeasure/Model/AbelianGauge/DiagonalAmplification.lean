/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateAmplification
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusPlacement
public import GibbsMeasure.Model.AbelianGauge.CoordinateInsertionBound
public import GibbsMeasure.Model.AbelianGauge.CoordinateCoarseGeometry
public import GibbsMeasure.Model.AbelianGauge.CoordinateFoldBound

/-!
# The amplification in two cell structures for an insertion anywhere

thm:diag-amplification (QED3.tex 31a47c5:3313–3378) bounds the tilted functional
`μ_i^t(G) = Z_{D_i}[e^{tV_i} G] / Z_{D_i}[e^{tV_i}]` of an even local integrand `G` in a box at
any location. The source's functional is that of a covering presentation of `D_i` with the
characters `-1` (eq:reg-functional, :776–797, :1506–1507), and the coarse offsets `c'` are
chosen from the location of `G` (eq:diag-coarse-center, :3247–3254). Here the frame of `D_i`
stays at the offsets `(0, 0, -½)` (or `(-1, 0, -½)`, `oddMinus`, for the odd class of `c₀ + c₊`)
and the integrand moves:

* `AbelianGauge.exists_gauge_of_presentations`,
  `AbelianGauge.chamberFunctional_smul_coverTwist_eq_quotRead`,
  `AbelianGauge.chamberFunctional_smul_one_eq_of_presentations`: the change of presentation with
  a scalar factor (the tilt) in front.
* `AbelianGauge.chamberFunctional_smul_quotRead_obsTranslate`,
  `AbelianGauge.chamberFunctional_smul_one_translate`: translation covariance with a scalar
  factor read on the translated field strength.
* `AbelianGauge.diagTorusTrivialization_neg_eq_one_of_frameCell`: the trivialization of the
  translated seam background of `D(n/2, n, n)` is `1` on the sites of every coarse cell of the
  frame of the brick.
* `AbelianGauge.norm_chamberFunctional_arrayTilt_coverTwist_div_le_of_numerator` (**reduction of
  thm:diag-amplification to the numerator bound, for an insertion anywhere and every covering
  presentation**).
* The placement at the frame: `CubicalCochain.CompatibleData.translate`,
  `CubicalCochain.CompatibleData.cube_subset_realCell_frame` (eq:diag-coarse-center, :3247–3254,
  the box in the coarse cell `0` at the coarse origins `(0, 0, -1)` or `(-2, 0, -1)`),
  `AbelianGauge.cube_subset_cube_round`, `AbelianGauge.mem_coordBox_round_of_cellSet_subset`
  (the integer hulls of the real boxes of `G` and of the support of `O`),
  `AbelianGauge.exists_frame_translation` (either offset class of `c₀ + c₊`, at the frame of its
  parity), the translated tilt exponents
  (`mem_frameCell_of_mem_support_tiltTranslate`, `mem_coordBox_of_mem_support_tiltTranslate`),
  `AbelianGauge.CoordinateBound.obsTranslate`.
* Steps of the numerator bound (proved in `DiagonalNumerator`,
  `norm_chamberFunctional_char_diagCopies_le`): the source's copies of the frame
  (`diagCellMoveAff`, `diagCellCopyAff`, the mirror reflections `diagFrameCoverReflect`,
  `diagTorusCellCopy_mem_boxObsEven_and_coordinateBound`: a copy of `G` has the coordinate bound
  of `G` in the copied box, :3225–3231; `diagCellCopyAff_mem_wallGroup`: the copies are coarse
  wall elements, :3255–3268) and the source's coordinate copies as words of the coordinate group
  (`coordCellLetter`, `coordCellCopy_eq_coordWordObs`,
  `coordWordAff_coordCellLetters_mem_wallGroup`; the bridge to `CoordinateBound.norm_fold_le`,
  :3360–3366).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexOrder

namespace AbelianGauge

/-! ### The change of presentation with a scalar factor -/

section Presentation

variable {n : ℕ} {s X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype s]
  [DecidableEq s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

omit [Fintype X] [DecidableEq X] [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **Two covering presentations of one boundary character differ by a gauge**: if
`τ = db`, `τ₀ = db₀` and `b⁻¹ b₀` is invariant under `ker p`, then `b₀ = b · (g ∘ p)` and
`τ₀ = τ · dg` (`exists_eq_mul_comp_of_ker`). -/
theorem exists_gauge_of_presentations {p : (Fin (n + 1) → ℤ) →+ X} (hp : Function.Surjective p)
    {τ τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} {b b₀ : (Fin (n + 1) → ℤ) → Circle}
    (hτ : ∀ v μ, τ (linkEquiv (p v, μ)) = (b v)⁻¹ * b (v + Pi.single μ 1))
    (hτ₀ : ∀ v μ, τ₀ (linkEquiv (p v, μ)) = (b₀ v)⁻¹ * b₀ (v + Pi.single μ 1))
    (hper : ∀ v g, p g = 0 → (b (v + g))⁻¹ * b₀ (v + g) = (b v)⁻¹ * b₀ v) :
    ∃ g : X → Circle, b₀ = (fun v ↦ b v * g (p v)) ∧ τ₀ = τ * gaugeLinkField p g := by
  obtain ⟨g, hg⟩ := exists_eq_mul_comp_of_ker hp b b₀ hper
  refine ⟨g, funext hg, ?_⟩
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  obtain ⟨y, rfl⟩ := hp x
  rw [hτ₀, Pi.mul_apply, hτ, gaugeLinkField_linkEquiv, ← map_add, hg y,
    hg (y + Pi.single ν 1), mul_inv]
  ac_rfl

/-- **The change of presentation with a scalar factor** ([QED3] eq:reg-functional, QED3.tex
31a47c5:776–797, :1506–1507): for covering presentations `(τ, b)`, `(τ₀, b₀)` of one boundary
character, `F ∈ 𝒜(U)` with `b₀ = 1` on the fermion sites of `U`, and any scalar function `f` of
the configuration, `Z_τ[f · coverTwist_b F] = Z_{τ₀}[f · ι F]`
(`chamberFunctional_coverTwist_mul_gauge`, `coverTwist_liftRead_eq_quotRead`). -/
theorem chamberFunctional_smul_coverTwist_eq_quotRead {p : (Fin (n + 1) → ℤ) →+ X}
    (hp : Function.Surjective p) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {r : ℝ} {τ τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle}
    {b b₀ : (Fin (n + 1) → ℤ) → Circle}
    (hτ : ∀ v μ, τ (linkEquiv (p v, μ)) = (b v)⁻¹ * b (v + Pi.single μ 1))
    (hτ₀ : ∀ v μ, τ₀ (linkEquiv (p v, μ)) = (b₀ v)⁻¹ * b₀ (v + Pi.single μ 1))
    (hper : ∀ v g, p g = 0 → (b (v + g))⁻¹ * b₀ (v + g) = (b v)⁻¹ * b₀ v)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (hb₀ : ∀ v, cube (intVec v) (1 / 2) ⊆ U → b₀ v = 1)
    (f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ f c • coverTwist p b (liftRead p F c)) =
      chamberFunctional p γ w ρ M τ₀ r (fun c ↦ f c • quotRead p r F c) := by
  obtain ⟨g, hbg, hτg⟩ := exists_gauge_of_presentations hp hτ hτ₀ hper
  have hL := chamberFunctional_coverTwist_mul_gauge p γ w ρ M τ b g r
    (fun c ↦ f c • liftRead p F c)
  rw [← hbg, ← hτg] at hL
  simp only [map_smul] at hL
  refine hL.symm.trans (congrArg (chamberFunctional p γ w ρ M τ₀ r) (funext fun c ↦ ?_))
  rw [coverTwist_liftRead_eq_quotRead p hb₀ hF c]

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **A scalar integrand does not see the presentation**: `Z_τ[f · 1] = Z_{τ₀}[f · 1]` for
covering presentations of one boundary character (gauge invariance). -/
theorem chamberFunctional_smul_one_eq_of_presentations {p : (Fin (n + 1) → ℤ) →+ X}
    (hp : Function.Surjective p) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {r : ℝ} {τ τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle}
    {b b₀ : (Fin (n + 1) → ℤ) → Circle}
    (hτ : ∀ v μ, τ (linkEquiv (p v, μ)) = (b v)⁻¹ * b (v + Pi.single μ 1))
    (hτ₀ : ∀ v μ, τ₀ (linkEquiv (p v, μ)) = (b₀ v)⁻¹ * b₀ (v + Pi.single μ 1))
    (hper : ∀ v g, p g = 0 → (b (v + g))⁻¹ * b₀ (v + g) = (b v)⁻¹ * b₀ v)
    (f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ f c • 1) =
      chamberFunctional p γ w ρ M τ₀ r (fun c ↦ f c • 1) := by
  obtain ⟨g, hbg, hτg⟩ := exists_gauge_of_presentations hp hτ hτ₀ hper
  have hL := chamberFunctional_coverTwist_mul_gauge p γ w ρ M τ b g r
    (fun c ↦ f c • (1 : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)))
  rw [← hbg, ← hτg] at hL
  simp only [map_smul, map_one] at hL
  exact hL.symm

end Presentation

/-! ### Translation covariance with a scalar factor -/

section Translate

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
  [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [DecidableEq ((Fin (n + 1) → ℤ) ⧸ Γ)]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)]

/-- **Translation covariance with a scalar factor**: if `f'` is `f` read on the translated field
strength, `Z_τ[f'(F) · ι(τ_v G)] = Z_{τ_v^* τ}[f(F) · ι G]` (`chamberFunctional_shiftAut`,
`shiftAut_bosonIns_eq_torusPull`, `mk_quotRead_obsTranslate`). -/
theorem chamberFunctional_smul_quotRead_obsTranslate
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r)
    (v : Fin (n + 1) → ℤ) (f f' : (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 2 → ℝ) → ℂ)
    (hf : ∀ F, f' F = f (torusPull Γ (translation v) (translation_right_smul_mem _ v) 2 F))
    {Γ' : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ admissible s r Γ' U) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r (fun c ↦
        f' (fieldStrength _ r 1 c) • quotRead (QuotientAddGroup.mk' Γ) r (obsTranslate v G) c) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1))
          (QuotientAddGroup.mk' Γ v)) τ) r (fun c ↦
        f (fieldStrength _ r 1 c) • quotRead (QuotientAddGroup.mk' Γ) r G c) := by
  have key := chamberFunctional_shiftAut γ w ρ M τ hr (QuotientAddGroup.mk' Γ v)
    (bosonIns s (QuotientAddGroup.mk' Γ) r f *
      fun u ↦ ⟨quotRead (QuotientAddGroup.mk' Γ) r G u, quotRead_mem_even hG _ u⟩)
  rw [map_mul, shiftAut_bosonIns_eq_torusPull, ← mk_quotRead_obsTranslate hr.ne' hG] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
    funext c
    rw [Pi.mul_apply, Subalgebra.coe_mul, bosonIns_apply, ← Algebra.smul_def, hf]
  · congr 1

/-- **Translation covariance of a scalar integrand**: if `f'` is `f` read on the translated field
strength, `Z_τ[f'(F) · 1] = Z_{τ_v^* τ}[f(F) · 1]`. -/
theorem chamberFunctional_smul_one_translate (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r)
    (v : Fin (n + 1) → ℤ) (f f' : (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 2 → ℝ) → ℂ)
    (hf : ∀ F, f' F = f (torusPull Γ (translation v) (translation_right_smul_mem _ v) 2 F)) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r (fun c ↦
        f' (fieldStrength _ r 1 c) • 1) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1))
          (QuotientAddGroup.mk' Γ v)) τ) r (fun c ↦ f (fieldStrength _ r 1 c) • 1) := by
  have key := chamberFunctional_shiftAut γ w ρ M τ hr (QuotientAddGroup.mk' Γ v)
    (bosonIns s (QuotientAddGroup.mk' Γ) r f)
  rw [shiftAut_bosonIns_eq_torusPull] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
    funext c
    rw [bosonIns_apply, Algebra.algebraMap_eq_smul_one, hf]
  · congr 1
    funext c
    rw [bosonIns_apply, Algebra.algebraMap_eq_smul_one]

end Translate

/-! ### The trivialization of the translated seam background on the frame cells -/

/-- **The trivialization of the translated seam background of `D(n/2, n, n)` on the frame
cells**: if the cube of the site `y + v` lies in a coarse cell `κ₀` of the frame (offsets
`(0, 0, -½)` or, `oddMinus`, `(-1, 0, -½)`, width `H`, `k' = N₀H`, `2k' = N₁H`, `k' = N₂H`,
`κ₀ᵢ < 2Nᵢ`), then
`diagTorusTrivialization k' (2k') k' (-v) y = 1`: the heights of `y + v` lie in the fundamental
box `[0, 2k') × [0, 4k') × [0, 2k')`. -/
theorem diagTorusTrivialization_neg_eq_one_of_frameCell {k' H : ℕ} {N : Fin 3 → ℕ}
    {oddMinus : Bool} (ha : k' = N 0 * H) (hb : 2 * k' = N 1 * H) (hm : k' = N 2 * H)
    (κ₀ : ∀ i, Fin (2 * N i)) {y v : Fin 3 → ℤ} (hy : cube (intVec (y + v)) (1 / 2) ⊆
      realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
        fun i ↦ ((κ₀ i : ℕ) : ℤ)) :
    diagTorusTrivialization k' (2 * k') k' (-v) y = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lt_of_cube_subset_realCell_diagFrame hy
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_add, Pi.add_apply] at h1 h2 h3 h4 h5 h6
  have hc0 : -2 ≤ (bif oddMinus then (-2 : ℤ) else 0) ∧ (bif oddMinus then (-2 : ℤ) else 0) ≤ 0 :=
    by cases oddMinus <;> simp
  generalize (bif oddMinus then (-2 : ℤ) else 0) = c0 at h1 h2 hc0
  obtain ⟨hc0, hc0'⟩ := hc0
  have k0 : ((κ₀ 0 : ℕ) : ℤ) + 1 ≤ 2 * N 0 := by have := (κ₀ 0).isLt; omega
  have k1 : ((κ₀ 1 : ℕ) : ℤ) + 1 ≤ 2 * N 1 := by have := (κ₀ 1).isLt; omega
  have k2 : ((κ₀ 2 : ℕ) : ℤ) + 1 ≤ 2 * N 2 := by have := (κ₀ 2).isLt; omega
  have hH : (0 : ℤ) ≤ H := by positivity
  have hB0 : 2 * (H : ℤ) * (((κ₀ 0 : ℕ) : ℤ) + 1) ≤ 2 * (2 * k') := by
    have : (k' : ℤ) = N 0 * H := by exact_mod_cast ha
    rw [this]; nlinarith
  have hB1 : 2 * (H : ℤ) * (((κ₀ 1 : ℕ) : ℤ) + 1) ≤ 2 * (2 * (2 * k')) := by
    have : (2 * k' : ℤ) = N 1 * H := by exact_mod_cast hb
    rw [this]; nlinarith
  have hB2 : 2 * (H : ℤ) * (((κ₀ 2 : ℕ) : ℤ) + 1) ≤ 2 * (2 * k') := by
    have : (k' : ℤ) = N 2 * H := by exact_mod_cast hm
    rw [this]; nlinarith
  have hP0 : 0 ≤ 2 * (H : ℤ) * ((κ₀ 0 : ℕ) : ℤ) := by positivity
  have hP1 : 0 ≤ 2 * (H : ℤ) * ((κ₀ 1 : ℕ) : ℤ) := by positivity
  have hP2 : 0 ≤ 2 * (H : ℤ) * ((κ₀ 2 : ℕ) : ℤ) := by positivity
  have e0 : ((y - -v) 0 - (y - -v) 1) / ((2 * k' : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply, Pi.neg_apply] <;>
      push_cast <;> linarith
  have e1 : ((y - -v) 0 + (y - -v) 1) / ((2 * (2 * k') : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply, Pi.neg_apply] <;>
      push_cast <;> linarith
  have e2 : (y - -v) 2 / ((2 * k' : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply, Pi.neg_apply] <;>
      push_cast <;> linarith
  rw [diagTorusTrivialization, e0, e1, e2, add_zero, add_zero, _root_.zpow_zero]

/-! ### The reduction for an insertion anywhere -/

/-- Every set embeds in the trivial period group. -/
theorem embeds_bot (S : Set (Fin 3 → ℝ)) : Embeds (⊥ : AddSubgroup (Fin 3 → ℤ)) S :=
  fun _ hγ h0 ↦ absurd ((AddSubgroup.mem_bot).1 hγ) h0

/-- **The translate of an even local observable of a box is admissible in every set containing
the translated box**. -/
theorem obsTranslate_mem_admissible_of_cube
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {z : Fin 3 → ℝ} {R : ℝ}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R) {v : Fin 3 → ℤ} {U : Set (Fin 3 → ℝ)}
    (hcube : cube (z + intVec v) R ⊆ U) :
    obsTranslate v G ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ U :=
  mem_admissible_of_mem_boxObsEven (obsTranslate_mem_boxObsEven hG v) hcube (embeds_bot _)

section Anywhere

variable {k' : ℕ} {N : Fin 3 → ℕ} {h k : ℕ} {A A₁ : Fin 3 → ℤ} {oddMinus : Bool} {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [Fintype (torusWallGroup diagFrame A (2 * h)
    ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
  [Fintype (torusWallGroup diagFrame A₁ (2 * h)
    ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)])]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

open Classical in
/-- **Reduction of [QED3, thm:diag-amplification] to its numerator bound, for an insertion
anywhere and every covering presentation** (QED3.tex 31a47c5:3313–3378; NOT the source
statement: the numerator bound `hnum`, the display :3367–3371, is a premise; it is proved at the
frame by `norm_chamberFunctional_char_diagCopies_le`, DiagonalNumerator). On
`D = D(n/2, n, n)`, `n = 2k' ≥ 8`, in ANY covering presentation `(τ, b)` with the source's
characters `-1` (the source's functional, eq:reg-functional :776–797), with the fine diagonal
cells `(diagFrame, A, 2h)` and the whole-torus array tilt `V` of `O` (exponents in the base fine
cell), let `G ∈ 𝒢^{ev}(B)`, `B = cube z R`, and let a translation `v` carry `B` into a coarse cell
`κ₀` of width `H = kh` of the frame (offsets `(0, 0, -½)` or, `oddMinus`, `(-1, 0, -½)`; the
source's choice of the coarse offsets `c'` from the location of `G`, eq:diag-coarse-center
:3247–3254, made by moving `G` instead) with `A + 2 ℓ(v) ≡ (0, 0, -1)` (or `(-2, 0, -1)`)
`mod 2h`. If the numerator bound holds for the translated
data (`τ_v G`, the array tilt of the translated cells `A + 2ℓ(v)` and exponents), then

  `|Z_τ[e^{tV} G] / Z_τ[e^{tV}]| ≤ C exp(2t|O|₁k³ + |Q|k³Δ(n))`,  `|Q| = h³/2`.

Proof: the change of presentation to the reference `τ_v^* τ_D` with the trivialization
`diagTorusTrivialization (-v)`, `1` on the translated box
(`chamberFunctional_smul_coverTwist_eq_quotRead`,
`diagTorusTrivialization_neg_eq_one_of_frameCell`),
translation covariance (`chamberFunctional_smul_quotRead_obsTranslate`,
`exp_lift_arrayTilt_torusPull_translation`), and the reduction at the frame
(`norm_chamberFunctional_arrayTilt_quotRead_div_le_of_numerator`, `l1Norm_tiltTranslate`). -/
theorem norm_chamberFunctional_arrayTilt_coverTwist_div_le_of_numerator [NeZero k']
    [∀ i, NeZero (N i)] (hh : h ≠ 0) (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (ha : k' = N 0 * H) (hb : 2 * k' = N 1 * H) (hm : k' = N 2 * H) (h4 : 4 ≤ k')
    (v : Fin 3 → ℤ) (hA₁ : ∀ a, A₁ a = A a + 2 * dotInt (diagFrame a) v)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A₁ i)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {t : ℝ} (ht : 0 ≤ t) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    (hr : 0 < r)
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {z : Fin 3 → ℝ} {R : ℝ}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R) (κ₀ : ∀ i, Fin (2 * N i))
    (hcube : cube (z + intVec v) R ⊆ realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1]
      (2 * (H : ℤ)) fun i ↦ ((κ₀ i : ℕ) : ℤ))
    {C : ℝ} (hC : 0 ≤ C)
    (Y : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ ((((((Fin 3 → ℤ) ⧸
        diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
    (hY : ∀ c, Y c = ((∏ κ : ∀ i, Fin (2 * N i),
      ⟨quotRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ))) r (diagTorusCellCopy H false oddMinus 0
        (fun i ↦ ((κ₀ i : ℕ) : ℤ)) (fun i ↦ ((κ i : ℕ) : ℤ)) (obsTranslate v G)) c,
        quotRead_mem_even (diagTorusCellCopy_frame_mem_admissible
          (obsTranslate_mem_admissible_of_cube hG hcube) _) _ c⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))
    (hnum : ∀ β ∈ AddSubmonoid.closure ((arrayTilt diagFrame A₁ (2 * h)
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2
          (tiltTranslate v 2 cO)).coeff.support :
          Set (CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) (Fin 3) 2 →₀ ℝ)),
      ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r (fun c ↦
            char β (fieldStrength _ r 1 c) • Y c)‖ : ℝ) : ℂ) ≤
        (C : ℂ) ^ (∏ i, (2 * N i)) * chamberFunctional (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (axisCoordSeam 1 (coordTorus_dvd_one k' (2 * k')) *
            axisCoordSeam 2 (coordTorus_dvd_two k' (2 * k')) *
            axisCoordSeam 0 (coordTorus_dvd_zero k' (2 * k'))) r 1)
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {bD : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1))
    (hbD : ∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
            (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
              ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) G c)) /
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
            (fieldStrength _ r 1 c) • 1)‖ ≤
      C * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
        (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r
          ![2 * k' / 2, 2 * (2 * k'), 2 * k'] -
          cubicPressure pauli w ρ M r ![2 * k', 2 * k', 2 * k'])) := by
  have _ : NeZero (2 * k') := ⟨by have := NeZero.ne k'; omega⟩
  -- the reference presentation `τ_v^* τ_D`, trivialized by `b₀ = diagTorusTrivialization (-v)`
  have hτ₀ : ∀ y ν, pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))
        (Pi.single μ 1))
      (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) v))
      (diagTorusBackground k' (2 * k') (2 * k') 1 1 1)
      (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ)) y, ν)) =
      (diagTorusTrivialization k' (2 * k') k' (-v) y)⁻¹ *
        diagTorusTrivialization k' (2 * k') k' (-v) (y + Pi.single ν 1) := fun y ν ↦ by
    have e := pullbackLinkField_translate_diagTorusBackground_linkEquiv k' (2 * k') k' (-v) y ν
    rwa [neg_neg] at e
  have hper : ∀ y g, QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) g = 0 → (bD (y + g))⁻¹ * diagTorusTrivialization k' (2 * k') k' (-v)
        (y + g) = (bD y)⁻¹ * diagTorusTrivialization k' (2 * k') k' (-v) y := fun y g hg ↦
    inv_mul_add_diagTorus hbD (fun z ↦ ⟨diagTorusTrivialization_add_diag k' (2 * k') k' (-v) z,
      diagTorusTrivialization_add_antidiag k' (2 * k') k' (-v) z,
      diagTorusTrivialization_add_axis k' (2 * k') k' (-v) z⟩) y g
      ((QuotientAddGroup.eq_zero_iff g).1 hg)
  have hGad : G ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (cube z R) :=
    mem_admissible_of_mem_boxObsEven hG subset_rfl (embeds_bot _)
  have hb₀ : ∀ y, cube (intVec y) (1 / 2) ⊆ cube z R →
      diagTorusTrivialization k' (2 * k') k' (-v) y = 1 := fun y hy ↦ by
    have h1 : cube (intVec (y + v)) (1 / 2) ⊆ cube (z + intVec v) R := by
      rw [intVec_add, cube_add, cube_add]
      exact Set.image_mono hy
    exact diagTorusTrivialization_neg_eq_one_of_frameCell ha hb hm κ₀ (h1.trans hcube)
  have e1 := chamberFunctional_smul_coverTwist_eq_quotRead
    (QuotientAddGroup.mk'_surjective _) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    hτ hτ₀ hper hGad hb₀ (fun c ↦ NormedSpace.exp ((t : ℂ) •
      AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
        (fieldStrength _ r 1 c))
  have e2 := chamberFunctional_smul_one_eq_of_presentations
    (QuotientAddGroup.mk'_surjective _) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    hτ hτ₀ hper (fun c ↦ NormedSpace.exp ((t : ℂ) •
      AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
        (fieldStrength _ r 1 c))
  -- the translation to the frame
  have hf : ∀ F, NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
      (arrayTilt diagFrame A₁ (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ),
        ((2 * k' : ℕ) : ℤ)] 2 (tiltTranslate v 2 cO))) F =
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
        (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ),
          ((2 * k' : ℕ) : ℤ)] 2 cO)) (torusPull _ (translation v)
            (translation_right_smul_mem _ v) 2 F) := fun F ↦
    (exp_lift_arrayTilt_torusPull_translation hA₁ cO t F).symm
  have e3 := chamberFunctional_smul_quotRead_obsTranslate
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) hr v _ _ hf hGad
  have e4 := chamberFunctional_smul_one_translate
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) hr v _ _ hf
  -- the reduction at the frame
  have hsupp₁ : ∀ β ∈ (tiltTranslate v 2 cO).coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame A₁ (2 * h) 0 2 := fun β hβ c hc ↦ by
    obtain ⟨β₀, hβ₀, rfl⟩ := mem_support_tiltTranslate hβ
    obtain ⟨c₀, hc₀, rfl⟩ := mem_support_equivMapDomain_cellEquiv hc
    exact mapsTo_cellEquiv_translation_frameCell hA₁ 0 2 (hsupp β₀ hβ₀ c₀ hc₀)
  have key := norm_chamberFunctional_arrayTilt_quotRead_div_le_of_numerator (A := A₁)
    hh hk hH ha hb hm h4 hA (tiltTranslate v 2 cO)
    (O := fun F ↦ O (fieldPull (translation v) 2 F))
    (fun F ↦ (lift_tiltTranslate v 2 cO F).trans (hO _)) hsupp₁ ht hw hρ M hr κ₀
    (obsTranslate_mem_admissible_of_cube hG hcube) hC Y hY hnum
  rw [l1Norm_tiltTranslate] at key
  exact (congrArg (fun z ↦ ‖z‖) (congrArg₂ (· / ·) (e1.trans e3.symm)
    (e2.trans e4.symm))).trans_le key

end Anywhere

end AbelianGauge

/-! ### The placement of the box at the frame -/

namespace CubicalCochain.CompatibleData

variable {A : Fin 3 → ℤ} {h : ℕ} {L r rO : ℤ} {y yO A' t o tO : Fin 3 → ℤ}

/-- **The compatible data are translation covariant**: translating the box and the source box by
`v`, the fine and coarse origins by the doubled heights `2ℓ(v)` and the coordinate origins by
`2v` keeps the offsets `t`, `t_O`. -/
theorem translate (hD : CompatibleData A h L r rO y yO A' t o tO) (v : Fin 3 → ℤ) :
    CompatibleData (fun a ↦ A a + 2 * dotInt (diagFrame a) v) h L r rO (y + v) (yO + v)
      (fun a ↦ A' a + 2 * dotInt (diagFrame a) v) t (fun μ ↦ o μ + 2 * v μ) tO where
  aligned a := by
    have e : A' a + 2 * dotInt (diagFrame a) v - (A a + 2 * dotInt (diagFrame a) v) =
        A' a - A a := by ring
    rw [e]
    exact hD.aligned a
  even_zero := hD.even_zero.add (dvd_mul_right 2 _)
  even_one := hD.even_one.add (dvd_mul_right 2 _)
  offset_zero := by
    have e := hD.offset_zero
    rw [dotInt_diagFrame_zero]
    simp only [Pi.add_apply]
    linarith
  offset_one := by
    have e := hD.offset_one
    rw [dotInt_diagFrame_one]
    simp only [Pi.add_apply]
    linarith
  offset_two := by
    have e := hD.offset_two
    rw [dotInt_diagFrame_two]
    simp only [Pi.add_apply]
    linarith
  range_zero := hD.range_zero
  range_one := hD.range_one
  range_two := hD.range_two
  odd μ := (hD.odd μ).add_even (even_two_mul _)
  lower μ := by
    have e := hD.lower μ
    simp only [Pi.add_apply]
    linarith
  upper μ := by
    have e := hD.upper μ
    simp only [Pi.add_apply]
    linarith
  fine_zero := by
    have e := hD.fine_zero
    rw [dotInt_diagFrame_zero]
    simp only [Pi.add_apply]
    linarith
  fine_one := by
    have e := hD.fine_one
    rw [dotInt_diagFrame_one]
    simp only [Pi.add_apply]
    linarith
  fine_two := by
    have e := hD.fine_two
    rw [dotInt_diagFrame_two]
    simp only [Pi.add_apply]
    linarith
  avoid μ ρ hρ u hu1 hu2 := by
    have e : o μ + 2 * v μ - (2 * ((yO + v) μ + ρ) + 2 * u + 1) =
        o μ - (2 * (yO μ + ρ) + 2 * u + 1) := by
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact hD.avoid μ ρ hρ u hu1 hu2

/-- **At the coarse origins `(0, 0, -1)` (or `(-2, 0, -1)`, `oddMinus`) the box lies in the coarse
cell `0` of width `H`** (the margins `2L`, `4L`, `L` of eq:diag-coarse-center, QED3.tex
31a47c5:3249–3254, with `16L ≤ H`): the real cube of radius `r` about `y` lies in the open cell `0`
of `(diagFrame, (0, 0, -1), 2H)` (or `(diagFrame, (-2, 0, -1), 2H)`). -/
theorem cube_subset_realCell_frame {oddMinus : Bool}
    (hD : CompatibleData A h L r rO y yO ![bif oddMinus then -2 else 0, 0, -1] t o tO)
    (hh : 0 < h) (hr : 0 ≤ r) (hL : 2 * r + 6 * h ≤ L + 2) {H : ℤ} (hH : 16 * L ≤ H) :
    cube (intVec y) (r : ℝ) ⊆
      realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * H) 0 := by
  intro x hx a
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  have h2 := abs_le.1 (hx 2)
  have e0 := hD.offset_zero
  have e1 := hD.offset_one
  have e2 := hD.offset_two
  have t0 := hD.range_zero
  have t1 := hD.range_one
  have t2 := hD.range_two
  obtain ⟨c0, hc0, hc0'⟩ : ∃ c0 : ℤ, (bif oddMinus then (-2 : ℤ) else 0) = c0 ∧
      (-2 ≤ c0 ∧ c0 ≤ 0) := ⟨_, rfl, by cases oddMinus <;> simp⟩
  have hfr : (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) = ![c0, 0, -1] := by rw [hc0]
  rw [hfr] at e0 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sub_zero] at e0 e1 e2
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have E0 : (2 * (y 0 - y 1) : ℝ) = 2 * (2 * L + t 0) + c0 := by
    have : 2 * (y 0 - y 1) = 2 * (2 * L + t 0) + c0 := by linarith
    exact_mod_cast this
  have C0 : (-2 : ℝ) ≤ c0 ∧ (c0 : ℝ) ≤ 0 := ⟨by exact_mod_cast hc0'.1, by exact_mod_cast hc0'.2⟩
  have E1 : (2 * (y 0 + y 1) : ℝ) = 2 * (4 * L + t 1) := by exact_mod_cast e1
  have E2 : (2 * y 2 + 1 : ℝ) = 2 * L + t 2 := by
    have : 2 * y 2 + 1 = 2 * L + t 2 := by linarith
    exact_mod_cast this
  have T0 : (0 : ℝ) ≤ t 0 ∧ (t 0 : ℝ) < h := by exact_mod_cast t0
  have T1 : (0 : ℝ) ≤ t 1 ∧ (t 1 : ℝ) < h := by exact_mod_cast t1
  have T2 : (0 : ℝ) ≤ t 2 ∧ (t 2 : ℝ) < 2 * h := by exact_mod_cast t2
  have HL : (2 * r + 6 * h : ℝ) ≤ L + 2 := by exact_mod_cast hL
  have HH : (16 * L : ℝ) ≤ H := by exact_mod_cast hH
  have Hh : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have Hr : (0 : ℝ) ≤ r := by exact_mod_cast hr
  simp only [intVec] at h0 h1 h2
  fin_cases a <;>
    simp [realDot, diagFrame, diagonalNormal, antidiagonalNormal, Fin.sum_univ_three,
      Pi.single_apply] <;> constructor <;> nlinarith

end CubicalCochain.CompatibleData

namespace AbelianGauge

/-- **An integer centre for a real box**: `cube z R ⊆ cube (round z) ⌈R + ½⌉`; the integer radius
`⌈R + ½⌉ < R + 3/2` keeps `2⌈R + ½⌉ + 6h ≤ L + 2` whenever `2R + 6h ≤ L` (eq:diag-coarse-widths,
`CubicalCochain.exists_compatibleData`). -/
theorem cube_subset_cube_round (z : Fin 3 → ℝ) (R : ℝ) :
    cube z R ⊆ cube (intVec fun i ↦ round (z i)) ((⌈R + 1 / 2⌉ : ℤ) : ℝ) := by
  intro x hx i
  have h1 := hx i
  have h2 := abs_sub_round (z i)
  have h3 : R + 1 / 2 ≤ (⌈R + 1 / 2⌉ : ℝ) := Int.le_ceil _
  simp only [intVec]
  calc |x i - (round (z i) : ℝ)| = |(x i - z i) + (z i - round (z i))| := by ring_nf
    _ ≤ |x i - z i| + |z i - round (z i)| := abs_add_le _ _
    _ ≤ R + 1 / 2 := add_le_add h1 h2
    _ ≤ ((⌈R + 1 / 2⌉ : ℤ) : ℝ) := h3

/-- **The integer cell box of a real box**: a cell of `y + [-ρ, ρ]³` lies in the open cell box of
doubled radius `2ρ' + 1` about `round y` for every integer `ρ' ≥ ⌈ρ⌉`
(`cellsIn_cube_eq_boxCells`: its cells are those of `∏_μ [⌈y_μ - ρ⌉, ⌊y_μ + ρ⌋]`). -/
theorem mem_coordBox_round_of_cellSet_subset {y : Fin 3 → ℝ} {ρ : ℝ} {ρ' : ℤ} (hρ : ⌈ρ⌉ ≤ ρ')
    {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k} (hc : cellSet c ⊆ cube y ρ) :
    c ∈ coordBox (fun i ↦ round (y i)) (2 * ρ' + 1) k := by
  have hc' : c ∈ cellsIn (cube y ρ) k := hc
  rw [cellsIn_cube_eq_boxCells] at hc'
  have h3 : ρ ≤ (ρ' : ℝ) := (Int.le_ceil ρ).trans (by exact_mod_cast hρ)
  refine boxCells_mono (fun μ ↦ ?_) (fun μ ↦ ?_) hc'
  · have h1 := abs_le.1 (abs_sub_round (y μ))
    have h2 := Int.le_ceil (y μ - ρ)
    have h4 : ((round (y μ) - ρ' : ℤ) : ℝ) < ((⌈y μ - ρ⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [h1.1, h1.2]
    have h5 := Int.cast_lt.1 h4
    change 2 * round (y μ) - (2 * ρ' + 1) ≤ 2 * ⌈y μ - ρ⌉ - 1
    omega
  · have h1 := abs_le.1 (abs_sub_round (y μ))
    have h2 := Int.floor_le (y μ + ρ)
    have h4 : ((⌊y μ + ρ⌋ : ℤ) : ℝ) < ((round (y μ) + ρ' + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [h1.1, h1.2]
    have h5 := Int.cast_lt.1 h4
    change 2 * ⌊y μ + ρ⌋ + 1 ≤ 2 * round (y μ) + (2 * ρ' + 1)
    omega

/-- **The frame translation exists** (the coarse offsets `c'` of eq:diag-coarse-center moved to the
frame `(0, 0, -½)`, or `(-1, 0, -½)` for `oddMinus`): for fine doubled origins `A` with `A₀, A₁`
even, `A₂` odd (the source's `c₀, c₊ ∈ ℤ`, `c₃ ∈ ℤ + ½`, QED3.tex 31a47c5:2719–2720) and
`A₀/2 + A₁/2 + [oddMinus]` even, an even width `h`, and coarse origins `A' ≡ A mod 2h` with
`A'₀, A'₁` even, some translation `v` moves `A'` to the frame:
`A' + 2ℓ(v) = (0, 0, -1)` (or `(-2, 0, -1)`). -/
theorem exists_frame_translation {A A' : Fin 3 → ℤ} {h : ℕ} (heven : Even h) {oddMinus : Bool}
    (hal : ∀ a, 2 * (h : ℤ) ∣ A' a - A a) (h0 : 2 ∣ A' 0) (h1 : 2 ∣ A' 1) (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (hpar : Even (A 0 / 2 + A 1 / 2 + bif oddMinus then 1 else 0)) :
    ∃ v : Fin 3 → ℤ, ∀ a, A' a + 2 * dotInt (diagFrame a) v =
      (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) a := by
  obtain ⟨e, he⟩ := heven
  obtain ⟨j₀, hj₀⟩ := hal 0
  obtain ⟨j₁, hj₁⟩ := hal 1
  obtain ⟨j₂, hj₂⟩ := hal 2
  have k₀ : A' 0 - A 0 = 4 * ((e : ℤ) * j₀) := by rw [hj₀, he]; push_cast; ring
  have k₁ : A' 1 - A 1 = 4 * ((e : ℤ) * j₁) := by rw [hj₁, he]; push_cast; ring
  have k₂ : A' 2 - A 2 = 4 * ((e : ℤ) * j₂) := by rw [hj₂, he]; push_cast; ring
  generalize (e : ℤ) * j₀ = p₀ at k₀
  generalize (e : ℤ) * j₁ = p₁ at k₁
  generalize (e : ℤ) * j₂ = p₂ at k₂
  obtain ⟨b₀, hb₀⟩ := h0
  obtain ⟨b₁, hb₁⟩ := h1
  obtain ⟨c₀, hc₀⟩ := hA0
  obtain ⟨c₁, hc₁⟩ := hA1
  obtain ⟨c₂, hc₂⟩ := hA2
  obtain ⟨m, hm⟩ := hpar
  cases oddMinus
  · refine ⟨![-(b₀ + b₁) / 2, (b₀ - b₁) / 2, -(A' 2 + 1) / 2], fun a ↦ ?_⟩
    simp only [Bool.cond_false, add_zero] at hm
    fin_cases a <;>
      simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two] <;> omega
  · refine ⟨![(-1 - b₀ - b₁) / 2, (1 + b₀ - b₁) / 2, -(A' 2 + 1) / 2], fun a ↦ ?_⟩
    simp only [Bool.cond_true] at hm
    fin_cases a <;>
      simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two] <;> omega


/-- **The translated exponents live in the translated base cell**: the exponents of
`tiltTranslate v cO` live in the base fine cell of `(diagFrame, A + 2ℓ(v), 2h)` when those of `cO`
live in that of `(diagFrame, A, 2h)`. -/
theorem mem_frameCell_of_mem_support_tiltTranslate {A A₁ v : Fin 3 → ℤ} {h : ℕ}
    (hA₁ : ∀ a, A₁ a = A a + 2 * dotInt (diagFrame a) v)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) :
    ∀ β ∈ (tiltTranslate v 2 cO).coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame A₁ (2 * h) 0 2 := fun β hβ c hc ↦ by
  obtain ⟨β₀, hβ₀, rfl⟩ := mem_support_tiltTranslate hβ
  obtain ⟨c₀, hc₀, rfl⟩ := mem_support_equivMapDomain_cellEquiv hc
  exact mapsTo_cellEquiv_translation_frameCell hA₁ 0 2 (hsupp β₀ hβ₀ c₀ hc₀)

/-- **The translated exponents live in the translated source box**: if the exponents of `cO` live
on the cells of the box of doubled radius `R` about `y_O`, those of `tiltTranslate v cO` live on
the box about `y_O + v`. -/
theorem mem_coordBox_of_mem_support_tiltTranslate {yO v : Fin 3 → ℤ} {R : ℤ}
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ coordBox yO R 2) :
    ∀ β ∈ (tiltTranslate v 2 cO).coeff.support, ∀ c ∈ β.support,
      c ∈ coordBox (yO + v) R 2 := fun β hβ c hc ↦ by
  obtain ⟨β₀, hβ₀, rfl⟩ := mem_support_tiltTranslate hβ
  obtain ⟨c₀, hc₀, rfl⟩ := mem_support_equivMapDomain_cellEquiv hc
  have e : AffineSignedPerm.cellEquiv (translation v) 2 = cubicalCellEquiv
      (isometry (Equiv.refl (Fin 3)) 1 v) (Equiv.refl (Fin 3)) 1 (unitStep (Fin 3)) 2 := by
    rw [AffineSignedPerm.cellEquiv, dirs_translation, signs_translation,
      translationPart_translation]
  have hy : isometry (Equiv.refl (Fin 3)) 1 v yO = yO + v := by
    funext i
    simp [isometry_apply, signedPerm_apply]
  rw [e, ← hy]
  exact mapsTo_coordBox (Equiv.refl _) 1 v yO R 2 (hsupp β₀ hβ₀ c₀ hc₀)

/-- **The coordinate bound of a translate** (QED3.tex 31a47c5:3115, transport by a translation):
`CoordinateBound.coordWordObs` at the one-letter word `[.inl v]`. -/
theorem CoordinateBound.obsTranslate {r : ℝ} {w : Fin 4 → ℝ} {ρ M : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {z : Fin 3 → ℝ} {R C : ℝ}
    (h : CoordinateBound r w ρ M G z R C) (v : Fin 3 → ℤ) :
    CoordinateBound r w ρ M (AbelianGauge.obsTranslate v G) (z + intVec v) R C := by
  have key := h.coordWordObs [.inl v]
  rwa [coordWordAff_cons, coordWordAff_nil, mul_one,
    show coordMoveAff (n := 2) (.inl v) = translation v from rfl, translation_smul_real] at key


/-! ### The coordinate bound of the source's copies of the frame -/

/-- **The affine element of a move of the frame** (the geometric part of `diagTorusCellMove`):
the translation by `-((j - i)/2)` steps (`j + i` even) or, conjugated by `τ_v`, the reflection
`diagFrameCoverReflect` followed by `(j + i + 1)/2` steps (`j + i` odd). -/
def diagCellMoveAff (H : ℕ) (site oddMinus : Bool) (v : Fin 3 → ℤ) (c : Fin 3) (j i : ℤ) :
    AffineSignedPerm (Fin 3) :=
  if Even (j + i) then translation ((-((j - i) / 2)) • diagFrameStep H c)
  else translation v * translation (((j + i + 1) / 2) • diagFrameStep H c) *
    diagFrameCoverReflect site oddMinus c * translation (-v)

/-- **A move of the frame keeps the box observables and the coordinate bound** (QED3.tex
31a47c5:3225–3231 with prop:diag-coordinate-insertions :3110–3115: the copies are translates and
Grassmann reflections `Θ` in the diagonal mirrors, :2025–2030): if `G ∈ 𝒢^{ev}(cube z R)` has the
coordinate bound `C`, its move `diagTorusCellMove … c j i G` lies in `𝒢^{ev}(g · cube z R)` and has
the coordinate bound `C` there, `g = diagCellMoveAff … c j i` (`CoordinateBound.obsTranslate`,
`CoordinateBound.obsReflect` with `J = γ_{n̂_c}`, `right_diagFrameCoverReflect`). -/
theorem diagTorusCellMove_mem_boxObsEven_and_coordinateBound
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} {ρ M : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {z : Fin 3 → ℝ} {R C : ℝ}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R) (h : CoordinateBound r w ρ M G z R C)
    (H : ℕ) (site oddMinus : Bool) (v : Fin 3 → ℤ) (c : Fin 3) (j i : ℤ) :
    diagTorusCellMove H site oddMinus v c j i G ∈
        boxObsEven (Fin 2 ⊕ Fin 2) r (diagCellMoveAff H site oddMinus v c j i • z) R ∧
      CoordinateBound r w ρ M (diagTorusCellMove H site oddMinus v c j i G)
        (diagCellMoveAff H site oddMinus v c j i • z) R C := by
  unfold diagTorusCellMove diagCellMoveAff
  split_ifs with he
  · rw [obsTranslate_obsTranslate, obsTranslate_obsTranslate,
      show -v + ((-((j - i) / 2)) • diagFrameStep H c + v) =
        (-((j - i) / 2)) • diagFrameStep H c by abel, translation_smul_real]
    exact ⟨obsTranslate_mem_boxObsEven hG _, h.obsTranslate _⟩
  · have hm := diagFrame_dotProduct_self_dvd c
    have hG₁ := obsTranslate_mem_boxObsEven hG (-v)
    have h₁ := h.obsTranslate (-v)
    have hJγ : ∀ x, spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        (unitNormal (diagFrame c)) * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) x *
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal (diagFrame c)) =
        -spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ((diagFrameCoverReflect site oddMinus c).right • x) := fun x ↦ by
      rw [right_diagFrameCoverReflect]
      exact spinMatrix_unitNormal_mul_mul_pauli hm x
    have hJ := spinMatrix_isHermitian isHermitian_fromBlocks_pauli (unitNormal (diagFrame c))
    have hJJ := spinMatrix_mul_self_of_dotProduct pauliDouble_anticomm
      (unitNormal_dotProduct_self hm)
    have hG₂ := obsReflect_mem_boxObsEven hG₁ (diagFrameCoverReflect site oddMinus c)
      (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal (diagFrame c)))
    have h₂ := h₁.obsReflect hr hG₁ (diagFrameCoverReflect site oddMinus c) hJ hJJ hJγ
    have hpos : (translation v * translation (((j + i + 1) / 2) • diagFrameStep H c) *
        diagFrameCoverReflect site oddMinus c * translation (-v)) • z =
        diagFrameCoverReflect site oddMinus c • (z + intVec (-v)) +
          intVec (((j + i + 1) / 2) • diagFrameStep H c) + intVec v := by
      rw [mul_smul, mul_smul, mul_smul, translation_smul_real, translation_smul_real,
        translation_smul_real]
    rw [hpos]
    exact ⟨obsTranslate_mem_boxObsEven (obsTranslate_mem_boxObsEven hG₂ _) v,
      (h₂.obsTranslate _).obsTranslate v⟩


/-- **The affine element of a source copy of the frame** (the geometric part of
`diagTorusCellCopy`, QED3.tex 31a47c5:2025–2030): the moves of the three directions composed in
the order of the fold. -/
def diagCellCopyAff (H : ℕ) (site oddMinus : Bool) (v : Fin 3 → ℤ) (κ κ' : Fin 3 → ℤ) :
    AffineSignedPerm (Fin 3) :=
  diagCellMoveAff H site oddMinus v 2 (κ 2) (κ' 2) *
    diagCellMoveAff H site oddMinus v 1 (κ 1) (κ' 1) *
      diagCellMoveAff H site oddMinus v 0 (κ 0) (κ' 0)

/-- **The source's copies of an insertion with a coordinate bound** (QED3.tex 31a47c5:3225–3231:
"Each resulting coordinate fold contains copies of only one insertion, all with the same time
direction, so eq:diag-coordinate-bound applies"): if `G ∈ 𝒢^{ev}(cube z R)` has the coordinate
bound `C`, its copy `G^{[κ']} = diagTorusCellCopy … κ κ' G` lies in `𝒢^{ev}(g · cube z R)` and has
the coordinate bound `C` there, `g = diagCellCopyAff … κ κ'`
(`diagTorusCellMove_mem_boxObsEven_and_coordinateBound` in the three directions). -/
theorem diagTorusCellCopy_mem_boxObsEven_and_coordinateBound
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} {ρ M : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {z : Fin 3 → ℝ} {R C : ℝ}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R) (h : CoordinateBound r w ρ M G z R C)
    (H : ℕ) (site oddMinus : Bool) (v : Fin 3 → ℤ) (κ κ' : Fin 3 → ℤ) :
    diagTorusCellCopy H site oddMinus v κ κ' G ∈
        boxObsEven (Fin 2 ⊕ Fin 2) r (diagCellCopyAff H site oddMinus v κ κ' • z) R ∧
      CoordinateBound r w ρ M (diagTorusCellCopy H site oddMinus v κ κ' G)
        (diagCellCopyAff H site oddMinus v κ κ' • z) R C := by
  obtain ⟨h0b, h0c⟩ := diagTorusCellMove_mem_boxObsEven_and_coordinateBound hr hG h H site
    oddMinus v 0 (κ 0) (κ' 0)
  obtain ⟨h1b, h1c⟩ := diagTorusCellMove_mem_boxObsEven_and_coordinateBound hr h0b h0c H site
    oddMinus v 1 (κ 1) (κ' 1)
  obtain ⟨h2b, h2c⟩ := diagTorusCellMove_mem_boxObsEven_and_coordinateBound hr h1b h1c H site
    oddMinus v 2 (κ 2) (κ' 2)
  rw [diagCellCopyAff, mul_smul, mul_smul]
  exact ⟨h2b, h2c⟩


/-- **The steps of the frame are coarse wall translations**: `τ_{k w_c}`, `w_c = diagFrameStep H c`,
lies in the wall group of every diagonal cell structure of doubled width `2H` (its heights are
`2Hk` in the direction `c` and `0` otherwise). -/
theorem translation_smul_diagFrameStep_mem_wallGroup (H : ℕ) (c : Fin 3) (k : ℤ)
    (A : Fin 3 → ℤ) : translation (k • diagFrameStep H c) ∈ wallGroup diagFrame A (2 * H) :=
  ⟨_, _, by
    rw [dirs_translation, signs_translation, translationPart_translation]
    exact isWallElement_translate (j := fun a ↦ if a = c then k else 0) fun a ↦ by
      fin_cases c <;> fin_cases a <;>
        simp [diagFrameStep, dotInt_diagFrame_zero, dotInt_diagFrame_one,
          dotInt_diagFrame_two] <;> ring⟩

/-- **The cover reflections of the frame `(0, 0, -½)` (or `(-1, 0, -½)`, `oddMinus`) are coarse wall
reflections**: the reflections in `ℓ₋ = 0` (or `-1`), `ℓ₊ = 0`, `x₂ = -½` are wall elements of
`(diagFrame, (0, 0, -1), 2H)` (or `(diagFrame, (-2, 0, -1), 2H)`; `isWallElement_diagonalPlane`,
`isWallElement_antidiagonalPlane`, `isWallElement_coordinatePlane_diagFrame`). -/
theorem diagFrameCoverReflect_mem_wallGroup (H : ℤ) {oddMinus : Bool} (c : Fin 3) :
    diagFrameCoverReflect false oddMinus c ∈
      wallGroup diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * H) := by
  rw [diagFrameCoverReflect_eq_ofIsometry]
  fin_cases c
  · have h := isWallElement_diagonalPlane (A := ![bif oddMinus then -2 else 0, 0, -1])
      (W := 2 * H) (a := bif oddMinus then -1 else 0) (j := 0) (by cases oddMinus <;> simp)
    have e : (Pi.single 0 (bif oddMinus then -1 else 0) -
        Pi.single 1 (bif oddMinus then -1 else 0) : Fin 3 → ℤ) =
          (bif oddMinus then (-1 : ℤ) else 0) • (Pi.single 0 1 - Pi.single 1 1) := by
      funext i
      cases oddMinus <;> fin_cases i <;> simp
    rw [e] at h
    exact ofIsometry_mem_wallGroup h
  · have h := isWallElement_antidiagonalPlane (A := ![bif oddMinus then -2 else 0, 0, -1])
      (W := 2 * H) (a := 0) (j := 0) (by simp)
    have e : (Pi.single 0 0 + Pi.single 1 0 : Fin 3 → ℤ) = 0 := by simp
    rw [e] at h
    exact ofIsometry_mem_wallGroup h
  · have h := isWallElement_coordinatePlane_diagFrame
      (A := ![bif oddMinus then -2 else 0, 0, -1]) (W := 2 * H) (a := -1) (j := 0) (by simp)
    have e : (Pi.single 2 (-1) : Fin 3 → ℤ) = bif false then 0 else -Pi.single 2 1 := by
      rw [Bool.cond_false, Pi.single_neg]
    rw [e] at h
    exact ofIsometry_mem_wallGroup h

/-- **The source's copies of the frame `(0, 0, -½)` (or `(-1, 0, -½)`) are coarse wall elements**:
the affine element `diagCellCopyAff H false oddMinus 0 κ κ'` of the copy from the coarse cell `κ`
to `κ'` lies in the wall group of `(diagFrame, (0, 0, -1), 2H)` (or `(diagFrame, (-2, 0, -1), 2H)`)
— so `CompatibleData.exists_cube_subset_realCell` places the copied box in a coordinate cell
(QED3.tex 31a47c5:3255–3268). -/
theorem diagCellCopyAff_mem_wallGroup (H : ℕ) {oddMinus : Bool} (κ κ' : Fin 3 → ℤ) :
    diagCellCopyAff H false oddMinus 0 κ κ' ∈
      wallGroup diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * H) := by
  have hmove : ∀ c j i, diagCellMoveAff H false oddMinus 0 c j i ∈
      wallGroup diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * H) := fun c j i ↦ by
    unfold diagCellMoveAff
    split_ifs
    · exact translation_smul_diagFrameStep_mem_wallGroup H c _ _
    · rw [neg_zero, translation_zero, mul_one, one_mul]
      exact (wallGroup _ _ _).mul_mem (translation_smul_diagFrameStep_mem_wallGroup H c _ _)
        (diagFrameCoverReflect_mem_wallGroup _ c)
  exact (wallGroup _ _ _).mul_mem ((wallGroup _ _ _).mul_mem (hmove _ _ _) (hmove _ _ _))
    (hmove _ _ _)


/-! ### The source's coordinate copies as words of the coordinate group -/

/-- **The letter of a coordinate move** (`coordCellMove` as a generator of the coordinate group):
the translation by `(κ' - κ) h e_μ` (`κ + κ'` even) or the mirror `x_μ ↦ O + h(κ + κ' + 1) - x_μ`
(`κ + κ'` odd). -/
def coordCellLetter (μ : Fin 3) (O h : ℤ) (κ κ' : ℕ) : (Fin 3 → ℤ) ⊕ (Fin 3 × ℤ) :=
  if Even (κ + κ') then .inl (Pi.single μ (((κ' : ℤ) - κ) * h))
  else .inr (μ, O + h * ((κ : ℤ) + κ' + 1))

/-- **A coordinate move is the image under its letter** (QED3.tex 31a47c5:2025–2030 with
eq:reg-grassmann-reflection :1132–1141, `J = γ_μ`): `coordCellMove = coordWordObs [letter]`. -/
theorem coordCellMove_eq_coordWordObs {s : Type*} [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (μ : Fin 3) (O h : ℤ) (κ κ' : ℕ)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    coordCellMove γ μ O h κ κ' F = AbelianGauge.coordWordObs γ [coordCellLetter μ O h κ κ'] F := by
  unfold coordCellMove coordCellLetter
  split_ifs
  · rfl
  · rw [unitNormal_single_one, spinMatrix_single, Complex.ofReal_one, one_smul]
    rfl

/-- **The source's coordinate copy is the image under a word of the coordinate group**:
`coordCellCopy … κ κ' F = coordWordObs [ℓ₂, ℓ₁, ℓ₀] F`, `ℓ_μ` the letters of the three moves in
the order of the fold. -/
theorem coordCellCopy_eq_coordWordObs {s : Type*} [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (O : Fin 3 → ℤ) (h : ℤ) {K : Fin 3 → ℕ} (κ κ' : ∀ μ, Fin (K μ))
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    coordCellCopy γ O (fun _ ↦ h) κ κ' F = AbelianGauge.coordWordObs γ
      [coordCellLetter 2 (O 2) h (κ 2) (κ' 2), coordCellLetter 1 (O 1) h (κ 1) (κ' 1),
        coordCellLetter 0 (O 0) h (κ 0) (κ' 0)] F := by
  simp only [coordCellCopy, MeasureTheory.GibbsMeasure.cellMove, Fin.foldl_succ, Fin.foldl_zero,
    coordCellMove_eq_coordWordObs]
  rfl

/-- **The letters of the coordinate moves are coordinate wall elements**: their geometric
elements lie in the wall group of `(coordFrame, O, 2h)` (a translation by an even number of cells,
`isWallElement_translate`, or the reflection in a wall, `isWallElement_coordinatePlane`). -/
theorem coordMoveAff_coordCellLetter_mem_wallGroup (μ : Fin 3) (O : Fin 3 → ℤ) (h : ℤ)
    (κ κ' : ℕ) :
    coordMoveAff (coordCellLetter μ (O μ) h κ κ') ∈ wallGroup coordFrame O (2 * h) := by
  unfold coordCellLetter
  split_ifs with he
  · obtain ⟨t, ht⟩ := he
    have hk : ((κ' : ℤ) - κ) * h = 2 * h * ((κ' : ℤ) - t) := by
      have : (κ' : ℤ) - κ = 2 * ((κ' : ℤ) - t) := by omega
      rw [this]; ring
    have hmem : AffineSignedPerm.translation (Pi.single μ (((κ' : ℤ) - κ) * h)) ∈
        wallGroup coordFrame O (2 * h) := ⟨_, _, by
      rw [dirs_translation, signs_translation, translationPart_translation]
      exact isWallElement_translate (j := fun a ↦ if a = μ then (κ' : ℤ) - t else 0) fun a ↦ by
        rw [dotInt_coordFrame]
        by_cases ha : a = μ
        · subst ha
          simp [hk]
        · simp [ha]⟩
    exact hmem
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.1 he
    have hj : O μ + h * ((κ : ℤ) + κ' + 1) = O μ + 2 * h * ((t : ℤ) + 1) := by
      have : (κ : ℤ) + κ' + 1 = 2 * ((t : ℤ) + 1) := by omega
      rw [this]; ring
    have hmem : mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply])
        (O μ + h * ((κ : ℤ) + κ' + 1)) ∈ wallGroup coordFrame O (2 * h) := by
      rw [mirrorReflection_single_eq_ofIsometry, hj]
      exact ofIsometry_mem_wallGroup (isWallElement_coordinatePlane μ rfl)
    exact hmem

/-- **The words of the source's coordinate copies are coordinate wall elements**. -/
theorem coordWordAff_coordCellLetters_mem_wallGroup (O : Fin 3 → ℤ) (h : ℤ) {K : Fin 3 → ℕ}
    (κ κ' : ∀ μ, Fin (K μ)) :
    coordWordAff [coordCellLetter 2 (O 2) h (κ 2) (κ' 2), coordCellLetter 1 (O 1) h (κ 1) (κ' 1),
      coordCellLetter 0 (O 0) h (κ 0) (κ' 0)] ∈ wallGroup coordFrame O (2 * h) := by
  simp only [coordWordAff_cons, coordWordAff_nil, mul_one]
  exact (wallGroup _ _ _).mul_mem (coordMoveAff_coordCellLetter_mem_wallGroup 2 O h _ _)
    ((wallGroup _ _ _).mul_mem (coordMoveAff_coordCellLetter_mem_wallGroup 1 O h _ _)
      (coordMoveAff_coordCellLetter_mem_wallGroup 0 O h _ _))

end AbelianGauge
