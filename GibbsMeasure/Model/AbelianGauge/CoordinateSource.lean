/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateWidthOne
public import GibbsMeasure.Model.AbelianGauge.CoverTrivialization
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.CoordinateReflection

/-!
# The coordinate chessboard estimate at the source's objects

[QED3, eq:slab-chessboard-coordinate] (QED3.tex 31a47c5 L2073–2077) compares the source's
functional of `D(a, 2a, c)` (periods `a e₋`, `2a e₊`, `c e₃`, characters `-1`) with the source's
folds on `C(a, 4a, c)` (periods `a e₁`, `4a e₂`, `c e₃`, characters `-1`), in the Pauli frame
`γ_μ = diag(σ_μ, -σ_μ)` (L744), for the coordinate cells of width `h` (eq:slab-cells L2020–2023)
and the source's copies `G^{[κ']}` (L2025–2030). The carrier proves the estimate for `h = 1` in
the Pauli frame for the unsigned `quotRead` evaluations (`CoordinateWidthOne`). This file
identifies the source's objects with the carrier's (RV37 F1 for the coordinate frame) and
transfers the presentation of `C(a, 4a, c)`:

* **Change of presentation on a surjective quotient** (`exists_eq_mul_comp_of_ker` of
  CoverTrivialization,
  `chamberFunctional_prod_coverTwist_eq_quotRead`): two covering presentations of one character
  give one functional, and a reference presentation trivial on the cells reads the source's
  evaluations by the unsigned `quotRead` (`CoverTrivialization`).
* **The two tori** (`diagTorusAxisTrivialization`, `coordTorusTrivialization`): the covering
  trivializations of the translated axis-gauged background `τ_v^*(τ_D · d g)` of `D(a, 2a, c)`
  and of the translated antiperiodic background of `C(L₀, L₁, L₂)`, their edge identities, the
  source's characters, and `b = 1` on the fermion sites of every cell of the brick at every
  integer offset (`coordTorusTrivialization_eq_one`); the presentations exist
  (`exists_diagTorusAxis_presentation`, `exists_coordTorus_presentation`).
* **The source's copies on the cover** (`coordCellMove`, `coordCellCopy`; the cover reflections
  are `mirrorReflection (Pi.single μ 1) _ c₀`, `mirrorReflection_single_eq_ofIsometry` of
  WallGroup):
  translations by `(κ' - κ) h e_μ` and Grassmann reflections `Θ` (`obsReflect`, `J = γ_{e_μ}`) in
  the walls `x_μ = (O_μ + h(κ + κ' + 1))/2`, composed over the directions in the order of
  `cellMove`; they carry `𝒜(Q_κ)` into `𝒜(Q_{κ'})` (`coordCellCopy_mem_admissible`) and the
  carrier's copies `chamberCellCopy` read them (`chamberCellCopy_apply_eq_quotRead`,
  `cellMove_chamberCellCopy_eq_quotRead`, `coe_chamberFold_quotRead`).
* **The spin substitutions** (`coverSpin`): the spin substitution of the cover generators and
  its commutation with the reflections of the cover (`coverSpin_coverReflImage`,
  `coverSpin_comp_coverReflection`, `map_coverSpin_coverReflect`).
* **The two presentations of `C(L₀, L₁, L₂)`** (`ℤ³ ⧸ Γ`, `Γ = ker (cubicProjHom L)`, and
  `∏ᵢ ℤ/Lᵢ`, along `cubicQuotientIsometry`): one functional of the evaluations
  (`chamberFunctional_cubicQuotientIsometry_prod_quotRead`), and the source's fold on `ℤ³ ⧸ Γ` in
  any presentation is the carrier's `chamberFold` on `∏ᵢ ℤ/Lᵢ`
  (`chamberFunctional_coordTorusQuot_coverTwist_fold_eq_chamberFold`).
* The source statement, every width `h ≥ 1` and every doubled offset, with `C(a, 4a, c)` the one
  presentation `ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)`, is
  `norm_chamberFunctional_diagTorus_source_le_prod_coordFold` (AxisSiteChessboard), for ANY
  covering presentations with the source's characters, the source's evaluations, copies and
  folds, the printed exponent `1/N`.

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L744, L776–797,
  L1136–1141, L1506–1507, L2015–2154.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

open scoped Kronecker

namespace AbelianGauge

/-! ### Changes of presentation on a surjective quotient -/

section Presentation

variable {n : ℕ} {s X : Type*} [AddCommGroup X]

variable [Fintype X] [DecidableEq X] [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The source's functional of a product of cell observables in any covering presentation is the
carrier's functional in a reference presentation trivial on the cells** ([QED3] eq:reg-functional,
QED3.tex 31a47c5 L776–797, L1506–1507): if `(τ, b)` and `(τ₀, b₀)` are covering presentations
of one boundary character (the ratio `b⁻¹ b₀` is invariant under `ker p`) and `b₀ = 1` on the
fermion sites of each `Uᵢ`, then for `Fᵢ ∈ 𝒜(Uᵢ)`
`Z_τ[∏ᵢ coverTwist p b (Fᵢ)] = Z_{τ₀}[∏ᵢ quotRead p r Fᵢ]`
(`exists_eq_mul_comp_of_ker`, `chamberFunctional_coverTwist_mul_gauge`,
`coverTwist_liftRead_eq_quotRead`). -/
theorem chamberFunctional_prod_coverTwist_eq_quotRead {p : (Fin (n + 1) → ℤ) →+ X}
    (hp : Function.Surjective p) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {r : ℝ} {τ τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle}
    {b b₀ : (Fin (n + 1) → ℤ) → Circle}
    (hτ : ∀ v μ, τ (linkEquiv (p v, μ)) = (b v)⁻¹ * b (v + Pi.single μ 1))
    (hτ₀ : ∀ v μ, τ₀ (linkEquiv (p v, μ)) = (b₀ v)⁻¹ * b₀ (v + Pi.single μ 1))
    (hper : ∀ v g, p g = 0 → (b (v + g))⁻¹ * b₀ (v + g) = (b v)⁻¹ * b₀ v)
    {ι : Type*} [Fintype ι] {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : ι → Set (Fin (n + 1) → ℝ)}
    {F : ι → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ i, F i ∈ admissible s r Γ (U i))
    (hb₀ : ∀ i v, cube (intVec v) (1 / 2) ⊆ U i → b₀ v = 1) :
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
  exact coverTwist_liftRead_eq_quotRead p (fun v hv ↦ hb₀ i v hv) (hF i) c

end Presentation

/-! ### The fermion sites of a coordinate cell -/

/-- **The fermion sites of an open coordinate cell of even doubled offsets**: if `y + [-½, ½]³`
lies in `o_μ + h κ_μ < x_μ < o_μ + h (κ_μ + 1)`, then `o_μ + h κ_μ < y_μ < o_μ + h (κ_μ + 1)`. -/
theorem lt_of_cube_subset_realCell_coordFrame {n : ℕ} {o : Fin (n + 1) → ℤ} {h : ℤ}
    {κ : Fin (n + 1) → ℤ} {y : Fin (n + 1) → ℤ}
    (hy : cube (intVec y) (1 / 2) ⊆ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * h) κ)
    (μ : Fin (n + 1)) : o μ + h * κ μ < y μ ∧ y μ < o μ + h * (κ μ + 1) := by
  have hc : intVec y ∈ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * h) κ := hy fun i ↦ by simp
  have h0 := hc μ
  rw [realDot_coordFrame] at h0
  simp only [intVec] at h0
  have h1 : 2 * o μ + 2 * h * κ μ < 2 * y μ := by exact_mod_cast h0.1
  have h2 : 2 * y μ < 2 * o μ + 2 * h * (κ μ + 1) := by exact_mod_cast h0.2
  constructor <;> linarith

/-- **The fermion sites of the brick, translated to the offsets `(0, -1, -1)`**: for the cells
`0 ≤ κ_μ < K_μ` of width `h` at the integer offsets `o`, the site `x = y + (0, -1, -1) - o` of a
fermion site `y` has `0 < x₀ < h K₀` and `0 ≤ x_μ ≤ h K_μ - 2` (`μ = 1, 2`). -/
theorem coordBrick_bounds {o : Fin 3 → ℤ} {h : ℤ} {K κ : Fin 3 → ℤ} (hκ0 : ∀ μ, 0 ≤ κ μ)
    (hκK : ∀ μ, κ μ + 1 ≤ K μ) (hh : 0 ≤ h) {y x : Fin 3 → ℤ}
    (hx : x = y + (![0, -1, -1] - o))
    (hy : cube (intVec y) (1 / 2) ⊆ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * h) κ) :
    0 < x 0 ∧ x 0 < h * K 0 ∧ 0 ≤ x 1 ∧ x 1 + 2 ≤ h * K 1 ∧ 0 ≤ x 2 ∧ x 2 + 2 ≤ h * K 2 := by
  subst hx
  obtain ⟨a0, b0⟩ := lt_of_cube_subset_realCell_coordFrame hy 0
  obtain ⟨a1, b1⟩ := lt_of_cube_subset_realCell_coordFrame hy 1
  obtain ⟨a2, b2⟩ := lt_of_cube_subset_realCell_coordFrame hy 2
  have k0 : 0 ≤ h * κ 0 := mul_nonneg hh (hκ0 0)
  have k1 : 0 ≤ h * κ 1 := mul_nonneg hh (hκ0 1)
  have k2 : 0 ≤ h * κ 2 := mul_nonneg hh (hκ0 2)
  have l0 : h * (κ 0 + 1) ≤ h * K 0 := mul_le_mul_of_nonneg_left (hκK 0) hh
  have l1 : h * (κ 1 + 1) ≤ h * K 1 := mul_le_mul_of_nonneg_left (hκK 1) hh
  have l2 : h * (κ 2 + 1) ≤ h * K 2 := mul_le_mul_of_nonneg_left (hκK 2) hh
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### The torus `D(a, 2a, c)` in the axis-gauged realization -/

section AxisTorus

variable {a c : ℕ} [NeZero a] [NeZero c]

variable (a c) in
/-- **The covering trivialization of the translated axis-gauged background of `D(a, 2a, c)`**:
`(-1)^{E(y + v) + ⌊(y + v)₃/c⌋}`, `E = axisTwistExp a`
(`pullbackLinkField_translate_diagTorusAxis_mk_eq_zpow`). -/
def diagTorusAxisTrivialization (v y : Fin 3 → ℤ) : Circle :=
  (-1) ^ (axisTwistExp a (y + v) + (y + v) 2 / (c : ℤ))

/-- **The edge identity of `D(a, 2a, c)`**: on the link `y → y + e_ν`, the translate
`τ_v^*(τ_D · d g)` of the axis-gauged background is `b(y)⁻¹ b(y + e_ν)`,
`b = diagTorusAxisTrivialization a c v`. -/
theorem pullbackLinkField_translate_diagTorusAxis_linkEquiv (v y : Fin 3 → ℤ) (ν : Fin 3) :
    pullbackLinkField (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
        ((2 * a : ℕ) : ℤ) (c : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          ((2 * a : ℕ) : ℤ) (c : ℤ)) v))
        (diagTorusBackground a (2 * a) c 1 1 1 *
          gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
            (diagTorusAxisGauge a c))
      (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) y, ν)) =
      (diagTorusAxisTrivialization a c v y)⁻¹ *
        diagTorusAxisTrivialization a c v (y + Pi.single ν 1) := by
  have h := pullbackLinkField_translate_diagTorusAxis_mk_eq_zpow (a := a) (c := c) v y ν
  refine h.trans ?_
  unfold diagTorusAxisTrivialization
  rw [← _root_.zpow_neg, ← _root_.zpow_add, show y + Pi.single ν 1 + v = y + v + Pi.single ν 1 by
    abel]
  congr 1
  ring

/-- A sign flips under an odd power: `(-1)^{e + k} = -(-1)^e` for odd `k`. -/
theorem neg_one_zpow_add_odd (e k : ℤ) (hk : Odd k) : (-1 : Circle) ^ (e + k) = -(-1) ^ e := by
  rw [_root_.zpow_add, hk.neg_one_zpow, mul_neg_one]

variable (a c) in
/-- **The boundary characters of `D(a, 2a, c)` in the axis trivialization**: each period
`a e₋`, `2a e₊`, `c e₃` flips the sign, the source's `χ = -1` (QED3.tex 31a47c5 L2062–2063). -/
theorem diagTorusAxisTrivialization_add (v y : Fin 3 → ℤ) :
    diagTorusAxisTrivialization a c v (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) =
        -diagTorusAxisTrivialization a c v y ∧
      diagTorusAxisTrivialization a c v (y + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) =
        -diagTorusAxisTrivialization a c v y ∧
      diagTorusAxisTrivialization a c v (y + (c : ℤ) • Pi.single 2 1) =
        -diagTorusAxisTrivialization a c v y := by
  have hA : (a : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hC : (c : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have h4 : ((2 * (2 * a) : ℕ) : ℤ) ≠ 0 := by push_cast; positivity
  unfold diagTorusAxisTrivialization axisTwistExp
  refine ⟨?_, ?_, ?_⟩
  · rw [show y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) + v =
      (y + v) + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) by abel]
    generalize y + v = z
    have e0 : (z + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 0 =
        z 0 + 1 * (a : ℤ) := by simp
    have e1 : (z + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 1 = z 1 - a := by
      simp [sub_eq_add_neg]
    have e2 : (z + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 2 = z 2 := by simp
    rw [e0, e1, e2, Int.add_mul_ediv_right _ _ hA,
      show z 1 - a + a * (z 0 / a + 1) = z 1 + a * (z 0 / a) by ring,
      show z 0 / a + 1 + (z 1 + a * (z 0 / a)) / ((2 * (2 * a) : ℕ) : ℤ) + z 2 / (c : ℤ) =
        (z 0 / a + (z 1 + a * (z 0 / a)) / ((2 * (2 * a) : ℕ) : ℤ) + z 2 / (c : ℤ)) + 1 by ring]
    exact neg_one_zpow_add_odd _ _ odd_one
  · rw [show y + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) + v =
      (y + v) + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) by abel]
    generalize y + v = z
    have e0 : (z + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 0 =
        z 0 + 2 * (a : ℤ) := by simp
    have e1 : (z + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 1 =
        z 1 + 2 * a := by simp
    have e2 : (z + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 2 =
        z 2 := by simp
    have q0 : (z 0 + 2 * (a : ℤ)) / a = z 0 / a + 2 := by
      exact Int.add_mul_ediv_right _ _ hA
    have q1 : (z 1 + 2 * a + a * (z 0 / a + 2)) / ((2 * (2 * a) : ℕ) : ℤ) =
        (z 1 + a * (z 0 / a)) / ((2 * (2 * a) : ℕ) : ℤ) + 1 := by
      rw [show z 1 + 2 * a + a * (z 0 / a + 2) =
        z 1 + a * (z 0 / a) + 1 * ((2 * (2 * a) : ℕ) : ℤ) by push_cast; ring,
        Int.add_mul_ediv_right _ _ h4]
    rw [e0, e1, e2, q0, q1, show z 0 / a + 2 + ((z 1 + a * (z 0 / a)) /
        ((2 * (2 * a) : ℕ) : ℤ) + 1) + z 2 / (c : ℤ) =
      (z 0 / a + (z 1 + a * (z 0 / a)) / ((2 * (2 * a) : ℕ) : ℤ) + z 2 / (c : ℤ)) + 3 by ring]
    exact neg_one_zpow_add_odd _ _ ⟨1, by norm_num⟩
  · rw [show y + (c : ℤ) • Pi.single 2 1 + v = (y + v) + (c : ℤ) • Pi.single 2 1 by abel]
    generalize y + v = z
    have e0 : (z + (c : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 0 = z 0 := by simp
    have e1 : (z + (c : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 1 = z 1 := by simp
    have e2 : (z + (c : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 2 = z 2 + 1 * (c : ℤ) := by simp
    rw [e0, e1, e2, Int.add_mul_ediv_right _ _ hC, ← add_assoc]
    exact neg_one_zpow_add_odd _ _ odd_one

end AxisTorus

section AxisPresentation

variable {a c : ℕ} [NeZero a] [NeZero c]

/-- **The covering presentations of `D(a, 2a, c)` exist** (witness of the presentation hypotheses
of the source statements below): `τ_v^*(τ_D · d g)` with `diagTorusAxisTrivialization a c v`. -/
theorem exists_diagTorusAxis_presentation (v : Fin 3 → ℤ) :
    ∃ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Fin 3) 1 →
        Circle) (b : (Fin 3 → ℤ) → Circle),
      (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) y,
        ν)) = (b y)⁻¹ * b (y + Pi.single ν 1)) ∧
      ∀ y, b (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -b y ∧
        b (y + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -b y ∧
        b (y + (c : ℤ) • Pi.single 2 1) = -b y :=
  ⟨_, _, pullbackLinkField_translate_diagTorusAxis_linkEquiv v,
    diagTorusAxisTrivialization_add a c v⟩

end AxisPresentation

/-! ### The rectangular torus `C(L₀, L₁, L₂)` -/

section CoordTorus

variable {n : ℕ} {L : Fin (n + 1) → ℕ}

variable (L) in
/-- **The covering trivialization of the translated antiperiodic background of the rectangular
torus of sides `L`**: `(-1)^{∑_μ ⌊(y + v)_μ / L_μ⌋}`. -/
def coordTorusTrivialization (v y : Fin (n + 1) → ℤ) : Circle :=
  (-1) ^ ∑ μ, (y + v) μ / (L μ : ℤ)

variable [∀ i, NeZero (L i)]

/-- **The jump of the trivialization of the rectangular torus along a link**: on the link
`y → y + e_ν`, `b(y)⁻¹ b(y + e_ν) = -1` exactly when `(y + v)_ν ≡ -1 mod L_ν`,
`b = coordTorusTrivialization L v` (`Int.add_one_ediv_eq_ite`). -/
theorem coordTorusTrivialization_inv_mul_add_single (v y : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) :
    (coordTorusTrivialization L v y)⁻¹ * coordTorusTrivialization L v (y + Pi.single ν 1) =
      if (((y + v) ν : ℤ) : ZMod (L ν)) = -1 then -1 else 1 := by
  unfold coordTorusTrivialization
  rw [show y + Pi.single ν 1 + v = (y + v) + Pi.single ν 1 by abel]
  generalize y + v = z
  have hrest : ∑ μ ∈ univ.erase ν, (z + Pi.single ν 1 : Fin (n + 1) → ℤ) μ / (L μ : ℤ) =
      ∑ μ ∈ univ.erase ν, z μ / (L μ : ℤ) :=
    Finset.sum_congr rfl fun μ hμ ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hμ), add_zero]
  have hsum : ∑ μ, (z + Pi.single ν 1 : Fin (n + 1) → ℤ) μ / (L μ : ℤ) =
      ∑ μ, z μ / (L μ : ℤ) + if ((z ν : ZMod (L ν)) = -1) then 1 else 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ν),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ ν), hrest, Pi.add_apply, Pi.single_eq_same,
      Int.add_one_ediv_eq_ite]
    ring
  rw [hsum, ← _root_.zpow_neg, ← _root_.zpow_add, neg_add_cancel_left]
  split_ifs <;> simp

/-- **The edge identity of the rectangular torus**: on the link `y → y + e_ν`, the translate
`τ_v^* τ_C` of the antiperiodic background (`cubicBackground L 1`, `-1` on the links crossing
`x_ν = -1 → 0`) is `b(y)⁻¹ b(y + e_ν)`, `b = coordTorusTrivialization L v`
(`coordTorusTrivialization_inv_mul_add_single`). -/
theorem pullbackLinkField_translate_cubicBackground_linkEquiv (v y : Fin (n + 1) → ℤ)
    (ν : Fin (n + 1)) :
    pullbackLinkField (LatticeIsometry.translate (fun μ ↦ cubicProjHom L (Pi.single μ 1))
        (cubicProjHom L v)) (cubicBackground L 1) (linkEquiv (cubicProjHom L y, ν)) =
      (coordTorusTrivialization L v y)⁻¹ * coordTorusTrivialization L v (y + Pi.single ν 1) := by
  rw [pullbackLinkField, AbelianGauge.cellMap_translate, AbelianGauge.orientation_translate,
    _root_.zpow_one, coordTorusTrivialization_inv_mul_add_single]
  change cubicBackground L 1 (linkEquiv (cubicProjHom L y + cubicProjHom L v, ν)) = _
  rw [← map_add, cubicBackground_linkEquiv, cubicProjHom_apply]
  split_ifs <;> simp

/-- **The boundary characters of the rectangular torus**: each period `L_μ e_μ` flips the sign of
`coordTorusTrivialization L v`, the source's `χ = -1` (`C(a, b, c)`, QED3.tex 31a47c5 L2060). -/
theorem coordTorusTrivialization_add_smul_single (v y : Fin (n + 1) → ℤ) (μ : Fin (n + 1)) :
    coordTorusTrivialization L v (y + (L μ : ℤ) • Pi.single μ 1) =
      -coordTorusTrivialization L v y := by
  have hL : (L μ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne (L μ)
  unfold coordTorusTrivialization
  rw [show y + (L μ : ℤ) • Pi.single μ 1 + v = (y + v) + (L μ : ℤ) • Pi.single μ 1 by abel]
  generalize y + v = z
  have hrest : ∑ ν ∈ univ.erase μ, (z + (L μ : ℤ) • Pi.single μ 1 : Fin (n + 1) → ℤ) ν /
      (L ν : ℤ) = ∑ ν ∈ univ.erase μ, z ν / (L ν : ℤ) :=
    Finset.sum_congr rfl fun ν hν ↦ by
      rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hν), smul_zero,
        add_zero]
  have hs1 := Finset.sum_erase_add univ
    (fun ν ↦ (z + (L μ : ℤ) • Pi.single μ 1 : Fin (n + 1) → ℤ) ν / (L ν : ℤ)) (Finset.mem_univ μ)
  have hs2 := Finset.sum_erase_add univ (fun ν ↦ z ν / (L ν : ℤ)) (Finset.mem_univ μ)
  rw [← hs1, ← hs2, hrest,
    Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    show z μ + (L μ : ℤ) = z μ + 1 * (L μ : ℤ) by ring, Int.add_mul_ediv_right _ _ hL,
    ← add_assoc]
  exact neg_one_zpow_add_odd _ _ odd_one

omit [∀ i, NeZero (L i)] in
/-- **Two trivializations with the characters `-1` of the rectangular torus have a ratio invariant
under every vector with `L_μ ∣ g_μ`** (`inv_mul_add_zsmul_eq_of_neg` along each `L_μ e_μ`). -/
theorem inv_mul_add_of_forall_dvd {b b' : (Fin (n + 1) → ℤ) → Circle}
    (h : ∀ y μ, b (y + (L μ : ℤ) • Pi.single μ 1) = -b y)
    (h' : ∀ y μ, b' (y + (L μ : ℤ) • Pi.single μ 1) = -b' y) (y g : Fin (n + 1) → ℤ)
    (hdvd : ∀ μ, (L μ : ℤ) ∣ g μ) : (b (y + g))⁻¹ * b' (y + g) = (b y)⁻¹ * b' y := by
  have hdec : g = ∑ μ, (g μ / (L μ : ℤ)) • ((L μ : ℤ) • Pi.single μ 1) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i (fun μ _ hμ ↦ by simp [hμ.symm])
      (by simp)]
    simp [Int.ediv_mul_cancel (hdvd i)]
  have key : ∀ (S : Finset (Fin (n + 1))) (z : Fin (n + 1) → ℤ),
      (b (z + ∑ μ ∈ S, (g μ / (L μ : ℤ)) • ((L μ : ℤ) • Pi.single μ 1)))⁻¹ *
        b' (z + ∑ μ ∈ S, (g μ / (L μ : ℤ)) • ((L μ : ℤ) • Pi.single μ 1)) = (b z)⁻¹ * b' z := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro z; simp
    | insert μ S hμ ih =>
      intro z
      rw [Finset.sum_insert hμ, ← add_assoc, ih (z + _)]
      exact inv_mul_add_zsmul_eq_of_neg (h · μ) (h' · μ) _ z
  rw [hdec]
  exact key univ y

omit [∀ i, NeZero (L i)] in
/-- **Two trivializations with the characters `-1` of the rectangular torus have a ratio invariant
under the periods** (the kernel of `cubicProjHom L`, `inv_mul_add_of_forall_dvd`). -/
theorem inv_mul_add_cubicProjHom {b b' : (Fin (n + 1) → ℤ) → Circle}
    (h : ∀ y μ, b (y + (L μ : ℤ) • Pi.single μ 1) = -b y)
    (h' : ∀ y μ, b' (y + (L μ : ℤ) • Pi.single μ 1) = -b' y) (y g : Fin (n + 1) → ℤ)
    (hg : cubicProjHom L g = 0) : (b (y + g))⁻¹ * b' (y + g) = (b y)⁻¹ * b' y :=
  inv_mul_add_of_forall_dvd h h' y g fun μ ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using congrFun hg μ)

/-- **The covering presentations of the rectangular torus exist** (witness of the presentation
hypotheses of the source statements below): `τ_v^* τ_C` with `coordTorusTrivialization L v`. -/
theorem exists_coordTorus_presentation (v : Fin (n + 1) → ℤ) :
    ∃ (τ : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → Circle)
      (b : (Fin (n + 1) → ℤ) → Circle),
      (∀ y ν, τ (linkEquiv (cubicProjHom L y, ν)) = (b y)⁻¹ * b (y + Pi.single ν 1)) ∧
      ∀ y μ, b (y + (L μ : ℤ) • Pi.single μ 1) = -b y :=
  ⟨_, _, pullbackLinkField_translate_cubicBackground_linkEquiv v,
    coordTorusTrivialization_add_smul_single v⟩

omit [∀ i, NeZero (L i)] in
/-- **The trivialization of `C(L₀, L₁, L₂)` is `1` on the cells of the brick at every integer
offset**: for the cells `0 ≤ κ_μ < K_μ` of width `h` at the integer offsets `o`, `L_μ = h K_μ`,
and `v = (0, -1, -1) - o`, `b = 1` on the fermion sites of every cell. -/
theorem coordTorusTrivialization_eq_one {L : Fin 3 → ℕ} {o : Fin 3 → ℤ} {h : ℤ} (hh : 0 ≤ h)
    {K κ : Fin 3 → ℤ} (hK : ∀ μ, (L μ : ℤ) = h * K μ) (hκ0 : ∀ μ, 0 ≤ κ μ)
    (hκK : ∀ μ, κ μ + 1 ≤ K μ) {y : Fin 3 → ℤ}
    (hy : cube (intVec y) (1 / 2) ⊆ realCell coordFrame (fun μ ↦ 2 * o μ) (2 * h) κ) :
    coordTorusTrivialization L (![0, -1, -1] - o) y = 1 := by
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := coordBrick_bounds hκ0 hκK hh rfl hy
  unfold coordTorusTrivialization
  generalize y + (![0, -1, -1] - o) = x at b0 b0' b1 b1' b2 b2' ⊢
  have e0 : x 0 / (L 0 : ℤ) = 0 := Int.ediv_eq_zero_of_lt b0.le (by rw [hK 0]; linarith)
  have e1 : x 1 / (L 1 : ℤ) = 0 := Int.ediv_eq_zero_of_lt b1 (by rw [hK 1]; linarith)
  have e2 : x 2 / (L 2 : ℤ) = 0 := Int.ediv_eq_zero_of_lt b2 (by rw [hK 2]; linarith)
  rw [Fin.sum_univ_three, e0, e1, e2, add_zero, add_zero, _root_.zpow_zero]

end CoordTorus

/-! ### The source's copies between the cells of the coordinate frame -/

section CoordCopy

variable {n : ℕ} {s : Type*}

/-- **The cover reflection covers the coordinate mirror of the rectangular torus** (the witness of
the hypotheses of `quotRead_obsReflect` at the mirrors `x_μ = c₀/2` of `∏ᵢ ℤ/mᵢ`). -/
theorem cubicProjHom_mirrorReflection_single (m : Fin (n + 1) → ℕ) [∀ i, NeZero (m i)]
    (μ : Fin (n + 1)) (hN : 2 ≤ m μ) (c₀ : ℤ) (v : Fin (n + 1) → ℤ) :
    cubicProjHom m (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c₀ •
      v) = (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl.toFun (cubicProjHom m v) := by
  rw [MirrorHeight.cubicCoord_refl_toFun, mirrorReflection_single_eq_ofIsometry, ofIsometry_smul,
    isometry_apply]
  funext i
  by_cases hi : i = μ
  · subst hi
    simp [signedPerm_apply]
    ring
  · simp [hi, signedPerm_apply]

/-- **The linear part of the cover reflection is that of the coordinate mirror.** -/
theorem right_mirrorReflection_single_eq_cubicCoord (m : Fin (n + 1) → ℕ) [∀ i, NeZero (m i)]
    (μ : Fin (n + 1)) (hN : 2 ≤ m μ) (c₀ : ℤ) :
    (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c₀).right =
      (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl.signedPerm := by
  rw [mirrorReflection_single_eq_ofIsometry]
  refine SemidirectProduct.ext (funext fun i ↦ ?_) ?_
  · rw [LatticeReflection.signedPerm_left, MirrorHeight.cubicCoord_refl_sign]
    rfl
  · rw [LatticeReflection.signedPerm_right, MirrorHeight.cubicCoord_refl_dirs]
    rfl

/-- **A translation by `t` cells of the direction `μ`** moves the open coordinate cell `κ` of
width `h` to the cell `κ + t e_μ`. -/
theorem image_add_realCell_coordFrame_single (O : Fin (n + 1) → ℤ) (h : ℤ)
    (κ : Fin (n + 1) → ℤ) (μ : Fin (n + 1)) (t : ℤ) :
    (· + intVec (Pi.single μ (t * h))) '' realCell coordFrame O (2 * h) κ =
      realCell coordFrame O (2 * h) (Function.update κ μ (κ μ + t)) := by
  ext x
  rw [Set.image_add_right, Set.mem_preimage]
  refine forall_congr' fun a ↦ ?_
  rw [realDot_coordFrame, realDot_coordFrame]
  by_cases ha : a = μ
  · subst ha
    simp only [Pi.add_apply, Pi.neg_apply, intVec, Pi.single_eq_same, Function.update_self]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [Pi.add_apply, Pi.neg_apply, intVec, Pi.single_eq_of_ne ha,
      Function.update_of_ne ha]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The cover reflection in the wall `x_μ = (O_μ + 2 h j)/2`** maps the open coordinate cell
`κ` of width `h` to the cell with `κ_μ ↦ 2j - 1 - κ_μ` (`isWallElement_coordinatePlane`,
`IsWallElement.mapsTo_realCell`). -/
theorem mapsTo_mirrorReflection_single (O : Fin (n + 1) → ℤ) (h : ℤ) (κ : Fin (n + 1) → ℤ)
    (μ : Fin (n + 1)) (j : ℤ) :
    Set.MapsTo (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ)
      (O μ + 2 * h * j) • ·) (realCell coordFrame O (2 * h) κ)
      (realCell coordFrame O (2 * h) (Function.update κ μ (2 * j - 1 - κ μ))) := by
  rw [mirrorReflection_single_eq_ofIsometry]
  have hw := isWallElement_coordinatePlane (A := O) (W := 2 * h) μ (a := O μ + 2 * h * j)
    (j := j) rfl
  have key := IsWallElement.mapsTo_realCell (g := ofIsometry (Equiv.refl _)
    (fun i ↦ if i = μ then -1 else 1) (Pi.single μ (O μ + 2 * h * j)))
    (by rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]; exact hw) κ
  have he : Function.update κ μ (2 * j - 1 - κ μ) = fun a ↦ layerImage
      ((fun i ↦ if i = μ then -1 else 1 : Fin (n + 1) → ℤˣ) a)
      ((Pi.single μ (2 * j) : Fin (n + 1) → ℤ) a) (κ a) := by
    funext a
    by_cases ha : a = μ
    · subst ha
      simp [layerImage_neg_one]
    · simp [ha, layerImage_one]
  rw [he]
  exact key

variable [Fintype s]

/-- **The source's move of the direction `μ` from the cell `κ` to the cell `κ'`** on the cover
(QED3.tex 31a47c5 L2025–2030, the coordinate frame, cells `O/2 + h κ < x_μ < O/2 + h (κ + 1)`,
`O` the doubled origin): the translation by `(κ' - κ) h e_μ` (`κ + κ'` even) or the Grassmann
reflection `Θ` (`obsReflect`, `J = γ_{e_μ}`) in the wall `x_μ = (O + h (κ + κ' + 1))/2`
(`mirrorReflection`, `κ + κ'` odd), the cover form of `chamberCellCopy`. -/
def coordCellMove (γ : Fin (n + 1) → Matrix s s ℂ) (μ : Fin (n + 1)) (O h : ℤ) (κ κ' : ℕ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) :=
  if Even (κ + κ') then obsTranslate (Pi.single μ (((κ' : ℤ) - κ) * h)) F
  else obsReflect (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ)
    (O + h * ((κ : ℤ) + κ' + 1))) (spinMatrix γ (unitNormal (Pi.single μ 1))) F

/-- **The source's copy `G^{[κ']}` of a cover observable of the coordinate cell `κ`** (QED3.tex
31a47c5 L2025–2030): the moves of the directions (`coordCellMove`) composed in the order of the
fold (`cellMove`). -/
def coordCellCopy (γ : Fin (n + 1) → Matrix s s ℂ) (O h : Fin (n + 1) → ℤ)
    {K : Fin (n + 1) → ℕ} (κ κ' : ∀ μ, Fin (K μ))
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) :=
  MeasureTheory.GibbsMeasure.cellMove (fun μ I J ↦ coordCellMove γ μ (O μ) (h μ) I J) κ F κ'

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}

/-- **A move of the direction `μ` carries `𝒜(Q_κ)` into `𝒜(Q_{κ'})`**, `κ'_μ = i`
(`image_add_realCell_coordFrame_single`, `mapsTo_mirrorReflection_single`). -/
theorem coordCellMove_mem_admissible (γ : Fin (n + 1) → Matrix s s ℂ) (μ : Fin (n + 1))
    (O : Fin (n + 1) → ℤ) (h : ℤ) (κv : Fin (n + 1) → ℤ) {κ : ℕ} (hκ : κv μ = κ) (κ' : ℕ)
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * h) κv)) :
    coordCellMove γ μ (O μ) h κ κ' F ∈
      admissible s r ⊥ (realCell coordFrame O (2 * h) (Function.update κv μ κ')) := by
  unfold coordCellMove
  split_ifs with he
  · have hT := obsTranslate_mem_admissible hF (Pi.single μ (((κ' : ℤ) - κ) * h))
    rw [image_add_realCell_coordFrame_single, hκ, add_sub_cancel] at hT
    exact hT
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.1 he
    have hj : O μ + h * ((κ : ℤ) + κ' + 1) = O μ + 2 * h * ((t : ℤ) + 1) := by
      have : ((κ : ℤ) + κ' + 1) = 2 * ((t : ℤ) + 1) := by exact_mod_cast (by omega :
        κ + κ' + 1 = 2 * (t + 1))
      rw [this]; ring
    have hk : 2 * ((t : ℤ) + 1) - 1 - κv μ = κ' := by
      rw [hκ]; have : (κ : ℤ) + κ' = 2 * t + 1 := by exact_mod_cast ht
      omega
    rw [hj]
    have hR := obsReflect_mem_admissible_of_mapsTo hF
      (mapsTo_mirrorReflection_single O h κv μ ((t : ℤ) + 1))
      (spinMatrix γ (unitNormal (Pi.single μ 1)))
    rwa [hk] at hR

end CoordCopy

/-! ### The source's copies read the carrier's copies -/

section CoordCopyRead

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

include hγ hγγ in
/-- **The carrier's copy of a cell content is the source's copy of the cover observable it
reads** (QED3.tex 31a47c5 L2025–2030): if `G` reads `F ∈ 𝒜(U)` on `∏ᵢ ℤ/mᵢ`, then
`chamberCellCopy … μ … κ κ' G` reads `coordCellMove γ μ O h κ κ' F` (`quotRead_obsTranslate`,
`coe_reflectAut_eq_quotRead_obsReflect` with `cubicProjHom_mirrorReflection_single`). -/
theorem chamberCellCopy_apply_eq_quotRead (hr : r ≠ 0) (μ : Fin (n + 1)) (hN : 2 ≤ m μ)
    (O h : ℤ) (κ κ' : ℕ) {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r ⊥ U)
    {G : ConfigEven s (cubicProjHom m) r}
    (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead (cubicProjHom m) r F q) (q) :
    (chamberCellCopy hγ hγγ μ hN O h κ κ' G q : ExteriorAlgebra ℂ _) =
      quotRead (cubicProjHom m) r (coordCellMove γ μ O h κ κ' F) q := by
  unfold chamberCellCopy coordCellMove
  split_ifs with he
  · have hp : (Pi.single (M := fun i ↦ ZMod (m i)) μ ((((κ' : ℤ) - κ) * h : ℤ) : ZMod (m μ))) =
        cubicProjHom m (Pi.single μ (((κ' : ℤ) - κ) * h)) := by
      funext i
      by_cases hi : i = μ
      · subst hi; simp
      · simp [hi]
    rw [hp, quotRead_obsTranslate hr hF _ _ q, ← hG]
    rfl
  · exact coe_reflectAut_eq_quotRead_obsReflect _ _
      (cubicProjHom_mirrorReflection_single m μ hN _)
      (right_mirrorReflection_single_eq_cubicCoord m μ hN _) hr hF
      (MirrorHeight.cubicCoord m μ hN (O + h * ((κ : ℤ) + κ' + 1))).toChamberSplit.normal_dvd
      hγ hγγ hG q

end CoordCopyRead

section CoordCopyRead3

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

omit [∀ i, NeZero (m i)] [DecidableEq s] in
/-- **The source's copies of an admissible coordinate cell observable are admissible in the
target cell**: `F ∈ 𝒜(Q_κ) ⇒ F^{[κ']} ∈ 𝒜(Q_{κ'})`. -/
theorem coordCellCopy_mem_admissible (O : Fin 3 → ℤ) (h : ℤ) {K : Fin 3 → ℕ}
    (κ κ' : ∀ μ, Fin (K μ))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * h) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    coordCellCopy γ O (fun _ ↦ h) κ κ' F ∈
      admissible s r ⊥ (realCell coordFrame O (2 * h) fun μ ↦ ((κ' μ : ℕ) : ℤ)) := by
  have a0 := coordCellMove_mem_admissible γ 0 O h _ rfl (κ' 0) hF
  have a1 := coordCellMove_mem_admissible γ 1 O h _
    (by rw [Function.update_of_ne (by decide)]) (κ' 1) a0
  have a2 := coordCellMove_mem_admissible γ 2 O h _
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]) (κ' 2) a1
  have hκ : Function.update (Function.update (Function.update (fun μ ↦ ((κ μ : ℕ) : ℤ)) 0
      ((κ' 0 : ℕ) : ℤ)) 1 ((κ' 1 : ℕ) : ℤ)) 2 ((κ' 2 : ℕ) : ℤ) = fun μ ↦ ((κ' μ : ℕ) : ℤ) := by
    funext μ; fin_cases μ <;> simp
  simp only [coordCellCopy, MeasureTheory.GibbsMeasure.cellMove, Fin.foldl_succ, Fin.foldl_zero]
  exact hκ ▸ a2

include hγ hγγ in
/-- **The carrier's fold moves are the source's copies** (QED3.tex 31a47c5 L2025–2040): if `G`
reads `F ∈ 𝒜(Q_κ)` on `∏ᵢ ℤ/mᵢ`, the move `cellMove` of `G` to the cell `κ'` through
`chamberCellCopy` (the factor of `chamberFold`) reads the source's copy
`coordCellCopy γ O h κ κ' F`. -/
theorem cellMove_chamberCellCopy_eq_quotRead (hr : r ≠ 0) (hN : ∀ μ, 2 ≤ m μ)
    (O : Fin 3 → ℤ) (h : ℤ) {K : Fin 3 → ℕ} (κ κ' : ∀ μ, Fin (K μ))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * h) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {G : ConfigEven s (cubicProjHom m) r}
    (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead (cubicProjHom m) r F q) (q) :
    (MeasureTheory.GibbsMeasure.cellMove (fun μ I J ↦ chamberCellCopy hγ hγγ μ (hN μ) (O μ) h I J)
        κ G κ' q : ExteriorAlgebra ℂ _) =
      quotRead (cubicProjHom m) r (coordCellCopy γ O (fun _ ↦ h) κ κ' F) q := by
  have a0 := coordCellMove_mem_admissible γ 0 O h _ rfl (κ' 0) hF
  have a1 := coordCellMove_mem_admissible γ 1 O h _
    (by rw [Function.update_of_ne (by decide)]) (κ' 1) a0
  have r0 := chamberCellCopy_apply_eq_quotRead hγ hγγ hr 0 (hN 0) (O 0) h (κ 0) (κ' 0) hF hG
  have r1 := chamberCellCopy_apply_eq_quotRead hγ hγγ hr 1 (hN 1) (O 1) h (κ 1) (κ' 1) a0 r0
  have r2 := chamberCellCopy_apply_eq_quotRead hγ hγγ hr 2 (hN 2) (O 2) h (κ 2) (κ' 2) a1 r1
  simp only [coordCellCopy, MeasureTheory.GibbsMeasure.cellMove, Fin.foldl_succ, Fin.foldl_zero]
  exact r2 q

end CoordCopyRead3

/-! ### The source's functionals of the two tori -/

section SourceSides

variable {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] {r : ℝ}

/-- **The source's fold of an evaluated cover observable is the product of the evaluations of its
source's copies** (QED3.tex 31a47c5 L2025–2041): for `F ∈ 𝒜(Q_κ)`,
`Fold_C (ι F) = ∏_{κ'} ι (F^{[κ']})` on `∏ᵢ ℤ/Lᵢ` (`cellMove_chamberCellCopy_eq_quotRead`). -/
theorem coe_chamberFold_quotRead {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] (hr : r ≠ 0)
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0) (hN : ∀ μ, 2 ≤ L μ)
    (O : Fin 3 → ℤ) (h : ℤ) {K : Fin 3 → ℕ} (κ : ∀ μ, Fin (K μ))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * h) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (c : Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1) :
    (chamberFold hγ hγγ hN O (fun _ ↦ h) κ (fun q ↦ ⟨quotRead (cubicProjHom L) r F q,
        quotRead_mem_even hF _ q⟩ : ConfigEven s (cubicProjHom L) r) c : ExteriorAlgebra ℂ _) =
      ((∏ κ' : ∀ μ, Fin (K μ), ⟨quotRead (cubicProjHom L) r
        (coordCellCopy γ O (fun _ ↦ h) κ κ' F) c,
        quotRead_mem_even (coordCellCopy_mem_admissible O h κ κ' hF) _ c⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ ((((∀ i, ZMod (L i)) × SignedPerm (Fin 3)) ×
            s) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ ((((∀ i, ZMod (L i)) × SignedPerm (Fin 3)) ×
              s) ×ₗ Fin 2 → ℂ)) := by
  rw [chamberFold, Finset.prod_apply]
  congr 1
  refine Finset.prod_congr rfl fun κ' _ ↦ Subtype.ext ?_
  exact cellMove_chamberCellCopy_eq_quotRead hγ hγγ hr hN O h κ κ' hF
    (G := fun q ↦ ⟨quotRead (cubicProjHom L) r F q, quotRead_mem_even hF _ q⟩) (fun _ ↦ rfl) c

end SourceSides

/-! ### The spin substitutions of the cover observables -/

section CoverSpin

variable {n : ℕ} {s : Type*} [Fintype s]

/-- **The spin substitution of the generators of the cover**: `ψ_α(x) ↦ ∑_β A_{βα} ψ_β(x)` and
`ψ̄_α(x) ↦ ∑_β B_{βα} ψ̄_β(x)` at every chamber site `x` (the cover form of
`pairMap (1 ⊗ A) (1 ⊗ B)`). -/
def coverSpin (A B : Matrix s s ℂ) : (CoverGen n s →₀ ℂ) →ₗ[ℂ] (CoverGen n s →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun q ↦ ∑ β, (if (ofLex q).2 = 0 then A β (ofLex q).1.2
    else B β (ofLex q).1.2) • Finsupp.single (toLex (((ofLex q).1.1, β), (ofLex q).2)) (1 : ℂ)

/-- **The spin substitution on one generator.** -/
theorem coverSpin_single (A B : Matrix s s ℂ) (q : CoverGen n s) (a : ℂ) :
    coverSpin A B (Finsupp.single q a) = a • ∑ β, (if (ofLex q).2 = 0 then A β (ofLex q).1.2
      else B β (ofLex q).1.2) • Finsupp.single (toLex (((ofLex q).1.1, β), (ofLex q).2)) 1 := by
  rw [coverSpin, Finsupp.linearCombination_single]

/-- **A double sum of scalar multiples, regrouped by the outer vectors.** -/
theorem sum_smul_sum_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (c : s → ℂ) (d : s → s → ℂ)
    (u : s → M) : ∑ β, c β • ∑ δ, d δ β • u δ = ∑ δ, (∑ β, d δ β * c β) • u δ := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [mul_comm]

/-- **The reflected image of a generator written in coordinates** (`coverReflImage`). -/
theorem coverReflImage_toLex (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (v : Fin (n + 1) → ℤ) (σ : SignedPerm (Fin (n + 1))) (α : s) (i : Fin 2) :
    coverReflImage g J (toLex (((v, σ), α), i)) =
      -∑ δ, (if i = 0 then J δ α else J α δ) •
        Finsupp.single (toLex (((g • v, g.right * σ), δ), i.rev)) (1 : ℂ) :=
  rfl

/-- **The spin substitution of the reflected generators**:
`ℓ(Θ_J ψ_q) = -∑_δ M_{δα} ψ_δ(g x)`, `M = B J` on `ψ`, `M = A Jᵀ` on `ψ̄`. -/
theorem coverSpin_coverReflImage (A B : Matrix s s ℂ) (g : AffineSignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) (v : Fin (n + 1) → ℤ) (σ : SignedPerm (Fin (n + 1))) (α : s) (i : Fin 2) :
    coverSpin A B (coverReflImage g J (toLex (((v, σ), α), i))) =
      -∑ δ, (if i = 0 then (B * J) δ α else (A * Jᵀ) δ α) •
        Finsupp.single (toLex (((g • v, g.right * σ), δ), i.rev)) (1 : ℂ) := by
  rw [coverReflImage_toLex, map_neg, map_sum]
  simp only [map_smul, coverSpin_single, ofLex_toLex, one_smul]
  rw [sum_smul_sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 1
  fin_cases i <;> simp [Matrix.mul_apply]

/-- **The spin substitution of the spin-substituted reflection**: with `B J = J' A⋆` and
`A Jᵀ = J'ᵀ B⋆` (`⋆` the entrywise conjugate), `ℓ ∘ Θ_J = Θ_{J'} ∘ ℓ` on the generators. -/
theorem coverSpin_comp_coverReflection (A B : Matrix s s ℂ) (g : AffineSignedPerm (Fin (n + 1)))
    {J J' : Matrix s s ℂ} (hBJ : B * J = J' * A.map star) (hAJ : A * Jᵀ = J'ᵀ * B.map star) :
    (coverSpin A B).comp (coverReflection g J) = (coverReflection g J').comp (coverSpin A B) := by
  refine Finsupp.lhom_ext fun q a ↦ ?_
  obtain ⟨⟨⟨⟨v, σ⟩, α⟩, i⟩, rfl⟩ := toLex.surjective q
  have hR : coverReflection g J' (coverSpin A B (Finsupp.single (toLex (((v, σ), α), i)) a)) =
      star a • ∑ β, star (if i = 0 then A β α else B β α) •
        -∑ δ, (if i = 0 then J' δ β else J' β δ) •
          Finsupp.single (toLex (((g • v, g.right * σ), δ), i.rev)) (1 : ℂ) := by
    rw [coverSpin_single, map_smulₛₗ, map_sum]
    simp only [ofLex_toLex, map_smulₛₗ, coverReflection_single, starRingEnd_apply, star_one,
      one_smul, coverReflImage_toLex]
    rfl
  have hcoef : ∀ δ, (if i = 0 then (B * J) δ α else (A * Jᵀ) δ α) =
      ∑ β, (if i = 0 then J' δ β else J' β δ) * star (if i = 0 then A β α else B β α) := by
    intro δ
    fin_cases i
    · simpa [Matrix.mul_apply] using congrFun (congrFun hBJ δ) α
    · simpa [Matrix.mul_apply] using congrFun (congrFun hAJ δ) α
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coverReflection_single, map_smul,
    coverSpin_coverReflImage, hR]
  simp only [smul_neg, Finset.sum_neg_distrib]
  rw [sum_smul_sum_smul]
  simp only [Finset.smul_sum, smul_smul, hcoef, Finset.sum_smul]

/-- **The spin substitution intertwines the reflections of the Grassmann algebra of the cover**:
with `B J = J' A⋆` and `A Jᵀ = J'ᵀ B⋆`, `ℓ(Θ_J x) = Θ_{J'}(ℓ x)`. -/
theorem map_coverSpin_coverReflect (A B : Matrix s s ℂ) (g : AffineSignedPerm (Fin (n + 1)))
    {J J' : Matrix s s ℂ} (hBJ : B * J = J' * A.map star) (hAJ : A * Jᵀ = J'ᵀ * B.map star)
    (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    ExteriorAlgebra.map (coverSpin A B) (coverReflect g J x) =
      coverReflect g J' (ExteriorAlgebra.map (coverSpin A B) x) := by
  have hgen := coverSpin_comp_coverReflection A B g hBJ hAJ
  have h : (ExteriorAlgebra.map (coverSpin A B)).toRingHom.comp
      (mapSemilinear (coverReflection g J)) =
      (mapSemilinear (coverReflection g J')).comp
        (ExteriorAlgebra.map (coverSpin A B)).toRingHom := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, mapSemilinear_ι, map_apply_ι]
      exact congrArg (ι ℂ) (LinearMap.congr_fun hgen m)
  rw [coverReflect_apply, coverReflect_apply, map_reverse]
  exact congrArg CliffordAlgebra.reverse (RingHom.congr_fun h x)

end CoverSpin

/-! ### The coordinate chessboard estimate at the source's objects -/

section CoordinateSourceChessboard

open scoped ComplexOrder

/-- **The untranslated axis-gauged background of `D(a, 2a, c)` in its trivialization**
(`diagTorusBackground_mul_gaugeLinkField_mk_eq_zpow`, `v = 0`). -/
theorem diagTorusAxisGauged_linkEquiv {a c : ℕ} [NeZero a] [NeZero c] (y : Fin 3 → ℤ)
    (ν : Fin 3) :
    (diagTorusBackground a (2 * a) c 1 1 1 *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          (diagTorusAxisGauge a c))
      (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) y, ν)) =
      (diagTorusAxisTrivialization a c 0 y)⁻¹ *
        diagTorusAxisTrivialization a c 0 (y + Pi.single ν 1) := by
  refine (diagTorusBackground_mul_gaugeLinkField_mk_eq_zpow y ν).trans ?_
  unfold diagTorusAxisTrivialization
  simp only [add_zero]
  rw [← _root_.zpow_neg, ← _root_.zpow_add]
  congr 1
  ring

/-- **The untranslated antiperiodic background of the rectangular torus in its trivialization**
(`pullbackLinkField_translate_cubicBackground_linkEquiv`, `v = 0`), in every dimension:
`cubicBackground L 1 (p y → p y + e_ν) = b(y)⁻¹ b(y + e_ν)`, `b = coordTorusTrivialization L 0`. -/
theorem cubicBackground_linkEquiv_trivialization {n : ℕ} {L : Fin (n + 1) → ℕ}
    [∀ i, NeZero (L i)] (y : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) :
    cubicBackground L 1 (linkEquiv (cubicProjHom L y, ν)) =
      (coordTorusTrivialization L 0 y)⁻¹ * coordTorusTrivialization L 0 (y + Pi.single ν 1) := by
  have h := pullbackLinkField_translate_cubicBackground_linkEquiv (L := L) 0 y ν
  rw [pullbackLinkField, AbelianGauge.cellMap_translate, AbelianGauge.orientation_translate,
    _root_.zpow_one] at h
  have h' : cubicBackground L 1 (linkEquiv (cubicProjHom L y + cubicProjHom L 0, ν)) =
      (coordTorusTrivialization L 0 y)⁻¹ * coordTorusTrivialization L 0 (y + Pi.single ν 1) := h
  rwa [map_zero, add_zero] at h'

/-- **A background pulled back to a quotient presentation of the rectangular torus**
(`φ = cubicQuotientIsometry N`, `Γ = ker (cubicProjHom N)`, identity directions, signs `+1`):
on the link `v → v + e_ν` of `ℤⁿ⁺¹ ⧸ Γ`, `φ^* τ` reads `τ` on the link `p v → p v + e_ν`,
`p = cubicProjHom N` (`pullbackLinkField_linkEquiv`). -/
theorem pullbackLinkField_cubicQuotientIsometry_linkEquiv {n : ℕ} (N : Fin (n + 1) → ℕ)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ)
    (τ : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1 → Circle) (v : Fin (n + 1) → ℤ)
    (ν : Fin (n + 1)) :
    pullbackLinkField (cubicQuotientIsometry N hΓ) τ (linkEquiv (QuotientAddGroup.mk' Γ v, ν)) =
      τ (linkEquiv (cubicProjHom N v, ν)) := by
  rw [pullbackLinkField_linkEquiv]
  have hs : (cubicQuotientIsometry N hΓ).sign ν = 1 := rfl
  have hd : (cubicQuotientIsometry N hΓ).dirs ν = ν := rfl
  rw [hs, hd, ite_eq_right (show ¬((1 : ℤˣ) = -1) by decide), sub_zero, Units.val_one,
    zpow_one]
  rfl

/-- **The two presentations of the rectangular torus carry one functional of the evaluations**
(`ℤⁿ⁺¹ ⧸ Γ` and `∏ᵢ ℤ/Nᵢ`, `Γ = ker (cubicProjHom N)`): on the background `φ^* τ` pulled back
along `φ = cubicQuotientIsometry N`, the functional of a product of evaluations `ι F_i` on
`ℤⁿ⁺¹ ⧸ Γ` is the functional of the same product on `∏ᵢ ℤ/Nᵢ` on `τ`
(`chamberFunctional_pullbackConfig` with the spin intertwiner `1`,
`map_isometrySubst_quotRead_cubicQuotientIsometry`). -/
theorem chamberFunctional_cubicQuotientIsometry_prod_quotRead {n : ℕ} {s : Type*} [Fintype s]
    [DecidableEq s] (N : Fin (n + 1) → ℕ) [∀ i, NeZero (N i)]
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ)
    [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [DecidableEq ((Fin (n + 1) → ℤ) ⧸ Γ)]
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (((∀ i, ZMod (N i)) × SignedPerm (Fin (n + 1))) × s)]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ} (hr : 0 < r)
    (τ : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1 → Circle) {ι : Type*} [Fintype ι]
    {Γ' : AddSubgroup (Fin (n + 1) → ℤ)} {U : ι → Set (Fin (n + 1) → ℝ)}
    {F : ι → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ i, F i ∈ admissible s r Γ' (U i)) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (pullbackLinkField (cubicQuotientIsometry N hΓ) τ) r
        (fun c ↦ ((∏ i, ⟨quotRead (QuotientAddGroup.mk' Γ) r (F i) c,
          quotRead_mem_even (hF i) _ c⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
              ExteriorAlgebra ℂ _)) =
      chamberFunctional (cubicProjHom N) γ w ρ M τ r
        (fun c ↦ ((∏ i, ⟨quotRead (cubicProjHom N) r (F i) c, quotRead_mem_even (hF i) _ c⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ
            ((((∀ i, ZMod (N i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
              ExteriorAlgebra ℂ _)) := by
  rw [chamberFunctional_pullbackConfig (cubicQuotientIsometry N hΓ) w ρ M τ hr (mul_one 1)
    (fun v ↦ by
      rw [Matrix.one_mul, Matrix.mul_one, signedPerm_cubicQuotientIsometry, one_smul])]
  refine congrArg (chamberFunctional _ γ w ρ M τ r) (funext fun c ↦ ?_)
  have hx : ∀ i, ExteriorAlgebra.map (isometrySubst (cubicQuotientIsometry N hΓ) 1 1)
      (quotRead (QuotientAddGroup.mk' Γ) r (F i)
        (pullbackConfig (cubicQuotientIsometry N hΓ) r 1 c)) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ
        ((((∀ i, ZMod (N i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) := fun i ↦ by
    rw [map_isometrySubst_quotRead_cubicQuotientIsometry N hΓ hr.ne' (hF i) c]
    exact quotRead_mem_even (hF i) _ c
  refine (algHom_coe_prod_even
    (ExteriorAlgebra.map (isometrySubst (cubicQuotientIsometry N hΓ) 1 1)) Finset.univ
    (fun i ↦ ⟨quotRead (QuotientAddGroup.mk' Γ) r (F i)
      (pullbackConfig (cubicQuotientIsometry N hΓ) r 1 c), quotRead_mem_even (hF i) _ _⟩)
    hx).trans ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Subtype.ext ?_
  exact map_isometrySubst_quotRead_cubicQuotientIsometry N hΓ hr.ne' (hF i) c

/-- **The source's `Z_C[Fold_C G]` on a quotient presentation of the rectangular torus is the
carrier's fold on `∏ᵢ ℤ/Lᵢ`** ([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2036–2041, at
`𝕋 = ℤ³ ⧸ Γ`, `Γ = ker (cubicProjHom L)`): for any covering presentation `(τ, b)` of `ℤ³ ⧸ Γ`
with the source's characters `-1` and `F ∈ 𝒜(Q_κ)`, if `coordTorusTrivialization L 0 = 1` on
the fermion sites of every cell, the functional of the product over the cells `κ'` of the
source's evaluations of the source's copies `F^{[κ']}` (`coordCellCopy`) is the carrier's
`Z_{τ_C}[chamberFold (quotRead F)]` on `∏ᵢ ℤ/Lᵢ`, `τ_C = cubicBackground L 1`
(`chamberFunctional_prod_coverTwist_eq_quotRead` with the reference presentation `φ^* τ_C`,
`chamberFunctional_cubicQuotientIsometry_prod_quotRead`, `coe_chamberFold_quotRead`). -/
theorem chamberFunctional_coordTorusQuot_coverTwist_fold_eq_chamberFold {s : Type*}
    [Fintype s] [DecidableEq s] [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
    {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {Γ : AddSubgroup (Fin 3 → ℤ)}
    (hΓ : (cubicProjHom L).ker = Γ) [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
    [LinearOrder (((∀ i, ZMod (L i)) × SignedPerm (Fin 3)) × s)] {r : ℝ} (hr : 0 < r)
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (hN : ∀ μ, 2 ≤ L μ) (O : Fin 3 → ℤ) (h : ℤ) {K : Fin 3 → ℕ} (κ : ∀ μ, Fin (K μ))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * h) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle} {b : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' Γ y, ν)) = (b y)⁻¹ * b (y + Pi.single ν 1))
    (hb : ∀ y μ, b (y + (L μ : ℤ) • Pi.single μ 1) = -b y)
    (hb₁ : ∀ (κ' : ∀ μ, Fin (K μ)) y, cube (intVec y) (1 / 2) ⊆
      realCell coordFrame O (2 * h) (fun μ ↦ ((κ' μ : ℕ) : ℤ)) →
        coordTorusTrivialization L 0 y = 1) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r (fun c ↦ ((∏ κ' : ∀ μ, Fin (K μ),
        ⟨coverTwist (QuotientAddGroup.mk' Γ) b (liftRead (QuotientAddGroup.mk' Γ)
          (coordCellCopy γ O (fun _ ↦ h) κ κ' F) c),
        coverTwist_mem_even _ b (apply_mem_even_of_mem_admissible
          (coordCellCopy_mem_admissible O h κ κ' hF) _)⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (cubicProjHom L) γ w ρ M (cubicBackground L 1) r (fun c ↦
        (chamberFold hγ hγγ hN O (fun _ ↦ h) κ (fun q ↦ ⟨quotRead (cubicProjHom L) r F q,
          quotRead_mem_even hF _ q⟩ : ConfigEven s (cubicProjHom L) r) c :
            ExteriorAlgebra ℂ _)) := by
  have hker : ∀ g, QuotientAddGroup.mk' Γ g = 0 → cubicProjHom L g = 0 := fun g hg ↦ by
    have h' : g ∈ (cubicProjHom L).ker := by
      rw [hΓ]
      exact (QuotientAddGroup.eq_zero_iff g).1 hg
    exact h'
  rw [chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective Γ) γ w ρ M hτ
    (fun y ν ↦ (pullbackLinkField_cubicQuotientIsometry_linkEquiv L hΓ _ y ν).trans
      (cubicBackground_linkEquiv_trivialization y ν))
    (fun v g hg ↦ inv_mul_add_cubicProjHom hb (coordTorusTrivialization_add_smul_single 0) v g
      (hker g hg))
    (fun κ' ↦ coordCellCopy_mem_admissible O h κ κ' hF) hb₁,
    chamberFunctional_cubicQuotientIsometry_prod_quotRead L hΓ γ w ρ M hr (cubicBackground L 1)
      (fun κ' ↦ coordCellCopy_mem_admissible O h κ κ' hF)]
  congr 1
  funext c
  exact (coe_chamberFold_quotRead hr.ne' hγ hγγ hN O h κ hF c).symm

/-- **A cell of width one has no fermion site**: `y + [-½, ½]³ ⊄ Q_κ` for the open coordinate
cells of doubled width `2` (`boxSites_realCell_coordFrame_eq_empty`). -/
theorem not_cube_subset_realCell_coordFrame_two (O κ : Fin 3 → ℤ) (y : Fin 3 → ℤ) :
    ¬ cube (intVec y) (1 / 2) ⊆ realCell coordFrame O 2 κ := fun hy ↦ by
  have h := boxSites_realCell_coordFrame_eq_empty (s := Unit) O κ (le_refl (2 : ℤ))
  have hmem : (((y, (1 : SignedPerm (Fin 3))), ()) : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × Unit) ∈
      boxSites (s := Unit) (realCell coordFrame O 2 κ) := hy
  rw [h] at hmem
  exact hmem

/-- **The cell counts of the source's coordinate tori exist** (witness of the hypotheses
`ha`, `ha'`, `hc` of `norm_chamberFunctional_diagTorus_source_le_prod_coordFold`,
AxisSiteChessboard): for `a, c ∈ 2hℤ` positive, there are `N` with `a = (2N₀ + 2) h`,
`4a = (2N₁ + 2) h`, `c = (2N₂ + 2) h` (QED3.tex 31a47c5 L2073). -/
theorem exists_coordTorus_cellCounts {a c H : ℕ} (ha0 : 0 < a) (hc0 : 0 < c)
    (ha : 2 * H ∣ a) (hc : 2 * H ∣ c) :
    ∃ N : Fin 3 → ℕ, (a : ℤ) = (2 * N 0 + 2) * H ∧ 4 * (a : ℤ) = (2 * N 1 + 2) * H ∧
      (c : ℤ) = (2 * N 2 + 2) * H := by
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨u, rfl⟩ := hc
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · simp [h0] at ha0
    · exact h0
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · simp [h0] at hc0
    · exact h0
  refine ⟨![t - 1, 4 * t - 1, u - 1], ?_, ?_, ?_⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> push_cast [Nat.cast_sub (by omega : 1 ≤ t),
        Nat.cast_sub (by omega : 1 ≤ 4 * t), Nat.cast_sub (by omega : 1 ≤ u)] <;> ring

variable [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

end CoordinateSourceChessboard

end AbelianGauge
