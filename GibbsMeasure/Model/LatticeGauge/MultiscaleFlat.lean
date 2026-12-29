/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleWindow
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanGreen

/-!
# The flat multiscale operator and its `L²` decay

On the fine torus `(ℤ/n)^ι` with nested domains of blocks, the **flat multiscale operator**

  `B = ∇ᵀ∇ + ∑_c W(c) 1_c 1_cᵀ`

(`flatMultiscaleOperator`; `∇` the lattice gradient `torusGradient`, `c` the cells of the layers,
`W(c) = a ℓ(c)^{-2-d}`, and `flatCellPenalty` the second term) is the multiscale covariant operator
of `LatticeGauge.MultiscaleGreen` at the trivial gauge field, with one colour and the axial cell
sum, read on real vectors (`multiscaleOperator_one_eq`): the transport of the trivial field is `1`
(`layerTransport_one`), so the cell sum reads each cell with weight `1`
(`layerCellSumMatrix_one_apply`). It is invertible for `a > 0` (`isUnit_det_flatMultiscaleOperator`)
and inherits the weighted `L²` decay of its inverse and of the gradient of its inverse
(`exists_abs_dotProduct_inv_flatMultiscaleOperator_mulVec_le`; T. Bałaban, CMP 99 (1985) (3.46),
first two bounds, at `U = 1`), with constants depending on `d` and `a` only, from the cell bound
at `θ = 1/2`, `ε₀ = 0` and a rate `ε ≤ 1` of error `< 1`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

section Flat

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

variable (ι n) in
/-- The lattice gradient of the torus `(ℤ/n)^ι` as a matrix. -/
noncomputable abbrev torusGradient : Matrix (LatticeLink (ι → ZMod n) ι) (ι → ZMod n) ℝ :=
  LinearMap.toMatrix' (gradient (X := ι → ZMod n) (ι := ι) (Pi.single · 1))

theorem torusGradient_mulVec (w : (ι → ZMod n) → ℝ) (l : LatticeLink (ι → ZMod n) ι) :
    (torusGradient ι n *ᵥ w) l = w (l.site + Pi.single l.dir 1) - w l.site := by
  rw [torusGradient, LinearMap.toMatrix'_mulVec, gradient_apply]
  rfl

/-- **The flat cell penalty** `∑_c W(c) 1_c 1_cᵀ` of the cells of the layers. -/
noncomputable def flatCellPenalty (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ) :
    Matrix (ι → ZMod n) (ι → ZMod n) ℝ :=
  of fun z y ↦ if layerCorner L k Ω z = layerCorner L k Ω y then
    cellWeight L k Ω a (layerCorner L k Ω z) else 0

/-- **The flat multiscale operator** `∇ᵀ∇ + ∑_c W(c) 1_c 1_cᵀ`. -/
noncomputable def flatMultiscaleOperator (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ) :
    Matrix (ι → ZMod n) (ι → ZMod n) ℝ :=
  (torusGradient ι n)ᵀ * torusGradient ι n + flatCellPenalty L k Ω a

omit [LinearOrder ι] [NeZero n] in
/-- **The transport of the trivial gauge field is `1`.** -/
theorem layerTransport_one [DecidableEq ι] {G : Type*} [Group G] (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (x : ι → ZMod n) :
    layerTransport o L k Ω (1 : LatticeLink (ι → ZMod n) ι → G) x = 1 := by
  rw [layerTransport]
  generalize layerCorner L k Ω x = y
  generalize axialWord o _ = w
  induction w generalizing y with
  | nil => rfl
  | cons s w ih =>
    simp only [pathHolonomy, stepTransport, Pi.one_apply, inv_one, ite_self, one_mul, ih]

omit [NeZero n] in
/-- **The cell sum of the trivial gauge field** reads each cell with weight `1`. -/
theorem layerCellSumMatrix_one_apply (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (b y : (ι → ZMod n) × Unit) :
    layerCellSumMatrix (κ := Unit) o L k Ω 1 b y =
      if layerCorner L k Ω y.1 = b.1 then 1 else 0 := by
  simp only [layerCellSumMatrix, of_apply, layerTransport_one]
  split_ifs
  · obtain ⟨_, ⟨⟩⟩ := b
    obtain ⟨_, ⟨⟩⟩ := y
    simp
  · rfl

/-- **At the trivial gauge field the multiscale operator is the flat one**, read on real
vectors. -/
theorem multiscaleOperator_one_eq (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ) :
    multiscaleOperator (κ := Unit) L k Ω 1 (layerCellSumMatrix o L k Ω 1) a =
      chartMatrix (siteUnitChart (ι → ZMod n)) (siteUnitChart (ι → ZMod n))
        (flatMultiscaleOperator L k Ω a) := by
  have hD : (torusDiffMatrix (n := n) (ι := ι) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        torusDiffMatrix (n := n) (ι := ι) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) =
      chartMatrix (siteUnitChart (ι → ZMod n)) (siteUnitChart (ι → ZMod n))
        ((torusGradient ι n)ᵀ * torusGradient ι n) := by
    rw [torusDiffMatrix, covariantDiffMatrix_one_eq, ← chartMatrix_transpose,
      ← chartMatrix_mul]
  rw [multiscaleOperator, multiscaleOperatorW, hD, flatMultiscaleOperator, chartMatrix_add]
  congr 1
  ext z y
  obtain ⟨z, ⟨⟩⟩ := z
  obtain ⟨y, ⟨⟩⟩ := y
  rw [Matrix.mul_apply, chartMatrix_apply]
  simp only [mul_diagonal, conjTranspose_apply, layerCellSumMatrix_one_apply,
    Fintype.sum_prod_type, Fintype.univ_unit, sum_singleton]
  rw [sum_eq_single (layerCorner L k Ω z)]
  · simp only [flatCellPenalty, of_apply, siteUnitChart, Equiv.symm_symm,
      Equiv.prodPUnit_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

omit [Fintype ι] [NeZero n] in
/-- The plaquettes of the trivial gauge field are `1`. -/
theorem norm_plaquetteHolonomy_one_sub_one (p : LatticePlaquette (ι → ZMod n) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) p : unitary _) :
        EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit) - 1‖ = 0 := by
  simp [plaquetteHolonomy, squareHolonomy]

/-- The cell bound of the flat axial cell sum at `θ = 1/2`. -/
theorem isCellAverage_layerCellSumMatrix_one {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 ≤ a) :
    IsCellAverage L k Ω 1 (layerCellSumMatrix (κ := Unit) (univ : Finset ι).toList L k Ω 1) a
      (cellBound (Fintype.card ι) (1 / 2) a 0) :=
  isCellAverage_layerCellSumMatrix hgeom (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    le_rfl (fun c _ p _ ↦ by rw [norm_plaquetteHolonomy_one_sub_one]; simp) (by norm_num)
    (by norm_num) ha

omit [LinearOrder ι] in
theorem cellBound_one_pos [Nonempty ι] {a : ℝ} (ha : 0 < a) :
    0 < cellBound (Fintype.card ι) (1 / 2) a 0 := by
  refine cellBound_half_pos ?_
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, lt_min_iff]
  exact ⟨by positivity, ha⟩

/-- **The flat multiscale operator is invertible** for `a > 0`. -/
theorem isUnit_det_flatMultiscaleOperator [Nonempty ι] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a) :
    IsUnit (flatMultiscaleOperator L k Ω a).det := by
  have hγ := cellBound_one_pos (ι := ι) ha
  have hQ := isCellAverage_layerCellSumMatrix_one (n := n) hgeom ha.le
  have hL0 : 0 < L := hgeom.one_le
  have hU := isUnit_of_sum_mul_norm_sq_le (A := multiscaleOperator (κ := Unit) L k Ω 1
      (layerCellSumMatrix (univ : Finset ι).toList L k Ω 1) a)
    (Γ := fun b ↦ cellBound (Fintype.card ι) (1 / 2) a 0 / layerScale L k Ω b.1 ^ 2)
    (fun b ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL0 b.1; positivity)
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hL0 hgeom.nested
      hgeom.block ha.le hQ.cell)
  rw [multiscaleOperator_one_eq, isUnit_iff_isUnit_det, det_chartMatrix] at hU
  rw [isUnit_iff_ne_zero] at hU ⊢
  exact_mod_cast hU

end Flat

/-! ### Weighted `L²` decay -/

section Decay

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- The complex pairing of real vectors read on two charts is the real pairing. -/
theorem star_dotProduct_chartMatrix_mulVec_ofReal {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (e : α ≃ γ) (e' : β ≃ δ) (T : Matrix α β ℝ) (x : α → ℝ)
    (y : β → ℝ) :
    star (fun j ↦ (x (e.symm j) : ℂ)) ⬝ᵥ (chartMatrix e e' T *ᵥ fun j ↦ (y (e'.symm j) : ℂ)) =
      ((x ⬝ᵥ (T *ᵥ y) : ℝ) : ℂ) := by
  have h : chartMatrix e e' T *ᵥ (fun j ↦ (y (e'.symm j) : ℂ)) =
      fun j ↦ ((T *ᵥ y) (e.symm j) : ℂ) := by
    funext j
    simp only [mulVec, dotProduct, chartMatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Fintype.sum_equiv e'.symm _ _ fun k ↦ rfl
  rw [h]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl

omit [LinearOrder ι] in
/-- The weighted sum of a real vector read on the unit chart. -/
theorem sum_norm_ofReal_sq_div {X : Type*} [Fintype X] (g : X → ℝ) (w : X → ℝ) {γ : ℝ} :
    ∑ x : X × Unit, ‖((g ((siteUnitChart X).symm x)) : ℂ)‖ ^ 2 / (γ / w x.1 ^ 2) =
      γ⁻¹ * ∑ x, g x ^ 2 * w x ^ 2 := by
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.prodPUnit X) _ _ fun x ↦ ?_
  obtain ⟨x, ⟨⟩⟩ := x
  simp only [siteUnitChart, Equiv.symm_symm, Equiv.prodPUnit_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [div_div_eq_mul_div]
  ring

variable (ι) in
/-- **Weighted `L²` decay of the flat multiscale Green function and of its gradient** (T. Bałaban,
CMP 99 (1985) (3.46), first two bounds, at `U = 1`): for `a > 0` there are a rate `ε > 0` and `C`
such that on every torus, for every multiscale geometry, every `f` supported on `F` and every
`D₀`: for `g` with `ε ρ_F ≥ D₀` on its support,
`|⟨g, B⁻¹ f⟩| ≤ C e^{-D₀} (∑ g² ℓ²)^{1/2} (∑ f² ℓ²)^{1/2}`, and for `h` on the bonds with
`ε ρ_F ≥ D₀` at their initial sites,
`|⟨h, ∇ B⁻¹ f⟩| ≤ C e^{-D₀} ‖h‖ (∑ f² ℓ²)^{1/2}`, `ρ_F` the layer distance to `F`. -/
theorem exists_abs_dotProduct_inv_flatMultiscaleOperator_mulVec_le [Nonempty ι] {a : ℝ}
    (ha : 0 < a) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω → ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty)
      (f : (ι → ZMod n) → ℝ), (∀ y, f y ≠ 0 → y ∈ F) → ∀ D₀ : ℝ,
      (∀ g : (ι → ZMod n) → ℝ, (∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x) →
        |g ⬝ᵥ ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f)| ≤
          C * Real.exp (-D₀) * (Real.sqrt (∑ x, g x ^ 2 * layerScale L k Ω x ^ 2) *
            Real.sqrt (∑ x, f x ^ 2 * layerScale L k Ω x ^ 2))) ∧
      (∀ h : LatticeLink (ι → ZMod n) ι → ℝ,
        (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.site) →
        |h ⬝ᵥ (torusGradient ι n *ᵥ ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f))| ≤
          C * Real.exp (-D₀) * (Real.sqrt (∑ b, h b ^ 2) *
            Real.sqrt (∑ x, f x ^ 2 * layerScale L k Ω x ^ 2))) := by
  set d := Fintype.card ι
  set γ := cellBound d (1 / 2) a 0
  have hγ : 0 < γ := cellBound_one_pos ha
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one d 1 a γ
  set s := multiscaleError d 1 a γ ε
  have hs0 : 0 ≤ s := multiscaleError_nonneg ha.le hγ
  set η := Real.sqrt (2 * (1 + 16 * d * 1 ^ 2 * ε ^ 2 / γ))
  set C₁ := (1 - s)⁻¹ * γ⁻¹
  set C₂ := η * (1 - s)⁻¹ * Real.sqrt γ⁻¹
  have hs1 : 0 < 1 - s := by linarith
  refine ⟨ε, max C₁ C₂, hε, le_max_of_le_left (by positivity), fun n _ L k Ω hgeom F hF f hf D₀ ↦
    ⟨fun g hg ↦ ?_, fun h hh ↦ ?_⟩⟩
  all_goals
    set e := siteUnitChart (ι → ZMod n)
    set Q := layerCellSumMatrix (κ := Unit) (univ : Finset ι).toList L k Ω 1
    have hQ := isCellAverage_layerCellSumMatrix_one (n := n) hgeom ha.le
    have hdet := isUnit_det_flatMultiscaleOperator hgeom ha
    have hinv : (multiscaleOperator (κ := Unit) L k Ω 1 Q a)⁻¹ =
        chartMatrix e e (flatMultiscaleOperator L k Ω a)⁻¹ := by
      rw [multiscaleOperator_one_eq, chartMatrix_inv _ _ hdet]
    have hf' : ∀ x : (ι → ZMod n) × Unit, (f (e.symm x) : ℂ) ≠ 0 → x.1 ∈ F := fun x hx ↦
      hf _ (by exact_mod_cast hx)
    have hF0 : 0 ≤ Real.sqrt (∑ x, f x ^ 2 * layerScale L k Ω x ^ 2) := Real.sqrt_nonneg _
  · have hg' : ∀ x : (ι → ZMod n) × Unit, (g (e.symm x) : ℂ) ≠ 0 →
        D₀ ≤ ε * infLayerDist L k Ω F hF x.1 := fun x hx ↦ hg _ (by exact_mod_cast hx)
    have h1 := norm_star_dotProduct_inv_multiscaleOperator_mulVec_le hgeom ha.le hγ hQ hF hε.le
      (by rwa [Fintype.card_unit]) hf' hg'
    rw [hinv, star_dotProduct_chartMatrix_mulVec_ofReal, Complex.norm_real, Real.norm_eq_abs,
      Fintype.card_unit, sum_norm_ofReal_sq_div, sum_norm_ofReal_sq_div] at h1
    refine h1.trans ?_
    rw [Real.sqrt_mul (inv_pos.2 hγ).le, Real.sqrt_mul (inv_pos.2 hγ).le]
    have hγs : Real.sqrt γ⁻¹ * Real.sqrt γ⁻¹ = γ⁻¹ := Real.mul_self_sqrt (inv_pos.2 hγ).le
    have hG0 : 0 ≤ Real.sqrt (∑ x, g x ^ 2 * layerScale L k Ω x ^ 2) := Real.sqrt_nonneg _
    calc (1 - s)⁻¹ * Real.exp (-D₀) *
          (Real.sqrt γ⁻¹ * Real.sqrt (∑ x, g x ^ 2 * layerScale L k Ω x ^ 2) *
            (Real.sqrt γ⁻¹ * Real.sqrt (∑ x, f x ^ 2 * layerScale L k Ω x ^ 2)))
        = C₁ * Real.exp (-D₀) * (Real.sqrt (∑ x, g x ^ 2 * layerScale L k Ω x ^ 2) *
            Real.sqrt (∑ x, f x ^ 2 * layerScale L k Ω x ^ 2)) := by
          have hC : C₁ = (1 - s)⁻¹ * (Real.sqrt γ⁻¹ * Real.sqrt γ⁻¹) := by rw [hγs]
          rw [hC]; ring
      _ ≤ max C₁ C₂ * Real.exp (-D₀) * (Real.sqrt (∑ x, g x ^ 2 * layerScale L k Ω x ^ 2) *
            Real.sqrt (∑ x, f x ^ 2 * layerScale L k Ω x ^ 2)) := by
          gcongr
          exact le_max_left _ _
  · set e' := linkUnitChart ι (ι → ZMod n)
    have hh' : ∀ b : ((ι → ZMod n) × ι) × Unit, (h (e'.symm b) : ℂ) ≠ 0 →
        D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1 := fun b hb ↦ by
      obtain ⟨⟨x, μ⟩, ⟨⟩⟩ := b
      have he : e'.symm ((x, μ), ()) = ⟨x, μ⟩ := rfl
      rw [he] at hb
      exact hh ⟨x, μ⟩ (by exact_mod_cast hb)
    have h1 := norm_star_dotProduct_torusDiff_inv_multiscaleOperator_mulVec_le hgeom ha.le hγ hQ
      hF hε.le hε1 (by rwa [Fintype.card_unit]) hf' hh'
    have hD : torusDiffMatrix (n := n) (ι := ι) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) =
        chartMatrix e' e (torusGradient ι n) := by
      rw [torusDiffMatrix, covariantDiffMatrix_one_eq]
    rw [hinv, hD, mulVec_mulVec, ← chartMatrix_mul, star_dotProduct_chartMatrix_mulVec_ofReal,
      Complex.norm_real, Real.norm_eq_abs, Fintype.card_unit, sum_norm_ofReal_sq_div,
      ← mulVec_mulVec] at h1
    have hsum : ∑ b : ((ι → ZMod n) × ι) × Unit, ‖(h (e'.symm b) : ℂ)‖ ^ 2 = ∑ b, h b ^ 2 := by
      refine Fintype.sum_equiv e'.symm _ _ fun b ↦ ?_
      simp [Complex.norm_real, sq_abs]
    rw [hsum] at h1
    refine h1.trans ?_
    rw [Real.sqrt_mul (inv_pos.2 hγ).le]
    calc _ = C₂ * Real.exp (-D₀) * (Real.sqrt (∑ b, h b ^ 2) *
            Real.sqrt (∑ x, f x ^ 2 * layerScale L k Ω x ^ 2)) := by
          simp only [C₂, η, s, d, Nat.cast_one]
          ring
      _ ≤ max C₁ C₂ * Real.exp (-D₀) * (Real.sqrt (∑ b, h b ^ 2) *
            Real.sqrt (∑ x, f x ^ 2 * layerScale L k Ω x ^ 2)) := by
          gcongr
          exact le_max_right _ _

end Decay

end LatticeGauge.Multiscale
