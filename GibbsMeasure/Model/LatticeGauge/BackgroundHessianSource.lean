/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianGradient
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoercive
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedRightInverseBound

/-!
# Block sources for the raw Wilson inverse

Research reconstruction rs58 (1.13), at level zero. Both the based-bond and the
endpoint-incidence source conventions retain all their active bonds. The estimates
act on the reconstructed raw inverse itself, including its exterior output differences.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator
open Finset Matrix

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A source on the positive bonds based at one site costs at most one kernel bound
per direction. This summation lemma applies to any real operator-valued kernel. -/
theorem norm_sum_apply_le_of_site_source
    (s : Finset (LatticeLink (ι → ZMod n) ι)) (K : s → E →L[ℝ] F)
    (x c : ι → ZMod n) {C α m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hK : ∀ y, ‖K y‖ ≤ C * Real.exp (-(α * torusDist x y.1.site)))
    (f : s → E) (hf : ∀ y, ‖f y‖ ≤ m)
    (hs : ∀ y, y.1.site ≠ c → f y = 0) :
    ‖∑ y : s, K y (f y)‖ ≤
      Fintype.card ι * C * Real.exp (-(α * torusDist x c)) * m := by
  classical
  let t := Finset.univ.filter fun y : s ↦ y.1.site = c
  have hcard : (t.card : ℝ) ≤ Fintype.card ι := by
    have h := Finset.card_le_card_of_injOn (s := t)
      (t := Finset.univ.filter fun l : LatticeLink (ι → ZMod n) ι ↦ l.site = c)
      Subtype.val (fun y hy ↦ by
        simpa only [t, Finset.mem_coe, mem_filter, mem_univ, true_and] using hy)
      (fun _ _ _ _ h ↦ Subtype.ext h)
    exact (Nat.cast_le.2 h).trans (Abelian.card_filter_site_eq_le c)
  have he : (∑ y : s, K y (f y)) = ∑ y ∈ t, K y (f y) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ t)
    intro y _ hy
    have hy' : y.1.site ≠ c := by
      simpa only [t, Finset.mem_coe, mem_filter, mem_univ, true_and] using hy
    rw [hs y hy', map_zero]
  rw [he]
  calc
    _ ≤ ∑ y ∈ t, C * Real.exp (-(α * torusDist x c)) * m := by
      apply norm_sum_le_of_le
      intro y hy
      have hy' : y.1.site = c := (Finset.mem_filter.1 hy).2
      have hb := hK y
      rw [hy'] at hb
      exact ((K y).le_opNorm (f y)).trans
        (mul_le_mul hb (hf y) (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le))
    _ = (t.card : ℝ) * (C * Real.exp (-(α * torusDist x c)) * m) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card ι * (C * Real.exp (-(α * torusDist x c)) * m) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- The base of a bond meeting a singleton lies within one graph step of that site.
This includes collapsed periodic edges. -/
theorem torusDist_site_le_one_of_meets_singleton
    {l : LatticeLink (ι → ZMod n) ι} {x : ι → ZMod n}
    (h : l.Meets (Pi.single · 1) {x}) : torusDist l.site x ≤ 1 := by
  rcases h with h | h
  · rw [Set.mem_singleton_iff] at h
    rw [h, torusDist_self]
    norm_num
  · rw [Set.mem_singleton_iff] at h
    simpa only [h] using torusDist_add_single_le l.site l.dir

/-- Endpoint-incidence sources cost at most `2d` kernel bounds. Moving both bond bases
to their assigned endpoints accounts for the factor `exp (2α)`. -/
theorem norm_sum_apply_le_of_endpoint_source
    (s : Finset (LatticeLink (ι → ZMod n) ι)) (K : s → E →L[ℝ] F)
    (u x c : ι → ZMod n) (hux : torusDist u x ≤ 1)
    {C α m : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hm : 0 ≤ m)
    (hK : ∀ y, ‖K y‖ ≤ C * Real.exp (-(α * torusDist u y.1.site)))
    (f : s → E) (hf : ∀ y, ‖f y‖ ≤ m)
    (hs : ∀ y, ¬ y.1.Meets (Pi.single · 1) {c} → f y = 0) :
    ‖∑ y : s, K y (f y)‖ ≤
      2 * Fintype.card ι * C * Real.exp (2 * α) *
        Real.exp (-(α * torusDist x c)) * m := by
  classical
  let t := Finset.univ.filter fun y : s ↦ y.1.Meets (Pi.single · 1) {c}
  have hcard : (t.card : ℝ) ≤ 2 * Fintype.card ι := by
    have h := Finset.card_le_card_of_injOn (s := t)
      (t := Finset.univ.filter fun l : LatticeLink (ι → ZMod n) ι ↦
        c = l.site ∨ c = l.site + Pi.single l.dir 1)
      Subtype.val (fun y hy ↦ by
        simpa only [t, Finset.mem_coe, mem_filter, mem_univ, true_and, LatticeLink.Meets,
          Set.mem_singleton_iff, eq_comm] using hy)
      (fun _ _ _ _ h ↦ Subtype.ext h)
    have hc := h.trans (card_filter_eq_site_or_eq_target_le c)
    exact_mod_cast hc
  have he : (∑ y : s, K y (f y)) = ∑ y ∈ t, K y (f y) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ t)
    intro y _ hy
    have hy' : ¬ y.1.Meets (Pi.single · 1) {c} := by
      simpa only [t, Finset.mem_coe, mem_filter, mem_univ, true_and] using hy
    rw [hs y hy', map_zero]
  rw [he]
  calc
    _ ≤ ∑ y ∈ t, C * Real.exp (2 * α) * Real.exp (-(α * torusDist x c)) * m := by
      apply norm_sum_le_of_le
      intro y hy
      have hy' := torusDist_site_le_one_of_meets_singleton (Finset.mem_filter.1 hy).2
      have hdist : Real.exp (-(α * torusDist u y.1.site)) ≤
          Real.exp (2 * α) * Real.exp (-(α * torusDist x c)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have h₁ := torusDist_triangle x u c
        have h₂ := torusDist_triangle u y.1.site c
        rw [torusDist_comm x u] at h₁
        nlinarith only [h₁, h₂, hux, hy', hα]
      calc
        ‖K y (f y)‖ ≤ ‖K y‖ * ‖f y‖ := (K y).le_opNorm _
        _ ≤ (C * Real.exp (-(α * torusDist u y.1.site))) * m :=
          mul_le_mul (hK y) (hf y) (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
        _ ≤ (C * (Real.exp (2 * α) * Real.exp (-(α * torusDist x c)))) * m := by
          gcongr
        _ = _ := by ring
    _ = (t.card : ℝ) *
        (C * Real.exp (2 * α) * Real.exp (-(α * torusDist x c)) * m) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Fintype.card ι) *
        (C * Real.exp (2 * α) * Real.exp (-(α * torusDist x c)) * m) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

open Classical in
/-- Research reconstruction rs58 (1.13), for the actual raw Wilson inverse. The two
source conventions have respectively `d` and `2d` active bonds. The endpoint version
allows either endpoint to label the output and retains the printed safe `exp (2α)`.
The powers of the physical mesh are exactly two for values and one for differences. -/
theorem exists_dirichlet_backgroundHessian_source_bounds [Nonempty ι]
    {A κ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype κ]
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (b : κ → selfAdjoint A)
    (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)
    (S : Set (ι → ZMod n)) {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ min 1 (a / (16 * Fintype.card ι)))
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.Meets (Pi.single · 1) S →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ ε) :
    let s := Finset.univ.filter fun l : LatticeLink (ι → ZMod n) ι ↦
      l.Meets (Pi.single · 1) S
    let τℝ := Complex.reCLM.comp
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
    let α := -Real.log (1 - a / (2 * (a + 16 * Fintype.card ι))) / 2
    ∃ φ : EuclideanSpace ℝ (s × κ) →L[ℝ]
        (LatticeLink (ι → ZMod n) ι → selfAdjoint A),
      (∀ u l, φ u l = if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0) ∧
      let M := (Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
        (backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1)
      let u := (Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)) M⁻¹
      let g := fun (f : EuclideanSpace ℝ (s × κ)) l ↦
        (τ.toPreGNS (φ (u f) l : A) : τ.GNS)
      let dg := fun (f : EuclideanSpace ℝ (s × κ)) (l : LatticeLink (ι → ZMod n) ι) ν ↦
        (τ.toPreGNS (CubicalCochain.covariantFwdDiff (Pi.single ν 1)
          (fun x ↦ (Unitary.conjStarAlgAut ℂ A (W ⟨x, ν⟩)).toAlgEquiv.toLinearEquiv)
          (fun x ↦ (φ (u f) ⟨x, l.dir⟩ : A)) l.site) : τ.GNS)
      IsUnit M ∧ ∀ η : ℝ, 0 < η → ∀ m : ℝ, 0 ≤ m →
        ∀ f : EuclideanSpace ℝ (s × κ),
        (∀ y : s, ‖WithLp.toLp 2 (fun j ↦ f (y, j))‖ ≤ m) →
        (∀ c, (∀ y : s, y.1.site ≠ c → ∀ j, f (y, j) = 0) →
          (∀ l, η ^ 2 * ‖g f l‖ ≤ (2 * (Fintype.card ι : ℝ) / a) * η ^ 2 *
            Real.exp (-(α * torusDist l.site c)) * m) ∧
          (∀ l ν, η * ‖dg f l ν‖ ≤ (2 * (Fintype.card ι : ℝ) * (1 + Real.exp α) / a) *
            η * Real.exp (-(α * torusDist l.site c)) * m)) ∧
        (∀ c, (∀ y : s, ¬ y.1.Meets (Pi.single · 1) {c} → ∀ j, f (y, j) = 0) →
          ∀ l x, l.Meets (Pi.single · 1) {x} →
          (η ^ 2 * ‖g f l‖ ≤ (4 * (Fintype.card ι : ℝ) * Real.exp (2 * α) / a) *
            η ^ 2 * Real.exp (-(α * torusDist x c)) * m) ∧
          (∀ ν, η * ‖dg f l ν‖ ≤
            (4 * (Fintype.card ι : ℝ) * Real.exp (2 * α) * (1 + Real.exp α) / a) *
              η * Real.exp (-(α * torusDist x c)) * m)) := by
  intro s τℝ α
  let := InnerProductSpace.rclikeToReal ℂ τ.GNS
  obtain ⟨φ, hφ, hM, -, hα, T, D, hT, hD, hTb, hDb, -, -, -⟩ :=
    exists_dirichlet_backgroundHessian_gradient_bounds W τ htr b hb S ha hε hε₁ hW
  let M := (Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
    (backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1)
  let v (y : s) (f : EuclideanSpace ℝ (s × κ)) :=
    WithLp.toLp 2 (fun i ↦ ∑ j, M⁻¹ i (y, j) * f (y, j))
  have hsplit (f : EuclideanSpace ℝ (s × κ)) :
      (∑ y : s, v y f) = (Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)) M⁻¹ f := by
    ext i
    simp only [v, WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ y : s, ∑ j, M⁻¹ i (y, j) * f (y, j)) =
      ∑ z : s × κ, M⁻¹ i z * f z
    rw [Fintype.sum_prod_type]
  let J : A →ₗ[ℝ] τ.GNS :=
    (UniformSpace.Completion.toComplL : τ.PreGNS →L[ℝ] τ.GNS).toLinearMap.comp
      (τ.toPreGNS.restrictScalars ℝ).toLinearMap
  let B (l : LatticeLink (ι → ZMod n) ι) : EuclideanSpace ℝ (s × κ) →ₗ[ℝ] A :=
    (selfAdjoint.submodule ℝ A).subtype.comp
      ((LinearMap.proj l).comp φ.toLinearMap)
  let C (l : LatticeLink (ι → ZMod n) ι) (ν : ι) :=
    (((Unitary.conjStarAlgAut ℂ A (W ⟨l.site, ν⟩)).toAlgEquiv.toLinearMap.restrictScalars ℝ).comp
      (B ⟨l.site + Pi.single ν 1, l.dir⟩)) - B l
  have hTsum (l : LatticeLink (ι → ZMod n) ι) (f : EuclideanSpace ℝ (s × κ)) :
      (∑ y : s, T l y (WithLp.toLp 2 (fun j ↦ f (y, j)))) =
        J (B l ((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)) M⁻¹ f)) := by
    calc
      _ = ∑ y : s, (J.comp (B l)) (v y f) := by
        exact Finset.sum_congr rfl fun y _ ↦ hT l y (WithLp.toLp 2 (fun j ↦ f (y, j)))
      _ = (J.comp (B l)) (∑ y : s, v y f) := (map_sum (J.comp (B l)) _ _).symm
      _ = _ := congrArg (J.comp (B l)) (hsplit f)
  have hDsum (l : LatticeLink (ι → ZMod n) ι) (ν : ι)
      (f : EuclideanSpace ℝ (s × κ)) :
      (∑ y : s, D l ν y (WithLp.toLp 2 (fun j ↦ f (y, j)))) =
        J (C l ν ((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)) M⁻¹ f)) := by
    calc
      _ = ∑ y : s, (J.comp (C l ν)) (v y f) := by
        exact Finset.sum_congr rfl fun y _ ↦ hD l ν y (WithLp.toLp 2 (fun j ↦ f (y, j)))
      _ = (J.comp (C l ν)) (∑ y : s, v y f) := (map_sum (J.comp (C l ν)) _ _).symm
      _ = _ := congrArg (J.comp (C l ν)) (hsplit f)
  refine ⟨φ, hφ, hM, ?_⟩
  intro η hη m hm f hf
  constructor
  · intro c hs
    have hs' (y : s) (hy : y.1.site ≠ c) : WithLp.toLp 2 (fun j ↦ f (y, j)) = 0 := by
      ext j
      exact hs y hy j
    constructor
    · intro l
      have h := norm_sum_apply_le_of_site_source s (T l) l.site c
        (by positivity : (0 : ℝ) ≤ 2 / a) hm (hTb l)
        (fun y ↦ WithLp.toLp 2 (fun j ↦ f (y, j))) hf hs'
      change η ^ 2 * ‖J (B l ((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)) M⁻¹ f))‖ ≤ _
      rw [← hTsum]
      convert mul_le_mul_of_nonneg_left h (sq_nonneg η) using 1; ring
    · intro l ν
      have h := norm_sum_apply_le_of_site_source s (D l ν) l.site c
        (by positivity : (0 : ℝ) ≤ 2 * (1 + Real.exp α) / a) hm (hDb l ν)
        (fun y ↦ WithLp.toLp 2 (fun j ↦ f (y, j))) hf hs'
      change η * ‖J (C l ν ((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)) M⁻¹ f))‖ ≤ _
      rw [← hDsum]
      convert mul_le_mul_of_nonneg_left h hη.le using 1; ring
  · intro c hs l x hl
    have hs' (y : s) (hy : ¬ y.1.Meets (Pi.single · 1) {c}) :
        WithLp.toLp 2 (fun j ↦ f (y, j)) = 0 := by
      ext j
      exact hs y hy j
    have hux := torusDist_site_le_one_of_meets_singleton hl
    constructor
    · have h := norm_sum_apply_le_of_endpoint_source s (T l) l.site x c hux
        (by positivity : (0 : ℝ) ≤ 2 / a) hα.le hm (hTb l)
        (fun y ↦ WithLp.toLp 2 (fun j ↦ f (y, j))) hf hs'
      change η ^ 2 * ‖J (B l ((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)) M⁻¹ f))‖ ≤ _
      rw [← hTsum]
      convert mul_le_mul_of_nonneg_left h (sq_nonneg η) using 1; ring
    · intro ν
      have h := norm_sum_apply_le_of_endpoint_source s (D l ν) l.site x c hux
        (by positivity : (0 : ℝ) ≤ 2 * (1 + Real.exp α) / a) hα.le hm (hDb l ν)
        (fun y ↦ WithLp.toLp 2 (fun j ↦ f (y, j))) hf hs'
      change η * ‖J (C l ν ((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)) M⁻¹ f))‖ ≤ _
      rw [← hDsum]
      convert mul_le_mul_of_nonneg_left h hη.le using 1; ring

end LatticeGauge
