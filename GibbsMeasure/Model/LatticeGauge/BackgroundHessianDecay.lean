/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianBounds
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Mathlib.Analysis.Matrix.FinitePropagation

/-!
# Locality and decay of the raw Wilson Hessian

Research reconstruction rs58, level zero. Locality follows from the four actual
plaquette reads, including reads across the boundary of a Dirichlet support.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {n : ℕ} [NeZero n] (W : LatticeLink (ι → ZMod n) ι → unitary A)

/-- The rotated generators depend only on bonds based at distance at most one
from the plaquette base. Periodic coincidences do not change this assertion
(`curlIncrements_congr_of_plaquetteLinks`: the four links of the plaquette are based there). -/
theorem curlIncrements_congr_of_torusDist
    {Y Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A}
    (p : LatticePlaquette (ι → ZMod n) ι)
    (h : ∀ l, torusDist l.site p.site ≤ 1 → Y l = Z l) :
    curlIncrements (Pi.single · 1) W Y p = curlIncrements (Pi.single · 1) W Z p := by
  have h₀ : torusDist p.site p.site ≤ 1 := by rw [torusDist_self]; norm_num
  have h₁ : torusDist (p.site + Pi.single p.dir1 1) p.site ≤ 1 := by
    rw [torusDist_comm]
    exact torusDist_add_single_le _ _
  have h₂ : torusDist (p.site + Pi.single p.dir2 1) p.site ≤ 1 := by
    rw [torusDist_comm]
    exact torusDist_add_single_le _ _
  refine curlIncrements_congr_of_plaquetteLinks (Pi.single · 1) W p fun l hl ↦ h l ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  exacts [h₀, h₀, h₁, h₂]

/-- Fields with disjoint plaquette reads have no mixed raw Wilson Hessian term
(`backgroundHessian_add_of_plaquetteLinks`). -/
theorem backgroundHessian_add_of_disjoint_reads (τ : A →L[ℝ] ℝ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (Y Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (h : ∀ p ∈ P,
      (∀ l, torusDist l.site p.site ≤ 1 → Y l = 0) ∨
      (∀ l, torusDist l.site p.site ≤ 1 → Z l = 0)) :
    backgroundHessian (Pi.single · 1) W τ P (Y + Z) =
      backgroundHessian (Pi.single · 1) W τ P Y +
      backgroundHessian (Pi.single · 1) W τ P Z := by
  refine backgroundHessian_add_of_plaquetteLinks (Pi.single · 1) W τ htr P Y Z fun p hp ↦ ?_
  have hd : ∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod n) ι), ⟨p.site, p.dir2⟩,
      ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩],
      torusDist l.site p.site ≤ 1 := by
    have h₀ : torusDist p.site p.site ≤ 1 := by rw [torusDist_self]; norm_num
    have h₁ : torusDist (p.site + Pi.single p.dir1 1) p.site ≤ 1 := by
      rw [torusDist_comm]
      exact torusDist_add_single_le _ _
    have h₂ : torusDist (p.site + Pi.single p.dir2 1) p.site ≤ 1 := by
      rw [torusDist_comm]
      exact torusDist_add_single_le _ _
    intro l hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    exacts [h₀, h₀, h₁, h₂]
  exact (h p hp).imp (fun hY l hl ↦ hY l (hd l hl)) fun hZ l hl ↦ hZ l (hd l hl)

/-- Polarization turns disjoint plaquette reads into orthogonality for the actual
Hessian operator. The operator is the derivative of the Wilson action's gradient. -/
theorem inner_backgroundHessianOp_eq_zero_of_disjoint_reads
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (φ : E →L[ℝ] (LatticeLink (ι → ZMod n) ι → selfAdjoint A)) (u v : E)
    (h : ∀ p ∈ P,
      (∀ l, torusDist l.site p.site ≤ 1 → φ u l = 0) ∨
      (∀ l, torusDist l.site p.site ≤ 1 → φ v l = 0)) :
    ⟪backgroundHessianOp (Pi.single · 1) W τ P φ u, v⟫_ℝ = 0 := by
  let H := backgroundHessianOp (Pi.single · 1) W τ P φ
  have hs : ⟪H v, u⟫_ℝ = ⟪H u, v⟫_ℝ := by
    exact (isSymmetric_backgroundHessianOp _ W τ P φ v u).trans (real_inner_comm _ _)
  have ha := backgroundHessian_add_of_disjoint_reads W τ htr P (φ u) (φ v) h
  rw [← map_add φ, ← inner_backgroundHessianOp_self,
    ← inner_backgroundHessianOp_self, ← inner_backgroundHessianOp_self] at ha
  change ⟪H (u + v), u + v⟫_ℝ = ⟪H u, u⟫_ℝ + ⟪H v, v⟫_ℝ at ha
  simp only [map_add, inner_add_left, inner_add_right] at ha
  linarith only [ha, hs]

open Classical in
/-- The actual raw Wilson Hessian has range two in Dirichlet trace coordinates.
The coordinate formula constructs zero extension on any finite bond support. -/
theorem backgroundHessianOp_apply_eq_zero_of_torusDist
    {κ : Type*} [Fintype κ] (τ : A →L[ℝ] ℝ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (s : Finset (LatticeLink (ι → ZMod n) ι)) (b : κ → selfAdjoint A)
    (φ : EuclideanSpace ℝ (s × κ) →L[ℝ]
      (LatticeLink (ι → ZMod n) ι → selfAdjoint A))
    (hφ : ∀ u l, φ u l = if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0)
    (i j : s × κ) (hij : 2 < torusDist i.1.1.site j.1.1.site) :
    ((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
      (backgroundHessianOp (Pi.single · 1) W τ P φ)) i j = 0 := by
  have hs (j : s × κ) (l : LatticeLink (ι → ZMod n) ι) (hl : l ≠ j.1.1) :
      φ (EuclideanSpace.single j 1) l = 0 := by
    rw [hφ]
    split_ifs with h
    · apply Finset.sum_eq_zero
      intro c _
      have he : (⟨l, h⟩, c) ≠ j := fun h ↦ hl (congrArg (fun z : s × κ ↦ z.1.1) h)
      simp [he]
    · rfl
  have hzero := inner_backgroundHessianOp_eq_zero_of_disjoint_reads W τ htr P φ
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) (fun p _ ↦ by
      by_cases hjp : torusDist j.1.1.site p.site ≤ 1
      · right
        intro l hl
        apply hs i l
        rintro rfl
        have ht := torusDist_triangle i.1.1.site p.site j.1.1.site
        rw [torusDist_comm p.site] at ht
        linarith only [ht, hl, hjp, hij]
      · left
        intro l hl
        apply hs j l
        rintro rfl
        exact hjp hl)
  rw [EuclideanSpace.inner_single_right] at hzero
  simpa [Matrix.toEuclideanCLM, LinearMap.toMatrixOrthonormal_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hzero

/-- Counting exponential tails on any subset of positive bonds costs only the number
of directions. This retains incoming bonds of a Dirichlet support. -/
theorem sum_exp_neg_mul_torusDist_bond_le
    (s : Finset (LatticeLink (ι → ZMod n) ι)) (x : ι → ZMod n) {v : ℝ} (hv : 0 < v) :
    ∑ l : s, Real.exp (-(v * torusDist x l.1.site)) ≤
      Fintype.card ι *
        ((1 + Real.exp (-v)) / (1 - Real.exp (-v))) ^ Fintype.card ι := by
  classical
  calc
    ∑ l : s, Real.exp (-(v * torusDist x l.1.site)) =
        ∑ l ∈ s, Real.exp (-(v * torusDist x l.site)) :=
      (Finset.sum_subtype s (fun _ ↦ Iff.rfl)
        (fun l ↦ Real.exp (-(v * torusDist x l.site)))).symm
    _ ≤ ∑ l : LatticeLink (ι → ZMod n) ι, Real.exp (-(v * torusDist x l.site)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ ↦ (Real.exp_pos _).le)
    _ = Fintype.card ι * ∑ y, Real.exp (-(v * torusDist x y)) := by
      have h := Fintype.sum_equiv LatticeLink.equivProd
        (fun l : LatticeLink (ι → ZMod n) ι ↦ Real.exp (-(v * torusDist x l.site)))
        (fun y : (ι → ZMod n) × ι ↦ Real.exp (-(v * torusDist x y.1))) (fun _ ↦ rfl)
      exact h.trans (by simp only [Fintype.sum_prod_type, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.mul_sum])
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le_one_add_div x hv)
      (Nat.cast_nonneg _)

open Classical in
open scoped Matrix.Norms.L2Operator in
/-- Both absolute weighted bond sums follow from colour-block exponential decay.
This is the counting step of rs58 (1.15), before physical mesh cancellation. -/
theorem blockNorm_row_col_sum_le_of_torus_decay
    {κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜]
    (s : Finset (LatticeLink (ι → ZMod n) ι)) (G : Matrix (s × κ) (s × κ) 𝕜)
    {C α w : ℝ} (hC : 0 ≤ C) (hw : w < α)
    (hG : ∀ x y : s,
      Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) G x y ≤
        C * Real.exp (-(α * torusDist x.1.site y.1.site))) :
    (∀ x : s, ∑ y : s, Real.exp (w * torusDist x.1.site y.1.site) *
      Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) G x y ≤
        Fintype.card ι * C *
          ((1 + Real.exp (-(α - w))) / (1 - Real.exp (-(α - w)))) ^ Fintype.card ι) ∧
    (∀ y : s, ∑ x : s, Real.exp (w * torusDist x.1.site y.1.site) *
      Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) G x y ≤
        Fintype.card ι * C *
          ((1 + Real.exp (-(α - w))) / (1 - Real.exp (-(α - w)))) ^ Fintype.card ι) := by
  have he (x y : s) : Real.exp (w * torusDist x.1.site y.1.site) *
      Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) G x y ≤
        C * Real.exp (-((α - w) * torusDist x.1.site y.1.site)) := by
    refine (mul_le_mul_of_nonneg_left (hG x y) (Real.exp_pos _).le).trans_eq ?_
    calc
      _ = C * (Real.exp (w * torusDist x.1.site y.1.site) *
          Real.exp (-(α * torusDist x.1.site y.1.site))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  constructor
  · intro x
    refine (Finset.sum_le_sum fun y _ ↦ he x y).trans ?_
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left
      (sum_exp_neg_mul_torusDist_bond_le s x.1.site (sub_pos.2 hw)) hC
    convert h using 1
    ring
  · intro y
    refine (Finset.sum_le_sum fun x _ ↦ he x y).trans ?_
    simp_rw [torusDist_comm _ y.1.site]
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left
      (sum_exp_neg_mul_torusDist_bond_le s y.1.site (sub_pos.2 hw)) hC
    convert h using 1
    ring

open Classical in
open scoped Matrix.Norms.L2Operator in
/-- Research reconstruction rs58 (1.11), for the raw Wilson Hessian on every
Dirichlet support. Both the exact geometric tail and its printed exponential rate
hold in the full colour-block operator norm, uniformly in the periodic volume.
Both physical absolute sums in rs58 (1.15), first line, use the density kernel
`η^(2-d) M⁻¹`, input volume `η^d`, and endpoint scale ratio `η⁻²`. -/
theorem exists_dirichlet_backgroundHessian_inv_decay [Nonempty ι]
    [PartialOrder A] [StarOrderedRing A] {κ : Type*} [Fintype κ]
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
    let q := 1 - a / (2 * (a + 16 * Fintype.card ι))
    ∃ φ : EuclideanSpace ℝ (s × κ) →L[ℝ]
        (LatticeLink (ι → ZMod n) ι → selfAdjoint A),
      (∀ u l, φ u l = if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0) ∧
      let M := (Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
        (backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1)
      IsUnit M ∧ ‖M⁻¹‖ ≤ 2 / a ∧ 0 < q ∧ q < 1 ∧
      (∀ x y, Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) M⁻¹ x y ≤
        q ^ ⌈torusDist x.1.site y.1.site / 2⌉₊ * (2 / a)) ∧
      (∀ x y, Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) M⁻¹ x y ≤
        (2 / a) * Real.exp (Real.log q / 2 * torusDist x.1.site y.1.site)) ∧
      (∀ w < -Real.log q / 2,
        (∀ x : s, ∑ y : s, Real.exp (w * torusDist x.1.site y.1.site) *
          Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) M⁻¹ x y ≤
            Fintype.card ι * (2 / a) *
              ((1 + Real.exp (-(-Real.log q / 2 - w))) /
                (1 - Real.exp (-(-Real.log q / 2 - w)))) ^ Fintype.card ι) ∧
        (∀ y : s, ∑ x : s, Real.exp (w * torusDist x.1.site y.1.site) *
          Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) M⁻¹ x y ≤
            Fintype.card ι * (2 / a) *
              ((1 + Real.exp (-(-Real.log q / 2 - w))) /
                (1 - Real.exp (-(-Real.log q / 2 - w)))) ^ Fintype.card ι) ∧
        (∀ η : ℝ, 0 < η →
          (∀ x : s, ∑ y : s, Real.exp (w * torusDist x.1.site y.1.site) *
            (η ^ (Fintype.card ι : ℤ) * η ^ (-2 : ℤ) *
              Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1)
                (η ^ (2 - (Fintype.card ι : ℤ)) • M⁻¹) x y) ≤
              Fintype.card ι * (2 / a) *
                ((1 + Real.exp (-(-Real.log q / 2 - w))) /
                  (1 - Real.exp (-(-Real.log q / 2 - w)))) ^ Fintype.card ι) ∧
          (∀ y : s, ∑ x : s, Real.exp (w * torusDist x.1.site y.1.site) *
            (η ^ (Fintype.card ι : ℤ) * η ^ (-2 : ℤ) *
              Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1)
                (η ^ (2 - (Fintype.card ι : ℤ)) • M⁻¹) x y) ≤
              Fintype.card ι * (2 / a) *
                ((1 + Real.exp (-(-Real.log q / 2 - w))) /
                  (1 - Real.exp (-(-Real.log q / 2 - w)))) ^ Fintype.card ι))) := by
  intro s τℝ q
  obtain ⟨φ, hφ, hn, hS⟩ := exists_dirichlet_trace_coordinates (Pi.single · 1) τℝ b hb S
  obtain ⟨hK, -, -, hInv, hq⟩ :=
    backgroundHessianOp_add_mass_spec (Pi.single · 1) W τ htr S φ hn hS ha hε hε₁ hW
  let K := backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1
  let E := Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)
  let M := E.symm K
  have hM : IsUnit M := hK.map E.symm.toMonoidHom
  have hMi : M⁻¹ = E.symm (Ring.inverse K) := by
    apply Matrix.inv_eq_right_inv
    apply E.injective
    rw [map_mul, map_one]
    change E (E.symm K) * E (E.symm (Ring.inverse K)) = 1
    rw [E.apply_symm_apply, E.apply_symm_apply]
    exact Ring.mul_inverse_cancel K hK
  have hnorm : ‖M⁻¹‖ ≤ 2 / a := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, hMi]
    change ‖E (E.symm (Ring.inverse K))‖ ≤ 2 / a
    rw [E.apply_symm_apply]
    exact hInv
  have hcontract : ‖1 - (a + 16 * Fintype.card ι)⁻¹ • M‖ ≤ q := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    rw [map_sub, map_one, map_smul]
    change ‖1 - (a + 16 * Fintype.card ι)⁻¹ • E (E.symm K)‖ ≤ q
    rw [E.apply_symm_apply]
    exact hq
  have hprop : ∀ i j : s × κ, 2 < torusDist i.1.1.site j.1.1.site → M i j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ by
      subst j
      rw [torusDist_self] at hij
      norm_num at hij
    have hlocal := backgroundHessianOp_apply_eq_zero_of_torusDist W τℝ
      (fun u v ↦ congrArg Complex.re (htr u v)) Finset.univ s b φ (fun u l ↦ by
        by_cases hl : l ∈ s
        · dsimp only [s] at hl
          simpa only [s, dite_eq_left hl] using hφ u l
        · dsimp only [s] at hl
          simpa only [s, dite_eq_right hl] using hφ u l) i j hij
    simpa only [M, K, map_add, map_smul, map_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero, add_zero] using hlocal
  have ht : 0 < a + 16 * (Fintype.card ι : ℝ) := by positivity
  have hq₀ : 0 < q := by
    dsimp [q]
    rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < 2 * (a + 16 * Fintype.card ι))]
    linarith only [ha, Nat.cast_nonneg (Fintype.card ι) (α := ℝ)]
  have hq₁ : q < 1 := sub_lt_self _ (div_pos ha (by positivity))
  have hexp (x y : s) :=
    Matrix.l2_blockNorm_inv_le_exp_of_finitePropagation (fun z : s × κ ↦ z.1)
      (fun x y ↦ torusDist x.1.site y.1.site) (fun x ↦ torusDist_self _)
      (fun x y z ↦ torusDist_triangle _ _ _) hM (by norm_num : (0 : ℝ) < 2)
      hq₀ hq₁ hprop _ hcontract hnorm x y
  refine ⟨φ, ?_, hM, hnorm, hq₀, hq₁, ?_, hexp, ?_⟩
  · intro u l
    by_cases hl : l ∈ s
    · dsimp only [s] at hl
      simpa only [s, dite_eq_left hl] using hφ u l
    · dsimp only [s] at hl
      simpa only [s, dite_eq_right hl] using hφ u l
  · intro x y
    exact Matrix.l2_blockNorm_inv_le_of_finitePropagation (fun z : s × κ ↦ z.1)
      (fun x y ↦ torusDist x.1.site y.1.site) (fun x ↦ torusDist_self _)
      (fun x y z ↦ torusDist_triangle _ _ _) hM (by norm_num : (0 : ℝ) ≤ 2)
      hprop _ hcontract hnorm _ x y
      (fun m hm ↦ (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).1 (Nat.lt_ceil.1 hm))
  · intro w hw
    have habs := blockNorm_row_col_sum_le_of_torus_decay s M⁻¹
      (by positivity : (0 : ℝ) ≤ 2 / a) hw (fun x y ↦ by
        simpa only [neg_div, neg_mul, neg_neg] using hexp x y)
    refine ⟨habs.1, habs.2, ?_⟩
    intro η hη
    have hfactor : η ^ (Fintype.card ι : ℤ) * η ^ (-2 : ℤ) *
        η ^ (2 - (Fintype.card ι : ℤ)) = 1 := by
      rw [← zpow_add₀ hη.ne', ← zpow_add₀ hη.ne']
      have he : (Fintype.card ι : ℤ) + -2 + (2 - (Fintype.card ι : ℤ)) = 0 := by ring
      rw [he, zpow_zero]
    have hscale (x y : s) : η ^ (Fintype.card ι : ℤ) * η ^ (-2 : ℤ) *
        Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1)
          (η ^ (2 - (Fintype.card ι : ℤ)) • M⁻¹) x y =
        Matrix.blockNorm (fun z : s × κ ↦ z.1) (fun z : s × κ ↦ z.1) M⁻¹ x y := by
      rw [Matrix.blockNorm_smul (fun c X ↦ norm_smul c X),
        Real.norm_eq_abs, abs_of_pos (zpow_pos hη _), ← mul_assoc, hfactor, one_mul]
    constructor
    · intro x
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).le.trans (habs.1 x)
      exact congrArg (fun t : ℝ ↦ Real.exp (w * torusDist x.1.site y.1.site) * t)
        (hscale x y)
    · intro y
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).le.trans (habs.2 y)
      exact congrArg (fun t : ℝ ↦ Real.exp (w * torusDist x.1.site y.1.site) * t)
        (hscale x y)

end LatticeGauge
