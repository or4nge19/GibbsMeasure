/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerLandau
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeShearClass

/-!
# The traceless part of the Gaussian tower

The linear maps of the Gaussian tower at a background `U` that are built from unitary
conjugations, sums and real averages alone — the linearised transports, the contour potential
`Λ(V)` of one step, the averages of gauge functions `Q'` and the gauge directions `D` (the
carrier's readings of T. Bałaban, CMP 98 (1985), 17, (111)–(112) and CMP 99 (1985), 389,
(3.18)–(3.19)) — commute, at every background, with every real linear map `ψ` of the algebra
commuting with the unitary conjugations. The block-sum averages `Q^B(V) = q(V) - D(V̄) Λ(V)`
(CMP 99 (3.15)) and the contour potentials `Λ_i` of the tower also contain the linearised average
`q(V)` of the nonlinear block average: they commute with `ψ` only where every `q(V)` does (a
hypothesis of their commutation lemmas). For the Hermitian `2 × 2` matrices the trace reflection
`Y ↦ Y - tr Y • 1` is such a map, `1` on the traceless and `-1` on the central part. The matrices
of `Q'`, `D` and the restrictions to coarser levels do not couple `su(2)` and the centre at every
background with values in `U(2)`; those of the steps, `Q^B` and `Λ_i` only at the backgrounds on
`SU(2)` whose loops are near `1`, and that of the Hessian at the backgrounds on `SU(2)` for
`τ = α re tr`:

* `stepTransportDeriv_comp_of_map_unitaryConj`, `pathHolonomyDeriv_comp_of_map_unitaryConj`,
  `contourAverage_comp_linearMap`, `stepContourPotential_comp_of_map_unitaryConj`,
  `stepGaugeAverage_comp_of_map_unitaryConj`, `gaugeDirection_comp_of_map_unitaryConj`,
  `towerGaugeAverage_comp_of_map_unitaryConj`: the commutation at every background;
* `stepBlockSumAverage_comp_of_map_unitaryConj`, `towerBlockSumAverage_comp_of_map_unitaryConj`:
  the commutation of `Q^B` and `Λ` of every level, given that of the linearised averages;
* `exists_linearMap_unitaryConj_of_traceReflection`: the trace reflection is such a map;
* `toMatrix_apply_eq_zero_of_traceReflection`: the matrix of a map commuting with the trace
  reflection, in a basis of traceless and central vectors, does not couple the two classes;
* `toMatrix_towerGaugeAverage_apply_eq_zero_of_not_iff`: **`Q'` does not couple the centre and
  `su(2)`**, at every background with values in `U(2)`;
* `exists_toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_iff`: **`Q^B` and `Λ` do not couple
  the centre and `su(2)`** at the backgrounds on `SU(2)` whose loops are near `1`;
* `abs_det_toSquareBlockProp_central_of_forall_isAxialRow`: the part of a diagonal block of
  `σ_tot D` on the central basis vectors has `|det| = 1` (`Ad` fixes the centre);
* `exists_curvatureBackground_abs_det_towerSlice_traceless`: `|det (σ_tot D)| = 1` for the tower
  restricted to the traceless basis vectors at the constant curvature backgrounds on `SU(2)`
  (`Matrix.abs_det_submatrix_eq_one_of_blockTriangular`);
* `toMatrix_gaugeDirection_apply_eq_zero_of_not_iff`,
  `toMatrix_funLeft_levelEmbedN_apply_eq_zero_of_not_iff`,
  `exists_gaussianStepMatrix_apply_eq_zero_of_not_iff`,
  `towerHessianMatrix_apply_eq_zero_of_not_iff`:
  `D` and the restriction to a coarser level (at every background with values in `U(2)`), the
  steps (on `SU(2)`, loops near `1`) and the Hessian (on `SU(2)`, `τ = α re tr`) do not couple
  the two classes;
* `towerLogNormaliser_traceless_eq_landau_of_not_iff`,
  `towerLogNormaliser_traceless_eq_landau_of_frame`,
  `towerLogNormaliser_traceless_eq_landau_of_gaugeFrame`,
  `exists_towerLogNormaliser_traceless_eq_landau_of_towerLoopsNear`: the Landau form of the
  normaliser of the traceless part, in steps from the host identity
  `Matrix.towerLogNormaliser_submatrix_eq_landau_of_not_iff` to backgrounds with loops near `1`;
* `towerLogNormaliser_traceless_eq_landau_curvatureBackground`: **the normaliser of the tower of
  `SU(2)` in the Landau slice** at the constant curvature backgrounds (the restriction of
  `towerLogNormaliser_eq_landau_curvatureBackground` to the traceless basis vectors);
* `exists_landau_traceless_curvatureBackground_joint`: its hypotheses hold together at a nonflat
  background (`t₀ = diag (1, -1)`, basis `(1, σ₁, σ₂, σ₃)`, `τ = ½ re tr`).

The step matrices and the Hessian of the tower are treated in `TowerCentralSplit`
(`exists_gaussianStepMatrix_eq_zero_of_traceless_of_central`,
`towerHessianMatrix_eq_zero_of_traceless_of_central`).
-/

@[expose] public section

namespace LatticeGauge

open scoped _root_.Matrix Matrix.Norms.L2Operator

/-- **The linearised step transport commutes with a map commuting with the unitary
conjugations**: for a real linear `ψ` of `A` with `ψ (u a u⋆) = u ψ(a) u⋆` and `ψs` a map of
`selfAdjoint A` with `ψs y = ψ y`, the transport of one step in the direction `ψs ∘ Y` is `ψ` of
the transport in the direction `Y`. -/
theorem stepTransportDeriv_comp_of_map_unitaryConj {X ι A : Type*} [CStarAlgebra A]
    [AddGroup X] (W : LatticeLink X ι → unitary A) (e : ι → X) {ψ : A →ₗ[ℝ] A}
    (hψ : ∀ (u : unitary A) (a : A), ψ (unitaryConj u a) = unitaryConj u (ψ a))
    {ψs : selfAdjoint A → selfAdjoint A} (hψs : ∀ y, (ψs y : A) = ψ y)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (s : ι × Bool) :
    stepTransportDeriv W e (fun l ↦ ψs (Y l)) x s = ψ (stepTransportDeriv W e Y x s) := by
  unfold stepTransportDeriv
  split_ifs
  · exact hψs _
  · simp only [hψs, map_neg, hψ]

/-- **The linearised parallel transport commutes with a map commuting with the unitary
conjugations**: `h_w(ψs ∘ Y) = ψ (h_w(Y))` along every word, `h_w` being a sum of conjugates. -/
theorem pathHolonomyDeriv_comp_of_map_unitaryConj {X ι A : Type*} [CStarAlgebra A]
    [AddGroup X] (W : LatticeLink X ι → unitary A) (e : ι → X) {ψ : A →ₗ[ℝ] A}
    (hψ : ∀ (u : unitary A) (a : A), ψ (unitaryConj u a) = unitaryConj u (ψ a))
    {ψs : selfAdjoint A → selfAdjoint A} (hψs : ∀ y, (ψs y : A) = ψ y)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    pathHolonomyDeriv W e (fun l ↦ ψs (Y l)) x w = ψ (pathHolonomyDeriv W e Y x w) := by
  induction w generalizing x with
  | nil => simp only [pathHolonomyDeriv, map_zero]
  | cons s w ih =>
    simp only [pathHolonomyDeriv, stepTransportDeriv_comp_of_map_unitaryConj W e hψ hψs, ih,
      map_add, hψ]

/-- An average over the contours commutes with a real linear map. -/
theorem contourAverage_comp_linearMap {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ) (ψ : A →ₗ[ℝ] A)
    (f : (ι → ℤ) → List (ι × Bool) → A) :
    contourAverage F L (fun n Γ ↦ ψ (f n Γ)) = ψ (contourAverage F L f) := by
  simp only [contourAverage, map_sum, map_smul]

/-- **The contour potential of one step commutes with a map commuting with the unitary
conjugations**: `Λ(V) (ψs ∘ Y) = ψs ∘ Λ(V) Y`. -/
theorem stepContourPotential_comp_of_map_unitaryConj {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {ψ : A →ₗ[ℝ] A}
    (hψ : ∀ (u : unitary A) (a : A), ψ (unitaryConj u a) = unitaryConj u (ψ a))
    {ψs : selfAdjoint A → selfAdjoint A} (hψs : ∀ y, (ψs y : A) = ψ y)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (z : ι → ZMod M) :
    stepContourPotential F L M V (fun l ↦ ψs (Y l)) z =
      ψs (stepContourPotential F L M V Y z) := by
  refine Subtype.ext ?_
  rw [hψs]
  exact (congrArg (contourAverage F L) (funext fun _ ↦ funext fun Γ ↦
    pathHolonomyDeriv_comp_of_map_unitaryConj V (Pi.single · 1) hψ hψs Y
      (torusBlockCenter L M z) Γ)).trans (contourAverage_comp_linearMap F L ψ
        fun _ Γ ↦ pathHolonomyDeriv V (Pi.single · 1) Y (torusBlockCenter L M z) Γ)

/-- **The average of gauge functions of one step commutes with a map commuting with the
unitary conjugations**: `Q'(V) (ψs ∘ ω) = ψs ∘ Q'(V) ω`. -/
theorem stepGaugeAverage_comp_of_map_unitaryConj {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {ψ : A →ₗ[ℝ] A}
    (hψ : ∀ (u : unitary A) (a : A), ψ (unitaryConj u a) = unitaryConj u (ψ a))
    {ψs : selfAdjoint A → selfAdjoint A} (hψs : ∀ y, (ψs y : A) = ψ y)
    (ω : (ι → ZMod (L * M)) → selfAdjoint A) (z : ι → ZMod M) :
    stepGaugeAverage F L M V (fun x ↦ ψs (ω x)) z = ψs (stepGaugeAverage F L M V ω z) := by
  refine Subtype.ext ?_
  have h : ∀ (n : ι → ℤ) (Γ : List (ι × Bool)),
      unitaryConj (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ)
          (ψs (ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)) : A) =
        ψ (unitaryConj (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ)
          (ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) : A)) :=
    fun _ _ ↦ by rw [hψs, hψ]
  rw [hψs]
  exact (congrArg (contourAverage F L) (funext fun n ↦ funext (h n))).trans
    (contourAverage_comp_linearMap F L ψ fun _ Γ ↦
      unitaryConj (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ)
        (ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) : A))

/-- **The gauge directions commute with a map commuting with the unitary conjugations**:
`D(W) (ψs ∘ ω) = ψs ∘ D(W) ω`. -/
theorem gaugeDirection_comp_of_map_unitaryConj {X ι A : Type*} [CStarAlgebra A] [AddGroup X]
    (e : ι → X) (W : LatticeLink X ι → unitary A) {ψ : A →ₗ[ℝ] A}
    (hψ : ∀ (u : unitary A) (a : A), ψ (unitaryConj u a) = unitaryConj u (ψ a))
    {ψs : selfAdjoint A → selfAdjoint A} (hψs : ∀ y, (ψs y : A) = ψ y)
    (ω : X → selfAdjoint A) (l : LatticeLink X ι) :
    gaugeDirection e W (fun x ↦ ψs (ω x)) l = ψs (gaugeDirection e W ω l) := by
  have hψ' : ∀ (u : unitary A) (a : A),
      ψ ((u : A) * a * star (u : A)) = (u : A) * ψ a * star (u : A) := hψ
  refine Subtype.ext ?_
  simp only [coe_gaugeDirection_apply, hψs, map_sub, hψ']

/-- **The average of gauge functions of every level commutes with a map commuting with the
unitary conjugations**, at every background: `Q'_i(U) (ψs ∘ ω) = ψs ∘ Q'_i(U) ω`. -/
theorem towerGaugeAverage_comp_of_map_unitaryConj {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ψ : A →ₗ[ℝ] A}
    (hψ : ∀ (u : unitary A) (a : A), ψ (unitaryConj u a) = unitaryConj u (ψ a))
    {ψs : selfAdjoint A → selfAdjoint A} (hψs : ∀ y, (ψs y : A) = ψ y) (i : ℕ)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (z : ι → ZMod (towerSize L N i)) :
    towerGaugeAverage F U i (fun x ↦ ψs (ω x)) z = ψs (towerGaugeAverage F U i ω z) := by
  suffices H : ∀ d i, K - i = d → ∀ z : ι → ZMod (towerSize L N i),
      towerGaugeAverage F U i (fun x ↦ ψs (ω x)) z = ψs (towerGaugeAverage F U i ω z) from
    H _ i rfl z
  intro d
  induction d with
  | zero =>
    intro i hi z
    rw [towerGaugeAverage_of_le F U (by omega)]
    rfl
  | succ d ih =>
    intro i hd z
    have hi : i < K := by omega
    rw [towerGaugeAverage_apply_of_lt F U hi, towerGaugeAverage_apply_of_lt F U hi,
      show towerGaugeAverage F U (i + 1) (fun x ↦ ψs (ω x)) =
        fun z ↦ ψs (towerGaugeAverage F U (i + 1) ω z) from funext (ih (i + 1) (by omega))]
    exact stepGaugeAverage_comp_of_map_unitaryConj F L (towerSize L N i)
      (levelFieldN A L N K U (i + 1)) hψ hψs (towerGaugeAverage F U (i + 1) ω) z

/-- **The trace reflection commutes with the unitary conjugations**: the trace reflection
`Y ↦ Y - tr Y • 1` of the Hermitian `2 × 2` matrices (`exists_traceReflection`) is the
restriction of the real linear map `x ↦ x - tr x • 1` of the `2 × 2` matrices, which commutes with
`a ↦ u a u⋆` since `tr (u a u⋆) = tr a`. -/
theorem exists_linearMap_unitaryConj_of_traceReflection
    {r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hr : ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1) :
    ∃ ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ (u : unitary (Matrix (Fin 2) (Fin 2) ℂ)) (a : Matrix (Fin 2) (Fin 2) ℂ),
        ψ (unitaryConj u a) = unitaryConj u (ψ a)) ∧
      ∀ y, (r y : Matrix (Fin 2) (Fin 2) ℂ) = ψ y := by
  refine ⟨{ toFun := fun x ↦ x - Matrix.trace x • 1
            map_add' := fun x y ↦ by
              rw [Matrix.trace_add, add_smul]
              abel
            map_smul' := fun c x ↦ by
              rw [Matrix.trace_smul, RingHom.id_apply, smul_sub, smul_assoc] },
    fun u a ↦ ?_, fun y ↦ hr y⟩
  change (u : Matrix (Fin 2) (Fin 2) ℂ) * a * star (u : Matrix (Fin 2) (Fin 2) ℂ) -
      Matrix.trace ((u : Matrix (Fin 2) (Fin 2) ℂ) * a *
        star (u : Matrix (Fin 2) (Fin 2) ℂ)) • 1 =
    (u : Matrix (Fin 2) (Fin 2) ℂ) * (a - Matrix.trace a • 1) *
      star (u : Matrix (Fin 2) (Fin 2) ℂ)
  rw [Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem u.2, one_mul, mul_sub, sub_mul,
    mul_smul_comm, mul_one, smul_mul_assoc, Unitary.mul_star_self_of_mem u.2]

/-- **A map commuting with the trace reflection does not couple the traceless and the central
coordinates**: for a basis `b` of the Hermitian `2 × 2` matrices each of whose vectors is
traceless or central, bases `δ_i b_a` of the fields, and a real linear `Φ` with
`Φ (r ∘ Y) = r ∘ Φ Y`, the matrix of `Φ` vanishes at `((j, a), (i, a'))` when one of `b a`,
`b a'` is traceless and the other central: `r` is `1` on the traceless and `-1` on the central
coordinates (`repr_traceReflection_of_traceless`, `repr_traceReflection_of_central`). -/
theorem toMatrix_apply_eq_zero_of_traceReflection {I J κ : Type*} [Fintype I] [DecidableEq I]
    [Finite J] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ≃L[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hr : ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1)
    {B : Module.Basis (I × κ) ℝ (I → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))}
    (hB : ∀ p, B p = Pi.single p.1 (b p.2))
    {B' : Module.Basis (J × κ) ℝ (J → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))}
    (hB' : ∀ f p, B'.repr f p = b.repr (f p.1) p.2)
    (Φ : (I → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) →ₗ[ℝ]
      J → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hΦ : ∀ Y j, Φ (fun i ↦ r (Y i)) j = r (Φ Y j)) (p : J × κ) (p' : I × κ)
    (h : ¬(Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Matrix.trace (b p'.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)) :
    LinearMap.toMatrix B B' Φ p p' = 0 := by
  have hcen : ∀ a : κ, (∃ c : ℝ, b a = c • 1) →
      Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    rintro a ⟨c, hc⟩ h0
    rw [hc, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin] at h0
    have hc0 : c = 0 := by simpa using congrArg Complex.re h0
    exact b.ne_zero a (by rw [hc, hc0, zero_smul])
  rw [LinearMap.toMatrix_apply, hB, hB']
  rcases hb p'.2 with ht | ⟨c, hc⟩
  · have hr1 : r (b p'.2) = b p'.2 := Subtype.ext (by rw [hr, ht, zero_smul, sub_zero])
    have hfix : (fun i ↦ r ((Pi.single p'.1 (b p'.2) :
        I → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) i)) = Pi.single p'.1 (b p'.2) :=
      funext fun i ↦ by rw [Pi.apply_single (fun _ ↦ r) (fun _ ↦ map_zero r), hr1]
    have hv : r (Φ (Pi.single p'.1 (b p'.2)) p.1) = Φ (Pi.single p'.1 (b p'.2)) p.1 := by
      rw [← hΦ, hfix]
    have h2 := repr_traceReflection_of_central b hb hr (Φ (Pi.single p'.1 (b p'.2)) p.1)
      ((hb p.2).resolve_left fun h' ↦ h (iff_of_true h' ht))
    rw [hv] at h2
    linarith
  · have hr1 : r (b p'.2) = -b p'.2 := by
      rw [hc]
      exact traceReflection_smul_one (fun Y ↦ hr Y) c
    have hfix : (fun i ↦ r ((Pi.single p'.1 (b p'.2) :
        I → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) i)) = -Pi.single p'.1 (b p'.2) :=
      funext fun i ↦ by rw [Pi.apply_single (fun _ ↦ r) (fun _ ↦ map_zero r), hr1, Pi.single_neg]
    have hv : r (Φ (Pi.single p'.1 (b p'.2)) p.1) = -Φ (Pi.single p'.1 (b p'.2)) p.1 := by
      rw [← hΦ, hfix, map_neg, Pi.neg_apply]
    have ht' : Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      by_contra hne
      exact h (iff_of_false hne (hcen p'.2 ⟨c, hc⟩))
    have h2 := repr_traceReflection_of_traceless b hb hr (Φ (Pi.single p'.1 (b p'.2)) p.1) ht'
    rw [hv, map_neg, Finsupp.neg_apply] at h2
    linarith

/-- **The average of gauge functions does not couple the centre and `su(2)`**: at every
background with values in `U(2)` and for every choice of contours, the matrix of `Q'_i(U)` in the
bases `levelSiteBasis b` vanishes between a traceless and a central basis vector. -/
theorem toMatrix_towerGaugeAverage_apply_eq_zero_of_not_iff {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {L N K : ℕ} [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (i : ℕ) (p : (ι → ZMod (towerSize L N i)) × κ) (p' : (ι → ZMod (towerSize L N K)) × κ)
    (h : ¬(Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Matrix.trace (b p'.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)) :
    LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b i) (towerGaugeAverage F U i) p p' = 0 := by
  obtain ⟨r, hr⟩ := exists_traceReflection
  obtain ⟨ψ, hψ, hψs⟩ := exists_linearMap_unitaryConj_of_traceReflection (r := r) hr
  exact toMatrix_apply_eq_zero_of_traceReflection b hb hr
    (fun q ↦ levelSiteBasis_apply b K q) (fun f q ↦ by simp [levelSiteBasis])
    (towerGaugeAverage F U i)
    (fun Y j ↦ towerGaugeAverage_comp_of_map_unitaryConj F U hψ hψs i Y j) p p' h

/-- **One step of the block-sum average commutes with a map commuting with the unitary
conjugations** when its linearised average `q(V)` does: `Q^B(V) = q(V) - D(V̄) Λ(V)`. -/
theorem stepBlockSumAverage_comp_of_map_unitaryConj {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {ψ : A →ₗ[ℝ] A}
    (hψ : ∀ (u : unitary A) (a : A), ψ (unitaryConj u a) = unitaryConj u (ψ a))
    {ψs : selfAdjoint A → selfAdjoint A} (hψs : ∀ y, (ψs y : A) = ψ y)
    (hq : ∀ (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι),
      stepAverageDeriv L M V (fun l ↦ ψs (Y l)) c = ψs (stepAverageDeriv L M V Y c))
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    stepBlockSumAverage (L := L) (M := M) F V (fun l ↦ ψs (Y l)) c =
      ψs (stepBlockSumAverage (L := L) (M := M) F V Y c) := by
  have hsub : ∀ a b, ψs (a - b) = ψs a - ψs b := fun a b ↦ Subtype.ext (by
    rw [AddSubgroup.coe_sub, hψs, hψs, hψs, AddSubgroup.coe_sub, map_sub])
  rw [stepBlockSumAverage_apply, stepBlockSumAverage_apply, Pi.sub_apply, Pi.sub_apply, hq,
    show stepContourPotential F L M V (fun l ↦ ψs (Y l)) =
      fun z ↦ ψs (stepContourPotential F L M V Y z) from
        funext (stepContourPotential_comp_of_map_unitaryConj F L M V hψ hψs Y),
    gaugeDirection_comp_of_map_unitaryConj (Pi.single · 1) (torusBlockAverageMap L M V) hψ hψs
      (stepContourPotential F L M V Y) c]
  exact (hsub _ _).symm

/-- **The block-sum averages and the contour potentials of every level commute with a map
commuting with the unitary conjugations** when the linearised averages of every step do: induction
on the level, `Q^B_i = Q^B(Ū^{i+1}) Q^B_{i+1}`, `Λ_i = ρ Λ_{i+1} + Λ(Ū^{i+1}) Q^B_{i+1}`. -/
theorem towerBlockSumAverage_comp_of_map_unitaryConj {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] {L N K : ℕ} [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ψ : A →ₗ[ℝ] A}
    (hψ : ∀ (u : unitary A) (a : A), ψ (unitaryConj u a) = unitaryConj u (ψ a))
    {ψs : selfAdjoint A → selfAdjoint A} (hψs : ∀ y, (ψs y : A) = ψ y)
    (hq : ∀ i < K, ∀ (Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A)
      (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1)) (fun l ↦ ψs (Y l)) c =
        ψs (stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1)) Y c))
    (i : ℕ) (hi : i ≤ K) :
    (∀ (Y : FineField ι A L N K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      towerBlockSumAverage F U i (fun l ↦ ψs (Y l)) c = ψs (towerBlockSumAverage F U i Y c)) ∧
    ∀ (Y : FineField ι A L N K) (z : ι → ZMod (towerSize L N i)),
      towerContourPotential F U i (fun l ↦ ψs (Y l)) z = ψs (towerContourPotential F U i Y z) := by
  have hadd : ∀ a b, ψs (a + b) = ψs a + ψs b := fun a b ↦ Subtype.ext (by
    rw [AddSubgroup.coe_add, hψs, hψs, hψs, AddSubgroup.coe_add, map_add])
  have hzero : ψs 0 = 0 := Subtype.ext (by rw [hψs, ZeroMemClass.coe_zero, map_zero])
  suffices H : ∀ d i, i + d = K →
      (∀ (Y : FineField ι A L N K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        towerBlockSumAverage F U i (fun l ↦ ψs (Y l)) c = ψs (towerBlockSumAverage F U i Y c)) ∧
      ∀ (Y : FineField ι A L N K) (z : ι → ZMod (towerSize L N i)),
        towerContourPotential F U i (fun l ↦ ψs (Y l)) z =
          ψs (towerContourPotential F U i Y z) from H (K - i) i (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = K := by omega
    refine ⟨fun Y c ↦ ?_, fun Y z ↦ ?_⟩
    · rw [towerBlockSumAverage_self]
      rfl
    · rw [towerContourPotential_self]
      exact hzero.symm
  | succ d ih =>
    intro i hd
    have hi : i < K := by omega
    obtain ⟨ihQ, ihΛ⟩ := ih (i + 1) (by omega)
    have hQ1 : ∀ Y : FineField ι A L N K, towerBlockSumAverage F U (i + 1) (fun l ↦ ψs (Y l)) =
        fun c ↦ ψs (towerBlockSumAverage F U (i + 1) Y c) := fun Y ↦ funext (ihQ Y)
    refine ⟨fun Y c ↦ ?_, fun Y z ↦ ?_⟩
    · rw [towerBlockSumAverage_apply_of_lt F U hi, towerBlockSumAverage_apply_of_lt F U hi, hQ1]
      exact stepBlockSumAverage_comp_of_map_unitaryConj F (L := L) (M := towerSize L N i)
        (levelFieldN A L N K U (i + 1)) hψ hψs (hq i hi) (towerBlockSumAverage F U (i + 1) Y) c
    · rw [towerContourPotential_apply_of_lt F U hi, towerContourPotential_apply_of_lt F U hi,
        Pi.add_apply, Pi.add_apply, hQ1, hadd]
      exact congrArg₂ (· + ·) (ihΛ Y _)
        (stepContourPotential_comp_of_map_unitaryConj F L (towerSize L N i)
          (levelFieldN A L N K U (i + 1)) hψ hψs (towerBlockSumAverage F U (i + 1) Y) z)

/-- **The block-sum average and the contour potential do not couple the centre and `su(2)`** at
the backgrounds on `SU(2)` whose loops are near `1`: there is `r₀ > 0` such that for every `U`
with `det U(l) = 1` and loops of every level within `r₀` of `1`, every choice of contours and
`i ≤ K`, the matrices of `Q^B_i(U)` and `Λ_i(U)` vanish between a traceless and a central basis
vector: the linearised averages commute with the trace reflection at the averaged fields, which are
on `SU(2)` (`exists_stepAverageDeriv_traceReflection`, `det_levelFieldN_eq_one`). -/
theorem exists_toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_iff {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    (L : ℕ) [NeZero L] :
    ∃ r₀ > 0, ∀ (N K : ℕ) [NeZero N]
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) →
      TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r₀ U →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (i : ℕ), i ≤ K →
      (∀ (p : levelCoordIndex ι κ L N i) (p' : levelCoordIndex ι κ L N K),
        ¬(Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
          Matrix.trace (b p'.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i) (towerBlockSumAverage F U i) p p' =
          0) ∧
      ∀ (p : (ι → ZMod (towerSize L N i)) × κ) (p' : levelCoordIndex ι κ L N K),
        ¬(Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
          Matrix.trace (b p'.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
        LinearMap.toMatrix (levelBasis b K) (levelSiteBasis (ι := ι) (L := L) (N := N) b i)
          (towerContourPotential F U i) p p' = 0 := by
  obtain ⟨r₀, hr₀, H⟩ := exists_stepAverageDeriv_traceReflection (ι := ι)
  obtain ⟨r, hr⟩ := exists_traceReflection
  obtain ⟨ψ, hψ, hψs⟩ := exists_linearMap_unitaryConj_of_traceReflection (r := r) hr
  refine ⟨min r₀ 2, lt_min hr₀ two_pos, fun N K _ U hU hloops F i hi ↦ ?_⟩
  have hlev := det_levelFieldN_eq_one U hU
    (fun j hj c t ht ↦ (hloops j hj c t ht).trans_le (min_le_right _ _))
  have hq : ∀ j < K, ∀ (Y : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (c : LatticeLink (ι → ZMod (towerSize L N j)) ι),
      stepAverageDeriv L (towerSize L N j)
          (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (j + 1)) (fun l ↦ r (Y l)) c =
        r (stepAverageDeriv L (towerSize L N j)
          (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (j + 1)) Y c) :=
    fun j hj Y c ↦ H L (towerSize L N j) (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (j + 1))
      (hlev (K - (j + 1)) (j + 1) (by omega))
      (fun c t ht ↦ (hloops j hj c t ht).trans_le (min_le_left _ _)) r hr Y c
  obtain ⟨hQ, hΛ⟩ := towerBlockSumAverage_comp_of_map_unitaryConj F U hψ hψs hq i hi
  exact ⟨fun p p' h ↦ toMatrix_apply_eq_zero_of_traceReflection b hb hr
      (fun q ↦ levelBasis_apply b q.1 q.2) (fun f q ↦ levelBasis_repr_apply b f q)
      (towerBlockSumAverage F U i) hQ p p' h,
    fun p p' h ↦ toMatrix_apply_eq_zero_of_traceReflection b hb hr
      (fun q ↦ levelBasis_apply b q.1 q.2) (fun f q ↦ by simp [levelSiteBasis])
      (towerContourPotential F U i) hΛ p p' h⟩

/-- **The central part of a diagonal block of `σ_tot D` has `|det| = 1`**: for a basis `b` each of
whose vectors is traceless or central and a matrix `M` whose rows are the axial rows of `σ_tot D`
at a background `U` (`IsAxialRow`), the part of the diagonal block of the site of `g` (for the
order `towerAxialKey`) on the central basis vectors has determinant of absolute value `1` (the
proof shows it is `ε • 1` with `|ε| = 1`: at the axial link of the site the gauge direction of a
central vector is `±` that vector, `Ad` fixing the centre). -/
theorem abs_det_toSquareBlockProp_central_of_forall_isAxialRow {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] {L N K k : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hk : k ≤ K)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)}
    {M : Matrix (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1))
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ}
    (hM : ∀ g, IsAxialRow b o U M g)
    (g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) :
    |(M.toSquareBlockProp fun c ↦ OrderDual.toDual (towerAxialKey o (towerGaugeIndex.depth c)
        (towerGaugeIndex.site c)) = OrderDual.toDual (towerAxialKey o (towerGaugeIndex.depth g)
          (towerGaugeIndex.site g)) ∧
        ¬Matrix.trace (b (towerGaugeIndex.basisIndex c) : Matrix (Fin 2) (Fin 2) ℂ) = 0).det| =
      1 := by
  have hcen : ∀ a : κ, ¬Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      ∀ u : unitary (Matrix (Fin 2) (Fin 2) ℂ), selfAdjoint.unitaryConjLinear u (b a) = b a := by
    intro a ha u
    obtain ⟨c, hc⟩ := (hb a).resolve_left ha
    refine Subtype.ext ?_
    rw [selfAdjoint.coe_unitaryConjLinear_apply, hc, selfAdjoint.val_smul, selfAdjoint.val_one,
      mul_smul_comm, mul_one, smul_mul_assoc, Unitary.mul_star_self_of_mem u.2]
  set β := fun g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k,
    towerGaugeIndex ι κ L N K k (j + 1) ↦
      OrderDual.toDual (towerAxialKey o (towerGaugeIndex.depth g) (towerGaugeIndex.site g))
  have hdK : towerGaugeIndex.depth g < K := (towerGaugeIndex.depth_lt g).trans_le hk
  obtain ⟨hz, l, hl, p, hlp, hlen⟩ := exists_levelAxialLink_of_depth ho ho' hdK
    (towerGaugeIndex.site_mem g) (towerGaugeIndex.site_notMem_succ g)
  obtain ⟨l', hl', hrow⟩ := hM g
  rw [hl] at hl'
  cases Option.some.inj hl'
  have hpz : p ≠ towerIndex L N K (K - towerGaugeIndex.depth g) (towerGaugeIndex.site g) :=
    fun h ↦ by rw [h] at hlen; omega
  obtain ⟨ε, hε, hD⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ a' : κ,
      ¬Matrix.trace (b a' : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      gaugeDirection (Pi.single · 1)
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - towerGaugeIndex.depth g))
        (Pi.single (towerIndex L N K (K - towerGaugeIndex.depth g) (towerGaugeIndex.site g))
          (b a')) l = ε • b a' := by
    rcases hlp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨-1, by norm_num, fun a' ha' ↦ ?_⟩
      rw [gaugeDirection_apply_eq_sub, h₁, h₂, Pi.single_eq_of_ne hpz, Pi.single_eq_same,
        hcen a' ha', zero_sub, neg_one_smul]
    · refine ⟨1, by norm_num, fun a' ha' ↦ ?_⟩
      rw [gaugeDirection_apply_eq_sub, h₁, h₂, Pi.single_eq_same, Pi.single_eq_of_ne hpz,
        map_zero, sub_zero, one_smul]
  have hsite : ∀ c, β c = β g → towerGaugeIndex.site c = towerGaugeIndex.site g :=
    fun c hcβ ↦ eq_of_towerAxialKey_eq o (OrderDual.toDual.injective hcβ)
  have hc : ∀ c, β c = β g → c = towerGaugeIndex.withBasis g (towerGaugeIndex.basisIndex c) :=
    fun c hcβ ↦ towerGaugeIndex.eq_of_site_eq hk
      (by rw [towerGaugeIndex.site_withBasis]; exact hsite c hcβ)
      (towerGaugeIndex.basisIndex_withBasis g _).symm
  have hgen : ∀ c', β c' = β g → (Pi.single (towerGaugeIndex.site c')
      (b (towerGaugeIndex.basisIndex c')) ∘ levelEmbedN L N K (K - towerGaugeIndex.depth g) :
        _ → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) =
      Pi.single (towerIndex L N K (K - towerGaugeIndex.depth g) (towerGaugeIndex.site g))
        (b (towerGaugeIndex.basisIndex c')) := by
    intro c' hc'β
    rw [hsite c' hc'β]
    conv_lhs => rw [← hz]
    exact single_comp_levelEmbedN (Nat.sub_le K _) _ _
  have hent : ∀ c c', β c = β g → β c' = β g →
      ¬Matrix.trace (b (towerGaugeIndex.basisIndex c') : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      M c c' = if c = c' then ε else 0 := by
    intro c c' hcβ hc'β hc'
    have hidx : towerGaugeIndex.basisIndex c' = towerGaugeIndex.basisIndex c ↔ c = c' :=
      ⟨fun h ↦ (hc c hcβ).trans (by rw [← h, ← hc c' hc'β]), fun h ↦ by rw [h]⟩
    have e1 : M c c' = M (towerGaugeIndex.withBasis g (towerGaugeIndex.basisIndex c)) c' := by
      rw [← hc c hcβ]
    rw [e1, hrow, hgen c' hc'β, hD _ hc', map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
    by_cases h : c = c'
    · subst h
      simp
    · have hne : ¬towerGaugeIndex.basisIndex c' = towerGaugeIndex.basisIndex c :=
        fun h' ↦ h (hidx.1 h')
      simp [h, hne]
  have hblk : (M.toSquareBlockProp fun c ↦ β c = β g ∧
      ¬Matrix.trace (b (towerGaugeIndex.basisIndex c) : Matrix (Fin 2) (Fin 2) ℂ) = 0) =
      ε • (1 : Matrix _ _ ℝ) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    change M i.1 j.1 = _
    rw [hent i.1 j.1 i.2.1 j.2.1 j.2.2]
    by_cases h : i = j
    · subst h
      simp
    · have h' : i.1 ≠ j.1 := fun h' ↦ h (Subtype.ext h')
      simp [h, h']
  rw [hblk, Matrix.det_smul, Matrix.det_one, mul_one, abs_pow, hε, one_pow]

/-- **`hσD` for the tower of `SU(2)` at the constant curvature backgrounds**: there is `κ₀ > 0`
such that on every tower, at every background `U_s` with `t₀` traceless, fluxes quantized along
`t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, the composed axial slice of every tower of `k ≤ K` steps
restricted to the traceless basis vectors, times the gauge directions restricted to them, has
`|det| = 1`: `σ_tot D` is block triangular and does not couple the centre and `su(2)`, and its
diagonal blocks and their central parts have `|det| = 1`
(`abs_det_toSquareBlock_of_forall_isAxialRow`,
`abs_det_toSquareBlockProp_central_of_forall_isAxialRow`,
`Matrix.abs_det_submatrix_eq_one_of_blockTriangular`). -/
theorem exists_curvatureBackground_abs_det_towerSlice_traceless {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      ∀ (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      |(Matrix.towerSlice (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (G := fun j ↦ {g : towerGaugeIndex ι κ L N K k j //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (fun j ↦ (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j).submatrix
            Subtype.val Subtype.val)
          ((levelAxialSlice ι κ L N K o k 0).submatrix Subtype.val Subtype.val)
          (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1)).submatrix Subtype.val Subtype.val) k *
        (towerGaugeMatrix b (curvatureBackground L N K t₀ θ c s) k).submatrix Subtype.val
          (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val))).det| = 1 := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_isAxialRow_towerSlice_mul_towerGaugeMatrix
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L) b ho ho'
  obtain ⟨r₀, hr₀, H₀⟩ := exists_gaussianStepMatrix_eq_zero_of_traceless_of_central (ι := ι)
    (L := L) b hb
  obtain ⟨κ₁, hκ₁, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L (lt_min hr₁ hr₀)
  refine ⟨κ₁, hκ₁, fun N K _ t₀ ht₀ θ c s Θ hq hΘ hκ k hk ↦ ?_⟩
  have hloops := Hl N K t₀ θ c s Θ hq hΘ hκ
  have hU := det_coe_curvatureBackground_eq_one (L := L) (N := N) (K := K) ht₀ θ c s
  have hM := H₁ N K _ (fun i hi c' t ht ↦ (hloops i hi c' t ht).trans_le (min_le_left _ _)) hk
  have hcen : ∀ a : κ, (∃ c : ℝ, b a = c • 1) →
      Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    rintro a ⟨c, hc⟩ h0
    rw [hc, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin] at h0
    have hc0 : c = 0 := by simpa using congrArg Complex.re h0
    exact b.ne_zero a (by rw [hc, hc0, zero_smul])
  have hstep : ∀ j (x : levelCoordIndex ι κ L N (K - (j + 1)))
      (y : levelCoordIndex ι κ L N (K - j)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j x y = 0 := by
    rintro j ⟨x, a⟩ ⟨y, a'⟩ h
    have hl' : TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r₀
        (curvatureBackground L N K t₀ θ c s) :=
      fun i hi c' t ht ↦ (hloops i hi c' t ht).trans_le (min_le_right _ _)
    rcases hb a with ha | ha
    · exact (H₀ N K _ hU hl' j ha ((hb a').resolve_left fun h' ↦ h (iff_of_true ha h'))
        x y).1
    · exact (H₀ N K _ hU hl' j ((hb a').resolve_right fun h' ↦
        h (iff_of_false (hcen a ha) (hcen a' h'))) ha x y).2
  have hσ : ∀ d (g : towerGaugeIndex ι κ L N K k d) (x : levelCoordIndex ι κ L N (K - d)),
      ¬(Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      levelAxialSlice ι κ L N K o k d g x = 0 := by
    intro d g x h
    simp only [levelAxialSlice, Matrix.of_apply]
    rw [ite_eq_right_iff]
    rintro ⟨-, h'⟩
    exact absurd (by rw [h']) h
  -- the classes of the gauge columns
  have hSc := Matrix.towerSlice_apply_eq_zero_of_not_iff
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (G := fun j ↦ towerGaugeIndex ι κ L N K k j)
    (fun j (x : levelCoordIndex ι κ L N (K - j)) ↦
      Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (fun j (g : towerGaugeIndex ι κ L N K k j) ↦
      Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) hstep
    (levelAxialSlice ι κ L N K o k 0) (hσ 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1))
    (fun j ↦ hσ (j + 1)) k
  have hcls : ∀ g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k,
      towerGaugeIndex ι κ L N K k (j + 1),
      (Sum.elim (fun g : towerGaugeIndex ι κ L N K k 0 ↦
        Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
        (fun r : Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1) ↦
          Matrix.trace (b r.2.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) g ↔
      Matrix.trace (b (towerGaugeIndex.basisIndex g) : Matrix (Fin 2) (Fin 2) ℂ) = 0) := by
    rintro (g | ⟨j, g⟩) <;> rfl
  obtain ⟨M, hMd⟩ : ∃ M, M = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k *
        towerGaugeMatrix b (curvatureBackground L N K t₀ θ c s) k := ⟨_, rfl⟩
  have hM' : ∀ g, IsAxialRow b o (curvatureBackground L N K t₀ θ c s) M g := by
    rw [hMd]
    exact hM
  have hMcls : ∀ i j, ¬(Matrix.trace (b (towerGaugeIndex.basisIndex i) :
      Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔ Matrix.trace (b (towerGaugeIndex.basisIndex j) :
        Matrix (Fin 2) (Fin 2) ℂ) = 0) → M i j = 0 := by
    intro i j hij
    rw [hMd]
    exact Matrix.mul_apply_eq_zero_of_not_iff hSc
      (fun y g' h ↦ towerGaugeMatrix_apply_eq_zero_of_not_iff b hb _ k y g' h) i j
      fun h' ↦ hij ((hcls i).symm.trans h')
  have hS' := Matrix.towerSlice_submatrix_val_of_not_iff
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (G := fun j ↦ towerGaugeIndex ι κ L N K k j)
    (fun j (x : levelCoordIndex ι κ L N (K - j)) ↦
      Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (fun j (g : towerGaugeIndex ι κ L N K k j) ↦
      Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) hstep
    (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1))
    (fun j ↦ hσ (j + 1)) k
  have hcl : ∀ r : {g : towerGaugeIndex ι κ L N K k 0 //
        Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
      Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
        Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0},
      Sum.elim (fun g : towerGaugeIndex ι κ L N K k 0 ↦
        Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
        (fun r : Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1) ↦
          Matrix.trace (b r.2.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) r) := by
    rintro (r | ⟨j, r⟩)
    · exact r.2
    · exact r.2
  have hinj : Function.Injective (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) :
      ({g : towerGaugeIndex ι κ L N K k 0 //
        Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
      Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
        Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) →
      towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) :=
    Subtype.val_injective.sumMap (Function.injective_id.sigma_map fun _ ↦ Subtype.val_injective)
  have hsurj : ∀ x : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k,
      towerGaugeIndex ι κ L N K k (j + 1),
      Matrix.trace (b (towerGaugeIndex.basisIndex x) : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      ∃ r : {g : towerGaugeIndex ι κ L N K k 0 //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
        Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0},
        Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) r = x := by
    rintro (g | ⟨j, g⟩) h
    · exact ⟨Sum.inl ⟨g, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨j, ⟨g, h⟩⟩, rfl⟩
  have h3 := Matrix.abs_det_submatrix_eq_one_of_blockTriangular
    (blockTriangular_of_forall_isAxialRow b ho ho' hk hM')
    (fun g ↦ Matrix.trace (b (towerGaugeIndex.basisIndex g) : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    hMcls (abs_det_toSquareBlock_of_forall_isAxialRow b ho ho' hk hM')
    (abs_det_toSquareBlockProp_central_of_forall_isAxialRow b hb ho ho' hk hM') hinj
    (fun r ↦ (hcls _).1 (hcl r)) hsurj
  rw [hMd, Matrix.submatrix_mul_of_not_iff _ hSc hcl] at h3
  rw [hS']
  exact h3

/-- **The gauge directions do not couple the centre and `su(2)`**: at every background `W` with
values in `U(2)` and at every level, the matrix of `D(W)` in the bases `levelSiteBasis b` and
`levelBasis b` vanishes between a traceless and a central basis vector
(`gaugeDirection_comp_of_map_unitaryConj`, `toMatrix_apply_eq_zero_of_traceReflection`). -/
theorem toMatrix_gaugeDirection_apply_eq_zero_of_not_iff {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {L N : ℕ} [NeZero L] [NeZero N] {i : ℕ}
    (W : LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (p : levelCoordIndex ι κ L N i) (p' : (ι → ZMod (towerSize L N i)) × κ)
    (h : ¬(Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Matrix.trace (b p'.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)) :
    LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b i) (levelBasis b i)
      (gaugeDirection (Pi.single · 1) W).toLinearMap p p' = 0 := by
  obtain ⟨r, hr⟩ := exists_traceReflection
  obtain ⟨ψ, hψ, hψs⟩ := exists_linearMap_unitaryConj_of_traceReflection (r := r) hr
  exact toMatrix_apply_eq_zero_of_traceReflection b hb hr
    (fun q ↦ levelSiteBasis_apply b i q) (fun f q ↦ levelBasis_repr_apply b f q) _
    (fun Y j ↦ gaugeDirection_comp_of_map_unitaryConj (Pi.single · 1) _ hψ hψs Y j) p p' h

/-- **The restriction to the sites of another level does not couple the centre and `su(2)`**:
the matrix of `ω ↦ ω ∘ levelEmbedN` in the bases `levelSiteBasis b` vanishes between a traceless
and a central basis vector. -/
theorem toMatrix_funLeft_levelEmbedN_apply_eq_zero_of_not_iff {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {L N K d : ℕ} [NeZero L] [NeZero N]
    (p : (ι → ZMod (towerSize L N d)) × κ) (p' : (ι → ZMod (towerSize L N K)) × κ)
    (h : ¬(Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Matrix.trace (b p'.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)) :
    LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b d)
      (LinearMap.funLeft ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
        (levelEmbedN L N K d)) p p' = 0 := by
  obtain ⟨r, hr⟩ := exists_traceReflection
  exact toMatrix_apply_eq_zero_of_traceReflection b hb hr
    (fun q ↦ levelSiteBasis_apply b K q) (fun f q ↦ by simp [levelSiteBasis]) _
    (fun Y j ↦ rfl) p p' h

/-- **The step matrices do not couple the centre and `su(2)`**, in the form of a class-diagonal
matrix: there is `r₀ > 0` such that at every `U` with `det U(l) = 1` and loops of every level within
`r₀` of `1`, `gaussianStepMatrix b U j` vanishes between a traceless and a central basis vector
(`exists_gaussianStepMatrix_eq_zero_of_traceless_of_central`). -/
theorem exists_gaussianStepMatrix_apply_eq_zero_of_not_iff {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1) :
    ∃ r₀ > 0, ∀ (N K : ℕ) [NeZero N]
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) →
      TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r₀ U →
      ∀ j (x : levelCoordIndex ι κ L N (K - (j + 1))) (y : levelCoordIndex ι κ L N (K - j)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      gaussianStepMatrix b U j x y = 0 := by
  obtain ⟨r₀, hr₀, H₀⟩ := exists_gaussianStepMatrix_eq_zero_of_traceless_of_central (ι := ι)
    (L := L) b hb
  refine ⟨r₀, hr₀, fun N K _ U hU hl ↦ ?_⟩
  have hcen : ∀ a : κ, (∃ c : ℝ, b a = c • 1) →
      Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    rintro a ⟨c, hc⟩ h0
    rw [hc, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin] at h0
    have hc0 : c = 0 := by simpa using congrArg Complex.re h0
    exact b.ne_zero a (by rw [hc, hc0, zero_smul])
  rintro j ⟨x, a⟩ ⟨y, a'⟩ h
  rcases hb a with ha | ha
  · exact (H₀ N K U hU hl j ha ((hb a').resolve_left fun h' ↦ h (iff_of_true ha h')) x y).1
  · exact (H₀ N K U hU hl j ((hb a').resolve_right fun h' ↦
      h (iff_of_false (hcen a ha) (hcen a' h'))) ha x y).2

/-- **The Hessian matrix does not couple the centre and `su(2)`**, in the form of a class-diagonal
matrix: for `τ = α re tr` and `det U(l) = 1`, `towerHessianMatrix b τ P U m 0` vanishes between a
traceless and a central basis vector (`towerHessianMatrix_eq_zero_of_traceless_of_central`). -/
theorem towerHessianMatrix_apply_eq_zero_of_not_iff {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hU : ∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) (m : ℕ)
    (x y : levelCoordIndex ι κ L N K)
    (h : ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)) :
    towerHessianMatrix b τ P U m 0 x y = 0 := by
  have hcen : ∀ a : κ, (∃ c : ℝ, b a = c • 1) →
      Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    rintro a ⟨c, hc⟩ h0
    rw [hc, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin] at h0
    have hc0 : c = 0 := by simpa using congrArg Complex.re h0
    exact b.ne_zero a (by rw [hc, hc0, zero_smul])
  obtain ⟨x, a⟩ := x
  obtain ⟨y, a'⟩ := y
  rcases hb a with ha | ha
  · exact (towerHessianMatrix_eq_zero_of_traceless_of_central b hτ P U hU m ha
      ((hb a').resolve_left fun h' ↦ h (iff_of_true ha h')) x y).1
  · exact (towerHessianMatrix_eq_zero_of_traceless_of_central b hτ P U hU m
      ((hb a').resolve_right fun h' ↦ h (iff_of_false (hcen a ha) (hcen a' h'))) ha y x).2

/-- **The Landau form of the normaliser of the traceless part of a tower**:
`Matrix.towerLogNormaliser_submatrix_eq_landau_of_not_iff` at the classes `tr b_a = 0` of the
coordinates, of the gauge columns and of the sites, for abstract steps `q`, Hessian `A` and slices
`σ₀`, `σ`: given the shear data, the class-diagonality of every matrix, the positivity of the full
Landau form for a basis `C_B₀` of `ker T` with invertible Gram matrix and
`|det (σ_tot' X' C_R')| = 1` for the restricted slice, a basis of the kernel of the restricted
constraint with invertible Gram matrix exists, and for every such basis and every `a > 0` the
restricted normaliser has the Landau form of the restricted data. -/
theorem towerLogNormaliser_traceless_eq_landau_of_not_iff {ι κ g₀ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype g₀] [DecidableEq g₀] {L N K k : ℕ}
    [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    (q : ∀ j, Matrix (levelCoordIndex ι κ L N (K - (j + 1))) (levelCoordIndex ι κ L N (K - j)) ℝ)
    (hqf : ∀ j (x : levelCoordIndex ι κ L N (K - (j + 1))) (y : levelCoordIndex ι κ L N (K - j)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → q j x y = 0)
    {A : Matrix (levelCoordIndex ι κ L N (K - 0)) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    (hA : Aᵀ = A)
    (hAf : ∀ x y : levelCoordIndex ι κ L N (K - 0),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → A x y = 0)
    (σ₀ : Matrix (towerGaugeIndex ι κ L N K k 0) (levelCoordIndex ι κ L N (K - 0)) ℝ)
    (σ : ∀ j : ℕ, Matrix (towerGaugeIndex ι κ L N K k (j + 1))
      (levelCoordIndex ι κ L N (K - (j + 1))) ℝ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    (eg : (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ⊕
      ((ι → ZMod (towerSize L N (K - k))) × κ) ≃ (ι → ZMod (towerSize L N K)) × κ)
    (heg : ∀ x, Matrix.trace (b (eg x).2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Sum.elim (Sum.elim (fun g : towerGaugeIndex ι κ L N K k 0 ↦
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun r : Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1) ↦
            Matrix.trace (b r.2.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0))
        (fun x : (ι → ZMod (towerSize L N (K - k))) × κ ↦
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) x)
    {X : Matrix (levelCoordIndex ι κ L N (K - 0)) ((ι → ZMod (towerSize L N K)) × κ) ℝ}
    {Xc : Matrix (levelCoordIndex ι κ L N (K - k)) ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ}
    {QB : Matrix (levelCoordIndex ι κ L N (K - k)) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    {ρ T : Matrix ((ι → ZMod (towerSize L N (K - k))) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ}
    {Λ : Matrix ((ι → ZMod (towerSize L N (K - k))) × κ) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    {E : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ}
    {CR : Matrix ((ι → ZMod (towerSize L N K)) × κ)
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ}
    {CB₀ : Matrix ((ι → ZMod (towerSize L N K)) × κ) g₀ ℝ}
    (hAX : A * X = 0)
    (hQX : Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) q k * X = Xc * ρ)
    (hΛX : Λ * X = ρ - T)
    (hQB : QB = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) q k - Xc * Λ)
    (hρE : ρ * E = 1) (hTE : T * E = 1) (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1)
    (hρ : ρ * ρᵀ = 1)
    (hXf : ∀ (i : levelCoordIndex ι κ L N (K - 0)) (x : (ι → ZMod (towerSize L N K)) × κ),
      ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → X i x = 0)
    (hXcf : ∀ (i : levelCoordIndex ι κ L N (K - k)) (x : (ι → ZMod (towerSize L N (K - k))) × κ),
      ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → Xc i x = 0)
    (hρf : ∀ (x : (ι → ZMod (towerSize L N (K - k))) × κ) (y : (ι → ZMod (towerSize L N K)) × κ),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → ρ x y = 0)
    (hTf : ∀ (x : (ι → ZMod (towerSize L N (K - k))) × κ) (y : (ι → ZMod (towerSize L N K)) × κ),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → T x y = 0)
    (hΛf : ∀ (x : (ι → ZMod (towerSize L N (K - k))) × κ) (i : levelCoordIndex ι κ L N (K - 0)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → Λ x i = 0)
    (hQBf : ∀ (i : levelCoordIndex ι κ L N (K - k)) (j : levelCoordIndex ι κ L N (K - 0)),
      ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b j.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → QB i j = 0)
    (hCRf : ∀ (x : (ι → ZMod (towerSize L N K)) × κ)
      (r' : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Sum.elim (fun g : towerGaugeIndex ι κ L N K k 0 ↦
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun r : Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1) ↦
            Matrix.trace (b r.2.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) r') → CR x r' = 0)
    (hTCB₀ : T * CB₀ = 0) (hker₀ : ∀ μ, T *ᵥ μ = 0 → ∃ w, CB₀ *ᵥ w = μ)
    (hK₀ : IsUnit ((Xᵀ * X * CB₀)ᵀ * (Xᵀ * X * CB₀)).det)
    (hL : (A + X * (Xᵀ * X * CB₀ * ((Xᵀ * X * CB₀)ᵀ * (Xᵀ * X * CB₀))⁻¹ * (Xᵀ * X * CB₀)ᵀ) *
      Xᵀ + QBᵀ * QB).PosDef)
    (hσD : |(Matrix.towerSlice (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (G := fun j ↦ {g : towerGaugeIndex ι κ L N K k j //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
        (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k *
          (X.submatrix (Subtype.val : {x : levelCoordIndex ι κ L N (K - 0) //
              Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) *
            CR.submatrix (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _)
              (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) :
                ({g : towerGaugeIndex ι κ L N K k 0 //
                  Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
                Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
                  Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) → _))).det| = 1) :
    ∀ (Xt : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : (ι → ZMod (towerSize L N K)) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Xt = X.submatrix Subtype.val Subtype.val →
    ∀ (Tt : Matrix {x : (ι → ZMod (towerSize L N (K - k))) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : (ι → ZMod (towerSize L N K)) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Tt = T.submatrix Subtype.val Subtype.val →
    ∀ (QBt : Matrix {x : levelCoordIndex ι κ L N (K - k) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      QBt = QB.submatrix Subtype.val Subtype.val →
    ∀ (Ht : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Ht = A.submatrix Subtype.val Subtype.val →
    (∃ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        ({g : towerGaugeIndex ι κ L N K k 0 //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
        Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
      Tt * CB = 0 ∧ (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) ∧
        IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det) ∧
    ∀ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        ({g : towerGaugeIndex ι κ L N K k 0 //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
        Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
      Tt * CB = 0 → (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
      IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det → ∀ a : ℝ, 0 < a →
      Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val)
        (fun j ↦ ((σ j).submatrix
          (Subtype.val : {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
          (σ j).submatrix Subtype.val Subtype.val)
        (Ht + ((σ₀).submatrix
            (Subtype.val : {g : towerGaugeIndex ι κ L N K k 0 //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
          (σ₀).submatrix Subtype.val Subtype.val) k =
        ((Fintype.card {x : levelCoordIndex ι κ L N (K - 0) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} : ℝ) -
          Fintype.card {x : levelCoordIndex ι κ L N (K - k) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) / 2 *
            Real.log (2 * Real.pi) -
          Real.log (Ht + Xt * (Xtᵀ * Xt * CB *
            ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ +
              QBtᵀ * QBt).det / 2 +
          Real.log (1 + Matrix.marginalPrecision (Ht + Xt * (Xtᵀ * Xt * CB *
            ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ) QBt).det / 2 +
          Real.log (Xtᵀ * Xt + a • (Ttᵀ * Tt)).det +
          Real.log (Tt * ((Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹ * (Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹) *
            Ttᵀ).det / 2
 := by
  intro Xt hXt Tt hTt QBt hQBt Ht hHt
  subst hXt
  exact Matrix.towerLogNormaliser_submatrix_eq_landau_of_not_iff
    (fun j (x : levelCoordIndex ι κ L N (K - j)) ↦
      Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (fun j (g : towerGaugeIndex ι κ L N K k j) ↦
      Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (fun x : (ι → ZMod (towerSize L N K)) × κ ↦
      Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (fun x : (ι → ZMod (towerSize L N (K - k))) × κ ↦
      Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    q hqf hA hAf σ₀ σ k hq eg heg hAX hQX hΛX hQB hρE hTE hρC hCR hρ hXf hXcf hρf hTf hΛf hQBf
    hCRf hTCB₀ hker₀ hK₀ hL Ht hHt _ rfl Tt hTt QBt hQBt hσD

/-- **`towerLogNormaliser_traceless_eq_landau_of_not_iff` from the frame definitions**: when `X`
and `X_c` are the matrices of the gauge directions at `U` and at its averaged field of level
`K - k`, `ρ` that of the restriction to the sites of level `K - k`, `T` that of `Q'_{K-k}(U)`,
`C_R` the coordinate frame and `e_g` the partition of `exists_towerGaugeIndex_sum_equiv`, the
class-diagonality of `X`, `X_c`, `ρ`, `T`, `C_R`, the classes of `e_g` and the restricted
`σ_tot D` in the required form follow (`toMatrix_gaugeDirection_apply_eq_zero_of_not_iff`,
`toMatrix_funLeft_levelEmbedN_apply_eq_zero_of_not_iff`,
`toMatrix_towerGaugeAverage_apply_eq_zero_of_not_iff`). -/
theorem towerLogNormaliser_traceless_eq_landau_of_frame {ι κ g₀ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype g₀] [DecidableEq g₀] {L N K k : ℕ}
    [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (q : ∀ j, Matrix (levelCoordIndex ι κ L N (K - (j + 1))) (levelCoordIndex ι κ L N (K - j)) ℝ)
    (hqf : ∀ j (x : levelCoordIndex ι κ L N (K - (j + 1))) (y : levelCoordIndex ι κ L N (K - j)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → q j x y = 0)
    {A : Matrix (levelCoordIndex ι κ L N (K - 0)) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    (hA : Aᵀ = A)
    (hAf : ∀ x y : levelCoordIndex ι κ L N (K - 0),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → A x y = 0)
    (σ₀ : Matrix (towerGaugeIndex ι κ L N K k 0) (levelCoordIndex ι κ L N (K - 0)) ℝ)
    (σ : ∀ j : ℕ, Matrix (towerGaugeIndex ι κ L N K k (j + 1))
      (levelCoordIndex ι κ L N (K - (j + 1))) ℝ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    (eg : (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ⊕
      ((ι → ZMod (towerSize L N (K - k))) × κ) ≃ (ι → ZMod (towerSize L N K)) × κ)
    (hegl : ∀ g, eg (Sum.inl g) = (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g))
    (hegr : ∀ z a, eg (Sum.inr (z, a)) = (levelEmbedN L N K (K - k) z, a))
    {X : Matrix (levelCoordIndex ι κ L N (K - 0)) ((ι → ZMod (towerSize L N K)) × κ) ℝ}
    {Xc : Matrix (levelCoordIndex ι κ L N (K - k)) ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ}
    {QB : Matrix (levelCoordIndex ι κ L N (K - k)) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    {ρ T : Matrix ((ι → ZMod (towerSize L N (K - k))) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ}
    {Λ : Matrix ((ι → ZMod (towerSize L N (K - k))) × κ) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    {E : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ}
    {CR : Matrix ((ι → ZMod (towerSize L N K)) × κ)
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ}
    {CB₀ : Matrix ((ι → ZMod (towerSize L N K)) × κ) g₀ ℝ}
    (hX : X = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
      (gaugeDirection (Pi.single · 1) U).toLinearMap)
    (hXc : Xc = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (levelBasis b (K - k)) (gaugeDirection (Pi.single · 1)
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - k))).toLinearMap)
    (hρdef : ρ = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (LinearMap.funLeft ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (levelEmbedN L N K (K - k))))
    (hT : T = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (towerGaugeAverage contourFamily U (K - k)))
    (hCRdef : CR = Matrix.of fun x g ↦
      if (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g) = x then 1 else 0)
    (hAX : A * X = 0)
    (hQX : Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) q k * X = Xc * ρ)
    (hΛX : Λ * X = ρ - T)
    (hQB : QB = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) q k - Xc * Λ)
    (hρE : ρ * E = 1) (hTE : T * E = 1) (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1)
    (hρ : ρ * ρᵀ = 1)
    (hΛf : ∀ (x : (ι → ZMod (towerSize L N (K - k))) × κ) (i : levelCoordIndex ι κ L N (K - 0)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → Λ x i = 0)
    (hQBf : ∀ (i : levelCoordIndex ι κ L N (K - k)) (j : levelCoordIndex ι κ L N (K - 0)),
      ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b j.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → QB i j = 0)
    (hTCB₀ : T * CB₀ = 0) (hker₀ : ∀ μ, T *ᵥ μ = 0 → ∃ w, CB₀ *ᵥ w = μ)
    (hK₀ : IsUnit ((Xᵀ * X * CB₀)ᵀ * (Xᵀ * X * CB₀)).det)
    (hL : (A + X * (Xᵀ * X * CB₀ * ((Xᵀ * X * CB₀)ᵀ * (Xᵀ * X * CB₀))⁻¹ * (Xᵀ * X * CB₀)ᵀ) *
      Xᵀ + QBᵀ * QB).PosDef)
    (hXC : X * CR = towerGaugeMatrix b U k)
    (hσt : |(Matrix.towerSlice (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (G := fun j ↦ {g : towerGaugeIndex ι κ L N K k j //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
        (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k *
      (towerGaugeMatrix b U k).submatrix Subtype.val
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val))).det| = 1) :
    ∀ (Xt : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : (ι → ZMod (towerSize L N K)) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Xt = X.submatrix Subtype.val Subtype.val →
    ∀ (Tt : Matrix {x : (ι → ZMod (towerSize L N (K - k))) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : (ι → ZMod (towerSize L N K)) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Tt = T.submatrix Subtype.val Subtype.val →
    ∀ (QBt : Matrix {x : levelCoordIndex ι κ L N (K - k) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      QBt = QB.submatrix Subtype.val Subtype.val →
    ∀ (Ht : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Ht = A.submatrix Subtype.val Subtype.val →
    (∃ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        ({g : towerGaugeIndex ι κ L N K k 0 //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
        Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
      Tt * CB = 0 ∧ (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) ∧
        IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det) ∧
    ∀ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        ({g : towerGaugeIndex ι κ L N K k 0 //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
        Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
      Tt * CB = 0 → (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
      IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det → ∀ a : ℝ, 0 < a →
      Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val)
        (fun j ↦ ((σ j).submatrix
          (Subtype.val : {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
          (σ j).submatrix Subtype.val Subtype.val)
        (Ht + ((σ₀).submatrix
            (Subtype.val : {g : towerGaugeIndex ι κ L N K k 0 //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
          (σ₀).submatrix Subtype.val Subtype.val) k =
        ((Fintype.card {x : levelCoordIndex ι κ L N (K - 0) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} : ℝ) -
          Fintype.card {x : levelCoordIndex ι κ L N (K - k) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) / 2 *
            Real.log (2 * Real.pi) -
          Real.log (Ht + Xt * (Xtᵀ * Xt * CB *
            ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ +
              QBtᵀ * QBt).det / 2 +
          Real.log (1 + Matrix.marginalPrecision (Ht + Xt * (Xtᵀ * Xt * CB *
            ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ) QBt).det / 2 +
          Real.log (Xtᵀ * Xt + a • (Ttᵀ * Tt)).det +
          Real.log (Tt * ((Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹ * (Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹) *
            Ttᵀ).det / 2
 := by
  have hXf : ∀ (i : levelCoordIndex ι κ L N (K - 0)) (x : (ι → ZMod (towerSize L N K)) × κ),
      ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → X i x = 0 := fun i x h ↦ by
    rw [hX]
    exact toMatrix_gaugeDirection_apply_eq_zero_of_not_iff b hb _ i x h
  have hXcf : ∀ (i : levelCoordIndex ι κ L N (K - k))
      (x : (ι → ZMod (towerSize L N (K - k))) × κ),
      ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → Xc i x = 0 := fun i x h ↦ by
    rw [hXc]
    exact toMatrix_gaugeDirection_apply_eq_zero_of_not_iff b hb _ i x h
  have hρf : ∀ (x : (ι → ZMod (towerSize L N (K - k))) × κ)
      (y : (ι → ZMod (towerSize L N K)) × κ),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → ρ x y = 0 := fun x y h ↦ by
    rw [hρdef]
    exact toMatrix_funLeft_levelEmbedN_apply_eq_zero_of_not_iff b hb x y h
  have hTf : ∀ (x : (ι → ZMod (towerSize L N (K - k))) × κ)
      (y : (ι → ZMod (towerSize L N K)) × κ),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → T x y = 0 := fun x y h ↦ by
    rw [hT]
    exact toMatrix_towerGaugeAverage_apply_eq_zero_of_not_iff b hb contourFamily _ (K - k) x y h
  have hCRf : ∀ (x : (ι → ZMod (towerSize L N K)) × κ)
      (r' : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Sum.elim (fun g : towerGaugeIndex ι κ L N K k 0 ↦
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun r : Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1) ↦
            Matrix.trace (b r.2.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) r') → CR x r' = 0 := by
    intro x r' h
    rw [hCRdef, Matrix.of_apply, ite_eq_right_iff]
    intro he
    refine absurd ?_ h
    rw [← he]
    rcases r' with r' | ⟨j, r'⟩
    · exact Iff.rfl
    · exact Iff.rfl
  have heg : ∀ x, Matrix.trace (b (eg x).2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Sum.elim (Sum.elim (fun g : towerGaugeIndex ι κ L N K k 0 ↦
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun r : Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1) ↦
            Matrix.trace (b r.2.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0))
        (fun x : (ι → ZMod (towerSize L N (K - k))) × κ ↦
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) x := by
    rintro ((g | ⟨j, g⟩) | ⟨z, a⟩)
    · rw [hegl]
      exact Iff.rfl
    · rw [hegl]
      exact Iff.rfl
    · rw [hegr]
      exact Iff.rfl
  have hσD' := hσt
  have hXCR : X.submatrix (Subtype.val : {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _)
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) *
      CR.submatrix (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _)
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) :
          ({g : towerGaugeIndex ι κ L N K k 0 //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
          Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) → _) =
      (towerGaugeMatrix b U k).submatrix Subtype.val
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val)) := by
    rw [← hXC]
    exact (Matrix.submatrix_mul_of_not_iff CR hXf (fun i ↦ i.2) _).symm
  rw [← hXCR] at hσD'
  exact towerLogNormaliser_traceless_eq_landau_of_not_iff b q hqf hA hAf σ₀ σ hq eg heg hAX hQX
    hΛX hQB hρE hTE hρC hCR hρ hXf hXcf hρf hTf hΛf hQBf hCRf hTCB₀ hker₀ hK₀ hL hσD'

/-- **`towerLogNormaliser_traceless_eq_landau_of_frame` from the gauge frame**: the frame identities
(`exists_towerGaugeIndex_frame`), a right inverse `E` of `ρ` and `T` (given when `ρ ρᵀ = 1`), the
transported basis of `ker T` (`Matrix.exists_kernelBasis_of_shear`) with invertible Gram matrix
(`Matrix.isUnit_det_landauGram_of_shear`, from `|det (σ_tot D)| = 1`) and the positivity of the full
Landau form for that basis (given for every such basis) supply its remaining hypotheses. -/
theorem towerLogNormaliser_traceless_eq_landau_of_gaugeFrame {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] {L N K k : ℕ} (hk : k ≤ K)
    [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (q : ∀ j, Matrix (levelCoordIndex ι κ L N (K - (j + 1))) (levelCoordIndex ι κ L N (K - j)) ℝ)
    (hqf : ∀ j (x : levelCoordIndex ι κ L N (K - (j + 1))) (y : levelCoordIndex ι κ L N (K - j)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → q j x y = 0)
    {A : Matrix (levelCoordIndex ι κ L N (K - 0)) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    (hA : Aᵀ = A)
    (hAf : ∀ x y : levelCoordIndex ι κ L N (K - 0),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → A x y = 0)
    (σ₀ : Matrix (towerGaugeIndex ι κ L N K k 0) (levelCoordIndex ι κ L N (K - 0)) ℝ)
    (σ : ∀ j : ℕ, Matrix (towerGaugeIndex ι κ L N K k (j + 1))
      (levelCoordIndex ι κ L N (K - (j + 1))) ℝ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    (eg : (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ⊕
      ((ι → ZMod (towerSize L N (K - k))) × κ) ≃ (ι → ZMod (towerSize L N K)) × κ)
    (hegl : ∀ g, eg (Sum.inl g) = (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g))
    (hegr : ∀ z a, eg (Sum.inr (z, a)) = (levelEmbedN L N K (K - k) z, a))
    {X : Matrix (levelCoordIndex ι κ L N (K - 0)) ((ι → ZMod (towerSize L N K)) × κ) ℝ}
    {Xc : Matrix (levelCoordIndex ι κ L N (K - k)) ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ}
    {QB : Matrix (levelCoordIndex ι κ L N (K - k)) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    {ρ T : Matrix ((ι → ZMod (towerSize L N (K - k))) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ}
    {Λ : Matrix ((ι → ZMod (towerSize L N (K - k))) × κ) (levelCoordIndex ι κ L N (K - 0)) ℝ}
    {CR : Matrix ((ι → ZMod (towerSize L N K)) × κ)
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ}
    (hX : X = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
      (gaugeDirection (Pi.single · 1) U).toLinearMap)
    (hXc : Xc = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (levelBasis b (K - k)) (gaugeDirection (Pi.single · 1)
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - k))).toLinearMap)
    (hρdef : ρ = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (LinearMap.funLeft ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (levelEmbedN L N K (K - k))))
    (hT : T = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (towerGaugeAverage contourFamily U (K - k)))
    (hCRdef : CR = Matrix.of fun x g ↦
      if (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g) = x then 1 else 0)
    (hAX : A * X = 0)
    (hQX : Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) q k * X = Xc * ρ)
    (hΛX : Λ * X = ρ - T)
    (hQB : QB = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) q k - Xc * Λ)
    (hE : ρ * ρᵀ = 1 → ∃ E : Matrix ((ι → ZMod (towerSize L N K)) × κ)
      ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ, ρ * E = 1 ∧ T * E = 1)
    (hΛf : ∀ (x : (ι → ZMod (towerSize L N (K - k))) × κ) (i : levelCoordIndex ι κ L N (K - 0)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → Λ x i = 0)
    (hQBf : ∀ (i : levelCoordIndex ι κ L N (K - k)) (j : levelCoordIndex ι κ L N (K - 0)),
      ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b j.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → QB i j = 0)
    (hPD : ∀ CB : Matrix ((ι → ZMod (towerSize L N K)) × κ)
        (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ,
      T * CB = 0 → (∀ μ, T *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
      IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det →
      (A + X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ +
        QBᵀ * QB).PosDef)
    (hσf : |(Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) q σ₀ σ k *
      towerGaugeMatrix b U k).det| = 1)
    (hσt : |(Matrix.towerSlice (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (G := fun j ↦ {g : towerGaugeIndex ι κ L N K k j //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
        (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k *
      (towerGaugeMatrix b U k).submatrix Subtype.val
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val))).det| = 1) :
    ∀ (Xt : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : (ι → ZMod (towerSize L N K)) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Xt = X.submatrix Subtype.val Subtype.val →
    ∀ (Tt : Matrix {x : (ι → ZMod (towerSize L N (K - k))) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : (ι → ZMod (towerSize L N K)) × κ //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Tt = T.submatrix Subtype.val Subtype.val →
    ∀ (QBt : Matrix {x : levelCoordIndex ι κ L N (K - k) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      QBt = QB.submatrix Subtype.val Subtype.val →
    ∀ (Ht : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
      {x : levelCoordIndex ι κ L N (K - 0) //
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
      Ht = A.submatrix Subtype.val Subtype.val →
    (∃ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        ({g : towerGaugeIndex ι κ L N K k 0 //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
        Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
      Tt * CB = 0 ∧ (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) ∧
        IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det) ∧
    ∀ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        ({g : towerGaugeIndex ι κ L N K k 0 //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
        Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
          Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
      Tt * CB = 0 → (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
      IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det → ∀ a : ℝ, 0 < a →
      Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val)
        (fun j ↦ ((σ j).submatrix
          (Subtype.val : {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
          (σ j).submatrix Subtype.val Subtype.val)
        (Ht + ((σ₀).submatrix
            (Subtype.val : {g : towerGaugeIndex ι κ L N K k 0 //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
          (σ₀).submatrix Subtype.val Subtype.val) k =
        ((Fintype.card {x : levelCoordIndex ι κ L N (K - 0) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} : ℝ) -
          Fintype.card {x : levelCoordIndex ι κ L N (K - k) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) / 2 *
            Real.log (2 * Real.pi) -
          Real.log (Ht + Xt * (Xtᵀ * Xt * CB *
            ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ +
              QBtᵀ * QBt).det / 2 +
          Real.log (1 + Matrix.marginalPrecision (Ht + Xt * (Xtᵀ * Xt * CB *
            ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ) QBt).det / 2 +
          Real.log (Xtᵀ * Xt + a • (Ttᵀ * Tt)).det +
          Real.log (Tt * ((Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹ * (Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹) *
            Ttᵀ).det / 2
 := by
  obtain ⟨-, hCRR, hρρ, hρC, hXC⟩ := exists_towerGaugeIndex_frame hk b U CR hCRdef ρ hρdef X hX
  obtain ⟨E, hρE, hTE⟩ := hE hρρ
  obtain ⟨CB₀, hΦC, hTCB₀, hker₀⟩ := Matrix.exists_kernelBasis_of_shear eg hρE hTE hρC hCRR hρρ
  have hσu : IsUnit (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) q σ₀ σ k *
      (X * CR)).det := by
    rw [hXC]
    exact isUnit_iff_ne_zero.2 (abs_pos.1 (lt_of_lt_of_eq one_pos hσf.symm))
  have hGram₀ := Matrix.isUnit_det_landauGram_of_shear eg hΛX hρE hTE hρC hCRR hρρ hΦC hσu
  exact towerLogNormaliser_traceless_eq_landau_of_frame b hb U q hqf hA hAf σ₀ σ hq eg hegl hegr
    hX hXc hρdef hT hCRdef hAX hQX hΛX hQB hρE hTE hρC hCRR hρρ hΛf hQBf hTCB₀ hker₀ hGram₀
    (hPD CB₀ hTCB₀ hker₀ hGram₀) hXC hσt

/-- **The Landau form of the normaliser of the tower of `SU(2)` at backgrounds with loops near
`1`**: there is `r > 0` such that at every `U` with `det U(l) = 1` and loops of every level within
`r` of `1`, for every tower of `k ≤ K` steps whose steps, `Q^B_{K-k}(U)` and `Λ_{K-k}(U)` do not
couple the centre and `su(2)` (`exists_gaussianStepMatrix_apply_eq_zero_of_not_iff`,
`exists_toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_iff`), with `q_j q_jᵀ` invertible, a
symmetric Hessian `A` with `A X = 0`, `|det (σ_tot D)| = 1` for the composed slice and for its
restriction to the traceless basis vectors, a right inverse of `Q'_{K-k}(U)` and the positivity of
the full Landau form for every basis of `ker T` with invertible Gram matrix, the conclusion of
`towerLogNormaliser_traceless_eq_landau_curvatureBackground` holds at `U` (the shear identities
`exists_towerConstraint_mul_eq_and_towerBlockSumAverage_eq`; the class of the Hessian
`towerHessianMatrix_apply_eq_zero_of_not_iff`). -/
theorem exists_towerLogNormaliser_traceless_eq_landau_of_towerLoopsNear {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (o : List ι) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) →
      TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r U → ∀ k ≤ K,
      (∀ j (x : levelCoordIndex ι κ L N (K - (j + 1))) (y : levelCoordIndex ι κ L N (K - j)),
        ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
          Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
        gaussianStepMatrix b U j x y = 0) →
      (∀ (p : levelCoordIndex ι κ L N (K - k)) (p' : levelCoordIndex ι κ L N K),
        ¬(Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
          Matrix.trace (b p'.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
          (towerBlockSumAverage contourFamily U (K - k)) p p' = 0) →
      (∀ (p : (ι → ZMod (towerSize L N (K - k))) × κ) (p' : levelCoordIndex ι κ L N K),
        ¬(Matrix.trace (b p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
          Matrix.trace (b p'.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
        LinearMap.toMatrix (levelBasis b K) (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
          (towerContourPotential contourFamily U (K - k)) p p' = 0) →
      (∀ j < k, IsUnit (gaussianStepMatrix b U j * (gaussianStepMatrix b U j)ᵀ).det) →
      (towerHessianMatrix b τ Finset.univ U k 0)ᵀ = towerHessianMatrix b τ Finset.univ U k 0 →
      |(Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k * towerGaugeMatrix b U k).det| = 1 →
      |(Matrix.towerSlice (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (G := fun j ↦ {g : towerGaugeIndex ι κ L N K k j //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (fun j ↦ (gaussianStepMatrix b U j).submatrix Subtype.val Subtype.val)
          ((levelAxialSlice ι κ L N K o k 0).submatrix Subtype.val Subtype.val)
          (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1)).submatrix Subtype.val Subtype.val) k *
        (towerGaugeMatrix b U k).submatrix Subtype.val
          (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val))).det| = 1 →
      ∀ X, X = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
        (gaugeDirection (Pi.single · 1) U).toLinearMap →
      towerHessianMatrix b τ Finset.univ U k 0 * X = 0 →
      ∀ T, T = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
        (towerGaugeAverage contourFamily U (K - k)) →
      (∀ ρ, ρ = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
          (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
          (LinearMap.funLeft ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
            (levelEmbedN L N K (K - k))) →
        ρ * ρᵀ = 1 → ∃ E : Matrix ((ι → ZMod (towerSize L N K)) × κ)
          ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ, ρ * E = 1 ∧ T * E = 1) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      (∀ CB : Matrix ((ι → ZMod (towerSize L N K)) × κ)
          (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ,
        T * CB = 0 → (∀ μ, T *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
        IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det →
        (towerHessianMatrix b τ Finset.univ U k 0 +
          X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ +
            QBᵀ * QB).PosDef) →
      ∀ (Xt : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
        Xt = X.submatrix Subtype.val Subtype.val →
      ∀ (Tt : Matrix {x : (ι → ZMod (towerSize L N (K - k))) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
        Tt = T.submatrix Subtype.val Subtype.val →
      ∀ (QBt : Matrix {x : levelCoordIndex ι κ L N (K - k) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        {x : levelCoordIndex ι κ L N (K - 0) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
        QBt = QB.submatrix Subtype.val Subtype.val →
      ∀ (Ht : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        {x : levelCoordIndex ι κ L N (K - 0) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
        Ht = (towerHessianMatrix b τ Finset.univ U k 0).submatrix Subtype.val Subtype.val →
      (∃ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
          ({g : towerGaugeIndex ι κ L N K k 0 //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
          Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
        Tt * CB = 0 ∧ (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) ∧
          IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det) ∧
      ∀ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
          ({g : towerGaugeIndex ι κ L N K k 0 //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
          Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
        Tt * CB = 0 → (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
        IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det → ∀ a : ℝ, 0 < a →
        Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (fun j ↦ (gaussianStepMatrix b U j).submatrix Subtype.val Subtype.val)
          (fun j ↦ ((levelAxialSlice ι κ L N K o k (j + 1)).submatrix
            (Subtype.val : {g : towerGaugeIndex ι κ L N K k (j + 1) //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι κ L N K o k (j + 1)).submatrix Subtype.val Subtype.val)
          (Ht + ((levelAxialSlice ι κ L N K o k 0).submatrix
              (Subtype.val : {g : towerGaugeIndex ι κ L N K k 0 //
                Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι κ L N K o k 0).submatrix Subtype.val Subtype.val) k =
          ((Fintype.card {x : levelCoordIndex ι κ L N (K - 0) //
              Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} : ℝ) -
            Fintype.card {x : levelCoordIndex ι κ L N (K - k) //
              Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) / 2 *
              Real.log (2 * Real.pi) -
            Real.log (Ht + Xt * (Xtᵀ * Xt * CB *
              ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ +
                QBtᵀ * QBt).det / 2 +
            Real.log (1 + Matrix.marginalPrecision (Ht + Xt * (Xtᵀ * Xt * CB *
              ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ) QBt).det / 2 +
            Real.log (Xtᵀ * Xt + a • (Ttᵀ * Tt)).det +
            Real.log (Tt * ((Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹ * (Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹) *
              Ttᵀ).det / 2
 := by
  obtain ⟨r₃, hr₃, H9⟩ := exists_towerConstraint_mul_eq_and_towerBlockSumAverage_eq (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L b
  refine ⟨r₃, hr₃, fun N K _ U hUd hl₃ k hk hstep hQBc hΛc hqU hA hσf
    hσt X hX hAX T hT hE QB hQB hPD Xt hXt Tt hTt QBt hQBt Ht hHt ↦ ?_⟩
  obtain ⟨CR, hCRdef⟩ : ∃ CR : Matrix ((ι → ZMod (towerSize L N K)) × κ)
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ,
      CR = Matrix.of fun x g ↦
        if (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g) = x then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (LinearMap.funLeft ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
        (levelEmbedN L N K (K - k))) := ⟨_, rfl⟩
  obtain ⟨Xc, hXc⟩ : ∃ Xc, Xc = LinearMap.toMatrix
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k)) (levelBasis b (K - k))
      (gaugeDirection (Pi.single · 1) (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K
        U (K - k))).toLinearMap := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = LinearMap.toMatrix (levelBasis b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (towerContourPotential contourFamily U (K - k)) :=
    ⟨_, rfl⟩
  obtain ⟨eg, hegl, hegr⟩ := exists_towerGaugeIndex_sum_equiv (ι := ι) (κ := κ) (L := L)
    (N := N) hk
  obtain ⟨hQX, hΛX, hQB'⟩ := H9 N K _ hl₃ (isContourChoice_contourFamily (ι := ι)) k hk X hX Xc
    hXc ρ hρdef T hT Λ hΛ QB hQB
  -- the classes
  have hH : ∀ x y : levelCoordIndex ι κ L N (K - 0),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      towerHessianMatrix b τ Finset.univ U k 0 x y = 0 :=
    fun x y h ↦ towerHessianMatrix_apply_eq_zero_of_not_iff b hb hτ _ _ hUd k x y h
  have hQBf : ∀ (i : levelCoordIndex ι κ L N (K - k)) (j : levelCoordIndex ι κ L N (K - 0)),
      ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b j.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → QB i j = 0 := fun i j h ↦ by
    rw [hQB]
    exact hQBc i j h
  have hΛf : ∀ (x : (ι → ZMod (towerSize L N (K - k))) × κ)
      (i : levelCoordIndex ι κ L N (K - 0)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) → Λ x i = 0 := fun x i h ↦ by
    rw [hΛ]
    exact hΛc x i h
  exact towerLogNormaliser_traceless_eq_landau_of_gaugeFrame hk b hb U (gaussianStepMatrix b U)
    hstep hA hH (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1))
    hqU eg
    hegl hegr hX hXc hρdef hT hCRdef hAX hQX hΛX hQB' (fun hρρ ↦ hE ρ hρdef hρρ) hΛf hQBf hPD hσf
    hσt Xt hXt Tt hTt QBt hQBt Ht hHt

/-- **The tower normaliser of `SU(2)` at the constant curvature backgrounds in the Landau slice**
(four dimensions): there is `κ₀ > 0` such that for `L ≥ 2`, `τ = α re tr`, a basis `b` orthonormal
for `τ` each of whose vectors is traceless or central and every tower with `2 R < L N`, at every
background `U = U_s` with `t₀` traceless, fluxes quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`,
for every tower of `k ≤ K` steps, with `X_t`, `T_t`, `Q^B_t`, `H_t` the restrictions to the
traceless basis vectors of the matrices `X`, `T`, `Q^B` and of the Hessian of
`towerLogNormaliser_eq_landau_curvatureBackground`: a basis `C_B` of `ker T_t` with `Kᵀ K`
invertible exists, `K = X_tᵀ X_t C_B`, and for every such basis and every `a > 0` the normaliser of
the tower restricted to the traceless basis vectors (the tower of `SU(2)`) is
`(n_0' - n_k')/2 log 2π - ½ log det (H_t + X_t R X_tᵀ + Q^B_tᵀ Q^B_t)
  + ½ log det (1 + M(H_t + X_t R X_tᵀ, Q^B_t)) + log det P_s + ½ log det K_s`,
`R = K (Kᵀ K)⁻¹ Kᵀ`, `P_s = X_tᵀ X_t + a T_tᵀ T_t`, `K_s = T_t P_s⁻² T_tᵀ`: every matrix of the
tower is class-diagonal at these backgrounds
(`exists_towerLogNormaliser_traceless_eq_landau_of_towerLoopsNear`,
`exists_curvatureBackground_abs_det_towerSlice_traceless`). -/
theorem towerLogNormaliser_traceless_eq_landau_curvatureBackground {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hd : Fintype.card ι = 4) (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (hbτ : ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      ∀ (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ X, X = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
        (gaugeDirection (Pi.single · 1) U).toLinearMap →
      ∀ T, T = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
        (towerGaugeAverage contourFamily U (K - k)) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      ∀ (Xt : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
        Xt = X.submatrix Subtype.val Subtype.val →
      ∀ (Tt : Matrix {x : (ι → ZMod (towerSize L N (K - k))) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
        Tt = T.submatrix Subtype.val Subtype.val →
      ∀ (QBt : Matrix {x : levelCoordIndex ι κ L N (K - k) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        {x : levelCoordIndex ι κ L N (K - 0) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
        QBt = QB.submatrix Subtype.val Subtype.val →
      ∀ (Ht : Matrix {x : levelCoordIndex ι κ L N (K - 0) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
        {x : levelCoordIndex ι κ L N (K - 0) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ℝ),
        Ht = (towerHessianMatrix b τ Finset.univ U k 0).submatrix Subtype.val Subtype.val →
      (∃ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
          ({g : towerGaugeIndex ι κ L N K k 0 //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
          Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
        Tt * CB = 0 ∧ (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) ∧
          IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det) ∧
      ∀ CB : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}
          ({g : towerGaugeIndex ι κ L N K k 0 //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} ⊕
          Σ j : Fin k, {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) ℝ,
        Tt * CB = 0 → (∀ μ, Tt *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
        IsUnit ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB)).det → ∀ a : ℝ, 0 < a →
        Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (fun j ↦ (gaussianStepMatrix b U j).submatrix Subtype.val Subtype.val)
          (fun j ↦ ((levelAxialSlice ι κ L N K o k (j + 1)).submatrix
            (Subtype.val : {g : towerGaugeIndex ι κ L N K k (j + 1) //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι κ L N K o k (j + 1)).submatrix Subtype.val Subtype.val)
          (Ht + ((levelAxialSlice ι κ L N K o k 0).submatrix
              (Subtype.val : {g : towerGaugeIndex ι κ L N K k 0 //
                Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι κ L N K o k 0).submatrix Subtype.val Subtype.val) k =
          ((Fintype.card {x : levelCoordIndex ι κ L N (K - 0) //
              Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} : ℝ) -
            Fintype.card {x : levelCoordIndex ι κ L N (K - k) //
              Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) / 2 *
              Real.log (2 * Real.pi) -
            Real.log (Ht + Xt * (Xtᵀ * Xt * CB *
              ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ +
                QBtᵀ * QBt).det / 2 +
            Real.log (1 + Matrix.marginalPrecision (Ht + Xt * (Xtᵀ * Xt * CB *
              ((Xtᵀ * Xt * CB)ᵀ * (Xtᵀ * Xt * CB))⁻¹ * (Xtᵀ * Xt * CB)ᵀ) * Xtᵀ) QBt).det / 2 +
            Real.log (Xtᵀ * Xt + a • (Ttᵀ * Tt)).det +
            Real.log (Tt * ((Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹ * (Xtᵀ * Xt + a • (Ttᵀ * Tt))⁻¹) *
              Ttᵀ).det / 2 := by
  have hτc : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  obtain ⟨κ₁, hκ₁, Hσt⟩ := exists_curvatureBackground_abs_det_towerSlice_traceless L b hb ho ho'
  obtain ⟨κ₆, hκ₆, Hσ⟩ := exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix
    (A := Matrix (Fin 2) (Fin 2) ℂ) L b ho ho'
  obtain ⟨κ₂, hκ₂, Hq⟩ := exists_curvatureBackground_isUnit_det_gaussianStepMatrix (ι := ι) L b
  obtain ⟨r, hr, HM⟩ := exists_towerLogNormaliser_traceless_eq_landau_of_towerLoopsNear L b hb hτ o
  obtain ⟨r₀, hr₀, H₀⟩ := exists_gaussianStepMatrix_apply_eq_zero_of_not_iff (ι := ι) L b hb
  obtain ⟨r₅, hr₅, H₅⟩ := exists_toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_iff (ι := ι)
    b hb L
  obtain ⟨κ₃, hκ₃, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L (lt_min hr (lt_min hr₀ hr₅))
  obtain ⟨κ₄, hκ₄, HE⟩ := exists_mul_eq_one_towerGaugeAverage_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L (by omega) b
  obtain ⟨κ₅, hκ₅, HL⟩ := exists_posDef_landau_curvatureBackground hL hd hτc hbτ
  refine ⟨min (min κ₁ κ₆) (min κ₂ (min κ₃ (min κ₄ κ₅))),
    lt_min (lt_min hκ₁ hκ₆) (lt_min hκ₂ (lt_min hκ₃ (lt_min hκ₄ hκ₅))),
    fun N K _ hN t₀ ht₀ θ c s Θ hq hΘ hκ U hU k hk X hX T hT QB hQB Xt hXt Tt hTt QBt hQBt
      Ht hHt ↦ ?_⟩
  have h₁ := (hκ.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h₆ := (hκ.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h₂ := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₃ := ((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₄ := (((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have h₅ := (((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  have hloops := Hl N K t₀ θ c s Θ hq hΘ h₃
  rw [← hU] at hloops
  have hUd := det_coe_curvatureBackground_eq_one (L := L) (N := N) (K := K) ht₀ θ c s
  rw [← hU] at hUd
  have hlr : TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r U :=
    fun i hi c' t ht ↦ (hloops i hi c' t ht).trans_le (min_le_left _ _)
  have hl₀ : TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r₀ U :=
    fun i hi c' t ht ↦ (hloops i hi c' t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hl₅ : TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r₅ U :=
    fun i hi c' t ht ↦ (hloops i hi c' t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have H₅' := H₅ N K U hUd hl₅ contourFamily (K - k) (Nat.sub_le K k)
  exact HM N K U hUd hlr k hk (H₀ N K U hUd hl₀) H₅'.1 H₅'.2
    (fun j hj ↦ by rw [hU]; exact Hq N K hN t₀ θ c s Θ hq hΘ h₂ j (hj.trans_le hk))
    (by rw [hU]; exact (towerHessianMatrix_curvatureBackground b τ hτc c hq k k).1)
    (by rw [hU]; exact Hσ N K t₀ θ c s Θ hq hΘ h₆ k hk)
    (by rw [hU]; exact Hσt N K t₀ ht₀ θ c s Θ hq hΘ h₁ k hk) X hX
    (by
      rw [hX, hU]
      exact towerHessianMatrix_mul_toMatrix_gaugeDirection_of_fderiv_eq_zero b τ hτc _
        (fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero τ hτc c hq) k) T hT
    (fun ρ hρ hρρ ↦ HE N K t₀ θ c s Θ hq hΘ h₄ U hU (isContourChoice_contourFamily (ι := ι))
      k hk ρ hρ T hT hρρ) QB hQB
    (fun CB h1 h2 h3 ↦ HL N K hN t₀ θ c s Θ hq hΘ h₅ U hU k hk X hX T hT QB hQB CB h1 h2 h3)
    Xt hXt Tt hTt QBt hQBt Ht hHt

/-- **Joint example of the hypotheses of
`towerLogNormaliser_traceless_eq_landau_curvatureBackground` at a nonflat background**: in four
dimensions (`ι = Fin 4`), on `Matrix (Fin 2) (Fin 2) ℂ` with `τ = ½ re tr` (of the form `α re tr`),
the basis `(1, σ₁, σ₂, σ₃)` (orthonormal for `τ`, each vector traceless or central,
`exists_basis_one_pauli`), the directions of `Fin 4` listed in order and the traceless `t₀ = diag
(1, -1)`: for every `κ₀ > 0` and every depth `K` there is `N₀` such that for every `N ≥ N₀` the form
`s θ` of curvature `s = 2π / (L^K N)` in the plane `(0, 1)` is quantized along `t₀` on the finest
torus, `Θ = 1` bounds its curvatures, `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, `2 R < L N`, and the background
`U_s` has a plaquette holonomy `≠ 1`
(`exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground`). With `L ≥ 2` these
are all the hypotheses of the theorem (its `DecidablePred` instance exists: equality of complex
numbers is decidable); the regime premises hold for every `κ₀`, in particular for the theorem's. -/
theorem exists_landau_traceless_curvatureBackground_joint (L : ℕ) [NeZero L] :
    ∃ (b : Module.Basis (Option (Fin 3)) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
      (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1) ∧
      (∀ x : Matrix (Fin 2) (Fin 2) ℂ,
        ((1 / 2 : ℝ) • reTrace (Fin 2)) x = 1 / 2 * (Matrix.trace x).re) ∧
      (∀ a a', ((1 / 2 : ℝ) • reTrace (Fin 2)) ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') =
        if a = a' then 1 else 0) ∧
      ((Finset.univ : Finset (Fin 4)).sort (· ≤ ·)).Nodup ∧
      (∀ μ : Fin 4, μ ∈ (Finset.univ : Finset (Fin 4)).sort (· ≤ ·)) ∧
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 = 1 ∧
      d 1 = -1 ∧ Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ K : ℕ, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        2 * stepFrameRadius (Fin 4) L < L * N ∧
        IsFluxQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ)) •
          MagneticKernel.intPhase (planeCurvature (0 : Fin 4) 1)) t₀ ∧
        (∀ μ ν : Fin 4, |MagneticKernel.intPhase (planeCurvature (0 : Fin 4) 1) (Pi.single μ 1)
          (Pi.single ν 1) - MagneticKernel.intPhase (planeCurvature (0 : Fin 4) 1)
            (Pi.single ν 1) (Pi.single μ 1)| ≤ 1) ∧
        |2 * Real.pi / (towerSize L N K : ℝ)| * 1 * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ ∧
        ∀ c : Fin 4 → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ (MagneticKernel.intPhase (planeCurvature (0 : Fin 4) 1)) c
            (2 * Real.pi / (towerSize L N K : ℝ))) ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  obtain ⟨b, -, -, hb, hbτ⟩ := exists_basis_one_pauli
  obtain ⟨t₀, d, ht, hd0, hd1, htr, hW⟩ :=
    exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := Fin 4) L
      (show (0 : Fin 4) < 1 by decide)
  refine ⟨b, t₀, d, hb, fun x ↦ ?_, fun a a' ↦ ?_, Finset.sort_nodup _ _,
    fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ), ht, hd0, hd1, htr, fun {κ₀} hκ₀ K ↦
      ⟨2 * stepFrameRadius (Fin 4) L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2,
        fun N _ hN ↦ ?_⟩⟩
  · simp only [FunLike.coe_smul, Pi.smul_apply, reTrace_apply, smul_eq_mul]
  · rw [← hbτ a a']
    simp only [FunLike.coe_smul, Pi.smul_apply, reTrace_apply, smul_eq_mul]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hW hκ₀ K N hN
    exact ⟨h1, h2.isFluxQuantizedAlong, h3, h4, h5⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.stepTransportDeriv_comp_of_map_unitaryConj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepTransportDeriv_comp_of_map_unitaryConj

/-- info:
'LatticeGauge.pathHolonomyDeriv_comp_of_map_unitaryConj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathHolonomyDeriv_comp_of_map_unitaryConj

/-- info:
'LatticeGauge.contourAverage_comp_linearMap' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.contourAverage_comp_linearMap

/-- info:
'LatticeGauge.stepContourPotential_comp_of_map_unitaryConj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepContourPotential_comp_of_map_unitaryConj

/-- info:
'LatticeGauge.stepGaugeAverage_comp_of_map_unitaryConj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepGaugeAverage_comp_of_map_unitaryConj

/-- info:
'LatticeGauge.gaugeDirection_comp_of_map_unitaryConj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaugeDirection_comp_of_map_unitaryConj

/-- info:
'LatticeGauge.towerGaugeAverage_comp_of_map_unitaryConj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerGaugeAverage_comp_of_map_unitaryConj

/-- info:
'LatticeGauge.exists_linearMap_unitaryConj_of_traceReflection' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_linearMap_unitaryConj_of_traceReflection

/-- info:
'LatticeGauge.toMatrix_apply_eq_zero_of_traceReflection' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_apply_eq_zero_of_traceReflection

/-- info:
'LatticeGauge.toMatrix_towerGaugeAverage_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_towerGaugeAverage_apply_eq_zero_of_not_iff

/-- info:
'LatticeGauge.stepBlockSumAverage_comp_of_map_unitaryConj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumAverage_comp_of_map_unitaryConj

/-- info:
'LatticeGauge.towerBlockSumAverage_comp_of_map_unitaryConj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerBlockSumAverage_comp_of_map_unitaryConj

/-- info:
'LatticeGauge.exists_toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_iff

/-- info:
'LatticeGauge.abs_det_toSquareBlockProp_central_of_forall_isAxialRow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_det_toSquareBlockProp_central_of_forall_isAxialRow

/-- info:
'LatticeGauge.exists_curvatureBackground_abs_det_towerSlice_traceless' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_curvatureBackground_abs_det_towerSlice_traceless

/-- info:
'LatticeGauge.toMatrix_gaugeDirection_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_gaugeDirection_apply_eq_zero_of_not_iff

/-- info:
'LatticeGauge.toMatrix_funLeft_levelEmbedN_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_funLeft_levelEmbedN_apply_eq_zero_of_not_iff

/-- info:
'LatticeGauge.exists_gaussianStepMatrix_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_gaussianStepMatrix_apply_eq_zero_of_not_iff

/-- info:
'LatticeGauge.towerHessianMatrix_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_apply_eq_zero_of_not_iff

/-- info:
'LatticeGauge.towerLogNormaliser_traceless_eq_landau_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLogNormaliser_traceless_eq_landau_of_not_iff

/-- info:
'LatticeGauge.towerLogNormaliser_traceless_eq_landau_of_frame' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLogNormaliser_traceless_eq_landau_of_frame

/-- info:
'LatticeGauge.towerLogNormaliser_traceless_eq_landau_of_gaugeFrame' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLogNormaliser_traceless_eq_landau_of_gaugeFrame

/-- info:
'LatticeGauge.exists_towerLogNormaliser_traceless_eq_landau_of_towerLoopsNear' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerLogNormaliser_traceless_eq_landau_of_towerLoopsNear

/-- info:
'LatticeGauge.towerLogNormaliser_traceless_eq_landau_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLogNormaliser_traceless_eq_landau_curvatureBackground

/-- info:
'LatticeGauge.exists_landau_traceless_curvatureBackground_joint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_landau_traceless_curvatureBackground_joint
