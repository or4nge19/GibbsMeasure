/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianCommutator
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColour
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitTorusConfigurationZero
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLayeredWitness
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockCombesThomas

/-!
# A curved `U(2)` background in the colour classes of the commutator and of `D⋆ ∂`

The one-link field of `U(2)` equal to `g = diag (u, 1)` (`u` a unit complex number) on one link
and to `1` elsewhere, and its colour field `Ad g` in the coordinates of the Pauli basis of the
traceless self-adjoint `2 × 2` matrices (`Matrix.tracelessAdjointColour`, `tr (σ_a σ_b) = 2 δ_ab`,
the adjoint action on the traceless part). For a field of `U(1) = unitary ℂ` the adjoint action is
trivial and the colour field is flat (a remark, not formalised here). Here the colour field is
curved:

* `tracelessAdjointColour_pauli_apply_single_zero_of_diagonal`: the entry of `Ad g` on the
  coordinate of `σ₁` is `Re u`; `tracelessAdjointColour_pauli_ne_one_of_diagonal`: so `Ad g ≠ 1`
  when `u ≠ 1`;
* `exists_curved_unitary_two_plaquette_le`: with the constant `C ≥ 0` of the Pauli basis in
  `Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm`, for every `a ∈ (0, 2]` such a field `W`
  on `(ℤ/M)^ι`, `M ≥ 2`, has every plaquette within `4 a` of `1`, every plaquette of `Ad W` within
  `4 C a` of `1`, and the plaquette of `Ad W` at the origin in the plane `(μ₀, ν₀)` is not `1`;
* `exists_curved_tracelessAdjointColour_plaquetteDivergence_le`: the JOINT witness of
  `norm_plaquetteDivergence_tracelessAdjointColour_le_of_layerScale` (`D⋆ ∂` of the represented
  field): on every separated multiscale geometry and for every `α > 0`, a `U(2)` field with both
  scale conditions `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `‖D⋆ ∂W(l)‖ ≤ α ℓ(l)⁻³` whose colour field `Ad W` is
  curved, and the conclusion at it;
* `exists_curved_covariantLaplacian_comm_premises`: the JOINT witness of the premises on the field
  of `norm_euclideanField_covariantLaplacian_comm_le_of_plaquette`: on every multiscale geometry
  and for every `α > 0`, a curved colour field `U = Ad W` of a `U(2)` field with
  `‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²` and `‖D⋆ ∂U(l)‖ ≤ α ℓ(l)⁻³`;
* `exists_curved_covariantLaplacian_comm_le`: the JOINT example of that theorem: at every
  multiscale geometry with its separation and every `α > 0`, a curved colour field `U = Ad W` at
  which all its premises hold, and its conclusion there.

`D⋆ ∂` is bounded by the plaquettes through the link
(`LargeField.norm_plaquetteDivergence_le_card_sub_one_of_meets`, `≤ (d - 1) 2 δ`), and the
plaquettes of a one-link field by four link defects (`norm_plaquetteHolonomy_ite_sub_one_le`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

/-- The trace form of the Pauli basis of the traceless self-adjoint `2 × 2` matrices:
`tr (σ_a σ_b) = 2 δ_ab`. -/
theorem trace_coe_pauliTracelessBasis_mul (a a' : Fin 3) :
    ((Matrix.pauliTracelessBasis a : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.pauliTracelessBasis a').trace = if a = a' then 2 else 0 := by
  rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis,
    Matrix.trace_pauli_mul_pauli]

/-- `diag (u, 1)` is unitary for a unit complex number `u`. -/
theorem diagonal_unit_one_mem_unitary (u : unitary ℂ) :
    Matrix.diagonal ![(u : ℂ), 1] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : (starRingEnd ℂ) (u : ℂ) * u = 1 := Unitary.coe_star_mul_self u
  have h2 : (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1 := Unitary.coe_mul_star_self u
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine ⟨congrArg Matrix.diagonal (funext fun i ↦ ?_),
    congrArg Matrix.diagonal (funext fun i ↦ ?_)⟩ <;> fin_cases i <;> simp [h1, h2]

/-- `‖diag (u, 1) - 1‖ ≤ ‖u - 1‖` in the `L²` operator norm. -/
theorem norm_diagonal_unit_one_sub_one_le (u : unitary ℂ) :
    ‖Matrix.diagonal ![(u : ℂ), 1] - 1‖ ≤ ‖(u : ℂ) - 1‖ :=
  Matrix.l2_opNorm_diagonal_sub_one_le (norm_nonneg _) fun i ↦ by
    fin_cases i <;> simp

/-- **The entry of `Ad (diag (u, 1))` on the coordinate of `σ₁`** in the Pauli basis is `Re u`
(`diag (u, 1) σ₁ diag (u, 1)⋆` has the entry `ū` below the diagonal). -/
theorem tracelessAdjointColour_pauli_apply_single_zero_of_diagonal (u : unitary ℂ)
    (g : unitary (Matrix (Fin 2) (Fin 2) ℂ)) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(u : ℂ), 1]) :
    (Matrix.tracelessAdjointColour Matrix.pauliTracelessBasis trace_coe_pauliTracelessBasis_mul
        (two_ne_zero : (2 : ℂ) ≠ 0) g :
        EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (EuclideanSpace.single 0 1) 0 = (((u : ℂ).re : ℝ) : ℂ) := by
  have hrepr (X : Matrix.tracelessSelfAdjoint (Fin 2)) (a : Fin 3) :
      Matrix.pauliTracelessBasis.repr X a = Matrix.pauliCoordEquiv X a := by
    rw [Matrix.pauliTracelessBasis, Module.Basis.ofEquivFun_repr_apply]
  have hm : ((Matrix.diagonal ![(u : ℂ), 1] * Matrix.pauli 0 *
      star (Matrix.diagonal ![(u : ℂ), 1])) 1 0) = star (u : ℂ) := by
    simp [Matrix.pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]
  rw [Matrix.tracelessAdjointColour_apply_single, LinearMap.toMatrix_apply, hrepr]
  change ((((Matrix.tracelessUnitaryConj g (Matrix.pauliTracelessBasis 0) :
    Matrix.tracelessSelfAdjoint (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re : ℂ) = _
  rw [Matrix.coe_tracelessUnitaryConj_apply, Matrix.coe_pauliTracelessBasis, hg, hm]
  simp

/-- **`Ad (diag (u, 1)) ≠ 1` if `u ≠ 1`**: its entry on the coordinate of `σ₁` is `Re u`, and a
unit complex number with real part `1` is `1`. -/
theorem tracelessAdjointColour_pauli_ne_one_of_diagonal (u : unitary ℂ) (hu : (u : ℂ) ≠ 1)
    (g : unitary (Matrix (Fin 2) (Fin 2) ℂ)) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(u : ℂ), 1]) :
    Matrix.tracelessAdjointColour Matrix.pauliTracelessBasis trace_coe_pauliTracelessBasis_mul
      (two_ne_zero : (2 : ℂ) ≠ 0) g ≠ 1 := by
  intro h
  have key := tracelessAdjointColour_pauli_apply_single_zero_of_diagonal u g hg
  rw [h] at key
  have hre : (u : ℂ).re = 1 := by
    have h1 : ((((u : ℂ).re : ℝ) : ℂ)) = 1 := by
      rw [← key]
      simp
    exact_mod_cast h1
  have hn : Complex.normSq (u : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, CStarRing.norm_coe_unitary]
    norm_num
  rw [Complex.normSq_apply, hre] at hn
  have him : (u : ℂ).im = 0 := mul_self_eq_zero.1 (by linarith)
  exact hu (Complex.ext (by simp [hre]) (by simp [him]))

variable {ι : Type*} [LinearOrder ι]

/-- **A curved `U(2)` one-link field and its colour field**: there is `C ≥ 0` (the constant of the
Pauli basis in `Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm`) such that for every
`a ∈ (0, 2]`, on `(ℤ/M)^ι` with `M ≥ 2` and directions `μ₀ < ν₀`, the field `W` equal to
`diag (u, 1)`, `‖u - 1‖ = a`, on the link `⟨0, μ₀⟩` and to `1` elsewhere has every plaquette within
`4 a` of `1`, every plaquette of `Ad W` within `4 C a` of `1`, and the plaquette of `Ad W` at the
origin in the plane `(μ₀, ν₀)` is not `1`. -/
theorem exists_curved_unitary_two_plaquette_le [Finite ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ} [NeZero M], 2 ≤ M → ∀ {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ},
      0 < a → a ≤ 2 →
      ∃ W : LatticeLink (ι → ZMod M) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
        (∀ p : LatticePlaquette (ι → ZMod M) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 4 * a) ∧
        (∀ p : LatticePlaquette (ι → ZMod M) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.tracelessAdjointColour
              Matrix.pauliTracelessBasis trace_coe_pauliTracelessBasis_mul
              (two_ne_zero : (2 : ℂ) ≠ 0) (W l)) p :
            unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))) :
            EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) - 1‖ ≤ 4 * (C * a)) ∧
        plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.tracelessAdjointColour
            Matrix.pauliTracelessBasis trace_coe_pauliTracelessBasis_mul
            (two_ne_zero : (2 : ℂ) ≠ 0) (W l)) ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have := Fintype.ofFinite ι
  set Ad := Matrix.tracelessAdjointColour (κ := Fin 3) Matrix.pauliTracelessBasis
    trace_coe_pauliTracelessBasis_mul (two_ne_zero : (2 : ℂ) ≠ 0) with hAd
  refine ⟨4 * ∑ i, ∑ j, ‖(2 : ℂ)‖⁻¹ * Fintype.card (Fin 2) *
      ‖(Matrix.pauliTracelessBasis i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(Matrix.pauliTracelessBasis j : Matrix (Fin 2) (Fin 2) ℂ)‖,
    by positivity, fun {M} _ hM {μ₀ ν₀} hμν {a} ha ha2 ↦ ?_⟩
  obtain ⟨u, hu⟩ := LatticeGauge.exists_unitary_complex_norm_sub_one_eq ha.le ha2
  have hu1 : (u : ℂ) ≠ 1 := fun h ↦ by
    rw [h, sub_self, norm_zero] at hu
    linarith
  set g : unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨Matrix.diagonal ![(u : ℂ), 1], diagonal_unit_one_mem_unitary u⟩ with hgdef
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(u : ℂ), 1] := rfl
  have hg1 : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ a :=
    (norm_diagonal_unit_one_sub_one_le u).trans hu.le
  have hAdg : ‖((Ad g : unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))) :
      EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) - 1‖ ≤
      (4 * ∑ i, ∑ j, ‖(2 : ℂ)‖⁻¹ * Fintype.card (Fin 2) *
        ‖(Matrix.pauliTracelessBasis i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
        ‖(Matrix.pauliTracelessBasis j : Matrix (Fin 2) (Fin 2) ℂ)‖) * a :=
    (Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm trace_coe_pauliTracelessBasis_mul
      (two_ne_zero : (2 : ℂ) ≠ 0) g).trans
      (mul_le_mul_of_nonneg_left hg1 (by positivity))
  have : Fact (1 < M) := ⟨hM⟩
  have he : (Pi.single ν₀ (1 : ZMod M) : ι → ZMod M) ≠ 0 := fun h ↦ by
    have h' := congrFun h ν₀
    rw [Pi.single_eq_same, Pi.zero_apply] at h'
    exact one_ne_zero h'
  set l₀ : LatticeLink (ι → ZMod M) ι := ⟨0, μ₀⟩ with hl₀
  have hAdW : (fun l : LatticeLink (ι → ZMod M) ι ↦ Ad (if l = l₀ then g else 1)) =
      fun l ↦ if l = l₀ then Ad g else 1 := funext fun l ↦ by
    split_ifs
    · rfl
    · exact map_one Ad
  refine ⟨fun l ↦ if l = l₀ then g else 1, fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · have h := norm_plaquetteHolonomy_ite_sub_one_le
      (MonoidHom.id (unitary (Matrix (Fin 2) (Fin 2) ℂ))) (Pi.single · (1 : ZMod M)) l₀ g p
    simp only [MonoidHom.id_apply] at h
    linarith
  · rw [hAdW]
    have h := norm_plaquetteHolonomy_ite_sub_one_le
      (MonoidHom.id (unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))))
      (Pi.single · (1 : ZMod M)) l₀ (Ad g) p
    simp only [MonoidHom.id_apply] at h
    linarith
  · rw [hAdW, hl₀, plaquetteHolonomy_ite_eq (Pi.single · (1 : ZMod M)) hμν he 0 (Ad g)]
    exact tracelessAdjointColour_pauli_ne_one_of_diagonal u hu1 g hg

variable [Fintype ι]

/-- **Joint witness of the plaquette divergence of the traceless adjoint field**
(`norm_plaquetteDivergence_tracelessAdjointColour_le_of_layerScale`). Exercises: (i) PREMISE
SATISFIABILITY of the two scale conditions together and (iii) NON-DEGENERACY: the colour field
`Ad W` has a plaquette `≠ 1` (stated here). On
`(ℤ/M)^ι`, `M ≥ 2`, with directions `μ₀ < ν₀`, for every scale function `ℓ = L^{layer}` (any
`L ≥ 1`, `k`, `Ω`; the nesting, the separation at `ϱ ≥ 2 L` are the theorem's geometric premises,
taken as given and not used to build the field) and every `α > 0`: a `U(2)` field `W` with
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` and `‖D⋆ ∂W(l)‖ ≤ α ℓ(l)⁻³`, and the conclusion of the theorem at it.
Regime-dependent: the two scale conditions, met by the link defect
`a = min (α / (8 (d + 1) (L^k)³)) 2`. -/
theorem exists_curved_tracelessAdjointColour_plaquetteDivergence_le {M : ℕ} [NeZero M]
    (hM : 2 ≤ M) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod M)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod M))).dist x y)
    (hϱ : 2 * (L : ℝ) ≤ ϱ) {α : ℝ} (hα : 0 < α) :
    ∃ W : LatticeLink (ι → ZMod M) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p : LatticePlaquette (ι → ZMod M) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod M) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ α / layerScale L k Ω l.site ^ 3) ∧
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.tracelessAdjointColour
          Matrix.pauliTracelessBasis trace_coe_pauliTracelessBasis_mul
          (two_ne_zero : (2 : ℂ) ≠ 0) (W l)) ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      ∀ l : LatticeLink (ι → ZMod M) ι,
        ‖plaquetteDivergence (A := EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
          (Pi.single · 1) 1 (fun l' ↦ (Matrix.tracelessAdjointColour Matrix.pauliTracelessBasis
            trace_coe_pauliTracelessBasis_mul (two_ne_zero : (2 : ℂ) ≠ 0) (W l') :
            unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)))) l‖ ≤
          (∑ i, ∑ j, ‖(2 : ℂ)‖⁻¹ * Fintype.card (Fin 2) *
            ‖(Matrix.pauliTracelessBasis i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
            ‖(Matrix.pauliTracelessBasis j : Matrix (Fin 2) (Fin 2) ℂ)‖) *
            (2 + 2 * Fintype.card ι * (L : ℝ) ^ 4 * α) * α / layerScale L k Ω l.site ^ 3 := by
  obtain ⟨C, -, H⟩ := exists_curved_unitary_two_plaquette_le (ι := ι)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set P : ℝ := (L : ℝ) ^ k with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hL1
  set a : ℝ := min (α / (8 * ((Fintype.card ι : ℝ) + 1) * P ^ 3)) 2 with ha
  have ha0 : 0 < a := lt_min (by positivity) two_pos
  have ha2 : a ≤ 2 := min_le_right _ _
  have haα : a ≤ α / (8 * ((Fintype.card ι : ℝ) + 1) * P ^ 3) := min_le_left _ _
  obtain ⟨W, hW, -, hcurv⟩ := H hM hμν ha0 ha2
  have hℓ : ∀ x : ι → ZMod M, 1 ≤ layerScale L k Ω x ∧ layerScale L k Ω x ≤ P := fun x ↦
    ⟨one_le_layerScale hL x, pow_le_pow_right₀ hL1 (layer_le k Ω x)⟩
  have h8 : 8 * ((Fintype.card ι : ℝ) + 1) * a ≤ α / P ^ 3 := by
    calc 8 * ((Fintype.card ι : ℝ) + 1) * a ≤
          8 * ((Fintype.card ι : ℝ) + 1) * (α / (8 * ((Fintype.card ι : ℝ) + 1) * P ^ 3)) :=
          mul_le_mul_of_nonneg_left haα (by positivity)
      _ = α / P ^ 3 := by field_simp
  have hW₁ : ∀ p : LatticePlaquette (ι → ZMod M) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    obtain ⟨h1, h2⟩ := hℓ p.site
    refine (hW p).trans ?_
    have e1 : 4 * a ≤ α / P ^ 3 := by nlinarith [mul_nonneg hd0 ha0.le]
    have e2 : α / P ^ 3 ≤ α / layerScale L k Ω p.site ^ 2 := by
      refine div_le_div_of_nonneg_left hα.le (pow_pos (by linarith) 2) ?_
      calc layerScale L k Ω p.site ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
        _ ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
    linarith
  have hW₂ : ∀ l : LatticeLink (ι → ZMod M) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ α / layerScale L k Ω l.site ^ 3 := fun l ↦ by
    obtain ⟨h1, h2⟩ := hℓ l.site
    have hdiv := LargeField.norm_plaquetteDivergence_le_card_sub_one_of_meets
      (Pi.single · (1 : ZMod M)) (by positivity : (0 : ℝ) ≤ 4 * a) W l (fun p _ _ ↦ hW p)
    refine hdiv.trans ?_
    have e1 : ((Fintype.card ι : ℝ) - 1) * (2 * (4 * a)) ≤ α / P ^ 3 := by
      nlinarith [mul_nonneg hd0 ha0.le]
    have e2 : α / P ^ 3 ≤ α / layerScale L k Ω l.site ^ 3 :=
      div_le_div_of_nonneg_left hα.le (pow_pos (by linarith) 3)
        (pow_le_pow_left₀ (by linarith) h2 3)
    linarith
  exact ⟨W, hW₁, hW₂, hcurv, fun l ↦
    norm_plaquetteDivergence_tracelessAdjointColour_le_of_layerScale Matrix.pauliTracelessBasis
      trace_coe_pauliTracelessBasis_mul (two_ne_zero : (2 : ℂ) ≠ 0) hL hΩ hsep hϱ W hα.le
      hW₁ hW₂ l⟩

/-- **Joint witness of the premises on the field of the commutator bound**
(`norm_euclideanField_covariantLaplacian_comm_le_of_plaquette`). Exercises: (i) PREMISE
SATISFIABILITY of `hU` and `hdiv` together and (iii) NON-DEGENERACY: the colour field has a
plaquette `≠ 1` (stated here). On `(ℤ/M)^ι`, `M ≥ 2`, with directions `μ₀ < ν₀`, for every scale
function `ℓ = L^{layer}` (any `L ≥ 1`, `k`, `Ω`) and every `α > 0`, the colour field `U = Ad W`
of a `U(2)` field `W` (`Matrix.tracelessAdjointColour` at the Pauli basis) has
`‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²` and `‖D⋆ ∂U(l)‖ ≤ α ℓ(l)⁻³`. The geometric premises of the theorem
(`IsMultiscaleGeometry`, the separation) are not used to build the field. Regime-dependent: the
two premises on the field, met by the link defect `a = min (α / (8 (C + 1) (d + 1) (L^k)³)) 2`,
`C` the constant of the Pauli basis. -/
theorem exists_curved_covariantLaplacian_comm_premises {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L k : ℕ} (hL : 1 ≤ L) (Ω : ℕ → Finset (ι → ZMod M))
    {α : ℝ} (hα : 0 < α) :
    ∃ U : LatticeLink (ι → ZMod M) ι →
        unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      (∃ W : LatticeLink (ι → ZMod M) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
        U = fun l ↦ Matrix.tracelessAdjointColour Matrix.pauliTracelessBasis
          trace_coe_pauliTracelessBasis_mul (two_ne_zero : (2 : ℂ) ≠ 0) (W l)) ∧
      (∀ p : LatticePlaquette (ι → ZMod M) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p :
          unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))) :
          EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod M) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ α / layerScale L k Ω l.site ^ 3) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
  obtain ⟨C, hC, H⟩ := exists_curved_unitary_two_plaquette_le (ι := ι)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set P : ℝ := (L : ℝ) ^ k with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hL1
  set a : ℝ := min (α / (8 * (C + 1) * ((Fintype.card ι : ℝ) + 1) * P ^ 3)) 2 with ha
  have ha0 : 0 < a := lt_min (by positivity) two_pos
  have ha2 : a ≤ 2 := min_le_right _ _
  have haα : a ≤ α / (8 * (C + 1) * ((Fintype.card ι : ℝ) + 1) * P ^ 3) := min_le_left _ _
  obtain ⟨W, -, hU, hcurv⟩ := H hM hμν ha0 ha2
  have hℓ : ∀ x : ι → ZMod M, 1 ≤ layerScale L k Ω x ∧ layerScale L k Ω x ≤ P := fun x ↦
    ⟨one_le_layerScale hL x, pow_le_pow_right₀ hL1 (layer_le k Ω x)⟩
  have h8 : 8 * (C + 1) * ((Fintype.card ι : ℝ) + 1) * a ≤ α / P ^ 3 := by
    calc 8 * (C + 1) * ((Fintype.card ι : ℝ) + 1) * a ≤
          8 * (C + 1) * ((Fintype.card ι : ℝ) + 1) *
            (α / (8 * (C + 1) * ((Fintype.card ι : ℝ) + 1) * P ^ 3)) :=
          mul_le_mul_of_nonneg_left haα (by positivity)
      _ = α / P ^ 3 := by field_simp
  have hCa : 4 * (C * a) ≤ α / P ^ 3 := by
    nlinarith [mul_nonneg hd0 ha0.le, mul_nonneg hC ha0.le,
      mul_nonneg (mul_nonneg hC hd0) ha0.le]
  refine ⟨_, ⟨W, rfl⟩, fun p ↦ ?_, fun l ↦ ?_, hcurv⟩
  · obtain ⟨h1, h2⟩ := hℓ p.site
    refine (hU p).trans ?_
    have e2 : α / P ^ 3 ≤ α / layerScale L k Ω p.site ^ 2 := by
      refine div_le_div_of_nonneg_left hα.le (pow_pos (by linarith) 2) ?_
      calc layerScale L k Ω p.site ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
        _ ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
    linarith
  · obtain ⟨h1, h2⟩ := hℓ l.site
    have hdiv := LargeField.norm_plaquetteDivergence_le_card_sub_one_of_meets
      (Pi.single · (1 : ZMod M)) (by positivity : (0 : ℝ) ≤ 4 * (C * a)) _ l
      (fun p _ _ ↦ hU p)
    refine hdiv.trans ?_
    have e1 : ((Fintype.card ι : ℝ) - 1) * (2 * (4 * (C * a))) ≤ α / P ^ 3 := by
      nlinarith [mul_nonneg hd0 ha0.le, mul_nonneg hC ha0.le,
        mul_nonneg (mul_nonneg hC hd0) ha0.le]
    have e2 : α / P ^ 3 ≤ α / layerScale L k Ω l.site ^ 3 :=
      div_le_div_of_nonneg_left hα.le (pow_pos (by linarith) 3)
        (pow_le_pow_left₀ (by linarith) h2 3)
    linarith

open Matrix in
/-- **Joint example of the commutator bound at a curved colour field**
(`norm_euclideanField_covariantLaplacian_comm_le_of_plaquette`). Exercises: (i) PREMISE
SATISFIABILITY of ALL its premises together, at every multiscale geometry with its separation
(taken as given) and every `α > 0`, and (iii) NON-DEGENERACY: the colour field `U = Ad W` of a
`U(2)` field (`exists_curved_covariantLaplacian_comm_premises`) has a plaquette `≠ 1`, stated
here; the bound is the conclusion of the theorem at `U`. Nothing beyond the theorem is claimed
about the size of the commutator. -/
theorem exists_curved_covariantLaplacian_comm_le {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod M)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod M))).dist x y : ℝ))
    {α : ℝ} (hα : 0 < α) :
    ∃ U : LatticeLink (ι → ZMod M) ι →
        unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      ∀ (ν : ι) (w : (ι → ZMod M) × Fin 3 → ℂ) (x : ι → ZMod M),
        ‖euclideanField (((∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
              covariantStep (Pi.single · 1) U μ) * covariantStep (Pi.single · 1) U ν -
            covariantStep (Pi.single · 1) U ν * ∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
              covariantStep (Pi.single · 1) U μ) *ᵥ w) x‖ ≤
          α / layerScale L k Ω x ^ 3 * ‖euclideanField w (x + Pi.single ν 1)‖ +
            ∑ μ, (2 * (α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2) ^ 2 *
                ‖euclideanField w (x + Pi.single ν 1)‖ +
              α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 *
                (‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ w) (x + Pi.single ν 1)‖ +
                  ‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ w)
                    (x - Pi.single μ 1 + Pi.single ν 1)‖)) := by
  obtain ⟨U, -, hU, hdiv, hcurv⟩ :=
    exists_curved_covariantLaplacian_comm_premises hM hμν hgeom.one_le Ω hα
  exact ⟨U, hcurv, fun ν w x ↦
    norm_euclideanField_covariantLaplacian_comm_le_of_plaquette hgeom hϱ hsep hα.le hU hdiv ν w x⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.trace_coe_pauliTracelessBasis_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.trace_coe_pauliTracelessBasis_mul

/-- info:
'LatticeGauge.Multiscale.diagonal_unit_one_mem_unitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.diagonal_unit_one_mem_unitary

/-- info:
'LatticeGauge.Multiscale.norm_diagonal_unit_one_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_diagonal_unit_one_sub_one_le

/-- info:
'LatticeGauge.Multiscale.tracelessAdjointColour_pauli_apply_single_zero_of_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.tracelessAdjointColour_pauli_apply_single_zero_of_diagonal

/-- info:
'LatticeGauge.Multiscale.tracelessAdjointColour_pauli_ne_one_of_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.tracelessAdjointColour_pauli_ne_one_of_diagonal

/-- info:
'LatticeGauge.Multiscale.exists_curved_unitary_two_plaquette_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_curved_unitary_two_plaquette_le

/-- info:
'LatticeGauge.Multiscale.exists_curved_tracelessAdjointColour_plaquetteDivergence_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_curved_tracelessAdjointColour_plaquetteDivergence_le

/-- info:
'LatticeGauge.Multiscale.exists_curved_covariantLaplacian_comm_premises'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_curved_covariantLaplacian_comm_premises

/-- info:
'LatticeGauge.Multiscale.exists_curved_covariantLaplacian_comm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_curved_covariantLaplacian_comm_le
