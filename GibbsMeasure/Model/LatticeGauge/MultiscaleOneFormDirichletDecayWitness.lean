/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletDecay

/-!
# A witness of the decay on a proper first domain

The hypotheses of `exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette_on` hold
together on a domain `S` with `Ω₁ ⊆ S ≠ univ` at a curved background.

* `one_lt_dist_of_blockCorner_one_eq_zero`: a site far from the block of the origin;
* `isUnit_and_blockNorm_inv_hessianCurlDefect_on_curved_witness`: the joint witness.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

omit [Fintype ι] [LinearOrder ι] in
/-- A site of the block of side `L` of the origin has coordinates below `L`. -/
theorem val_lt_of_blockCorner_one_eq_zero {n L : ℕ} [NeZero n] (hL : 0 < L)
    {y : ι → ZMod n} (hy : blockCorner L 1 y = 0) (μ : ι) : (y μ).val < L := by
  have hv := congrArg (fun z : ι → ZMod n ↦ (z μ).val) hy
  simp only [val_blockCorner, pow_one, Pi.zero_apply, ZMod.val_zero] at hv
  have hq : (y μ).val / L = 0 := (Nat.mul_eq_zero.1 hv).resolve_right (Nat.pos_iff_ne_zero.1 hL)
  have hdm := Nat.div_add_mod (y μ).val L
  rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
  exact lt_of_eq_of_lt hdm.symm (Nat.mod_lt _ hL)

omit [Fintype ι] in
/-- On a torus of side `n > L + 2` the site `(L + 1, …, L + 1)` is at graph distance more than
one from every site of the block of side `L` of the origin. -/
theorem one_lt_dist_of_blockCorner_one_eq_zero [Finite ι] [Nonempty ι] {n L : ℕ} [NeZero n]
    (hL : 0 < L) (hn : L + 2 < n) {y : ι → ZMod n} (hy : blockCorner L 1 y = 0) :
    1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
      (fun _ ↦ ((L + 1 : ℕ) : ZMod n)) y := by
  obtain ⟨μ⟩ := ‹Nonempty ι›
  have hyμ := val_lt_of_blockCorner_one_eq_zero hL hy μ
  have hc : ((L + 1 : ℕ) : ZMod n).val = L + 1 := ZMod.val_natCast_of_lt (by omega)
  have hconn := SimpleGraph.addCayley_connected
    (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)
  refine lt_of_not_ge fun h ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · have he : ((L + 1 : ℕ) : ZMod n) = y μ := congrFun (hconn.dist_eq_zero_iff.1 h0) μ
    have hv := congrArg ZMod.val he
    rw [hc] at hv
    omega
  · obtain ⟨-, g, ⟨ν, rfl⟩, hg⟩ :=
      (SimpleGraph.addCayley_adj' _ _ _).1 (SimpleGraph.dist_eq_one_iff_adj.1 h1)
    have hδ : ((Pi.single ν (1 : ZMod n) : ι → ZMod n) μ).val ≤ 1 := by
      by_cases hνμ : μ = ν
      · rw [hνμ, Pi.single_eq_same, ZMod.val_one_eq_one_mod]
        exact Nat.mod_le 1 n
      · rw [Pi.single_eq_of_ne hνμ, ZMod.val_zero]
        exact zero_le_one
    rcases hg with hg | hg
    · have he := congrFun hg μ
      simp only [Pi.add_apply] at he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_add, hc, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have he := congrFun hg μ
      simp only [Pi.add_apply] at he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_add, hc, Nat.mod_eq_of_lt (by omega)] at hv
      omega

/-- **The inverse of a principal compression is not the compression of the inverse**: for
`A = !![2, 1; 1, 2]` the entry `(0, 0)` of `(A↾{0})⁻¹` is `1 / 2`, that of `A⁻¹` is `2 / 3`; the
Dirichlet inverse differs from the restricted torus inverse by the Schur correction
(`Matrix.extend_inv_submatrix_eq_sub`). -/
theorem inv_submatrix_apply_eq_and_inv_apply_eq_of_two_one :
    ((!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).submatrix ![0] ![0])⁻¹ 0 0 = 1 / 2 ∧
      (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = 2 / 3 := by
  constructor
  · have hA : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).submatrix ![0] ![0] = !![2] := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    rw [hA, Matrix.inv_def, Matrix.det_fin_one_of, Matrix.adjugate_fin_one]
    norm_num
  · norm_num [Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of]

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The hypotheses of `exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette_on`
hold together on a proper first domain at a curved background, and its conclusion holds there**:
for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`, with the theorem's `K₀` and rate `t > 0`, there are
a base `N + 1`, the geometry of depth `1` whose first domain `Ω 1` is the block of side `L` of the
origin, a domain `S ⊇ Ω 1` with `dist(Sᶜ, Ω 1) > 1` and `S ≠ univ`, and a background `W` of
`2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that
`Δ_a↾S + Δ'↾S` (the multiplier `φ = 0`) is invertible with the decay of the theorem.

Exercises: (i) premise satisfiability, jointly, at the theorem's `N ≥ ν_*`, `ϱ = ϱ_*`,
`ε = ε_*`, `B_φ = 0`; (iii) non-degeneracy: `Ω 1` nonempty, `S` proper and the background curved,
stated in the same example. Not (ii). NOT shown: `Δ' ≠ 0` at this background. -/
theorem isUnit_and_blockNorm_inv_hessianCurlDefect_on_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      IsMultiscaleGeometry L 1 Ω ∧ (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (let QbS : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let T := multiscaleOneFormOperator S L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω
            (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) QbS a +
        (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧ ∀ y z : ι → ZMod (towerSize L (N + 1) 1), layerCorner L 1 Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L 1 Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L 1 Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L 1 Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * T⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L 1 Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y z))) := by
  classical
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨K₀, t, hK₀, ht, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette_on b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have hL0 : 0 < L := by omega
  have hLn : L ∣ towerSize L (νs + 2 + 1) 1 := ⟨νs + 2 + 1, by rw [towerSize_eq, pow_one]⟩
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := ι) (show 1 ≤ L by omega) hLn
  have hside : L + 2 < towerSize L (νs + 2 + 1) 1 := by
    have h3 : L * 3 ≤ L * (νs + 2 + 1) := Nat.mul_le_mul_left L (by omega)
    rw [towerSize_eq, pow_one]
    omega
  obtain ⟨W, hW1, -, hcurv⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (νs + 2 + 1) 1)) (Pi.single · 1) hμν
    (η := εs / ((L : ℝ) ^ 1) ^ 2) (div_pos hεs (pow_pos (pow_pos (Nat.cast_pos.2 hL0) _) 2))
  let Ω : ℕ → Finset (ι → ZMod (towerSize L (νs + 2 + 1) 1)) := fun j ↦
    if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
  have hΩ1 : ∀ x, x ∈ Ω 1 ↔ blockCorner L 1 x = 0 := fun x ↦ by
    simp only [Ω, ↓reduceIte, mem_filter, mem_univ, true_and]
  let S : Finset (ι → ZMod (towerSize L (νs + 2 + 1) 1)) := univ.filter fun x ↦
    ∃ y ∈ Ω 1, (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 2 + 1) 1)))).dist x y ≤ 1
  have hS : Ω 1 ⊆ S := fun y hy ↦ mem_filter.2 ⟨mem_univ _, y, hy, by simp⟩
  have hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 2 + 1) 1)))).dist x y :=
    fun x hx y hy ↦ lt_of_not_ge fun h ↦ hx (mem_filter.2 ⟨mem_univ _, y, hy, h⟩)
  have hSne : S ≠ univ := by
    intro h
    have hx : (fun _ ↦ ((L + 1 : ℕ) : ZMod (towerSize L (νs + 2 + 1) 1))) ∈ S :=
      h ▸ mem_univ _
    obtain ⟨y, hy, hd⟩ := (mem_filter.1 hx).2
    exact (one_lt_dist_of_blockCorner_one_eq_zero hL0 hside ((hΩ1 y).1 hy)).not_ge hd
  have h0 : blockCorner L 1 (0 : ι → ZMod (towerSize L (νs + 2 + 1) 1)) = 0 := by
    funext μ
    simp [blockCorner]
  have hls : ∀ x, layerScale L 1 Ω x ≤ (L : ℝ) ^ 1 := fun x ↦
    pow_le_pow_right₀ (Nat.one_le_cast.2 hL0) (layer_le 1 Ω x)
  have hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L (νs + 2 + 1) 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        εs / layerScale L 1 Ω p.site ^ 2 := fun p ↦
    (hW1 p).trans (div_le_div_of_nonneg_left hεs.le (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (hls _) 2))
  have key := H (νs + 2 + 1) 1 1 Ω hgeom le_rfl (by omega) ϱs le_rfl
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W εs hεs.le le_rfl hW
    (fun _ _ ↦ 0) 0 le_rfl hBs.le (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) 0
    (by ext p q; simp) S hS hsepS _ rfl
  rw [sub_zero] at key
  exact ⟨K₀, t, hK₀, ht, νs + 2, Ω, S, W, hgeom, ⟨0, (hΩ1 0).2 h0⟩, hS, hSne, hsepS, hcurv, key⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.val_lt_of_blockCorner_one_eq_zero'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.val_lt_of_blockCorner_one_eq_zero

/-- info:
'LatticeGauge.Multiscale.one_lt_dist_of_blockCorner_one_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.one_lt_dist_of_blockCorner_one_eq_zero

/-- info:
'LatticeGauge.Multiscale.isUnit_and_blockNorm_inv_hessianCurlDefect_on_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_and_blockNorm_inv_hessianCurlDefect_on_curved_witness

/-- info:
'LatticeGauge.Multiscale.inv_submatrix_apply_eq_and_inv_apply_eq_of_two_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.inv_submatrix_apply_eq_and_inv_apply_eq_of_two_one
