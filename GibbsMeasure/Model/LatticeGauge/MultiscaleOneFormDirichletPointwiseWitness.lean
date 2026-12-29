/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletDecayWitness

/-!
# A witness of the pointwise bounds on a proper first domain

The hypotheses of `exists_pointwise_inv_hessianCurlDefect_sub_le_on` hold together on a domain
`S` with `Ω₁ ⊆ S ≠ univ` at a curved background, and its conclusion holds there; those of
`exists_posDef_and_re_le_hessianCurlDefect_sub` hold together at a curved background with a
multiplier that vanishes nowhere.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

/-- **The hypotheses of `exists_pointwise_inv_hessianCurlDefect_sub_le_on` hold together on a
proper first domain at a curved background, and its conclusion holds there**: for `L ≥ 3`,
directions `μ₀ < ν₀` and `a > 0`, with the theorem's `C` and rate `δ₀ > 0`, there are a base
`N + 1`, the geometry of depth `1` whose first domain `Ω 1` is the block of side `L` of the
origin, a domain `S ⊇ Ω 1` with `dist(Sᶜ, Ω 1) > 1` and `S ≠ univ`, and a background `W` of
`2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that
`Δ_a↾S + Δ'↾S` (the multiplier `φ = 0`) is invertible with the value and covariant gradient
bounds of the theorem.

Exercises: (i) premise satisfiability, jointly, at the theorem's `N ≥ ν_*`, `ϱ = ϱ_*`,
`ε = ε_*`, `B_φ = 0`; (iii) non-degeneracy: `Ω 1` nonempty, `S` proper and the background curved,
stated in the same example. Not (ii). NOT shown: `Δ' ≠ 0` at this background. -/
theorem pointwise_inv_hessianCurlDefect_sub_on_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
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
      let e : BondOn S κ → BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ :=
        fun i ↦ ⟨i.1, Or.inl (mem_univ _)⟩
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L (N + 1) 1)), layerCorner L 1 Ω c = c →
      ∀ f : BondOn S κ → ℂ, (∀ i, f i ≠ 0 → layerCorner L 1 Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ Function.extend e f 0 ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν' : ι),
      ‖euclideanField (fun y ↦ Function.extend e (T⁻¹ *ᵥ f) 0 ⟨y, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
        C * M₀ * layerScale L 1 Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ Function.extend e (T⁻¹ *ᵥ f) 0 ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩)
            (x, μ')‖ ≤
        C * M₀ * layerScale L 1 Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c))) := by
  classical
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C, δ₀, hC, hδ₀, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_pointwise_inv_hessianCurlDefect_sub_le_on b τ htr hb (ι := ι) (κ := κ) hL ha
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
  simp only [sub_zero] at key
  exact ⟨C, δ₀, hC, hδ₀, νs + 2, Ω, S, W, hgeom, ⟨0, (hΩ1 0).2 h0⟩, hS, hSne, hsepS, hcurv, key⟩

/-- **The hypotheses of `exists_posDef_and_re_le_hessianCurlDefect_sub` hold together at a curved
background with a real multiplier that vanishes nowhere, and its conclusion holds there** (the data
of `towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`).

Exercises: (i) premise satisfiability, jointly, at `N = ν_*`, `ϱ = ϱ_*`, `ε = ε_*`, `B_φ = B_*`;
(iii) the curvature and the nonvanishing multiplier in the same example. Not (ii). -/
theorem posDef_and_re_le_hessianCurlDefect_sub_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ (∀ c i, φm c i ≠ 0) ∧
      (∀ c i, star (φm c i) = φm c i) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      let T := multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω
            (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
        (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      T.PosDef ∧ ∀ v, RCLike.re (star v ⬝ᵥ (T *ᵥ v)) ≤ C₁ * RCLike.re (star v ⬝ᵥ v)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C₁, hC₁, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_posDef_and_re_le_hessianCurlDefect_sub b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨C₁, hC₁, νs, Ω, W, φm, hcurv, hφ0, hφr, ?_⟩
  intro Qb Ξ T
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.pointwise_inv_hessianCurlDefect_sub_on_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pointwise_inv_hessianCurlDefect_sub_on_curved_witness

/-- info:
'LatticeGauge.Multiscale.posDef_and_re_le_hessianCurlDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.posDef_and_re_le_hessianCurlDefect_sub_curved_witness
