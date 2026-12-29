/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsGreenBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowContourColour

/-!
# The second jet of the averages through a lift, paired with the current

T. Bałaban, CMP 102 (1985), 277, (99), p. 293: the operator `Δ₁` of the critical equation is `Δ_π`
minus the part `δ ↦ ½ J (H (Φ″(0)(x, δ) + Φ″(0)(δ, x)))`, with `J = 𝒜′(0)` the pairing with the
current, `Φ` the coordinates of the averages and `H` a lift of the data on the retained rows. This
part is small with the current for every real lift `H` whose kernel decays exponentially from the
rows, for every `L ≥ 2`. The lift is a parameter: it may read its data through a proper subspace of
the self-adjoint elements.

* `exists_currentSecondJet_trace_and_norm_le_of_kernel`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Finite κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

include htr hb in
/-- **The current part of the second variation through a lift with a decaying kernel, every
`L ≥ 2`**: for `δ₀ > 0` and `B ≥ 0` there are `K₀ ≥ 0`, `α_* > 0`, `ϱ_*`, `ν_*`, bound before the
volume, the depth, the domain sequence, the background and the lift, with the following property at
a background of the class `𝔘_K({Ω_j}, α)` of T. Bałaban, CMP 102 (1985), 277, (14), p. 280,
`α ≤ α_*`. Let `H` be a lift of the data on the retained rows into a scaled space with weights at
least `ℓ`, which commutes with the star and whose value on the datum `w` of one row `p` is at most
`B e^{-δ₀ D(r(l), a_p)} m_p⁻¹ ‖w‖`. Then
`½ J (H (Φ″(0)(x, δ) + Φ″(0)(δ, x))) = ∑_l τ(δ(l) (Ξ x)(l))` for a linear `Ξ` with
`sup ℓ³ ‖Ξ x‖ ≤ α K₀ ‖x‖`. -/
theorem exists_currentSecondJet_trace_and_norm_le_of_kernel [Nonempty ι] [Nontrivial A]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {δ₀ B : ℝ} (hδ₀ : 0 < δ₀)
    (hB : 0 ≤ B) :
    ∃ K₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ {P : Type*} [Fintype P]
      (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
    ∀ H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w))) →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B * Real.exp (-(δ₀ * layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
    let Φ := fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let J := fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
    let Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
      ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
        (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
    ∃ Ξ : ScaledSup S →ₗ[ℂ] ScaledSup Y,
      (∀ δ x : ScaledSup S, ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun (Ξ x) l) =
        (1 / 2 : ℂ) * J (ScaledSup.toFun (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
          fderiv ℂ (fderiv ℂ Φ) 0 δ x)))) ∧
      ∀ x : ScaledSup S, ‖Ξ x‖ ≤ α * K₀ * ‖x‖ := by
  let := Fintype.ofFinite κ
  have hτ : ∀ x y : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (x * y) =
      Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (y * x) := fun x y ↦
    congrArg Complex.re (htr x y)
  obtain ⟨α₀, hα₀, ν₂, H2⟩ :=
    exists_apply_toFun_secondJet_eq_dotProduct_of_layer (ι := ι) (A := A) b hL
  obtain ⟨_, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_adjointColour (ι := ι) b hτ hb hL
  obtain ⟨α₁, ϱ₁, ν₁, hα₁, H7⟩ := H7 1 one_pos
  have hS0 := layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 2)
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  -- the constant of the multiplier and that of the operator
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * B *
      Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (δ₀ / 2) * ∑ i, ‖(b i : A)‖ := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (∑ c', ‖LinearMap.toContinuousLinearMap
      (b.ofSelfAdjoint.coord c')‖) ^ 2 * Fintype.card κ * (L * (√(Fintype.card κ) * (CΞ * M₁))) *
        (∑ c, ‖(b c : A)‖ ^ 2) := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by
    rw [hK₀]
    have : 0 ≤ ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 4 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
      8 * Fintype.card ι * Real.log L := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨K₀, min α₀ α₁, max (2 + X / δ₀) (max (2 * (Fintype.card ι + 1) * L)
      (max ϱ₁ (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L))), max ν₂ ν₁, hK₀0,
    lt_min hα₀ hα₁, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW P _ S hSw H hHs hker ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨hϱX, hϱ2, hϱ₁, hϱR⟩ := hϱ
  intro Φ J Y
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  -- the separation in the bound of the current through `H`
  have hXδ : 0 ≤ X / δ₀ := div_nonneg hX0 hδ₀.le
  have hϱ1 : 1 < ϱ := by linarith
  have hXϱ : X ≤ δ₀ * (ϱ - 1) := by
    have h1 : X ≤ (ϱ - 2) * δ₀ := (div_le_iff₀ hδ₀).1 (by linarith)
    nlinarith
  have hνδ : δ₀ / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      have h2 : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
      have h3 : 0 ≤ ((Fintype.card ι : ℝ) + 3) * Real.log L := by positivity
      rw [hX] at hXϱ
      linarith
    linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ δ₀ / 2 / 2 * (ϱ - 1) := by
    have h3 : 0 ≤ ((Fintype.card ι : ℝ) + 3) * Real.log L := by positivity
    rw [hX] at hXϱ
    linarith
  -- the multiplier from the current, its class and its reality
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * α * B *
      Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (δ₀ / 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hcol : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A),
      ‖J (ScaledSup.toFun (H fun j c ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
      M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖ := fun p w ↦ by
    rw [hM]
    exact norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet hΩ
      hϱ1 S H hB hker (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun x y ↦ htr x y) hα
      (fun _ _ ↦ le_rfl) hW (half_pos hδ₀) hνδ hcond p w
  obtain ⟨φm, hφm⟩ : ∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ,
      ∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        if retainedLevelBond hΩ s.1 s.2 = c then (J (ScaledSup.toFun (H fun j c' ↦
          (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
            ⟨j, c'⟩))).re else 0 : ℝ) : ℂ) := ⟨_, fun _ _ ↦ rfl⟩
  have hreal : ∀ c i, star (φm c i) = φm c i := fun c i ↦ by
    rw [hφm]
    exact Complex.conj_ofReal _
  have hclass : ∀ c i, ‖φm c i‖ ≤ α * M₁ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) := fun c i ↦ by
    rw [hφm]
    refine (norm_le_of_norm_apply_toFun_single_le b hΩ S H J hM0 hcol c i).trans_eq ?_
    rw [hM, hM₁]
    ring
  -- the matrix of the second jets, its sup form and its symmetry
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) := ⟨_, rfl⟩
  have Hc := H7 N K K Ω hΩ.isMultiscaleGeometry le_rfl hN.2 ϱ hϱ₁ hΩ.separated_of_one_le
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hαs.2 (sq_nonneg _))) _ rfl
  have hsup := Hc.2.2.2.2.1 φm (α * M₁) (mul_nonneg hα hM₁0) hclass
  have hherm := Hc.2.2.2.2.2 φm hreal
  rw [← hΞ] at hsup hherm
  have hreal' : ∀ c i, starRingEnd ℂ (φm c i) = φm c i := fun c i ↦ hreal c i
  have hΞr : Ξ.map (starRingEnd ℂ) = Ξ := by
    rw [hΞ]
    ext p q
    simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hreal', Complex.conj_ofReal]
  have hΞs := hherm.isSymm_of_map_starRingEnd hΞr
  have hsw : ∀ u v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      u ⬝ᵥ (Ξ *ᵥ v) = v ⬝ᵥ (Ξ *ᵥ u) := fun u v ↦ by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hΞs.eq]
  -- the pairing of the current with the columns of `H` is real
  have hτs : ∀ u : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star u) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) u) := fun u ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) u
  have hJr : ∀ (s : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (i : κ),
      (J (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩))).im = 0 := fun s i ↦ by
    have hy : star (fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩) =
        fun j c' ↦ (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩ := by
      funext j c'
      simp only [Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp only [selfAdjoint.star_val_eq, star_zero]
    have h1 := fderiv_weightedWilsonActionC_zero_star (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) hτs W (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩))
    rw [← hHs, hy] at h1
    exact Complex.conj_eq_iff_im.1 h1.symm
  have hid : ∀ x δ : ScaledSup S,
      J (ScaledSup.toFun (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ))) =
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) :=
    H2 N K Mc hN.1 ϱ Ω hΩ hϱ2 W α hα hαs.1 hWp S H J hJr φm hφm Ξ hΞ
  obtain ⟨ξL, hξL⟩ : ∃ ξL : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x, ξL δ x =
      (1 / 2 : ℂ) * J (ScaledSup.toFun (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))) :=
    ⟨LinearMap.mk₂ ℂ (fun δ x ↦ (1 / 2 : ℂ) * J (ScaledSup.toFun (H
        (fderiv ℂ (fderiv ℂ Φ) 0 x δ + fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
      (fun m₁ m₂ n ↦ by
        simp only [map_add, _root_.add_apply, ScaledSup.toFun_add]; ring)
      (fun c m n ↦ by
        simp only [map_smul, _root_.smul_apply, ← smul_add, ScaledSup.toFun_smul, smul_eq_mul]
        ring)
      (fun m n₁ n₂ ↦ by
        simp only [map_add, _root_.add_apply, ScaledSup.toFun_add]; ring)
      (fun c m n ↦ by
        simp only [map_smul, _root_.smul_apply, ← smul_add, ScaledSup.toFun_smul, smul_eq_mul]
        ring), fun _ _ ↦ rfl⟩
  have hξ : ∀ δ x, ξL δ x = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) := by
    intro δ x
    rw [hξL, map_add, ScaledSup.toFun_add, map_add, hid x δ,
      hsw (fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2), hid δ x]
    ring
  obtain ⟨Ξs, h1, h2⟩ := exists_sum_trace_mul_eq_and_norm_le_of_supForm b τ htr hb
    hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le (Nat.cast_nonneg _) hϱR
    (mul_nonneg hCΞ (mul_nonneg hα hM₁0)) Ξ (fun p q ↦ hΞs.apply p q) hsup S hSw ξL hξ
  refine ⟨Ξs, fun δ x ↦ (h1 δ x).trans (hξL δ x), fun x ↦ (h2 x).trans (le_of_eq ?_)⟩
  rw [hK₀]
  ring

end LatticeGauge.Multiscale
