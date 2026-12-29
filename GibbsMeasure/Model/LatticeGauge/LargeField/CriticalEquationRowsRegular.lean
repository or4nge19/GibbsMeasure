/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsCurlCurl
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsChartRegime

/-!
# The regularity half of Proposition 7 of CMP 99 at the critical configuration

T. Bałaban, CMP 99 (1985), 75, (1.139)–(1.144), and CMP 102 (1985), 277, (14), (19): a field `A₀`
with the bounds (19) on `|A₀|` and `|½ Cᴴ C A₀|_{(-3)}`, twisted onto a background of the class
(14), gives a field of the class with the current.

* `twistField_mem_domainRegularSet_of_norm_half_curl_le`: at one geometry, with explicit `α₀`, `α₂`;
* `exists_twistField_realPart_mem_domainRegularSet_of_norm_half_curl_le`: at the scale `ε₁` of
  (19), with constants chosen before the volume.
-/

@[expose] public section

open Finset _root_.Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The regularity half of Proposition 7 of CMP 99 at a background of the class (14)**
(T. Bałaban, CMP 99 (1985), 75, (1.139)–(1.141), (1.144), at unit spacing): for `W` in the class
with `D⋆ ∂U` at `0 ≤ α ≤ 1` on the torus, a field `A₀` of a covariant jet norm with weights at
least `ℓ`, `ℓ²`, fixed by `π`, with `‖(½ Cᴴ C v(A₀))(y, ν)‖ ≤ E ℓ(y)⁻³`, and `Y` self-adjoint
with the values of `A₀`, `exp (i Y) W` is in the class with the current at `α₀ + 3 α₂` on every
region `R ⊆ Ω_0` for `α₀ ≥ (L² + (‖π‖ + 1)(1 + d)) α`, `α₂ ≥ L² ‖A₀‖`,
`α₂ ≥ L³ (∑_a ‖b_a‖) E + L² ‖π‖ (d - 1) 10 α L ‖A₀‖`, small as in
`twistField_mem_domainRegularSet`. -/
theorem twistField_mem_domainRegularSet_of_norm_half_curl_le {A κ : Type*} [CStarAlgebra A]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {L N K Mc : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    {R : Set (ι → ZMod (towerSize L N K))} (hR : R ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α : ℝ} (hα : 0 ≤ α)
    (hα1 : α ≤ 1)
    (hW : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ)
    (proj : A →L[ℂ] A) (hproj : ∀ (v : unitary A) (a : A),
      proj ((v : A) * a * star (v : A)) = v * proj a * star (v : A))
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ d, 0 ≤ w' d)
    (hlw : ∀ l, layerScale L K Ω l.site ≤ w l)
    (hlw' : ∀ d, layerScale L K Ω d.1.site ^ 2 ≤ w' d)
    (A₀ : ScaledSup (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      W w hw w' hw'))
    (hπ : ∀ l, proj (ScaledSup.toFun A₀ l) = ScaledSup.toFun A₀ l) {E : ℝ}
    (hE : ∀ (y : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
        fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
      E * (layerScale L K Ω y ^ 3)⁻¹)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (hY : ∀ l, (Y l : A) = ScaledSup.toFun A₀ l) {α₀ α₂ : ℝ}
    (h₀ : ((L : ℝ) ^ 2 + (‖proj‖ + 1) * (1 + Fintype.card ι)) * α ≤ α₀)
    (h₂ : (L : ℝ) ^ 2 * ‖A₀‖ ≤ α₂)
    (h₂' : (L : ℝ) ^ 3 * ((∑ a, ‖(b a : A)‖) * E) +
      (L : ℝ) ^ 2 * (‖proj‖ * ((Fintype.card ι - 1) * (10 * α * (L * ‖A₀‖)))) ≤ α₂)
    (hα₂ : 0 < α₂) (hα₀ : α₀ ≤ 1 / 2) (h₁ : 4 * α₀ + 12 * α₂ ≤ 1)
    (h₃ : ‖proj‖ * Fintype.card ι * (29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀) ≤ 1) :
    twistField W Y ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L
      (fun _ ↦ α₀ + 3 * α₂) (fun _ ↦ α₀ + 3 * α₂) Ω K
      R := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have hpl := (norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hα1 proj hW).1
  -- the class of `W` with the current at `α₀` on `Ω_0`
  have hC := LargeField.domainRegularSet_plaquetteDivergence_subset_current (Pi.single · 1) hα
    proj (C := ‖proj‖ + 1) (le_add_of_nonneg_right zero_le_one) (by positivity) hW
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have hq : 0 ≤ (‖proj‖ + 1) * (1 + Fintype.card ι) * α := mul_nonneg (by positivity) hα
  have hL2α : (L : ℝ) ^ 2 * α ≤ α₀ := by nlinarith only [h₀, hq]
  have hαα₀ : α ≤ α₀ := by nlinarith only [hL2α, mul_nonneg (sub_nonneg.2 hL2) hα]
  have hcα₀ : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ α₀ := by
    have k1 : α * (1 + Fintype.card ι * α) ≤ (1 + Fintype.card ι) * α := by
      nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hα)
        (sub_nonneg.2 hα1)]
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ ‖proj‖ + 1)
    nlinarith only [k2, h₀, mul_nonneg (pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) 2) hα]
  have hW0 : W ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L
      (fun _ ↦ α₀) (fun _ ↦ α₀) Ω K R :=
    ⟨fun p _ ↦ (hC.1 p (Or.inl (Set.mem_univ _))).trans_le
        (mul_le_mul_of_nonneg_right hαα₀ (sq_nonneg _)),
      fun l _ ↦ (hC.2 l (Or.inl (Set.mem_univ _))).trans_le
        (mul_le_mul_of_nonneg_right hcα₀ (pow_nonneg (levelSpacing_nonneg L _) 3))⟩
  -- the field on the stencils
  have hS : ∀ l, layerScale L K Ω l.site ≤ (covariantGradScaling
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W w hw w' hw').weight l := hlw
  have hLA : (L : ℝ) * ‖A₀‖ ≤ α₂ :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 two_ne_zero) (norm_nonneg _)).trans h₂
  have hYf : (fun l ↦ (Y l : A)) = ScaledSup.toFun A₀ := funext hY
  have hv : (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (Y ⟨q.1.1, q.1.2⟩ : A) q.2) =
      fun q ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨q.1.1, q.1.2⟩) q.2 :=
    funext fun q ↦ by rw [hY]
  refine twistField_mem_domainRegularSet (Pi.single · 1) proj one_pos NeZero.one_le
    (R := R) hR
    (Ξ := fun j ↦ {y | (L : ℝ) ^ j ≤ L * layerScale L K Ω y})
    (fun j hj l hl ν ↦ pow_le_mul_layerScale_stencil_of_meets hΩ hϱ hj hl ν) hW0
    (fun j _ p hp ↦ (norm_plaquetteHolonomy_sub_one_le_of_pow_le_mul_layerScale W hα hpl
      hp).trans (mul_le_mul_of_nonneg_right hL2α (sq_nonneg _)))
    (fun j _ l' hl' ↦ ?_) (fun j _ ν l' hl' ↦ ?_) (fun j hj l hl ↦ ?_)
    (hα.trans hαα₀) hα₀ hα₂ h₁ h₃
  · rw [hY l']
    exact (norm_toFun_le_of_pow_le_mul_layerScale hS A₀ hl').trans
      (mul_le_mul_of_nonneg_right hLA (by positivity))
  · rw [hYf]
    exact (norm_covariantGrad_one_le_of_pow_le_mul_layerScale W hw hw' hlw' A₀ ν hl').trans
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  · refine (norm_proj_covariantCurlCurl_one_le_of_meets b hτ hb hΩ hϱ hj hl W hα hpl proj hproj Y
      (fun l' ↦ by rw [hY]; exact hπ l') (r := L * ‖A₀‖)
      (fun l' hl' ↦ by rw [hY]; exact norm_toFun_le_of_pow_le_mul_layerScale hS A₀ hl') (E := E)
      (by rw [hv]; exact hE l.site l.dir)).trans ?_
    exact mul_le_mul_of_nonneg_right h₂' (by positivity)

/-- **The regularity half of Proposition 7 at the scale `ε₁` of (19), with constants chosen before
the volume** (T. Bałaban, CMP 99 (1985), 75, (1.144); CMP 102 (1985), 277, (14), (19)): for
`M ≥ 0` there are `a > 0` and `c > 0` such that, for every domain sequence with `ϱ ≥ 4 L`, every
`W` in the class with `D⋆ ∂U` at `α` on the torus, every Hermitian field `A₀` of the norm (43) and
every `0 < ε₁ ≤ a` with `α ≤ ε₁`, `‖A₀‖ ≤ M ε₁` and `‖(½ Cᴴ C v(A₀))(y, ν)‖ ≤ M ε₁ ℓ(y)⁻³`, the
field `exp (i ℜ A₀) W` is in the class with the current at `c ε₁` on every region `R ⊆ Ω_0`. -/
theorem exists_twistField_realPart_mem_domainRegularSet_of_norm_half_curl_le [Nonempty ι]
    {A κ : Type*} [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (L : ℕ) [NeZero L] {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      4 * (L : ℝ) ≤ ϱ → ∀ R : Set (ι → ZMod (towerSize L N K)),
      R ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ),
      0 ≤ α → W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ A₀ : ScaledSup (covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K
            Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K
            Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)),
      (∀ l, IsSelfAdjoint (ScaledSup.toFun A₀ l)) →
      ∀ ε₁ : ℝ, 0 < ε₁ → α ≤ ε₁ → ε₁ ≤ a → ‖A₀‖ ≤ M * ε₁ →
      (∀ (y : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
        M * ε₁ * (layerScale L K Ω y ^ 3)⁻¹) →
      twistField W (fun l ↦ realPart (ScaledSup.toFun A₀ l)) ∈ domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (ContinuousLinearMap.id ℂ A) 1) L (fun _ ↦ c * ε₁)
        (fun _ ↦ c * ε₁) Ω K R := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hid : ‖ContinuousLinearMap.id ℂ A‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hB : 0 ≤ ∑ a, ‖(b a : A)‖ := sum_nonneg fun a _ ↦ norm_nonneg _
  have hp0 : 0 ≤ (L : ℝ) ^ 2 * M := mul_nonneg (by positivity) hM
  have hp1 : 0 ≤ (L : ℝ) ^ 3 * ((∑ a, ‖(b a : A)‖) * M) :=
    mul_nonneg (by positivity) (mul_nonneg hB hM)
  have hp2 : 0 ≤ 10 * (L : ℝ) ^ 3 * Fintype.card ι * M := mul_nonneg (by positivity) hM
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (L : ℝ) ^ 2 + 2 * (1 + Fintype.card ι) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = (L : ℝ) ^ 2 * M + (L : ℝ) ^ 3 * ((∑ a, ‖(b a : A)‖) * M) +
      10 * (L : ℝ) ^ 3 * Fintype.card ι * M + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + 4 * c₀ + 12 * c₂ +
      Fintype.card ι * (29 * c₂ ^ 2 + 54 * c₂ + 16 * c₀) := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hc₂1 : 1 ≤ c₂ := by rw [hc₂]; linarith
  have hX0 : 0 ≤ Fintype.card ι * (29 * c₂ ^ 2 + 54 * c₂ + 16 * c₀) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (by positivity) (by linarith))
      (by linarith))
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  refine ⟨D⁻¹, c₀ + 3 * c₂, inv_pos.2 (by linarith), by linarith,
    fun N K Mc _ ϱ Ω hΩ hϱ R hR W α hα hW A₀ hsa ε₁ hε₁ hαε hεa hA hE ↦ ?_⟩
  have hDε : D * ε₁ ≤ 1 := (mul_le_mul_of_nonneg_left hεa (by linarith)).trans_eq
    (mul_inv_cancel₀ (by linarith))
  have hε1 : ε₁ ≤ 1 := (le_mul_of_one_le_left hε₁.le hD1).trans hDε
  rw [hD] at hDε
  have hα1 : α ≤ 1 := hαε.trans hε1
  have hc₂ε : 0 ≤ c₂ * ε₁ := mul_nonneg (by linarith) hε₁.le
  have hc₀ε : 0 ≤ c₀ * ε₁ := mul_nonneg hc₀0 hε₁.le
  have hXε := mul_nonneg hX0 hε₁.le
  -- the constants `α₀ = c₀ ε₁` and `α₂ = c₂ ε₁`
  have h₀ : ((L : ℝ) ^ 2 + (‖ContinuousLinearMap.id ℂ A‖ + 1) * (1 + Fintype.card ι)) * α ≤
      c₀ * ε₁ := by
    have k1 : ‖ContinuousLinearMap.id ℂ A‖ * (1 + Fintype.card ι) ≤ 1 * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_right hid (by positivity)
    have k2 : (L : ℝ) ^ 2 + (‖ContinuousLinearMap.id ℂ A‖ + 1) * (1 + Fintype.card ι) ≤ c₀ := by
      rw [hc₀]; linarith
    exact (mul_le_mul_of_nonneg_right k2 hα).trans (mul_le_mul_of_nonneg_left hαε hc₀0)
  have h₂ : (L : ℝ) ^ 2 * ‖A₀‖ ≤ c₂ * ε₁ := by
    have k1 : (L : ℝ) ^ 2 * ‖A₀‖ ≤ (L : ℝ) ^ 2 * M * ε₁ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA (by positivity)
    have k2 : (L : ℝ) ^ 2 * M ≤ c₂ := by rw [hc₂]; linarith
    linarith [k1, mul_le_mul_of_nonneg_right k2 hε₁.le]
  have h₂' : (L : ℝ) ^ 3 * ((∑ a, ‖(b a : A)‖) * (M * ε₁)) +
      (L : ℝ) ^ 2 * (‖ContinuousLinearMap.id ℂ A‖ * ((Fintype.card ι - 1) *
        (10 * α * (L * ‖A₀‖)))) ≤ c₂ * ε₁ := by
    have hαA : 0 ≤ 10 * α * ((L : ℝ) * ‖A₀‖) :=
      mul_nonneg (mul_nonneg (by norm_num) hα) (by positivity)
    have p1 : 10 * α * ((L : ℝ) * ‖A₀‖) ≤ 10 * 1 * ((L : ℝ) * (M * ε₁)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hα1 (by norm_num))
        (mul_le_mul_of_nonneg_left hA (by positivity)) (by positivity) (by norm_num)
    have p2 : ((Fintype.card ι : ℝ) - 1) * (10 * α * ((L : ℝ) * ‖A₀‖)) ≤
        (Fintype.card ι : ℝ) * (10 * 1 * ((L : ℝ) * (M * ε₁))) :=
      mul_le_mul (by linarith) p1 hαA (by positivity)
    have p3 : ‖ContinuousLinearMap.id ℂ A‖ * (((Fintype.card ι : ℝ) - 1) *
        (10 * α * ((L : ℝ) * ‖A₀‖))) ≤
        1 * ((Fintype.card ι : ℝ) * (10 * 1 * ((L : ℝ) * (M * ε₁)))) :=
      mul_le_mul hid p2 (mul_nonneg (by linarith) hαA) (by norm_num)
    have p4 := mul_le_mul_of_nonneg_left p3 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 2)
    have p5 := mul_le_mul_of_nonneg_right hc₂.ge hε₁.le
    linarith [p4, p5, mul_nonneg hp0 hε₁.le]
  have hα₂ : 0 < c₂ * ε₁ := mul_pos (by linarith) hε₁
  have h₁ : 4 * (c₀ * ε₁) + 12 * (c₂ * ε₁) ≤ 1 := by linarith [hDε, hXε, hε₁]
  have hα₀ : c₀ * ε₁ ≤ 1 / 2 := by linarith [h₁, hc₂ε, hc₀ε]
  have h₃ : ‖ContinuousLinearMap.id ℂ A‖ * Fintype.card ι *
      (29 * (c₂ * ε₁) ^ 2 + 54 * (c₂ * ε₁) + 16 * (c₀ * ε₁)) ≤ 1 := by
    have q1 : (c₂ * ε₁) ^ 2 ≤ c₂ ^ 2 * ε₁ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hε₁.le hε1 two_ne_zero) (sq_nonneg _)
    have q3 : 0 ≤ 29 * (c₂ * ε₁) ^ 2 + 54 * (c₂ * ε₁) + 16 * (c₀ * ε₁) :=
      add_nonneg (add_nonneg (by positivity) (by linarith)) (by linarith)
    have q4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hid (Nat.cast_nonneg (Fintype.card ι))) q3
    have q5 := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 29 * Fintype.card ι)
    linarith [q4, q5, hDε, hε₁, hc₀ε, hc₂ε]
  have key := twistField_mem_domainRegularSet_of_norm_half_curl_le b hτ hb hΩ hϱ hR hα hα1 hW
    (ContinuousLinearMap.id ℂ A) (fun _ _ ↦ rfl) _ _
    (fun l ↦ layerScale_le_pow_linkLayer hL0 K Ω l)
    (fun d ↦ pow_le_pow_left₀ (layerScale_pos (k := K) (Ω := Ω) hL0 d.1.site).le
      (layerScale_le_pow_linkLayer hL0 K Ω d.1) 2)
    A₀ (fun _ ↦ rfl) hE (fun l ↦ realPart (ScaledSup.toFun A₀ l))
    (fun l ↦ (hsa l).coe_realPart) h₀ h₂ h₂' hα₂ hα₀ h₁ h₃
  have hc : c₀ * ε₁ + 3 * (c₂ * ε₁) = (c₀ + 3 * c₂) * ε₁ := by ring
  rw [hc] at key
  exact key

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.twistField_mem_domainRegularSet_of_norm_half_curl_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.twistField_mem_domainRegularSet_of_norm_half_curl_le

/-- info:
'LatticeGauge.Multiscale.exists_twistField_realPart_mem_domainRegularSet_of_norm_half_curl_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_twistField_realPart_mem_domainRegularSet_of_norm_half_curl_le
