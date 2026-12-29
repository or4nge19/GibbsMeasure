/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsRegularWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurlBound

/-!
# The regularity half of Proposition 7 at its thresholds: a curved joint witness

The premises of `exists_twistField_realPart_mem_domainRegularSet_of_norm_half_curl_le` hold
jointly for every value of its threshold `a`, with `M` chosen first, at a curved background and a
field of one link with nonzero curl-curl; the twisted field is then in the class.
-/

@[expose] public section

open Finset _root_.Matrix

namespace LatticeGauge.Multiscale

/-- The field of the indicator of `q` is bounded by `1` at every site. -/
theorem norm_euclideanField_single_le_one {X κ : Type*} [DecidableEq X] [Fintype κ] [DecidableEq κ]
    (q : X × κ) (l : X) : ‖euclideanField (Pi.single q (1 : ℂ) : X × κ → ℂ) l‖ ≤ 1 := by
  by_cases h : l = q.1
  · subst h
    have hf : (fun i : κ ↦ (Pi.single q (1 : ℂ) : X × κ → ℂ) (q.1, i)) =
        (Pi.single q.2 (1 : ℂ) : κ → ℂ) := by
      funext i
      by_cases hi : i = q.2
      · subst hi
        simp
      · rw [Pi.single_eq_of_ne (fun hq ↦ hi (congrArg Prod.snd hq)),
          Pi.single_eq_of_ne hi]
    have he : euclideanField (Pi.single q (1 : ℂ) : X × κ → ℂ) q.1 =
        PiLp.single 2 q.2 (1 : ℂ) := congrArg (WithLp.toLp 2) hf
    rw [he, PiLp.norm_single, norm_one]
  · have he : euclideanField (Pi.single q (1 : ℂ) : X × κ → ℂ) l = 0 := by
      ext i
      exact Pi.single_eq_of_ne (fun hq ↦ h (congrArg Prod.fst hq)) 1
    rw [he, norm_zero]
    exact zero_le_one

section Witness

open scoped Matrix.Norms.L2Operator

local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) {τ : 𝕄 →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : 𝕄) * b a') = if a = a' then 1 else 0)

/-- **The premises of the regularity half of Proposition 7 at every threshold**: with
`M = 2 L² ‖b_{i₀}‖ + 8 d L³` chosen first, for every `a > 0` there are a curved background `W` in
the class at `α ≤ ε₁ ≤ a` and the Hermitian field `A₀ = ε₁ b_{i₀}` on one link with
`‖A₀‖ ≤ M ε₁`, `‖½ Cᴴ C A₀‖ ≤ M ε₁ ℓ⁻³` and nonzero curl-curl.

Exercises: (i) the premises of
`exists_twistField_realPart_mem_domainRegularSet_of_norm_half_curl_le` jointly at every value of
its threshold `a`; (iii) the background is curved and `½ Cᴴ C A₀ ≠ 0`,
in the same statement. -/
theorem exists_twistField_realPart_mem_domainRegularSet_threshold_witness [Nonempty κ] {L : ℕ}
    [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, 0 < a →
    ∃ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (1 + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (1 + 1) 1)) ι → unitary 𝕄) (α ε₁ : ℝ)
      (A₀ : ScaledSup (covariantGradScaling
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) W
        (fun l ↦ (L : ℝ) ^ linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) 1 Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) 1 Ω d.1) ^ 2)
        (fun _ ↦ sq_nonneg _))),
      IsDomainSequence L (1 + 1) 1 1 ϱ Ω ∧ 4 * (L : ℝ) ≤ ϱ ∧ 0 ≤ α ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l, IsSelfAdjoint (ScaledSup.toFun A₀ l)) ∧ 0 < ε₁ ∧ α ≤ ε₁ ∧ ε₁ ≤ a ∧
      ‖A₀‖ ≤ M * ε₁ ∧
      (∀ (y : ι → ZMod (towerSize L (1 + 1) 1)) (ν : ι), ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
          fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
        M * ε₁ * (layerScale L 1 Ω y ^ 3)⁻¹) ∧
      0 < ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
          fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (0, ν₀)‖ := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have : Fact (1 < towerSize L (1 + 1) 1) := ⟨by change 1 < L * (1 + 1); omega⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty κ)
  have hbi : 0 ≤ ‖(b i₀ : 𝕄)‖ := norm_nonneg _
  refine ⟨2 * (L : ℝ) ^ 2 * ‖(b i₀ : 𝕄)‖ + 8 * Fintype.card ι * (L : ℝ) ^ 3, by positivity,
    fun a ha ↦ ?_⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = min a 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε₁ := by rw [hε₁]; exact lt_min ha one_pos
  have hεa : ε₁ ≤ a := by rw [hε₁]; exact min_le_left _ _
  obtain ⟨ϱ, Ω, W, α, -, hϱ, hΩ, hα, hαa, hW, hcurv⟩ :=
    exists_isDomainSequence_mem_domainRegularSet_curved (L := L) hμν 1 1 hε0 (4 * L) 1
  -- the field `b_{i₀}` on the link `(0, ν₀)`, its coordinates and its norm
  obtain ⟨z, hz⟩ : ∃ z : ScaledSup (covariantGradScaling
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) W
      (fun l ↦ (L : ℝ) ^ linkLayer
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) 1 Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) 1 Ω d.1) ^ 2)
      (fun _ ↦ sq_nonneg _)), ScaledSup.toFun z =
        fun l ↦ if l = ⟨0, ν₀⟩ then (b i₀ : 𝕄) else 0 := ⟨ScaledSup.ofFun _ _, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ → ℂ,
      s = Pi.single (((0 : ι → ZMod (towerSize L (1 + 1) 1)), ν₀), i₀) (1 : ℂ) := ⟨_, rfl⟩
  have hv0 : (fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun z ⟨r.1.1, r.1.2⟩) r.2) = s :=
    funext fun r ↦ by
      rw [hz, hs]
      exact ofSelfAdjoint_repr_ite_eq_single b ⟨0, ν₀⟩ i₀ r
  have hv : (fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun ((ε₁ : ℂ) • z) ⟨r.1.1, r.1.2⟩) r.2) =
      (ε₁ : ℂ) • s := by
    rw [← hv0]
    funext r
    simp only [ScaledSup.toFun_smul, Pi.smul_apply, map_smul, Finsupp.smul_apply]
  have hsa : ∀ l, IsSelfAdjoint (ScaledSup.toFun ((ε₁ : ℂ) • z) l) := fun l ↦ by
    rw [ScaledSup.toFun_smul, Pi.smul_apply, hz]
    refine IsSelfAdjoint.smul (isSelfAdjoint_iff.2 (Complex.conj_ofReal ε₁)) ?_
    change IsSelfAdjoint (if l = ⟨0, ν₀⟩ then (b i₀ : 𝕄) else 0)
    split_ifs
    · exact (b i₀).2
    · exact IsSelfAdjoint.zero _
  have hlink : ∀ l, linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1)))
      1 Ω l ≤ 1 := fun l ↦ max_le (layer_le 1 Ω _) (layer_le 1 Ω _)
  have hzn : ‖z‖ ≤ 2 * (L : ℝ) ^ 2 * ‖(b i₀ : 𝕄)‖ := by
    rw [← ScaledSup.ofFun_toFun z, hz]
    refine norm_ofFun_covariantGradScaling_le_two_mul _ W _ _ (by positivity) hbi
      (fun l ↦ pow_le_pow_right₀ hL1 ((hlink l).trans (by norm_num))) (fun d ↦ ?_) _
      (fun l ↦ ?_)
    · exact pow_le_pow_left₀ (by positivity)
        ((pow_le_pow_right₀ hL1 (hlink d.1)).trans_eq (pow_one _)) 2
    · change ‖(if l = ⟨0, ν₀⟩ then (b i₀ : 𝕄) else 0)‖ ≤ ‖(b i₀ : 𝕄)‖
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact hbi
  have hsm : ∀ (c : ℂ) (v : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ → ℂ)
      (q : (ι → ZMod (towerSize L (1 + 1) 1)) × ι),
      euclideanField (c • v) q = c • euclideanField v q := fun c v q ↦ by
    ext i
    rfl
  have hsb : ∀ q, ‖euclideanField s q‖ ≤ 1 := fun q ↦ by
    rw [hs]
    exact norm_euclideanField_single_le_one
      (((0 : ι → ZMod (towerSize L (1 + 1) 1)), ν₀), i₀) q
  obtain ⟨H, hH⟩ : ∃ H : Matrix (((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ)
      (((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ) ℂ, H = ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) := ⟨_, rfl⟩
  have hHb : ∀ q, ‖euclideanField (H *ᵥ s) q‖ ≤ 8 * Fintype.card ι * 1 := fun q ↦ by
    rw [hH]
    exact norm_euclideanField_half_curl_mulVec_le (Pi.single · 1)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) hsb q.1 q.2
  have h8 : 0 ≤ 2 * (L : ℝ) ^ 2 * ‖(b i₀ : 𝕄)‖ * ε₁ := mul_nonneg (by positivity) hε0.le
  have h8' : 0 ≤ 8 * (Fintype.card ι : ℝ) * (L : ℝ) ^ 3 * ε₁ :=
    mul_nonneg (by positivity) hε0.le
  refine ⟨ϱ, Ω, W, α, ε₁, (ε₁ : ℂ) • z, hΩ, hϱ, hα.le, hW, hcurv, hsa, hε0, hαa, hεa, ?_,
    fun y ν ↦ ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    nlinarith [mul_le_mul_of_nonneg_left hzn hε0.le, h8']
  · rw [hv, ← hH, mulVec_smul, hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have hℓ0 : 0 < layerScale L 1 Ω y := layerScale_pos (k := 1) (Ω := Ω) hL0 y
    have hℓ : layerScale L 1 Ω y ≤ L :=
      (pow_le_pow_right₀ hL1 (layer_le 1 Ω y)).trans_eq (pow_one _)
    have hℓ3 : layerScale L 1 Ω y ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ hℓ0.le hℓ 3
    rw [le_mul_inv_iff₀ (pow_pos hℓ0 3)]
    calc ε₁ * ‖euclideanField (H *ᵥ s) (y, ν)‖ * layerScale L 1 Ω y ^ 3 ≤
        ε₁ * (8 * Fintype.card ι * 1) * (L : ℝ) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hHb (y, ν)) hε0.le) hℓ3 (pow_pos hℓ0 3).le
            (mul_nonneg hε0.le (by positivity))
      _ ≤ (2 * (L : ℝ) ^ 2 * ‖(b i₀ : 𝕄)‖ + 8 * Fintype.card ι * (L : ℝ) ^ 3) * ε₁ := by
        nlinarith [h8]
  · rw [hv, ← hH, mulVec_smul, hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    refine mul_pos hε0 ?_
    have hpos1 : 1 / 2 ≤ ‖(H *ᵥ s) (((0 : ι → ZMod (towerSize L (1 + 1) 1)), ν₀), i₀)‖ := by
      rw [hH, hs]
      exact one_half_le_norm_half_curl_mulVec_single
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1)))
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) 0 hμν.ne
        (fun h ↦ by simpa using congrFun h μ₀) i₀
    exact lt_of_lt_of_le (by norm_num)
      (hpos1.trans (PiLp.norm_apply_le (euclideanField (H *ᵥ s) (0, ν₀)) i₀))

/-- **The regularity half of Proposition 7 reaches its conclusion at a curved background**: at
the `M` of `exists_twistField_realPart_mem_domainRegularSet_threshold_witness` and the thresholds
`a`, `c` of `exists_twistField_realPart_mem_domainRegularSet_of_norm_half_curl_le` at `M`, a curved
background in the class and a one-link field with nonzero curl-curl twist to a field in the class
with the current at `c ε₁`.

Exercises: (i) the composition of the threshold witness with the theorem; (iii) curvature and
`½ Cᴴ C A₀ ≠ 0` in the same statement. -/
theorem twistField_realPart_mem_domainRegularSet_threshold_witness [Nonempty κ] {L : ℕ}
    [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ M a c : ℝ, 0 ≤ M ∧ 0 < a ∧ 0 < c ∧
    ∃ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (1 + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (1 + 1) 1)) ι → unitary 𝕄) (α ε₁ : ℝ)
      (A₀ : ScaledSup (covariantGradScaling
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) W
        (fun l ↦ (L : ℝ) ^ linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) 1 Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1))) 1 Ω d.1) ^ 2)
        (fun _ ↦ sq_nonneg _))),
      IsDomainSequence L (1 + 1) 1 1 ϱ Ω ∧ 0 ≤ α ∧ α ≤ ε₁ ∧ ε₁ ≤ a ∧ 0 < ε₁ ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ ‖A₀‖ ≤ M * ε₁ ∧
      0 < ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
          fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (0, ν₀)‖ ∧
      twistField W (fun l ↦ realPart (ScaledSup.toFun A₀ l)) ∈ domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (ContinuousLinearMap.id ℂ 𝕄) 1) L (fun _ ↦ c * ε₁)
        (fun _ ↦ c * ε₁) Ω 1 (Ω 0 : Set (ι → ZMod (towerSize L (1 + 1) 1))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨M, hM, H⟩ :=
    exists_twistField_realPart_mem_domainRegularSet_threshold_witness b hτ hb (L := L) hμν
  obtain ⟨a, c, ha, hc, HR⟩ :=
    exists_twistField_realPart_mem_domainRegularSet_of_norm_half_curl_le b hτ hb L hM
      (ι := ι)
  obtain ⟨ϱ, Ω, W, α, ε₁, A₀, hΩ, hϱ, hα, hW, hcurv, hsa, hε, hαε, hεa, hA, hE, hpos⟩ :=
    H a ha
  exact ⟨M, a, c, hM, ha, hc, ϱ, Ω, W, α, ε₁, A₀, hΩ, hα, hαε, hεa, hε, hW, hcurv, hA, hpos,
    HR (1 + 1) 1 1 ϱ Ω hΩ hϱ (Ω 0 : Set (ι → ZMod (towerSize L (1 + 1) 1))) subset_rfl W α hα
      hW A₀ hsa ε₁ hε hαε hεa hA hE⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_single_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_single_le_one

/-- info:
'LatticeGauge.Multiscale.exists_twistField_realPart_mem_domainRegularSet_threshold_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_twistField_realPart_mem_domainRegularSet_threshold_witness

/-- info:
'LatticeGauge.Multiscale.twistField_realPart_mem_domainRegularSet_threshold_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.twistField_realPart_mem_domainRegularSet_threshold_witness
