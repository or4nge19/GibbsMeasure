/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsRegular
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSolutionLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreCurlWitness

/-!
# A curved witness of the regularity half of Proposition 7 at one geometry

The premises of `twistField_mem_domainRegularSet_of_norm_half_curl_le` hold jointly at a curved
background with a field of one link whose curl-curl is nonzero.

* `ofSelfAdjoint_repr_ite_eq_single`: the coordinates of a basis vector on one link;
* `twistField_mem_domainRegularSet_of_norm_half_curl_le_curved_witness`.
-/

@[expose] public section

open Finset _root_.Matrix

namespace LatticeGauge.Multiscale

/-- The coordinates of the field equal to the basis vector `b_{i₀}` on the link `l₀` and `0`
elsewhere are the indicator of `(l₀, i₀)`. -/
theorem ofSelfAdjoint_repr_ite_eq_single {X ι A κ : Type*} [DecidableEq X] [DecidableEq ι]
    [CStarAlgebra A] [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A))
    (l₀ : LatticeLink X ι) (i₀ : κ) (r : (X × ι) × κ) :
    b.ofSelfAdjoint.repr (if (⟨r.1.1, r.1.2⟩ : LatticeLink X ι) = l₀ then (b i₀ : A) else 0)
        r.2 = (Pi.single ((l₀.site, l₀.dir), i₀) (1 : ℂ) : (X × ι) × κ → ℂ) r := by
  rcases r with ⟨⟨x, μ⟩, i⟩
  rcases l₀ with ⟨y, ν⟩
  by_cases h : x = y ∧ μ = ν
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left rfl, ← Module.Basis.ofSelfAdjoint_apply, Module.Basis.repr_self]
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp [hi]
  · rw [ite_eq_right (fun h' ↦ h (LatticeLink.mk.inj h')), map_zero, Finsupp.zero_apply]
    have hne : ((x, μ), i) ≠ ((y, ν), i₀) := fun h' ↦
      h ⟨congrArg (fun q : (X × ι) × κ ↦ q.1.1) h', congrArg (fun q : (X × ι) × κ ↦ q.1.2) h'⟩
    rw [Pi.single_apply, ite_eq_right hne]

section Witness

open scoped Matrix.Norms.L2Operator

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) {τ : 𝕄 →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : 𝕄) * b a') = if a = a' then 1 else 0)

/-- **The premises of `twistField_mem_domainRegularSet_of_norm_half_curl_le` at a curved
background, with a nonzero curl-curl**: for `μ₀ < ν₀` there are a depth-one torus with the
domains `Ω₀ = univ`, `Ω₁ = ∅` and `ϱ ≥ 4 L`, a field `W` of `2 × 2` unitaries in the class with
`D⋆ ∂U` at `α > 0` whose `(μ₀, ν₀)` plaquette is nowhere `1`, a Hermitian field `A₀` with
`½ Cᴴ C v(A₀) ≠ 0` on the link `(0, ν₀)` (in the proof, `t b_{i₀}` on that link), and constants
`E`, `α₀`, `α₂` with all the premises of that theorem at `π = id`, and its conclusion.

Exercises: (i) the premises jointly; (iii) the curvature of `W`, `α > 0` and a nonzero
curl-curl, in the same statement. Not (ii). Not shown: these premises at the critical
configuration of Proposition 6 (its bounds (19) are a reduction to (128)); a proper domain. -/
theorem twistField_mem_domainRegularSet_of_norm_half_curl_le_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ (N : ℕ) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (α : ℝ)
      (A₀ : ScaledSup (covariantGradScaling
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) W
        (fun l ↦ (L : ℝ) ^ linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω d.1) ^ 2)
        (fun _ ↦ sq_nonneg _))) (E α₀ α₂ : ℝ),
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧ 4 * (L : ℝ) ≤ ϱ ∧ 0 < α ∧ α ≤ 1 ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l, IsSelfAdjoint (ScaledSup.toFun A₀ l)) ∧
      (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι), ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
          fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
        E * (layerScale L 1 Ω y ^ 3)⁻¹) ∧
      0 < ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
          fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (0, ν₀)‖ ∧
      ((L : ℝ) ^ 2 + (‖ContinuousLinearMap.id ℂ 𝕄‖ + 1) * (1 + Fintype.card ι)) * α ≤ α₀ ∧
      (L : ℝ) ^ 2 * ‖A₀‖ ≤ α₂ ∧
      (L : ℝ) ^ 3 * ((∑ a, ‖(b a : 𝕄)‖) * E) + (L : ℝ) ^ 2 *
        (‖ContinuousLinearMap.id ℂ 𝕄‖ * ((Fintype.card ι - 1) * (10 * α * (L * ‖A₀‖)))) ≤ α₂ ∧
      0 < α₂ ∧ α₀ ≤ 1 / 2 ∧ 4 * α₀ + 12 * α₂ ≤ 1 ∧
      ‖ContinuousLinearMap.id ℂ 𝕄‖ * Fintype.card ι * (29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀) ≤ 1 ∧
      twistField W (fun l ↦ realPart (ScaledSup.toFun A₀ l)) ∈ domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (ContinuousLinearMap.id ℂ 𝕄) 1) L (fun _ ↦ α₀ + 3 * α₂)
        (fun _ ↦ α₀ + 3 * α₂) Ω 1 (Ω 0 : Set (ι → ZMod (towerSize L (N + 1) 1))) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hid : ‖ContinuousLinearMap.id ℂ 𝕄‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (L : ℝ) ^ 2 + 2 * (1 + Fintype.card ι) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; linarith [sq_nonneg (L : ℝ)]
  have hQ : 1 ≤ 64 * P * (1 + Fintype.card ι) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hP1) hd0]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = (64 * P * (1 + Fintype.card ι))⁻¹ := ⟨_, rfl⟩
  have ha₀0 : 0 < a₀ := by rw [ha₀]; exact inv_pos.2 (by linarith)
  have ha₀1 : 64 * P * (1 + Fintype.card ι) * a₀ = 1 := by
    rw [ha₀]; exact mul_inv_cancel₀ (by linarith)
  obtain ⟨ϱ, Ω, W, α, -, hϱ, hΩ, hα, hαa, hW, hcurv⟩ :=
    exists_isDomainSequence_mem_domainRegularSet_curved (L := L) hμν 1 1 ha₀0 (4 * L) 1
  have hα1 : α ≤ 1 := by linarith [mul_nonneg (sub_nonneg.2 hQ) ha₀0.le]
  have : Fact (1 < towerSize L (1 + 1) 1) := ⟨by change 1 < L * (1 + 1); omega⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty κ)
  -- the field `b_{i₀}` on the link `(0, ν₀)` and its coordinates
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
  have hv : (fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun z ⟨r.1.1, r.1.2⟩) r.2) = s :=
    funext fun r ↦ by
      rw [hz, hs]
      exact ofSelfAdjoint_repr_ite_eq_single b ⟨0, ν₀⟩ i₀ r
  -- the curl-curl of `b_{i₀}`: nonzero at the link, bounded by a weighted sum
  obtain ⟨H, hH⟩ : ∃ H : Matrix (((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ)
      (((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ) ℂ, H = ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) := ⟨_, rfl⟩
  have hpos1 : 1 / 2 ≤ ‖(H *ᵥ s) (((0 : ι → ZMod (towerSize L (1 + 1) 1)), ν₀), i₀)‖ := by
    rw [hH, hs]
    exact one_half_le_norm_half_curl_mulVec_single
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (1 + 1) 1)))
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) 0 hμν.ne
      (fun h ↦ by simpa using congrFun h μ₀) i₀
  have hpos : 0 < ‖euclideanField (H *ᵥ s) (0, ν₀)‖ :=
    lt_of_lt_of_le (by norm_num)
      (hpos1.trans (PiLp.norm_apply_le (euclideanField (H *ᵥ s) (0, ν₀)) i₀))
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = ∑ q : (ι → ZMod (towerSize L (1 + 1) 1)) × ι,
      ‖euclideanField (H *ᵥ s) q‖ * layerScale L 1 Ω q.1 ^ 3 := ⟨_, rfl⟩
  have hq0 : ∀ q : (ι → ZMod (towerSize L (1 + 1) 1)) × ι,
      0 ≤ ‖euclideanField (H *ᵥ s) q‖ * layerScale L 1 Ω q.1 ^ 3 := fun q ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (layerScale_pos (k := 1) (Ω := Ω) hL0 q.1).le 3)
  have hE₁0 : 0 ≤ E₁ := by rw [hE₁]; exact sum_nonneg fun q _ ↦ hq0 q
  have hEpt : ∀ (y : ι → ZMod (towerSize L (1 + 1) 1)) (ν : ι),
      ‖euclideanField (H *ᵥ s) (y, ν)‖ ≤ E₁ * (layerScale L 1 Ω y ^ 3)⁻¹ := fun y ν ↦ by
    rw [le_mul_inv_iff₀ (pow_pos (layerScale_pos (k := 1) (Ω := Ω) hL0 y) 3), hE₁]
    exact single_le_sum (f := fun q : (ι → ZMod (towerSize L (1 + 1) 1)) × ι ↦
      ‖euclideanField (H *ᵥ s) q‖ * layerScale L 1 Ω q.1 ^ 3) (fun q _ ↦ hq0 q)
      (mem_univ (y, ν))
  -- the scale `t` of the field and the constants
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (L : ℝ) ^ 2 * ‖z‖ + ((L : ℝ) ^ 3 * ((∑ a, ‖(b a : 𝕄)‖) * E₁) +
      (L : ℝ) ^ 2 * (‖ContinuousLinearMap.id ℂ 𝕄‖ * ((Fintype.card ι - 1) *
        (10 * α * (L * ‖z‖))))) + 1 := ⟨_, rfl⟩
  have hR0 : 0 ≤ (L : ℝ) ^ 3 * ((∑ a, ‖(b a : 𝕄)‖) * E₁) + (L : ℝ) ^ 2 *
      (‖ContinuousLinearMap.id ℂ 𝕄‖ * ((Fintype.card ι - 1) * (10 * α * (L * ‖z‖)))) :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (sum_nonneg fun a _ ↦ norm_nonneg _) hE₁0))
      (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (mul_nonneg (by linarith)
        (mul_nonneg (mul_nonneg (by norm_num) hα.le) (by positivity)))))
  have hLz : 0 ≤ (L : ℝ) ^ 2 * ‖z‖ := mul_nonneg (by positivity) (norm_nonneg z)
  have hG1 : 1 ≤ G := by rw [hG]; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (200 * Fintype.card ι * G)⁻¹ := ⟨_, rfl⟩
  have hdG : 0 < 200 * (Fintype.card ι : ℝ) * G := mul_pos (by linarith) (by linarith)
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.2 hdG
  obtain ⟨α₂, hα₂def⟩ : ∃ α₂ : ℝ, α₂ = t * G := ⟨_, rfl⟩
  have h200 : 200 * (Fintype.card ι : ℝ) * α₂ = 1 := by
    calc 200 * (Fintype.card ι : ℝ) * α₂ =
        (200 * Fintype.card ι * G) * (200 * Fintype.card ι * G)⁻¹ := by rw [hα₂def, ht]; ring
      _ = 1 := mul_inv_cancel₀ hdG.ne'
  have hα₂0 : 0 < α₂ := by rw [hα₂def]; exact mul_pos ht0 (by linarith)
  have hα₂s : α₂ ≤ 1 / 200 := by linarith [mul_nonneg (sub_nonneg.2 hd1) hα₂0.le]
  obtain ⟨α₀, hα₀def⟩ : ∃ α₀ : ℝ, α₀ =
      ((L : ℝ) ^ 2 + (‖ContinuousLinearMap.id ℂ 𝕄‖ + 1) * (1 + Fintype.card ι)) * α := ⟨_, rfl⟩
  have hα₀0 : 0 ≤ α₀ := by rw [hα₀def]; exact mul_nonneg (by positivity) hα.le
  have hdα₀ : (1 + Fintype.card ι) * α₀ ≤ 1 / 64 := by
    have k1 : ‖ContinuousLinearMap.id ℂ 𝕄‖ * (1 + Fintype.card ι) ≤ 1 * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_right hid (by positivity)
    have k2 : (L : ℝ) ^ 2 + (‖ContinuousLinearMap.id ℂ 𝕄‖ + 1) * (1 + Fintype.card ι) ≤ P := by
      rw [hP]; linarith
    have k3 : α₀ ≤ P * a₀ := by
      rw [hα₀def]
      exact (mul_le_mul_of_nonneg_right k2 hα.le).trans
        (mul_le_mul_of_nonneg_left hαa (by linarith))
    have k4 := mul_le_mul_of_nonneg_left k3 (by positivity : (0 : ℝ) ≤ 1 + Fintype.card ι)
    linarith [k4, ha₀1]
  have hα₀s : α₀ ≤ 1 / 64 := by linarith [hdα₀, mul_nonneg hd0 hα₀0]
  -- the field `A₀ = t z`
  have hA : ‖(t : ℂ) • z‖ = t * ‖z‖ := by rw [norm_smul, Complex.norm_of_nonneg ht0.le]
  have hvA : (fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun ((t : ℂ) • z) ⟨r.1.1, r.1.2⟩) r.2) = (t : ℂ) • s := by
    rw [← hv]
    funext r
    simp only [ScaledSup.toFun_smul, Pi.smul_apply, map_smul, Finsupp.smul_apply]
  have hnA : ∀ q, ‖euclideanField (H *ᵥ fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun ((t : ℂ) • z) ⟨r.1.1, r.1.2⟩) r.2) q‖ =
      t * ‖euclideanField (H *ᵥ s) q‖ := fun q ↦ by
    have he : euclideanField (H *ᵥ ((t : ℂ) • s)) q = (t : ℂ) • euclideanField (H *ᵥ s) q := by
      rw [mulVec_smul]
      ext i
      simp only [euclideanField, PiLp.toLp_apply, PiLp.smul_apply, Pi.smul_apply]
    rw [hvA, he, norm_smul, Complex.norm_of_nonneg ht0.le]
  have hsa : ∀ l, IsSelfAdjoint (ScaledSup.toFun ((t : ℂ) • z) l) := fun l ↦ by
    rw [ScaledSup.toFun_smul, Pi.smul_apply, hz]
    refine IsSelfAdjoint.smul (Complex.conj_ofReal t) ?_
    dsimp only
    split_ifs
    · exact (b i₀).2
    · exact (selfAdjoint 𝕄).zero_mem
  have hE : ∀ (y : ι → ZMod (towerSize L (1 + 1) 1)) (ν : ι), ‖euclideanField
      (H *ᵥ fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun ((t : ℂ) • z) ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
      t * E₁ * (layerScale L 1 Ω y ^ 3)⁻¹ := fun y ν ↦ by
    rw [hnA, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hEpt y ν) ht0.le
  have hposA : 0 < ‖euclideanField (H *ᵥ fun r : ((ι → ZMod (towerSize L (1 + 1) 1)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun ((t : ℂ) • z) ⟨r.1.1, r.1.2⟩) r.2) (0, ν₀)‖ := by
    rw [hnA]; exact mul_pos ht0 hpos
  -- the conditions on `α₀` and `α₂`
  have h₂ : (L : ℝ) ^ 2 * ‖(t : ℂ) • z‖ ≤ α₂ := by
    rw [hA, hα₂def, hG]
    linarith [mul_nonneg ht0.le hR0, ht0]
  have h₂' : (L : ℝ) ^ 3 * ((∑ a, ‖(b a : 𝕄)‖) * (t * E₁)) + (L : ℝ) ^ 2 *
      (‖ContinuousLinearMap.id ℂ 𝕄‖ * ((Fintype.card ι - 1) *
        (10 * α * (L * ‖(t : ℂ) • z‖)))) ≤ α₂ := by
    rw [hA, hα₂def, hG]
    linarith [mul_nonneg ht0.le hLz, ht0]
  have hα₀ : α₀ ≤ 1 / 2 := by linarith
  have h₁ : 4 * α₀ + 12 * α₂ ≤ 1 := by linarith
  have h₃ : ‖ContinuousLinearMap.id ℂ 𝕄‖ * Fintype.card ι *
      (29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀) ≤ 1 := by
    have q1 : α₂ ^ 2 ≤ α₂ := pow_le_of_le_one hα₂0.le (by linarith) two_ne_zero
    have q2 : 0 ≤ 29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀ :=
      add_nonneg (add_nonneg (by positivity) (by linarith)) (by linarith)
    have q3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hid hd0) q2
    have q4 := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 29 * Fintype.card ι)
    linarith [q3, q4, h200, hdα₀, hα₀0]
  subst hH
  have key := twistField_mem_domainRegularSet_of_norm_half_curl_le b hτ hb hΩ hϱ subset_rfl hα.le
    hα1 hW
    (ContinuousLinearMap.id ℂ 𝕄) (fun _ _ ↦ rfl) _ _
    (fun l ↦ layerScale_le_pow_linkLayer hL0 1 Ω l)
    (fun d ↦ pow_le_pow_left₀ (layerScale_pos (k := 1) (Ω := Ω) hL0 d.1.site).le
      (layerScale_le_pow_linkLayer hL0 1 Ω d.1) 2)
    ((t : ℂ) • z) (fun _ ↦ rfl) hE (fun l ↦ realPart (ScaledSup.toFun ((t : ℂ) • z) l))
    (fun l ↦ (hsa l).coe_realPart) hα₀def.ge h₂ h₂' hα₂0 hα₀ h₁ h₃
  exact ⟨1, ϱ, Ω, W, α, (t : ℂ) • z, t * E₁, α₀, α₂, hΩ, hϱ, hα, hα1, hW, hcurv, hsa, hE, hposA,
    hα₀def.ge, h₂, h₂', hα₂0, hα₀, h₁, h₃, key⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.ofSelfAdjoint_repr_ite_eq_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.ofSelfAdjoint_repr_ite_eq_single

/-- info:
'LatticeGauge.Multiscale.twistField_mem_domainRegularSet_of_norm_half_curl_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.twistField_mem_domainRegularSet_of_norm_half_curl_le_curved_witness
