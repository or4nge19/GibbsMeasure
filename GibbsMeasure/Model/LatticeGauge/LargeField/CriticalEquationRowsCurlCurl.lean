/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsStencil
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsGreenNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBoundFunctional
public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurlColour

/-!
# The projected curl-curl at the scales of the domains

T. Bałaban, CMP 99 (1985), 75, (1.140), third bound: on the links meeting `Ω_j` the projected
linearised current `π ∑ h(Y)` of a self-adjoint field `Y` is at most `α₂ L^{-3j}`, from the
bound `ℓ⁻³` on `½ Cᴴ C` of the coordinates of `Y` (the form of CMP 102 (1985), 277, (19)).

* `norm_proj_covariantCurlCurl_one_le_of_meets`: the hypothesis `hc` of
  `twistField_mem_domainRegularSet` at unit spacing.
-/

@[expose] public section

open Finset _root_.Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The third bound of (1.140)**: with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `π` commuting with `Ad` and
fixing `Y`, `‖Y‖ ≤ r L^{-j}` where `L^j ≤ L ℓ` and `‖(½ Cᴴ C v(Y))(l)‖ ≤ E ℓ(l)⁻³`, on a link
meeting `Ω_j` the projected linearised current at unit spacing is at most
`(L³ (∑_a ‖b_a‖) E + L² ‖π‖ (d - 1) 10 α r) L^{-3j}`. -/
theorem norm_proj_covariantCurlCurl_one_le_of_meets {A κ : Type*} [CStarAlgebra A] [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {L N K Mc : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ) {j : ℕ} (hjK : j ≤ K)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l.Meets (Pi.single · 1) (Ω j : Set (ι → ZMod (towerSize L N K))))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2)
    (proj : A →L[ℂ] A) (hproj : ∀ (v : unitary A) (a : A),
      proj ((v : A) * a * star (v : A)) = v * proj a * star (v : A))
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (hπ : ∀ l', proj (Y l' : A) = Y l') {r : ℝ}
    (hY : ∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (L : ℝ) ^ j ≤ L * layerScale L K Ω l'.site → ‖(Y l' : A)‖ ≤ r * ((L : ℝ) ^ j)⁻¹)
    {E : ℝ} (hE : ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
        fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Y ⟨q.1.1, q.1.2⟩ : A) q.2) (l.site, l.dir)‖ ≤
      E * (layerScale L K Ω l.site ^ 3)⁻¹) :
    ‖proj (covariantCurlCurl (Pi.single · 1) 1 W Y l)‖ ≤
      ((L : ℝ) ^ 3 * ((∑ a, ‖(b a : A)‖) * E) +
        (L : ℝ) ^ 2 * (‖proj‖ * ((Fintype.card ι - 1) * (10 * α * r)))) *
        ((L : ℝ) ^ j * 1)⁻¹ ^ 3 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have hs := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
  have hΞ := fun ν ↦ pow_le_mul_layerScale_stencil_of_meets hΩ hϱ hjK hl ν
  have hε : (0 : ℝ) ≤ (L : ℝ) ^ 2 * α * ((L : ℝ) ^ j)⁻¹ ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hα) (sq_nonneg _)
  -- the staple transports, from the plaquettes at `x` and `x - e ν`
  have hS : ∀ (ν : ι) (b' : Bool), ‖((pathHolonomy (Pi.single · 1) W l.site
      (stapleWord l.dir ν b') : unitary A) : A) - 1‖ ≤
        (L : ℝ) ^ 2 * α * ((L : ℝ) ^ j)⁻¹ ^ 2 :=
    fun ν b' ↦ norm_pathHolonomy_stapleWord_sub_one_le (Pi.single · 1) W l.site l.dir ν hε
      (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_pow_le_mul_layerScale W hα hW (by
        rcases hp with h | h
        · rw [h]
          exact (hΞ ν).1
        · rw [h]
          exact (hΞ ν).2.2.2.1)) b'
  -- the error of (J10) and the curl-curl
  have herr := norm_proj_covariantCurlCurl_sub_curlAdjointCurl_le (Pi.single · 1) W proj hproj 1
    Y l (Ξ := {y | (L : ℝ) ^ j ≤ L * layerScale L K Ω y}) hΞ (fun l' _ ↦ hπ l')
    (r := r * ((L : ℝ) ^ j)⁻¹) (fun l' hl' ↦ hY l' hl') hS
  have hmain : ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l' ↦ (Y l' : A)) l‖ ≤
      (∑ a, ‖(b a : A)‖) * (E * (layerScale L K Ω l.site ^ 3)⁻¹) := by
    rw [← sum_smul_half_curl_adjointColour_mulVec_eq_curlAdjointCurl b hτ hb]
    exact (norm_sum_smul_ofSelfAdjoint_le b _ (l.site, l.dir)).trans
      (mul_le_mul_of_nonneg_left hE (sum_nonneg fun a _ ↦ norm_nonneg _))
  -- the scale of a link meeting `Ω_j`
  have hl' : l.site ∈ Ω j ∨ l.target (Pi.single · 1) ∈ Ω j := hl
  have hscale := inv_layerScale_pow_three_le_of_endpoint hΩ (by linarith) hjK hl'
  have hE0 : 0 ≤ E := (mul_nonneg_iff_of_pos_right (inv_pos.2 (pow_pos hs 3))).1
    ((norm_nonneg _).trans hE)
  have k1 : (∑ a, ‖(b a : A)‖) * (E * (layerScale L K Ω l.site ^ 3)⁻¹) ≤
      (∑ a, ‖(b a : A)‖) * (E * ((L : ℝ) ^ 3 * (((L : ℝ) ^ j) ^ 3)⁻¹)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hE0)
      (sum_nonneg fun a _ ↦ norm_nonneg _)
  have htri := norm_sub_norm_le (proj (covariantCurlCurl (Pi.single · 1) 1 W Y l))
    (curlAdjointCurl (Pi.single · 1) W 1 (fun l' ↦ (Y l' : A)) l)
  calc ‖proj (covariantCurlCurl (Pi.single · 1) 1 W Y l)‖
      ≤ ‖proj (covariantCurlCurl (Pi.single · 1) 1 W Y l) -
          curlAdjointCurl (Pi.single · 1) W 1 (fun l' ↦ (Y l' : A)) l‖ +
        ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l' ↦ (Y l' : A)) l‖ := by linarith [htri]
    _ ≤ _ + _ := add_le_add herr (hmain.trans k1)
    _ = _ := by
      rw [one_pow, abs_one]
      generalize (L : ℝ) ^ j = Q
      ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_proj_covariantCurlCurl_one_le_of_meets'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_proj_covariantCurlCurl_one_le_of_meets
