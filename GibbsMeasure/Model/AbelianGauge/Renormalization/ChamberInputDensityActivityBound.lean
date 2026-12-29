/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensitySplit
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberPairQuotientConstantMode
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderStep

/-!
# The subtracted activity sum of the reading, bounded by the activity norm

QED3_supplement.tex 4c4750b, Proposition 6.3, proof, Step 3 (l.5020–5040): with `δ f = 0` the
inserted Hölder fields vanish, the inserted fields have modulus `Z_k^{1/2} ℓ_k^{-3/2}`, and the
weighted coefficient norm, the activity norm and the polymer count (A.3) over the whole torus
bound the subtracted sum `Z_k κ_k` of Step 2 by `Z_k ℓ_k^{-3} e_k^{1/2} ‖E‖ K_pol (ℓ_k/M)³`.
This file owns:

* `AbelianGauge.Extraction.sq_mul_norm_sum_bilinearCoeff_vecMul_evalMatrix_le`: the components of
  degree `(1, 1)` of a family with activity norm at most `B` (ordinary legs weighted by `a`), at
  evaluated vectors whose Hölder fields vanish and whose fields are bounded by `r`, summed over
  the connected polymers of `(ℤ/K')³`, are bounded by `a⁻² r² B K₀ K'³`;
* `AbelianGauge.norm_quadraticReading_chamberInputDensity_pi_sub_le_activityNorm`: the reading of
  the level-`k` input density at the constant antiperiodic field and the normalised constant mode
  is within `Z_k q^{1/2} B K₀ M⁻³` of `d_k + Z_k m'`, for every activity of norm at most `B` at the
  weights `(q^{-1/4}, h₂)`.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3, proof, Steps 2–3 (l.4985–5040).
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge.Extraction

open Polymer SimpleGraph

/-- **The subtracted activity sum at evaluated vectors** (QED3_supplement.tex 4c4750b
l.5020–5040: the weighted coefficient norm, the activity norm and (A.3) over the whole torus): for
a family `𝓔` of activity norm at most `B` at the leg weights `(a, h₂)` (`a, h₂ ≥ 0`), rate
`κ ≥ κ₀` and domain `dom ∋ ζ`, and evaluated vectors `Ψ (H, δ H)`, `Ψ' (H', δ' H')` whose Hölder
fields `δ (H Ψ)`, `δ' (H' Ψ')` vanish and whose fields `H Ψ`, `H' Ψ'` have entries of modulus at
most `r ≥ 0`, `a² |∑_{Y connected} ⟨(Ψ', Ψ), 𝓔(Y; ζ)⟩_{(1,1)}| ≤ r² B K₀ K'³`. -/
theorem sq_mul_norm_sum_bilinearCoeff_vecMul_evalMatrix_le {T sc K' : ℕ} [NeZero T] [NeZero K']
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {V : Type*} [Fintype V]
    (H H' : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) V ℂ)
    (δ δ' : Matrix (HolderPair T sc × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    (Ψ Ψ' : V → ℂ) {r : ℝ} (hr : 0 ≤ r) (hδ : δ *ᵥ (H *ᵥ Ψ) = 0)
    (hδ' : δ' *ᵥ (H' *ᵥ Ψ') = 0) (hH : ∀ x, ‖(H *ᵥ Ψ) x‖ ≤ r) (hH' : ∀ x, ‖(H' *ᵥ Ψ') x‖ ≤ r)
    (𝓔 : Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    {κ B a h₂ : ℝ} (hκ : decay₀ ≤ κ) (hB : 0 ≤ B) (ha : 0 ≤ a) (hh₂ : 0 ≤ h₂)
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm (fun g ↦ activityLegWeight a h₂ (ofLex g).1) κ (size K') dom 𝓔 ≤
      ENNReal.ofReal B)
    {ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)}
    (hζ : ζ ∈ dom) :
    a ^ 2 * ‖∑ Y ∈ connectedPolymers K',
        bilinearCoeff (Ψ' ᵥ* evalMatrix H' δ') (Ψ ᵥ* evalMatrix H δ) (𝓔 Y ζ)‖ ≤
      r ^ 2 * B * (count₀ * (K' : ℝ) ^ 3) := by
  have hv0 : ∀ p, (Ψ ᵥ* evalMatrix H δ) (Sum.inr p) = 0 := fun p ↦ by
    rw [vecMul_evalMatrix_inr, hδ, Pi.zero_apply]
  have hv0' : ∀ p, (Ψ' ᵥ* evalMatrix H' δ') (Sum.inr p) = 0 := fun p ↦ by
    rw [vecMul_evalMatrix_inr, hδ', Pi.zero_apply]
  have hvr : ∀ i, ‖(Ψ ᵥ* evalMatrix H δ) i‖ ≤ r := by
    rintro (x | p)
    · rw [vecMul_evalMatrix_inl]
      exact hH x
    · rw [hv0 p, norm_zero]
      exact hr
  have hvr' : ∀ i, ‖(Ψ' ᵥ* evalMatrix H' δ') i‖ ≤ r := by
    rintro (x | p)
    · rw [vecMul_evalMatrix_inl]
      exact hH' x
    · rw [hv0' p, norm_zero]
      exact hr
  have hw : 0 ≤ fun g : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight a h₂ (ofLex g).1 := fun g ↦ activityLegWeight_nonneg ha hh₂ _
  have hw' : ∀ i, (Ψ' ᵥ* evalMatrix H' δ') i ≠ 0 →
      a ≤ activityLegWeight a h₂ (ofLex (toLex (i, (1 : Fin 2)))).1 := by
    rintro (x | p) hi
    · exact le_rfl
    · exact absurd (hv0' p) hi
  have hw₀ : ∀ i, (Ψ ᵥ* evalMatrix H δ) i ≠ 0 →
      a ≤ activityLegWeight a h₂ (ofLex (toLex (i, (0 : Fin 2)))).1 := by
    rintro (x | p) hi
    · exact le_rfl
    · exact absurd (hv0 p) hi
  have hPol : ∀ X ∈ connectedPolymers K', X ⊆ Finset.univ ∧ X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod K')).induce (X : Set (Fin 3 → ZMod K'))).Connected := by
    intro X hX
    obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hX).nonempty
    exact ⟨Finset.subset_univ X, ⟨x, hx⟩, mem_connectedPolymers.1 hX⟩
  have hrr : 0 ≤ r * r := mul_nonneg hr hr
  calc a ^ 2 * ‖∑ Y ∈ connectedPolymers K',
        bilinearCoeff (Ψ' ᵥ* evalMatrix H' δ') (Ψ ᵥ* evalMatrix H δ) (𝓔 Y ζ)‖
      ≤ a ^ 2 * ∑ Y ∈ connectedPolymers K',
        ‖bilinearCoeff (Ψ' ᵥ* evalMatrix H' δ') (Ψ ᵥ* evalMatrix H δ) (𝓔 Y ζ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg a)
    _ = ∑ Y ∈ connectedPolymers K', a ^ 2 *
        ‖bilinearCoeff (Ψ' ᵥ* evalMatrix H' δ') (Ψ ᵥ* evalMatrix H δ) (𝓔 Y ζ)‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ Y ∈ connectedPolymers K', r * r * (B * Real.exp (-κ * size K' Y)) :=
        Finset.sum_le_sum fun Y _ ↦
          (sq_mul_norm_bilinearCoeff_le_of_le_weight _ _ hw hr hr ha hvr' hvr hw' hw₀ _).trans
            (mul_le_mul_of_nonneg_left ((activityNorm_le_iff hB).1 hE Y ζ hζ) hrr)
    _ = r * r * B * ∑ Y ∈ connectedPolymers K', Real.exp (-κ * size K' Y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Y _ ↦ by ring
    _ ≤ r * r * B * (count₀ * (Finset.univ : Finset (Fin 3 → ZMod K')).card) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_mul_size_le_mul_card _ _ hPol hκ)
          (mul_nonneg hrr hB)
    _ = r ^ 2 * B * (count₀ * (K' : ℝ) ^ 3) := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        push_cast
        ring

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction Polymer

section ChamberPi

variable (L : ℕ) [NeZero L]

/-- **Step 3 of Proposition 6.3 at the input density: the subtracted activity sum is at most
`Z_k e^{1/2} ‖E‖ K_pol M⁻³`** (QED3_supplement.tex 4c4750b l.5020–5040, at a charge `q` in the
place of `e_k`, with `|f|² = N⁻³` and the torus the union of `K'³ = (N/M)³` cubes): for `ρ ≥ 0`,
`L > 1`, `k ≥ 1`, sides `N = M K'`, the fine side `T = L^k N`, a cutoff `s_c` with `2 s_c < T`, a
charge `q > 0`, a positive mass `m`, every mass `m'`, vacuum `ε^v`, external term and activity `𝓔`
whose activity norm at the leg weights `(q^{-1/4}, h₂)`, rate `κ ≥ κ₀` and over a domain containing
`(H_k^ph Ω_k, 0)` is at most `B`, and a unit spinor `u`: the reading of the input density at the
block field `π / (q N)`, the character `π / q`, the polymers `connectedPolymers K'` and the
normalised constant mode `Ψ_u` is within `Z_k q^{1/2} B K₀ M⁻³` of `d_k + Z_k m'`,
`d_k = (b_k⁻¹ + μ⁻¹)⁻¹`, `Z_k = (b_k / (μ + b_k))²`, `μ = L^k m`. The Hölder fields of the inserted
modes vanish (`chamberPairQuotient_mulVec_constMode_eq_zero`, l.5010), so only the ordinary legs,
of weight `q^{-1/4}`, enter. -/
theorem norm_quadraticReading_chamberInputDensity_pi_sub_le_activityNorm {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N M K' : ℕ) [NeZero N] [NeZero K'] (hNK : M * K' = N)
    {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (sc : ℕ) (hsc : 2 * sc < T)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] (cube : ChamberSite T → Fin 3 → ZMod K')
    {q : ℝ} (hq : 0 < q) (α : ℝ) (εv m' : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) {κ B h₂ : ℝ}
    (hκ : decay₀ ≤ κ) (hB : 0 ≤ B) (hh₂ : 0 ≤ h₂)
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) h₂ (ofLex g).1) κ
      (size K') dom 𝓔 ≤ ENNReal.ofReal B)
    (hζ : (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)), 0) ∈ dom) {m : ℝ}
    (hm : 0 < m) (u : Fin 2 ⊕ Fin 2 → ℂ) (hu : ∑ σ, ‖u σ‖ ^ 2 = 1) :
    ‖quadraticReading ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
        (WeightedEven.val _ 1 (chamberInputDensity ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α
          (fun _ ↦ Real.pi / q) εv m' (connectedPolymers K') 𝔓 𝓔 h𝓔
          (fun _ ↦ Real.pi / (q * N)) 0)) -
        ((((blockPenaltyCoeff L k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ : ℝ) +
          (((blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k)) ^ 2 : ℝ) : ℂ) *
            m')‖ ≤
      (blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k)) ^ 2 *
        (q ^ (1 / 2 : ℝ) * B * count₀ * ((M : ℝ) ^ 3)⁻¹) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  have hz0 : 0 ≤ blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) :=
    div_nonneg hb.le (by linarith)
  have hc : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := (Real.rpow_pos_of_pos hN _).le
  have hu1 : ∀ σ, ‖u σ‖ ≤ 1 := fun σ ↦ by
    have h := Finset.single_le_sum (f := fun σ ↦ ‖u σ‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ σ)
    rw [hu] at h
    nlinarith [norm_nonneg (u σ)]
  have hu1' : ∀ σ, ‖star u σ‖ ≤ 1 := fun σ ↦ by
    rw [Pi.star_apply, norm_star]
    exact hu1 σ
  have hph : ∀ θ : ℝ, ‖(((Circle.toUnits (Circle.exp θ))⁻¹ : ℂˣ) : ℂ)‖ = 1 := fun θ ↦ by
    rw [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, norm_inv, Circle.norm_coe,
      inv_one]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hqR : q ≠ 0 := hq.ne'
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hNR : (N : ℝ) ≠ 0 := hN.ne'
  have h0 : chamberPhotonField L k N hT 0 = 0 := by
    funext l
    simp [chamberPhotonField]
  have h1 := chamberPhotonField_add_dirConst L k N hT 0 (fun _ ↦ Real.pi / (q * N))
  rw [zero_add, h0, zero_add] at h1
  have hqLN : ∀ c : ℝ, q * (((L : ℝ) ^ k)⁻¹ * (c / (q * N))) * (T : ℝ) = c := fun c ↦ by
    rw [hT]
    push_cast
    calc q * (((L : ℝ) ^ k)⁻¹ * (c / (q * N))) * ((L : ℝ) ^ k * N) =
        c * (q * q⁻¹) * (((L : ℝ) ^ k)⁻¹ * (L : ℝ) ^ k) * ((N : ℝ)⁻¹ * N) := by
          rw [div_eq_mul_inv, mul_inv]
          ring
      _ = c := by
          rw [mul_inv_cancel₀ hqR, inv_mul_cancel₀ (pow_ne_zero k hLR), inv_mul_cancel₀ hNR]
          ring
  have hχ : ∀ _ : Fin 3, Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 := fun _ ↦ by
    rw [Complex.ofReal_div, mul_assoc, mul_div_cancel₀ _ hq0, mul_comm, Complex.exp_pi_mul_I]
  have hχ' : ∀ ν, Complex.exp (Complex.I * q *
      ((((-1 : ℝ) • fun _ ↦ Real.pi / q : Set.powersetCard (Fin 3) 1 → ℝ)
        (Set.powersetCard.ofSingleton ν) : ℝ) : ℂ)) = -1 := fun ν ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_div]
    rw [mul_neg, mul_assoc, mul_div_cancel₀ _ hq0, Complex.exp_neg, mul_comm,
      Complex.exp_pi_mul_I]
    norm_num
  have hβ : ∀ _ : Fin 3, Complex.exp (Complex.I * q *
      ((((L : ℝ) ^ k)⁻¹ * (Real.pi / (q * N)) : ℝ) : ℂ) * T) = -1 := fun _ ↦ by
    have e : Complex.I * q * ((((L : ℝ) ^ k)⁻¹ * (Real.pi / (q * N)) : ℝ) : ℂ) * T =
        ((q * (((L : ℝ) ^ k)⁻¹ * (Real.pi / (q * N))) * (T : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, hqLN, Complex.exp_pi_mul_I]
  have hβ' : ∀ μ : Fin 3, Complex.exp (Complex.I * q *
      ((((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi : Fin 3 → ℝ) μ / (q * N)) : ℝ) : ℂ) * T) = -1 :=
    fun μ ↦ by
    have e : Complex.I * q *
        ((((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi : Fin 3 → ℝ) μ / (q * N)) : ℝ) : ℂ) * T =
          ((q * (((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi : Fin 3 → ℝ) μ / (q * N))) * (T : ℝ) :
            ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hr : q * (((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi : Fin 3 → ℝ) μ / (q * N))) * (T : ℝ) =
        -Real.pi := hqLN _
    rw [e, hr, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hBf : chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
      chamberSeamField T (fun _ ↦ Real.pi / q) =
        (fun l ↦ ((((fun _ ↦ ((L : ℝ) ^ k)⁻¹ * (Real.pi / (q * N))) : Fin 3 → ℝ) l.dir : ℝ) :
          ℂ)) + chamberSeamField T (fun _ ↦ Real.pi / q) := by
    rw [add_zero, h1]
  have hBf' : -(chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
      chamberSeamField T (fun _ ↦ Real.pi / q)) =
        (fun l ↦ ((((fun μ ↦ ((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi : Fin 3 → ℝ) μ / (q * N))) :
          Fin 3 → ℝ) l.dir : ℝ) : ℂ)) +
          chamberSeamField T ((-1 : ℝ) • fun _ ↦ Real.pi / q) := by
    rw [add_zero, h1, chamberSeamField_smul, neg_add]
    congr 1
    · funext l
      simp only [Pi.neg_apply]
      push_cast
      ring
    · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  have hA0 := chamberPairQuotient_mulVec_constMode_eq_zero L k hsc q α
    (fun _ ↦ ((L : ℝ) ^ k)⁻¹ * (Real.pi / (q * N))) (αχ := fun _ ↦ Real.pi / q) hχ hβ
    ((L ^ k / 2 : ℕ) : ℝ) hBf u
  have hA1 := chamberPairQuotient_mulVec_constMode_eq_zero L k hsc q α
    (fun μ ↦ ((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi : Fin 3 → ℝ) μ / (q * N)))
    (αχ := (-1 : ℝ) • fun _ ↦ Real.pi / q) hχ' hβ' ((L ^ k / 2 : ℕ) : ℝ) hBf' (star u)
  have hH := meanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode L hρ hL hk N hT hq.ne' hm u
  have hHb :=
    barMeanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode L hρ hL hk N hT hq.ne' hm (star u)
  have hsv : star ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u) =
      (N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (-fun _ ↦ Real.pi) (star u) := by
    rw [star_smul, star_trivial, star_towerConstantMode]
  rw [quadraticReading_chamberInputDensity_pi_eq_split L hρ hL hk N hT sc cube hq.ne' α εv m'
    (connectedPolymers K') 𝔓 𝓔 h𝓔 hm u hu, sub_sub_cancel_left, norm_neg]
  have key := sq_mul_norm_sum_bilinearCoeff_vecMul_evalMatrix_le
    (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
      (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
        chamberSeamField T (fun _ ↦ Real.pi / q)))
      (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
        chamberSeamField T (fun _ ↦ Real.pi / q))))
    (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
      (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
        chamberSeamField T (fun _ ↦ Real.pi / q)))
      (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
        chamberSeamField T (fun _ ↦ Real.pi / q))))
    (chamberPairQuotient L k sc q α (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
      chamberSeamField T (fun _ ↦ Real.pi / q)))
    (chamberPairQuotient L k sc q α (-(chamberPhotonField L k N hT
      (fun _ ↦ Real.pi / (q * N)) + 0 + chamberSeamField T (fun _ ↦ Real.pi / q))))
    ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
    (star ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u))
    (mul_nonneg hc hz0)
    (by rw [Matrix.mulVec_smul, hH, Matrix.mulVec_smul, Matrix.mulVec_smul, hA0, smul_zero,
      smul_zero])
    (by rw [hsv, Matrix.mulVec_smul, hHb, Matrix.mulVec_smul, Matrix.mulVec_smul, hA1, smul_zero,
      smul_zero])
    (fun x ↦ by
      rw [Matrix.mulVec_smul, hH, Pi.smul_apply, Pi.smul_apply, mulVec_diagonal, norm_smul,
        norm_smul, norm_mul, hph, Real.norm_of_nonneg hc, Complex.norm_real,
        Real.norm_of_nonneg hz0, one_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hz0 (hu1 x.2)) hc)
    (fun x ↦ by
      rw [hsv, Matrix.mulVec_smul, hHb, Pi.smul_apply, Pi.smul_apply, mulVec_diagonal,
        norm_smul, norm_smul, norm_mul, hph, Real.norm_of_nonneg hc, Complex.norm_real,
        Real.norm_of_nonneg hz0, one_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hz0 (hu1' x.2)) hc)
    𝓔 hκ hB (Real.rpow_nonneg hq.le _) hh₂ hE hζ
  have hqq : ∀ X : ℝ, X = q ^ (1 / 2 : ℝ) * ((q ^ (-1 / 4 : ℝ)) ^ 2 * X) := fun X ↦ by
    rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    norm_num
  have hsq : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((N : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hN.le,
      show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN.le,
      Real.rpow_natCast]
  have hNM : (N : ℝ) = M * K' := by exact_mod_cast hNK.symm
  have hK0 : (K' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K')
  have h2 := mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hq.le (1 / 2 : ℝ))
  rw [← hqq] at h2
  refine h2.trans_eq ?_
  rw [mul_pow, hsq, hNM]
  have hK3 : (((M : ℝ) * K') ^ 3)⁻¹ * (K' : ℝ) ^ 3 = ((M : ℝ) ^ 3)⁻¹ := by
    rw [mul_pow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hK0), mul_one]
  linear_combination (q ^ (1 / 2 : ℝ) *
    (blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k)) ^ 2 * B * count₀) * hK3

end ChamberPi

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.sq_mul_norm_sum_bilinearCoeff_vecMul_evalMatrix_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sq_mul_norm_sum_bilinearCoeff_vecMul_evalMatrix_le

/-- info:
'AbelianGauge.norm_quadraticReading_chamberInputDensity_pi_sub_le_activityNorm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_quadraticReading_chamberInputDensity_pi_sub_le_activityNorm
