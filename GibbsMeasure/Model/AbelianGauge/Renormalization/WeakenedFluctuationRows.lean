/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSharpRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DiracPrimitiveContour
public import GibbsMeasure.Model.ChamberDirac.WeakenedCovarianceGauge

/-!
# The rows of the fluctuation field `W_k^#`

NLM1 §5.2–5.3: the second localization substitutes `ψ^# ↦ ψ^# + W_k^#(s'', B) W` with
`W_k^#(s'', B) = H_k^#(s'', B) Γ̃_k(s'', B)`, `Γ̃_k (W, W̄) = (Γ_k W, W̄)`. Its unbarred rows are
the transposed evaluation matrix of `H(s'') Γ(s'')` (`H` the weakened mean field, `Γ` the
weakened coarse covariance `weakenedCovariance`); its barred rows are those of `H̄^#` (bounded by
`sum_norm_evalMatrix_weakenedMeanField_le`).

* `sum_norm_evalMatrix_weakenedMeanField_mul_weakenedCovariance_le` (eq:rgnl-W-bound): at
  constants with `WeakenedHolderGaugeBounds` and `WeakenedCovarianceGaugeBounds`
  (`exists_weakenedFamiliesC_covariance_spec_of_gauge`), a link field `B` within `θ₁` of the
  reference and `|s''_□| ≤ r`, the rows of `Γ(s'')` are at most `C_Γ c_γ` (`|Γ_k|_{1,∞} ≤ C_w c_γ`,
  kernel summation `Matrix.sum_norm_apply_le_mul_of_blockMajorant_le`, `c_γ` bounding the rows of
  `e^{-ϑ d_Y}`) and the rows of `W^# = H^# Γ` are at most `4 C_w C_Γ c_γ`
  (submultiplicativity with `|H_k^#|_{1,∞} ≤ 4 C_w`). With `w_W ≤ 7` and `C_Γ ≤ C_w` this is
  NLM1's `w_W |H_k^# Γ̃_k|_{1,∞} ≤ C_W = 28 C_w² c_γ`. At the source's coarse phases `U_B` the
  rows gain the frame factors `ρ_c²` (`Γ = R⁻¹ Γ̂ R`) and `ρ_c` (`H Γ = Ĥ Γ̂ R`);
  `Matrix.sum_norm_diagonal_mul_mul_diagonal_apply_le` scales the rows of a diagonal conjugation.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.2 (`W_k^#`, `Γ̃_k`) and §5.3
  (eq:rgnl-W-bound).
* FBM1: *Chamber fermion locality and local integration*, Proposition 4.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Metric LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
  ChamberDirac AffineSignedPerm
open scoped Kronecker NNReal

/-- **A diagonal conjugation scales the rows**:
`∑_j |(diag(u) G diag(v))_{ij}| ≤ ρ_u ρ_v ∑_j |G_{ij}|` when `|u| ≤ ρ_u` and `|v| ≤ ρ_v` (the rows
of `Γ = R⁻¹ Γ̂ R` in the source frame). -/
theorem Matrix.sum_norm_diagonal_mul_mul_diagonal_apply_le {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [SeminormedRing R] (u : m → R) (G : Matrix m n R)
    (v : n → R) {ρu ρv : ℝ} (hu : ∀ i, ‖u i‖ ≤ ρu) (hv : ∀ j, ‖v j‖ ≤ ρv) (hρu : 0 ≤ ρu)
    (i : m) : ∑ j, ‖(diagonal u * G * diagonal v) i j‖ ≤ ρu * ρv * ∑ j, ‖G i j‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc ‖u i * G i j * v j‖ ≤ ‖u i‖ * ‖G i j‖ * ‖v j‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ρu * ‖G i j‖ * ρv := mul_le_mul (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _)) (hv j)
        (norm_nonneg _) (mul_nonneg hρu (norm_nonneg _))
    _ = ρu * ρv * ‖G i j‖ := by ring

namespace AbelianGauge.Extraction

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **NLM1 eq:rgnl-W-bound** (three dimensions, §5.3): at constants `(ϑ, C, C_V, C_C)` with
`WeakenedHolderGaugeBounds` and `WeakenedCovarianceGaugeBounds`, under the data and smallness
conditions of `sum_norm_evalMatrix_weakenedMeanField_le`, for a link field `B` within `θ₁` of `A₀`,
`|s''_□| ≤ r` and `c_γ` bounding the rows of `e^{-ϑ d_Y}`, the rows of the weakened covariance
`Γ(s'')` are at most `C_Γ c_γ`,
`C_Γ = 2 e^{ϑ R} / b' + 4 |a| e^{2 |q| Λ θ₁} 2⁶ r^{K_c} C ℓ₁ e^{ϑ D / ℓ₁} e^{2 ϑ R}`, and the rows
of `W^#(s'', B) = H^#(s'', B) Γ(s'')` (the transposed evaluation matrix of `H(s'') Γ(s'')`; ordinary
legs and Hölder pairs) are at most `4 C_w C_Γ c_γ`,
`C_w = |a b'| e^{|q| Λ θ₁} r^{K_c} (2⁶ + 32 (2 + 4 |q| ℓ₁ (θ₀ + θ₁) + π)) C ℓ₁`, at the source's
fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` (`τ = τ_f + τ_c ∘ β₁` the transported map with
the conditions above, `τ_c` real of length `Λ_c`) up to the frame factors: `Γ = R⁻¹ Γ̂ R` has rows
at most `ρ_c² C_Γ c_γ` and `H Γ = Ĥ Γ̂ R` rows at most `ρ_c 4 C_w C_Γ c_γ`, `ρ_c = e^{|q| Λ_c θ₁}`
(`weakenedCovariance_coarsePhase`, `weakenedMeanField_mul_weakenedCovariance_coarsePhase`). At
`τ_c = 0`, `Λ_c = 0` the families are at coarse phases `1`. -/
theorem sum_norm_evalMatrix_weakenedMeanField_mul_weakenedCovariance_le {B B₁ Bc : Type*}
    [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] {L : ℕ} [NeZero L]
    {b κ α ϑ C CV CC : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B B₁ Bc L b κ ϑ C CV CC) :
      ∀ (N : ℕ) [NeZero N] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
          blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
            SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
        ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
        (ctr : (Fin 3 → ZMod N) → Fin 3 → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) j (ε : ℝ), (∀ c, ‖A c‖ ≤ ε) →
        ‖τc A j‖ ≤ Λc * ε) →
      ∀ (A₀ : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ)
        (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e₀ : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) → |a * b'| ≤ e₀ →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
          (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ 5 * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
          4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 →
      3 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1 → |q| * (3 * sc * θ₁) ≤ 1 →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ cγ : ℝ, (∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) →
      ∀ Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ,
      (∀ c, ‖Bl (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁) →
      ∀ s'' : κ' → ℂ, (∀ i, ‖s'' i‖ ≤ r) →
      (∀ y, ∑ y', ‖weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q τc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b' c'
              (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q τf fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s'' y y'‖ ≤
          Real.exp (|q| * (Λc * θ₁)) ^ 2 *
          ((2 / b' * Real.exp (ϑ * R) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
            Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁))) *
            Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) * cγ)) ∧
      ∀ i, ∑ j, ‖(evalMatrix
            (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q τc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
              (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q τf fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s'' *
              weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q τc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b' c'
              (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q τf fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s'')
            (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
              (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)))ᵀ i j‖ ≤
          Real.exp (|q| * (Λc * θ₁)) * (4 * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
            ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
            ((2 / b' * Real.exp (ϑ * R) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
            Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁))) *
            Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) * cγ)) := by
  intro N _ p hp ℓ₁ _ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy
    hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ
      hctr
    hτd hτr hτb τf τc Λc hfr hτcr hτcb A₀ ν θ₀ θ₁ hθ₀ hA₀ h2 e₀ hey hei h1 hvG hrq hqs hql dY D hd
    htri R hπ cγ hcγ Bl hBA s'' hs''
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hlast : (Fin.last (2 + 1) : Fin (2 + 1 + 1)) = Fin.last 3 := rfl
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  -- `|Γ_k|_{1,∞} ≤ C_Γ c_γ`: the majorant of `Γ(s'')` summed over the second index
  have hG := (hcov N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
    hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb
      A₀ ν θ₀
    θ₁ hθ₀ hA₀β h1 h2 e₀ hey hei (le_of_eq_of_le (by rw [hlast]; norm_num) hvG)
    (le_of_eq_of_le (by rw [hlast]; norm_num) hrq) dY D hd htri R hπ).1 _ hBA s'' hs''
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  set KG := 2 / b' * Real.exp (ϑ * R) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
    Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁))) *
    Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R)) with hKGdef
  have hKG : 0 ≤ KG := by positivity
  have hrowsG := fun y ↦ Matrix.sum_norm_apply_le_mul_of_blockMajorant_le hKG hG hcγ y
  have hcγ0 : 0 ≤ KG * cγ :=
    mul_nonneg hKG ((sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hcγ (β₁ 0)))
  -- the source families in the moving frame `R = diag(U_B)` (rs104 (20)) and the frame factor
  have hφ : ∀ B : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
      (fun v ↦ expPhaseC q τf B v * expPhaseC q τc B (β₁ v.1)) = expPhaseC q τ B := fun B ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  have hρ : ∀ e : B₁, ‖(expPhaseC q τc (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) e : ℂ)‖ ≤
        Real.exp (|q| * (Λc * θ₁)) ∧
      ‖(((expPhaseC q τc (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) e)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (|q| * (Λc * θ₁)) := fun e ↦
    norm_expPhaseC_le_and_norm_inv_le q τc (A₀ := A₀) (hτcr A₀)
      (fun j ↦ by rw [← Pi.sub_apply, ← map_sub]; exact hτcb _ j θ₁ hBA) e
  have hρ0 : 0 ≤ Real.exp (|q| * (Λc * θ₁)) := (Real.exp_pos _).le
  refine ⟨fun y ↦ ?_, fun i ↦ ?_⟩
  · rw [weakenedCovariance_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ X' π _ a b' c' _ _ hp s'',
      hφ (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))]
    refine le_trans (Matrix.sum_norm_diagonal_mul_mul_diagonal_apply_le (R := ℂ)
      (fun e : B₁ × s ↦ (((expPhaseC q τc (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        e.1)⁻¹ : ℂˣ) : ℂ)) _
      (fun e : B₁ × s ↦ (expPhaseC q τc (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) e.1 : ℂ))
      (fun e ↦ (hρ e.1).2) (fun e ↦ (hρ e.1).1) hρ0 y) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hrowsG y) (mul_nonneg hρ0 hρ0)
  rw [weakenedMeanField_mul_weakenedCovariance_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ X' π _ a b' c' _
    _ hp s'' s'', hφ (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))]
  refine le_trans (sum_norm_transpose_evalMatrix_mul_diagonal_le _ _
    (d := fun e : B₁ × s ↦
      (expPhaseC q τc (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) e.1 : ℂ))
    (fun e ↦ (hρ e.1).1) i) (mul_le_mul_of_nonneg_left ?_ hρ0)
  rw [← transpose_evalMatrix_mul]
  refine (Matrix.sum_norm_mul_apply_le_of_row_sum_le _ _ hrowsG i).trans ?_
  -- the transported rows `|Ĥ^#|_{1,∞} ≤ 4 C_w`: the source-frame rows at `τ_f = τ`, `τ_c = 0`
  have hH := (sum_norm_evalMatrix_weakenedMeanField_le γ w ρ hα0 hα1 hC hbd N p hp ℓ₁ β hβt β₁
    hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
    κ' X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τ 0 0 (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) A₀ ν θ₀ θ₁ hθ₀ hA₀ h2 e₀ hey hei h1 hvG hrq hqs hql
    Bl hBA s'' hs'').1 i
  have h1c : ∀ B' : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
      expPhaseC q (0 : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ)) B' =
        1 := fun B' ↦ by
    funext v
    ext
    simp [coe_expPhaseC]
  have h0e : Real.exp (|q| * (0 * θ₁)) = 1 := by simp
  simp only [h1c, h0e, one_mul] at hH
  exact mul_le_mul_of_nonneg_right hH hcγ0

end AbelianGauge.Extraction
