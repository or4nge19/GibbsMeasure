/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTerm
public import GibbsMeasure.Model.ChamberDirac.DeterminantSmallFieldGain

/-!
# The determinant input at the chamber determinant term

eq:interacting-determinant-input (QED3.tex 31a47c5 l.17951–17955),
`|E_j^d(X, A)| ≤ C_d M³ e^{-(κ+1) d_M(X)}` for `A ∈ G̃_j`, the `E^d` half of
eq:local-determinant-bound of `prop:local-determinant-expansion` (l.8280–8296), with
`C_d = 16 c_X C_w max{(π/2) b e (1 + 2e), 2 + 58e + b e}`, `c_X = 54` (l.8271–8274), on the
domain `G̃_k` of l.7215–7218 and the torus of l.7207–7209 (`ℓ / (L M)` odd and at least `13`).

WEAKER than the print, said first: at the real characters only (`χ_ν = ±1`; the flow's
antiperiodic character, l.948–949, is one); on the carrier's cornered blocks, cubes and phases
(Divergences DEF-W111-CHAR (a), QED3-CHAR-EVENNESS); the constant is
`C_d = determinantCalibConst C^F C_P^ph γ_w M` (l.8271–8274 at `b = 1`, eq:constants
l.21016–21018) for every `C^F ≥ 32 a' e^{27 κ_w}`, `C_P^ph` and `γ_w ≥ 0` (the print's `C_w` is
one number, its rates reduced from `γ, κ'`, l.8253–8254), with SOME exported constants
`(γ_d, a')` of eq:zero-row-bounds, the threshold `M ≥ M_F(a', C_V, κ_w)` and `κ_w ≥ κ + 2`;
the charge ceiling is chosen AFTER the rate `κ`; only `E^d` is bounded, not `Ẽ`. STRONGER:
closed bounds on `G̃_k` (`IsLocallyGaugeBounded`), and every block scale with `L ∣ M`, `M / L`
odd, `4 L < M` (the print: a power of `L` with `M ≥ L²`).

* `determinantCalibConst_nonneg`: `C_d ≥ 0` for `M ≥ 0`.
* `exists_chargeCeiling_norm_chamberDeterminantTerm_le`: eq:interacting-determinant-input at
  `chamberDeterminantTerm` on `G̃_k`, at every level `k` with one tuple of constants: the
  composition of `exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level` (level
  zero and every depth) with `chamberDeterminantTerm_eq_add_seam`.
* `exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball`: the same on the ball
  `L^k ‖A‖_∞ ≤ e^{-1+ε}` (l.8490–8492, `isLocallyGaugeBounded_of_forall_norm_le`), the form of
  the determinant premise of the probe gain.

The search (2026-11-17, `git grep -n -E` with `(theorem|lemma|def|abbrev|instance|structure|class)
+[^ ]*<fragment>`, tested on the qualified `IsWeightedImage.isUnit`; carrier): the fragments
`norm_chamberDeterminantTerm_le` and `determinantCalibConst_nonneg`: 0 hits.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod SimpleGraph AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge

section DeterminantInput

/-- **The printed determinant constant is nonnegative** for `M ≥ 0` (QED3.tex 31a47c5
l.8271–8274): `C_d = 16 c_X C_w max{…}` with `C_w ≥ 0`. -/
theorem determinantCalibConst_nonneg (CF CPph : ℝ) {γw M : ℝ} (hM : 0 ≤ M) :
    0 ≤ determinantCalibConst CF CPph γw M := by
  rw [determinantCalibConst_eq]
  have h1 : 0 ≤ max CF (max (116 * CPph * M ^ (402 * (1 / 54 : ℝ)))
      (4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ)))) :=
    le_max_of_le_right (le_max_of_le_right
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.rpow_nonneg hM _)))
  have h2 : 0 ≤ max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + Real.exp 1) :=
    le_max_of_le_right (by positivity)
  exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h1)) h2

/-- Label RV133-a. eq:interacting-determinant-input AT THE CARRIER'S TERM, THE E^d HALF. QED3.tex
31a47c5 l.17953–17955, the E^d half of eq:local-determinant-bound (l.8284–8287): ‖E_k^d(X, A)‖ ≤ C_d
M³ e^{−(κ+1) d_M(X)} for A in G̃_k (l.7215–7219; closed bounds; the 11M enlargement written 5M on
each side), at every level k with one tuple of constants. THE MASS m IS THE OPERATOR'S: the
fine-lattice mass of D_B + μ (l.10265, l.10271, l.10298 'μ > 0'; in the flow μ_j = m̄ a_j, l.13341,
'0 < μ_j = μ_{j+1}/L ≤ 1/L', l.13422), asked here as 0 ≤ m ≤ L^{−k}. It is not the tuned mass m_j of
the interaction (l.10636–10642, l.13528); along the flow it is the one number depthMass L m̄ K at
every level (depthMass_pos, depthMass_le_one_div_pow_of_succ_le). WEAKER than the print: real
characters χ_ν = ±1 only (the print: any unitary character, l.6428–6430; the antiperiodic character
of the flow is real); the carrier's cornered cubes; only E^d, not Ẽ (l.8285). NOT IDENTIFIED: C_d =
determinantCalibConst C^F C_P^ph γ_w M with C^F ≥ 32a′e^{27κ_w}, κ_w ≥ κ + 2, M ≥ M_F(a′, C_V, κ_w),
for SOME (γ_d, a′); that these are the print's C_w and admissible M is not stated. BINDER ORDER: ρ,
L, ε, α_h; ∃ γ_d, a′; ∀ κ, κ_w; ∃ ē₀; ∀ C^F, C_P^ph, γ_w; ∀ M, K′; ∀ k, m, e, A, the character, X.
The ceiling comes after the rate, which is the print's order (κ at l.20877–20880, ē₀ at
l.21146–21148). GENERALISATION: every M with L ∣ M, M/L odd, 4L < M; m = 0 is allowed.

**eq:interacting-determinant-input at the chamber determinant term, at every level with one
tuple of constants** (QED3.tex 31a47c5 l.17951–17955, the `E^d` half of eq:local-determinant-bound
l.8285–8287, constant l.8271–8274, domain l.7215–7218, torus l.7207–7209). WEAKER than the print,
said first: real characters only; the carrier's cornered convention (Divergences DEF-W111-CHAR
(a), QED3-CHAR-EVENNESS); `C_d = determinantCalibConst C^F C_P^ph γ_w M` for every
`C^F ≥ 32 a' e^{27 κ_w}`, `C_P^ph` and `γ_w ≥ 0`, at SOME exported `(γ_d, a')` of
eq:zero-row-bounds (`IsZeroRowConstant` at every translate), with `κ_w ≥ κ + 2` and
`M ≥ M_F(a', C_V, κ_w)` (`fermionThreshold`, l.20907–20910, `C_V = 2e(42 + 6b)` at `b = 1`);
the charge ceiling `ē₀` is chosen after `κ` and `κ_w`. STRONGER: the closed domain
`IsLocallyGaugeBounded (L^k) (L M K') M (5M) (e^{-1+ε})` and every `M` with `L ∣ M`, `M / L` odd,
`4 L < M`. At FBM1's data (`0 < ρ ≤ 1`, odd `L > 1`, `ε > 0`, Hölder exponent `0 < α_h < 1`),
for every odd `K' ≥ 13` (`ℓ_k = L M K'`), every level `k`, mass `0 ≤ m ≤ L^{-k}`, charge
`0 < e ≤ ē₀`, connection `A ∈ G̃_k`, real character and wall-connected polymer `X`:
`‖E_k^d(X, A)‖ ≤ C_d M³ e^{-(κ+1) d_M(X)}`. Proof: `chamberDeterminantTerm_eq_add_seam` and the
bound of the total-connection symmetrisation in
`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level` at level zero
(`sc = M`) and at depth `k` (`sc = L^k M`). -/
theorem exists_chargeCeiling_norm_chamberDeterminantTerm_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * κw) ≤ CF →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' κw ≤ (M : ℝ) →
      Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (e ^ (-1 + ε)) A →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      ‖chamberDeterminantTerm ρ L M K' k m e αχ X A‖ ≤
        determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * Polymer.size (L * K') X)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, γd, _, a', _, hγd, ha', hZ, H⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level ρ hρ hρ1 L hL hL1 hε
      hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hZ, fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ κw hκw
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he
    he₀ A hA αχ hχ X hX ↦ ?_⟩
  obtain ⟨H₀, H₁⟩ := H CF CPph γw hγw hCF
  have hL1' : 1 ≤ L := hL1.le
  have hM1 : 1 ≤ M := by omega
  have h3 := three_mul_add_le_mul_mul_of_thirteen_le hL1' hM1 h13
  have hd : L * M ∣ L * (M * K') := mul_dvd_mul_left L (dvd_mul_right M K')
  have hq : L * (M * K') / (L * M) = K' := by
    rw [← mul_assoc, Nat.mul_div_cancel_left K' (Nat.mul_pos (by omega) (by omega))]
  rw [chamberDeterminantTerm_eq_add_seam hχ, determinantCalibConst_eq]
  cases k with
  | zero =>
    have h := H₀ (M * K') m hm0 (by simpa using hm1) M (L * K') (by ring) hLM hoddM
      (by simpa using h3) h4 hthr hd (by rw [hq]; exact hoddK) (by rw [hq]; exact h13) e he he₀
      (fun b ↦ A (LatticeLink.equivCubicalCell.symm b))
      (by simpa only [Equiv.symm_apply_apply] using hA) αχ
    exact (h.2.2.2.1 X hX).2.1
  | succ k₀ =>
    have hpos : 0 < L ^ (k₀ + 1) := pow_pos (by omega) _
    have hdiv : L ^ (k₀ + 1) * M / L ^ (k₀ + 1) = M := Nat.mul_div_cancel_left M hpos
    have H := H₁ (M * K') (k₀ + 1) (by omega) m hm0 hm1 (L ^ (k₀ + 1) * M) (L * K') (by ring)
    rw [hdiv] at H
    have h := H (by rw [mul_comm L]; exact mul_dvd_mul_left _ hLM)
      (by rw [mul_comm L, Nat.mul_div_mul_left M L hpos]; exact hoddM)
      (by
        rw [show 3 * (L ^ (k₀ + 1) * M) + L * L ^ (k₀ + 1) = L ^ (k₀ + 1) * (3 * M + L) by ring]
        exact Nat.mul_le_mul_left _ h3)
      (by
        rw [show 4 * (L * L ^ (k₀ + 1)) = L ^ (k₀ + 1) * (4 * L) by ring]
        exact (Nat.mul_lt_mul_left hpos).2 h4)
      hthr hd (by rw [hq]; exact hoddK) (by rw [hq]; exact h13) e he he₀
      (fun b ↦ A (LatticeLink.equivCubicalCell.symm b))
      (by simpa only [Equiv.symm_apply_apply] using hA) αχ
    exact (h.2.2.2.2.1 X hX).2.1

/-- Label RV133-a. eq:interacting-determinant-input AT THE CARRIER'S TERM, THE E^d HALF. QED3.tex
31a47c5 l.17953–17955, the E^d half of eq:local-determinant-bound (l.8284–8287): ‖E_k^d(X, A)‖ ≤ C_d
M³ e^{−(κ+1) d_M(X)} for A in G̃_k (l.7215–7219; closed bounds; the 11M enlargement written 5M on
each side), at every level k with one tuple of constants. THE MASS m IS THE OPERATOR'S: the
fine-lattice mass of D_B + μ (l.10265, l.10271, l.10298 'μ > 0'; in the flow μ_j = m̄ a_j, l.13341,
'0 < μ_j = μ_{j+1}/L ≤ 1/L', l.13422), asked here as 0 ≤ m ≤ L^{−k}. It is not the tuned mass m_j of
the interaction (l.10636–10642, l.13528); along the flow it is the one number depthMass L m̄ K at
every level (depthMass_pos, depthMass_le_one_div_pow_of_succ_le). WEAKER than the print: real
characters χ_ν = ±1 only (the print: any unitary character, l.6428–6430; the antiperiodic character
of the flow is real); the carrier's cornered cubes; only E^d, not Ẽ (l.8285). NOT IDENTIFIED: C_d =
determinantCalibConst C^F C_P^ph γ_w M with C^F ≥ 32a′e^{27κ_w}, κ_w ≥ κ + 2, M ≥ M_F(a′, C_V, κ_w),
for SOME (γ_d, a′); that these are the print's C_w and admissible M is not stated. BINDER ORDER: ρ,
L, ε, α_h; ∃ γ_d, a′; ∀ κ, κ_w; ∃ ē₀; ∀ C^F, C_P^ph, γ_w; ∀ M, K′; ∀ k, m, e, A, the character, X.
The ceiling comes after the rate, which is the print's order (κ at l.20877–20880, ē₀ at
l.21146–21148). GENERALISATION: every M with L ∣ M, M/L odd, 4L < M; m = 0 is allowed.

Here on the sup ball L^k|A|_∞ ≤ e^{−1+ε} ⊆ G̃_k.

**eq:interacting-determinant-input on the ball at every level with one tuple of constants**
(QED3.tex 31a47c5 l.17951–17955 on `𝒢_k = {L^k ‖A‖_∞ ≤ e^{-1+ε}} ⊆ G̃_k`, l.8490–8492), the
form of the determinant premise of the probe gain. WEAKER than the print, said first: as
`exists_chargeCeiling_norm_chamberDeterminantTerm_le` (real characters, cornered convention,
`C_d = determinantCalibConst C^F C_P^ph γ_w M` above the carrier's bound), and on the sup ball
in place of `G̃_k`. BINDER ORDER: the rate `κ` before the ceiling `ē₀` is the print's order
(l.20877–20880, l.21146–21148). -/
theorem exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * κw) ≤ CF →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' κw ≤ (M : ℝ) →
      Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ ≤ e ^ (-1 + ε)) →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      ‖chamberDeterminantTerm ρ L M K' k m e αχ X A‖ ≤
        determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * Polymer.size (L * K') X)) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_norm_chamberDeterminantTerm_le hρ hρ1 L hL hL1 hε hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hZ, fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ κw hκw
  exact ⟨ē₀, hē₀, fun CF CPph γw hγw hCF M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he
    he₀ A hA ↦ H CF CPph γw hγw hCF M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ A
      (Extraction.isLocallyGaugeBounded_of_forall_norm_le hA)⟩

end DeterminantInput

end AbelianGauge
