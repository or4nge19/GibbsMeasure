/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelSum

/-!
# The far polymers of the probe gain

S12 of eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18326–18331): "For the remaining polymers
`2 s_X ≥ ℓ_j`, `d ≥ r_* L^i/2 - 3`. The extra exponential in eq:local-determinant-bound then gives
at level `j` the bound `2 exp(6) C_d M³ K_pol p_β L^{3i} e^{-r_* L^i}`."

WEAKER than the print, said first: the chamber statements are REDUCTIONS on
eq:interacting-determinant-input on the ball (the same premise as the local bound; at the chamber
determinant term the extra exponential `e^{-(κ+1) d_M(X)}` is that input, at real characters
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball`)
and, for the sum, on the box containment of the cube count `card_probeCubes_le` (l.17214–17216,
l.17230–17231, l.18252–18258); the
identification of the step's side with the flow's, `L K' = r_* L^i` (`ℓ_j / M`), is a hypothesis
`L K' = r Λ` of the sum, proved on the flow sides by `cast_mul_chamberFlowSide_eq_mul_pow`
(`r = L K'_k`, `Λ = L^{k-j}`).

* `decay₀_add_one_le_of_le_mul`: `κ₀ + 1 ≤ κ` from the printed rate condition
  `L(κ - κ₀ - 1) ≥ κ` (l.17977).
* `exp_neg_mul_le_exp_six_mul_exp_neg_mul`: `e^{-(κ+1)d} ≤ e⁶ e^{-κ₀ d} e^{-R}` for `κ ≥ κ₀ + 1`
  and `R ≤ 2d + 6`.
* `norm_externalDeterminant_chamberDeterminantTerm_le_of_far`: at one far polymer
  (`ℓ_k ≤ 2 s_X`), `|E^det_k(X, A)| ≤ 2 e⁶ C_d M³ e^{-κ₀ d_M(X)} e^{-L K'}` (REDUCTION).
* `sum_norm_externalDeterminant_chamberDeterminantTerm_far_le`: S12 at level `k`, the far polymers
  meeting the probe cubes `𝒬_j` give at most `2 e⁶ C_d M³ K_pol p_β Λ³ e^{-r Λ}` (REDUCTION).
* `cast_mul_chamberFlowSide_eq_mul_pow`: on the flow sides `L K'_j = L K'_k L^{k-j}`
  (`ℓ_j = L^i ℓ_*`, l.13420).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section Far

/-- **`κ₀ + 1 ≤ κ` from the rate condition** `L(κ - κ₀ - 1) ≥ κ` (QED3.tex 31a47c5 l.17977) at
`L ≥ 1`: otherwise `L(κ - κ₀ - 1) ≤ κ - κ₀ - 1 < κ`. -/
theorem decay₀_add_one_le_of_le_mul {L : ℕ} [NeZero L] {κ : ℝ}
    (hκ : κ ≤ L * (κ - decay₀ - 1)) : decay₀ + 1 ≤ κ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have h0 : 0 < decay₀ := by
    rw [decay₀]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  by_contra h
  have h1 : κ - decay₀ - 1 < 0 := by linarith [not_le.1 h]
  have h2 : (L : ℝ) * (κ - decay₀ - 1) ≤ 1 * (κ - decay₀ - 1) :=
    mul_le_mul_of_nonpos_right hL1 h1.le
  linarith

/-- **The extra exponential** (QED3.tex 31a47c5 l.18327–18329): for `d ≥ 0`, `κ ≥ κ₀ + 1` and
`R ≤ 2d + 6` (`d ≥ R/2 - 3`), `e^{-(κ+1)d} ≤ e⁶ e^{-κ₀ d} e^{-R}`. -/
theorem exp_neg_mul_le_exp_six_mul_exp_neg_mul {d κ κ₀ R : ℝ} (hd : 0 ≤ d) (hκ : κ₀ + 1 ≤ κ)
    (hR : R ≤ 2 * d + 6) :
    Real.exp (-(κ + 1) * d) ≤ Real.exp 6 * Real.exp (-κ₀ * d) * Real.exp (-R) := by
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hκ) hd])

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **One far polymer at the chamber determinant term** (QED3.tex 31a47c5 l.18326–18331),
REDUCTION. PREMISE, named first: eq:interacting-determinant-input on the ball at the polymer
(`‖E_k^d(X, A)‖ ≤ C_d M³ e^{-(κ+1) d_M(X)}` whenever `L^k |A|_∞ < e^{-1+ε}`, l.17951–17955; at real
characters `exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball`). For `κ ≥ κ₀ + 1`, a
polymer with `ℓ_k ≤ 2 s_X` (in sites:
`L^k L M K' ≤ 2 L^k M (d_M(X) + 3)`) and a connection `A` in the ball:
`|E^det_k(X, A)| ≤ 2 e⁶ C_d M³ e^{-κ₀ d_M(X)} e^{-L K'}`. -/
theorem norm_externalDeterminant_chamberDeterminantTerm_le_of_far (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (X : Finset (Fin 3 → ZMod (L * K'))) {Cd κ ε : ℝ}
    (hdet : ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < q ^ (-1 + ε)) →
      ‖chamberDeterminantTerm ρ L M K' k m q αχ X A‖ ≤
        Cd * (M : ℝ) ^ 3 * Real.exp (-(κ + 1) * Polymer.size (L * K') X))
    (hq : 0 < q) (hCd : 0 ≤ Cd) (hκ : decay₀ + 1 ≤ κ)
    (hfar : ((L ^ k * (L * (M * K')) : ℕ) : ℝ) ≤
      2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3)))
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (hA : ∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < q ^ (-1 + ε)) :
    ‖externalDeterminant (chamberDeterminantTerm ρ L M K' k m q αχ) X A‖ ≤
      2 * Real.exp 6 * Cd * (M : ℝ) ^ 3 * Real.exp (-decay₀ * Polymer.size (L * K') X) *
        Real.exp (-((L * K' : ℕ) : ℝ)) := by
  have hr : (0 : ℝ) < q ^ (-1 + ε) := Real.rpow_pos_of_pos hq _
  have h0 := hdet 0 fun _ ↦ by simpa using hr
  have h1 := hdet A hA
  have hpos : (0 : ℝ) < ((L ^ k * M : ℕ) : ℝ) := Nat.cast_pos.2 (NeZero.pos _)
  have hR : ((L * K' : ℕ) : ℝ) ≤ 2 * Polymer.size (L * K') X + 6 := by
    have e1 : ((L ^ k * (L * (M * K')) : ℕ) : ℝ) =
        ((L ^ k * M : ℕ) : ℝ) * ((L * K' : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e1] at hfar
    have h2 : ((L ^ k * M : ℕ) : ℝ) * ((L * K' : ℕ) : ℝ) ≤
        ((L ^ k * M : ℕ) : ℝ) * (2 * Polymer.size (L * K') X + 6) := by linarith
    exact le_of_mul_le_mul_left h2 hpos
  have hexp := exp_neg_mul_le_exp_six_mul_exp_neg_mul (Polymer.size_nonneg X) hκ hR
  have hc : 0 ≤ 2 * (Cd * (M : ℝ) ^ 3) :=
    mul_nonneg (by norm_num) (mul_nonneg hCd (pow_nonneg (Nat.cast_nonneg _) 3))
  calc ‖externalDeterminant (chamberDeterminantTerm ρ L M K' k m q αχ) X A‖
      ≤ ‖chamberDeterminantTerm ρ L M K' k m q αχ X A‖ +
          ‖chamberDeterminantTerm ρ L M K' k m q αχ X 0‖ := by
        rw [externalDeterminant]
        exact norm_sub_le _ _
    _ ≤ 2 * (Cd * (M : ℝ) ^ 3) * Real.exp (-(κ + 1) * Polymer.size (L * K') X) := by linarith
    _ ≤ 2 * (Cd * (M : ℝ) ^ 3) * (Real.exp 6 * Real.exp (-decay₀ * Polymer.size (L * K') X) *
          Real.exp (-((L * K' : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hexp hc
    _ = 2 * Real.exp 6 * Cd * (M : ℝ) ^ 3 * Real.exp (-decay₀ * Polymer.size (L * K') X) *
          Real.exp (-((L * K' : ℕ) : ℝ)) := by ring

/-- **S12, the far polymers at level `k` at the chamber determinant term** (QED3.tex 31a47c5
l.18326–18331), REDUCTION. PREMISES, named first: eq:interacting-determinant-input on the ball for
every polymer of the family (l.17951–17955; at real characters
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball`); the box containment of the
supporting endpoints of `B` in a forward box of `w` sites with `w / (L^k M) ≤ D / (M a_j)`
(l.17214–17216, l.17230–17231, l.18252–18258 at level `j`, the premise of
`card_probeCubes_le`). For a finite family `𝒳` of
wall-connected polymers, `κ ≥ κ₀ + 1`, `a_j Λ = a_*` with `Λ ≥ 1`, the side identification
`L K' = r Λ` (`ℓ_j / M = r_* L^i`) and `t` with `L^k |t B|_∞ < e^{-1+ε}`: the polymers of `𝒳` with
`ℓ_k ≤ 2 s_X` that meet the probe cubes `𝒬_j` obey
`∑ |E_k^det(X, t B)| ≤ 2 e⁶ C_d M³ K_pol p_β Λ³ e^{-r Λ}`, `p_β = (D / a_* + 2M + 4)³`
(eq:interacting-support-number). Label RV124-e: "S11: REDUCTION on P-a, P-b, P-c; S12: REDUCTION
on P-a (and P-b for the sum). ROUTE NOTE confirmed: κ ≥ κ₀+1 from L(κ−κ₀−1) ≥ κ (l.17977)." -/
theorem sum_norm_externalDeterminant_chamberDeterminantTerm_far_le (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {Cd κ ε : ℝ}
    (hdet : ∀ X ∈ 𝒳, ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < q ^ (-1 + ε)) →
      ‖chamberDeterminantTerm ρ L M K' k m q αχ X A‖ ≤
        Cd * (M : ℝ) ^ 3 * Real.exp (-(κ + 1) * Polymer.size (L * K') X))
    (hq : 0 < q) (hCd : 0 ≤ Cd) (hκ : decay₀ + 1 ≤ κ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ)
    (z : Fin 3 → ZMod (L ^ k * (L * (M * K')))) {w : ℕ}
    (hbox : ∀ (x : Fin 3 → ZMod (L ^ k * (L * (M * K')))) (μ : Fin 3),
      (B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0) → ∀ ν, (x ν - z ν).val ≤ w)
    {D aj as Λ r : ℝ} (hD : 0 ≤ D) (haj : 0 < aj) (hΛ : 1 ≤ Λ) (has : aj * Λ = as)
    (hw : (w : ℝ) / ((L ^ k * M : ℕ) : ℝ) ≤ D / ((M : ℝ) * aj))
    (hr : ((L * K' : ℕ) : ℝ) = r * Λ) (t : ℂ)
    (ht : ∀ l, ((L ^ k : ℕ) : ℝ) * ‖t * (B l : ℂ)‖ < q ^ (-1 + ε)) :
    ∑ X ∈ 𝒳.filter (fun X ↦ ((L ^ k * (L * (M * K')) : ℕ) : ℝ) ≤
          2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3))) with
        ¬Disjoint X (((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter fun x ↦
          ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (cubeIndex (L ^ k * M) (L * K'))),
      ‖externalDeterminant (chamberDeterminantTerm ρ L M K' k m q αχ) X
        (t • fun l ↦ (B l : ℂ))‖ ≤
      2 * Real.exp 6 * (Cd * (M : ℝ) ^ 3 * count₀ * (D / as + 2 * M + 4) ^ 3) * Λ ^ 3 *
        Real.exp (-(r * Λ)) := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 NeZero.one_le
  have hn : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hQ := (card_probeCubes_le hn B z hbox hD hM1 haj hΛ has hw).2
  have hc0 : 0 ≤ 2 * Real.exp 6 * Cd * (M : ℝ) ^ 3 * Real.exp (-((L * K' : ℕ) : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hCd)
      (pow_nonneg (Nat.cast_nonneg _) 3)) (Real.exp_pos _).le
  have hcount : 0 ≤ count₀ := by
    unfold count₀
    positivity
  have hA : ∀ l, ((L ^ k : ℕ) : ℝ) * ‖(t • fun l ↦ (B l : ℂ)) l‖ < q ^ (-1 + ε) :=
    fun l ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using ht l
  calc ∑ X ∈ 𝒳.filter (fun X ↦ ((L ^ k * (L * (M * K')) : ℕ) : ℝ) ≤
          2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3))) with
        ¬Disjoint X (((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter fun x ↦
          ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (cubeIndex (L ^ k * M) (L * K'))),
      ‖externalDeterminant (chamberDeterminantTerm ρ L M K' k m q αχ) X
        (t • fun l ↦ (B l : ℂ))‖
      ≤ ∑ q' ∈ ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter fun x ↦
          ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (cubeIndex (L ^ k * M) (L * K')),
          ∑ X ∈ 𝒳.filter (fun X ↦ ((L ^ k * (L * (M * K')) : ℕ) : ℝ) ≤
            2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3))) with q' ∈ X,
          2 * Real.exp 6 * Cd * (M : ℝ) ^ 3 * Real.exp (-((L * K' : ℕ) : ℝ)) *
            Real.exp (-decay₀ * Polymer.size (L * K') X) := by
        refine (sum_le_sum fun X hX ↦ ?_).trans (sum_filter_not_disjoint_le_sum_sum _ _
          (fun X ↦ 2 * Real.exp 6 * Cd * (M : ℝ) ^ 3 * Real.exp (-((L * K' : ℕ) : ℝ)) *
            Real.exp (-decay₀ * Polymer.size (L * K') X))
          fun _ _ ↦ mul_nonneg hc0 (Real.exp_pos _).le)
        have hX' := mem_filter.1 (mem_filter.1 hX).1
        exact (norm_externalDeterminant_chamberDeterminantTerm_le_of_far k m q αχ X
          (hdet X hX'.1) hq hCd hκ hX'.2 _ hA).trans_eq (by ring)
    _ ≤ ∑ _q' ∈ ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter fun x ↦
          ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (cubeIndex (L ^ k * M) (L * K')),
          2 * Real.exp 6 * Cd * (M : ℝ) ^ 3 * Real.exp (-((L * K' : ℕ) : ℝ)) * count₀ := by
        refine sum_le_sum fun q' _ ↦ ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_size_le q' _
          (fun X hX ↦ ⟨(mem_filter.1 hX).2, h𝒳 X (mem_filter.1 (mem_filter.1 hX).1).1⟩)
          le_rfl) hc0
    _ = 2 * Real.exp 6 * Cd * (M : ℝ) ^ 3 * Real.exp (-((L * K' : ℕ) : ℝ)) * count₀ *
          ((((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter fun x ↦
            ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * M) (L * K'))).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 * Real.exp 6 * Cd * (M : ℝ) ^ 3 * Real.exp (-((L * K' : ℕ) : ℝ)) * count₀ *
          (Λ ^ 3 * (D / as + 2 * M + 4) ^ 3) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg hc0 hcount)
    _ = 2 * Real.exp 6 * (Cd * (M : ℝ) ^ 3 * count₀ * (D / as + 2 * M + 4) ^ 3) * Λ ^ 3 *
          Real.exp (-(r * Λ)) := by
        rw [hr]
        ring

/-- **The side identification on the flow** (QED3.tex 31a47c5 l.13420, `ℓ_{j+1} = ℓ_j / L`, so
`ℓ_j = L^i ℓ_*`): on the sides `K'_j = chamberFlowSide L m T K j`, for `j ≤ k ≤ K` with
`m + 1 ≤ T + (K - k)`, `L K'_j = L K'_k L^{k-j}`; with `r = L K'_k` (`ℓ_* / M`) and `Λ = L^{k-j}`
this is the hypothesis `L K' = r Λ` of `sum_norm_externalDeterminant_chamberDeterminantTerm_far_le`
at level `j`. -/
theorem cast_mul_chamberFlowSide_eq_mul_pow (L m T K : ℕ) {j k : ℕ} (hjk : j ≤ k) (hkK : k ≤ K)
    (hm : m + 1 ≤ T + (K - k)) :
    ((L * chamberFlowSide L m T K j : ℕ) : ℝ) =
      ((L * chamberFlowSide L m T K k : ℕ) : ℝ) * (L : ℝ) ^ (k - j) := by
  unfold chamberFlowSide
  have e : T + (K - j) - m - 1 = (T + (K - k) - m - 1) + (k - j) := by omega
  rw [e, pow_add]
  push_cast
  ring

end Far

section ProbeGain

/-- **Splitting a polymer sum into near and far members meeting a set** (QED3.tex 31a47c5
l.18260–18331: the polymers containing a cube of `𝒬_j`, then `2 s_X < ℓ_j` and `2 s_X ≥ ℓ_j`): if
`f` vanishes off `r`, then `∑_𝒳 f = ∑_{p, r} f + ∑_{p', r} f` for complementary `p`, `p'`. -/
theorem sum_eq_sum_filter_filter_add_sum_filter_filter {α E : Type*} [AddCommMonoid E]
    (𝒳 : Finset α) (f : α → E) (p p' r : α → Prop) [DecidablePred p] [DecidablePred p']
    [DecidablePred r] (hp : ∀ X, p' X ↔ ¬p X) (hr : ∀ X ∈ 𝒳, ¬r X → f X = 0) :
    ∑ X ∈ 𝒳, f X = ∑ X ∈ 𝒳.filter p with r X, f X + ∑ X ∈ 𝒳.filter p' with r X, f X := by
  rw [← sum_filter_of_ne (p := r) fun X hX hf ↦ by_contra fun h ↦ hf (hr X hX h),
    ← sum_filter_add_sum_filter_not (𝒳.filter r) p f]
  congr 1
  · congr 1
    ext X
    simp only [mem_filter]
    tauto
  · congr 1
    ext X
    simp only [mem_filter, hp]
    tauto

/-- **eq:interacting-P-probe-gain on the level sum of the telescope** (QED3.tex 31a47c5
l.18200–18206 with its proof l.18240–18339; the left side `∑_X 𝔓_*(X, t ĉ)` of the print is
`∑_{j < k_*} ∑_X E_j^det(X, a^{[j]})` by eq:interacting-P-telescope,
`Extraction.sum_accumulatedDeterminant_of_lt`), REDUCTION. PREMISES, named first, at every level
`j < k`: (P-a) eq:interacting-determinant-input on the ball for every polymer of the level family
`𝒳_j` (l.17951–17955; at real characters
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball`); (P-b) the box containment of the
supporting
endpoints of the level probe `B_j` (l.17214–17216, l.17230–17231, l.18252–18258); (P-c)
eq:interacting-probe-derivative at level `j`,
`e_j (L^{2j} G_j) ≤ a_j² a_*^{-3/2} C_β` (a reduction on the stop clause l.17254:
`mul_sqrt_mul_abs_rescaledProbe_sub_le`); (P-d) the smallness `L^j |t B_j|_∞ < e_j^{-1+ε}` (the
print's `a(t)^{[j]} ∈ 𝔛_j`, l.17926–17934). With the one fermion threshold and the charge ceiling
of `exists_fermionThreshold_norm_chamberDeterminantTerm_sub_le_localConstantRemoval`, on the sides
`K'_j = chamberFlowSide L m T K j` (cube side `M = L^m`) with `k ≤ K`, `m + 1 ≤ T + (K - k)`, the
printed rate condition `L(κ - κ₀ - 1) ≥ κ`, `a_j L^{k-j} = a_*`, `e_j L^{(k-j)/2} = e_*`,
`a_* ∈ {h/L, h/L²}`, `0 < ε ≤ 1/2` and `r_* = L K'_k > 31 L + 16`:
`|∑_{j<k} ∑_{X ∈ 𝒳_j} E_j^det(X, t B_j)| ≤ C_fr e_*^{-2ε} |t|² + B_wr` with the printed
`C_fr = 2592 C_d K_pol C_β² (M² D³ L⁴ h^{-2} + 8 M⁵ h)` and `B_wr = 16 e⁶ C_d M³ K_pol p_β e^{-r_*}`
(eq:interacting-free-log-constants l.18176–18179; 648 and `2e⁶` are the print's own per-level
constants (l.18323, l.18330); the printed `C_fr` and `B_wr` carry `2592 = 4·648` and `16 = 8·2`).
The two existential constants (one fermion threshold `a`, one charge ceiling `ē₀`) are the standing
frame of the print (the ceiling of the inventory, the admissible `M`); that the print's frame
implies them is not shown. The witness `exists_probeGain_flowSide_data` covers the side data only:
the statement is satisfied trivially at empty polymer families or zero fields, and its content is
unwitnessed until P-a compiles. The left side and the level family are wired alongside in
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop` (ProbeStopGain). Label
RV124-d: "eq:interacting-P-probe-gain as a REDUCTION on P-a (eq:interacting-determinant-input on
the sup ball at `chamberDeterminantTerm`, every level j<k, l.17953–17955), P-b (the buffered
support cube, l.17214–17216, l.17230–17231, l.18252–18258), P-c (eq:interacting-probe-derivative
at level j, l.18246–18251), P-d (a(t)^{[j]} in the ball, l.17926–17936): each a printed sentence
not compiled at the carrier objects. STATED ON THE LEVEL SUM Σ_{j<k}Σ_{X∈𝒳_j}E_j^det(X, tB_j), for
arbitrary finite families of wall-connected polymers and arbitrary real level fields B_j with
per-level premises — not on Σ_X𝔓_*(X, tĉ); eq:interacting-P-telescope and the level family are
not wired. In an existential frame: one threshold constant a and one ceiling ē₀. Right side: the
printed C_fr e_*^{−2ε}|t|² + B_wr. Witness: side data only." Proof: S3
(`sum_filter_externalDeterminant_chamberDeterminantTerm_smul_eq_sum`), the split into near and far
polymers, S11, S12, and S13 (`sum_range_levelBound_le`, `sum_range_pow_mul_exp_neg_le`). -/
theorem exists_fermionThreshold_norm_sum_range_sum_externalDeterminant_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a 2 ≤ ((L ^ m : ℕ) : ℝ) →
      k ≤ K → m + 1 ≤ T + (K - k) →
      (∀ j < k, Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ 𝒳 : ∀ j, Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K j))),
      (∀ j < k, ∀ X ∈ 𝒳 j,
        ((cubeWallGraph (Fin 3) (ZMod (L * chamberFlowSide L m T K j))).induce
          (X : Set (Fin 3 → ZMod (L * chamberFlowSide L m T K j)))).Connected) →
      ∀ Cd κ : ℝ,
      (∀ j < k, ∀ X ∈ 𝒳 j,
        ∀ A : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ,
        (∀ l, ((L ^ j : ℕ) : ℝ) * ‖A l‖ < ej j ^ (-1 + ε)) →
        ‖chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j) X
            A‖ ≤
          Cd * ((L ^ m : ℕ) : ℝ) ^ 3 *
            Real.exp (-(κ + 1) * Polymer.size (L * chamberFlowSide L m T K j) X)) →
      0 ≤ Cd → κ ≤ L * (κ - decay₀ - 1) →
      ∀ (B : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℝ) (G : ℕ → ℝ)
        (z : ∀ j, Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (w : ℕ → ℕ),
      (∀ j < k, (∀ (μ ν : Fin 3)
          (x : Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))),
          |B j ⟨x + Pi.single ν 1, μ⟩ - B j ⟨x, μ⟩| ≤ G j) ∧ 0 < G j ∧
        ∀ (x : Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (μ : Fin 3),
          (B j ⟨x, μ⟩ ≠ 0 ∨ B j ⟨x - Pi.single μ 1, μ⟩ ≠ 0) → ∀ ν, (x ν - z j ν).val ≤ w j) →
      ∀ (aj : ℕ → ℝ) (as es h Cβ D : ℝ), 0 < as → 0 < es → 0 < h → 0 ≤ D →
      (as = h / L ∨ as = h / L ^ 2) →
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es ∧
        ej j * (((L ^ j : ℕ) : ℝ) ^ 2 * G j) ≤ aj j ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ ∧
        (w j : ℝ) / ((L ^ j * L ^ m : ℕ) : ℝ) ≤ D / (((L ^ m : ℕ) : ℝ) * aj j)) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ t : ℂ, (∀ j < k, ∀ l, ((L ^ j : ℕ) : ℝ) * ‖t * (B j l : ℂ)‖ < ej j ^ (-1 + ε)) →
      ‖∑ j ∈ range k, ∑ X ∈ 𝒳 j, externalDeterminant
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j))
          X (t • fun l ↦ (B j l : ℂ))‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) := by
  obtain ⟨a, ha, ē₀, hē₀, H11⟩ :=
    exists_fermionThreshold_sum_norm_externalDeterminant_chamberDeterminantTerm_le hρ hρ1 L hL
      hL5 hε hαh0 hαh1
  refine ⟨a, ha, ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hkK hmk hK' mj ej αχ hdata 𝒳 h𝒳 Cd κ
    hdet hCd hκ B G z w hB aj as es h Cβ D has hes hh hD hash hlev hr t ht ↦ ?_⟩
  have hκ1 : decay₀ + 1 ≤ κ := decay₀_add_one_le_of_le_mul hκ
  have hκ3 : decay₀ ≤ κ + 1 / 3 := by linarith
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast (by omega : 4 ≤ L)
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hM1 : 1 ≤ L ^ m := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  have hM0 : (0 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlevel : ∀ j ∈ range k,
      ‖∑ X ∈ 𝒳 j, externalDeterminant
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j))
          X (t • fun l ↦ (B j l : ℂ))‖ ≤
        648 * Cd * count₀ * Cβ ^ 2 * ‖t‖ ^ 2 * ej j ^ (-2 * ε) * as ^ (-3 : ℝ) *
          (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * aj j + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * aj j ^ 4) +
        2 * Real.exp 6 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3) * ((L : ℝ) ^ (k - j)) ^ 3 *
          Real.exp (-(((L * chamberFlowSide L m T K k : ℕ) : ℝ) * (L : ℝ) ^ (k - j))) := by
    intro j hj
    have hjk := mem_range.1 hj
    obtain ⟨hm0, hm1, he0, he₀, hχ⟩ := hdata j hjk
    obtain ⟨hoddK, h13⟩ := hK' j hjk
    obtain ⟨hBj, hG0, hbox⟩ := hB j hjk
    obtain ⟨haj0, haj, -, hder, hw⟩ := hlev j hjk
    have h3 := three_mul_add_le_mul_mul_of_thirteen_le (L := L) (M := L ^ m) (by omega) hM1 h13
    have hsplit := sum_eq_sum_filter_filter_add_sum_filter_filter (𝒳 j)
      (fun X ↦ externalDeterminant
        (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j))
        X (t • fun l ↦ (B j l : ℂ)))
      (fun X ↦ 2 * (((L ^ j * L ^ m : ℕ) : ℝ) *
          (Polymer.size (L * chamberFlowSide L m T K j) X + 3)) <
        ((L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) : ℕ) : ℝ))
      (fun X ↦ ((L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) : ℕ) : ℝ) ≤
        2 * (((L ^ j * L ^ m : ℕ) : ℝ) * (Polymer.size (L * chamberFlowSide L m T K j) X + 3)))
      (fun X ↦ ¬Disjoint X
        (((univ : Finset (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))).filter
          fun x ↦ ∃ μ, B j ⟨x, μ⟩ ≠ 0 ∨ B j ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (cubeIndex (L ^ j * L ^ m) (L * chamberFlowSide L m T K j))))
      (fun _ ↦ not_lt.symm)
      (fun _ _ hX ↦ externalDeterminant_chamberDeterminantTerm_smul_eq_zero_of_disjoint hL hLM
        hoddM h4 h3 j (mj j) (ej j) (αχ j) (B j) t (not_not.1 hX))
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_)
      ((norm_sum_le _ _).trans ?_))
    · exact H11 (L ^ m) (chamberFlowSide L m T K j) hLM hoddM h4 hthr hoddK h13 j (mj j) hm0 hm1
        (ej j) he0 he₀ (αχ j) hχ (𝒳 j) (h𝒳 j hjk) Cd κ (hdet j hjk) hCd hκ3 (B j) (G j) hBj hG0
        (z j) (w j) hbox (aj j) as Cβ D hder has.le haj0 hD hw t (ht j hjk)
    · exact sum_norm_externalDeterminant_chamberDeterminantTerm_far_le j (mj j) (ej j) (αχ j)
        (𝒳 j) (h𝒳 j hjk) (hdet j hjk) he0 hCd hκ1 (B j) (z j) hbox hD haj0
        (one_le_pow₀ hL1) haj hw (cast_mul_chamberFlowSide_eq_mul_pow L m T K hjk.le hkK hmk) t
        (ht j hjk)
  have hA : 0 ≤ 648 * Cd * count₀ * Cβ ^ 2 * ‖t‖ ^ 2 := by
    have hcount : 0 ≤ count₀ := by
      unfold count₀
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCd) hcount)
      (sq_nonneg _)) (sq_nonneg _)
  have hP : 0 ≤ ((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg hD 3)
  have hQ : 0 ≤ 8 * ((L ^ m : ℕ) : ℝ) ^ 5 := by positivity
  have hpb : 0 ≤ D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4 := by
    have := div_nonneg hD has.le
    linarith
  have hC : 0 ≤ Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 := by
    have hcount : 0 ≤ count₀ := by
      unfold count₀
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hCd (pow_nonneg hM0 3)) hcount) (pow_nonneg hpb 3)
  have hnear := sum_range_levelBound_le hL4 hes has hh hε2 hA hP hQ hash k ej aj
    (fun j hj ↦ (hdata j hj).2.2.1) (fun j hj ↦ (hlev j hj).2.2.1) (fun j hj ↦ (hlev j hj).2.1)
  have hfar := sum_range_pow_mul_exp_neg_le (by linarith : (2 : ℝ) ≤ L) hr hC k
  have hY : 0 ≤ Cd * count₀ * Cβ ^ 2 * ‖t‖ ^ 2 * es ^ (-2 * ε) *
      (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) := by
    have hcount : 0 ≤ count₀ := by
      unfold count₀
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd hcount) (sq_nonneg _))
      (sq_nonneg _)) (Real.rpow_nonneg hes.le _))
      (add_nonneg (mul_nonneg hP (by positivity)) (mul_nonneg hQ hh.le))
  calc ‖∑ j ∈ range k, ∑ X ∈ 𝒳 j, externalDeterminant
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j))
          X (t • fun l ↦ (B j l : ℂ))‖
      ≤ ∑ j ∈ range k, ‖∑ X ∈ 𝒳 j, externalDeterminant
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j))
          X (t • fun l ↦ (B j l : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range k, (648 * Cd * count₀ * Cβ ^ 2 * ‖t‖ ^ 2 * ej j ^ (-2 * ε) * as ^ (-3 : ℝ) *
          (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * aj j + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * aj j ^ 4) +
        2 * Real.exp 6 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3) * ((L : ℝ) ^ (k - j)) ^ 3 *
          Real.exp (-(((L * chamberFlowSide L m T K k : ℕ) : ℝ) * (L : ℝ) ^ (k - j)))) :=
        sum_le_sum hlevel
    _ = ∑ j ∈ range k, 648 * Cd * count₀ * Cβ ^ 2 * ‖t‖ ^ 2 * ej j ^ (-2 * ε) * as ^ (-3 : ℝ) *
          (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * aj j + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * aj j ^ 4) +
        ∑ j ∈ range k, 2 * Real.exp 6 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3) * ((L : ℝ) ^ (k - j)) ^ 3 *
          Real.exp (-(((L * chamberFlowSide L m T K k : ℕ) : ℝ) * (L : ℝ) ^ (k - j))) :=
        sum_add_distrib
    _ ≤ _ := by
        refine (add_le_add hnear hfar).trans ?_
        linarith

/-- **The side data of the probe gain hold on the flow** (witness of the side hypotheses of
`exists_fermionThreshold_norm_sum_range_sum_externalDeterminant_le` and of the level family
`levelFamily_apply_eq_rpow_mul`): for odd `L ≥ 5` and every stop level `k`, the cube side
`M = L²`, the sides `K'_j = L^{3 + (k - j)}` (`T = 6`, `K = k`) obey `L ∣ M`, `M / L` odd,
`4 L < M`, `k ≤ K`, `m + 1 ≤ T + (K - k)`, `j + 1 ≤ K` and `m + 2 ≤ T + (K - (j+1))` below `k`,
`K'_j` odd and at least `13`, and `r_* = L K'_k = L⁴ > 31 L + 16`. -/
theorem exists_probeGain_flowSide_data {L : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (k : ℕ) :
    ∃ m T K : ℕ, L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧ k ≤ K ∧ m + 1 ≤ T + (K - k) ∧
      (∀ j < k, j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      (∀ j < k, Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j) ∧
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) := by
  refine ⟨2, 6, k, dvd_pow_self L two_ne_zero, ?_, ?_, le_rfl, by omega,
    fun j hj ↦ ⟨by omega, by omega⟩, fun j hj ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [pow_two, Nat.mul_div_cancel _ (by omega)]
    exact hL
  · nlinarith
  · unfold chamberFlowSide
    exact hL.pow
  · unfold chamberFlowSide
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (6 + (k - j) - 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  · unfold chamberFlowSide
    have h : 6 + (k - k) - 2 - 1 = 3 := by omega
    rw [h]
    have h5 : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    have h125 : (L : ℝ) * 5 ^ 3 ≤ (L : ℝ) * (L : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h5 3) (by linarith)
    push_cast
    nlinarith

end ProbeGain

end AbelianGauge
