/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteOneBlock
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorant

/-!
# The members with `|A|` of (156), (157) and the support of the entries, under one block

T. Bałaban, CMP 98 (1985) 17, (141), (146), (156), (157) (PDF pp. 39–42), at the carrier's step and
root averages, for a background with the plaquette bound (52) on every plaquette of the torus.
Said first, what is weaker than the print: the factor `Γ (1 + C₃ …)` stands for `1 + 2C₁′α₀ + C₃|A|`
(`Γ = exp (4 d C₁′ a / (L (L² - 1)))` at the (52) constant `a`, `C₁′` the bundle's letter, the `C₁′`
of (139), PDF p. 39, times `L³`; `C₃ = 16 d (8 B / r²) L^d / L²` for `6 C₁″`); the domination is by
the sum over the links of the two blocks of `c` (the operator `Q_k″` of (141) at the carrier's
scale), not the pointwise (143), (146)–(147), (149), (154); the constants depend on `d`, `L` and the
algebra; the carrier's new average (CMP 109 (0.4)) and conditions of Proposition 2.

* `fderiv_towerNewCoordC_single_apply_eq_zero`: for a contour choice, the entry of the derivative
  of the chart of level `i` at a coarse link `c`, in the direction of a fine link `b`, is `0` unless
  both ends of `b` lie in the blocks of `c₋`, `c₊` (`towerNewCoordC_apply_congr_of_towerIndex`).
* `norm_apply_le_blockPairSum_of_single`: a continuous linear map whose entries at `c` vanish off
  the two blocks of `c` and are at most `β ‖w‖` is bounded at `c` by `β` times the block-pair sum
  of the norms of the direction.
* `exists_norm_fderiv_towerNewCoordC_le_blockPairSum_of_fine_plaquette`: (131), the first line of
  (150), the differentiability, the members of (156), (157) with `|A|` (the norm of the field)
  and their domination by the block-pair sum, under ONE choice of the constants.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Support

variable {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N K : ℕ} [NeZero L] [NeZero N]

/-- RV153-c. The support clause of CMP 98 Proposition 4 (PDF p. 38: "an analytic function of the
variables A_b, b ⊂ Bᵏ(c₋) ∪ Bᵏ(c₊)") for the entries of the derivative of the chart of one
level: every contour choice, background and field, with no differentiability hypothesis (the
derivative is `0` where the chart is not differentiable). The same read region, by the same
mechanism, as `fderiv_structureNewCoordC_single_apply_eq_zero_at` for the rows of the composite
on the layered space; the proof repeats the argument of
`fderiv_apply_apply_eq_zero_of_forall_add_smul_eq`.

**The entries of the derivative of the chart vanish off the two blocks of the coarse link**
(the read region of CMP 99a (1.23), the remark after (1.26); the support of `Q_k″` in CMP 98
(141), PDF p. 39): for a contour choice, a level `i ≤ K`, every field `Z`, a fine link `b` and a
coarse link `c` of level `i` such that the two ends of `b` do not both lie in the blocks of `c₋`,
`c₊`, the entry at `c` of the derivative at `Z` in the direction `Pi.single b w` is `0` (the chart
on `c` is constant on the line through `Z` in that direction,
`towerNewCoordC_apply_congr_of_towerIndex`; where the chart is not differentiable the derivative
is `0`). -/
theorem fderiv_towerNewCoordC_single_apply_eq_zero (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (w : A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hb : ¬ (towerIndex L N K i b.site ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
      towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))))) :
    fderiv ℂ (towerNewCoordC F U i) Z (Pi.single b w) c = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, δ = Pi.single b w :=
    ⟨_, rfl⟩
  rw [← hδ]
  by_cases hd : DifferentiableAt ℂ (towerNewCoordC F U i) Z
  · have hconst : ∀ t : ℂ, towerNewCoordC F U i (Z + t • δ) c = towerNewCoordC F U i Z c :=
      fun t ↦ towerNewCoordC_apply_congr_of_towerIndex F hF hi c fun l hl1 hl2 ↦ ⟨rfl, by
        have hlb : l ≠ b := by
          rintro rfl
          refine hb ⟨?_, ?_⟩
          · rcases hl1 with h | h
            · simp [h]
            · simp [h, LatticeLink.target]
          · rcases hl2 with h | h
            · simp only [LatticeLink.target] at h
              simp [h]
            · simp only [LatticeLink.target] at h
              simp [h]
        rw [Pi.add_apply, Pi.smul_apply, hδ, Pi.single_eq_of_ne hlb, smul_zero, add_zero]⟩
    have hl : HasDerivAt (fun t : ℂ ↦ Z + t • δ) δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δ).const_add Z
    have hc := hasDerivAt_pi.1 (hd.hasFDerivAt.comp_hasDerivAt_of_eq (hf := hl) (hy := by simp)) c
    have h0 : HasDerivAt (fun t : ℂ ↦ (towerNewCoordC F U i ∘ fun t : ℂ ↦ Z + t • δ) t c) 0 0 := by
      have he : (fun t : ℂ ↦ (towerNewCoordC F U i ∘ fun t : ℂ ↦ Z + t • δ) t c) =
          fun _ ↦ towerNewCoordC F U i Z c := funext fun t ↦ hconst t
      rw [he]
      exact hasDerivAt_const _ _
    exact hc.unique h0
  · simp [fderiv_zero_of_not_differentiableAt hd]

end Support

/-- **A linear map whose entries at a coarse link vanish off its two blocks is dominated by the
block-pair sum** (the form `Q″|δA|` of CMP 98 (140)–(141), (146), PDF pp. 39–40, before the weight):
if `T (Pi.single b w) c = 0` for every fine link `b` whose two ends do not both lie in the blocks
`π⁻¹(c₋) ∪ π⁻¹(c₊)` and `‖T (Pi.single b w) c‖ ≤ β ‖w‖` for every `b`, `w`, then
`‖T δ c‖ ≤ β ∑ ‖δ b‖` over the links `b` of the two blocks (`blockPairSum`). -/
theorem norm_apply_le_blockPairSum_of_single {m n : ℕ} [NeZero m]
    (π : (ι → ZMod m) → ι → ZMod n)
    (T : (LatticeLink (ι → ZMod m) ι → A) →L[ℂ] LatticeLink (ι → ZMod n) ι → A)
    (c : LatticeLink (ι → ZMod n) ι) {β : ℝ}
    (h0 : ∀ (b : LatticeLink (ι → ZMod m) ι) (w : A),
      ¬ (π b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod n)) ∧
        π (b.site + Pi.single b.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)) →
      T (Pi.single b w) c = 0)
    (hβ : ∀ (b : LatticeLink (ι → ZMod m) ι) (w : A), ‖T (Pi.single b w) c‖ ≤ β * ‖w‖)
    (δ : LatticeLink (ι → ZMod m) ι → A) :
    ‖T δ c‖ ≤ β * blockPairSum π (fun b ↦ ‖δ b‖) c := by
  have hsum : T δ c = ∑ b, T (Pi.single b (δ b)) c := by
    conv_lhs => rw [← Finset.univ_sum_single δ]
    rw [map_sum, Finset.sum_apply]
  rw [hsum, blockPairSum_apply, Finset.mul_sum, Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  split_ifs with hb
  · exact hβ b (δ b)
  · rw [h0 b (δ b) hb, norm_zero]

variable (A) in
/-- RV153-d. The statement of record of the block: it contains the five first conclusions of
`exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette` and implies its
sixth; its five constants are bound existentially again (they are that statement's by the
proof, not by the statement). New: the members of (156), (157) with the norm of the field (PDF
p. 42), by the limit of the right-hand members along radii `e′ ↓ ‖Z‖`, and the domination of a
general direction by the sum over the links of the two blocks of `c`: with `δ = η δA`,
`Z = η A` at `m = 0` these read `|dQ_k(U₀, ηA; δA)| ≤ Γ (1 + C₃ Γ |A|) Q_k″|δA|` and
`|dC_k(U₀, A; δA)| ≤ C₃ Γ² |A| Q_k″|δA|`, the last member of (146) and the form of (149)
(PDF p. 40) with `Γ`, `C₃ Γ²` for `1 + 2C₁′α₀`, `C₃`. ALTERNATIVE PROOF: the print has the
members with `|A|` from (149) by the induction (152)–(155), and the domination pointwise from
(143), (149). Not stated: the two-term form (143) and the first member of (146) (the line sums
`Q_j|δA|` with coefficient `1`), (154). `|A|` is the norm of the field on the whole torus, and
(52) is asked on every plaquette.

Said first, WEAKER THAN THE PRINT: of (156), (157) (PDF p. 42) the middle members `≤ 1 + 2C₁′α₀ +
C₃|A|` and `≤ C₃|A|` with `|A|` the norm `‖Z‖` of the field, in the form `(L^{d(K-m)})⁻¹ (L^{K-m} Γ)
(1 + C₃ (L^{K-m} Γ ‖Z‖)) ‖w‖` and `C₃ (L^{K-m} Γ ‖Z‖) ((L^{d(K-m)})⁻¹ (L^{K-m} Γ) ‖w‖)` for a
direction `Pi.single b w`, with `Γ = exp (4 d C₁′ a / (L (L² − 1)))` at the (52) constant `a` and
the bundle's `C₁′` (the `C₁′` of (139), PDF p. 39, times `L³`) for `1 + 2C₁′α₀`, and `C₃ = 16 d (8 B
/ r²) L^d / L²` for `6 C₁″`; the domination of a general direction `δ` by the same factor times the
sum of `‖δ b‖` over the links `b` of the two blocks of `c` (`blockPairSum`, the operator `Q_k″` of
(141), PDF p. 39, before the weight `η^d`); (131) in the form `‖Q_j(U₀, ηA)‖ ≤ 2 Γ Lʲ η α₁` (the
print: `< 2 Lʲ η α₁`); ℂ-differentiability at every field of the open ball for the analyticity of
Proposition 4 (PDF p. 38); (52) on EVERY plaquette of the torus; constants of `d`, `L` and the
algebra; the threshold, the volume and the carrier's conditions of Proposition 2; the carrier's new
average (CMP 109 (0.4)). Not stated: the second line of (150), (130), (133)–(135). No statement here
is "with `1 + 2C₁′α₀`". ALTERNATIVE PROOF: the print has the members with `|A|` from (149) by the
induction (152)–(155), and the domination pointwise from (143), (149). Not stated: the two-term form
(143) and the first member of (146) (the line sums `Q_j|δA|` with coefficient `1`), (154). `|A|` is
the norm of the field on the whole torus, and (52) is asked on every plaquette.

**CMP 98 (131), the first line of (150), the differentiability of the chart and the members of
(156), (157) with `|A|`, with their domination by the block-pair sum, under ONE choice of the
constants** (displays of the text of Propositions 4 and 5, PDF pp. 38–42; neither proposition
is compiled as printed; at the root averages `levelFieldN U m`, the print's `Ū₀ʲ`,
`j = K - m`). THE BINDERS: those of
`exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette`, with its constants
`r, B, C₁′, a₀, ρ₁` (this statement is proved from that one at its constants). Conclusions at
`m ∈ [j, K]`: the five first conclusions of that statement; and, under
`C₃ L^{K-j-1} Γ e ≤ 1`, for every fine link `b`, value `w` and coarse link `c` the two bounds above
(the entries at `‖Z‖`, below the entries at the radius `e > ‖Z‖`), and for every direction `δ` and
coarse link `c`: `‖z_m′(Z) δ c‖ ≤ (L^{d(K-m)})⁻¹ (L^{K-m} Γ) (1 + C₃ (L^{K-m} Γ ‖Z‖)) ∑ ‖δ b‖` and
`‖(z_m′(Z) − z_m′(0)) δ c‖ ≤ C₃ (L^{K-m} Γ ‖Z‖) ((L^{d(K-m)})⁻¹ (L^{K-m} Γ) ∑ ‖δ b‖)`, the sums
over the links `b` whose two ends lie in the blocks of `c₋`, `c₊` (at `m = 0`, `(L^{dK})⁻¹ = η^d`:
the form `Q_k″|δA|` of (141)). Proof: the entries at every radius `e′ ∈ (‖Z‖, e)` (the premises are
monotone in `e`) and the limit `e′ → ‖Z‖`; the entries vanish off the two blocks
(`fderiv_towerNewCoordC_single_apply_eq_zero`) and `norm_apply_le_blockPairSum_of_single`. -/
theorem exists_norm_fderiv_towerNewCoordC_le_blockPairSum_of_fine_plaquette
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ) (e : ℝ), 0 < e → e ≤ ρ₁ →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ < e →
      ∀ m, j ≤ m → m ≤ K →
      (m < K → towerNewCoordC contourFamily U m Z = fun c ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (expField (towerNewCoordC contourFamily U (m + 1) Z) *
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
          (stepNewAverageUnits contourFamily L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        exp (localLog ℂ A
          ((towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
          (towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A)) ∧
      (L : ℝ) ^ 2 * ‖towerNewCoordC contourFamily U m Z‖ ≤
        (L : ℝ) ^ 2 * ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e +
          8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 ∧
      ‖towerNewCoordC contourFamily U m Z‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ∧
      DifferentiableAt ℂ (towerNewCoordC contourFamily U m) Z ∧
      (16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
          ((L : ℝ) ^ (K - (j + 1)) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * e) ≤ 1 →
        (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (w : A)
            (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
          ‖fderiv ℂ (towerNewCoordC contourFamily U m) Z (Pi.single b w) c‖ ≤
              (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
                Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) *
              (1 + 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι /
                (L : ℝ) ^ 2 * ((L : ℝ) ^ (K - m) *
                  Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * ‖Z‖)) *
              ‖w‖ ∧
            ‖(fderiv ℂ (towerNewCoordC contourFamily U m) Z -
                fderiv ℂ (towerNewCoordC contourFamily U m) 0) (Pi.single b w) c‖ ≤
              16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
                ((L : ℝ) ^ (K - m) *
                  Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * ‖Z‖) *
                ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
                  Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * ‖w‖)) ∧
        ∀ (δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
            (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
          ‖fderiv ℂ (towerNewCoordC contourFamily U m) Z δ c‖ ≤
              (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
                Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) *
              (1 + 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι /
                (L : ℝ) ^ 2 * ((L : ℝ) ^ (K - m) *
                  Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * ‖Z‖)) *
              blockPairSum (towerIndex L N K m) (fun b ↦ ‖δ b‖) c ∧
            ‖(fderiv ℂ (towerNewCoordC contourFamily U m) Z -
                fderiv ℂ (towerNewCoordC contourFamily U m) 0) δ c‖ ≤
              16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
                ((L : ℝ) ^ (K - m) *
                  Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * ‖Z‖) *
                ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
                  Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) *
                  blockPairSum (towerIndex L N K m) (fun b ↦ ‖δ b‖) c)) := by
  obtain ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁, H⟩ :=
    exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette (ι := ι) A hL
  refine ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁,
    fun M₀ hM₀ hM₀4 N K _ hN hN' U a ha haa₀ hU j e he0 he h1 h2 Z hZ m hjm hmK ↦ ?_⟩
  have H' := H M₀ hM₀ hM₀4 N K hN hN' U a ha haa₀ hU j
  have hΓ0 : 0 < Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) :=
    Real.exp_pos _
  have hC₃0 : (0 : ℝ) ≤
      16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 := by
    positivity
  generalize Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) = Γ
    at H' h1 h2 hΓ0 ⊢
  generalize 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 = C₃
    at H' hC₃0 ⊢
  obtain ⟨G1, G2, G3, G4, G5, G6⟩ := H' e he0 he h1 h2 Z hZ m hjm hmK
  refine ⟨G1, G2, G3, G4, G5, fun h3 ↦ ?_⟩
  have Hent : ∀ e', ‖Z‖ < e' → e' ≤ e →
      ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (w : A)
        (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
      ‖fderiv ℂ (towerNewCoordC contourFamily U m) Z (Pi.single b w) c‖ ≤
          (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) * Γ) *
          (1 + C₃ * ((L : ℝ) ^ (K - m) * Γ * e')) * ‖w‖ ∧
        ‖(fderiv ℂ (towerNewCoordC contourFamily U m) Z -
            fderiv ℂ (towerNewCoordC contourFamily U m) 0) (Pi.single b w) c‖ ≤
          C₃ * ((L : ℝ) ^ (K - m) * Γ * e') *
            ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) * Γ) * ‖w‖) := by
    intro e' hZe' he'e
    have he'0 : 0 < e' := (norm_nonneg Z).trans_lt hZe'
    have k1 : 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) * Γ) * e' ≤ (L : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left he'e (by positivity)) h1
    have k2 : 2 * ((L : ℝ) ^ (K - (j + 1)) * Γ) * e' ≤ r / 4 :=
      le_trans (mul_le_mul_of_nonneg_left he'e (by positivity)) h2
    have k3 : C₃ * ((L : ℝ) ^ (K - (j + 1)) * Γ * e') ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he'e (by positivity)) hC₃0) h3
    exact (H' e' he'0 (he'e.trans he) k1 k2 Z hZe' m hjm hmK).2.2.2.2.2 k3
  have hlim : ∀ (v : ℝ) (f : ℝ → ℝ), Continuous f →
      (∀ e', ‖Z‖ < e' → e' < e → v ≤ f e') → v ≤ f ‖Z‖ := fun v f hf hv ↦
    ge_of_tendsto (x := 𝓝[>] ‖Z‖) ((hf.tendsto ‖Z‖).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT hZ) fun e' he' ↦ hv e' he'.1 he'.2)
  have E : ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (w : A)
      (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
      ‖fderiv ℂ (towerNewCoordC contourFamily U m) Z (Pi.single b w) c‖ ≤
          (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) * Γ) *
          (1 + C₃ * ((L : ℝ) ^ (K - m) * Γ * ‖Z‖)) * ‖w‖ ∧
        ‖(fderiv ℂ (towerNewCoordC contourFamily U m) Z -
            fderiv ℂ (towerNewCoordC contourFamily U m) 0) (Pi.single b w) c‖ ≤
          C₃ * ((L : ℝ) ^ (K - m) * Γ * ‖Z‖) *
            ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) * Γ) * ‖w‖) :=
    fun b w c ↦
      ⟨hlim _ (fun x ↦ (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) * Γ) *
          (1 + C₃ * ((L : ℝ) ^ (K - m) * Γ * x)) * ‖w‖) (by fun_prop)
          fun e' h1' h2' ↦ (Hent e' h1' h2'.le b w c).1,
        hlim _ (fun x ↦ C₃ * ((L : ℝ) ^ (K - m) * Γ * x) *
          ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) * Γ) * ‖w‖))
          (by fun_prop) fun e' h1' h2' ↦ (Hent e' h1' h2'.le b w c).2⟩
  refine ⟨E, fun δ c ↦ ⟨?_, ?_⟩⟩
  · exact norm_apply_le_blockPairSum_of_single (towerIndex L N K m) _ c
      (fun b w hb ↦ fderiv_towerNewCoordC_single_apply_eq_zero isContourChoice_contourFamily U
        hmK Z b w c hb) (fun b w ↦ (E b w c).1) δ
  · refine (norm_apply_le_blockPairSum_of_single (towerIndex L N K m) _ c
      (β := C₃ * ((L : ℝ) ^ (K - m) * Γ * ‖Z‖) *
        ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) * Γ)))
      (fun b w hb ↦ ?_) (fun b w ↦ (E b w c).2.trans_eq (by ring)) δ).trans_eq (by ring)
    rw [show (fderiv ℂ (towerNewCoordC contourFamily U m) Z -
        fderiv ℂ (towerNewCoordC contourFamily U m) 0) (Pi.single b w) c =
        fderiv ℂ (towerNewCoordC contourFamily U m) Z (Pi.single b w) c -
          fderiv ℂ (towerNewCoordC contourFamily U m) 0 (Pi.single b w) c from rfl,
      fderiv_towerNewCoordC_single_apply_eq_zero isContourChoice_contourFamily U hmK Z b w c hb,
      fderiv_towerNewCoordC_single_apply_eq_zero isContourChoice_contourFamily U hmK 0 b w c hb,
      sub_zero]

end LatticeGauge
