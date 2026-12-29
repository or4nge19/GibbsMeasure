/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopSource
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The probe gain at the stop for the periodized source of one copy

eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18200–18206, proof l.18240–18339) at the stop
level as ONE statement whose hypotheses are data: eq:interacting-determinant-input
(l.17951–17955) is discharged at the printed `C_d` (l.8271–8274) and the two stop clauses and
the stop box of eq:interacting-external-probe-bound (l.17253–17255, l.17214–17216,
l.17230–17231) at the carrier's one-copy stop probe `ĉ = e⁻¹ L^{-k/2} S`, `S` the periodized
bond source (`periodizedSource`) of a smooth two-form supported in a sup-norm cube
(l.17143–17147, l.17186–17187, l.17223–17228).

WEAKER than the print, said first: ONE copy (the first cell; the cell copies `ĉ_c`, their wall
maps and the marks `t_c` of l.17143–17152 are not used); the two clauses separately (the first
two norms of `|a(t)|_ext` only, the Hölder part unused, `6 B η^{3/2}` for the printed
`2 a_s^{3/2} |β|_{C²}` of l.17205–17207); the separation `2 (r + 5η/2) < n η` of the periodic
copies is a hypothesis (the print derives it from the placement condition l.17135–17138 and
l.17232–17234); the rate `κ` is bound before the charge ceiling `ē₀`; real characters; the
existential constants `a`, `ē₀` (the standing frame; that the print's frame implies them is not
shown); `e_* ≤ 1`, `ε ≤ 1/2`; one bound `B` of the first and second partial derivatives in
place of `|β|_{C³}`; a buffered side `D ≥ 2r + 4η`.

* `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_source`: the composition.
* `exists_abs_partialDeriv_le`: a smooth compactly supported two-form has bounded first partial
  derivatives.
* `exists_smoothForm_periodizedSource_ne_zero`: a smooth two-form supported in the cube of radius
  `η/4` whose periodized source does not vanish at the link `(0, e_1)`.
* `exists_probeGain_stop_source_witness`: every hypothesis of the composition holds jointly at
  that source, at every stop level `k` (also `k ≥ 1`), `K = k + 1`, with `ĉ ≠ 0`, a mark `t ≠ 0`
  and the printed `C_β = 2 √h (1 + h + 3h²) B` at `h = 1`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section StopComposition

/-- Label RV133-c. eq:interacting-P-probe-gain AT ONE CELL COPY, THE 𝔓 SUM ONLY. QED3.tex 31a47c5
l.18204–18206 on the open disc |t|·√h·C_β < e_*^{3ε} (t_x^+, l.17923): ‖Σ_X 𝔓_*(X, tĉ_c)‖ ≤ C_fr
e_*^{−2ε}|t|² + B_wr with C_fr, B_wr of l.18176–18179 at D ≥ 2r + 4η for D_β^buf (D_β = 2r,
l.15869–15870, l.16140–16142; the print's value 2r + 4 is admitted at η ≤ 1), p_β = (D/a_* + 2M +
4)³, K_pol = count₀, r_* = L·K′_k; and the same bound for the level sum of l.17999. NOT STATED of
prop:interacting-one-cell: ℓ₀ = Σ𝔓 + g_D^0 and N₀ = e^{ℓ₀} (l.18197–18198); analyticity (l.18200);
that ℓ₀ does not depend on c and on the placement, is even, and is real on the real axis
(l.18200–18202) — here only the constants are the same for every cell, placement and cell side;
g_D^0, B₁, B₀ (l.18207); w_c (l.18210–18215). WEAKER: the two clauses of
eq:interacting-external-probe-bound are proved separately, without the Hölder term and with 6 for 2
in the first-difference clause (the sum bound of l.17254 is not compiled); real characters.
HYPOTHESES THAT ARE NOT THE PRINT'S: the periodic separation 2(r + 5η/2) < nη (it follows from an
admitted placement and η ≤ 1 by separations_of_admittedPlacement, not applied here); the placement
v, the cell side pη/2 and the cell c are free; e_* ≤ 1; ε ≤ 1/2. GENERALISATION: one bound B of the
first and second partials (the print's |β|_{C³} is one); per-level masses 0 ≤ m_j ≤ L^{−j} (the
flow's is the constant bare mass). NOT IDENTIFIED: the existential a and ē₀ with the print's frame.
BINDER ORDER: ρ, L, ε, α_h; ∃ a; ∀ κ with κ ≤ L(κ − κ₀ − 1); ∃ ē₀; ∀ C^F, C_P^ph, γ_w; ∀ m, T, K, k
and the level data; ∀ m_j, e_j, α_χ; C_d; ∀ β, z, η, r, B; ∀ p, v, c; ∀ ĉ and the stop letters; ∀ t;
∀ A. κ before ē₀ is the print's order (l.20877–20880, l.21146–21148).

**eq:interacting-P-probe-gain at the stop for the periodized source of one copy** (QED3.tex
31a47c5 l.18200–18206 with its proof l.18240–18339, eq:interacting-determinant-input
l.17951–17955 and eq:interacting-external-probe-bound l.17253–17255), a THEOREM: no premise is
another statement's conclusion. WEAKER than the print, said first: one copy (the first cell; no
wall map, no mark `t_c`, l.17143–17152); the two clauses separately, the Hölder part unused,
`6 B η^{3/2}` for `2 a_s^{3/2} |β|_{C²}` (l.17205–17207); the separation `2 (r + 5η/2) < n η` a
hypothesis (the print: l.17135–17138, l.17232–17234);
real characters; the existential `a`, `ē₀` (that the print's frame implies them is not shown);
`e_* ≤ 1`, `ε ≤ 1/2`. NOT THE PRINT'S, named: the separation; one bound `B > 0` of the first and
second partial derivatives of every component of `g` (`C_β = 2 √h (1 + h + 3h²) B`, l.17194, with
`B` for `|β|_{C³}`); `D ≥ 2r + 4η` (the print's `D_β^buf = D_β + 4`, l.17132, qualifies at
`η ≤ 1`); the stop probe given by the equation `ĉ(l) = e⁻¹ L^{-k/2} S(l)` with `η L^k = a_*`
(the units of l.17186, l.17223–17228). The other data hypotheses are those of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib` (the rate condition
l.17977, the side data, the level masses, charges and real characters, `a_* ∈ {h/L, h/L²}`),
except two that are derived here: `e_* ≤ e √h` (from `e_* = e √a_*` and `a_* ≤ h`) and
`K'_j` odd and at least `13` (`K'_j = L^{T + (K - j) - m - 1}` with exponent at least `2` by the
level data, `L` odd, `L ≥ 5`). BINDER ORDER: `ρ, L, ε, α_h`; `∃ a`; `∀ κ` (the rate); `∃ ē₀`;
`∀ C^F C_P^ph γ_w`; `∀ m T K k` with the side data; `∀ m_j e_j α_χ`; `C_d`; `∀ g z η r B` (the
source); `∀ ĉ a_j a_* e_* h C_β D e`; `∀ t`; `∀ A`. So `a` depends on `ρ, L, ε, α_h` only and
`ē₀` also on `κ`; both are uniform in the levels, the torus, the source, the charges and the mark.
Then both bounds of the stop form hold with the printed `C_fr` and `B_wr`. Proof: the stop form
with the determinant input discharged, with the two clauses from
`stopClauses_mul_periodizedSource` (`G = e⁻¹ L^{-k/2} · 6 B η √η`), the box from
`forall_val_sub_le_of_mul_periodizedSource` (side `⌊2R/η⌋ + 1`, `R = r + 3η/2`), the ratio
`w / (L^k M) ≤ D / (M a_*)` from `cast_floor_add_one_mul_le` and `cast_div_pow_mul_le_of_mul_le`,
and `η L^k ≤ h` from `a_* ∈ {h/L, h/L²}`. The witness `exists_probeGain_stop_source_witness` gives
every hypothesis jointly at a source with `ĉ ≠ 0`. -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_source {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      k ≤ K → m + 1 ≤ T + (K - k) →
      ∀ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → 0 ≤ r →
      0 < B → (∀ μ ν, ContDiff ℝ ∞ (g μ ν)) → (∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (g μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (g μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (aj : ℕ → ℝ) (as es h Cβ D e : ℝ), 0 < h → 0 < e →
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η g
          (LatticeLink.equivCubicalCell l)) →
      η * ((L ^ k : ℕ) : ℝ) = as → (as = h / L ∨ as = h / L ^ 2) → es = e * √as → es ≤ 1 →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 * η ≤ D →
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ t : ℂ, ‖t‖ * (√h * Cβ) < es ^ (3 * ε) →
      ∀ A : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
        (Fin 3) → ℂ,
      (∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
        ((fun l : LatticeLink
            (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
          A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
            (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
          0)).1) →
      A k = (fun l ↦ t * (ĉ l : ℂ)) →
      ‖∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
              else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
              (ej j) (αχ j))
            k X (A k)‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) ∧
      ‖∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K j),
          externalDeterminant
            (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j)
              (αχ j)) X (A j)‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib hρ hρ1 L hL hL5 hε
      hε2 hαh0 hαh1
  refine ⟨a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata
    Cd hCd g z η r B hη hr hB hg hgz hB₁ hB₂ hsep ĉ aj as es h Cβ D e hh he hĉ has hash hese
    hes1 hCβ hD haj hside t ht A hA hAk ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hL0 k
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have has0 : 0 < as := by
    rw [← has]
    exact mul_pos hη hLk
  have hash' : as ≤ h := by
    rcases hash with rfl | rfl
    · exact div_le_self hh.le hL1
    · exact div_le_self hh.le (one_le_pow₀ hL1)
  have hes0 : 0 < es := by
    rw [hese]
    exact mul_pos he (Real.sqrt_pos.2 has0)
  have hesh : es ≤ e * √h := by
    rw [hese]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hash') he.le
  have hK' : ∀ j < k, Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j := by
    intro j hj
    obtain ⟨h1, h2⟩ := hlev j hj
    unfold chamberFlowSide
    refine ⟨hL.pow, ?_⟩
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (T + (K - j) - m - 1) := Nat.pow_le_pow_right hL0 (by omega)
  have hCβ0 : 0 ≤ Cβ := by
    rw [hCβ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity)).le) hB.le
  obtain ⟨hdiff, hG, hG2, hsup⟩ := stopClauses_mul_periodizedSource (N := L ^ k) hη he
    (pow_pos hL0 k) hB hg hgz hB₁ hB₂ hsep (has.trans_le hash') ĉ hĉ
  have hbox := forall_val_sub_le_of_mul_periodizedSource
    (n := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) hη hgz (e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹)
  have hw := cast_div_pow_mul_le_of_mul_le (L := L) (M := L ^ m) (k := k) hL0 (pow_pos hL0 m) hη
    (by exact_mod_cast has) ((cast_floor_add_one_mul_le hη hr).trans hD)
  have hD0 : 0 ≤ D := by linarith
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev hK' mj ej αχ hdata Cd hCd ĉ
    _ _ _ hdiff hG (fun x μ hx ν ↦ hbox x μ (by rwa [hĉ, hĉ] at hx) ν) aj as es h Cβ D e has0
    hes0 hh hD0 he hCβ0 hash hese hesh hes1 (by rw [hCβ]; exact hG2)
    (fun l ↦ by rw [hCβ]; exact hsup l) hw haj hside t ht A hA hAk

end StopComposition

section SourceWitness

/-- **Witness for the first-derivative bound**: every smooth compactly supported two-form has
bounded first partial derivatives (the companion of `exists_abs_partialDeriv_partialDeriv_le`). -/
theorem exists_abs_partialDeriv_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    ∃ B, ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B := by
  have hk : ∀ k : Fin 3 × Fin 3 × Fin 3, ∃ C, ∀ y,
      ‖partialDeriv k.1 (β k.2.1 k.2.2) y‖ ≤ C := fun k ↦ by
    have h := contDiff_hasCompactSupport_partialDeriv k.1 _ (hβ k.2.1 k.2.2)
    exact h.1.continuous.bounded_above_of_compact_support h.2
  choose C hC using hk
  refine ⟨∑ k, C k, fun a μ ν y ↦ ?_⟩
  have h := hC (a, μ, ν) y
  rw [Real.norm_eq_abs] at h
  exact h.trans (Finset.single_le_sum (f := C) (fun k _ ↦ (norm_nonneg _).trans (hC k 0))
    (Finset.mem_univ _))

/-- **A smooth two-form with a nonvanishing periodized source** (QED3.tex 31a47c5 l.17128–17129,
`β` real and nonzero): on `(ℤ/n)³` with `n ≥ 4`, for every `η > 0` the two-form with
`g_{01} = φ`, `φ` a smooth bump at `z = η e_1/2 + η e_0/2` with radii `η/8` and `η/4`, and the
other components `0`, is smooth, vanishes off the cube `‖y - z‖ ≤ η/4`, has `g_{01}(z) ≠ 0`, and
its periodized source at the link `(0, e_1)` is `-√η (J_η φ)(z) / η ≠ 0` (one copy; the lower
half of the centred difference misses the support of `φ`). -/
theorem exists_smoothForm_periodizedSource_ne_zero {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace), (∀ μ ν, ContDiff ℝ ∞ (g μ ν)) ∧
      (∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ η / 4) ∧ g 0 1 z ≠ 0 ∧
      periodizedSource (fun _ ↦ n) η g
        (LatticeLink.equivCubicalCell (⟨0, 1⟩ : LatticeLink (Fin 3 → ZMod n) (Fin 3))) ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : ProbeSpace,
      z = latticePoint η 0 + (η / 2) • unitVec 1 + (η / 2) • unitVec 0 := ⟨_, rfl⟩
  let φ : ContDiffBump z := ⟨η / 8, η / 4, by linarith, by linarith⟩
  have hφr : φ.rOut = η / 4 := rfl
  have hφs : ∀ y, φ y ≠ 0 → ‖y - z‖ < η / 4 := fun y hy ↦ by
    have hm : y ∈ Function.support φ := hy
    rwa [φ.support_eq, Metric.mem_ball, dist_eq_norm, hφr] at hm
  have hφz : φ z = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  obtain ⟨g, hgd⟩ : ∃ g : Fin 3 → Fin 3 → ProbeSpace → ℝ,
      ∀ μ ν y, g μ ν y = if μ = 0 ∧ ν = 1 then φ y else 0 := ⟨_, fun _ _ _ ↦ rfl⟩
  have hg : ∀ μ ν, ContDiff ℝ ∞ (g μ ν) := fun μ ν ↦ by
    by_cases h : μ = 0 ∧ ν = 1
    · have e : g μ ν = φ := funext fun y ↦ by rw [hgd, ite_eq_left h]
      rw [e]
      exact φ.contDiff
    · have e : g μ ν = fun _ ↦ 0 := funext fun y ↦ by rw [hgd, ite_eq_right h]
      rw [e]
      exact contDiff_const
  have hgz : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ η / 4 := fun μ ν y hy ↦ by
    rw [hgd] at hy
    by_cases h : μ = 0 ∧ ν = 1
    · rw [ite_eq_left h] at hy
      exact (hφs y hy).le
    · rw [ite_eq_right h] at hy
      exact absurd rfl hy
  have hg01 : g 0 1 = φ := funext fun y ↦ by
    rw [hgd, ite_eq_left (⟨rfl, rfl⟩ : (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1)]
  have hg21 : g 2 1 = fun _ ↦ 0 := funext fun y ↦ by
    rw [hgd, ite_eq_right (show ¬((2 : Fin 3) = 0 ∧ (1 : Fin 3) = 1) by decide)]
  refine ⟨g, z, hg, hgz, by rw [hg01, hφz]; exact one_ne_zero, ?_⟩
  have hfin := finite_support_probeSource hgz hη
  have hsupp : ∀ b : CubicalCell ProbeLattice (Fin 3) 1, probeSource η g b ≠ 0 →
      ‖latticePoint η b.site - z‖ ≤ η / 4 + 3 * η / 2 :=
    fun b hb ↦ norm_latticePoint_sub_le_of_probeSource_ne_zero hgz hη.le hb
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsep : 2 * (η / 4 + 3 * η / 2) < n * η := by nlinarith
  have hsite : (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))).site = 0 := by
    simp [CubicalCell.linkEquiv]
  have hb0 : ‖latticePoint η (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))).site - z‖ ≤
      η / 4 + 3 * η / 2 := by
    rw [hsite, hz]
    have e : latticePoint η 0 - (latticePoint η 0 + (η / 2) • unitVec 1 + (η / 2) • unitVec 0) =
        -((η / 2) • unitVec 1 + (η / 2) • unitVec 0) := by abel
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_unitVec, norm_unitVec, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < η / 2)]
    linarith
  have e1 : LatticeLink.equivCubicalCell (⟨0, 1⟩ : LatticeLink (Fin 3 → ZMod n) (Fin 3)) =
      RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1
        (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))) := by
    have hcell : RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1
        (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))) =
        CubicalCell.linkEquiv (cubicProjHom (fun _ : Fin 3 ↦ n) 0, (1 : Fin 3)) := rfl
    rw [hcell, map_zero]
    exact LatticeLink.equivCubicalCell_apply _
  have hpot : probePotential η g 1 = fun y ↦ -centeredDiff η 0 φ y := by
    funext y
    simp [probePotential, Finset.sum_filter, Fin.sum_univ_three, hg01, hg21, centeredDiff]
  have hJz : 0 < cubeAverage η φ z := by
    have hzero : ∀ w, w ∉ meshCube η → φ (z + w) = 0 := by
      intro w hw
      by_contra h0
      have h1 := hφs _ h0
      rw [add_sub_cancel_left] at h1
      refine hw (Set.mem_univ_pi.2 fun i ↦ ?_)
      have h2 := (norm_le_pi_norm w i).trans h1.le
      rw [Real.norm_eq_abs] at h2
      obtain ⟨h3, h4⟩ := abs_le.1 h2
      constructor <;> linarith
    unfold cubeAverage
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      MeasureTheory.integral_add_left_eq_self (⇑φ) z]
    exact mul_pos (inv_pos.2 (pow_pos hη 3)) φ.integral_pos
  have hJ0 : cubeAverage η φ (latticePoint η 0 + (η / 2) • unitVec 1 - (η / 2) • unitVec 0) =
      0 := by
    unfold cubeAverage
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun w hw ↦ ?_), mul_zero]
    by_contra h0
    have h1 := hφs _ h0
    have h2 := (norm_le_pi_norm
      (latticePoint η 0 + (η / 2) • unitVec 1 - (η / 2) • unitVec 0 + w - z) 0).trans h1.le
    have hc : (latticePoint η 0 + (η / 2) • unitVec 1 - (η / 2) • unitVec 0 + w - z) 0 =
        w 0 - η := by
      rw [hz]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitVec,
        Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
      ring
    rw [hc, Real.norm_eq_abs] at h2
    have hw0 := (Set.mem_univ_pi.1 hw) 0
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    linarith [hw0.2]
  rw [e1, periodizedSource_torusCell_eq hη hfin hsupp hsep hb0, probeSource_link, hpot,
    cubeAverage_neg, cubeAverage_centeredDiff φ.continuous, centeredDiff, ← hz, hJ0, sub_zero]
  exact mul_ne_zero (Real.sqrt_pos.2 hη).ne' (neg_ne_zero.2 (div_ne_zero hJz.ne' hη.ne'))

/-- Label RV133-b. WITNESS OF JOINT SATISFIABILITY, NOT AN APPLICATION. An existence statement: data
that satisfy the hypothesis list of the stop form, typed here a second time; no compiled statement
applies the stop form at this datum, so the compiler does not compare the two lists. The statement
does not say which masses and characters it uses (the proof takes m_j = 0 and α_χ = 0, the trivial
character). NOT WITNESSED: the positive bare mass m̄η and the antiperiodic character π/e_j of the
flow; the size of either side of the bound; the periodized source as the stop probe.

**Every hypothesis of the composition holds jointly at a nonzero source** (witness of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_source`): for odd `L ≥ 5`,
EVERY stop level `k` (so also `k ≥ 1`), threshold constant `a`, rate `κ`, ceiling `ē₀ > 0` and
exponent `ε`, at `C^F = 32 a e^{27(κ+2)}`, `γ_w = 0` (`C_P^ph` free), some `m ≥ 2` with
`M_F(a, C_V, κ + 2) ≤ L^m`, `T = m + 3`, `K = k + 1` (the print's `k_* = K - 1`, l.17117), the
source `g` of `exists_smoothForm_periodizedSource_ne_zero` (`g_{01}(z) ≠ 0`, `r = η/4`,
`η = 1 / (L L^k)`), `B` the larger of the sups of its first and second partials and `1`, `h = 1`,
`a_* = 1/L`, `e = min 1 ē₀`, the printed `C_β = 2 √h (1 + h + 3h²) B = 10 B` at `h = 1`,
`D = 2r + 4η`, the stop probe `ĉ ≠ 0` of the equation, a mark `t ≠ 0`, `m_j = 0`, `α_χ = 0`,
`e_j = e_* L^{-(k-j)/2}`, `a_j = a_* L^{-(k-j)}` and the level family of `t ĉ`: every
hypothesis, the separation included. NOT shown: anything about the size of the two sides of the
bound (no lower bound); that the print's frame implies the hypotheses (the separation from the
placement condition, the existential constants); a source other than this bump. -/
theorem exists_probeGain_stop_source_witness {L : ℕ} [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (k : ℕ) (a κ ē₀ ε : ℝ) (hē₀ : 0 < ē₀) :
    ∃ CF γw : ℝ, 0 ≤ γw ∧ 32 * a * Real.exp (27 * (κ + 2)) ≤ CF ∧
    ∃ m T K : ℕ, K = k + 1 ∧ L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) ∧
      k ≤ K ∧ m + 1 ≤ T + (K - k) ∧
      ∃ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) ∧
      ∃ (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), g 0 1 z ≠ 0 ∧
        0 < η ∧ 0 ≤ r ∧ 0 < B ∧ (∀ μ ν, ContDiff ℝ ∞ (g μ ν)) ∧
        (∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧ (∀ i μ ν y, |partialDeriv i (g μ ν) y| ≤ B) ∧
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (g μ ν)) y| ≤ B) ∧
        2 * (r + 3 * η / 2 + η) <
          ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η ∧
      ∃ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (as es h Cβ D e : ℝ) (t : ℂ), ĉ ≠ 0 ∧ t ≠ 0 ∧ 0 < h ∧ 0 < e ∧
        (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η g
            (LatticeLink.equivCubicalCell l)) ∧
        η * ((L ^ k : ℕ) : ℝ) = as ∧ (as = h / L ∨ as = h / L ^ 2) ∧ es = e * √as ∧ es ≤ 1 ∧
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B ∧ 2 * r + 4 * η ≤ D ∧
        ‖t‖ * (√h * Cβ) < es ^ (3 * ε) ∧
        ∃ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (aj : ℕ → ℝ),
        (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
          ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) ∧
        (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
          ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) ∧
        ∃ A : ∀ j, LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ,
        (∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
              (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2)))
                (Equiv.refl (Fin 3)) l)), 0)).1) ∧
        A k = fun l ↦ t * (ĉ l : ℂ) := by
  obtain ⟨m, hm, hthr⟩ := exists_two_le_le_pow (by omega : 2 ≤ L)
    (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2))
  obtain ⟨h1, h2, h3, -, -, -, -, -⟩ := probeGain_flowSide_data_of_two_le hL hL5 k hm
  have hL0 : 0 < L := NeZero.pos L
  have hlev : ∀ j, j < k → j + 1 ≤ k + 1 ∧ m + 2 ≤ m + 3 + (k + 1 - (j + 1)) :=
    fun j hj ↦ ⟨by omega, by omega⟩
  have hside8 : 31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m (m + 3) (k + 1) k : ℕ) : ℝ) := by
    unfold chamberFlowSide
    have h : m + 3 + (k + 1 - k) - m - 1 = 3 := by omega
    rw [h]
    have h5 : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    have h125 : (L : ℝ) * 5 ^ 3 ≤ (L : ℝ) * (L : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h5 3) (by linarith)
    push_cast
    nlinarith
  have hside : 0 < chamberFlowSide L m (m + 3) (k + 1) k := by
    unfold chamberFlowSide
    exact pow_pos hL0 _
  have hm6 : 6 ≤ L ^ m := by linarith
  have hn6 : 6 ≤ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)) :=
    calc 6 ≤ L ^ m := hm6
      _ ≤ L ^ m * chamberFlowSide L m (m + 3) (k + 1) k := Nat.le_mul_of_pos_right _ hside
      _ ≤ L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k) := Nat.le_mul_of_pos_left _ hL0
      _ ≤ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)) :=
        Nat.le_mul_of_pos_left _ (pow_pos hL0 k)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hL0 k
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = 1 / L / ((L ^ k : ℕ) : ℝ) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηd]
    exact div_pos (one_div_pos.2 hLr) hLk
  have hηas : η * ((L ^ k : ℕ) : ℝ) = 1 / L := by
    rw [hηd, div_mul_cancel₀ _ hLk.ne']
  obtain ⟨g, z, hg, hgz, hgz0, hS⟩ := exists_smoothForm_periodizedSource_ne_zero
    (n := L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)))
    (le_trans (by norm_num) hn6) hη
  have hgc : ∀ μ ν, ContDiff ℝ ∞ (g μ ν) ∧ HasCompactSupport (g μ ν) := fun μ ν ↦
    ⟨hg μ ν, hasCompactSupport_of_norm_sub_le (hgz μ ν)⟩
  obtain ⟨B₁, hB₁⟩ := exists_abs_partialDeriv_le hgc
  obtain ⟨B₂, hB₂⟩ := exists_abs_partialDeriv_partialDeriv_le hgc
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = max (max B₁ B₂) 1 := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBd]
    exact lt_max_of_lt_right one_pos
  have hB₁' : ∀ i μ ν y, |partialDeriv i (g μ ν) y| ≤ B := fun i μ ν y ↦ by
    rw [hBd]
    exact (hB₁ i μ ν y).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB₂' : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (g μ ν)) y| ≤ B :=
    fun i i' μ ν y ↦ by
      rw [hBd]
      exact (hB₂ i i' μ ν y).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hsep : 2 * (η / 4 + 3 * η / 2 + η) <
      ((L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)) : ℕ) : ℝ) * η := by
    have h6 : (6 : ℝ) ≤
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)) : ℕ) : ℝ) := by
      exact_mod_cast hn6
    nlinarith [mul_le_mul_of_nonneg_right h6 hη.le]
  obtain ⟨e, he, he1, hee₀⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ē₀ :=
    ⟨min 1 ē₀, lt_min one_pos hē₀, min_le_left _ _, min_le_right _ _⟩
  have has : (0 : ℝ) < 1 / L := one_div_pos.2 hLr
  have has1 : (1 : ℝ) / L ≤ 1 := (div_le_one hLr).2 hL1
  have hsq1 : √((1 : ℝ) / L) ≤ 1 := (Real.sqrt_le_sqrt has1).trans_eq Real.sqrt_one
  obtain ⟨es, hesd⟩ : ∃ es : ℝ, es = e * √((1 : ℝ) / L) := ⟨_, rfl⟩
  have hes : 0 < es := by
    rw [hesd]
    exact mul_pos he (Real.sqrt_pos.2 has)
  have hese : es ≤ e := by
    rw [hesd]
    exact mul_le_of_le_one_right he.le hsq1
  obtain ⟨Cβ, hCβ⟩ : ∃ Cβ : ℝ, Cβ = 2 * √1 * (1 + 1 + 3 * 1 ^ 2) * B := ⟨_, rfl⟩
  have hX : 0 ≤ √1 * Cβ := by
    rw [hCβ]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hB.le)
  have hpow : 0 < es ^ (3 * ε) := Real.rpow_pos_of_pos hes _
  obtain ⟨tr, htr⟩ : ∃ tr : ℝ, tr = es ^ (3 * ε) / (2 * (√1 * Cβ + 1)) := ⟨_, rfl⟩
  have htv : 0 < tr := by
    rw [htr]
    exact div_pos hpow (by linarith)
  have ht : ‖(tr : ℂ)‖ * (√1 * Cβ) < es ^ (3 * ε) := by
    rw [Complex.norm_real, Real.norm_of_nonneg htv.le, htr, div_mul_eq_mul_div,
      div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos hpow (by linarith : (0 : ℝ) < √1 * Cβ + 2)]
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)))) (Fin 3) → ℝ,
      ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)))
          η g (LatticeLink.equivCubicalCell l) := ⟨_, fun _ ↦ rfl⟩
  have hĉ0 : ĉ ≠ 0 := fun h0 ↦ by
    have h' := hĉ ⟨0, 1⟩
    rw [h0, Pi.zero_apply] at h'
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hS h'.symm
  have hP : ∀ j : ℕ, 1 ≤ (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) := fun j ↦
    Real.one_le_rpow hL1 (by positivity)
  obtain ⟨A, hA, hAk⟩ := exists_levelFamily_eq_rpow_mul L m (m + 3) (k + 1) k hlev
    (fun l ↦ (tr : ℂ) * (ĉ l : ℂ))
  refine ⟨32 * a * Real.exp (27 * (κ + 2)), 0, le_rfl, le_rfl, m, m + 3, k + 1, rfl, h1, h2, h3,
    hthr, Nat.le_succ k, by omega, hlev, hside8, g, z, η, η / 4, B, hgz0, hη, by linarith, hB,
    hg, hgz, hB₁', hB₂', hsep, ĉ, 1 / L, es, 1, Cβ, 2 * (η / 4) + 4 * η, e, tr, hĉ0,
    Complex.ofReal_ne_zero.2 htv.ne', one_pos, he, hĉ, hηas, Or.inl rfl, hesd, hese.trans he1,
    hCβ, le_rfl, ht, fun _ ↦ 0, fun j ↦ es / (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2), fun _ _ ↦ 0,
    fun j ↦ 1 / L / (L : ℝ) ^ (k - j), fun j _ ↦ ⟨le_rfl, by dsimp only; positivity,
      div_pos hes (lt_of_lt_of_le one_pos (hP j)),
      (div_le_self hes.le (hP j)).trans (hese.trans hee₀), fun I ↦ by simp⟩,
    fun j _ ↦ ⟨div_pos has (pow_pos hLr _), div_mul_cancel₀ _ (pow_ne_zero _ hLr.ne'),
      div_mul_cancel₀ _ (lt_of_lt_of_le one_pos (hP j)).ne'⟩, A, hA, ?_⟩
  funext l
  rw [hAk k rfl l]
  simp only [linkCongr_siteCast_rfl, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one,
    one_mul]

end SourceWitness

end AbelianGauge
