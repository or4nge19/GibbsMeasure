/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeComplexMarks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowAccumulatedDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantInput

/-!
# The per-polymer bound of the accumulated determinant on the sup balls of the flow

QED3.tex 31a47c5 eq:interacting-P-bound (l.17982–17985): `|𝔓_j(X, C)| ≤ 2 C_d M³ e^{-κ d_M(X)}`
for `d_M(X) ≥ 1`, proved from eq:interacting-determinant-input (l.17951–17955) along the recursion
eq:interacting-P-recursion (l.17957–17962) by the reblocking estimate (l.17971–17981), for `C` in
the level spaces `𝔛_j`, which the scaling `C ↦ C_L` maps into each other (l.17968–17969). The
mixed logarithm uses it at the stop level at the complex marked field `𝒞(t)` (l.19001).

* `mul_norm_connectionScale_fst_lt`: the connection scaling `C ↦ C_L` maps the sup ball of radius
  `R` at level `j + 1` into the sup ball of the same radius at level `j`.
* `exists_fermionThreshold_norm_accumulatedDeterminant_le_of_ball`: eq:interacting-P-bound at every
  level `j ≤ k` of the flow on a family of sup balls inside the balls of the determinant input and
  closed under the scaling, the input discharged.
* `le_of_mul_rpow_eq_of_le`: an elementary comparison of the level charges.
* `exists_fermionThreshold_norm_accumulatedDeterminant_markedField_le`: eq:interacting-P-bound at
  the stop level at the marked field with independent complex marks on the polydisc.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section PolymerBound

/-- **The connection scaling maps a sup ball into the sup ball of the same radius one level
down** (QED3.tex 31a47c5 l.17968–17969, `C_L ∈ 𝔛_j` for `C ∈ 𝔛_{j+1}`, in the sup clause; in link
variables on the fine sites `C_L = L^{1/2} C` read through `siteCast`, eq:rg-connection-scaling):
for `s ≥ 0`, if `L s ‖ζ.1 l‖ < R` on every link, then `s ‖(ζ_L).1 l‖ < R` on every link. -/
theorem mul_norm_connectionScale_fst_lt {ι : Type*} (L n N' : ℕ)
    [NeZero L] {s R : ℝ} (hs : 0 ≤ s)
    (ζ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) ×
      (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ))
    (hζ : ∀ l, (L : ℝ) * s * ‖ζ.1 l‖ < R) (l : LatticeLink (ι → ZMod (n * (L * N'))) ι) :
    s * ‖(connectionScale L n N' ζ).1 l‖ < R := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hsq : (L : ℝ) ^ (1 / 2 : ℝ) ≤ L := Real.rpow_le_self_of_one_le hL1 (by norm_num)
  have hsq0 : (0 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have key : ∀ w : ℝ, 0 ≤ w → (L : ℝ) * s * w < R → s * ((L : ℝ) ^ (1 / 2 : ℝ) * w) < R :=
    fun w hw h ↦ lt_of_le_of_lt (by
      calc s * ((L : ℝ) ^ (1 / 2 : ℝ) * w) = (L : ℝ) ^ (1 / 2 : ℝ) * (s * w) := by ring
        _ ≤ (L : ℝ) * (s * w) := mul_le_mul_of_nonneg_right hsq (mul_nonneg hs hw)
        _ = (L : ℝ) * s * w := by ring) h
  simp only [connectionScale]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsq0]
  exact key _ (norm_nonneg _) (hζ _)

/-- Label RV133-f. eq:interacting-P-bound ON SUP BALLS, THE INPUT DISCHARGED. QED3.tex 31a47c5
l.17982–17985 with l.17976–17978: under L(κ − κ₀ − 1) ≥ κ and c_rb L³ e^{−[L(κ−κ₀−1)−κ]} ≤ 1/2 (c_rb
= 54 K_pol, l.20875–20876), ‖𝔓_j(X, C)‖ ≤ 2C_d M³ e^{−κ d_M(X)} for d_M(X) ≥ 1, at every level j ≤ k
of the flow, the level-zero step with the same constants (l.17986–17989). GENERALISATION in the
domain: C in a sup ball L^j|C|_∞ < rad_j, any radii with rad_j ≤ e_j^{−1+ε} and rad_{j+1} ≤ rad_j
below k; at rad_j = e_j^{−1+ε}, e_j ≤ 1, the ball contains 𝔛_j (l.8728–8730), whose first-difference
clause is not used. At the marked field: C = 𝒞(t) = Σ_{c∈F} t_c ĉ_c at the stop, independent complex
marks with ‖t_c‖ ≤ τ, τ√h C_β < e_*^{3ε} (the polydisc of l.17927–17928 for a finite set F of
cells), the cell copies at an admitted placement (l.17135–17138): the form used at l.19001. WEAKER:
real characters; the carrier's cornered cubes. NOT IDENTIFIED: C_d = determinantCalibConst C^F
C_P^ph γ_w M; the existential a and ē₀. NOT STATED of l.17963–17965: analyticity of 𝔓_j(X, ·) on
𝔛_j. HYPOTHESES THAT ARE NOT THE PRINT'S: e_* ≤ 1, ε ≤ 1, η ≤ 1, one bound B. GENERALISATION:
per-level masses 0 ≤ m_j ≤ L^{−j} (the flow's is the constant bare mass). BINDER ORDER: ρ, L, ε,
α_h; ∃ a; ∀ κ with the two rate conditions; ∃ ē₀; ∀ C^F, C_P^ph, γ_w; ∀ m, T, K, k and the level
data; ∀ m_j, e_j, α_χ; the radii or, at the marked field, ∀ β, z, η, r, B; ∀ p, v; ∀ F; ∀ τ, h, e,
e_*; the level charges; ∀ t; then ∀ X. a and ē₀ do not depend on the torus, the levels, the probe,
the placement, the cells, the marks or the polymer; κ before ē₀ is the print's order (l.20877–20880,
l.21146–21148).

**eq:interacting-P-bound on the sup balls of the flow, the determinant input discharged**
(QED3.tex 31a47c5 l.17982–17985 with its proof l.17971–17981, eq:interacting-determinant-input
l.17951–17955 and eq:interacting-P-recursion l.17957–17962), a THEOREM: no premise is another
statement's conclusion. WEAKER than the print, said first: the level spaces are sup balls (the
first-difference clause of `𝔛_j`, l.8728–8731, is not used); real characters, on the carrier's
cornered convention, `C_d = determinantCalibConst C^F C_P^ph γ_w M` (l.8271–8274 at `b = 1`); the
rate `κ` is bound BEFORE the charge ceiling `ē₀` (the ceiling of the input depends on the rate);
the threshold constant `a` and `ē₀` are existential (that the print's frame implies them is not
shown). STRONGER than the print: any radii `rad_j` with `rad_j ≤ e_j^{-1+ε}` (the ball of the
input) and `rad_{j+1} ≤ rad_j` (the scaling closure) below `k`; at the printed radii
`rad_j = e_j^{-1+ε}`, `e_j = L^{-(k-j)/2} e_*` (l.17939–17940), the balls contain the sup clause
`e_j^{-1+2ε}` of `𝔛_j` when `e_j ≤ 1`. With the printed rate conditions `L(κ - κ₀ - 1) ≥ κ` and
`c_rb L³ e^{-[L(κ-κ₀-1)-κ]} ≤ 1/2` (l.17977–17979), on the sides `K'_j = chamberFlowSide L m T K j`
below the stop, per-level masses `0 ≤ m_j ≤ L^{-j}`, charges `0 < e_j ≤ ē₀` and real characters:
`‖𝔓_j(X, C)‖ ≤ 2 C_d M³ e^{-κ d_M(X)}` for `j ≤ k`, `d_M(X) ≥ 1` and `L^j |C|_∞ < rad_j`. Proof:
`Extraction.norm_accumulatedDeterminant_le_of_le` (the per-level form of
`norm_accumulatedDeterminant_flow_le`, whose mass is one `m₀` at every level), with the input at
every level `j < k` from `exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball` (`K'_j` odd
and at least `13` from the side data), the scaling closure from `mul_norm_connectionScale_fst_lt`
and the reblocking discharged as in `norm_accumulatedDeterminant_flow_le`. BINDER ORDER: `ρ, L, ε,
α_h`; `∃ a`; `∀ κ` with the two rate conditions; `∃ ē₀`; `∀ C^F C_P^ph γ_w`; `∀ m T K k` with the
side data; `∀ m_j e_j α_χ`; `∀ rad`; `C_d`; `∀ j X C`: `a` and `ē₀` are uniform in the torus, the
levels, the radii, the polymer and the field. -/
theorem exists_fermionThreshold_norm_accumulatedDeterminant_le_of_ball {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ rad : ℕ → ℝ, (∀ j < k, rad j ≤ ej j ^ (-1 + ε) ∧ rad (j + 1) ≤ rad j) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ j ≤ k, ∀ (X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K j)))
        (A : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ),
      (∀ l, ((L ^ j : ℕ) : ℝ) * ‖A l‖ < rad j) →
      1 ≤ Polymer.size (L * chamberFlowSide L m T K j) X →
      ‖accumulatedDeterminant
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
          j X A‖ ≤
        2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
          Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K j) X)) := by
  obtain ⟨_, -, a', ha', -, P⟩ :=
    exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball hρ hρ1 L hL (by omega) hε hαh0
      hαh1
  refine ⟨a', ha', fun κ hκL hrate ↦ ?_⟩
  have hκ : 0 ≤ κ := by
    by_contra hneg
    have hd0 : 0 ≤ decay₀ := by
      rw [Polymer.decay₀]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have h1 : κ - decay₀ - 1 ≤ 0 := by linarith [not_le.1 hneg]
    have h2 := mul_le_mul_of_nonpos_right hL1 h1
    linarith [not_le.1 hneg]
  obtain ⟨ē₀, hē₀, P⟩ := P κ hκ (κ + 2) le_rfl
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata rad
    hrad Cd hCd ↦ ?_⟩
  have hκ₀ := Extraction.decay₀_le_of_le_mul hκL
  have hside : ∀ j < k, chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) :=
    fun j hj ↦ chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2
  have hK' : ∀ j < k, Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j := by
    intro j hj
    have h1 := (hlev j hj).1
    have h2 := (hlev j hj).2
    unfold chamberFlowSide
    refine ⟨hL.pow, ?_⟩
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (T + (K - j) - m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : 0 ≤ Cd * ((L ^ m : ℕ) : ℝ) ^ 3 := by
    rw [hCd]
    exact mul_nonneg (determinantCalibConst_nonneg _ _ (Nat.cast_nonneg _)) (by positivity)
  refine Extraction.norm_accumulatedDeterminant_le_of_le
    (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
    (A := fun j ↦ LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
    _ _ _ _ (fun j ↦ Polymer.size (L * chamberFlowSide L m T K j))
    (fun j ↦ {A | ∀ l, ((L ^ j : ℕ) : ℝ) * ‖A l‖ ≤ ej j ^ (-1 + ε)})
    (fun j ↦ {A | ∀ l, ((L ^ j : ℕ) : ℝ) * ‖A l‖ < rad j})
    (Λ := L * (κ - decay₀ - 1)) (c := Polymer.sizeConst * Polymer.count₀ * L ^ 3) hB hκL
    hrate k ?hG0 ?h𝔛G ?hscale (fun j _ X _ ↦ Polymer.size_nonneg X) ?hEd ?hrb ?hfib
  case hG0 =>
    intro j hj
    simp only [Set.mem_ofPred_eq]
    intro l
    rw [Pi.zero_apply, norm_zero, mul_zero]
    exact Real.rpow_nonneg (hdata j hj).2.2.1.le _
  case h𝔛G =>
    intro j hj A hA
    simp only [Set.mem_ofPred_eq] at hA ⊢
    exact fun l ↦ (hA l).le.trans (hrad j hj).1
  case hscale =>
    intro j hj a ha
    simp only [dite_eq_left (hside j hj)]
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro l
    refine mul_norm_connectionScale_fst_lt L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      (Nat.cast_nonneg _) _ (fun l' ↦ ?_) l
    have h := ha (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) (hside j hj)))
      (Equiv.refl (Fin 3)) l')
    have hc : ((L ^ (j + 1) : ℕ) : ℝ) = (L : ℝ) * ((L ^ j : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hc] at h
    exact h.trans_le (hrad j hj).2
  case hEd =>
    intro j hj X hX A hA
    obtain ⟨hm0, hm1, he0, he₀, hχ⟩ := hdata j hj
    rw [hCd]
    exact P CF CPph γw hγw hCF (L ^ m) (chamberFlowSide L m T K j) hLM hoddM h4 hthr
      (hK' j hj).1 (hK' j hj).2 j (mj j) hm0 hm1 (ej j) he0 he₀ A hA (αχ j) hχ X
      (mem_connectedPolymers.1 hX)
  case hrb =>
    intro j hj Y _
    have h := sum_exp_neg_mul_size_map_siteCast_le (hside j hj) Y
      (connectedPolymers (L * chamberFlowSide L m T K j)) (fun X hX ↦ mem_connectedPolymers.1 hX)
      hκ₀
    simp only [neg_mul] at h
    simpa only [dite_eq_left (hside j hj)] using h
  case hfib =>
    intro j hj Y hY X hX hXY
    simp only [dite_eq_left (hside j hj)] at hXY
    have h := Polymer.mul_size_coarse_le (mem_connectedPolymers.1 hX)
    rw [← size_map_siteCast (hside j hj), hXY] at h
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) (sub_nonneg.2 hY)]

/-- **An elementary comparison of the level charges** (QED3.tex 31a47c5 l.17939–17940,
`e_j = L^{-i/2} e_*`): for `L ≥ 1`, `x ≥ 0`, `b ≤ a`, `x L^a = e` and `y L^b = e` give `x ≤ y`. -/
theorem le_of_mul_rpow_eq_of_le {L a b x y e : ℝ} (hL : 1 ≤ L) (hx : 0 ≤ x) (hba : b ≤ a)
    (hxa : x * L ^ a = e) (hyb : y * L ^ b = e) : x ≤ y := by
  have hpb : 0 < L ^ b := Real.rpow_pos_of_pos (by linarith) _
  refine le_of_mul_le_mul_right ?_ hpb
  calc x * L ^ b ≤ x * L ^ a :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hba) hx
    _ = y * L ^ b := hxa.trans hyb.symm

/-- Label RV133-f. eq:interacting-P-bound ON SUP BALLS, THE INPUT DISCHARGED. QED3.tex 31a47c5
l.17982–17985 with l.17976–17978: under L(κ − κ₀ − 1) ≥ κ and c_rb L³ e^{−[L(κ−κ₀−1)−κ]} ≤ 1/2 (c_rb
= 54 K_pol, l.20875–20876), ‖𝔓_j(X, C)‖ ≤ 2C_d M³ e^{−κ d_M(X)} for d_M(X) ≥ 1, at every level j ≤ k
of the flow, the level-zero step with the same constants (l.17986–17989). GENERALISATION in the
domain: C in a sup ball L^j|C|_∞ < rad_j, any radii with rad_j ≤ e_j^{−1+ε} and rad_{j+1} ≤ rad_j
below k; at rad_j = e_j^{−1+ε}, e_j ≤ 1, the ball contains 𝔛_j (l.8728–8730), whose first-difference
clause is not used. At the marked field: C = 𝒞(t) = Σ_{c∈F} t_c ĉ_c at the stop, independent complex
marks with ‖t_c‖ ≤ τ, τ√h C_β < e_*^{3ε} (the polydisc of l.17927–17928 for a finite set F of
cells), the cell copies at an admitted placement (l.17135–17138): the form used at l.19001. WEAKER:
real characters; the carrier's cornered cubes. NOT IDENTIFIED: C_d = determinantCalibConst C^F
C_P^ph γ_w M; the existential a and ē₀. NOT STATED of l.17963–17965: analyticity of 𝔓_j(X, ·) on
𝔛_j. HYPOTHESES THAT ARE NOT THE PRINT'S: e_* ≤ 1, ε ≤ 1, η ≤ 1, one bound B. GENERALISATION:
per-level masses 0 ≤ m_j ≤ L^{−j} (the flow's is the constant bare mass). BINDER ORDER: ρ, L, ε,
α_h; ∃ a; ∀ κ with the two rate conditions; ∃ ē₀; ∀ C^F, C_P^ph, γ_w; ∀ m, T, K, k and the level
data; ∀ m_j, e_j, α_χ; the radii or, at the marked field, ∀ β, z, η, r, B; ∀ p, v; ∀ F; ∀ τ, h, e,
e_*; the level charges; ∀ t; then ∀ X. a and ē₀ do not depend on the torus, the levels, the probe,
the placement, the cells, the marks or the polymer; κ before ē₀ is the print's order (l.20877–20880,
l.21146–21148).

**eq:interacting-P-bound at the complex marked field** (QED3.tex 31a47c5 l.17982–17985 at the
stop level, as used for the components at l.19001; the marked connection
eq:interacting-marked-connections l.17154–17158 with independent complex marks on the polydisc
l.17926–17928, at an admitted placement l.17133–17138), a THEOREM: no premise is another
statement's conclusion. WEAKER than the print, said first: as
`exists_fermionThreshold_norm_accumulatedDeterminant_le_of_ball` (sup balls; real characters; the
existential `a` and `ē₀`); `‖t_c‖ ≤ τ` on `F` with
`τ √h C_β < e_*^{3ε}` for the polydisc `|t_c| < t_x^+` (l.17926–17927) of the finite family `F`;
`e_* ≤ 1`, `ε ≤ 1`; one bound `B` of the first and second partials,
`C_β = 2 √h (1 + h + 3h²) B`; `η ≤ 1` a hypothesis (the print's `η = L^{-N}`). At the stop field
`𝒞(t) = ∑_{c ∈ F} t_c ĉ_c`, `ĉ_c = e⁻¹ L^{-k/2} S_c` (`S_c` the periodized source of the copy
`referenceCellForm p η v β c`, `n = L p`), for every polymer `X` with `d_M(X) ≥ 1`:
`‖𝔓_k(X, 𝒞(t))‖ ≤ 2 C_d M³ e^{-κ d_M(X)}`. Proof: the stop clause of
`stopClauses_norm_sum_mul_periodizedSource_referenceCellForm` puts `𝒞(t)` in the ball
`L^k |·|_∞ < e_*^{-1+3ε} ≤ e_*^{-1+ε}`, and
`exists_fermionThreshold_norm_accumulatedDeterminant_le_of_ball` at the printed radii
`rad_j = e_j^{-1+ε}` below `k` and `rad_k = e_*^{-1+ε}` (monotone by `le_of_mul_rpow_eq_of_le`).
BINDER ORDER: as that statement up to `C_d`; then `∀ β z η r B`; `∀ p v` with `n = L p` and the
placement; `∀ F`; `∀ τ h e e_*`; `∀ t`; `∀ X`: `a` and `ē₀` are uniform in the cells, the marks,
the placement, the torus, the levels and the polymer. -/
theorem exists_fermionThreshold_norm_accumulatedDeterminant_markedField_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ t : (Fin 3 → ℕ) → ℂ, (∀ c ∈ F, ‖t c‖ ≤ τ) →
      ∀ X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)),
      1 ≤ Polymer.size (L * chamberFlowSide L m T K k) X →
      ‖accumulatedDeterminant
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
          k X (fun l ↦ ∑ c ∈ F, t c * ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
              (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))‖ ≤
        2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
          Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X)) := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_accumulatedDeterminant_le_of_ball hρ hρ1 L hL hL5 hε hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah
    hpoly hej t ht X hX ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hz : -1 + ε ≤ 0 := by linarith
  have hej_le : ∀ j < k, ej j ≤ es := fun j hj ↦
    le_of_mul_rpow_eq_of_le (b := 0) hL1 (hdata j hj).2.2.1.le (by positivity) (hej j hj)
      (by rw [Real.rpow_zero, mul_one])
  have hmono : ∀ j, j + 1 < k → ej j ≤ ej (j + 1) := fun j hj1 ↦
    le_of_mul_rpow_eq_of_le hL1 (hdata j (by omega)).2.2.1.le
      (div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by norm_num))
      (hej j (by omega)) (hej (j + 1) hj1)
  have hrad : ∀ j < k,
      (fun i ↦ if i < k then ej i ^ (-1 + ε) else es ^ (-1 + ε)) j ≤ ej j ^ (-1 + ε) ∧
      (fun i ↦ if i < k then ej i ^ (-1 + ε) else es ^ (-1 + ε)) (j + 1) ≤
        (fun i ↦ if i < k then ej i ^ (-1 + ε) else es ^ (-1 + ε)) j := by
    intro j hj
    simp only [ite_eq_left hj]
    refine ⟨le_rfl, ?_⟩
    by_cases hj1 : j + 1 < k
    · rw [ite_eq_left hj1]
      exact Real.rpow_le_rpow_of_nonpos (hdata j hj).2.2.1 (hmono j hj1) hz
    · rw [ite_eq_right hj1]
      exact Real.rpow_le_rpow_of_nonpos (hdata j hj).2.2.1 (hej_le j hj) hz
  have hrk : (fun i ↦ if i < k then ej i ^ (-1 + ε) else es ^ (-1 + ε)) k = es ^ (-1 + ε) :=
    ite_eq_right (lt_irrefl k)
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hh : 0 < h := by
    have h1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hN
    nlinarith
  have hCβ : 0 ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
      (by nlinarith [sq_nonneg h])) hB.le
  have hcl := (stopClauses_norm_sum_mul_periodizedSource_referenceCellForm (N := L ^ k) hp hη
    hη1 he hN hB hr hτ hβ hβz hB₁ hB₂ hah v hadm F hF t ht _ (fun l ↦ rfl)).2
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata
    (fun i ↦ if i < k then ej i ^ (-1 + ε) else es ^ (-1 + ε)) hrad Cd hCd k le_rfl X _
    (fun l ↦ ((lt_rpow_neg_one_add_of_mul_le he hes0 hesh hτ hCβ (hcl l) hpoly).trans_le
      (Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith))).trans_eq hrk.symm) hX

end PolymerBound

end AbelianGauge
