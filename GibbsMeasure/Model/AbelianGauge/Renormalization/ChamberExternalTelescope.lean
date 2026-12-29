/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberExternalStepDeterminant

/-!
# The determinant telescope above level zero

QED3.tex 31a47c5 eq:interacting-determinant-telescope (l.17991–17997) with
eq:interacting-P-telescope (l.17998–18000), proof l.18008–18027: dividing the one-step identity
by its zero-field version and using eq:local-determinant-quotient, "the resulting ratio acquires
the factor `exp(-∑_X E_j^det(X, a^{[j]}))` at each step, which proves the first identity by
iteration". Here the levels are data: sides `K'_j` with `K'_j = L K'_{j+1}` (the reference torus's
level family is one instance, `chamberFlowSide` of lane QED-FLOW), charges `q_{j+1} = L^{1/2} q_j`,
characters `α_{j+1} = L^{-1/2} α_j`, the unit-mesh mass `m₀` (`μ_j = L^j m₀`) and connections
`a_j` on `(ℤ/L^j (L M K'_j))³` with `a_j = (a_{j+1})_L` read through the identification of the
step's output torus with the next level's torus.

* `outputSide_eq_of_eq_mul`: the output torus of the level-`j` step is the level-`(j+1)` torus.
* `det_coarseOperatorC_castSide`: the determinant of the coarse operator does not see the name of
  the torus side and of the coarse side.
* `eq_exp_sum_Ico_mul_of_eq_exp_mul`: the telescope of one-step factors.
* `exists_chargeCeiling_levelRatio_eq_exp_sum_mul` (**THEOREM**, the telescope above level zero):
  one charge ceiling and one cube threshold such that
  `det D_1(a_1)/det D_1(0) =
    exp (∑_{1 ≤ j < k} ∑_{X ∈ 𝒫_j} E_j^det(X, a_j)) · det D_k(a_k)/det D_k(0)`
  (`D_j(0)` at the seam `A_χ`), every level `1 ≤ j < k` discharged by
  `exists_chargeCeiling_det_div_det_eq_exp_mul_det_div_det_step`.
* `exists_chargeCeiling_eq_exp_sum_range_mul_of_levelZero` (**REDUCTION** of
  eq:interacting-determinant-telescope with eq:interacting-P-telescope **on the level-zero factor
  alone**): a number `r₀` with `r₀ = exp (∑_{X ∈ 𝒫_0} E_0^det(X, a_0)) · det D_1(a_1)/det D_1(0)`
  is `exp (∑_{j < k} ∑_X E_j^det(X, a_j)) · det D_k(a_k)/det D_k(0)`. The premise is the level-zero
  one-step identity divided by its zero-field version with the level-zero quotient (owed, lane
  C9-B); for the fine chamber ratio `r₀` of the print it is not compiled. NOT the source statement.
* `exists_levelRatio_telescope_data`: the hypotheses of the theorem are jointly satisfiable at
  `k = 2` with a nonzero connection (witness).

WEAKER than the print: a charge ceiling, a cube threshold, `k ≥ 1` per step (route step B4 and
INV-k), `μ_j ∈ (0, 1]`, and the 𝔓-form of the first display (`Extraction.accumulatedDeterminant`
at the level family) is not stated here (it needs the class maps of the level family).

## References

* QED3.tex 31a47c5: l.17991–18027; prop:rg-step-determinant-normalization l.10514–10547;
  eq:local-determinant-quotient l.8289–8292.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The output torus of the level-`j` step is the level-`(j+1)` torus** when the sides obey
`K = L K₁` (QED3.tex 31a47c5 l.13420, `ℓ_{j+1} = ℓ_j / L`): `L L^j (M K) = L^{j+1} (L (M K₁))`. -/
theorem outputSide_eq_of_eq_mul (L j M : ℕ) {K K₁ : ℕ} (h : K = L * K₁) :
    L * L ^ j * (M * K) = L ^ (j + 1) * (L * (M * K₁)) := by
  subst h
  ring

/-- **The coarse determinant on a relabelled torus and coarse side** (no printed line: the
identification of equal tori): for `T = T'` and `N = N'` the determinant of the coarse operator
of a connection `B` on `(ℤ/T)³` is that of the relabelled connection `B'` on `(ℤ/T')³`. -/
theorem det_coarseOperatorC_castSide {T T' n N N' : ℕ} [NeZero T] [NeZero T'] [NeZero N]
    [NeZero N'] (hT : T = n * N) (hT' : T' = n * N') (e : T = T') (hN : N = N')
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (L j : ℕ) (η b μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (B' : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ)
    (hB : ∀ l, B' (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l) = B l) :
    (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex n N (siteCast hT x)) η b μ (linkPhaseC q B)
      (chamberSitePhase L j q B)).det =
      (coarseOperatorC (n := 2) (ZMod.torusCast T') γ w ρ
        (fun x ↦ torusBlockIndex n N' (siteCast hT' x)) η b μ (linkPhaseC q B')
        (chamberSitePhase L j q B')).det := by
  subst hN e
  have hB' : B' = B := funext fun l ↦ by rw [← hB l, linkCongr_siteCast_rfl]
  subst hB'
  rfl

/-- **The telescope of one-step factors**: if `r_j = e^{s_j} r_{j+1}` for `m ≤ j < k`, then
`r_m = exp (∑_{m ≤ j < k} s_j) · r_k`. -/
theorem eq_exp_sum_Ico_mul_of_eq_exp_mul {r s : ℕ → ℂ} {m : ℕ} :
    ∀ k, m ≤ k → (∀ j, m ≤ j → j < k → r j = Complex.exp (s j) * r (j + 1)) →
      r m = Complex.exp (∑ j ∈ Ico m k, s j) * r k := by
  intro k hmk
  induction k, hmk using Nat.le_induction with
  | base => intro _; simp
  | succ k hmk ih =>
    intro h
    rw [ih fun j h1 h2 ↦ h j h1 (Nat.lt_succ_of_lt h2), Finset.sum_Ico_succ_top hmk,
      Complex.exp_add, h k hmk (Nat.lt_succ_self k)]
    ring

/-- **The determinant telescope above level zero** (QED3.tex 31a47c5
eq:interacting-determinant-telescope l.17991–17997 with eq:interacting-P-telescope
l.17998–18000, proof l.18008–18020, at the levels `1 ≤ j ≤ k`): at the printed data
(`γ_μ = diag(σ_μ, -σ_μ)`, weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`, odd `L > 1`, `ε > 0`) there
are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every cube side `M`
(`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`) and every level family below `k ≥ 1` — sides `K'_j ≥ 13`
with `K'_j = L K'_{j+1}`, charges `0 < q_j ≤ ē₀` with `q_{j+1} = L^{1/2} q_j`, characters
`α_{j+1} = L^{-1/2} α_j` antiperiodic at `q_j`, the masses `μ_j = L^j m₀ ∈ (0, 1]`, and connections
with `a_j = (a_{j+1})_L` and `a_j + A_χ ∈ G̃_j` —
`det D_1(a_1)/det D_1(0) =
  exp (∑_{1 ≤ j < k} ∑_{X ∈ 𝒫_j} E_j^det(X, a_j)) · det D_k(a_k)/det D_k(0)`.
WEAKER than the print: the charge ceiling, the cube threshold and the levels `j ≥ 1` only. -/
theorem exists_chargeCeiling_levelRatio_eq_exp_sum_mul {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ (M : ℕ) [NeZero M], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ (K' : ℕ → ℕ) [∀ j, NeZero (K' j)] (q : ℕ → ℝ) (m₀ : ℝ)
        (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
        (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (M * K' j)))) (Fin 3) → ℂ),
        1 ≤ k → ∀ hK : ∀ j, 1 ≤ j → j < k → K' j = L * K' (j + 1),
        (∀ j, 1 ≤ j → j < k → 13 ≤ K' j) →
        (∀ j, 1 ≤ j → j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, 1 ≤ j → j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, 1 ≤ j → j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, 1 ≤ j → j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, 1 ≤ j → j < k → (L : ℝ) ^ j * m₀ ≤ 1) →
        (∀ j (h1 : 1 ≤ j) (hj : j < k), a j = (connectionScale L (L ^ j) (M * K' j)
          ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (M * K' j))) (Fin 3) ↦
            a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j M (hK j h1 hj)))
              (Equiv.refl (Fin 3)) l)), 0)).1) →
        (∀ j, 1 ≤ j → j < k → IsLocallyGaugeBounded (L ^ j) (L * (M * K' j)) M
          ((5 * M : ℕ) : ℝ) (q j ^ (-1 + ε))
          (a j + chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j))) →
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
          ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
          (linkPhaseC (q 1)
            (a 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
          (chamberSitePhase L 1 (q 1)
            (a 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det /
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
          ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
          (linkPhaseC (q 1)
            (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
          (chamberSitePhase L 1 (q 1)
            (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det =
        Complex.exp (∑ j ∈ Ico 1 k, ∑ X ∈ connectedPolymers (L * K' j),
            externalDeterminant (chamberDeterminantTerm ρ L M (K' j) j m₀ (q j) (αχ j)) X
              (a j)) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (a k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (a k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))).det /
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))).det) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_det_div_det_eq_exp_mul_det_div_det_step hρ hρ1 L hL hL1 hε
  refine ⟨ē₀, hē₀, M₀, fun M _ hLM hodd h4 hM₀ K' _ q m₀ αχ k a hk hK h13 hq0 hq hα hχ hm₀ hm1
    ha hB ↦ ?_⟩
  refine eq_exp_sum_Ico_mul_of_eq_exp_mul (m := 1)
    (r := fun j ↦
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ j * (L * (M * K' j)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ j) (L * (M * K' j)) (siteCast rfl x))
          ((L ^ j : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L j) ((L : ℝ) ^ j * m₀)
          (linkPhaseC (q j)
            (a j + chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j)))
          (chamberSitePhase L j (q j)
            (a j + chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j)))).det /
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ j * (L * (M * K' j)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ j) (L * (M * K' j)) (siteCast rfl x))
          ((L ^ j : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L j) ((L : ℝ) ^ j * m₀)
          (linkPhaseC (q j)
            (chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j)))
          (chamberSitePhase L j (q j)
            (chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j)))).det)
    (s := fun j ↦ ∑ X ∈ connectedPolymers (L * K' j),
        externalDeterminant (chamberDeterminantTerm ρ L M (K' j) j m₀ (q j) (αχ j)) X
          (a j)) k hk fun j h1 hj ↦ ?_
  have hμ : 0 < (L : ℝ) ^ j * m₀ := mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j) hm₀
  have H1 := H (q j) (hq0 j h1 hj).1 (hq0 j h1 hj).2 j M (K' j) h1 hLM hodd h4 hM₀ (h13 j h1 hj)
    ((L : ℝ) ^ j * m₀) m₀ rfl hμ (hm1 j h1 hj) (αχ j) (hχ j h1 hj)
    (fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (M * K' j))) (Fin 3) ↦
      a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j M (hK j h1 hj)))
        (Equiv.refl (Fin 3)) l))
    (by rw [← ha j h1 hj]; exact hB j h1 hj)
  rw [← ha j h1 hj] at H1
  rw [H1, hq j h1 hj, hα j h1 hj,
    show (L : ℝ) ^ (j + 1) * m₀ = L * ((L : ℝ) ^ j * m₀) by ring]
  have hN : M * K' j = L * (M * K' (j + 1)) := by rw [hK j h1 hj]; ring
  refine congrArg (HMul.hMul _) (congrArg₂ HDiv.hDiv ?_ ?_)
  · refine det_coarseOperatorC_castSide (by ring) rfl
      (outputSide_eq_of_eq_mul L j M (hK j h1 hj)) hN chamberGamma _ ρ L (j + 1) _ _ _ _ _ _
      fun l ↦ ?_
    simp only [Pi.add_apply]
    rw [chamberSeamField_linkCongr]
  · exact det_coarseOperatorC_castSide (by ring) rfl
      (outputSide_eq_of_eq_mul L j M (hK j h1 hj)) hN chamberGamma _ ρ L (j + 1) _ _ _ _ _ _
      fun l ↦ chamberSeamField_linkCongr _ _ l

/-- **Reduction of eq:interacting-determinant-telescope with eq:interacting-P-telescope to the
level-zero factor** (QED3.tex 31a47c5 l.17991–18027). PREMISE (named first): the level-zero factor
`r₀ = exp (∑_{X ∈ 𝒫_0} E_0^det(X, a_0)) · det D_1(a_1)/det D_1(0)` — the one-step identity at
`j = 0` divided by its zero-field version, with eq:local-determinant-quotient at `j = 0` (owed,
lane C9-B; the print's `r₀` is the fine chamber ratio `det(D^ch[qa] + m̄η)/det(D^ch[0] + m̄η)`).
Under the hypotheses of `exists_chargeCeiling_levelRatio_eq_exp_sum_mul`,
`r₀ = exp (∑_{j < k} ∑_{X ∈ 𝒫_j} E_j^det(X, a_j)) · det D_k(a_k)/det D_k(0)`.
NOT the source statement: the level-zero factor is a premise. -/
theorem exists_chargeCeiling_eq_exp_sum_range_mul_of_levelZero {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ (M : ℕ) [NeZero M], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ (K' : ℕ → ℕ) [∀ j, NeZero (K' j)] (q : ℕ → ℝ) (m₀ : ℝ)
        (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
        (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (M * K' j)))) (Fin 3) → ℂ),
        1 ≤ k → ∀ hK : ∀ j, 1 ≤ j → j < k → K' j = L * K' (j + 1),
        (∀ j, 1 ≤ j → j < k → 13 ≤ K' j) →
        (∀ j, 1 ≤ j → j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, 1 ≤ j → j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, 1 ≤ j → j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, 1 ≤ j → j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, 1 ≤ j → j < k → (L : ℝ) ^ j * m₀ ≤ 1) →
        (∀ j (h1 : 1 ≤ j) (hj : j < k), a j = (connectionScale L (L ^ j) (M * K' j)
          ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (M * K' j))) (Fin 3) ↦
            a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j M (hK j h1 hj)))
              (Equiv.refl (Fin 3)) l)), 0)).1) →
        (∀ j, 1 ≤ j → j < k → IsLocallyGaugeBounded (L ^ j) (L * (M * K' j)) M
          ((5 * M : ℕ) : ℝ) (q j ^ (-1 + ε))
          (a j + chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j))) →
      ∀ r₀ : ℂ, r₀ = Complex.exp (∑ X ∈ connectedPolymers (L * K' 0),
          externalDeterminant (chamberDeterminantTerm ρ L M (K' 0) 0 m₀ (q 0) (αχ 0)) X
            (a 0)) *
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
          ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
          (linkPhaseC (q 1)
            (a 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
          (chamberSitePhase L 1 (q 1)
            (a 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det /
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
          ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
          (linkPhaseC (q 1)
            (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
          (chamberSitePhase L 1 (q 1)
            (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det) →
        r₀ = Complex.exp (∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * K' j),
            externalDeterminant (chamberDeterminantTerm ρ L M (K' j) j m₀ (q j) (αχ j)) X
              (a j)) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (a k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (a k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))).det /
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))).det) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ := exists_chargeCeiling_levelRatio_eq_exp_sum_mul hρ hρ1 L hL hL1 hε
  refine ⟨ē₀, hē₀, M₀, fun M _ hLM hodd h4 hM₀ K' _ q m₀ αχ k a hk hK h13 hq0 hq hα hχ hm₀ hm1
    ha hB r₀ h0 ↦ ?_⟩
  rw [h0, H M hLM hodd h4 hM₀ K' q m₀ αχ k a hk hK h13 hq0 hq hα hχ hm₀ hm1 ha hB, ← mul_assoc,
    ← Complex.exp_add, Finset.sum_range_eq_add_Ico _ (show 0 < k by omega)]

/-- **The hypotheses of the telescope above level zero are jointly satisfiable with a nonzero
connection** (witness of `exists_chargeCeiling_levelRatio_eq_exp_sum_mul` at `k = 2`, the level
`j = 1`): for odd `L ≥ 5`, every `ε`, every threshold `M₀` and every charge ceiling `ē₀ > 0` there
are a cube side `M` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), the sides `K'_j = 13 L^{2-j}`
(`K'_1 = L K'_2`), the charges `q_j = (L^{1/2})^{j-1} ē₀`, the characters
`α_j = (L^{-1/2})^{j-1} π/ē₀` (antiperiodic: `e^{i q_1 α_1} = -1`), the mass `m₀ = 1/L` and the
constant connections `a_j = c (L^{1/2})^{2-j}`, `c > 0`, with `a_2 ≠ 0`, `a_1 = (a_2)_L` and
`a_1 + A_χ ∈ G̃_1`. -/
theorem exists_levelRatio_telescope_data (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (ε M₀ ē₀ : ℝ) (hē₀ : 0 < ē₀) :
    ∃ (M : ℕ) (_ : NeZero M), L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ M₀ ≤ M ∧
      ∃ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
        (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (M * (13 * L ^ (2 - j)))))) (Fin 3) →
          ℂ),
        a 2 ≠ 0 ∧
        (∀ j, 1 ≤ j → j < 2 → 13 * L ^ (2 - j) = L * (13 * L ^ (2 - (j + 1)))) ∧
        (∀ j, 1 ≤ j → j < 2 → 13 ≤ 13 * L ^ (2 - j)) ∧
        (∀ j, 1 ≤ j → j < 2 → 0 < q j ∧ q j ≤ ē₀) ∧
        (∀ j, 1 ≤ j → j < 2 → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) ∧
        (∀ j, 1 ≤ j → j < 2 → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) ∧
        (∀ j, 1 ≤ j → j < 2 → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) ∧
        0 < m₀ ∧ (∀ j, 1 ≤ j → j < 2 → (L : ℝ) ^ j * m₀ ≤ 1) ∧
        (∀ j (_ : 1 ≤ j) (_ : j < 2) (hK : 13 * L ^ (2 - j) = L * (13 * L ^ (2 - (j + 1)))),
          a j = (connectionScale L (L ^ j) (M * (13 * L ^ (2 - j)))
            ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (M * (13 * L ^ (2 - j))))) (Fin 3) ↦
              a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j M hK))
                (Equiv.refl (Fin 3)) l)), 0)).1) ∧
        (∀ j, 1 ≤ j → j < 2 → IsLocallyGaugeBounded (L ^ j) (L * (M * (13 * L ^ (2 - j)))) M
          ((5 * M : ℕ) : ℝ) (q j ^ (-1 + ε))
          (a j + chamberSeamField (L ^ j * (L * (M * (13 * L ^ (2 - j))))) (αχ j))) := by
  obtain ⟨M, hM9, hLM, hodd, h4, hM₀⟩ := (eventually_chamberInverse_conditions hL hL5 M₀).exists
  have hM : NeZero M := ⟨by omega⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hs : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  obtain ⟨c, hc, hcL⟩ : ∃ c : ℝ, 0 < c ∧ (L : ℝ) * (c * (L : ℝ) ^ (1 / 2 : ℝ)) = ē₀ ^ (-1 + ε) :=
    ⟨ē₀ ^ (-1 + ε) / (L * (L : ℝ) ^ (1 / 2 : ℝ)),
      div_pos (Real.rpow_pos_of_pos hē₀ _) (mul_pos hL0 hs), by field_simp⟩
  have hexp : Complex.exp (Complex.I * ē₀ * ((Real.pi / ē₀ : ℝ) : ℂ)) = -1 := by
    have hne : (ē₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hē₀.ne'
    have he : (ē₀ : ℂ) * ((Real.pi : ℂ) / ē₀) = Real.pi := by field_simp
    rw [Complex.ofReal_div, mul_assoc, he, mul_comm]
    exact Complex.exp_pi_mul_I
  refine ⟨M, hM, hLM, hodd, h4, hM₀, fun j ↦ ((L : ℝ) ^ (1 / 2 : ℝ)) ^ (j - 1) * ē₀, (L : ℝ)⁻¹,
    fun j ↦ ((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ (j - 1) • fun _ ↦ Real.pi / ē₀,
    fun j _ ↦ ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ (2 - j) : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    inv_pos.2 hL0, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, 0⟩
    have h0' : ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 : ℝ) : ℂ) = 0 := h0
    rw [pow_zero, mul_one, Complex.ofReal_eq_zero] at h0'
    exact hc.ne' h0'
  · intro j h1 hj
    obtain rfl : j = 1 := by omega
    change 13 * L ^ 1 = L * (13 * L ^ 0)
    ring
  · intro j h1 hj
    obtain rfl : j = 1 := by omega
    change 13 ≤ 13 * L ^ 1
    exact Nat.le_mul_of_pos_right 13 (pow_pos (NeZero.pos L) 1)
  · intro j h1 hj
    obtain rfl : j = 1 := by omega
    change 0 < ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 * ē₀ ∧ ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 * ē₀ ≤ ē₀
    rw [pow_zero, one_mul]
    exact ⟨hē₀, le_rfl⟩
  · intro j h1 hj
    obtain rfl : j = 1 := by omega
    change ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 1 * ē₀ =
      (L : ℝ) ^ (1 / 2 : ℝ) * (((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 * ē₀)
    ring
  · intro j h1 hj
    obtain rfl : j = 1 := by omega
    change ((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ 1 •
        (fun _ ↦ Real.pi / ē₀ : Set.powersetCard (Fin 3) 1 → ℝ) =
      (L : ℝ) ^ (-(1 / 2) : ℝ) • (((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ 0 • fun _ ↦ Real.pi / ē₀)
    rw [pow_one, pow_zero, one_smul]
  · intro j h1 hj I
    obtain rfl : j = 1 := by omega
    change Complex.exp (Complex.I * ((((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 * ē₀ : ℝ) : ℂ) *
      (((((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ 0 • fun _ ↦ Real.pi / ē₀ :
        Set.powersetCard (Fin 3) 1 → ℝ) I : ℝ) : ℂ)) ^ 2 = 1
    rw [pow_zero, pow_zero, one_mul, one_smul, hexp]
    norm_num
  · intro j h1 hj
    obtain rfl : j = 1 := by omega
    exact (show (L : ℝ) ^ 1 * (L : ℝ)⁻¹ = 1 by rw [pow_one, mul_inv_cancel₀ hL0.ne']).le
  · intro j h1 hj hK
    obtain rfl : j = 1 := by omega
    funext l
    change ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 1 : ℝ) : ℂ) =
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 : ℝ) : ℂ)
    push_cast
    ring
  · intro j h1 hj
    obtain rfl : j = 1 := by omega
    have hA : IsLocallyGaugeBounded (ι := Fin 3) (L ^ 1) (L * (M * (13 * L ^ 1))) M
        ((5 * M : ℕ) : ℝ)
        (ē₀ ^ (-1 + ε))
        (fun _ ↦ ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 1 : ℝ) : ℂ)) :=
      Extraction.isLocallyGaugeBounded_of_forall_norm_le fun _ ↦ le_of_eq (by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos hc (pow_pos hs 1)).le]
        push_cast
        simpa only [pow_one] using hcL)
    have h13 : 13 ≤ L * (M * (13 * L ^ 1)) / (L * M) := by
      rw [show L * (M * (13 * L ^ 1)) = L * M * (13 * L ^ 1) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))]
      exact Nat.le_mul_of_pos_right 13 (pow_pos (NeZero.pos L) 1)
    have hB := hA.add_seam_of_thirteen_le (L := L) (by omega) ⟨13 * L ^ 1, by ring⟩ h13
      (fun _ ↦ Real.pi / ē₀)
    change IsLocallyGaugeBounded (L ^ 1) (L * (M * (13 * L ^ 1))) M ((5 * M : ℕ) : ℝ)
      ((((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 * ē₀) ^ (-1 + ε))
      ((fun _ ↦ ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 1 : ℝ) : ℂ)) +
        chamberSeamField (L ^ 1 * (L * (M * (13 * L ^ 1))))
          (((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ 0 • fun _ ↦ Real.pi / ē₀))
    rw [pow_zero, pow_zero, one_mul, one_smul]
    exact hB

end AbelianGauge
