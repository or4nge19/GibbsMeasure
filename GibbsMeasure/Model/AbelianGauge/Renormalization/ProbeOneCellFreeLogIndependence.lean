/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogPlacement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogPlaced
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellWallImage

/-!
# The one-cell free logarithm at the placed probe is independent of the cell and the placement

QED3.tex 31a47c5 prop:interacting-one-cell l.18200–18201: "It is independent of `c` and of the
admitted placement"; proof l.18236–18238: "The lattice symmetries carrying one cell probe to
another preserve the fine determinant, so the resulting fine ratio is `N_0`."

* `exists_chargeCeiling_oneCellFreeLog_cell_placement_eq`: in the frame of
  `exists_chargeCeiling_oneCellFreeLog_analytic_exp_even_real_twoMulCell`, `ℓ₀` is the same at every
  two cells (odd indices included) and at every lattice placement `v + η w` of the probe, on the
  printed disc; one statement.

## References

* QED3.tex 31a47c5: l.948–949, l.17133–17153, l.17155–17159, l.18186–18202, l.18235–18238.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **QED3.tex 31a47c5 prop:interacting-one-cell l.18200–18201, "It is independent of `c` and of
the admitted placement"**, for the one-cell free logarithm `ℓ₀` at the placed probe, ONE
statement, a THEOREM, in the frame of
`exists_chargeCeiling_oneCellFreeLog_analytic_exp_even_real_twoMulCell`. SAID FIRST, WHAT IS WEAKER
OR DIFFERENT: (1) THE PLACEMENT CLASS: the second placement is `v + η w`, `w ∈ ℤ³` (admitted or
not); only `v` meets the cube condition of the frame (no `ηℤ³`); the print's admitted placements
lie in `ηℤ³` (l.17133–17138), so every pair of them is covered; two placements meeting the cube
condition whose difference is not in `ηℤ³` are NOT covered. (2) THE CHARACTER: a HYPOTHESIS
`e^{i q_0 α_0{ν}} = -1` in every direction at the fine level (antiperiodic fermions, l.948–949,
standing in the print at this place); the frame has only `χ² = 1` below `k`. (3) THE EXISTENTIAL
FRAME: one ceiling `ē₀`, one `𝒮 ≥ 1` and one threshold `M₀` after `(ρ, L, ε)` (those of
`exists_chargeCeiling_oneCellFreeLog_connectionAct_eq`); the first clause of l.18190 at this `𝒮`,
not at the calibrated `𝒮` of l.17440; the data of the frame without its exponent `a'`, its fermion
threshold and `α_h` (not used). STATEMENT: with the `let`s of
`exists_chargeCeiling_oneCellFreeLog_connectionAct_eq` at the mass `depthMass L mbar K` (`ℓ₀` a
function of the real stop probe), on `|t| < t_x^+ = e_*^{3ε}/(√h C_β)`,
`C_β = 2 √h (1 + h + 3h²) B`: `ℓ₀(ĉ_c)(t) = ℓ₀(ĉ_{c'})(t)` for every two cells, and
`ℓ₀(ĉ'_{c'})(t) = ℓ₀(ĉ_c)(t)` for the copies `ĉ'` of the probe placed at `v + η w`. Proof: the
copy in the cell `c` at `v + η w` is `connectionAct (g_c τ_w)` of the first copy at `v`
(`cellProbe_add_latticePoint_eq_connectionAct`, `cellProbe_eq_connectionAct_wallSymm`), and `ℓ₀`
is invariant under every lattice symmetry of a real stop probe
(`exists_chargeCeiling_oneCellFreeLog_connectionAct_eq`, at the stop clause of the first copy).
BINDER ORDER: that of the frame without `a'`, the fermion threshold and `α_h`; the antiperiodic
character after `χ² = 1`; the second placement and its copies in the conclusion. -/
theorem exists_chargeCeiling_oneCellFreeLog_cell_placement_eq {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ c c' : Fin 3 → ℕ,
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
    ∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ c c' : Fin 3 → ℕ,
        ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
          ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t := by
  obtain ⟨ē₀, hē₀, 𝒮, h𝒮, M₀, H⟩ :=
    exists_chargeCeiling_oneCellFreeLog_connectionAct_eq hρ hρ1 L hL hL5 hε hε2
  refine ⟨ē₀, hē₀, 𝒮, h𝒮, M₀, fun m T K k hLM hodd h4 hM₀ hk hlev mbar hm q αχ hq0 hq hα hχ
    hanti β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm
    hcond ↦ ?_⟩
  intro mj ej μ qc αc ℓ₀
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hN
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη hLk) hah
  have hesh : q k ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hah) he.le
  have hkK : k ≤ K := by
    have := (hlev (k - 1) (by omega)).1
    omega
  have hm0 : 0 < depthMass L mbar K := depthMass_pos hL1 hm K
  have hm1 : ∀ j, j ≤ k → (L : ℝ) ^ j * depthMass L mbar K ≤ 1 := by
    intro j hj
    have h1 := depthMass_le_one_div_pow_of_le hL1 hm (hj.trans hkK)
    rw [Nat.cast_pow] at h1
    calc (L : ℝ) ^ j * depthMass L mbar K ≤ (L : ℝ) ^ j * (1 / (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hL0.le j)
      _ = 1 := by field_simp
  have hCβ : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B := by
    have := Real.sqrt_pos.2 hh
    positivity
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hpl)).1
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he hN hB hβ
    hβz hB₁ hB₂ hsep hah p v 0 (ĉ 0) (hĉ 0)).2.2.2
  have HG : ∀ G : AffineSignedPerm (Fin 3),
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ℓ₀ (fun l ↦ (connectionAct G (fun l ↦ (ĉ 0 l : ℂ)) l).re) t = ℓ₀ (ĉ 0) t :=
    fun G ↦ (H m T K hLM hodd h4 hM₀ q (depthMass L mbar K) αχ k hk hlev hq0 hq hα hχ hm0 hm1
      μm hμm0 hμm e h (2 * √h * (1 + h + 3 * h ^ 2) * B) hh hCβ hes1 hesh (ĉ 0) hcl hcond G
      hanti).2
  have hreal : ∀ (G : AffineSignedPerm (Fin 3)) (ĉ₁ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (fun l ↦ (ĉ₁ l : ℂ)) = connectionAct G (fun l ↦ (ĉ 0 l : ℂ)) →
        ĉ₁ = fun l ↦ (connectionAct G (fun l ↦ (ĉ 0 l : ℂ)) l).re := by
    intro G ĉ₁ hG
    funext l
    rw [← congrFun hG l, Complex.ofReal_re]
  have hcast : ∀ (v' : ProbeSpace) (ĉ₁ : (Fin 3 → ℕ) → LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (∀ c l, ĉ₁ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v' β c) (LatticeLink.equivCubicalCell l)) →
      ∀ c, (fun l ↦ (ĉ₁ c l : ℂ)) = fun l ↦ ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v' β c) (LatticeLink.equivCubicalCell l) : ℂ) := by
    intro v' ĉ₁ hĉ₁ c
    funext l
    rw [hĉ₁ c l, Complex.ofReal_mul]
  have hcell : ∀ c, ĉ c = fun l ↦ (connectionAct (blockSymm 1 ⟨halfWallCoverSign c, 1⟩
      (fun μ ↦ if Even (c μ) then ((c μ / 2 * p : ℕ) : ℤ) else (((c μ / 2 + 1) * p : ℕ) : ℤ)))
        (fun l ↦ (ĉ 0 l : ℂ)) l).re := by
    intro c
    refine hreal _ _ ?_
    rw [hcast v ĉ hĉ c, hcast v ĉ hĉ 0]
    exact cellProbe_eq_connectionAct_wallSymm p η v β c _
  refine ⟨fun c c' t ht ↦ ?_, fun w ĉ' hĉ' c c' t ht ↦ ?_⟩
  · rw [hcell c, hcell c']
    exact (HG _ t ht).trans (HG _ t ht).symm
  · have hĉw : ĉ' c' = fun l ↦ (connectionAct (blockSymm 1 ⟨halfWallCoverSign c', 1⟩
        (fun μ ↦ if Even (c' μ) then ((c' μ / 2 * p : ℕ) : ℤ)
          else (((c' μ / 2 + 1) * p : ℕ) : ℤ)) * blockSymm 1 1 w)
        (fun l ↦ (ĉ 0 l : ℂ)) l).re := by
      refine hreal _ _ ?_
      rw [hcast (v + latticePoint η w) ĉ' hĉ' c', hcast v ĉ hĉ 0]
      exact cellProbe_add_latticePoint_eq_connectionAct p η v w β c' _
    rw [hĉw, hcell c]
    exact (HG _ t ht).trans (HG _ t ht).symm

end AbelianGauge
