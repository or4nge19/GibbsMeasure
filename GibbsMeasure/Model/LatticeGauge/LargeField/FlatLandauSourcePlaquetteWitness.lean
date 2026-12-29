/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourcePlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceNewAverageWitness

/-!
# A witness of the retained Proposition 3 on the printed hypotheses, at its own constants

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), Proposition 3, PDF p. 87, with (1.40)–(1.42), PDF p. 83,
and (1.61), PDF p. 86: the statement
`exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette` (NOT CMP 99a Proposition
3; its docstring says why).

**What is NOT shown, said first.** Curvature (every plaquette of the datum is exactly `1`, so the
plaquette bound (1.7) and the bound of `D*∂U₁` hold at `α₀ = 0`); a layered domain (`Ω₀ = Ω₁ = T`,
every site has the layer `1`); a non-abelian field (colours `Unit`); depth `2` or more; `α₀ > 0`;
the rows of `𝒬A` (not computed); the third and fourth bounds of (1.62) (not restated); that the
conclusion is attained.

* `forall_twistField_landau_torus_newAverage_plaquette_premises`: for EVERY `ϱ₀`, `c₀ > 0`,
  `C₂ ≥ 0` and every `N` with the volume condition, every premise of that statement, in its order,
  holds at a FULLY DISPLAYED datum of depth `1` (`d = 2`, colours `Unit`, order `[0, 1]`, `Mc = 1`,
  `Ω = T`, `ϱ = ϱ₀`, `Y(x, μ) = (c₀/L) δ_{μ0} • 1`, `α₀ = 0`, `α₂ = c₀`,
  `α₁ = 2 (1 + C₂) (L³ c₀)² + sup ‖Bd‖`, `Bd` the chart of the field), and `A ≠ 0`. The constants
  `c₀`, `C₂` of that statement enter its hypotheses only as the bounds `α₀, α₂ ≤ c₀` and through
  (1.61), which this "for every" covers.
* `twistField_landau_torus_newAverage_plaquette_witness`: that statement APPLIED AT ITS OWN
  CONSTANTS, named by choice from it (`B`, `ϱ₀`, and `c₀`, `C₂` at the colours `Unit`): at the
  displayed datum every hypothesis holds, the first two bounds of (1.62) hold, `A ≠ 0`, and the
  `B` of that statement is POSITIVE (`B = 0` would force `A = 0`); `N = 15` satisfies the volume
  condition at every `L ≥ 2`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The premises of the retained Proposition 3 on the printed hypotheses at every value of its
constants** (`exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette` at `d = 2`;
CMP 99a (1.40)–(1.42), PDF p. 83; (1.61), PDF p. 86). NOT SHOWN, said first: curvature (every
plaquette of `e^{iY}` is `1`), a layered domain, a non-abelian field, depth `2` or more, `α₀ > 0`.
For every `L`, every `N` with the volume condition, EVERY `ϱ₀` and EVERY `c₀ > 0`, `C₂ ≥ 0` (so at
the constants of that statement, which enter its hypotheses only as the bounds `α₀, α₂ ≤ c₀` and
through (1.61)), the displayed datum (`Ω = T`, `Y(x, μ) = (c₀/L) δ_{μ0} • 1`, `A` its entries,
`Bd` its chart, `α₀ = 0`, `α₂ = c₀`, `α₁ = 2 (1 + C₂)(L³ c₀)² + sup ‖Bd‖`, `ϱ = ϱ₀`, `K = Mc = 1`,
order `[0, 1]`) satisfies every premise of that statement, in its order, and `A ≠ 0`. -/
theorem forall_twistField_landau_torus_newAverage_plaquette_premises {L : ℕ} [NeZero L] (N : ℕ)
    [NeZero N] (hN : 2 * (coarsePlaquetteRadius (Fin 2) L + 1) ≤ L * N) (ϱ₀ c₀ C₂ : ℝ)
    (hc₀ : 0 < c₀) (hC₂ : 0 ≤ C₂) :
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N 1)))
      (Y : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
        selfAdjoint (Matrix Unit Unit ℂ))
      (A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → ℂ)
      (α₁ : ℝ) (Bd : (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix Unit Unit ℂ),
      Ω = (fun _ ↦ univ) ∧
      Y = (fun l ↦ (if l.dir = 0 then c₀ / L else 0) • (1 : selfAdjoint (Matrix Unit Unit ℂ))) ∧
      A = (fun c ↦ (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2) ∧
      Bd = structureNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) → unitary (Matrix Unit Unit ℂ))
        (retainedBonds L N 1 Ω) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) ∧
      α₁ = 2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * c₀) ^ 2 +
        ⨆ s : (Σ j : Fin (1 + 1), retainedBonds L N 1 Ω j), ‖Bd s.1 s.2‖ ∧
      (IsDomainSequence L N 1 1 ϱ₀ Ω ∧ Ω 0 = univ ∧
      2 * (coarsePlaquetteRadius (Fin 2) L + 1) ≤ L * N ∧
      ([0, 1] : List (Fin 2)).Nodup ∧ (∀ μ : Fin 2, μ ∈ ([0, 1] : List (Fin 2))) ∧
      (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2) ∧
      (0 : ℝ) ≤ 0 ∧ 0 ≤ α₁ ∧ 0 ≤ c₀ ∧ (0 : ℝ) ≤ c₀ ∧ c₀ ≤ c₀ ∧
      20 * (Fintype.card (Fin 2) : ℝ) * 0 * ((L : ℝ) ^ 3 * Fintype.card Unit * c₀) +
        2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * c₀) ^ 2 ≤ 0 + α₁ ∧
      (∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
        ‖((plaquetteHolonomy (Pi.single · 1) (twistField 1 Y) p : unitary (Matrix Unit Unit ℂ)) :
          Matrix Unit Unit ℂ) - 1‖ ≤ 0 * (Multiscale.layerScale L 1 Ω p.site ^ 2)⁻¹) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
        ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize L N 1))) 1
          (twistField 1 Y) l‖ ≤ 0 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
        ‖(Y l : Matrix Unit Unit ℂ)‖ ≤ c₀ * (Multiscale.layerScale L 1 Ω l.site)⁻¹) ∧
      Multiscale.flatLandauCodiff (Unit × Unit) [0, 1] L 1 Ω *ᵥ A = 0 ∧
      structureNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) → unitary (Matrix Unit Unit ℂ))
        (retainedBonds L N 1 Ω) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) = Bd ∧
      (∀ (j : Fin (1 + 1)) (c : retainedBonds L N 1 Ω j),
        ‖Bd j c‖ ≤ 2 * (Fintype.card (Fin 2) : ℝ) * L * α₁)) ∧
      A ≠ 0 := by
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N 1)),
      Ω = fun _ ↦ univ := ⟨_, rfl⟩
  have hΩ : IsDomainSequence L N 1 1 ϱ₀ Ω := by
    subst hΩdef
    exact ⟨fun _ _ ↦ Finset.Subset.refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hℓ : ∀ x, Multiscale.layerScale L 1 Ω x = L := fun x ↦ by
    have h1 : Multiscale.layer 1 Ω x = 1 := Nat.findGreatest_eq (by rw [hΩdef]; exact mem_univ x)
    simp only [Multiscale.layerScale, h1, pow_one]
  have hc2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hc1 : (Fintype.card Unit : ℝ) = 1 := by simp
  have hbL : (0 : ℝ) ≤ c₀ / L := div_nonneg hc₀.le hL0.le
  obtain ⟨Y, hY⟩ : ∃ Y : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
      selfAdjoint (Matrix Unit Unit ℂ),
      Y = fun l ↦ (if l.dir = 0 then c₀ / L else 0) • (1 : selfAdjoint (Matrix Unit Unit ℂ)) :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1)))
      (Unit × Unit) → ℂ,
      A = fun c ↦ (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2 := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd : (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix Unit Unit ℂ,
      Bd = structureNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) → unitary (Matrix Unit Unit ℂ))
        (retainedBonds L N 1 Ω) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ⨆ s : (Σ j : Fin (1 + 1), retainedBonds L N 1 Ω j),
      ‖Bd s.1 s.2‖ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ,
      α₁ = 2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * c₀) ^ 2 + Q := ⟨_, rfl⟩
  have hR : 0 ≤ 2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * c₀) ^ 2 := by positivity
  have hα₁0 : 0 ≤ α₁ := by rw [hα₁]; linarith
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hU1 : ∀ x, twistField 1 Y ⟨x, 1⟩ = 1 := fun x ↦ by
    simp [twistField, hY, h10, selfAdjoint.expUnitary_zero]
  have hU0 : ∀ x, twistField 1 Y ⟨x, 0⟩ =
      selfAdjoint.expUnitary ((c₀ / L) • (1 : selfAdjoint (Matrix Unit Unit ℂ))) := fun x ↦ by
    simp [twistField, hY]
  have hsq : ∀ (x : Fin 2 → ZMod (towerSize L N 1)) (μ ν : Fin 2),
      squareHolonomy (Pi.single · 1) (twistField 1 Y) x μ ν = 1 := by
    intro x μ ν
    fin_cases μ <;> fin_cases ν <;> simp [squareHolonomy, hU1, hU0]
  refine ⟨Ω, Y, A, α₁, Bd, hΩdef, hY, hA, hBd, by rw [hα₁, hQ], ⟨hΩ, by rw [hΩdef], hN,
    by decide, fun μ ↦ by fin_cases μ <;> simp, fun c ↦ by rw [hA], le_rfl, hα₁0, hc₀.le,
    hc₀.le, le_rfl, ?_, ?_, ?_, ?_, ?_, hBd.symm, ?_⟩, ?_⟩
  · rw [hα₁]
    nlinarith [hQ0, hR]
  · intro p
    rw [plaquetteHolonomy, hsq]
    simp
  · intro l
    rw [plaquetteDivergence_apply]
    simp [hsq]
  · intro l
    rw [hℓ]
    refine (Multiscale.l2_opNorm_le_card_mul_of_forall_norm_apply_le hbL fun i j ↦ ?_).trans
      (by rw [hc1, one_mul, div_eq_mul_inv])
    rw [hY, Multiscale.smul_one_selfAdjoint_unit_apply, Complex.norm_real]
    split_ifs
    · rw [Real.norm_of_nonneg hbL]
    · simpa using hbL
  · unfold Multiscale.flatLandauCodiff
    rw [← mulVec_mulVec]
    have hdiv : ((Multiscale.torusDiffMatrix
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
        unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ] EuclideanSpace ℂ (Unit × Unit)))).submatrix
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → _)
          (Subtype.val : {x : (Fin 2 → ZMod (towerSize L N 1)) × (Unit × Unit) //
            x.1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize L N 1)))} → _))ᴴ *ᵥ A = 0 := by
      funext s
      rw [conjTranspose_submatrix, Pi.zero_apply]
      have hs := conjTranspose_torusDiffMatrix_one_mulVec_smul_one_apply
        (fun l ↦ if l.dir = 0 then c₀ / L else 0) s.1.1 s.1.2
      have hdt : Abelian.divergence (Pi.single · 1)
          (fun l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) ↦
            if l.dir = 0 then c₀ / L else 0) = 0 := by
        funext x
        rw [Abelian.divergence_apply]
        simp
      rw [hdt, Pi.zero_apply, Complex.ofReal_zero] at hs
      refine Eq.trans ?_ hs
      have hall : ∀ r : ((Fin 2 → ZMod (towerSize L N 1)) × Fin 2) × (Unit × Unit),
          r.1.1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) ∨
            r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) :=
        fun _ ↦ Or.inl (mem_univ _)
      subst hA hY
      simp only [mulVec, dotProduct, submatrix_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ ↦ rfl
    rw [hdiv, mulVec_zero]
  · intro j c
    have h := le_ciSup (f := fun s : (Σ j : Fin (1 + 1), retainedBonds L N 1 Ω j) ↦
      ‖Bd s.1 s.2‖) (Set.finite_range _).bddAbove ⟨j, c⟩
    rw [← hQ] at h
    have h6 : Q ≤ α₁ := by rw [hα₁]; linarith
    have h7 : α₁ ≤ 2 * (Fintype.card (Fin 2) : ℝ) * L * α₁ := by
      rw [hc2]
      nlinarith [mul_le_mul_of_nonneg_right hL1 hα₁0]
    exact h.trans (h6.trans h7)
  · intro h
    have h1 := congrFun h ⟨((0, 0), ((), ())), Or.inl (mem_univ _)⟩
    rw [hA, hY] at h1
    simp [Multiscale.smul_one_selfAdjoint_unit_apply, hc₀.ne', NeZero.ne L] at h1

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A WITNESS of `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette` at its own
constants (`B`, `ϱ₀`, and `c₀`, `C₂` at the colours `Unit`, taken by choice from that statement), at
`d = 2`, every `L ≥ 2` and every `N` with the volume condition (`N = 15` is one). NOT SHOWN, said
first: curvature (every plaquette is `1`, `α₀ = 0`); a field that depends on the site (it does not,
so the left side of the second bound is `0`); the third and fourth bounds of the conclusion (not
restated); a layered domain; a non-abelian field; depth `2` or more. The hypothesis `ϱ₀ ≤ ϱ` is
taken at `ϱ = ϱ₀` and is not a conjunct; every other hypothesis is a conjunct at the displayed
datum. Shown: the hypotheses hold together at a field `A ≠ 0`; in the first bound of the conclusion
both sides are non-zero at the bonds of direction `0`; `B > 0`. It excludes that the hypotheses are
jointly unsatisfiable at the statement's own `c₀`, `C₂`, `ϱ₀`, that they force `A = 0`, and that
`B = 0`; it does not exclude that they force zero curvature. **The retained Proposition 3 on the
printed hypotheses APPLIED AT ITS OWN CONSTANTS**
(`exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette` at `d = 2`; CMP 99a
Proposition 3, PDF p. 87). NOT SHOWN, said first: as in
`forall_twistField_landau_torus_newAverage_plaquette_premises` (no curvature, `Ω₀ = Ω₁ = T`,
abelian, depth `1`, `α₀ = 0`); the third and fourth bounds of (1.62) are not restated. The constants
are NAMED BY CHOICE from that statement: `B`, `ϱ₀`, and at the colours `Unit` its `c₀` and `C₂`.
What it shows: `N = 15` satisfies the volume condition at every `L ≥ 2`; for every `N` with the
volume condition, at the displayed datum (`Ω = T`, `Y(x, μ) = (c₀/L) δ_{μ0} • 1`, `A` its entries,
`Bd` its chart, `α₀ = 0`, `α₂ = c₀`, `α₁ = 2 (1 + C₂)(L³ c₀)² + sup ‖Bd‖`, `ϱ = ϱ₀`) every
hypothesis of that statement holds, `A ≠ 0`, the first two bounds of (1.62) hold, and `B > 0`. -/
theorem twistField_landau_torus_newAverage_plaquette_witness {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    let h := exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette (Fin 2) hL
    let B := Classical.choose h
    let ϱ₀ := Classical.choose (Classical.choose_spec h)
    let hc := (Classical.choose_spec (Classical.choose_spec h)).2 Unit
    let c₀ := Classical.choose hc
    let C₂ := Classical.choose (Classical.choose_spec hc).2
    2 * (coarsePlaquetteRadius (Fin 2) L + 1) ≤ L * 15 ∧
    ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius (Fin 2) L + 1) ≤ L * N →
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N 1)))
      (Y : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
        selfAdjoint (Matrix Unit Unit ℂ))
      (A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → ℂ)
      (α₁ : ℝ) (Bd : (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix Unit Unit ℂ),
      Ω = (fun _ ↦ univ) ∧
      Y = (fun l ↦ (if l.dir = 0 then c₀ / L else 0) • (1 : selfAdjoint (Matrix Unit Unit ℂ))) ∧
      A = (fun c ↦ (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2) ∧
      Bd = structureNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) → unitary (Matrix Unit Unit ℂ))
        (retainedBonds L N 1 Ω) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) ∧
      α₁ = 2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * c₀) ^ 2 +
        ⨆ s : (Σ j : Fin (1 + 1), retainedBonds L N 1 Ω j), ‖Bd s.1 s.2‖ ∧
      (IsDomainSequence L N 1 1 ϱ₀ Ω ∧ Ω 0 = univ ∧
      2 * (coarsePlaquetteRadius (Fin 2) L + 1) ≤ L * N ∧
      ([0, 1] : List (Fin 2)).Nodup ∧ (∀ μ : Fin 2, μ ∈ ([0, 1] : List (Fin 2))) ∧
      (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2) ∧
      (0 : ℝ) ≤ 0 ∧ 0 ≤ α₁ ∧ 0 ≤ c₀ ∧ (0 : ℝ) ≤ c₀ ∧ c₀ ≤ c₀ ∧
      20 * (Fintype.card (Fin 2) : ℝ) * 0 * ((L : ℝ) ^ 3 * Fintype.card Unit * c₀) +
        2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * c₀) ^ 2 ≤ 0 + α₁ ∧
      (∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
        ‖((plaquetteHolonomy (Pi.single · 1) (twistField 1 Y) p : unitary (Matrix Unit Unit ℂ)) :
          Matrix Unit Unit ℂ) - 1‖ ≤ 0 * (Multiscale.layerScale L 1 Ω p.site ^ 2)⁻¹) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
        ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize L N 1))) 1
          (twistField 1 Y) l‖ ≤ 0 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
        ‖(Y l : Matrix Unit Unit ℂ)‖ ≤ c₀ * (Multiscale.layerScale L 1 Ω l.site)⁻¹) ∧
      Multiscale.flatLandauCodiff (Unit × Unit) [0, 1] L 1 Ω *ᵥ A = 0 ∧
      structureNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) → unitary (Matrix Unit Unit ℂ))
        (retainedBonds L N 1 Ω) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) = Bd ∧
      (∀ (j : Fin (1 + 1)) (c : retainedBonds L N 1 Ω j),
        ‖Bd j c‖ ≤ 2 * (Fintype.card (Fin 2) : ℝ) * L * α₁)) ∧
      A ≠ 0 ∧
      (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (5 * (Fintype.card (Fin 2) : ℝ) * L * B * (0 + α₁)) *
          (Multiscale.layerScale L 1 Ω x)⁻¹) ∧
      (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (5 * (Fintype.card (Fin 2) : ℝ) * L * B * (0 + α₁)) *
          (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) ∧
      0 < B := by
  intro h B ϱ₀ hc c₀ C₂
  have hB : 0 ≤ B := (Classical.choose_spec (Classical.choose_spec h)).1
  have hc₀ : 0 < c₀ := (Classical.choose_spec hc).1
  have hC₂ : 0 ≤ C₂ := (Classical.choose_spec (Classical.choose_spec hc).2).1
  have H' := (Classical.choose_spec (Classical.choose_spec hc).2).2
  refine ⟨by unfold coarsePlaquetteRadius; simp only [Fintype.card_fin]; omega,
    fun N _ hN ↦ ?_⟩
  obtain ⟨Ω, Y, A, α₁, Bd, hΩd, hY, hA, hBd, hα₁, hP, hA0⟩ :=
    forall_twistField_landau_torus_newAverage_plaquette_premises N hN ϱ₀ c₀ C₂ hc₀ hC₂
  obtain ⟨hΩ, h0, hN', ho, ho', hA', h1, h2, h3, h4, h5, h161, hplaq, hdiv, hYb, hlan, hQ, hBdb⟩ :=
    id hP
  have key := H' ϱ₀ le_rfl N 1 1 Ω hΩ h0 hN' [0, 1] ho ho' Y A 0 α₁ c₀ Bd hA' h1 h2 h3 h4 h5
    h161 hplaq hdiv hYb hlan hQ hBdb
  refine ⟨Ω, Y, A, α₁, Bd, hΩd, hY, hA, hBd, hα₁, hP, hA0, key.1, key.2.1,
    lt_of_le_of_ne hB fun hB0 ↦ hA0 ?_⟩
  funext c
  have hc' : ‖A ⟨((c.1.1.1, c.1.1.2), c.1.2), Or.inl (mem_univ _)⟩‖ ≤
      (5 * (Fintype.card (Fin 2) : ℝ) * L * B * (0 + α₁)) *
        (Multiscale.layerScale L 1 Ω c.1.1.1)⁻¹ := key.1 c.1.1.1 c.1.1.2 c.1.2
  rw [← hB0] at hc'
  simp only [mul_zero, zero_mul] at hc'
  exact norm_le_zero_iff.1 hc'

end LatticeGauge
