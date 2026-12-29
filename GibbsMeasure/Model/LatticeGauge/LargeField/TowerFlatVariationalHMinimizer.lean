/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalKronecker

/-!
# The flat `H` of the retained rows is the operator `H` of CMP 102b §C

At the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, §C, extract C l.7–11: "The operators `Δ`, `Q` and `R` define the
operator `H`. … it is an operator defined on configurations `B` and giving a minimum of the
quadratic form `½ ⟨A, Δ A⟩` under the restrictions `L^j η Q_j A = B` on `Λ_j`, `j = 0, 1, …, k`,
`R D* A = 0`. Thus it has the following properties `L^j η Q_j H B = B` on `Λ_j`, `R D* H B = 0`".
The operator on the retained rows of a domain sequence (`towerFlatVariationalH`, the operator of
the layered space) is defined through the one-colour matrix `Multiscale.flatVariationalH Unit`;
here it is shown to be that minimiser, on matrix-valued `1`-forms vectorised at the colours
`κ × κ`.

* `exists_isLeast_towerFlatVariationalH` — the line sums of the levels, the Landau rows, and the
  minimum with uniqueness, uniformly in the volume, the depth, the domains, the order and the
  colours.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Matrix.Norms.L2Operator

variable (ι) in
/-- **The flat `H` of the retained rows is the operator `H` of CMP 102b §C** (extract C l.7–11;
at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed).
WEAKER THAN THE PRINT, said first: the quadratic form is the carrier's `X* Δ₁ X`,
`Δ₁ = ½ Cᴴ C` with `C` the flat curl of the torus (rows for all ordered pairs of directions),
taken for the print's `½ ⟨A, Δ A⟩` (a READING); the restrictions are those of the torus
geometry: the line sums `Q` of the levels (`Multiscale.levelLineSumMatrix`) on EVERY bond of the
levels (`Multiscale.LevelBond univ`), with the datum `B(c) = m_c^d w(j, b)` on the bond `c` of the
retained row `(j, b)` (`retainedLevelBond`) and `0` on the other bonds, and the Landau rows
`R D*` of the torus (`Multiscale.flatLandauCodiff`); for `Ω₀` the torus they are READ as the
print's `L^j η Q_j` on `Λ_j` and `R D*` (every bond of the levels is then the bond of a retained
row: `retainedLevelBond_surjective`); the `1`-forms are matrix valued (`Mat_κ(ℂ)`, not the traceless
Lie algebra), vectorised at the colours `κ × κ`. LABEL RV131-d: At the flat background (U₀ = 1),
the §F use of CMP 102b; the regular-background form is owed. THE FORM: at `U = 1` the print's `Δ` is
`D*D` (CMP 99b (3.10): `Δ = D*D + Δ′`, `Δ′` built on `Re U(∂p) − 1` and `Im U(∂p)`), and `X* Δ₁ X`
is `⟨A, D*D A⟩` in the entrywise pairing, twice the print's `½ ⟨A, Δ A⟩`. THE RESTRICTIONS are on
every bond of the levels, with the datum `0` off the bonds of the retained rows. For `Ω₀` the torus
every bond of the levels is the bond of a retained row (`retainedLevelBond_surjective`). For `Ω₀`
a proper subset the bonds of layer `0` with no end point in `Ω₀` are pinned to `0`: the set-up of
CMP 99a (1.131) (`Λ′₀ = T ∖ □₁`, the configuration `1` outside `□̃`), not that of CMP 102b (148)
(`Λ′₀ = □₁^c ∩ □̃`, `R` defined for the sequence `{Ω′_j}`). STRONGER than the print's "a minimum":
equality only at `H w`. NOT SHOWN: that `H w` has Hermitian or traceless values when `w` has; the
minimum is taken among all `Mat_κ(ℂ)`-valued `1`-forms. For domain sequences separated by `ϱ ≥ ϱ₀`,
every complete axial order `o`, every finite type `κ` and every datum `w` of the retained rows,
with `X = vec (H w)` (`H = towerFlatVariationalH`):
(i) `Q X = B` (extract C l.11, `L^j η Q_j H B = B` on `Λ_j`);
(ii) `R D* X = 0` (extract C l.11);
(iii) every matrix-valued `1`-form `A` with `Q (vec A) = B` and `R D* (vec A) = 0` has
`X* Δ₁ X ≤ (vec A)* Δ₁ (vec A)`, with equality only at `A = H w` (extract C l.7).
Proof: the Kronecker link `towerFlatVariationalH_apply_apply_eq_mulVec`
(`vec (H w) = flatVariationalH (κ × κ) B`) and
`Multiscale.isLeast_constrainedMinimizer_multiscaleOneFormOperator_one` at the colours `κ × κ`,
the operator of the `1`-forms being positive definite for `ϱ ≥ ϱ₀`
(`Multiscale.exists_posDef_multiscaleOneFormOperator_one`). BINDERS: `ϱ₀` first (`d` and `L`
only), then `ϱ`, `N`, `K`, `Mc`, `Ω`, `o`, `κ`, `w`. -/
theorem exists_isLeast_towerFlatVariationalH [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
      (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix κ κ ℂ),
    let vec : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix κ κ ℂ) →
        Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (κ × κ) → ℂ :=
      fun A r ↦ A ⟨r.1.1.1, r.1.1.2⟩ r.1.2.1 r.1.2.2
    let U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ)) := 1
    let Q := (Multiscale.levelLineSumMatrix univ o L K Ω U₁).submatrix id
      (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (κ × κ) →
        ((ι → ZMod (towerSize L N K)) × ι) × (κ × κ))
    let Δ := (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix (Pi.single · 1) U₁)ᴴ *
        Multiscale.covariantCurlMatrix (Pi.single · 1) U₁)).submatrix
      (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (κ × κ) →
        ((ι → ZMod (towerSize L N K)) × ι) × (κ × κ))
      (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (κ × κ) →
        ((ι → ZMod (towerSize L N K)) × ι) × (κ × κ))
    let B : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × (κ × κ) →
        ℂ := fun r ↦ ∑ j, ∑ b : retainedBonds L N K Ω j,
          if retainedLevelBond hΩ j b = r.1 then
            ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * w j b r.2.1 r.2.2 else 0
    let X := vec (ScaledSup.toFun (towerFlatVariationalH (Matrix κ κ ℂ) L K N Ω o w))
    Q *ᵥ X = B ∧ Multiscale.flatLandauCodiff (κ × κ) o L K Ω *ᵥ X = 0 ∧
      ∀ A : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix κ κ ℂ,
        Q *ᵥ vec A = B → Multiscale.flatLandauCodiff (κ × κ) o L K Ω *ᵥ vec A = 0 →
        star X ⬝ᵥ Δ *ᵥ X ≤ star (vec A) ⬝ᵥ Δ *ᵥ vec A ∧
        (star (vec A) ⬝ᵥ Δ *ᵥ vec A = star X ⬝ᵥ Δ *ᵥ X →
          A = ScaledSup.toFun (towerFlatVariationalH (Matrix κ κ ℂ) L K N Ω o w)) := by
  obtain ⟨ϱP, HP⟩ := Multiscale.exists_posDef_multiscaleOneFormOperator_one ι
    (by omega : 1 ≤ L) one_pos
  refine ⟨ϱP, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' κ _ _ w ↦ ?_⟩
  intro vec _ _ Δ B X
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hT := HP ϱ hϱ (towerSize L N K) K Ω o hgeom ho ho' hsep (κ × κ)
  have hγ₀ := Multiscale.cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : Multiscale.IsCellAverage L K Ω (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ)))
      (Multiscale.layerCellSumMatrix o L K Ω 1) 1
      (Multiscale.cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    Multiscale.isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  obtain ⟨⟨h1, h2⟩, hlst, huniq⟩ :=
    Multiscale.isLeast_constrainedMinimizer_multiscaleOneFormOperator_one hgeom ho ho'
      zero_le_one hγ₀ hQ₀ (Multiscale.isUnit_cornerGreenSq_layerCellSumMatrix univ
        (Multiscale.isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ))
      (fun _ ↦ Iff.rfl) hT B
  have hX : X = Multiscale.flatVariationalH (κ × κ) o L K Ω *ᵥ B := by
    funext r
    obtain ⟨⟨⟨x, ν⟩, a, a'⟩, hr⟩ := r
    exact towerFlatVariationalH_apply_apply_eq_mulVec hΩ o w ⟨x, ν⟩ a a'
  refine ⟨?_, ?_, fun A hA1 hA2 ↦ ⟨?_, fun heq ↦ ?_⟩⟩
  · rw [hX]
    exact h1
  · rw [hX]
    exact (mulVec_mulVec _ _ _).symm.trans h2
  · rw [hX]
    exact hlst.2 ⟨vec A, ⟨hA1, by rw [mulVec_mulVec]; exact hA2⟩, rfl⟩
  · have hv := huniq (vec A) hA1 (by rw [mulVec_mulVec]; exact hA2)
      (heq.trans (congrArg (fun v : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
        (κ × κ) → ℂ ↦ star v ⬝ᵥ Δ *ᵥ v) hX))
    funext l
    ext a a'
    exact (congrFun hv ⟨((l.site, l.dir), (a, a')), Or.inl (mem_univ _)⟩).trans
      (congrFun hX ⟨((l.site, l.dir), (a, a')), Or.inl (mem_univ _)⟩).symm

end LatticeGauge
