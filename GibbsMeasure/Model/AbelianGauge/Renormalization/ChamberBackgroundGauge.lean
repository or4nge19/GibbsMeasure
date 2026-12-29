/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockField

/-!
# The gauge function of the photon background step

The photon side of the step (QED3.tex 31a47c5 eq:rg-step-photon-fields l.10574–10581,
eq:rg-step-box-normalization l.10585–10591) as named objects:

* `chamberBackgroundGauge`: the printed `ω_k(A')` of eq:photon-background-one-step
  (l.5804–5809, notation l.22245) as a linear map of `A'`. The print's sign is
  `H_k^ph A_k^min(A') = (H_{k+1}^ph A')_L - dω_k(A')` (l.5807–5808, again `𝓑_k = 𝒜 - dω_k` at
  l.10577–10580); the carrier's background identity
  `existsUnique_chamberPhotonField_chamberBlockMinimizer` has the same sign in link variables
  (`∇ω = η_k dω`: the scalar is the printed `ω_k` unchanged). The value is the witness of that
  uniqueness statement; linearity follows from uniqueness (the print: "The two backgrounds are real
  and linear in `A'`, hence so is `ω_k`", l.5845–5846). Its defining properties:
  `isChamberBackgroundGauge_chamberBackgroundGauge` (zero `(k+1)`-step average and the identity),
  `eq_chamberBackgroundGauge` (uniqueness), and the identity on any fine side `T = L^k (L N)`:
  `chamberPhotonField_chamberBlockMinimizer_eq_sub_gradient`,
  `chamberPhotonField_chamberBlockField_eq_sub_gradient` (`H_k^ph A_k(ζ) = 𝒜 + 𝒵(ζ) - dω_k`,
  l.10601–10604).
* `dotProduct_chamberBlockFluctuation_eq`: `⟨Sq_k ζ, Δ_k Sq_k ζ'⟩ = ⟨ζ, ζ'⟩` for odd `L`
  (l.5765–5768), the corollary of `dotProduct_chamberBlockFluctuation` (RV71 N2).
* `LatticeGauge.Abelian.pi_gaussianReal_sliceBox_toReal_of_pos`: the box mass
  `μ_I(Box_k) = exp(-n_k δε⁰_k)` of eq:rg-step-box-normalization for every box radius `p₀ > 0`
  (the print's `p_{0,k} > 0`, l.10591), alongside the carrier's `1 ≤ q` statement
  `pi_gaussianReal_sliceBox_toReal` (RV71 T2; to be moved next to it in
  `LatticeGauge/Abelian/LineTowerDensity`).

## References

* QED3.tex 31a47c5: §photon primitives l.5739–5847; §RG step l.10560–10604.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]

/-- **The box normalization of one block integration at every positive radius**
([NL1, eq:rg-step-box-normalization], QED3.tex 31a47c5 l.10585–10591, with `p_{0,k} > 0`): for
`q > 0` the box `{|ζ(Υ)| ≤ q}` of the basis coordinates has the mass `μ_I(Box) = exp (-n δε⁰)`
over the `n` sites of the fine torus, `δε⁰ ≥ 0`. The bound `δε⁰ ≤ 2 d e^{-q²/2}` of
`pi_gaussianReal_sliceBox_toReal` needs `q ≥ 1`. -/
theorem pi_gaussianReal_sliceBox_toReal_of_pos (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) :
    (Measure.pi (fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦ gaussianReal 0 1)
        (Set.univ.pi fun _ ↦ Set.Icc (-q) q)).toReal =
      Real.exp (-(Fintype.card (ι → ZMod (L * N)) * sliceBoxEnergy ι L κ N q)) ∧
      0 ≤ sliceBoxEnergy ι L κ N q := by
  refine ⟨?_, sliceBoxEnergy_nonneg ι L κ N q⟩
  have hp0 : 0 < (gaussianReal 0 1 (Set.Icc (-q) q)).toReal :=
    ENNReal.toReal_pos (gaussianReal_Icc_pos hq).ne' (measure_ne_top _ _)
  have hn : (Fintype.card (ι → ZMod (L * N)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 Fintype.card_pos).ne'
  have he : -((Fintype.card (ι → ZMod (L * N)) : ℝ) * sliceBoxEnergy ι L κ N q) =
      (Fintype.card ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) : ℕ) *
        Real.log (gaussianReal 0 1 (Set.Icc (-q) q)).toReal := by
    rw [sliceBoxEnergy]
    field_simp
  rw [pi_gaussianReal_pi_Icc, ENNReal.toReal_pow, he, Real.exp_nat_mul, Real.exp_log hp0]

/-- **Witness below the old range**: the box mass formula at the radius `q = 1/2 < 1`, outside
the range `1 ≤ q` of `pi_gaussianReal_sliceBox_toReal`. -/
theorem pi_gaussianReal_sliceBox_toReal_half (N : ℕ) [NeZero N] :
    (Measure.pi (fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦ gaussianReal 0 1)
        (Set.univ.pi fun _ ↦ Set.Icc (-(1 / 2)) (1 / 2))).toReal =
      Real.exp (-(Fintype.card (ι → ZMod (L * N)) * sliceBoxEnergy ι L κ N (1 / 2))) :=
  (pi_gaussianReal_sliceBox_toReal_of_pos N (by norm_num)).1

end LatticeGauge.Abelian

namespace AbelianGauge

/-! ### The normalisation of the photon fluctuation -/

section Fluctuation

variable (L : ℕ) [NeZero L] (N k : ℕ) [NeZero N] {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The normalisation of `Sq_k`** (QED3.tex 31a47c5 l.5765–5768): with the printed
`Δ_k = L^k lineCoarseForm`, `⟨Sq_k ζ, Δ_k Sq_k ζ'⟩ = ⟨ζ, ζ'⟩` for odd `L` (the basis vectors lie in
the fluctuation space, `sliceProjection_mul_sliceBasis`, and are orthonormal,
`transpose_sliceBasis_mul_self`). -/
theorem dotProduct_chamberBlockFluctuation_eq (hL : Odd L)
    (ζ ζ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    chamberBlockFluctuation L N k b ζ ⬝ᵥ
        (((L : ℝ) ^ k • lineCoarseForm L (L * N) k) *ᵥ chamberBlockFluctuation L N k b ζ') =
      ζ ⬝ᵥ ζ' := by
  classical
  rw [dotProduct_chamberBlockFluctuation L N k b hL, mulVec_mulVec,
    sliceProjection_mul_sliceBasis hL b, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    transpose_sliceBasis_mul_self, one_mulVec]

end Fluctuation

/-! ### The gauge function `ω_k(A')` -/

section BackgroundGauge

variable (L : ℕ) [NeZero L] (N k : ℕ) [NeZero N]

/-- The photon field is homogeneous in the block field. -/
theorem chamberPhotonField_smul {T : ℕ} (hT : T = L ^ k * N) (c : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberPhotonField L k N hT (c • A) = (c : ℂ) • chamberPhotonField L k N hT A := by
  funext l
  simp only [chamberPhotonField, map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

/-- The block minimiser is additive. -/
theorem chamberBlockMinimizer_add (A B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberBlockMinimizer L N k (A + B) =
      chamberBlockMinimizer L N k A + chamberBlockMinimizer L N k B := by
  simp only [chamberBlockMinimizer, map_add, smul_add]

/-- The block minimiser is homogeneous. -/
theorem chamberBlockMinimizer_smul (c : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberBlockMinimizer L N k (c • A) = c • chamberBlockMinimizer L N k A := by
  rw [chamberBlockMinimizer, chamberBlockMinimizer, map_smul]
  exact smul_comm _ _ _

/-- **The defining property of `ω_k(A')`** (QED3.tex 31a47c5 eq:photon-background-one-step
l.5804–5809): the real scalar `ω` on the level-`k` torus `(ℤ/L^k (L N))³` (in the tower
labelling `towerSize L (L N) k`) has zero `(k+1)`-step average, `𝐐_{k+1} ω = 0` (l.5805), and
`H_k^ph A_k^min(A') = (H_{k+1}^ph A')_L - dω` (l.5807–5808), in link variables
`chamberPhotonField (A_k^min(A')) = L^{1/2} chamberPhotonField_{k+1} A' - ∇ω`. -/
def IsChamberBackgroundGauge (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ω : (Fin 3 → ZMod (towerSize L (L * N) k)) → ℝ) : Prop :=
  torusSiteAverage L N (iterSiteAverage L (L * N) k ω) = 0 ∧
    chamberPhotonField L k (L * N) rfl (chamberBlockMinimizer L N k A') =
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N (by ring : L ^ k * (L * N) = L ^ (k + 1) * N) A' -
        fun l ↦ (linkTransport (towerSize_eq k) (gradient (Pi.single · 1) ω) l : ℂ)

/-- **`ω_k(A')` exists and is unique** (QED3.tex 31a47c5 l.5804–5809, proof l.5817–5847):
`existsUnique_chamberPhotonField_chamberBlockMinimizer`. -/
theorem existsUnique_isChamberBackgroundGauge (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    ∃! ω, IsChamberBackgroundGauge L N k A' ω :=
  existsUnique_chamberPhotonField_chamberBlockMinimizer L N k _ A'

/-- The defining property is additive. -/
theorem IsChamberBackgroundGauge.add {A B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {ωA ωB : (Fin 3 → ZMod (towerSize L (L * N) k)) → ℝ}
    (hA : IsChamberBackgroundGauge L N k A ωA) (hB : IsChamberBackgroundGauge L N k B ωB) :
    IsChamberBackgroundGauge L N k (A + B) (ωA + ωB) := by
  refine ⟨by rw [map_add, map_add, hA.1, hB.1, add_zero], ?_⟩
  funext l
  have hAl := congrFun hA.2 l
  have hBl := congrFun hB.2 l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hAl hBl
  simp only [chamberBlockMinimizer_add, chamberPhotonField_add, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, map_add, Complex.ofReal_add, hAl, hBl]
  ring

/-- The defining property is homogeneous. -/
theorem IsChamberBackgroundGauge.smul {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {ω : (Fin 3 → ZMod (towerSize L (L * N) k)) → ℝ} (hA : IsChamberBackgroundGauge L N k A ω)
    (c : ℝ) : IsChamberBackgroundGauge L N k (c • A) (c • ω) := by
  refine ⟨by rw [map_smul, map_smul, hA.1, smul_zero], ?_⟩
  funext l
  have hAl := congrFun hA.2 l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hAl
  simp only [chamberBlockMinimizer_smul, chamberPhotonField_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, map_smul, Complex.ofReal_mul, hAl]
  ring

/-- **The gauge function of the background step** `ω_k(A')` (QED3.tex 31a47c5
eq:photon-background-one-step l.5804–5809; `𝓑_k = 𝒜 - dω_k`, l.10577–10580; notation l.22245),
in the print's sign: the unique real scalar on the level-`k` torus with zero `(k+1)`-step average
and `H_k^ph A_k^min(A') = (H_{k+1}^ph A')_L - dω_k(A')` (`IsChamberBackgroundGauge`). The value is
the witness of `existsUnique_isChamberBackgroundGauge`; it is linear in `A'` by uniqueness
(l.5845–5846). In link variables it is the printed scalar unchanged (`∇ω = η_k dω`). -/
def chamberBackgroundGauge :
    (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →ₗ[ℝ]
      (Fin 3 → ZMod (towerSize L (L * N) k)) → ℝ where
  toFun A' := (existsUnique_isChamberBackgroundGauge L N k A').exists.choose
  map_add' A B := (existsUnique_isChamberBackgroundGauge L N k (A + B)).unique
    (existsUnique_isChamberBackgroundGauge L N k (A + B)).exists.choose_spec
    ((existsUnique_isChamberBackgroundGauge L N k A).exists.choose_spec.add L N k
      (existsUnique_isChamberBackgroundGauge L N k B).exists.choose_spec)
  map_smul' c A := (existsUnique_isChamberBackgroundGauge L N k (c • A)).unique
    (existsUnique_isChamberBackgroundGauge L N k (c • A)).exists.choose_spec
    ((existsUnique_isChamberBackgroundGauge L N k A).exists.choose_spec.smul L N k c)

/-- **`ω_k(A')` has its defining property**: zero `(k+1)`-step average and the background
identity. -/
theorem isChamberBackgroundGauge_chamberBackgroundGauge
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    IsChamberBackgroundGauge L N k A' (chamberBackgroundGauge L N k A') :=
  (existsUnique_isChamberBackgroundGauge L N k A').exists.choose_spec

/-- **`ω_k(A')` is the only scalar with its defining property.** -/
theorem eq_chamberBackgroundGauge {A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {ω : (Fin 3 → ZMod (towerSize L (L * N) k)) → ℝ} (h : IsChamberBackgroundGauge L N k A' ω) :
    ω = chamberBackgroundGauge L N k A' :=
  (existsUnique_isChamberBackgroundGauge L N k A').unique h
    (isChamberBackgroundGauge_chamberBackgroundGauge L N k A')

/-- **`𝐐_{k+1} ω_k(A') = 0`** (QED3.tex 31a47c5 l.5805). -/
theorem torusSiteAverage_iterSiteAverage_chamberBackgroundGauge
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    torusSiteAverage L N (iterSiteAverage L (L * N) k (chamberBackgroundGauge L N k A')) = 0 :=
  (isChamberBackgroundGauge_chamberBackgroundGauge L N k A').1

/-- **The background identity with the named gauge function on any fine side** (QED3.tex 31a47c5
eq:photon-background-one-step l.5807–5808, `𝓑_k = 𝒜 - dω_k` l.10577–10580): on the level-`k`
torus `(ℤ/T)³`, `T = L^k (L N)`, `H_k^ph A_k^min(A') = L^{1/2} H_{k+1}^ph A' - ∇ω_k(A')` in link
variables, `ω_k(A')` read on `(ℤ/T)³` (`siteTransport`); the term `L^{1/2} H_{k+1}^ph A'` is
`𝒜 = 𝒜'_L` (`connectionScale_chamberPhotonField_fst`). -/
theorem chamberPhotonField_chamberBlockMinimizer_eq_sub_gradient {T : ℕ}
    (hT : T = L ^ k * (L * N)) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberPhotonField L k (L * N) hT (chamberBlockMinimizer L N k A') =
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N (hT.trans h) A' -
        fun l ↦ (gradient (Pi.single · 1)
          (siteTransport ((towerSize_eq k).trans hT.symm) (chamberBackgroundGauge L N k A')) l :
            ℂ) := by
  subst hT
  rw [gradient_siteTransport]
  exact (isChamberBackgroundGauge_chamberBackgroundGauge L N k A').2

variable {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The background identity of the photon block field with the named gauge function**
(QED3.tex 31a47c5 l.10601–10604: `H_k^ph A_k(ζ) = 𝒜 + 𝒵(ζ) - dω_k`), on any fine side
`T = L^k (L N)`: `𝒜 = L^{1/2} H_{k+1}^ph A'`, `𝒵(ζ) = H_k^ph Sq_k ζ`, `ω_k = ω_k(A')`. -/
theorem chamberPhotonField_chamberBlockField_eq_sub_gradient {T : ℕ}
    (hT : T = L ^ k * (L * N)) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    chamberPhotonField L k (L * N) hT (chamberBlockField L N k b A' ζ) =
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N (hT.trans h) A' +
          chamberPhotonField L k (L * N) hT (chamberBlockFluctuation L N k b ζ) -
        fun l ↦ (gradient (Pi.single · 1)
          (siteTransport ((towerSize_eq k).trans hT.symm) (chamberBackgroundGauge L N k A')) l :
            ℂ) := by
  rw [chamberBlockField, chamberPhotonField_add,
    chamberPhotonField_chamberBlockMinimizer_eq_sub_gradient L N k hT h]
  abel

end BackgroundGauge

end AbelianGauge
