/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCharge
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CrossFock
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GeneratorSupport
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.BoxReflection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection

/-!
# The subvolume substitution at the chamber activities

NLM1 eq:rgnl-subvolume-substitution (QED3.tex:12425–12435 at 31a47c5) at the localized
fluctuation activities `F = chamberFiniteActivity` of the source's polymer family, the connected
polymers of the torus (QED3.tex:12012–12024): for every union `U` of cubes,
`∑_{Y ⊆ U} F(Y) = I_{1_U} 𝒱`, `𝒱 = ad ∑_{X ⊆ U} (E_{≤3}(X) + I(X)) - ∑_{X ⊆ U} I(X)`.

* `Matrix.holderQuotient_apply_ne_zero`: a Hölder quotient only reads the two sites of its pair.
* `AffineSignedPerm.fromCols_zero_evalMatrix_eq_submatrix`: the fluctuation fields of the chamber
  (`fromCols 0 (evalMatrix H δ)`, no shift of the unit labels) are evaluation matrices with zero
  Hölder rows at the unit labels, the shape of `interpolate_secondFamily_weakened_eq_zero`.
* `AffineSignedPerm.barWeakenedMeanField_row_congr`: the rows of the barred field
  `H̄ = (1 ⊗ V') H(-B) (1 ⊗ V)` only read the parameters of their component.
* `LatticeGauge.Abelian.weakenedBasisFluctuation_piCongrRight_iccNeg`: the weakened photon field
  is odd under the box reflection `z ↦ -z` (QED3.tex:12481–12483).
* `AbelianGauge.sum_chamberFiniteActivity_filter_subset` (reduction of
  eq:rgnl-subvolume-substitution to the leg locality of `E_{≤3}` and `I`, and to the ranges of the
  penalized operators): the vanishing of the disconnected terms is
  `interpolate_secondFamily_weakened_eq_zero`, and the sum is
  `sum_finiteActivity_fluctuationShift_filter_subset`.
* `AffineSignedPerm.torusSupDist_le_of_penalizedOperatorC_torusBlocks`,
  `AffineSignedPerm.circleDist_lt_of_coarsePenaltyInverse_torusBlocks`: the ranges `hA`, `hAb`,
  `hA₀`, `hloc` at the aligned torus blocks (sup range `L^{k+1}`; the first at every coarse phase,
  through `AffineSignedPerm.blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits`).
* `AffineSignedPerm.bondDifferenceC_apply_ne_zero`,
  `AffineSignedPerm.exists_of_reconstructionInC_apply_ne_zero`,
  `AffineSignedPerm.eq_of_reconstructionOutC_apply_ne_zero`,
  `AffineSignedPerm.exists_of_barRow_apply_ne_zero`: the columns of the reconstruction rows of a
  unit label over `Y` lie over `Y`.
* `ExteriorAlgebra.pairMap_shiftRows_fromBlocks_mem_supportSpan_range_inl_union`,
  `Extraction.localSubstitutionMap_mem_supportSpan_isActivityLeg`,
  `Extraction.diagBilin_mem_supportAlg_of_mem`, `Extraction.localInteraction_mem_supportAlg_of_mem`:
  the sharp shifts, `sub_{Y,B}` and the mass form keep the unit labels and the legs admissible for
  `Y`; `Extraction.cubeNeighbours_inter_nonempty_of_isActivityLeg`: admissible legs are attached.
* `AbelianGauge.firstActivity_weakenedFirstFamily_mem_supportAlg_isActivityLeg` (the premise `h₃`)
  and `AbelianGauge.sum_chamberFiniteActivity_filter_subset_torusBlocks` (reduction of
  eq:rgnl-subvolume-substitution at the chamber blocks to the leg locality of `E(X)` and `y(X)`).
* `ExteriorAlgebra.map_extendByZero_lexMap_mem_supportAlg_image`,
  `Extraction.remainder_mem_supportAlg_of_mem`, `Extraction.mem_supportAlg_of_mem_adjoin_gen`,
  `AbelianGauge.remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`,
  `AbelianGauge.localInteraction_zero_mem_supportAlg_isActivityLeg`: that leg locality at the
  chamber data (`E = 𝓔^r` for `𝓔 ∈ K_k^{x,ℂ}`, `y` the mass term).

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, prop:rgnl-symmetries and its proof.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge Localization
open scoped Kronecker

namespace Matrix

variable {Q V s 𝕜 R : Type*} [DecidableEq V] [DecidableEq s] [RCLike 𝕜]

/-- **A Hölder quotient only reads the two sites of its pair**: a nonzero entry
`(δ_U)((q, σ), b)` has `b` at `fst q` or at `snd q`. -/
theorem holderQuotient_apply_ne_zero [HolderPhase R s 𝕜] {fst snd : Q → V} {D : Q → ℝ}
    {U : Q → R} {q : Q × s} {b : V × s} (h : holderQuotient fst snd D U q b ≠ 0) :
    b.1 = fst q.1 ∨ b.1 = snd q.1 := by
  by_contra hb
  have h₁ : b.1 ≠ fst q.1 := fun h' ↦ hb (Or.inl h')
  have h₂ : b.1 ≠ snd q.1 := fun h' ↦ hb (Or.inr h')
  have hb' : b ≠ (fst q.1, q.2) := fun h' ↦ h₁ (by rw [h'])
  exact h (by simp [holderQuotient, h₂, hb'])

end Matrix

namespace AffineSignedPerm

/-- **A field without unit columns is an evaluation matrix**: `fromCols 0 (evalMatrix H δ)` is
`evalMatrix H δ'` read through the legs, with `δ'` the Hölder rows `δ` extended by zero rows at the
unit labels. -/
theorem fromCols_zero_evalMatrix_eq_submatrix {V B C Q : Type*} [Fintype C] (H : Matrix C V ℂ)
    (δ : Matrix Q C ℂ) :
    fromCols (0 : Matrix V B ℂ) (evalMatrix H δ) =
      (evalMatrix H (fromRows δ (0 : Matrix B C ℂ))).submatrix id
        (Sum.elim (fun b ↦ Sum.inr (Sum.inr b)) (Sum.map id Sum.inl)) := by
  ext v j
  rcases j with b | x | q
  · simp [evalMatrix_apply_inr]
  · simp
  · simp [evalMatrix_apply_inr]

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ}
  (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (V V' : Matrix s s ℂ)

/-- **The rows of the barred field only read the parameters of their component** (NLM1 §5.2,
`H̄(t) = (1 ⊗ V') H(t, -B) (1 ⊗ V)`; `1 ⊗ V'` is diagonal in the sites): under the range
hypothesis of `weakenedMeanField_row_congr` at the data of `-B`, the rows `x` of `H̄(t)` and
`H̄(t')` agree when `Y` is closed for `t, t'`, `t = t'` on `Y` and `x` is attached to `Y`. -/
theorem barWeakenedMeanField_row_congr (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL⁻¹ z⁻¹ ψ⁻¹ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) (Y : Finset (Fin (n + 1) → ZMod K))
    (t t' : (Fin (n + 1) → ZMod K) → ℂ)
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) :
    barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V' t x =
      barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V' t' x := by
  have hrow : ∀ y, (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL⁻¹ a b z⁻¹ ψ⁻¹ t) x y =
      (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL⁻¹ a b z⁻¹ ψ⁻¹ t') x y :=
    fun y ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun x' _ ↦ ?_
      by_cases hx' : x.1 = x'.1
      · rw [weakenedMeanField_row_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL⁻¹ a b z⁻¹ ψ⁻¹ hn hsc hA hR Y t t'
          hY htt' x' fun k hk ↦ hx k (by rwa [hx'])]
      · simp only [kroneckerMap_apply, Matrix.one_apply_ne hx', zero_mul]
  funext e
  simp only [barWeakenedMeanField]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum_congr rfl fun y _ ↦ by rw [hrow y]

end AffineSignedPerm

namespace AffineSignedPerm

section TorusBlocks

open ChamberDirac

variable {s : Type*} [DecidableEq s] [Fintype s] {ℓ L J : ℕ} [NeZero ℓ] [NeZero L] [NeZero J]

/-- **The fine mean of a coarse mean at complex phases** (home: `DeterminantExpansionGauge`, the
general form of `blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits`): for blocks `β` of
equal size and coarse blocks `π`, `𝒬♯(ψ) Π_π(χ) 𝒬(ψ) = Π_{π ∘ β}((χ ∘ β) ψ)` (FBM1 (block-algebra)
`𝒬_k^♯ P_L 𝒬_k = Π_L` at the coarse phases `χ`). -/
theorem blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits {V B B' : Type*} [Fintype V]
    [DecidableEq B] [Fintype B] [DecidableEq B'] [Finite B'] (β : V → B) {N₁ : ℕ}
    (hN : ∀ e, #{v | β v = e} = N₁) (π : B → B') (ψ : V → ℂˣ) (χ : B → ℂˣ) :
    blockLiftUnits (s := s) β ψ * blockMeanUnits π χ * blockAverageUnits β ψ =
      blockMeanUnits (π ∘ β) (fun v ↦ χ (β v) * ψ v) := by
  have := Fintype.ofFinite B'
  rw [← blockLiftUnits_mul_blockAverageUnits π χ]
  simp only [Matrix.mul_assoc]
  rw [blockAverageUnits_mul_blockAverageUnits β ψ hN π χ, ← Matrix.mul_assoc,
    blockLiftUnits_mul_blockLiftUnits β ψ π χ, blockLiftUnits_mul_blockAverageUnits]

/-- **The penalized operator has sup range `L ℓ` at the aligned torus blocks** (the premises `hA`,
`hAb`, `hA₀` of `AbelianGauge.sum_chamberFiniteActivity_filter_subset` at the chamber blocks): on
`(ℤ/ℓ L J)³` with the reduction `torusCast`, the unit blocks `torusBlockIndex ℓ (L J)` and their
coarse blocks `torusBlockIndex L J`, the penalized operator joins only sites within `L ℓ`, at
every complex connection `z`, phase `ψ`, coarse phase `ψ_L` and penalty coefficients `cf`: the
Dirac part has range `1`, the penalty pieces live on the blocks of side `L ℓ`
(`blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits`,
`eq_of_penaltyPiece_blockMeanUnits_ne_zero`). -/
theorem torusSupDist_le_of_penalizedOperatorC_torusBlocks (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (z : CubicalCell (Fin 3 → ZMod (ℓ * (L * J))) (Fin 3) 1 → ℂ)
    (ψ : (Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3) → ℂˣ) (cf : Bool × Bool → ℂ)
    {ψL : (Fin 3 → ZMod (L * J)) → ℂˣ}
    {d e : ((Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3)) × s}
    (h : penalizedOperatorC γ w ρ (ZMod.torusCast _) (torusBlockIndex ℓ (L * J)) M Γ
      (torusBlockIndex L J) ψL z ψ cf d e ≠ 0) :
    ZMod.torusSupDist d.1.1 e.1.1 ≤ L * ℓ := by
  have hp : ∀ μ : Fin 3, ZMod.torusCast (ℓ * (L * J)) (Pi.single μ 1) = Pi.single μ 1 :=
    ZMod.torusCast_single _
  have hLℓ : 0 < L * ℓ := Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ))
  unfold penalizedOperatorC at h
  refine torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M hp hLℓ
    (fun a x e' h' ↦ ?_) h
  rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits
    (s := s) (fun v : (Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3) ↦
      torusBlockIndex ℓ (L * J) v.1) AbelianGauge.card_filter_torusBlockIndex_fst_eq
    (torusBlockIndex L J) ψ ψL] at h'
  have hb := eq_of_penaltyPiece_blockMeanUnits_ne_zero
    (β := fun v : (Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3) ↦
      torusBlockIndex L J (torusBlockIndex ℓ (L * J) v.1))
    (β₁ := fun v : (Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3) ↦
      torusBlockIndex ℓ (L * J) v.1) (fun v v' hv ↦ by rw [hv]) Γ ψ _ a h'
  exact ZMod.torusSupDist_le_iff.2 fun ν ↦ (circleDist_lt_of_block_eq hp
    (β := fun x ↦ torusBlockIndex L J (torusBlockIndex ℓ (L * J) x))
    (fun x ↦ (AbelianGauge.isTorusBlocks_torusBlockIndex_comp ℓ L J).exists_photonCube hLℓ hp x)
    hb ν).le

/-- **The coarse penalty inverse stays in the coarse block** (the premise `hloc` of
`AbelianGauge.sum_chamberFiniteActivity_filter_subset` at the chamber blocks): with the blocks of
`torusSupDist_le_of_penalizedOperatorC_torusBlocks`, if `𝒬♯(ψ)(d, e) ≠ 0` and
`(𝓑_{k,0} 𝒬(ψ))(e, x) ≠ 0` (`𝓑_{k,0} = b⁻¹ (1 - P_L) + (b + c)⁻¹ P_L`, `coarsePenaltyInverse_zero`)
then `d` and `x` lie in one block of side `L ℓ`, so they are within `L ℓ - 1` in every
coordinate, at any coarse phases `ψ_L` of `𝒬`. -/
theorem circleDist_lt_of_coarsePenaltyInverse_torusBlocks (Γ : Matrix s s ℂ) (b c : ℝ)
    (ψ : (Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3) → ℂˣ)
    {ψL : (Fin 3 → ZMod (L * J)) → ℂˣ}
    {d x : ((Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3)) × s}
    {e : (Fin 3 → ZMod (L * J)) × s}
    (hd : blockLiftUnits (fun v : (Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3) ↦
      torusBlockIndex ℓ (L * J) v.1) ψ d e ≠ 0)
    (hx : (coarsePenaltyInverse ((1 : Matrix (Fin 3 → ZMod (L * J)) (Fin 3 → ZMod (L * J)) ℂ) ⊗ₖ
      Γ) (blockMeanUnits (s := s) (torusBlockIndex (ι := Fin 3) L J) ψL) b c 0 *
      blockAverageUnits (s := s) (fun v : (Fin 3 → ZMod (ℓ * (L * J))) × SignedPerm (Fin 3) ↦
        torusBlockIndex ℓ (L * J) v.1) ψ) e x ≠ 0) (μ : Fin 3) :
    circleDist (d.1.1 μ - x.1.1 μ) < L * ℓ := by
  have hp : ∀ μ : Fin 3, ZMod.torusCast (ℓ * (L * J)) (Pi.single μ 1) = Pi.single μ 1 :=
    ZMod.torusCast_single _
  have hLℓ : 0 < L * ℓ := Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ))
  rw [coarsePenaltyInverse_zero, Matrix.mul_apply] at hx
  obtain ⟨e', -, he'⟩ := exists_ne_zero_of_sum_ne_zero hx
  have h1 := left_ne_zero_of_mul he'
  have h2 := right_ne_zero_of_mul he'
  rw [blockAverageUnits_apply] at h2
  rw [blockLiftUnits_apply] at hd
  have hx' : torusBlockIndex ℓ (L * J) x.1.1 = e'.1 := (ite_ne_right_iff.1 h2).1.1
  have hd' : torusBlockIndex ℓ (L * J) d.1.1 = e.1 := (ite_ne_right_iff.1 hd).1.1
  have hπ : torusBlockIndex L J e.1 = torusBlockIndex L J e'.1 := by
    by_cases hee : e = e'
    · rw [hee]
    · have hP : blockMeanUnits (s := s) (torusBlockIndex (ι := Fin 3) L J) ψL e e' ≠ 0 :=
        fun h0 ↦ h1 (by simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_ne hee, h0])
      rw [blockMeanUnits_apply] at hP
      exact (ite_ne_right_iff.1 hP).1.1
  refine circleDist_lt_of_block_eq hp
    (β := fun x ↦ torusBlockIndex L J (torusBlockIndex ℓ (L * J) x))
    (fun x ↦ (AbelianGauge.isTorusBlocks_torusBlockIndex_comp ℓ L J).exists_photonCube hLℓ hp x)
    ?_ μ
  change torusBlockIndex L J (torusBlockIndex ℓ (L * J) d.1.1) =
    torusBlockIndex L J (torusBlockIndex ℓ (L * J) x.1.1)
  rw [hd', hx', hπ]

end TorusBlocks

section RowSupport

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] {B : Type*} [DecidableEq B]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [Fintype X] [Fintype s] in
/-- **A difference of type `i` joins a site to itself or to its neighbour of type `i`.** -/
theorem bondDifferenceC_apply_ne_zero (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (i : Fin (n + 2))
    {v c : (X × SignedPerm (Fin (n + 1))) × s} (h : bondDifferenceC p γ w ρ z i v c ≠ 0) :
    c.1 = v.1 ∨ c.1 = chamberNeighbor p v.1 i := by
  by_contra hc
  rw [not_or] at hc
  exact h (by simp [bondDifferenceC, hoppingMatrix_apply, Ne.symm hc.1, Ne.symm hc.2])

/-- **The columns of the first reconstruction row** (`T^{(1)}_Y`, [RN1,
eq:rg-reconstruction-two-pieces]): a nonzero entry `T^{(1)}_Y(a, c)` has `c` over a site `v` of the
block `a` or over `Y` (the bonds of the last type leaving `Y` are removed by `outDiag`). -/
theorem exists_of_reconstructionInC_apply_ne_zero (β : X → B) (Y : Set X)
    [DecidablePred (· ∈ Y)] (η b μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    {a : B × s} {c : (X × SignedPerm (Fin (n + 1))) × s}
    (h : reconstructionInC p γ w ρ β Y η b μ z ψ a c ≠ 0) :
    ∃ v : X, β v = a.1 ∧ (c.1.1 = v ∨ c.1.1 ∈ Y) := by
  rw [reconstructionInC, Matrix.mul_apply] at h
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
  have hQ := left_ne_zero_of_mul hv
  have hR := right_ne_zero_of_mul hv
  rw [blockAverageUnits_apply] at hQ
  refine ⟨v.1.1, (ite_ne_right_iff.1 hQ).1.1, ?_⟩
  by_contra hc
  rw [not_or] at hc
  have hvc : v ≠ c := fun e ↦ hc.1 (by rw [e])
  have hi : ∀ j : Fin (n + 1), bondDifferenceC p γ w ρ z j.castSucc v c = 0 := fun j ↦ by
    by_contra h'
    rcases bondDifferenceC_apply_ne_zero p γ w ρ z _ h' with e | e
    · exact hc.1 (by rw [e])
    · exact hc.1 (by rw [e, chamberNeighbor_fst_of_ne p _ (Fin.castSucc_ne_last j)])
  have key : (∑ i, bondDifferenceC p γ w ρ z i -
      outDiag (s := s) p Y * bondDifferenceC p γ w ρ z (Fin.last (n + 1)) :
        Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
          v c = 0 := by
    rw [Matrix.sub_apply, Matrix.sum_apply, Fin.sum_univ_castSucc,
      Finset.sum_eq_zero fun j _ ↦ hi j, zero_add, outDiag, diagonal_mul]
    by_cases h0 : bondDifferenceC p γ w ρ z (Fin.last (n + 1)) v c = 0
    · rw [h0, mul_zero, sub_zero]
    · rcases bondDifferenceC_apply_ne_zero p γ w ρ z _ h0 with e | e
      · exact absurd (by rw [e]) hc.1
      · rw [ite_eq_right fun hY ↦ hc.2 (by rw [e]; exact hY), one_mul, sub_self]
  exact hR (by simp only [Matrix.add_apply, Matrix.smul_apply, key, smul_zero,
    Matrix.one_apply_ne hvc, zero_add])

/-- **The columns of the second reconstruction row** (`T^{(2)}_Y`): a nonzero entry
`T^{(2)}_Y(a, c)` has `c` over a site of the block `a`. -/
theorem eq_of_reconstructionOutC_apply_ne_zero (β : X → B) (Y : Set X) [DecidablePred (· ∈ Y)]
    (η b h : ℝ) (ψ : X → ℂˣ) {a : B × s} {c : (X × SignedPerm (Fin (n + 1))) × s}
    (hne : reconstructionOutC p γ w ρ β Y η b h ψ a c ≠ 0) : β c.1.1 = a.1 := by
  rw [reconstructionOutC, Matrix.smul_apply, Matrix.mul_apply] at hne
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  have h1 := left_ne_zero_of_mul hv
  have h2 := right_ne_zero_of_mul hv
  rw [hoppingMatrix_apply] at h2
  have hvc : v.1 = c.1 := (ite_ne_right_iff.1 h2).1
  rw [outDiag, mul_diagonal] at h1
  have h3 := left_ne_zero_of_mul h1
  rw [blockAverageUnits_apply] at h3
  rw [← hvc]
  exact (ite_ne_right_iff.1 h3).1.1

omit [AddCommGroup X] [DecidableEq s] in
/-- **The barred rows keep the sites of their entries**: a nonzero entry of `C' M C` (`1 ⊗ C'`,
`1 ⊗ C` diagonal in the sites) comes from a nonzero entry of `M` at the same block and site. -/
theorem exists_of_barRow_apply_ne_zero [Fintype B] (C C' : Matrix s s ℂ)
    (M : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) {a : B × s}
    {c : (X × SignedPerm (Fin (n + 1))) × s} (h : barRow C C' M a c ≠ 0) :
    ∃ α α', M (a.1, α) (c.1, α') ≠ 0 := by
  rw [barRow, Matrix.mul_apply] at h
  obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hu'
  have h2 := right_ne_zero_of_mul hu'
  rw [Matrix.mul_apply] at h1
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := left_ne_zero_of_mul hu
  have h4 := right_ne_zero_of_mul hu
  rw [kroneckerMap_apply] at h2 h3
  have e1 : a.1 = u.1 := by
    by_contra hne
    exact h3 (by rw [Matrix.one_apply_ne hne, zero_mul])
  have e2 : u'.1 = c.1 := by
    by_contra hne
    exact h2 (by rw [Matrix.one_apply_ne hne, zero_mul])
  refine ⟨u.2, u'.2, ?_⟩
  rwa [e1, ← e2]

end RowSupport

end AffineSignedPerm

namespace ExteriorAlgebra

/-- **A shift of the right legs by left legs keeps the span of all left labels and a set of right
labels**: `ψ_x ↦ ψ_x + ∑_v C x v Ψ_v` (the rows of `fromBlocks 0 0 C 0`) fixes the left
generators and adds only left generators to the right ones. -/
theorem pairMap_shiftRows_fromBlocks_mem_supportSpan_range_inl_union {R : Type*} [CommRing R]
    {α β : Type*} [Fintype α] [Fintype β] [LinearOrder (α ⊕ β)] (U : Finset (α ⊕ β))
    (C C' : Matrix β α R) {Aβ : Set β} {v : (α ⊕ β) ×ₗ Fin 2 → R}
    (hv : v ∈ supportSpan R (Set.range Sum.inl ∪ Sum.inr '' Aβ)) :
    pairMap (shiftRows U (fromBlocks 0 0 C 0)) (shiftRows U (fromBlocks 0 0 C' 0)) v ∈
      supportSpan R (Set.range Sum.inl ∪ Sum.inr '' Aβ) := by
  refine pairMap_mem_supportSpan _ _ (fun j hj k hk ↦ ?_) hv
  rcases k with u | y
  · exact Or.inl ⟨u, rfl⟩
  rcases j with u' | y'
  · exfalso
    rcases hk with hk | hk <;> exact hk (by simp [shiftRows])
  have hyy : y' = y := by
    by_contra hne
    rcases hk with hk | hk <;> exact hk (by simp [shiftRows, Ne.symm hne])
  subst hyy
  rcases hj with ⟨u, hu⟩ | ⟨y'', hy'', hyy⟩
  · exact absurd hu (by simp)
  · exact Or.inr ⟨y', Sum.inr_injective hyy ▸ hy'', rfl⟩

/-- **The extension by zero along an injection carries the span of `A` into that of `g '' A`.** -/
theorem extendByZero_lexMap_mem_supportSpan_image {R : Type*} [CommRing R] {κ κ' : Type*}
    {g : κ → κ'} (hg : Function.Injective g) {A : Set κ} {v : κ ×ₗ Fin 2 → R}
    (hv : v ∈ supportSpan R A) :
    Function.ExtendByZero.linearMap R R (lexMap g) v ∈ supportSpan R (g '' A) := by
  refine mem_supportSpan.2 fun q hq ↦ ?_
  rw [Function.ExtendByZero.linearMap_apply]
  by_cases h : ∃ p, lexMap g p = q
  · obtain ⟨p, rfl⟩ := h
    rw [(lexMap_injective hg).extend_apply]
    exact mem_supportSpan.1 hv p fun hp ↦ hq ⟨(ofLex p).1, hp, rfl⟩
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply]

/-- **The extension by zero along an injection carries the subalgebra of `A` into that of
`g '' A`.** -/
theorem map_extendByZero_lexMap_mem_supportAlg_image {R : Type*} [CommRing R] {κ κ' : Type*}
    {g : κ → κ'} (hg : Function.Injective g) {A : Set κ}
    {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (hx : x ∈ supportAlg R A) :
    map (Function.ExtendByZero.linearMap R R (lexMap g)) x ∈ supportAlg R (g '' A) :=
  map_mem_supportAlg _ (fun _ hv ↦ extendByZero_lexMap_mem_supportSpan_image hg hv) hx

end ExteriorAlgebra

namespace AbelianGauge.Extraction

open AffineSignedPerm

/-- **The local substitution keeps the legs attached to a polymer**: if the rows `T₁, T₂, T̄₁, T̄₂`
of the unit labels `U` only have columns over `X`, then `sub` carries the span of the unit labels
and of the activity legs admissible for `X` into itself (an ordinary column over `X` is admissible,
and a boundary pair `(x, x^{(3)})` with `x` over `X` is an admissible bond of type `3`). -/
theorem localSubstitutionMap_mem_supportSpan_isActivityLeg {N sc K : ℕ} {s B₁ : Type*}
    [NeZero N] [Fintype s] [Fintype B₁] [LinearOrder (FirstLeg N sc s B₁)]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (U : Finset (B₁ × s))
    (T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ) {X : Finset (Fin 3 → ZMod K)}
    (hT : ∀ a ∈ U, ∀ c, (T₁ a c ≠ 0 ∨ T₂ a c ≠ 0 ∨ T₁b a c ≠ 0 ∨ T₂b a c ≠ 0) →
      cubeIndex sc K c.1.1 ∈ X)
    {v : FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ (Set.range Sum.inl ∪ Sum.inr '' {ξ | IsActivityLeg p sc K X ξ})) :
    localSubstitutionMap p U T₁ T₂ T₁b T₂b v ∈
      supportSpan ℂ (Set.range Sum.inl ∪ Sum.inr '' {ξ | IsActivityLeg p sc K X ξ}) := by
  refine pairMap_mem_supportSpan _ _ (fun j hj k hk ↦ ?_) hv
  rcases k with b' | ξ
  · exact Or.inl ⟨b', rfl⟩
  refine Or.inr ⟨ξ, ?_, rfl⟩
  by_cases hjU : j ∈ U.map Function.Embedding.inl
  · obtain ⟨a, ha, hja⟩ := mem_map.1 hjU
    rw [Function.Embedding.inl_apply] at hja
    subst hja
    rcases ξ with c | πα
    · have e : ∀ T T' : Matrix (B₁ × s) (ChamberSite N × s) ℂ,
          substRows (U.map Function.Embedding.inl) (substitutionRows p T T')
            (Sum.inr (Sum.inl c)) (Sum.inl a) = T a c :=
        fun T T' ↦ by unfold substRows; rw [Matrix.of_apply, ite_eq_left hjU]; rfl
      rw [e, e] at hk
      exact hT a ha c (hk.elim Or.inl fun h ↦ Or.inr (Or.inr (Or.inl h)))
    · have e : ∀ T T' : Matrix (B₁ × s) (ChamberSite N × s) ℂ,
          substRows (U.map Function.Embedding.inl) (substitutionRows p T T')
            (Sum.inr (Sum.inr πα)) (Sum.inl a) =
          if πα.1.1.2 = chamberNeighbor p πα.1.1.1 (Fin.last 3) then T' a (πα.1.1.1, πα.2)
            else 0 :=
        fun T T' ↦ by unfold substRows; rw [Matrix.of_apply, ite_eq_left hjU]; rfl
      rw [e, e] at hk
      by_cases hπ : πα.1.1.2 = chamberNeighbor p πα.1.1.1 (Fin.last 3)
      · rw [ite_eq_left hπ, ite_eq_left hπ] at hk
        exact Or.inr ⟨hπ, Or.inl (hT a ha _ (hk.elim (fun h ↦ Or.inr (Or.inl h))
          fun h ↦ Or.inr (Or.inr (Or.inr h))))⟩
      · rw [ite_eq_right hπ, ite_eq_right hπ] at hk
        exact absurd hk (by simp)
  · simp only [substRows, Matrix.of_apply, hjU, ite_false] at hk
    have hj' : j = Sum.inr ξ := by
      by_contra hne
      exact (hk.elim id id) (Matrix.one_apply_ne (Ne.symm hne))
    subst hj'
    rcases hj with ⟨u, hu⟩ | ⟨ξ', hξ', hξξ⟩
    · exact absurd hu (by simp)
    · exact Sum.inr_injective hξξ ▸ hξ'

section SitesOver

variable {κ C V s : Type*} [LinearOrder κ] [DecidableEq C] [Fintype V] [Fintype s]
  (cube : V → C) {ψ ψb : V × s → κ ×ₗ Fin 2} {A : Set κ} {X : Finset C}

/-- **The diagonal bilinear over `X` lies in the subalgebra of the labels of the sites over
`X`.** -/
theorem diagBilin_mem_supportAlg_of_mem (hψ : ∀ a, cube a.1 ∈ X → (ofLex (ψ a)).1 ∈ A)
    (hψb : ∀ a, cube a.1 ∈ X → (ofLex (ψb a)).1 ∈ A) (ν : ℝ) (M : Matrix s s ℂ) :
    diagBilin cube ψ ψb ν M X ∈ supportAlg ℂ A :=
  Subalgebra.sum_mem _ fun _ hx ↦ Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.sum_mem _ fun _ _ ↦
    Subalgebra.smul_mem _ (mul_mem
      (ι_mem_supportAlg (single_mem_supportSpan (hψb _ (mem_filter.1 hx).2) 1))
      (ι_mem_supportAlg (single_mem_supportSpan (hψ _ (mem_filter.1 hx).2) 1))) _

/-- **The local interaction term of `X` lies in the subalgebra of `A`** when the activity of `X`
does and the labels of the sites over `X` lie in `A`. -/
theorem localInteraction_mem_supportAlg_of_mem [DecidableEq s] (ν : ℝ) (m : ℂ)
    {F : Finset C → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (hF : F X ∈ supportAlg ℂ A)
    (hψ : ∀ a, cube a.1 ∈ X → (ofLex (ψ a)).1 ∈ A)
    (hψb : ∀ a, cube a.1 ∈ X → (ofLex (ψb a)).1 ∈ A) :
    localInteraction cube ψ ψb ν m F X ∈ supportAlg ℂ A := by
  unfold localInteraction
  split_ifs
  · exact sub_mem hF (Subalgebra.smul_mem _ (diagBilin_mem_supportAlg_of_mem cube hψ hψb ν 1) _)
  · exact sub_mem hF (zero_mem _)

/-- **The normalized remainder of `X` keeps the subalgebra of `A`** when the labels of the sites
over `X` lie in `A`: it subtracts a multiple of `1` and the diagonal bilinear over `X`. -/
theorem remainder_mem_supportAlg_of_mem [Finite (κ ×ₗ Fin 2)]
    (hψ : ∀ a, cube a.1 ∈ X → (ofLex (ψ a)).1 ∈ A)
    (hψb : ∀ a, cube a.1 ∈ X → (ofLex (ψb a)).1 ∈ A) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (E₀ : Finset C → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    {F : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (hF : F ∈ supportAlg ℂ A) :
    remainder cube ψ ψb 𝒮 ν σ E₀ X F ∈ supportAlg ℂ A := by
  unfold remainder
  split_ifs
  · exact sub_mem (sub_mem hF (Subalgebra.smul_mem _ (one_mem _) _))
      (diagBilin_mem_supportAlg_of_mem cube hψ hψb ν _)
  · exact hF

/-- **A local activity lies in the subalgebra of its legs**: the algebra generated by the
generators `e_g` with labels `(ofLex g).1 ∈ A` is contained in `supportAlg A`. -/
theorem mem_supportAlg_of_mem_adjoin_gen {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    [Finite (κ ×ₗ Fin 2)]
    (hx : x ∈ Algebra.adjoin ℂ (gen '' {g : κ ×ₗ Fin 2 | (ofLex g).1 ∈ A})) :
    x ∈ supportAlg ℂ A :=
  Algebra.adjoin_le (by
    rintro _ ⟨g, hg, rfl⟩
    exact ι_mem_supportAlg (single_mem_supportSpan hg 1)) hx

end SitesOver

/-- **The legs admissible for `X` are attached to `X`** (the premise `hS` of
`sum_chamberFiniteActivity_filter_subset`): for `2 ≤ s_c`, every site `x` of an admissible leg (an
ordinary leg over `X`, a pair over `X`, or a bond `(x, x^{(3)})` of type `3` with one site over `X`,
which moves the photon site by at most one step) lies under cutoffs `h_c` only of cubes `c` with a
neighbour in `X` (`mem_cubeSites_of_cosCubePartition_ne_zero`). -/
theorem cubeNeighbours_inter_nonempty_of_isActivityLeg {N sc K : ℕ} [NeZero N] {s : Type*}
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hNK : sc * K = N) (hsc : 2 ≤ sc) {X : Finset (Fin 3 → ZMod K)} {ξ : ActivityLeg N sc s}
    (hξ : IsActivityLeg p sc K X ξ) {x : ChamberSite N}
    (hx : (∃ σ, ξ = Sum.inl (x, σ)) ∨ ∃ (r : HolderPair N sc) (σ : s),
      ξ = Sum.inr (r, σ) ∧ (x = r.1.1 ∨ x = r.1.2))
    {c : Fin 3 → ZMod K} (hc : cosCubePartition sc c x.1 ≠ 0) :
    (cubeNeighbours c ∩ X).Nonempty := by
  have key : ∀ y : Fin 3 → ZMod N, cubeIndex sc K y ∈ X → ZMod.torusSupDist x.1 y ≤ 1 →
      (cubeNeighbours c ∩ X).Nonempty := fun y hy hxy ↦
    ⟨cubeIndex sc K y, mem_inter.2 ⟨mem_cubeSites_of_cosCubePartition_ne_zero hNK (by omega) hc
      (by omega) hxy, hy⟩⟩
  have h0 : ZMod.torusSupDist x.1 x.1 ≤ 1 := by rw [ZMod.torusSupDist_self]; exact zero_le_one
  rcases hx with ⟨σ, rfl⟩ | ⟨r, σ, rfl, hxr⟩
  · exact key x.1 hξ h0
  have h3 : ∀ r : HolderPair N sc, r.1.2 = chamberNeighbor p r.1.1 (Fin.last 3) →
      ZMod.torusSupDist r.1.1.1 r.1.2.1 ≤ 1 := fun r hr ↦ by
    have h := (torusSupDist_le_torusDist r.1.1.1 r.1.2.1).trans
      (hr ▸ torusDist_chamberNeighbor_last_le hp r.1.1)
    exact_mod_cast h
  rcases hξ with ⟨h₁, h₂, -⟩ | ⟨hr, h₁ | h₂⟩
  · rcases hxr with rfl | rfl
    · exact key _ h₁ h0
    · exact key _ h₂ h0
  · rcases hxr with rfl | rfl
    · exact key _ h₁ h0
    · exact key _ h₁ (by rw [ZMod.torusSupDist_comm]; exact h3 r hr)
  · rcases hxr with rfl | rfl
    · exact key _ h₂ (h3 r hr)
    · exact key _ h₂ h0

end AbelianGauge.Extraction

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The sites read by a leg of the chamber fluctuation field**: through the leg map of
`fromCols_zero_evalMatrix_eq_submatrix`, a leg `j` reads the site `x` (an ordinary leg at `x`, or a
nonzero entry of the extended Hölder rows) only if `j` is the ordinary leg at `x.1` or a Hölder
leg whose pair has `x.1` as one of its two sites. -/
theorem leg_of_fromRows_holderQuotient_ne_zero {N sc : ℕ} {s B₁ R' : Type*} [DecidableEq s]
    [HolderPhase R' s ℂ] (D : HolderPair N sc → ℝ) (Uq : HolderPair N sc → R')
    {j : FirstLeg N sc s B₁} {x : ChamberSite N × s}
    (h : Sum.elim (fun b ↦ Sum.inr (Sum.inr b)) (Sum.map id Sum.inl) j = Sum.inl x ∨
      ∃ q', Sum.elim (fun b ↦ Sum.inr (Sum.inr b)) (Sum.map id Sum.inl) j = Sum.inr q' ∧
        fromRows (holderQuotient (s := s) (fun r : HolderPair N sc ↦ r.1.1) (fun r ↦ r.1.2) D Uq)
          (0 : Matrix (B₁ × s) (ChamberSite N × s) ℂ) q' x ≠ 0) :
    (∃ σ, j = Sum.inr (Sum.inl (x.1, σ))) ∨ ∃ (r : HolderPair N sc) (σ : s),
      j = Sum.inr (Sum.inr (r, σ)) ∧ (x.1 = r.1.1 ∨ x.1 = r.1.2) := by
  rcases j with b | ⟨x', σ⟩ | ⟨r, σ⟩
  · rcases h with h | ⟨q', hq', h⟩
    · exact absurd h (by simp)
    · obtain rfl := Sum.inr_injective hq'
      exact absurd (by simp) h
  · rcases h with h | ⟨q', hq', _⟩
    · obtain rfl := Sum.inl_injective h
      exact Or.inl ⟨σ, rfl⟩
    · exact absurd hq' (by simp)
  · rcases h with h | ⟨q', hq', h⟩
    · exact absurd h (by simp)
    · obtain rfl := Sum.inr_injective hq'
      rw [fromRows_apply_inl] at h
      exact Or.inr ⟨r, σ, rfl, Matrix.holderQuotient_apply_ne_zero h⟩

end AbelianGauge

namespace AbelianGauge

open Function LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac AffineSignedPerm Extraction

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The first activity only has legs attached to its polymer** (the premise `h₃` of
`sum_chamberFiniteActivity_filter_subset`; [NL1, §5.2]): if the activities `E(X)` and `y(X)` only
have activity legs admissible for `X`, then `E_{≤3}(Y) = ∑ᵢ sub_{Y,B} Loc Gᵢ (Y)` lies in the
subalgebra of the unit labels and the activity legs admissible for `Y`: `G₁` has unit legs only,
the sharp shifts add unit legs to the activity legs of `E(X)`, `y(X)`, `X ⊆ Y`
(`pairMap_shiftRows_fromBlocks_mem_supportSpan_range_inl_union`), and `sub_{Y,B}` sends the unit
labels over `Y` to reconstruction rows with columns over `Y`
(`exists_of_reconstructionInC_apply_ne_zero`, `eq_of_reconstructionOutC_apply_ne_zero`,
`exists_of_barRow_apply_ne_zero`, `localSubstitutionMap_mem_supportSpan_isActivityLeg`), at
every coarse phase `ψc` (the source phases `e^{iqτA(z', z)}` included). -/
theorem firstActivity_weakenedFirstFamily_mem_supportAlg_isActivityLeg
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (V V' : Matrix s s ℂ) (bT μT hT : ℝ)
    {ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ}
    (Bs : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg p sc K X ξ}))
    (hy : ∀ X, y X ∈ supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg p sc K X ξ}))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (Y : Finset (Fin 3 → ZMod K)) :
    firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
      (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap p γ w ρ V V'
        {x | cubeIndex sc K x ∈ Y} bT μT hT q Bs)).toLinearMap)
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y) Y ∈
        supportAlg ℂ (Set.range Sum.inl ∪ Sum.inr '' {ξ | IsActivityLeg p sc K Y ξ}) := by
  unfold firstActivity
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  have hmono : ∀ {X : Finset (Fin 3 → ZMod K)}, X ⊆ Y →
      ∀ {F : ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)},
      F ∈ supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg p sc K X ξ}) →
      F ∈ supportAlg ℂ (Set.range Sum.inl ∪ Sum.inr '' {ξ | IsActivityLeg p sc K Y ξ}) :=
    fun hXY _ hF ↦ supportAlg_mono (Set.subset_union_of_subset_right
      (Set.image_mono fun _ hξ ↦ IsActivityLeg.mono hXY hξ) _) hF
  have hD : ∀ D : Matrix ((Fin 3 → ZMod N') × s) ((Fin 3 → ZMod N') × s) ℂ, ∀ i j,
      (fromBlocks D 0 0 0 : Matrix (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))
        (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N')) ℂ) i j ≠ 0 →
      i ∈ Set.range Sum.inl ∪ Sum.inr '' {ξ | IsActivityLeg p sc K Y ξ} ∧
        j ∈ Set.range Sum.inl ∪ Sum.inr '' {ξ | IsActivityLeg p sc K Y ξ} := by
    intro D i j hij
    rcases i with u | ξ <;> rcases j with u' | ξ'
    · exact ⟨Or.inl ⟨u, rfl⟩, Or.inl ⟨u', rfl⟩⟩
    · exact absurd (by rw [fromBlocks_apply₁₂, Matrix.zero_apply]) hij
    · exact absurd (by rw [fromBlocks_apply₂₁, Matrix.zero_apply]) hij
    · exact absurd (by rw [fromBlocks_apply₂₂, Matrix.zero_apply]) hij
  have hJ : ∀ (B' B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
      (t : (Fin 3 → ZMod K) → ℂ), ∀ v ∈ supportSpan ℂ
        (Set.range Sum.inl ∪ Sum.inr '' {ξ | IsActivityLeg p sc K Y ξ}),
      pairMap (shiftRows activityLegSet
          (weakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ B' B t))
        (shiftRows activityLegSet (barWeakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α
          ℓ₁ V V' B' B t)) v ∈
        supportSpan ℂ (Set.range Sum.inl ∪ Sum.inr '' {ξ | IsActivityLeg p sc K Y ξ}) := by
    intro B' B t v hv
    rw [weakenedSharpShift, barWeakenedSharpShift]
    exact pairMap_shiftRows_fromBlocks_mem_supportSpan_range_inl_union _ _ _ hv
  have hloc := localize_mem 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
    (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
    (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y i) Y
    (S := (supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg p sc K Y ξ})).toSubmodule.toAddSubgroup)
    fun X _ P _ hXP σ _ ↦ by
      have hXY : X ⊆ Y := hXP ▸ subset_union_left
      fin_cases i
      · exact sub_mem (gaussianForm_mem_supportAlg (hD _)) (gaussianForm_mem_supportAlg (hD _))
      · exact sub_mem (map_mem_supportAlg _ (hJ _ _ _) (hmono hXY (hE _ _))) (hmono hXY (hE _ _))
      · exact sub_mem (map_mem_supportAlg _ (hJ _ _ _) (hmono hXY (hy _))) (hmono hXY (hy _))
  refine map_mem_supportAlg _ (fun v hv ↦ ?_) hloc
  refine localSubstitutionMap_mem_supportSpan_isActivityLeg p _ _ _ _ _ (fun a' ha c hc ↦ ?_) hv
  have hU := (mem_filter.1 ha).2
  have hIn : ∀ (Bl : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) (a'' c'' : _),
      a''.1 = a'.1 → reconstructionInC p γ w ρ (EuclideanSpace.torusCoarse (L ^ k) N')
        {x | cubeIndex sc K x ∈ Y} ((L : ℝ) ^ k)⁻¹ bT μT (expLinkC q Bl) (nestedPhase p q Bl)
          a'' c'' ≠ 0 → c''.1.1 = c.1.1 → cubeIndex sc K c.1.1 ∈ Y := by
    intro Bl a'' c'' ha'' h hc''
    obtain ⟨v', hv', hc'⟩ := exists_of_reconstructionInC_apply_ne_zero p γ w ρ _ _ _ _ _ _ _ h
    rcases hc' with hc' | hc'
    · rw [← hc'', hc']
      exact hU v' (hv'.trans ha'')
    · rw [← hc'']
      exact hc'
  have hOut : ∀ (Bl : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) (a'' c'' : _),
      a''.1 = a'.1 → reconstructionOutC p γ w ρ (EuclideanSpace.torusCoarse (L ^ k) N')
        {x | cubeIndex sc K x ∈ Y} ((L : ℝ) ^ k)⁻¹ bT hT (nestedPhase p q Bl) a'' c'' ≠ 0 →
        c''.1.1 = c.1.1 → cubeIndex sc K c.1.1 ∈ Y := by
    intro Bl a'' c'' ha'' h hc''
    rw [← hc'']
    exact hU _ ((eq_of_reconstructionOutC_apply_ne_zero p γ w ρ _ _ _ _ _ _ h).trans ha'')
  rcases hc with h | h | h | h
  · exact hIn Bs a' c rfl h rfl
  · exact hOut Bs a' c rfl h rfl
  · obtain ⟨α', α'', h'⟩ := exists_of_barRow_apply_ne_zero _ _ _ h
    exact hIn (-Bs) (a'.1, α') (c.1, α'') rfl h' rfl
  · obtain ⟨α', α'', h'⟩ := exists_of_barRow_apply_ne_zero _ _ _ h
    exact hOut (-Bs) (a'.1, α') (c.1, α'') rfl h' rfl

/-- Projecting both kinds of generators onto their common support fixes the activity. -/
theorem map_pairMap_diagonal_eq_self_of_mem_supportAlg {κ : Type*} [Fintype κ] [LinearOrder κ]
    (A : Finset κ) {y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ supportAlg ℂ (A : Set κ)) :
    ExteriorAlgebra.map (pairMap (diagonal fun j ↦ if j ∈ A then (1 : ℂ) else 0)
      (diagonal fun j ↦ if j ∈ A then (1 : ℂ) else 0)) y = y :=
  map_eq_self_of_mem_supportAlg _ (fun _ hv ↦ apply_eq_self_of_mem_supportSpan _
    (fun _ hq ↦ by rw [pairMap_diagonal_single]; simp [Finset.mem_coe.1 hq]) hv) hy

/-- info: 'AbelianGauge.map_pairMap_diagonal_eq_self_of_mem_supportAlg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.map_pairMap_diagonal_eq_self_of_mem_supportAlg

open Classical in
/-- **Reduction of eq:rgnl-subvolume-substitution at the chamber activities** ([NL1,
prop:rgnl-symmetries], QED3.tex:12425–12435 at 31a47c5; reduction, NOT the source statement: the
leg locality `h₃`, `hI`, `hS` of `E_{≤3}(X)` and `I(X)` and the ranges `hA`, `hAb`, `hA₀`, `hloc`
of the penalized operators and block maps are premises here; at the chamber blocks they are
discharged by `sum_chamberFiniteActivity_filter_subset_torusBlocks` up to the leg locality of the
activities `E`, `y`; Divergences NLM1-8.1-M′). For the source's polymer family, the connected
polymers of the torus (QED3.tex:12012–12024) in both localizations, at any coarse phases `ψ_c`,
the localized fluctuation activities `F = chamberFiniteActivity` on the polymers inside a union
`U` of cubes are the
substitution `I_{1_U}` (`ψ^# ↦ ψ^# + W_k^#(1_U, B) W`, `ψ̄^# ↦ ψ̄^# + W̄_k^#(1_U, B) W̄`) of
`𝒱 = ad ∑_{X ⊆ U} (E_{≤3}(X) + I(X)) - ∑_{X ⊆ U} I(X)`:
`∑_{Y ⊆ U} F(Y) = (inl ∘ (W(1_U), W̄(1_U)) + inr)_* ∑_{X ⊆ U} (E_{≤3}(X) + I(X)) -
inr_* ∑_{X ⊆ U} I(X)`. The disconnected terms vanish by
`interpolate_secondFamily_weakened_eq_zero` (the rows of `H Γ` and `H̄` at legs attached to `X`
only read the parameters of `X`; `barWeakenedMeanField_row_congr`); the legs of `E_{≤3}(X)` and
`I(X)` are those of `A X`, attached to `X` (`hS`). -/
theorem sum_chamberFiniteActivity_filter_subset
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
    (hn : sc * K = L ^ k * N') (hsc : 0 < sc) (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)) {R R₀ : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π
      (ψc fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (fun _ ↦ ((a * b' : ℝ) : ℂ)) d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hAb : ∀ d e, penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π
      (ψc fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))⁻¹
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))⁻¹
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))⁻¹
      (fun _ ↦ ((a * b' : ℝ) : ℂ)) d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hR : 2 * R ≤ sc)
    (hA₀ : ∀ d e, penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π
      (ψc fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (blockPenaltyCoeffs a b' c' 0) d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R₀)
    (hR₀ : 2 * R₀ ≤ sc)
    (hloc : ∀ d e x, blockLiftUnits (fun v : ChamberSite (L ^ k * N') ↦ β₁ v.1)
        (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) d e ≠ 0 →
      (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π
          (ψc fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))) b' c' 0 *
        blockAverageUnits (s := s) (fun v : ChamberSite (L ^ k * N') ↦ β₁ v.1)
          (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))) e x ≠ 0 →
      ∀ μ, 2 * (circleDist (d.1.1 μ - x.1.1 μ) : ℝ) ≤ sc)
    (A : Finset (Fin 3 → ZMod K) → Finset (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N')))
    (h₃ : ∀ X, firstActivity (univ.filter fun X ↦ ((SimpleGraph.cubeWallGraph (Fin 3)
          (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
        (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
        (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap p γ w ρ V V'
          {x | cubeIndex sc K x ∈ Y} bT μT hT q
          (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y) X ∈
      supportAlg ℂ (A X : Set (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))))
    (hI : ∀ X, localInteraction (fun x : ChamberSite (L ^ k * N') ↦ cubeIndex sc K x.1)
        (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 0)
        (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 1) ν' m' (fun X ↦ E X ζ) X ∈
      supportAlg ℂ (A X : Set (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))))
    (hS : ∀ X, ∀ j ∈ A X, ∀ x : ChamberSite (L ^ k * N'),
      ((∃ σ, j = Sum.inr (Sum.inl (x, σ))) ∨ ∃ (r : HolderPair (L ^ k * N') sc) (σ : s),
        j = Sum.inr (Sum.inr (r, σ)) ∧ (x = r.1.1 ∨ x = r.1.2)) →
      ∀ c, cosCubePartition sc c x.1 ≠ 0 → (cubeNeighbours c ∩ X).Nonempty)
    (U : Finset (Fin 3 → ZMod K)) :
    ∑ Y ∈ univ.filter (fun X : Finset (Fin 3 → ZMod K) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          (X : Set (Fin 3 → ZMod K))).Connected) with Y ⊆ U,
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
        (univ.filter fun X ↦ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          (X : Set (Fin 3 → ZMod K))).Connected) Zf ζ Y =
      ExteriorAlgebra.map (LinearMap.inl ℂ _ _ ∘ₗ pairMap
          (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c'
            (ζ.1 + ζ.2) (vertex U))
          (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V'
            (ζ.1 + ζ.2) (vertex U)) + LinearMap.inr ℂ _ _)
        (∑ X ∈ univ.filter (fun X : Finset (Fin 3 → ZMod K) ↦
            ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
              (X : Set (Fin 3 → ZMod K))).Connected) with X ⊆ U,
          (firstActivity (univ.filter fun X ↦ ((SimpleGraph.cubeWallGraph (Fin 3)
              (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
            (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
            (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
            (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap p γ w ρ V V'
              {x | cubeIndex sc K x ∈ Y} bT μT hT q
              (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
            (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y)
              X +
          localInteraction (fun x : ChamberSite (L ^ k * N') ↦ cubeIndex sc K x.1)
            (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 0)
            (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 1) ν' m' (fun X ↦ E X ζ) X)) -
      ExteriorAlgebra.map (LinearMap.inr ℂ _ _)
        (∑ X ∈ univ.filter (fun X : Finset (Fin 3 → ZMod K) ↦
            ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
              (X : Set (Fin 3 → ZMod K))).Connected) with X ⊆ U,
          localInteraction (fun x : ChamberSite (L ^ k * N') ↦ cubeIndex sc K x.1)
            (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 0)
            (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 1) ν' m' (fun X ↦ E X ζ) X) := by
  let _ : LinearOrder ((Fin 3 → ZMod N') × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let 𝒳 := univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
    ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
  have hsum := sum_finiteActivity_fluctuationShift_filter_subset
    (N := ((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ)
    (M := FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)
    𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
    (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
    (fun Y ↦ reconstructionSubstitutionMap p γ w ρ V V' {x | cubeIndex sc K x ∈ Y}
      bT μT hT q (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))
    (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y) 𝒳
    (fun t ↦ pairMap
      (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c' (ζ.1 + ζ.2) t)
      (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V'
        (ζ.1 + ζ.2) t))
    (fun X ↦ localInteraction (fun x : ChamberSite (L ^ k * N') ↦ cubeIndex sc K x.1)
      (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 0)
      (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 1) ν' m' (fun X ↦ E X ζ) X)
    U
  have hdec : @LinearOrder.toDecidableEq (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))
      inferInstance = @instDecidableEqSum ((Fin (2 + 1) → ZMod N') × s)
        (ActivityLeg (L ^ k * N') sc s) instDecidableEqProd
        (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  unfold chamberFiniteActivity
  rw [hdec]
  with_reducible_and_instances refine hsum fun X hX P hP hXP ↦ ?_
  simp only [weakenedFluctuationField, barWeakenedFluctuationField,
    fromCols_zero_evalMatrix_eq_submatrix]
  exact interpolate_secondFamily_weakened_eq_zero γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) Γ π
    (ψc fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) a b' c' _ _ hn hsc hA hR hA₀
    hR₀ hloc _ _ _ _ _
    (fun Y t t' hY htt' x hx ↦ barWeakenedMeanField_row_congr γ w ρ p L ℓ₁ β₁ _ Γ π _ a b' _ _
      V V' hn hsc hAb hR Y t t' hY htt' x hx) _ _ (fun X ↦ A X) (fun X ↦ A X)
    (fun X ↦ map_pairMap_diagonal_eq_self_of_mem_supportAlg (A X) (h₃ X))
    (fun X ↦ map_pairMap_diagonal_eq_self_of_mem_supportAlg (A X) (hI X))
    (fun X j hj x h ↦ hS X j hj x.1 (leg_of_fromRows_holderQuotient_ne_zero _ _ h))
    (fun X j hj x h ↦ hS X j hj x.1 (leg_of_fromRows_holderQuotient_ne_zero _ _ h))
    (fun X hX ↦ (mem_filter.1 hX).2) (fun Y hY ↦ mem_filter.2 ⟨mem_univ _, hY⟩) X hX P hP hXP

end AbelianGauge

namespace AbelianGauge

open Function LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac AffineSignedPerm Extraction

section TorusBlocks

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s]

open Classical in
/-- **eq:rgnl-subvolume-substitution at the chamber blocks** ([NL1, prop:rgnl-symmetries],
QED3.tex:12425–12435 at 31a47c5; reduction, NOT the source statement: the leg locality `hE`, `hy`
of the activities `E(X)`, `y(X)` entering `𝒱(X)` is a premise here, discharged at the chamber
activities by `remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace` and
`localInteraction_zero_mem_supportAlg_isActivityLeg`; Divergences NLM1-8.1-M′): on the fine torus
`(ℤ/L^k L M K')³` with the reduction `torusCast`, the unit blocks `torusBlockIndex (L^k)` and
their coarse blocks `torusBlockIndex L`, cubes of side `s_c ≥ 2 L^{k+1}`, the premises of
`sum_chamberFiniteActivity_filter_subset` are discharged at any coarse phases `ψ_c` (the source's
`e^{iqτB(z', z)}` included): the ranges `hA`, `hAb`, `hA₀` at
`R = R₀ = L^{k+1}` (`torusSupDist_le_of_penalizedOperatorC_torusBlocks`), `hloc`
(`circleDist_lt_of_coarsePenaltyInverse_torusBlocks`), and the leg locality `h₃`, `hI`, `hS` at the
unit labels and the activity legs admissible for `X`
(`firstActivity_weakenedFirstFamily_mem_supportAlg_isActivityLeg`,
`localInteraction_mem_supportAlg_of_mem`, `cubeNeighbours_inter_nonempty_of_isActivityLeg`). -/
theorem sum_chamberFiniteActivity_filter_subset_torusBlocks
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
      (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (hn : sc * K = L ^ k * (L * (M * K')))
    (hsc : 2 * (L * L ^ k) ≤ sc) (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (hE : ∀ X ζ, E X ζ ∈ supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) sc K X ξ}))
    (hy : ∀ X, y X ∈ supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) sc K X ξ}))
    (U : Finset (Fin 3 → ZMod K)) :
    ∑ Y ∈ univ.filter (fun X : Finset (Fin 3 → ZMod K) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          (X : Set (Fin 3 → ZMod K))).Connected) with Y ⊆ U,
      chamberFiniteActivity γ w ρ (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
        τ (torusBlockIndex L (M * K')) ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
        (univ.filter fun X ↦ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          (X : Set (Fin 3 → ZMod K))).Connected) Zf ζ Y =
      ExteriorAlgebra.map (LinearMap.inl ℂ _ _ ∘ₗ pairMap
          (weakenedFluctuationField (sc := sc) γ w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K')) ψc
              q a b' α
            ℓ₁ c' (ζ.1 + ζ.2) (vertex U))
          (barWeakenedFluctuationField (sc := sc) γ w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K')) ψc
              q a b' α
            ℓ₁ V V' (ζ.1 + ζ.2) (vertex U)) + LinearMap.inr ℂ _ _)
        (∑ X ∈ univ.filter (fun X : Finset (Fin 3 → ZMod K) ↦
            ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
              (X : Set (Fin 3 → ZMod K))).Connected) with X ⊆ U,
          (firstActivity (univ.filter fun X ↦ ((SimpleGraph.cubeWallGraph (Fin 3)
              (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
            (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
            (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
            (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap (ZMod.torusCast _) γ w ρ
              V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
              (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
            (weakenedFirstFamily γ w ρ (ZMod.torusCast _) L
              (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K'))
                ψc q a b' α
              ℓ₁ V V' Zf ζ.1 ζ.2 E y) X +
          localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' m'
            (fun X ↦ E X ζ) X)) -
      ExteriorAlgebra.map (LinearMap.inr ℂ _ _)
        (∑ X ∈ univ.filter (fun X : Finset (Fin 3 → ZMod K) ↦
            ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
              (X : Set (Fin 3 → ZMod K))).Connected) with X ⊆ U,
          localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' m'
            (fun X ↦ E X ζ) X) := by
  have hp : ∀ μ : Fin 3, ZMod.torusCast (L ^ k * (L * (M * K'))) (Pi.single μ 1) =
      Pi.single μ 1 := ZMod.torusCast_single _
  have hL1 : 1 ≤ L * L ^ k := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L)
    (pow_ne_zero _ (NeZero.ne L)))
  have h₂ : 2 ≤ sc := (Nat.le_mul_of_pos_right 2 hL1).trans hsc
  have hSet : ∀ X : Finset (Fin 3 → ZMod K),
      (((univ.filter fun j ↦ j ∈ Set.range Sum.inl ∪ Sum.inr ''
        {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) sc K X ξ}) :
          Finset (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))) :
        Set (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))) =
      Set.range Sum.inl ∪
        Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) sc K X ξ} :=
    fun X ↦ by ext j; simp
  refine sum_chamberFiniteActivity_filter_subset γ w ρ (ZMod.torusCast _)
    (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K')) q a b' α ℓ₁ ψc hn
    (lt_of_lt_of_le (by decide : 0 < 2) h₂)
    c' V V' bT μT hT ν' m' E y Zf ζ (R := L * L ^ k) (R₀ := L * L ^ k)
    ?_ ?_ hsc ?_ hsc ?_
    (fun X ↦ univ.filter fun j ↦ j ∈ Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) sc K X ξ})
    ?_ ?_ ?_ U
  · exact fun d e h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ _ Γ _ _ _ h
  · exact fun d e h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ _ Γ _ _ _ h
  · exact fun d e h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ _ Γ _ _ _ h
  · intro d e x hd hx μ
    have h := circleDist_lt_of_coarsePenaltyInverse_torusBlocks Γ b' c' _ hd hx μ
    have h' : 2 * circleDist (d.1.1 μ - x.1.1 μ) ≤ sc :=
      (Nat.mul_le_mul_left 2 h.le).trans hsc
    exact_mod_cast h'
  · intro X
    rw [hSet]
    have h := firstActivity_weakenedFirstFamily_mem_supportAlg_isActivityLeg γ w ρ
      (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ
      (torusBlockIndex L (M * K')) q a b' α ℓ₁ V V' bT μT hT (ψc := ψc)
      (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) Zf ζ.1 ζ.2 hE hy
      (univ.filter fun X ↦ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (X : Set (Fin 3 → ZMod K))).Connected) X
    have hdec : @LinearOrder.toDecidableEq
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))) inferInstance =
        @instDecidableEqSum ((Fin (2 + 1) → ZMod (L * (M * K'))) × s)
          (ActivityLeg (L ^ k * (L * (M * K'))) sc s) instDecidableEqProd
          (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    rw [hdec] at h
    with_reducible_and_instances exact h
  · intro X
    rw [hSet]
    exact localInteraction_mem_supportAlg_of_mem _ ν' m'
      (supportAlg_mono Set.subset_union_right (hE X ζ)) (fun a' ha ↦ Or.inr ⟨Sum.inl a', ha, rfl⟩)
      (fun a' ha ↦ Or.inr ⟨Sum.inl a', ha, rfl⟩)
  · intro X j hj x hx c hc
    rcases (mem_filter.1 hj).2 with ⟨u, rfl⟩ | ⟨ξ, hξ, rfl⟩
    · rcases hx with ⟨σ, h⟩ | ⟨r, σ, h, -⟩ <;> exact absurd h (by simp)
    · refine cubeNeighbours_inter_nonempty_of_isActivityLeg hp hn h₂ hξ ?_ hc
      rcases hx with ⟨σ, h⟩ | ⟨r, σ, h, hr⟩
      · exact Or.inl ⟨σ, Sum.inr_injective h⟩
      · exact Or.inr ⟨r, σ, Sum.inr_injective h, hr⟩

end TorusBlocks

end AbelianGauge

namespace AbelianGauge

open LatticeGauge Extraction

section ChamberLegs

variable {n N M K : ℕ} [NeZero n] [NeZero N] {B₁ : Type*} [Fintype B₁]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁)]

/-- **The chamber remainder has its legs admissible for its polymer** (the premise `hE` of
`sum_chamberFiniteActivity_filter_subset_torusBlocks` at the chamber activity): for
`𝓔 ∈ K_k^{x,ℂ}` (local in the legs admissible for `X`), the remainder `𝓔^r(X; ζ)` of the extension
of `𝓔` by zero (off the domain, and to the first-localization generators) lies in the subalgebra of
the activity legs admissible for `X`: the counterterm is a multiple of `1` and the mass form over
`X`. -/
theorem remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace
    {e ε α κ R₀ : ℝ} {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (𝒮 : Finset (Finset (Fin 3 → ZMod K)))
    (ν : ℝ) (σs : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ)
    (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)) :
    remainderFamily (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) X ζ ∈
      supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (n * N)) (n * M) K X ξ}) := by
  have hloc := (mem_chamberActivitySpace_iff.1 h𝓔).1.2.1
  have hF : map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
      ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ) ∈
      supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (n * N)) (n * M) K X ξ}) := by
    refine map_extendByZero_lexMap_mem_supportAlg_image Sum.inr_injective ?_
    by_cases h : ζ ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))
    · rw [extendFamily_apply_of_mem _ h]
      exact mem_supportAlg_of_mem_adjoin_gen (hloc X ⟨ζ, h⟩)
    · rw [extendFamily_apply_of_notMem _ h]
      exact zero_mem _
  exact remainder_mem_supportAlg_of_mem (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
    (ψ := ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
    (ψb := ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (X := X)
    (A := Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (n * N)) (n * M) K X ξ})
    (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) 𝒮 ν σs _ hF

omit [Fintype B₁] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] in
/-- **The mass term has its legs over its polymer** (the premise `hy` of
`sum_chamberFiniteActivity_filter_subset_torusBlocks` at `y = I(·; 𝓔 = 0)`, the mass form
`-1_{X = □} m ⟨ψ̄, ψ⟩_□`). -/
theorem localInteraction_zero_mem_supportAlg_isActivityLeg (ν : ℝ) (m : ℂ)
    (X : Finset (Fin 3 → ZMod K)) :
    localInteraction (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) ν m 0 X ∈
      supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (n * N)) (n * M) K X ξ}) :=
  localInteraction_mem_supportAlg_of_mem _ ν m (zero_mem _) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩)
    (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩)

end ChamberLegs

end AbelianGauge

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n L N M K M' K' : ℕ} [NeZero n] [NeZero L]
  [NeZero N] [NeZero K] [NeZero K'] {κb : Type*} [Fintype κb]

/-- **The weakened photon field is odd under the box reflection** (QED3.tex:12481–12483, "use
`ζ ↦ -ζ`"): the photon field `Z(s'; z) = H(s) C C^{1/2}(s') z` of the reflected box coordinates
`-z` (`ProbabilityTheory.iccNeg` on every coordinate, which preserves `⊗ boxGaussian p₀`,
`ProbabilityTheory.measurePreserving_piCongrRight_iccNeg`) is `-Z(s'; z)`. -/
theorem weakenedBasisFluctuation_piCongrRight_iccNeg (k : ℕ)
    (b : OrthonormalBasis κb ℝ (blockAxialKernel ι L)) {p₀ : ℝ}
    (Φ : (ι → ZMod N) × κb ⊕ NoncentralFace ι L N → Set.Icc (-p₀) p₀)
    (σ' : (ι → ZMod K) ⊕ (ι → ZMod K') → ℂ) :
    weakenedBasisFluctuation n L M K M' K' k b
        (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ)))
        σ' =
      -weakenedBasisFluctuation n L M K M' K' k b (fun c ↦ (Φ c : ℝ)) σ' := by
  simp only [weakenedBasisFluctuation, ← Matrix.mulVec_neg]
  congr 1
  funext c
  simp [ProbabilityTheory.coe_iccNeg]

end LatticeGauge.Abelian
