/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerComplement
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceBasis
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.BoxLaw
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.LinearImage

/-!
# Small-field observables of the photon tower

[TP1, thm:term-density] (eq:term-Borel-observable) for the photon tower of
`Abelian/LineTower`: an observable of the curvature `F` under the curvature Gaussian `γ_N`,
restricted to the small-field event `𝔊` of [TP1, eq:term-small-field-event],

> `𝔊 = {F : |ζ_j(Υ)| ≤ p_{0,j} (j < k), ‖dA_*‖_∞ ≤ p_*}`. Here `A_*, ζ` are the actual
> coordinates (eq:term-curvature-coordinates),

integrates against the terminal law `m_*` of the box integral of the fluctuations:

  `∫_𝔊 g(A_*(F), F) dγ_N(F) = ∫_{|curl A| ≤ t} dm_*(A) Y(A)`,
  `Y(A) = ∫ ∏_{j<k} (1_{Box_j}(ζ_j) dμ_I(ζ_j)) g(A, curl A_0^↓(A, ζ))`

(`setIntegral_towerGood_eq`). The fluctuation coordinates are those of [TP1, §3.1] and [MB1, §3.2]:
`ζ_j` is the vector of coordinates of the fluctuation space `V_j` of the level `j` in its
orthonormal basis `{Υ} = {e_i^y} ∪ {δ_b}` (`sliceBasis`, `Abelian/LineSliceBasis`; the index type
`TowerBasisIndex`), `μ_I` is the standard Gaussian of these coordinates, and

> `Box_j = {ζ_j : |ζ_j(Υ)| ≤ p_{0,j} for every basis coordinate Υ}`

([TP1, §3.1]) is the product box `∏ [-p_{0,j}, p_{0,j}]` (`towerBox`) of the normalized box law
`ProbabilityTheory.boxGaussian` (`towerBoxIntegral_eq_smul`); its mass is the exact product
`∏_j P(|g| ≤ p_{0,j})^{dim V_j}` (`pi_gaussianReal_towerBox`). The box of one block integration
has the mass `exp (-n δε⁰)` with `0 ≤ δε⁰ ≤ 2 d e^{-q²/2}` (`pi_gaussianReal_sliceBox_toReal`,
`sliceBoxEnergy`; `0 ≤ δε⁰` for every `q` is `sliceBoxEnergy_nonneg`), `δε⁰ ≤ 12 e^{-q²/2}` for
`d ≤ 6` (`sliceBoxEnergy_le_twelve_mul`), from `dim V ≤ #links`. The exact dimension
`dim V_k = d_V ℓ^d` ([MB1, eq:photon-fluctuation-dimension]) and `δε⁰ = -d_V log P(|g| ≤ q)` are
`card_sliceBasisIndex` and `sliceBoxEnergy_eq` in `Abelian/LineSliceDimension`.

**These coordinates are coordinates of the curvature** ([TP1, Proposition 3.1]: `ζ_j(Υ) =
⟨φ_{j,Υ}, F⟩` with orthonormal `φ_{j,Υ} ∈ F_N`,
`exists_orthonormal_towerBasisCoord_towerCoordOf_eq_inner`). The tower coordinates `T* F` of
`Abelian/LineTowerComplement` give the projected fluctuations `Pⱼ ζⱼ` on all the links; the basis
coordinates are `Eⱼᵀ (T* F)ⱼ` (`towerBasisCoord`), with `Eⱼᵀ Pⱼ = Eⱼᵀ`
(`transpose_sliceBasis_mulVec_sliceProjection`) and `Eⱼ Eⱼᵀ = Pⱼ` (`sliceBasis_mul_transpose`).
Under the standard Gaussian of the link fluctuations they are independent standard Gaussians
(`map_pi_towerBasisCoord`), and the tower depends on the link fluctuations through them only
(`towerFieldOfBasis_towerBasisCoord`, from `towerField_sliceProjection`).

With `g(A, F) = Φ(A) w(F)` for a bounded Borel observable `Φ` of the terminal field and a weight
`w` of the curvature (the fine weight `w_N(A(F) + H_θ + a)` of the transverse potential `A(F)`),
the left side is `ν^{θ,a}(1_𝔊 Φ(A_*))` and `Y(A)` is the box integral of `w` along the tower, the
nested box integrals of the block steps by Fubini over the levels. Its identification with
[TP1]'s `Y_*^x(A + c_θ)` of eq:term-iterated-density (the closed terminal shift
eq:term-closed-terminal-shift and the gauge invariance of `w_N`) is not part of this statement.

**The complement of `𝔊`** ([TP1, Proposition 3.2], `μ̄(𝔊ᶜ) ≤ ε₃`): the basis coordinates are
pairings `⟨φ_{j,Υ}, F⟩` with orthonormal `φ_{j,Υ} ∈ F_N`
(`exists_orthonormal_towerBasisCoord_towerCoordOf_eq_inner`), so a law `μ` with
Gaussian domination on the exact curvatures has
`μ(𝔊ᶜ) ≤ ∑_{j, Υ} 2 e^{-qⱼ²/2} + 2 #P e^{-t²/(2 c_k²)}`, one term per basis coordinate
(`measure_compl_towerGood_le_of_lintegral_exp_le`); at the [TP1] thresholds the coordinate sum is
at most `2 (d - 1) N^d e^{-v^{p₀}/2}` (`sum_towerBasisIndex_exp_towerThreshold_le` in
`Abelian/LineSliceDimension`, from the exact `dim V_j`). The zero-flux law is the instance
`AbelianGauge.zeroFlux_tower_complement_le`.

The basis of `ker τ_0` is a parameter `b` of the statements, which hold for every orthonormal
basis; [MB1] chooses simultaneous eigenvectors of the coordinate reflections of a block.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §3.1, Proposition 3.1 `prop:term-photon-tower`, Theorem B `thm:term-density`,
  Proposition 3.2 `prop:term-complement`.
* [MB1] *Maxwell block analysis* (`MBM1.tex`), §3.2, eq:photon-Gaussian-box-mass.
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-! ### The tower depends on the projected fluctuations -/

omit [LinearOrder ι] in
/-- The slice projection commutes with the relabelling of the torus side. -/
theorem linkTransport_sliceProjection_mulVec [LinearOrder ι] {M M' : ℕ} [NeZero M] [NeZero M']
    (h : M = M') (h' : L * M = L * M') (x : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    linkTransport h' (sliceProjection ι L M *ᵥ x) =
      sliceProjection ι L M' *ᵥ linkTransport h' x := by
  subst h
  rw [linkTransport_self, linkTransport_self]

/-- **`Sq_k` sees only the projected fluctuation**: `Sq_k P = Sq_k`. -/
theorem sliceSqrt_mulVec_sliceProjection {N : ℕ} [NeZero N] (hL : Odd L) (k : ℕ)
    (x : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceSqrt ι L N k *ᵥ (sliceProjection ι L N *ᵥ x) = sliceSqrt ι L N k *ᵥ x := by
  rw [mulVec_mulVec]
  congr 1
  rw [sliceSqrt, smul_mul_assoc, Matrix.mul_assoc, sliceCovarianceRoot, Matrix.mul_assoc,
    sliceProjection_mul_self hL]

/-- **The tower sees only the projected fluctuations** `Pᵢ ζᵢ`. -/
theorem towerField_sliceProjection (hL : Odd L) : ∀ (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluct ι L N k),
    towerField ι L k N A (fun i ↦ sliceProjection ι L (towerSize L N i) *ᵥ ζ i) =
      towerField ι L k N A ζ
  | 0, _, _, _, _ => rfl
  | k + 1, N, _, A, ζ => by
    have htail : TowerFluct.tail (fun i : Fin (k + 1) ↦
        sliceProjection ι L (towerSize L N i) *ᵥ ζ i : TowerFluct ι L N (k + 1)) =
        fun i : Fin k ↦ sliceProjection ι L (towerSize L (L * N) i) *ᵥ ζ.tail i := by
      funext i
      exact linkTransport_sliceProjection_mulVec (towerSize_succ' i) (towerSize_succ' (i + 1))
        (ζ i.succ)
    have hhead : sliceSqrt ι L N k *ᵥ TowerFluct.head (fun i : Fin (k + 1) ↦
        sliceProjection ι L (towerSize L N i) *ᵥ ζ i : TowerFluct ι L N (k + 1)) =
        sliceSqrt ι L N k *ᵥ ζ.head :=
      sliceSqrt_mulVec_sliceProjection hL k (ζ 0)
    rw [towerField_succ, towerField_succ, htail, hhead]
    congr 1
    exact towerField_sliceProjection hL k (L * N) _ ζ.tail

/-! ### The fluctuation coordinates -/

variable (ι L) in
/-- **The tower field of a terminal field and link fluctuations** `A_0^↓(A, ζ)`. -/
def towerFieldOfFluct (k N : ℕ) [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (ζ : TowerFluctCoord ι L N k → ℝ) : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ :=
  towerField ι L k N A fun i l ↦ ζ ⟨i, l⟩

variable (ι L) in
/-- **The basis coordinates of the tower** ([TP1, §3.1]): on every level `j`, the coordinates of
`V_j` in its orthonormal basis `{e_i^y} ∪ {δ_b}` (`sliceBasis`). -/
abbrev TowerBasisIndex (κ : Type*) (N k : ℕ) [NeZero N] : Type _ :=
  Σ i : Fin k, (ι → ZMod (towerSize L N i)) × κ ⊕ NoncentralFace ι L (towerSize L N i)

variable {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))

variable (ι L) in
/-- **The basis coordinates of link fluctuations**: `ζ_j(Υ) = (Eⱼᵀ ζⱼ)(Υ)`. -/
def towerBasisCoord (k N : ℕ) [NeZero N] (ζ : TowerFluctCoord ι L N k → ℝ) :
    TowerBasisIndex ι L κ N k → ℝ :=
  fun c ↦ ((sliceBasis (towerSize L N c.1) b)ᵀ *ᵥ fun l ↦ ζ ⟨c.1, l⟩) c.2

variable (ι L) in
/-- **The link fluctuations of basis coordinates**: `Eⱼ ζⱼ`. -/
def towerFluctOfBasis (k N : ℕ) [NeZero N] (z : TowerBasisIndex ι L κ N k → ℝ) :
    TowerFluctCoord ι L N k → ℝ :=
  fun l ↦ (sliceBasis (towerSize L N l.1) b *ᵥ fun c ↦ z ⟨l.1, c⟩) l.2

variable (ι L) in
/-- **The tower field of a terminal field and basis coordinates** `A_0^↓(A, ζ)` of [TP1,
eq:term-downward-recursion], `Sqⱼ` acting on `Eⱼ ζⱼ`. -/
def towerFieldOfBasis (k N : ℕ) [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (z : TowerBasisIndex ι L κ N k → ℝ) : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ :=
  towerFieldOfFluct ι L k N A (towerFluctOfBasis ι L b k N z)

theorem towerBasisCoord_towerFluctOfBasis (k N : ℕ) [NeZero N]
    (z : TowerBasisIndex ι L κ N k → ℝ) :
    towerBasisCoord ι L b k N (towerFluctOfBasis ι L b k N z) = z := by
  classical
  funext c
  change ((sliceBasis (towerSize L N c.1) b)ᵀ *ᵥ
    (sliceBasis (towerSize L N c.1) b *ᵥ fun c' ↦ z ⟨c.1, c'⟩)) c.2 = z c
  rw [mulVec_mulVec, transpose_sliceBasis_mul_self, one_mulVec]

/-- **The pairing of the coordinates**: `(Eᵀ ζ) ⬝ z = ζ ⬝ (E z)`. -/
theorem towerBasisCoord_dotProduct (k N : ℕ) [NeZero N] (ζ : TowerFluctCoord ι L N k → ℝ)
    (z : TowerBasisIndex ι L κ N k → ℝ) :
    towerBasisCoord ι L b k N ζ ⬝ᵥ z = ζ ⬝ᵥ towerFluctOfBasis ι L b k N z := by
  rw [dotProduct, dotProduct, Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := dotProduct_mulVec (fun l : LatticeLink (ι → ZMod (L * towerSize L N i)) ι ↦
    ζ ⟨i, l⟩) (sliceBasis (towerSize L N i) b) (fun c ↦ z ⟨i, c⟩)
  rw [← mulVec_transpose] at h
  exact h.symm

/-- **The link fluctuations of the coordinates are the projected fluctuations**: `E Eᵀ ζ = P ζ`. -/
theorem towerFluctOfBasis_towerBasisCoord (hL : Odd L) (k N : ℕ) [NeZero N]
    (ζ : TowerFluctCoord ι L N k → ℝ) :
    towerFluctOfBasis ι L b k N (towerBasisCoord ι L b k N ζ) =
      fun l : TowerFluctCoord ι L N k ↦ (sliceProjection ι L (towerSize L N l.1) *ᵥ
        fun l' : LatticeLink (ι → ZMod (L * towerSize L N l.1)) ι ↦ ζ ⟨l.1, l'⟩) l.2 := by
  funext l
  change (sliceBasis (towerSize L N l.1) b *ᵥ ((sliceBasis (towerSize L N l.1) b)ᵀ *ᵥ
    fun l' : LatticeLink (ι → ZMod (L * towerSize L N l.1)) ι ↦ ζ ⟨l.1, l'⟩)) l.2 = _
  rw [sliceBasis_mulVec_transpose_mulVec_eq hL]

/-- **The coordinates of the projected fluctuations are those of the fluctuations.** -/
theorem towerBasisCoord_sliceProjection (hL : Odd L) (k N : ℕ) [NeZero N]
    (ζ : TowerFluctCoord ι L N k → ℝ) :
    towerBasisCoord ι L b k N
        (fun l : TowerFluctCoord ι L N k ↦ (sliceProjection ι L (towerSize L N l.1) *ᵥ
          fun l' : LatticeLink (ι → ZMod (L * towerSize L N l.1)) ι ↦ ζ ⟨l.1, l'⟩) l.2) =
      towerBasisCoord ι L b k N ζ := by
  funext c
  change ((sliceBasis (towerSize L N c.1) b)ᵀ *ᵥ (sliceProjection ι L (towerSize L N c.1) *ᵥ
    fun l' : LatticeLink (ι → ZMod (L * towerSize L N c.1)) ι ↦ ζ ⟨c.1, l'⟩)) c.2 = _
  rw [transpose_sliceBasis_mulVec_sliceProjection hL]
  rfl

/-- **The tower depends on the link fluctuations through their basis coordinates only.** -/
theorem towerFieldOfBasis_towerBasisCoord (hL : Odd L) (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluctCoord ι L N k → ℝ) :
    towerFieldOfBasis ι L b k N A (towerBasisCoord ι L b k N ζ) =
      towerFieldOfFluct ι L k N A ζ := by
  rw [towerFieldOfBasis, towerFieldOfFluct, towerFieldOfFluct,
    towerFluctOfBasis_towerBasisCoord b hL]
  exact towerField_sliceProjection hL k N A fun i l ↦ ζ ⟨i, l⟩

variable (ι L) in
/-- `ζ ↦ Eᵀ ζ` as a linear map. -/
def towerBasisCoordₗ (k N : ℕ) [NeZero N] :
    (TowerFluctCoord ι L N k → ℝ) →ₗ[ℝ] TowerBasisIndex ι L κ N k → ℝ where
  toFun := towerBasisCoord ι L b k N
  map_add' ζ ξ := by
    funext c
    simp only [towerBasisCoord, Pi.add_apply, mulVec, dotProduct, mul_add, sum_add_distrib]
  map_smul' t ζ := by
    funext c
    simp only [towerBasisCoord, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mulVec,
      dotProduct, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

variable (ι L) in
/-- `z ↦ E z` as a linear map. -/
def towerFluctOfBasisₗ (k N : ℕ) [NeZero N] :
    (TowerBasisIndex ι L κ N k → ℝ) →ₗ[ℝ] TowerFluctCoord ι L N k → ℝ where
  toFun := towerFluctOfBasis ι L b k N
  map_add' z w := by
    funext l
    simp only [towerFluctOfBasis, Pi.add_apply, mulVec, dotProduct, mul_add, sum_add_distrib]
  map_smul' t z := by
    funext l
    simp only [towerFluctOfBasis, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mulVec,
      dotProduct, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

/-- **The basis coordinates of the standard Gaussian are independent standard Gaussians**
([TP1, eq:term-tower-Gaussian], the factor `∏ dμ_I(ζ_j)`). -/
theorem map_pi_towerBasisCoord (k N : ℕ) [NeZero N] :
    (Measure.pi fun _ : TowerFluctCoord ι L N k ↦ gaussianReal 0 1).map
        (towerBasisCoord ι L b k N) =
      Measure.pi fun _ : TowerBasisIndex ι L κ N k ↦ gaussianReal 0 1 :=
  map_pi_gaussianReal_eq_of_apply_transpose (towerBasisCoordₗ ι L b k N)
    (towerFluctOfBasisₗ ι L b k N) (towerBasisCoord_dotProduct b k N)
    (towerBasisCoord_towerFluctOfBasis b k N)

/-! ### The small-field event -/

variable (ι L) in
/-- **The box of the fluctuation coordinates** `∏_j Box_j`, `Box_j = {|ζ_j(Υ)| ≤ qⱼ}` ([TP1, §3.1],
[MB1, eq:photon-Gaussian-box-mass]). -/
def towerBox (k N : ℕ) [NeZero N] (q : Fin k → ℝ) : Set (TowerBasisIndex ι L κ N k → ℝ) :=
  Set.univ.pi fun c ↦ Set.Icc (-q c.1) (q c.1)

variable (ι) in
/-- **The terminal small-field set** `|curl A(p)| ≤ t` on every plaquette (`χ_* = 1`). -/
def terminalSmall (N : ℕ) (t : ℝ) : Set (LatticeLink (ι → ZMod N) ι → ℝ) :=
  {A | ∀ p, |curl (Pi.single · 1) A p| ≤ t}

variable (ι L) in
/-- **The small-field event of the curvature** `𝔊` ([TP1, eq:term-small-field-event]): the basis
coordinates `Eⱼᵀ (T* F)ⱼ` in the box and the terminal curvature at most `t`. -/
def towerGood (k N : ℕ) [NeZero N] (q : Fin k → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι)) :=
  {F | towerBasisCoord ι L b k N (fun c ↦ towerCoordOf ι L k N F (.inr c)) ∈ towerBox ι L k N q ∧
    ∀ p, |curl (Pi.single · 1) (towerTerminalField ι L k N (towerCoordOf ι L k N F)) p| ≤ t}

variable (ι L) in
/-- **The box integral of the fluctuations** `Y(A) = ∫ ∏_j (1_{Box_j} dμ_I) g(A, curl A_0^↓(A, ζ))`
in the basis coordinates. -/
def towerBoxIntegral (k N : ℕ) [NeZero N] (q : Fin k → ℝ)
    (g : (LatticeLink (ι → ZMod N) ι → ℝ) →
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι) → ℂ)
    (A : LatticeLink (ι → ZMod N) ι → ℝ) : ℂ :=
  ∫ z in towerBox ι L k N q,
    g A (WithLp.toLp 2 (curl (Pi.single · 1) (towerFieldOfBasis ι L b k N A z)))
    ∂(Measure.pi fun _ ↦ gaussianReal 0 1)

/-! ### Coordinates of the tower curvature -/

/-- The tower coordinates of a terminal and a fluctuation coordinate vector. -/
abbrev towerCoordOfPair (k N : ℕ) (ξ : LatticeLink (ι → ZMod N) ι → ℝ)
    (ζ : TowerFluctCoord ι L N k → ℝ) : TowerCoord ι L N k → ℝ :=
  (Equiv.sumPiEquivProdPi fun _ : TowerCoord ι L N k ↦ ℝ).symm (ξ, ζ)

theorem towerCurvature_toLp_towerCoordOfPair (k N : ℕ) [NeZero N]
    (ξ : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluctCoord ι L N k → ℝ) :
    towerCurvature ι L k N (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)) =
      WithLp.toLp 2 (curl (Pi.single · 1)
        (towerFieldOfFluct ι L k N (towerTerminalRoot ι L N k *ᵥ ξ) ζ)) :=
  rfl

theorem towerTerminalField_toLp_towerCoordOfPair (k N : ℕ) [NeZero N]
    (ξ : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluctCoord ι L N k → ℝ) :
    towerTerminalField ι L k N (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)) =
      towerTerminalRoot ι L N k *ᵥ ξ :=
  rfl

/-- **The small-field event in tower coordinates**: the curvature of `(ξ, ζ)` is in `𝔊` exactly
when the basis coordinates `Eᵀ ζ` are in the box and the terminal field `S_* ξ` is small. -/
theorem towerCurvature_mem_towerGood_iff (hL : Odd L) (k N : ℕ) [NeZero N] (q : Fin k → ℝ)
    (t : ℝ) (ξ : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluctCoord ι L N k → ℝ) :
    towerCurvature ι L k N (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)) ∈
        towerGood ι L b k N q t ↔
      towerBasisCoord ι L b k N ζ ∈ towerBox ι L k N q ∧
        towerTerminalRoot ι L N k *ᵥ ξ ∈ terminalSmall ι N t := by
  rw [towerGood, Set.mem_ofPred_eq, towerCoordOf_towerCurvature k N hL,
    towerTerminalField_towerCoordProjectionCLM, towerTerminalField_toLp_towerCoordOfPair]
  have hfl : (fun c ↦ towerCoordProjectionCLM ι L k N
      (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)) (.inr c)) =
      fun l : TowerFluctCoord ι L N k ↦ (sliceProjection ι L (towerSize L N l.1) *ᵥ
        fun l' : LatticeLink (ι → ZMod (L * towerSize L N l.1)) ι ↦ ζ ⟨l.1, l'⟩) l.2 := by
    funext ⟨i, l⟩
    rfl
  rw [hfl, towerBasisCoord_sliceProjection b hL]
  rfl

theorem continuous_towerBasisCoord (k N : ℕ) [NeZero N] :
    Continuous (towerBasisCoord ι L b k N) :=
  LinearMap.continuous_of_finiteDimensional (towerBasisCoordₗ ι L b k N)

theorem continuous_towerFluctOfBasis (k N : ℕ) [NeZero N] :
    Continuous (towerFluctOfBasis ι L b k N) :=
  LinearMap.continuous_of_finiteDimensional (towerFluctOfBasisₗ ι L b k N)

omit [Fintype κ] in
theorem isClosed_towerBox (k N : ℕ) [NeZero N] (q : Fin k → ℝ) :
    IsClosed (towerBox ι L (κ := κ) k N q) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

theorem isClosed_towerGood (k N : ℕ) [NeZero N] (q : Fin k → ℝ) (t : ℝ) :
    IsClosed (towerGood ι L b k N q t) := by
  have hc : Continuous (towerCoordOf ι L k N) := continuous_towerCoordOf k N
  have hcurl (p : LatticePlaquette (ι → ZMod N) ι) :
      Continuous fun F ↦ curl (Pi.single · 1)
        (towerTerminalField ι L k N (towerCoordOf ι L k N F)) p :=
    (continuous_apply p).comp ((LinearMap.continuous_of_finiteDimensional
      (curl (ι := ι) (X := ι → ZMod N) (Pi.single · 1))).comp
        ((continuous_towerTerminalField k N).comp hc))
  have hcoord : Continuous fun F ↦
      towerBasisCoord ι L b k N (fun c ↦ towerCoordOf ι L k N F (.inr c)) :=
    (continuous_towerBasisCoord b k N).comp
      (continuous_pi fun c ↦ (PiLp.continuous_apply 2 _ _).comp hc)
  have e : towerGood ι L b k N q t =
      ((fun F ↦ towerBasisCoord ι L b k N (fun c ↦ towerCoordOf ι L k N F (.inr c))) ⁻¹'
        towerBox ι L k N q) ∩
      ⋂ p, {F | |curl (Pi.single · 1)
        (towerTerminalField ι L k N (towerCoordOf ι L k N F)) p| ≤ t} := by
    ext F
    simp [towerGood]
  rw [e]
  exact ((isClosed_towerBox k N q).preimage hcoord).inter
    (isClosed_iInter fun p ↦ isClosed_le (continuous_abs.comp (hcurl p)) continuous_const)

omit [Fintype ι] in
theorem isClosed_terminalSmall [Finite ι] (N : ℕ) [NeZero N] (t : ℝ) :
    IsClosed (terminalSmall ι N t) := by
  have e : terminalSmall ι N t = ⋂ p, {A | |curl (Pi.single · 1) A p| ≤ t} := by
    ext A
    simp [terminalSmall]
  rw [e]
  exact isClosed_iInter fun p ↦ isClosed_le (continuous_abs.comp ((continuous_apply p).comp
    (LinearMap.continuous_of_finiteDimensional _))) continuous_const

variable (ι L) in
/-- The tower curvature of a terminal field and fluctuation coordinates, a linear map. -/
def towerCurvatureOfFluct (k N : ℕ) [NeZero N] :
    ((LatticeLink (ι → ZMod N) ι → ℝ) × (TowerFluctCoord ι L N k → ℝ)) →ₗ[ℝ]
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι) where
  toFun p := WithLp.toLp 2 (curl (Pi.single · 1) (towerFieldOfFluct ι L k N p.1 p.2))
  map_add' p p' := by
    simp only [towerFieldOfFluct, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [show (fun i l ↦ p.2 ⟨i, l⟩ + p'.2 ⟨i, l⟩) =
        (fun i l ↦ p.2 ⟨i, l⟩) + (fun i l ↦ p'.2 ⟨i, l⟩) from rfl, towerField_add, map_add,
      WithLp.toLp_add]
  map_smul' c p := by
    simp only [towerFieldOfFluct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [show (fun i l ↦ c * p.2 ⟨i, l⟩) = c • (fun i l ↦ p.2 ⟨i, l⟩) from rfl, towerField_smul,
      map_smul, WithLp.toLp_smul]

/-! ### The small-field identity -/

/-- **Small-field observables of the photon tower** ([TP1, eq:term-Borel-observable]): for a
bounded measurable `g` of the terminal field and the curvature,
`∫_𝔊 g(A_*(F), F) dγ_N(F) = ∫_{|curl A| ≤ t} Y(A) dm_*(A)`, with the box integral
`Y(A) = ∫_{∏ Box_j} g(A, curl A_0^↓(A, ζ)) dμ_I(ζ)` of the basis coordinates of the
fluctuations, `𝔊` the event of [TP1, eq:term-small-field-event]. -/
theorem setIntegral_towerGood_eq (hL : Odd L) (k N : ℕ) [NeZero N]
    (q : Fin k → ℝ) (t : ℝ)
    (g : (LatticeLink (ι → ZMod N) ι → ℝ) →
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι) → ℂ)
    (hg : Measurable (Function.uncurry g)) {C : ℝ} (hgC : ∀ A F, ‖g A F‖ ≤ C) :
    ∫ F in towerGood ι L b k N q t, g (towerTerminalField ι L k N (towerCoordOf ι L k N F)) F
        ∂((stdGaussian (exactCurvatureSpace ι (towerSize L N k))).map
          (exactCurvatureSpace ι (towerSize L N k)).subtypeL) =
      ∫ A in terminalSmall ι N t, towerBoxIntegral ι L b k N q g A
        ∂(towerTerminalLaw ι L k N) := by
  set S := towerTerminalRoot ι L N k
  set μα := Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ gaussianReal 0 1
  set μβ := Measure.pi fun _ : TowerFluctCoord ι L N k ↦ gaussianReal 0 1
  have hmp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
      fun _ : TowerCoord ι L N k ↦ ℝ).symm (μα.prod μβ)
      (Measure.pi fun _ : TowerCoord ι L N k ↦ gaussianReal 0 1) :=
    measurePreserving_sumPiEquivProdPi_symm (X := fun _ : TowerCoord ι L N k ↦ ℝ)
      (fun _ ↦ gaussianReal 0 1)
  have hGood := (isClosed_towerGood b k N q t).measurableSet
  have hBoxB := (isClosed_towerBox (ι := ι) (L := L) (κ := κ) k N q).measurableSet
  have hTm := (continuous_towerBasisCoord b k N).measurable
  have hFBm := (continuous_towerFluctOfBasis b k N).measurable
  set rawBox := towerBasisCoord ι L b k N ⁻¹' towerBox ι L k N q with hraw
  have hBox : MeasurableSet rawBox := hTm hBoxB
  have hSmall := (isClosed_terminalSmall (ι := ι) N t).measurableSet
  have hT := (towerCurvature ι L k N).continuous.measurable
  have hTF := (continuous_towerTerminalField (ι := ι) (L := L) k N).measurable
  have hcurv := (LinearMap.continuous_of_finiteDimensional
    (towerCurvatureOfFluct ι L k N)).measurable
  have hS : Measurable fun ξ : LatticeLink (ι → ZMod N) ι → ℝ ↦ S *ᵥ ξ :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have htoLp : Measurable (WithLp.toLp 2 : (TowerCoord ι L N k → ℝ) → EuclideanSpace ℝ _) :=
    (PiLp.continuous_toLp 2 _).measurable
  -- the box integrand, jointly measurable
  set f : (LatticeLink (ι → ZMod N) ι → ℝ) → (TowerFluctCoord ι L N k → ℝ) → ℂ :=
    fun A ζ ↦ rawBox.indicator (fun ζ ↦ g A (towerCurvatureOfFluct ι L k N (A, ζ))) ζ
  have hfm : Measurable (Function.uncurry f) :=
    (hg.comp (measurable_fst.prodMk hcurv)).indicator (measurable_snd hBox)
  have hY : towerBoxIntegral ι L b k N q g = fun A ↦ ∫ ζ, f A ζ ∂μβ := by
    funext A
    have hGm : Measurable fun z ↦
        g A (WithLp.toLp 2 (curl (Pi.single · 1) (towerFieldOfBasis ι L b k N A z))) :=
      hg.comp (measurable_const.prodMk (hcurv.comp (measurable_const.prodMk hFBm)))
    rw [towerBoxIntegral, ← integral_indicator hBoxB, ← map_pi_towerBasisCoord b k N,
      integral_map hTm.aemeasurable (hGm.indicator hBoxB).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only [f]
    by_cases hζ : ζ ∈ rawBox
    · rw [Set.indicator_of_mem (s := towerBox ι L k N q) (Set.mem_preimage.1 hζ),
        Set.indicator_of_mem (s := rawBox) hζ]
      change g A (WithLp.toLp 2 (curl (Pi.single · 1) (towerFieldOfBasis ι L b k N A
        (towerBasisCoord ι L b k N ζ)))) = g A (WithLp.toLp 2 (curl (Pi.single · 1)
          (towerFieldOfFluct ι L k N A ζ)))
      rw [towerFieldOfBasis_towerBasisCoord b hL]
    · rw [Set.indicator_of_notMem (s := towerBox ι L k N q) (fun h ↦ hζ (Set.mem_preimage.2 h)),
        Set.indicator_of_notMem (s := rawBox) hζ]
  have hYm : StronglyMeasurable (towerBoxIntegral ι L b k N q g) := by
    rw [hY]
    exact hfm.stronglyMeasurable.integral_prod_right
  -- the common iterated form
  have hiter : ∀ (H : EuclideanSpace ℝ (TowerCoord ι L N k) → ℂ), Measurable H →
      (∀ y, ‖H y‖ ≤ C) →
      ∫ x, H (WithLp.toLp 2 x) ∂(Measure.pi fun _ : TowerCoord ι L N k ↦ gaussianReal 0 1) =
        ∫ ξ, ∫ ζ, H (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)) ∂μβ ∂μα := by
    intro H hH hHC
    rw [← hmp.integral_comp' (g := fun x ↦ H (WithLp.toLp 2 x)), integral_prod]
    · rfl
    · exact Integrable.of_bound ((hH.comp htoLp).comp
        (MeasurableEquiv.measurable _)).aestronglyMeasurable C (ae_of_all _ fun p ↦ hHC _)
  have hYC : ∀ A, ‖(terminalSmall ι N t).indicator (towerBoxIntegral ι L b k N q g) A‖ ≤ C := by
    intro A
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hgC A 0)
    by_cases hA : A ∈ terminalSmall ι N t
    · rw [Set.indicator_of_mem hA, hY]
      refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun ζ ↦ ?_)).trans ?_
      · by_cases hζ : ζ ∈ rawBox
        · simp only [f, Set.indicator_of_mem hζ]
          exact hgC _ _
        · simp only [f, Set.indicator_of_notMem hζ, norm_zero]
          exact hC0
      · simp [μβ]
    · rw [Set.indicator_of_notMem hA, norm_zero]
      exact hC0
  -- the left side
  have hGm : Measurable fun F : EuclideanSpace ℝ (LatticePlaquette
      (ι → ZMod (towerSize L N k)) ι) ↦ g (towerTerminalField ι L k N (towerCoordOf ι L k N F)) F :=
    hg.comp ((hTF.comp (continuous_towerCoordOf k N).measurable).prodMk measurable_id)
  have hGTm : Measurable ((⇑(towerCurvature ι L k N) ⁻¹' towerGood ι L b k N q t).indicator
      fun y ↦ g (towerTerminalField ι L k N (towerCoordOf ι L k N (towerCurvature ι L k N y)))
        (towerCurvature ι L k N y)) :=
    (hGm.comp hT).indicator (hT hGood)
  rw [← map_stdGaussian_towerCurvature k N hL, setIntegral_map hGood hGm.aestronglyMeasurable
      hT.aemeasurable, ← integral_indicator (hT hGood), ← map_pi_eq_stdGaussian,
    integral_map htoLp.aemeasurable hGTm.aestronglyMeasurable]
  -- the right side
  have hYTm : Measurable ((towerTerminalField ι L k N ⁻¹' terminalSmall ι N t).indicator
      fun y ↦ towerBoxIntegral ι L b k N q g (towerTerminalField ι L k N y)) :=
    (hYm.measurable.comp hTF).indicator (hTF hSmall)
  rw [towerTerminalLaw_eq k N hL, setIntegral_map hSmall hYm.aestronglyMeasurable
      hTF.aemeasurable, ← integral_indicator (hTF hSmall), ← map_pi_eq_stdGaussian,
    integral_map htoLp.aemeasurable hYTm.aestronglyMeasurable]
  -- the two iterated integrals
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hgC 0 0)
  have hG1 : ∀ ξ ζ, (⇑(towerCurvature ι L k N) ⁻¹' towerGood ι L b k N q t).indicator
      (fun y ↦ g (towerTerminalField ι L k N (towerCoordOf ι L k N (towerCurvature ι L k N y)))
        (towerCurvature ι L k N y)) (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)) =
      (terminalSmall ι N t).indicator (fun A ↦ f A ζ) (S *ᵥ ξ) := by
    intro ξ ζ
    have hTy : towerCurvature ι L k N (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)) =
        towerCurvatureOfFluct ι L k N (S *ᵥ ξ, ζ) := rfl
    have hA : towerTerminalField ι L k N (towerCoordOf ι L k N
        (towerCurvature ι L k N (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)))) = S *ᵥ ξ := by
      rw [towerCoordOf_towerCurvature k N hL, towerTerminalField_towerCoordProjectionCLM]
      rfl
    by_cases hs : S *ᵥ ξ ∈ terminalSmall ι N t
    · by_cases hb : ζ ∈ rawBox
      · rw [Set.indicator_of_mem ((Set.mem_preimage).2
          ((towerCurvature_mem_towerGood_iff b hL k N q t ξ ζ).2 ⟨hb, hs⟩)),
          Set.indicator_of_mem hs, hA, hTy]
        simp only [f, Set.indicator_of_mem hb]
      · rw [Set.indicator_of_notMem (s := ⇑(towerCurvature ι L k N) ⁻¹' towerGood ι L b k N q t)
          (fun h ↦ hb ((towerCurvature_mem_towerGood_iff b hL k N q t ξ ζ).1 h).1),
          Set.indicator_of_mem hs]
        simp only [f, Set.indicator_of_notMem hb]
    · rw [Set.indicator_of_notMem (s := ⇑(towerCurvature ι L k N) ⁻¹' towerGood ι L b k N q t)
        (fun h ↦ hs ((towerCurvature_mem_towerGood_iff b hL k N q t ξ ζ).1 h).2),
        Set.indicator_of_notMem hs]
  have hG2 : ∀ ξ ζ, (towerTerminalField ι L k N ⁻¹' terminalSmall ι N t).indicator
      (fun y ↦ towerBoxIntegral ι L b k N q g (towerTerminalField ι L k N y))
        (WithLp.toLp 2 (towerCoordOfPair k N ξ ζ)) =
      (terminalSmall ι N t).indicator (towerBoxIntegral ι L b k N q g) (S *ᵥ ξ) := by
    intro ξ ζ
    rfl
  have hb1 : ∀ y : EuclideanSpace ℝ (TowerCoord ι L N k), ‖(⇑(towerCurvature ι L k N) ⁻¹'
      towerGood ι L b k N q t).indicator (fun y ↦ g (towerTerminalField ι L k N
        (towerCoordOf ι L k N (towerCurvature ι L k N y))) (towerCurvature ι L k N y)) y‖ ≤ C := by
    intro y
    by_cases hy : y ∈ ⇑(towerCurvature ι L k N) ⁻¹' towerGood ι L b k N q t
    · rw [Set.indicator_of_mem hy]
      exact hgC _ _
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact hC0
  have hb2 : ∀ y : EuclideanSpace ℝ (TowerCoord ι L N k), ‖(towerTerminalField ι L k N ⁻¹'
      terminalSmall ι N t).indicator (fun y ↦ towerBoxIntegral ι L b k N q g
        (towerTerminalField ι L k N y)) y‖ ≤ C := by
    intro y
    by_cases hy : y ∈ towerTerminalField ι L k N ⁻¹' terminalSmall ι N t
    · rw [Set.indicator_of_mem hy]
      have h := hYC (towerTerminalField ι L k N y)
      rwa [Set.indicator_of_mem (Set.mem_preimage.1 hy)] at h
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact hC0
  rw [hiter _ hGTm hb1, hiter _ hYTm hb2]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [hG1, hG2, integral_const, probReal_univ, one_smul]
  by_cases hs : S *ᵥ ξ ∈ terminalSmall ι N t
  · simp only [Set.indicator_of_mem hs, hY]
  · simp only [Set.indicator_of_notMem hs, integral_zero]

/-! ### The normalized box law -/

/-- **The box integral is the box mass times the integral against the normalized box law**
([NL1, eq:rg-step-box-normalization]): `Y(A) = μ_I(∏ Box_j) ∫ g(A, curl A_0^↓(A, ζ)) dμ̂(ζ)`, with
`μ̂` the product of the normalized laws `boxGaussian qⱼ` of the basis coordinates. -/
theorem towerBoxIntegral_eq_smul (k N : ℕ) [NeZero N] {q : Fin k → ℝ} (hq : ∀ i, 0 < q i)
    (g : (LatticeLink (ι → ZMod N) ι → ℝ) →
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι) → ℂ)
    (A : LatticeLink (ι → ZMod N) ι → ℝ) :
    towerBoxIntegral ι L b k N q g A =
      ((Measure.pi fun _ : TowerBasisIndex ι L κ N k ↦ gaussianReal 0 1)
          (towerBox ι L k N q)).toReal •
        ∫ Φ, g A (WithLp.toLp 2 (curl (Pi.single · 1)
          (towerFieldOfBasis ι L b k N A fun c ↦ (Φ c : ℝ))))
          ∂(Measure.pi fun c : TowerBasisIndex ι L κ N k ↦ boxGaussian (q c.1)) :=
  setIntegral_pi_box_eq (V := TowerBasisIndex ι L κ N k) (q := fun c ↦ q c.1)
    (fun c ↦ hq c.1) _

/-- **The box mass is the exact product** ([MB1, eq:photon-Gaussian-box-mass]):
`μ_I(∏_j Box_j) = ∏_j P(|g| ≤ qⱼ)^{dim V_j}`, `dim V_j` the number of basis coordinates of the
level `j`. -/
theorem pi_gaussianReal_towerBox (k N : ℕ) [NeZero N] (q : Fin k → ℝ) :
    (Measure.pi fun _ : TowerBasisIndex ι L κ N k ↦ gaussianReal 0 1)
        (towerBox ι L (κ := κ) k N q) =
      ∏ i, gaussianReal 0 1 (Set.Icc (-q i) (q i)) ^ Fintype.card
        ((ι → ZMod (towerSize L N i)) × κ ⊕ NoncentralFace ι L (towerSize L N i)) := by
  rw [towerBox, Measure.pi_pi, Fintype.prod_sigma]
  exact prod_congr rfl fun i _ ↦ by
    dsimp only
    rw [prod_const, card_univ]

variable (ι L κ) in
/-- **The vacuum energy per site of the box of one level** `δε⁰ = (dim V / n) (-log P(|g| ≤ q))`
([MB1, eq:photon-Gaussian-box-mass]), `n` the number of sites of the fine torus `(ℤ/L N)^ι` and
`V` the fluctuation space of the block step to `(ℤ/N)^ι`. -/
def sliceBoxEnergy (N : ℕ) [NeZero N] (q : ℝ) : ℝ :=
  ((Fintype.card ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) : ℝ) /
      Fintype.card (ι → ZMod (L * N))) * -Real.log (gaussianReal 0 1 (Set.Icc (-q) q)).toReal

include b in
/-- **The box normalization of one block integration** ([MB1, eq:photon-Gaussian-box-mass],
[NL1, eq:rg-step-box-normalization]): for `q ≥ 1` the box `Box = {|ζ(Υ)| ≤ q}` of the basis
coordinates has the mass `μ_I(Box) = exp (-n δε⁰)` over the `n` sites of the fine torus, with
`0 ≤ δε⁰ ≤ 2 d e^{-q²/2}`, the coordinates being independent. -/
theorem pi_gaussianReal_sliceBox_toReal (N : ℕ) [NeZero N] {q : ℝ} (hq : 1 ≤ q) :
    (Measure.pi (fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦ gaussianReal 0 1)
        (Set.univ.pi fun _ ↦ Set.Icc (-q) q)).toReal =
      Real.exp (-(Fintype.card (ι → ZMod (L * N)) * sliceBoxEnergy ι L κ N q)) ∧
      0 ≤ sliceBoxEnergy ι L κ N q ∧
      sliceBoxEnergy ι L κ N q ≤ 2 * Fintype.card ι * Real.exp (-q ^ 2 / 2) := by
  obtain ⟨h1, h2, h3⟩ := pi_gaussianReal_box_toReal
    (V := (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) hq
  set δ := -Real.log (gaussianReal 0 1 (Set.Icc (-q) q)).toReal
  set V : ℝ := (Fintype.card ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) : ℝ)
  set n : ℝ := (Fintype.card (ι → ZMod (L * N)) : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hE : sliceBoxEnergy ι L κ N q = V / n * δ := rfl
  have hV : V ≤ Fintype.card ι * n := by
    have h := card_sliceBasisIndex_le (N := N) b
    rw [Fintype.card_congr LatticeLink.equivProd, Fintype.card_prod] at h
    simp only [V, n]
    exact_mod_cast h.trans (by rw [mul_comm])
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hE]
    congr 2
    field_simp
  · rw [hE]
    exact mul_nonneg (div_nonneg hV0 hn.le) h2
  · rw [hE]
    have hVn : V / n ≤ Fintype.card ι := (div_le_iff₀ hn).2 hV
    have he : 0 ≤ Real.exp (-q ^ 2 / 2) := (Real.exp_pos _).le
    calc V / n * δ ≤ Fintype.card ι * (2 * Real.exp (-q ^ 2 / 2)) :=
          mul_le_mul hVn h3 h2 (Nat.cast_nonneg _)
      _ = 2 * Fintype.card ι * Real.exp (-q ^ 2 / 2) := by ring

variable (ι L κ) in
/-- **The vacuum energy per site of the box is nonnegative** ([MB1, eq:photon-Gaussian-box-mass],
[CV1, eq:rgcov-box-vacuum]: `δε⁰ = -d_V log P(|g| ≤ q) ≥ 0`), for every `q`: `P(|g| ≤ q) ≤ 1`.
For `q ≥ 1` this is the second conjunct of `pi_gaussianReal_sliceBox_toReal`; at `q ≤ 0` the
probability is `0` and the value is `-log 0 = 0`. -/
theorem sliceBoxEnergy_nonneg (N : ℕ) [NeZero N] (q : ℝ) : 0 ≤ sliceBoxEnergy ι L κ N q :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one))

include b in
/-- **`δε⁰ ≤ 12 e^{-q²/2}`** ([MB1, eq:photon-Gaussian-box-mass]) in dimension `d ≤ 6`. -/
theorem sliceBoxEnergy_le_twelve_mul (N : ℕ) [NeZero N] (hι : Fintype.card ι ≤ 6) {q : ℝ}
    (hq : 1 ≤ q) : sliceBoxEnergy ι L κ N q ≤ 12 * Real.exp (-q ^ 2 / 2) := by
  have h := (pi_gaussianReal_sliceBox_toReal b N hq).2.2
  have hd : (Fintype.card ι : ℝ) ≤ 6 := by exact_mod_cast hι
  have he : 0 ≤ Real.exp (-q ^ 2 / 2) := (Real.exp_pos _).le
  nlinarith

/-! ### The large-field complement -/

/-- **The basis coordinates are orthonormal pairings with the curvature** ([TP1, Proposition 3.1]:
there are orthonormal `φ_{j,Υ} ∈ F_N` with `ζ_j(Υ) = ⟨φ_{j,Υ}, F⟩`): `φ_c = T (0, Eⱼ e_c)`. -/
theorem exists_orthonormal_towerBasisCoord_towerCoordOf_eq_inner (hL : Odd L) (k N : ℕ)
    [NeZero N] :
    ∃ φ : TowerBasisIndex ι L κ N k →
        EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      Orthonormal ℝ φ ∧ (∀ c, φ c ∈ exactCurvatureSpace ι (towerSize L N k)) ∧
      ∀ c F, towerBasisCoord ι L b k N (fun l ↦ towerCoordOf ι L k N F (.inr l)) c = ⟪φ c, F⟫ := by
  classical
  let u : TowerBasisIndex ι L κ N k → TowerFluctCoord ι L N k → ℝ :=
    fun c ↦ towerFluctOfBasis ι L b k N (Pi.single c 1)
  let w : TowerBasisIndex ι L κ N k → EuclideanSpace ℝ (TowerCoord ι L N k) :=
    fun c ↦ WithLp.toLp 2 (Sum.elim 0 (u c))
  have hu (c) (ζ : TowerFluctCoord ι L N k → ℝ) : towerBasisCoord ι L b k N ζ c = ζ ⬝ᵥ u c := by
    rw [← towerBasisCoord_dotProduct, dotProduct_single, mul_one]
  have hinner (c) (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
      ⟪w c, x⟫ = (fun l ↦ x (.inr l)) ⬝ᵥ u c := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_sum_type]
    simp [w, dotProduct]
  have hQ (c) : towerCoordProjectionCLM ι L k N (w c) = w c := by
    have hP := towerFluctOfBasis_towerBasisCoord b hL k N (u c)
    rw [towerBasisCoord_towerFluctOfBasis] at hP
    ext x
    rcases x with l | ⟨i, l⟩
    · have h0 : towerTerminalCoord ι L (Sum.elim 0 (u c) : TowerCoord ι L N k → ℝ) = 0 := rfl
      simp [towerCoordProjectionCLM_apply, towerCoordProjection, w, h0]
    · exact (congrFun hP ⟨i, l⟩).symm
  have hTT (x y : EuclideanSpace ℝ (TowerCoord ι L N k)) :
      ⟪towerCurvature ι L k N x, towerCurvature ι L k N y⟫ =
        ⟪x, towerCoordProjectionCLM ι L k N y⟫ := by
    rw [← towerCoordOf_towerCurvature k N hL y, towerCoordOf,
      ContinuousLinearMap.adjoint_inner_right]
  refine ⟨fun c ↦ towerCurvature ι L k N (w c), ?_, fun c ↦ ?_, fun c F ↦ ?_⟩
  · refine orthonormal_iff_ite.2 fun c c' ↦ ?_
    rw [hTT, hQ, hinner]
    change u c' ⬝ᵥ u c = _
    rw [← hu, towerBasisCoord_towerFluctOfBasis, Pi.single_apply]
  · rw [← range_towerCurvature k N hL]
    exact LinearMap.mem_range_self _ _
  · rw [hu, ← hinner, towerCoordOf, ContinuousLinearMap.adjoint_inner_right]

/-- **The large-field complement** ([TP1, Proposition 3.2] `μ̄(𝔊ᶜ) ≤ ε₃` by the union bound
eq:term-complement-union, in lattice units): for a law `μ` of the curvature with Gaussian
domination on the exact curvatures, `∫ e^{⟨g, F⟩} dμ ≤ e^{‖P_{F_N} g‖²/2}`, the complement of the
small-field event `𝔊` (`towerGood`) has
`μ(𝔊ᶜ) ≤ ∑_{j, Υ} 2 e^{-qⱼ²/2} + 2 #P e^{-t²/(2 c_k²)}`, the sum over the basis coordinates `Υ`
of every level `j` (`dim V_j` terms, eq:term-tower-coordinate-count). -/
theorem measure_compl_towerGood_le_of_lintegral_exp_le (hL : Odd L) (k N : ℕ) [NeZero N]
    {μ : Measure (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι))}
    (hGD : ∀ g, ∫⁻ F, ENNReal.ofReal (Real.exp ⟪g, F⟫) ∂μ ≤
      ENNReal.ofReal (Real.exp
        (‖(exactCurvatureSpace ι (towerSize L N k)).starProjection g‖ ^ 2 / 2)))
    (q : Fin k → ℝ) (hq : ∀ i, 0 ≤ q i) {t : ℝ} (ht : 0 ≤ t) :
    μ (towerGood ι L b k N q t)ᶜ ≤
      ∑ c : TowerBasisIndex ι L κ N k, ENNReal.ofReal (2 * Real.exp (-q c.1 ^ 2 / 2)) +
        Fintype.card (LatticePlaquette (ι → ZMod N) ι) *
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * towerCurlScale L ι k ^ 2))) := by
  have hsub : (towerGood ι L b k N q t)ᶜ ⊆
      (⋃ c : TowerBasisIndex ι L κ N k, {F | q c.1 <
        |towerBasisCoord ι L b k N (fun l ↦ towerCoordOf ι L k N F (.inr l)) c|}) ∪
      ⋃ p, {F | t < |towerTerminalCurl ι L k N p (towerCoordOf ι L k N F)|} := by
    intro F hF
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_lt] at h
    have hbox : towerBasisCoord ι L b k N (fun l ↦ towerCoordOf ι L k N F (.inr l)) ∈
        towerBox ι L k N q := Set.mem_univ_pi.2 fun c ↦ abs_le.1 (h.1 c)
    exact hF (by rw [towerGood, Set.mem_ofPred_eq]; exact ⟨hbox, h.2⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · obtain ⟨φ, hφ, -, hc⟩ := exists_orthonormal_towerBasisCoord_towerCoordOf_eq_inner b hL k N
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    simp only [hc]
    simpa using measure_lt_abs_inner_le_of_lintegral_exp_le hGD one_pos (hφ.1 c).le (hq c.1)
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    obtain ⟨g, hg, hc⟩ := exists_apply_towerCoordOf_eq_inner k N hL (towerTerminalCurl ι L k N p)
    simp only [hc]
    exact measure_lt_abs_inner_le_of_lintegral_exp_le hGD (towerCurlScale_pos k)
      (hg.trans (norm_towerTerminalCurl_le k N hL p)) ht

end LatticeGauge.Abelian
