/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumn

/-!
# The multiplier of the second jets from the current

T. Bałaban, CMP 99 (1985), 389. The second quadratic form of (3.128) is
`⟨A, Δ^{(2)} A⟩ = 2 ⟨H C^{(2)}(A), J⟩` (3.134), written in (3.136) with the multiplier
`(L^jη)^{d+1} (H*J)(b)` on the bonds `b ∈ Λ_j`, bounded on p. 422 from (3.36) and (3.133). The class
theorems of `MultiscaleRowCovarianceCurved` take a real multiplier `φ` with
`‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `B_φ ≤ B_*`, as a premise. Here the multiplier is built from
the current and the constrained minimiser `H_π` of the pulled form at the print's objects, and the
premise is discharged.

* `star_mulVec_single_pow_dotProduct_eq`, `pow_sub_one_mul_mul_inv_pow_mul_zpow_sub_three`,
  `exists_pos_forall_add_mul_mul_le`: the column at the datum `s^d e_c` against the column of
  `M diag(v)` at `e_c`, the power count, and the smallness of `(C₀ + C₁ x) x`;
* `exists_norm_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`: the pairing of the
  current with the columns of `H_π` at the unit data `m_c^d e_c` of the print's normalisation,
  `|⟨H_π (m_c^d e_c), J⟩| ≤ (C₀ + C₁ ε_J) ε_J m_c^d / m_c^4`, `m_c = L^{j(c)}`;
* `exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`: its real part, the
  multiplier `φ_c = Re ⟨H_π (m_c^d e_c), J⟩`, is real and has the bound of the premise with
  `B_φ = (C₀ + C₁ ε_J) ε_J`;
* `exists_isUnit_and_blockNorm_inv_sub_le_of_current`, `exists_pointwise_inv_sub_le_of_current`,
  `exists_blockNorm_inv_lineCovariance_sub_le_of_current`,
  `exists_blockNorm_scale_inv_lineCovariance_sub_le_of_current`,
  `exists_blockSchurNorm_constrainedMinimizer_sub_le_of_current`: the five class theorems of
  `MultiscaleRowCovarianceCurved` (`Δ' - Ξ`) at this multiplier, the premise `B_φ ≤ B_*`
  discharged by the smallness of the constant of the current;
* `isUnit_and_blockNorm_inv_sub_le_of_current_flat_witness`,
  `pointwise_inv_sub_le_of_current_flat_witness`,
  `blockNorm_inv_lineCovariance_sub_le_of_current_flat_witness`,
  `blockNorm_scale_inv_lineCovariance_sub_le_of_current_flat_witness`,
  `blockSchurNorm_constrainedMinimizer_sub_le_of_current_flat_witness`: their hypotheses together at
  the flat field (premise satisfiability; the current, the multiplier and `Ξ` vanish there).

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the bound `ε_J ℓ⁻³` of the current in the place of (3.36); the averages of
the `1`-forms are a READING of `Q_j(U)` of (3.15); the multiplier is the REAL PART of the pairing in
the carrier's complex coordinates (the print's objects are real; that the pairing is real is not
proved here).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.126)–(3.137), pp. 420–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The column at the datum `s^d e_c` against the column of `M diag(v)` at `e_c`**: for a complex
matrix `M`, real weights `v` with `v c = s`, `d ≠ 0` and a vector `J`,
`⟨M (s^d e_c), J⟩ = s^{d-1} ⟨(M diag(v)) e_c, J⟩` (the pairing `star u ⬝ᵥ J`). Proof: the column
`M (x e_c) = x M_{·c}` (`dotProduct_single`), `(M diag(v))_{qc} = M_{qc} v_c` (`mul_diagonal`),
`s^d = s^{d-1} s` (`pow_sub_one_mul`), and `star` of a real scalar. -/
theorem star_mulVec_single_pow_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (v : n → ℝ) (c : n) {s : ℝ} (hv : v c = s) {d : ℕ} (hd : d ≠ 0)
    (J : m → ℂ) :
    star (M *ᵥ Pi.single c ((s ^ d : ℝ) : ℂ)) ⬝ᵥ J =
      ((s ^ (d - 1) : ℝ) : ℂ) *
        (star ((M * diagonal (fun r ↦ ((v r : ℝ) : ℂ))) *ᵥ Pi.single c 1) ⬝ᵥ J) := by
  have key : ∀ (P : Matrix m n ℂ) (x : ℂ) (q : m), (P *ᵥ Pi.single c x) q = P q c * x :=
    fun P x q ↦ dotProduct_single (fun j ↦ P q j) x c
  have hcol : M *ᵥ Pi.single c ((s ^ d : ℝ) : ℂ) = ((s ^ (d - 1) : ℝ) : ℂ) •
      ((M * diagonal (fun r ↦ ((v r : ℝ) : ℂ))) *ᵥ Pi.single c 1) := by
    funext q
    simp only [Pi.smul_apply, key, mul_diagonal, smul_eq_mul, mul_one]
    rw [hv, ← pow_sub_one_mul hd s]
    push_cast
    ring
  rw [hcol, star_smul, smul_dotProduct, smul_eq_mul]
  congr 1
  exact Complex.conj_ofReal _

/-- **The power count of the print's normalisation**: for `s > 0` and `d ≠ 0`,
`s^{d-1} (X s^{-d} s^{d-3}) = X s^d / s^4`. -/
theorem pow_sub_one_mul_mul_inv_pow_mul_zpow_sub_three {s X : ℝ} (hs : 0 < s) {d : ℕ}
    (hd : d ≠ 0) :
    s ^ (d - 1) * (X * (s ^ d)⁻¹ * s ^ ((d : ℤ) - 3)) = X * (s ^ d / s ^ 4) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 :=
    ⟨d - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd)).symm⟩
  have hs0 := hs.ne'
  rw [Nat.add_sub_cancel, zpow_sub₀ hs0, zpow_natCast, zpow_ofNat]
  field_simp
  ring

/-- **The smallness of `(C₀ + C₁ x) x`**: for `C₀, C₁ ≥ 0`, `a > 0` and `B > 0` there is
`0 < e ≤ a` with `(C₀ + C₁ x) x ≤ B` for every `0 ≤ x ≤ e`:
`e = min a (B / (C₀ + C₁ a + 1))`. -/
theorem exists_pos_forall_add_mul_mul_le {C₀ C₁ a B : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (ha : 0 < a) (hB : 0 < B) :
    ∃ e : ℝ, 0 < e ∧ e ≤ a ∧ ∀ x : ℝ, 0 ≤ x → x ≤ e → (C₀ + C₁ * x) * x ≤ B := by
  have hD : 0 < C₀ + C₁ * a + 1 := by positivity
  refine ⟨min a (B / (C₀ + C₁ * a + 1)), lt_min ha (div_pos hB hD), min_le_left _ _,
    fun x hx hxe ↦ ?_⟩
  have hxa : x ≤ a := hxe.trans (min_le_left _ _)
  have hxB : x ≤ B / (C₀ + C₁ * a + 1) := hxe.trans (min_le_right _ _)
  have h1 : C₀ + C₁ * x ≤ C₀ + C₁ * a + 1 := by
    have := mul_le_mul_of_nonneg_left hxa hC₁
    linarith
  calc (C₀ + C₁ * x) * x ≤ (C₀ + C₁ * a + 1) * x := mul_le_mul_of_nonneg_right h1 hx
    _ ≤ (C₀ + C₁ * a + 1) * (B / (C₀ + C₁ * a + 1)) := mul_le_mul_of_nonneg_left hxB hD.le
    _ = B := mul_div_cancel₀ B hD.ne'

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_norm_star_pullbackGauge_constrainedMinimizer_current_le` (the print's
averages read as the carrier's tower block-sum averages; all links of the torus; the plaquette bound
in the place of (3.35), with the bound `ε_J ℓ⁻³` of the current in the place of (3.36); `L ≥ 3`),
here in the print's normalisation of the data: the unit datum on a bond-colour `c` of the level
`j(c)` is `m_c^d e_c`, `m_c = L^{j(c)}` (the factor `L^{d j}` of the rows of `Qb`), and the anchor
`a_c` has `ℓ(a_c) = m_c` (`layer_anchor_of_isLevelBond`). The print bounds `(H*J)(b)` below (3.136)
(T. Bałaban, CMP 99 (1985), 389), from (3.36) and (3.133).

**The pairing of the current with the columns of the constrained minimiser of the pulled form at the
unit data of the print's normalisation**: for `L ≥ 3` and `a > 0` there are `C₀, C₁ ≥ 0`, `ε_* > 0`,
`ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`,
`proj`, bound before the volume, the depth, the geometry, the separation and the background, such
that, with the hypotheses and the objects of
`exists_norm_star_pullbackGauge_constrainedMinimizer_current_le`, for every bond-colour `c`:
`|⟨H_π (m_c^d e_c), J⟩| ≤ (C₀ + C₁ ε_J) ε_J m_c^d / m_c^4`, `H_π = H(G, Qb)`, `J` the current in the
trace coordinates of `b`. Proof: that theorem at one rate, `star_mulVec_single_pow_dotProduct_eq`
(`⟨H_π (m_c^d e_c), J⟩ = m_c^{d-1} ⟨H_π diag(m) e_c, J⟩`), `ℓ(a_c) = m_c` and
`pow_sub_one_mul_mul_inv_pow_mul_zpow_sub_three`. -/
theorem exists_norm_star_pullbackGauge_constrainedMinimizer_mulVec_current_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
        ‖star (constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single c ((((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))‖ ≤
          (C₀ + C₁ * εJ) * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι /
            ((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ 4) := by
  refine (exists_norm_star_pullbackGauge_constrainedMinimizer_current_le b τ htr hb (ι := ι)
    hL ha proj hproj).elim fun μ₀ h ↦ ?_
  refine (h.2 μ₀ h.1 le_rfl).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦
    h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨C₀, C₁, εs, εJs, ϱs, νs, H.1, H.2.1, H.2.2.1, H.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ c ↦ ?_⟩
  have hd : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hs : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1.1 : ℕ) :=
    pow_pos (by exact_mod_cast (show 0 < L by omega)) _
  have hma : layerScale L k Ω (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
        (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))) = (L : ℝ) ^ (c.1.1.1.1 : ℕ) := by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.1.2) c.1.2).1]
  have key := H.2.2.2.2 N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb
    Q' hQ' D hD Rℓ hRℓ c
  rw [hma] at key
  rw [star_mulVec_single_pow_dotProduct_eq _
    (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (L : ℝ) ^ (r.1.1.1.1 : ℕ)) c (s := (L : ℝ) ^ (c.1.1.1.1 : ℕ)) rfl hd, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs.le _)]
  exact (mul_le_mul_of_nonneg_left key (pow_nonneg hs.le _)).trans_eq
    (pow_sub_one_mul_mul_inv_pow_mul_zpow_sub_three hs hd)

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_norm_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`; the
multiplier is the REAL PART of the pairing in the carrier's complex coordinates (the print's objects
are real; that the pairing itself is real is not proved here). READING of the multiplier
`(L^jη)^{d+1} (H*J)(b)` of (3.136) (T. Bałaban, CMP 99 (1985), 389) at the matrix `Ξ` of the class
theorems of `MultiscaleRowCovarianceCurved`: `Ξ = ∑_c φ_c D² coord_c` against the rows
`L^{d j} coord_c` of `Qb`, so that `φ_c = ⟨H_π (L^{d j} e_c), J⟩`.

**The multiplier of the second jets from the current is real and has the bound of the class
theorems**: for `L ≥ 3` and `a > 0` there are `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`
(bound as in `exists_norm_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`) such that,
with its hypotheses and objects, the multiplier `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩`,
`m_c = L^{j(c)}`, is real and `‖φ_{(c,i)}‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}` with
`B_φ = (C₀ + C₁ ε_J) ε_J`: the premise of
`exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette` and of the class theorems
after it. Proof: `|Re z| ≤ |z|` and `(L^j)^d = (L^d)^j`. -/
theorem exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
      (∀ c i, ‖φm c i‖ ≤ (C₀ + C₁ * εJ) * εJ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧ ∀ c i, star (φm c i) = φm c i := by
  refine (exists_norm_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) hL ha proj hproj).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦
    h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨C₀, C₁, εs, εJs, ϱs, νs, H.1, H.2.1, H.2.2.1, H.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ φm hφm ↦ ?_⟩
  subst hφm
  refine ⟨fun c i ↦ ?_, fun c i ↦ Complex.conj_ofReal _⟩
  have key := H.2.2.2.2 N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb
    Q' hQ' D hD Rℓ hRℓ (c, i)
  refine (Complex.norm_real _).trans_le ((Real.norm_eq_abs _).trans_le
    ((Complex.abs_re_le_norm _).trans (key.trans_eq ?_)))
  rw [pow_right_comm (L : ℝ) (Fintype.card ι) (c.1.1.1 : ℕ)]

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette` (the
print's averages (3.15) read as the carrier's tower block-sum averages, a READING of `Q_j(U)`; all
links of the torus; the plaquette bound in the place of (3.35); `L ≥ 3`; NO PRINTED COUNTERPART:
toward Theorem 3.12 and (3.133)), with the bound `ε_J ℓ⁻³` of the current in the place of (3.36) (T.
Bałaban, CMP 99 (1985), 389) and the multiplier the real part of the pairing
(`exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`).

**`G⁻¹(Q) + Δ' - Ξ` is invertible with decaying blocks at the print's objects, `Ξ` the second jets
at the multiplier from the current**: for `L ≥ 3` and `a > 0` there are `K₀ > 0`, a rate `t > 0`,
`ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`,
`τ`, `proj`, bound before the volume, the depth, the geometry, the separation and the background,
such that on every geometry, separation and background of the hypotheses of
`exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette` with current at most
`ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, at `Ξ` with the multiplier `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩`
(`H_π` the constrained minimiser of the pulled form at the print's objects, `m_c = L^{j(c)}`),
`T = G⁻¹(Qb) + (Δ' - Ξ)` is invertible and the blocks of `S⁻¹ T⁻¹ S⁻¹` between the cells of the
corners `y`, `z` are at most `2 (4 K₀) e^{2 d t} e^{-t D(y, z)}`. The premise `B_φ ≤ B_*` of
`exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette` is discharged:
`B_φ = (C₀ + C₁ ε_J) ε_J ≤ B_*` for `ε_J ≤ ε_J*` (`exists_pos_forall_add_mul_mul_le`). -/
theorem exists_isUnit_and_blockNorm_inv_sub_le_of_current [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      IsUnit (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  refine (exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun K₀ h ↦ h.elim fun t h ↦ ?_
  refine h.2.2.elim fun Bs h' ↦ h'.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs HX ↦ ?_
  refine (exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C₀ h'' ↦ h''.elim fun C₁ h'' ↦
    h''.elim fun εs' h'' ↦ h''.elim fun εJs' h'' ↦ h''.elim fun ϱs' h'' ↦
    h''.elim fun νs' HM ↦ ?_
  refine (exists_pos_forall_add_mul_mul_le HM.1 HM.2.1 HM.2.2.2.1 HX.1).elim fun e he ↦ ?_
  refine ⟨K₀, t, h.1, h.2.1, min εs εs', e, max ϱs ϱs', max νs νs',
    lt_min HX.2.1 HM.2.2.1, he.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ φm hφm ↦ ?_⟩
  have hM := HM.2.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans he.2.1) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm
  exact HX.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep
    W ε hε0 (hεs.trans (min_le_left _ _)) hW Qb hQb φm ((C₀ + C₁ * εJ) * εJ)
    (mul_nonneg (add_nonneg HM.1 (mul_nonneg HM.2.1 hεJ0)) hεJ0) (he.2.2 εJ hεJ0 hεJ) hM.1 hM.2

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_pointwise_inv_hessianCurlDefect_sub_le` (the print's averages (3.15)
read as the carrier's tower block-sum averages, a READING of `Q_j(U)`; all links of the torus; the
plaquette bound in the place of (3.35); `L ≥ 3`; NO PRINTED COUNTERPART for the operator with
`Δ' - Ξ`: the print's (3.42) is stated for `G`), with the bound `ε_J ℓ⁻³` of the current in the
place of (3.36) (T. Bałaban, CMP 99 (1985), 389) and the multiplier the real part of the pairing
(`exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`).

**The value and covariant gradient bounds of `(G⁻¹(Q) + Δ' - Ξ)⁻¹` at the print's objects, `Ξ` the
second jets at the multiplier from the current**: for `L ≥ 3` and `a > 0` there are `C ≥ 0`, a rate
`δ₀ > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra
with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the separation and the
background, such that on every geometry, separation and background of the hypotheses of
`exists_pointwise_inv_hessianCurlDefect_sub_le` with current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, at
`Ξ` with the multiplier `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩` (`H_π` the constrained minimiser
of the pulled form at the print's objects, `m_c = L^{j(c)}`), `T = G⁻¹(Qb) + (Δ' - Ξ)` is invertible
and, for every datum `f` supported in the cell of a corner `c` with `‖f‖ ≤ M₀`,
`‖(T⁻¹ f)(x)‖ ≤ C M₀ ℓ(x)² e^{-δ₀ D(y_x, c)}` and the covariant differences of `T⁻¹ f` are at most
`C M₀ ℓ(x) e^{-δ₀ D(y_x, c)}`. The premise `B_φ ≤ B_*` of
`exists_pointwise_inv_hessianCurlDefect_sub_le` is discharged: `B_φ = (C₀ + C₁ ε_J) ε_J ≤ B_*` for
`ε_J ≤ ε_J*` (`exists_pos_forall_add_mul_mul_le`). -/
theorem exists_pointwise_inv_sub_le_of_current [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  refine (exists_pointwise_inv_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun Bs h' ↦ h'.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs HX ↦ ?_
  refine (exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C₀ h'' ↦ h''.elim fun C₁ h'' ↦
    h''.elim fun εs' h'' ↦ h''.elim fun εJs' h'' ↦ h''.elim fun ϱs' h'' ↦
    h''.elim fun νs' HM ↦ ?_
  refine (exists_pos_forall_add_mul_mul_le HM.1 HM.2.1 HM.2.2.2.1 HX.1).elim fun e he ↦ ?_
  refine ⟨C, δ₀, h.1, h.2.1, min εs εs', e, max ϱs ϱs', max νs νs',
    lt_min HX.2.1 HM.2.2.1, he.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ φm hφm ↦ ?_⟩
  have hM := HM.2.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans he.2.1) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm
  exact HX.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep
    W ε hε0 (hεs.trans (min_le_left _ _)) hW Qb hQb φm ((C₀ + C₁ * εJ) * εJ)
    (mul_nonneg (add_nonneg HM.1 (mul_nonneg HM.2.1 hεJ0)) hεJ0) (he.2.2 εJ hεJ0 hεJ) hM.1 hM.2

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le` (the print's
averages (3.15) read as the carrier's tower block-sum averages, a READING of `Q_j(U)`; all links of
the torus; the plaquette bound in the place of (3.35); `L ≥ 3`; the print's (3.132) is stated for
`G`), with the bound `ε_J ℓ⁻³` of the current in the place of (3.36) (T. Bałaban, CMP 99 (1985),
389) and the multiplier the real part of the pairing
(`exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`).

**(3.132) at `G⁻¹(Q) + Δ' - Ξ` in the normalised coordinates at the print's objects, `Ξ` the second
jets at the multiplier from the current**: for `L ≥ 3` and `a > 0` there are `C ≥ 0`, a rate
`δ₀ > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra
with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the separation and the
background, such that on every geometry, separation and background of the hypotheses of
`exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le` with current at most `ε_J ℓ⁻³`,
`0 ≤ ε_J ≤ ε_J*`, at `Ξ` with the multiplier `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩` (`H_π` the
constrained minimiser of the pulled form at the print's objects, `m_c = L^{j(c)}`), the blocks of
`(S Qb T⁻¹ Qbᴴ S)⁻¹`, `T = G⁻¹(Qb) + (Δ' - Ξ)`, `S = diag(√w_1)`, between the bonds `c₁`, `c₂` are
at most `C e^{-δ₀ D(a_{c₁}, a_{c₂})}`. The premise `B_φ ≤ B_*` of
`exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le` is discharged:
`B_φ = (C₀ + C₁ ε_J) ε_J ≤ B_*` for `ε_J ≤ ε_J*` (`exists_pos_forall_add_mul_mul_le`). -/
theorem exists_blockNorm_inv_lineCovariance_sub_le_of_current [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
          C * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
              (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun Bs h' ↦ h'.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs HX ↦ ?_
  refine (exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C₀ h'' ↦ h''.elim fun C₁ h'' ↦
    h''.elim fun εs' h'' ↦ h''.elim fun εJs' h'' ↦ h''.elim fun ϱs' h'' ↦
    h''.elim fun νs' HM ↦ ?_
  refine (exists_pos_forall_add_mul_mul_le HM.1 HM.2.1 HM.2.2.2.1 HX.1).elim fun e he ↦ ?_
  refine ⟨C, δ₀, h.1, h.2.1, min εs εs', e, max ϱs ϱs', max νs νs',
    lt_min HX.2.1 HM.2.2.1, he.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ φm hφm ↦ ?_⟩
  have hM := HM.2.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans he.2.1) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm
  exact HX.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep
    W ε hε0 (hεs.trans (min_le_left _ _)) hW Qb hQb φm ((C₀ + C₁ * εJ) * εJ)
    (mul_nonneg (add_nonneg HM.1 (mul_nonneg HM.2.1 hεJ0)) hεJ0) (he.2.2 εJ hεJ0 hεJ) hM.1 hM.2

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le` (the
print's averages (3.15) read as the carrier's tower block-sum averages, a READING of `Q_j(U)`; all
links of the torus; the plaquette bound in the place of (3.35); `L ≥ 3`; the print's (3.132) is
stated for `G`), with the bound `ε_J ℓ⁻³` of the current in the place of (3.36) (T. Bałaban, CMP 99
(1985), 389) and the multiplier the real part of the pairing
(`exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`).

**(3.132) at `G⁻¹(Q) + Δ' - Ξ` in the print's weights at the print's objects, `Ξ` the second jets at
the multiplier from the current**: for `L ≥ 3` and `a > 0` there are `C ≥ 0`, a rate `δ₀ > 0`,
`ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`,
`τ`, `proj`, bound before the volume, the depth, the geometry, the separation and the background,
such that on every geometry, separation and background of the hypotheses of
`exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le` with current at most `ε_J ℓ⁻³`,
`0 ≤ ε_J ≤ ε_J*`, at `Ξ` with the multiplier `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩` (`H_π` the
constrained minimiser of the pulled form at the print's objects, `m_c = L^{j(c)}`), the blocks of
`diag(m) (Qb T⁻¹ Qbᴴ)⁻¹ diag(m)`, `T = G⁻¹(Qb) + (Δ' - Ξ)`, between the bonds `c₁`, `c₂` are at most
`C L^{|1 - d/2|} m_{c₁}^{-2} m_{c₂}^{-d} e^{-δ₀ D(a_{c₁}, a_{c₂})}`. The premise `B_φ ≤ B_*` of
`exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le` is discharged:
`B_φ = (C₀ + C₁ ε_J) ε_J ≤ B_*` for `ε_J ≤ ε_J*` (`exists_pos_forall_add_mul_mul_le`). -/
theorem exists_blockNorm_scale_inv_lineCovariance_sub_le_of_current
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                  else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                    (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
                (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                  else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                    (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun Bs h' ↦ h'.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs HX ↦ ?_
  refine (exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C₀ h'' ↦ h''.elim fun C₁ h'' ↦
    h''.elim fun εs' h'' ↦ h''.elim fun εJs' h'' ↦ h''.elim fun ϱs' h'' ↦
    h''.elim fun νs' HM ↦ ?_
  refine (exists_pos_forall_add_mul_mul_le HM.1 HM.2.1 HM.2.2.2.1 HX.1).elim fun e he ↦ ?_
  refine ⟨C, δ₀, h.1, h.2.1, min εs εs', e, max ϱs ϱs', max νs νs',
    lt_min HX.2.1 HM.2.2.1, he.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ φm hφm ↦ ?_⟩
  have hM := HM.2.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans he.2.1) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm
  exact HX.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep
    W ε hε0 (hεs.trans (min_le_left _ _)) hW Qb hQb φm ((C₀ + C₁ * εJ) * εJ)
    (mul_nonneg (add_nonneg HM.1 (mul_nonneg HM.2.1 hεJ0)) hεJ0) (he.2.2 εJ hεJ0 hεJ) hM.1 hM.2

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le` (the
print's averages (3.15) read as the carrier's tower block-sum averages, a READING of `Q_j(U)`; all
links of the torus; the plaquette bound in the place of (3.35); `L ≥ 3`; the print's (3.133) is
stated for `H` at `G`), with the bound `ε_J ℓ⁻³` of the current in the place of (3.36) (T. Bałaban,
CMP 99 (1985), 389) and the multiplier the real part of the pairing
(`exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`).

**The first bound of (3.133) at `G⁻¹(Q) + Δ' - Ξ` in the block Schur algebra at the print's objects,
`Ξ` the second jets at the multiplier from the current**: for `L ≥ 3` and `a > 0` there are a rate
`σ' > 0`, `C ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour
algebra with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the separation and
the background, such that on every geometry, separation and background of the hypotheses of
`exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le` with current at most
`ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, at `Ξ` with the multiplier `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩`
(`H_π` the constrained minimiser of the pulled form at the print's objects, `m_c = L^{j(c)}`),
`Ĉ = W₁^{1/2} Qb T⁻¹ Qb* W₁^{1/2}`, `T = G⁻¹(Qb) + (Δ' - Ξ)`, is invertible and the constrained
minimiser `H = T⁻¹ Qb* (Qb T⁻¹ Qb*)⁻¹` has `𝒩_{σ'}(S⁻¹ H W₁^{-1/2}) ≤ C`. The premise `B_φ ≤ B_*` of
`exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le` is discharged:
`B_φ = (C₀ + C₁ ε_J) ε_J ≤ B_*` for `ε_J ≤ ε_J*` (`exists_pos_forall_add_mul_mul_le`). -/
theorem exists_blockSchurNorm_constrainedMinimizer_sub_le_of_current
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ σ' C : ℝ, 0 < σ' ∧ 0 ≤ C ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) ∧
      (blockSchurNorm (expWeight σ' fun u v : (ι → ZMod (towerSize L N K)) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
              if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) u)
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
              if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) v))
        (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
          (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod (towerSize L N K)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod (towerSize L N K)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤ C := by
  refine (exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun σ' h ↦ h.elim fun C h ↦ ?_
  refine h.2.2.elim fun Bs h' ↦ h'.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs HX ↦ ?_
  refine (exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C₀ h'' ↦ h''.elim fun C₁ h'' ↦
    h''.elim fun εs' h'' ↦ h''.elim fun εJs' h'' ↦ h''.elim fun ϱs' h'' ↦
    h''.elim fun νs' HM ↦ ?_
  refine (exists_pos_forall_add_mul_mul_le HM.1 HM.2.1 HM.2.2.2.1 HX.1).elim fun e he ↦ ?_
  refine ⟨σ', C, h.1, h.2.1, min εs εs', e, max ϱs ϱs', max νs νs',
    lt_min HX.2.1 HM.2.2.1, he.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ φm hφm ↦ ?_⟩
  have hM := HM.2.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans he.2.1) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm
  exact HX.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep
    W ε hε0 (hεs.trans (min_le_left _ _)) hW Qb hQb φm ((C₀ + C₁ * εJ) * εJ)
    (mul_nonneg (add_nonneg HM.1 (mul_nonneg HM.2.1 hεJ0)) hεJ0) (he.2.2 εJ hεJ0 hεJ) hM.1 hM.2

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of
`pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness` (the whole torus as every
domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family).

**The hypotheses of `exists_isUnit_and_blockNorm_inv_sub_le_of_current` hold together at the flat
field**: for `L ≥ 3` and `a > 0` there are its first two constants and `ν₀` such that on every tower
torus with `N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are the whole torus, the
flat field and `ε = ε_J = 0`, the hypotheses of that theorem hold at its separation `ϱ_*`, and its
conclusion holds at the multiplier from the current and its `Ξ`.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of that theorem
are on the objects only (the geometry, the separation, the volume, the plaquettes, the current): its
constants are existential and the numeric regime, `B_φ ≤ B_*` included, is compiled in its proof.
NOT (ii) and NOT (iii): at the flat field the current vanishes, so the multiplier and `Ξ` vanish; no
bound of the current of a curved field by its plaquettes is in this branch, so no curved background
with a small current is available here. -/
theorem isUnit_and_blockNorm_inv_sub_le_of_current_flat_witness [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧
    ∃ ν₀ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      IsUnit (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_isUnit_and_blockNorm_inv_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim
    fun K₀ h ↦ h.elim fun t h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  refine ⟨K₀, t, h.1, h.2.1, νs,
    fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
          1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  exact H.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.1.le hW0 0 le_rfl
    H.2.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of
`pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness` (the whole torus as every
domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family).

**The hypotheses of `exists_pointwise_inv_sub_le_of_current` hold together at the flat field**: for
`L ≥ 3` and `a > 0` there are its first two constants and `ν₀` such that on every tower torus with
`N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are the whole torus, the flat field
and `ε = ε_J = 0`, the hypotheses of that theorem hold at its separation `ϱ_*`, and its conclusion
holds at the multiplier from the current and its `Ξ`.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of that theorem
are on the objects only (the geometry, the separation, the volume, the plaquettes, the current): its
constants are existential and the numeric regime, `B_φ ≤ B_*` included, is compiled in its proof.
NOT (ii) and NOT (iii): at the flat field the current vanishes, so the multiplier and `Ξ` vanish; no
bound of the current of a curved field by its plaquettes is in this branch, so no curved background
with a small current is available here. -/
theorem pointwise_inv_sub_le_of_current_flat_witness [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
    ∃ ν₀ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_pointwise_inv_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim
    fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  refine ⟨C, δ₀, h.1, h.2.1, νs,
    fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
          1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  exact H.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.1.le hW0 0 le_rfl
    H.2.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of
`pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness` (the whole torus as every
domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family).

**The hypotheses of `exists_blockNorm_inv_lineCovariance_sub_le_of_current` hold together at the
flat field**: for `L ≥ 3` and `a > 0` there are its first two constants and `ν₀` such that on every
tower torus with `N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are the whole
torus, the flat field and `ε = ε_J = 0`, the hypotheses of that theorem hold at its separation
`ϱ_*`, and its conclusion holds at the multiplier from the current and its `Ξ`.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of that theorem
are on the objects only (the geometry, the separation, the volume, the plaquettes, the current): its
constants are existential and the numeric regime, `B_φ ≤ B_*` included, is compiled in its proof.
NOT (ii) and NOT (iii): at the flat field the current vanishes, so the multiplier and `Ξ` vanish; no
bound of the current of a curved field by its plaquettes is in this branch, so no curved background
with a small current is available here. -/
theorem blockNorm_inv_lineCovariance_sub_le_of_current_flat_witness [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
    ∃ ν₀ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
          C * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
              (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_blockNorm_inv_lineCovariance_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim
    fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  refine ⟨C, δ₀, h.1, h.2.1, νs,
    fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
          1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  exact H.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.1.le hW0 0 le_rfl
    H.2.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of
`pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness` (the whole torus as every
domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family).

**The hypotheses of `exists_blockNorm_scale_inv_lineCovariance_sub_le_of_current` hold together at
the flat field**: for `L ≥ 3` and `a > 0` there are its first two constants and `ν₀` such that on
every tower torus with `N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are the whole
torus, the flat field and `ε = ε_J = 0`, the hypotheses of that theorem hold at its separation
`ϱ_*`, and its conclusion holds at the multiplier from the current and its `Ξ`.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of that theorem
are on the objects only (the geometry, the separation, the volume, the plaquettes, the current): its
constants are existential and the numeric regime, `B_φ ≤ B_*` included, is compiled in its proof.
NOT (ii) and NOT (iii): at the flat field the current vanishes, so the multiplier and `Ξ` vanish; no
bound of the current of a curved field by its plaquettes is in this branch, so no curved background
with a small current is available here. -/
theorem blockNorm_scale_inv_lineCovariance_sub_le_of_current_flat_witness
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
    ∃ ν₀ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                  else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                    (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
                (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                  else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                    (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_blockNorm_scale_inv_lineCovariance_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim
    fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  refine ⟨C, δ₀, h.1, h.2.1, νs,
    fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
          1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  exact H.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.1.le hW0 0 le_rfl
    H.2.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of
`pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness` (the whole torus as every
domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family).

**The hypotheses of `exists_blockSchurNorm_constrainedMinimizer_sub_le_of_current` hold together at
the flat field**: for `L ≥ 3` and `a > 0` there are its first two constants and `ν₀` such that on
every tower torus with `N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are the whole
torus, the flat field and `ε = ε_J = 0`, the hypotheses of that theorem hold at its separation
`ϱ_*`, and its conclusion holds at the multiplier from the current and its `Ξ`.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of that theorem
are on the objects only (the geometry, the separation, the volume, the plaquettes, the current): its
constants are existential and the numeric regime, `B_φ ≤ B_*` included, is compiled in its proof.
NOT (ii) and NOT (iii): at the flat field the current vanishes, so the multiplier and `Ξ` vanish; no
bound of the current of a curved field by its plaquettes is in this branch, so no curved background
with a small current is available here. -/
theorem blockSchurNorm_constrainedMinimizer_sub_le_of_current_flat_witness
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ σ' C : ℝ, 0 < σ' ∧ 0 ≤ C ∧
    ∃ ν₀ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) ∧
      (blockSchurNorm (expWeight σ' fun u v : (ι → ZMod (towerSize L N K)) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
              if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) u)
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
              if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) v))
        (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
          (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod (towerSize L N K)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod (towerSize L N K)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤ C := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_blockSchurNorm_constrainedMinimizer_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim
    fun σ' h ↦ h.elim fun C h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  refine ⟨σ', C, h.1, h.2.1, νs,
    fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
          1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  exact H.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.1.le hW0 0 le_rfl
    H.2.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of
`exists_isUnit_and_blockNorm_inv_sub_le_of_current`
on the background hold together at a curved background, and its conclusion holds there**, with
the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a
lower bound. -/
theorem isUnit_and_blockNorm_inv_sub_le_of_current_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
        κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ ((τᵣ ((b q.2 : 𝕄) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι 𝕄 L (N + 1) 1 ↦
          fderiv ℝ (fun Y : FineField ι 𝕄 L (N + 1) 1 ↦ towerNewCoord contourFamily W
            (1 - (c.1.1.1 : ℕ)) Y ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      IsUnit (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c
              z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L (N + 1) 1), layerCorner L 1 Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
            layerCorner L 1 Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
            layerCorner L 1 Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
              (((layerScale L 1 Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
              (((layerScale L 1 Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y z)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_isUnit_and_blockNorm_inv_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun K₀ h ↦ h.elim fun t h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦
    h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.1 H.2.1) proj
  exact ⟨K₀, t, h.1, h.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of
`exists_pointwise_inv_sub_le_of_current`
on the background hold together at a curved background, and its conclusion holds there**, with
the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a
lower bound. -/
theorem pointwise_inv_sub_le_of_current_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
        κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ ((τᵣ ((b q.2 : 𝕄) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι 𝕄 L (N + 1) 1 ↦
          fderiv ℝ (fun Y : FineField ι 𝕄 L (N + 1) 1 ↦ towerNewCoord contourFamily W
            (1 - (c.1.1.1 : ℕ)) Y ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c
              z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L (N + 1) 1)), layerCorner L 1 Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L 1 Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L 1 Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω (layerCorner L 1 Ω
                x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L 1 Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_pointwise_inv_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦
    h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.1 H.2.1) proj
  exact ⟨C, δ₀, h.1, h.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of
`exists_blockNorm_inv_lineCovariance_sub_le_of_current`
on the background hold together at a curved background, and its conclusion holds there**, with
the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a
lower bound. -/
theorem blockNorm_inv_lineCovariance_sub_le_of_current_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
        κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ ((τᵣ ((b q.2 : 𝕄) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι 𝕄 L (N + 1) 1 ↦
          fderiv ℝ (fun Y : FineField ι 𝕄 L (N + 1) 1 ↦ towerNewCoord contourFamily W
            (1 - (c.1.1.1 : ℕ)) Y ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _) *
              (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
                × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
          C * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (if layer 1 Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))
              (if layer 1 Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_blockNorm_inv_lineCovariance_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦
    h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.1 H.2.1) proj
  exact ⟨C, δ₀, h.1, h.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of
`exists_blockNorm_scale_inv_lineCovariance_sub_le_of_current`
on the background hold together at a curved background, and its conclusion holds there**, with
the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a
lower bound. -/
theorem blockNorm_scale_inv_lineCovariance_sub_le_of_current_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
        κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ ((τᵣ ((b q.2 : 𝕄) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι 𝕄 L (N + 1) 1 ↦
          fderiv ℝ (fun Y : FineField ι 𝕄 L (N + 1) 1 ↦ towerNewCoord contourFamily W
            (1 - (c.1.1.1 : ℕ)) Y ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _) *
              (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ →
                    _))ᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
                × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
                (if layer 1 Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                  else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                    (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))
                (if layer 1 Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                  else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                    (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_blockNorm_scale_inv_lineCovariance_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun C h ↦ h.elim fun δ₀ h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦
    h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.1 H.2.1) proj
  exact ⟨C, δ₀, h.1, h.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of
`exists_blockSchurNorm_constrainedMinimizer_sub_le_of_current`
on the background hold together at a curved background, and its conclusion holds there**, with
the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a
lower bound. -/
theorem blockSchurNorm_constrainedMinimizer_sub_le_of_current_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ σ' C : ℝ, 0 < σ' ∧ 0 ≤ C ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
        κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ ((τᵣ ((b q.2 : 𝕄) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι 𝕄 L (N + 1) 1 ↦
          fderiv ℝ (fun Y : FineField ι 𝕄 L (N + 1) 1 ↦ towerNewCoord contourFamily W
            (1 - (c.1.1.1 : ℕ)) Y ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1
          Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _) *
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) ∧
      (blockSchurNorm (expWeight σ' fun u v : (ι → ZMod (towerSize L (N + 1) 1)) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ↦
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L
                1 Ω ↦
              if layer 1 Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))) u)
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L
                1 Ω ↦
              if layer 1 Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))) v))
        (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
          (Sum.inl (layerCorner L 1 Ω i.1.1.1) : (ι → ZMod (towerSize L (N + 1) 1)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod (towerSize L (N + 1) 1)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω))
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
            ((layerScale L 1 Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤ C := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_blockSchurNorm_constrainedMinimizer_sub_le_of_current b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun σ' h ↦ h.elim fun C h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦
    h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.1 H.2.1) proj
  exact ⟨σ', C, h.1, h.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.star_mulVec_single_pow_dotProduct_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.star_mulVec_single_pow_dotProduct_eq

/-- info:
'LatticeGauge.Multiscale.pow_sub_one_mul_mul_inv_pow_mul_zpow_sub_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pow_sub_one_mul_mul_inv_pow_mul_zpow_sub_three

/-- info:
'LatticeGauge.Multiscale.exists_pos_forall_add_mul_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_forall_add_mul_mul_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_star_pullbackGauge_constrainedMinimizer_mulVec_current_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_star_pullbackGauge_constrainedMinimizer_mulVec_current_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_sub_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_sub_le_of_current

/-- info:
'LatticeGauge.Multiscale.exists_pointwise_inv_sub_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pointwise_inv_sub_le_of_current

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_sub_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_sub_le_of_current

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_scale_inv_lineCovariance_sub_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockNorm_scale_inv_lineCovariance_sub_le_of_current

/-- info:
'LatticeGauge.Multiscale.exists_blockSchurNorm_constrainedMinimizer_sub_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockSchurNorm_constrainedMinimizer_sub_le_of_current

/-- info:
'LatticeGauge.Multiscale.isUnit_and_blockNorm_inv_sub_le_of_current_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_and_blockNorm_inv_sub_le_of_current_flat_witness

/-- info:
'LatticeGauge.Multiscale.pointwise_inv_sub_le_of_current_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pointwise_inv_sub_le_of_current_flat_witness

/-- info:
'LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_sub_le_of_current_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_sub_le_of_current_flat_witness

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_inv_lineCovariance_sub_le_of_current_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_scale_inv_lineCovariance_sub_le_of_current_flat_witness

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_constrainedMinimizer_sub_le_of_current_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_constrainedMinimizer_sub_le_of_current_flat_witness

/-- info:
'LatticeGauge.Multiscale.isUnit_and_blockNorm_inv_sub_le_of_current_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isUnit_and_blockNorm_inv_sub_le_of_current_curved_witness

/-- info:
'LatticeGauge.Multiscale.pointwise_inv_sub_le_of_current_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pointwise_inv_sub_le_of_current_curved_witness

/-- info:
'LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_sub_le_of_current_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_sub_le_of_current_curved_witness

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_inv_lineCovariance_sub_le_of_current_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_scale_inv_lineCovariance_sub_le_of_current_curved_witness

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_constrainedMinimizer_sub_le_of_current_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_constrainedMinimizer_sub_le_of_current_curved_witness
