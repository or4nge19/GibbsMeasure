/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRate
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalCurlBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleBlockGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleScalarProjection
public import GibbsMeasure.Mathlib.Algebra.Order.Field.PowRatio

/-!
# The curl-form terms (88) lines 3–4 and (89) through the linearising map: CMP 102b P4c

T. Bałaban, CMP 102 (1985) 277, (87)–(89) (D.md:89–105): the third and fourth terms of (88),
`𝔇*(A′)(L^{j(·)}η)⁻¹(QGQ*)⁻¹QA′ − 𝔇*(A′)(L^{j(·)}η)⁻¹aQA′`, are by (87) the derivative through
the linearising map `D` of the second term `⟨A′, Δ H D(A′)⟩` of `V(A′)`, i.e. `𝔇*(A′) (Δ H)ᵀ A′`,
and the print estimates them by `O(1) ε₃² (L^j η)^{-3}` on `Ω_j` ("(3.132) from [5], (55), (73)",
D.md:97); (89) is `𝔇*(A′) (Δ H)ᵀ H D(A′)`, estimated by the same order. At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

**P4c, as certified (review RV107, LABEL 3).** (88) lines 3–4 and (89) through `D` only: the
expressions `Σ A′ · (Δ₁ H D′(A′)(δ_l u))` and `Σ (H D(A′)) · (Δ₁ H D′(A′)(δ_l u))`, `A`-valued and
untraced, at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is
owed. Lines 1–2 of (88) are P4a with (55). Not stated: that these expressions are the derivatives of
`⟨A′, Δ₁ H D(·)⟩` and of `½ ⟨H D(·), Δ₁ H D(·)⟩` (the chain rule; for (89) also the symmetry of `Δ₁`
and of the trace); the identification of `Δ₁` with the operator of the trace pairing; the Landau
condition on `A′` is not assumed. (89) has `‖A′‖³`, which implies the print's `ε₃²` on the ball.
ALTERNATIVE PROOF without (3.132); in this statement the guard `2 (R + 1) ≤ L N` already forces
`N ≥ 4 d + 7`, so no torus is gained here over the (3.132) route (it is gained in P4a, which has no
guard). READING of the scan (journal p. 291, `original.pdf` p. 15): the power after (89) is `ε₃³`,
so `‖A′‖³` is the power of that reading; the local extract has `ε₃²` there. READING. The lane of
round 19 reports no sign between the two terms of (89) on the scan (journal p. 291); review RV122
could not open the scan; the extract D.md:103 shows none either. Used: their difference, the sign
forced by (87). Both readings are confirmed by review RV111 (D).

ALTERNATIVE PROOF (no (3.132)): both curls
on `H` — the pairing `Σ_{l′} X(l′) (Δ₁ H w)(l′)` is `Σ_p Ỹ_p w_p` with
`Ỹ_p = m_p^d Σ_{l′} (Δ₁ H)(l′, p) X(l′)` (the transpose of the composite `Δ₁ H`), and the
`∂*∂` entry of (161) gives `|(Δ₁ H)(l′, p)| ≤ B₁ ℓ(l′)⁻² m_p^{-d-1} e^{-δ₁ D}`; a field
`|X(l′)| ≤ M ℓ(l′)⁻¹` gives `|Ỹ_p| ≤ B M m_p^{d-4}` by the fine-site sum
`Σ_{l′} ℓ(l′)⁻³ e^{-a D} ≤ C m^{d-3}`, and (73) at any positive rate closes the coarse sum
`Σ_p m_p^{d-4} e^{-δ D(p₋, l̄)} ≤ C ℓ(l)^{d-4}`: `ℓ(l)^{1-d} ℓ(l)^{d-4} = ℓ(l)^{-3}`.

* `Multiscale.sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le`: the fine-site sum;
* `Multiscale.exists_norm_curlForm_flatVariationalH_col_le`: the entry kernel of `Δ₁ H` (the
  `∂*∂` clause of (161) at the unit datum, the input of P4a);
* `sum_pow_mul_inv_pow_mul_exp_neg_layerDist_retainedAnchor_le`: the coarse sum over the rows;
* `norm_sum_mul_matrix_towerFlatVariationalH_le`: the pairing for any one-colour kernel `Δ` with
  the `(-2)` bound of its composite with `H`, any field `X` of size `(-1)` and any row vector `w`
  decaying from a site;
* `exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le`: the pairing at
  `w = D′(A′) (δ_l u)` — `≤ B M ‖A′‖ ℓ(l)^{-3} ‖u‖`;
* `exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le` (**P4c**): (88) lines 3–4
  (`X = A′`, `≤ B ‖A′‖² ℓ(l)^{-3} ‖u‖`) and (89) (`X = H D(A′)`, `≤ B ‖A′‖³ ℓ(l)^{-3} ‖u‖`), with
  witnesses `…_univ` and `…_two_levels`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section FineSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The fine-site sum with the weight `ℓ⁻³`** (CMP 96 Lemma 2.1, (2.61), with the scale ratio):
for nested separated domains with `ϱ > 1`, `ν > 0`, `ν + (d + 3) θ ≤ a` (`θ = log L / (ϱ - 1)`)
and the counting condition at `ν`, `Σ_x ℓ(x)⁻³ e^{-a D(x̄, y)} ≤ L^{d+3} ℓ(y)^d ℓ(y)⁻³ C(d, L, ν)`
for every site `y`, uniformly in the volume, the depth and the domains: the sum over the sites is
the sum over the block corners with the weight `ℓ(c)^{d-3}`
(`sum_div_layerScale_pow_eq_sum_corners`) and `ℓ(c)` is within `L e^{θ D}` of `ℓ(y)` both ways
(`layerScale_le_mul_exp_layerDist`). -/
theorem sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a ν : ℝ} (hν : 0 < ν)
    (hνa : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ a)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) (y : ι → ZMod n) :
    ∑ x, (layerScale L k Ω x ^ 3)⁻¹ * Real.exp (-(a * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x) y)) ≤
      (L : ℝ) ^ (Fintype.card ι + 3) * (layerScale L k Ω y ^ Fintype.card ι *
        (layerScale L k Ω y ^ 3)⁻¹) * layerSumConst (Fintype.card ι) L ν := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have hy := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  obtain ⟨F, hF⟩ : ∃ F : (ι → ZMod n) → ℝ, ∀ c, F c =
      layerScale L k Ω c ^ Fintype.card ι * (layerScale L k Ω c ^ 3)⁻¹ *
        Real.exp (-(a * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω c y)) :=
    ⟨_, fun _ ↦ rfl⟩
  have key : ∑ x, (layerScale L k Ω x ^ 3)⁻¹ * Real.exp (-(a * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x) y)) =
      ∑ x, F (layerCorner L k Ω x) / layerScale L k Ω x ^ Fintype.card ι := by
    refine sum_congr rfl fun x _ ↦ ?_
    have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
    have hxd : layerScale L k Ω x ^ Fintype.card ι ≠ 0 := (pow_pos hx _).ne'
    rw [hF, layerScale_layerCorner hgeom, eq_div_iff hxd]
    ring
  rw [key, sum_div_layerScale_pow_eq_sum_corners hgeom F]
  have hterm : ∀ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c), F c ≤
      (L : ℝ) ^ (Fintype.card ι + 3) * (layerScale L k Ω y ^ Fintype.card ι *
        (layerScale L k Ω y ^ 3)⁻¹) * Real.exp (-(ν * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c)) := by
    intro c _
    have hc := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c
    rw [hF, layerDist_comm hL0.le c y]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c := ⟨_, rfl⟩
    rw [← hD]
    have hD0 : 0 ≤ D := by rw [hD]; exact layerDist_nonneg hL0.le _ _
    have r1 : layerScale L k Ω c ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) *
        layerScale L k Ω y := by
      have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep y c
      rw [← hD] at h
      calc layerScale L k Ω c ≤ L * layerScale L k Ω y * Real.exp (Real.log L / (ϱ - 1) * D) := h
        _ = _ := by ring
    have r2 : layerScale L k Ω y ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) *
        layerScale L k Ω c := by
      have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep c y
      rw [layerDist_comm hL0.le c y, ← hD] at h
      calc layerScale L k Ω y ≤ L * layerScale L k Ω c * Real.exp (Real.log L / (ϱ - 1) * D) := h
        _ = _ := by ring
    have hrat := pow_mul_inv_pow_le_of_le_mul_of_le_mul hc hy r1 r2 (Fintype.card ι) 3
    have hexp : (L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (Fintype.card ι + 3) *
        Real.exp (-(a * D)) ≤ (L : ℝ) ^ (Fintype.card ι + 3) * Real.exp (-(ν * D)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      gcongr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hνa hD0]
    have hE := Real.exp_pos (-(a * D))
    calc layerScale L k Ω c ^ Fintype.card ι * (layerScale L k Ω c ^ 3)⁻¹ * Real.exp (-(a * D))
        ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (Fintype.card ι + 3) *
            (layerScale L k Ω y ^ Fintype.card ι * (layerScale L k Ω y ^ 3)⁻¹) *
              Real.exp (-(a * D)) := mul_le_mul_of_nonneg_right hrat hE.le
      _ = ((L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (Fintype.card ι + 3) *
            Real.exp (-(a * D))) *
            (layerScale L k Ω y ^ Fintype.card ι * (layerScale L k Ω y ^ 3)⁻¹) := by ring
      _ ≤ ((L : ℝ) ^ (Fintype.card ι + 3) * Real.exp (-(ν * D))) *
            (layerScale L k Ω y ^ Fintype.card ι * (layerScale L k Ω y ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = _ := by ring
  calc ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c), F c
      ≤ ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
          (L : ℝ) ^ (Fintype.card ι + 3) * (layerScale L k Ω y ^ Fintype.card ι *
            (layerScale L k Ω y ^ 3)⁻¹) * Real.exp (-(ν * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c)) :=
        sum_le_sum hterm
    _ = (L : ℝ) ^ (Fintype.card ι + 3) * (layerScale L k Ω y ^ Fintype.card ι *
            (layerScale L k Ω y ^ 3)⁻¹) * ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
            Real.exp (-(ν * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c)) := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hν le_rfl hcond y) (by positivity)

end FineSum

section CurlKernel

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

variable (ι) in
/-- **The entry kernel of `Δ₁ H`** (the `∂*∂` clause of CMP 102b (161), F.md:123, at `U = 1`, the
input of P4a, read entrywise): there are `B₀ ≥ 0`, `δ₀ > 0`, `ϱ₀`, depending on `d` and `L ≥ 2`
only, such that on every torus, for separated domains (`ϱ ≥ ϱ₀`) and every complete axial order,
the columns of `Δ₁ H` (`Δ₁ = ½ Cᴴ C` at one colour, `H = flatVariationalH`) satisfy
`|(Δ₁ H)((x, ν), c)| ≤ B₀ ℓ(x)⁻² m_c^{-d} e^{-δ₀ D(x̄, c₋)} m_c⁻¹`, `m_c = L^{j(c)}`
(`exists_norm_euclideanField_le_sum_of_isMinimizer` at the unit datum `δ_c`, whose column is the
minimiser, as in `exists_sum_mul_norm_curlForm_flatVariationalH_mulVec_le`). At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem exists_norm_curlForm_flatVariationalH_col_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (x : ι → ZMod n) (ν : ι) (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
            fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
  obtain ⟨B₀, δ₀, ϱ₀, hB₀, hδ₀, H⟩ := exists_norm_euclideanField_le_sum_of_isMinimizer ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  refine ⟨B₀, δ₀, max ϱ₀ ϱP, hB₀, hδ₀, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep x ν c ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱP : ϱP ≤ ϱ := (le_max_right _ _).trans hϱ
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hKQ₀ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)
  have hT := HP ϱ hϱP n k Ω o hgeom ho ho' hsep Unit
  have hls := fun B ↦ isLeast_constrainedMinimizer_multiscaleOneFormOperator_one hgeom ho ho'
    zero_le_one hγ₀ hQ₀ hKQ₀ (fun _ ↦ Iff.rfl) hT B
  have hcol (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
      flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1 =
        fun b ↦ flatVariationalH Unit o L k Ω b (c, ()) := by
    rw [mulVec_single_one]
    rfl
  have hmin := hls (Pi.single (c, ()) 1)
  have hH := (H ϱ hϱ₀ n k Ω o hgeom ho ho' hsep Unit (Pi.single (c, ()) 1)
    (flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1)
    hmin.1.1 hmin.1.2 (fun A' hA' hRA' ↦ hmin.2.1.2 ⟨A', ⟨hA', hRA'⟩, rfl⟩) x ν).2.2.1
  simp only [sqrt_sum_norm_single_unit_sq, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true] at hH
  rw [norm_euclideanField_unit, hcol] at hH
  exact hH

end CurlKernel

end LatticeGauge.Multiscale

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

section Tower

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The coarse sum over the rows with the weight `m_p^{r-s}`** (the count (162) of CMP 102b
F.md:129 with the scale ratio both ways): for a domain sequence with `ϱ > 1`, `b > 0`,
`log L / (ϱ - 1) ≤ b / 2`, `b + (r + s) θ ≤ δ` (`θ = log L / (ϱ - 1)`) and the counting condition
at `b`, `Σ_p m_p^r m_p^{-s} e^{-δ D(p₋, x̄)} ≤ L^{r+s} ℓ(x)^r ℓ(x)^{-s} S(b)` over the retained rows
`p` (`m_p = L^{K-j}` the scale of the anchor `p₋`, `S(b)` the constant of
`sum_exp_neg_layerDist_retainedAnchor_le`), uniformly in the volume, the depth and the domains.
P4c uses `(r, s) = (d, 4)`, the gradient of `H` uses `(0, 1)`. -/
theorem sum_pow_mul_inv_pow_mul_exp_neg_layerDist_retainedAnchor_le [Nonempty ι]
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ1 : 1 < ϱ) {δ b : ℝ} (hb : 0 < b)
    (hθ : Real.log L / (ϱ - 1) ≤ b / 2) (r s : ℕ)
    (hbδ : b + ((r : ℝ) + s) * (Real.log L / (ϱ - 1)) ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 4 / 2 * (ϱ - 1))
    (x : ι → ZMod (towerSize L N K)) :
    ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ s)⁻¹ *
          Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
            (Multiscale.layerCorner L K Ω x))) ≤
      (L : ℝ) ^ (r + s) * (Multiscale.layerScale L K Ω x ^ r *
        (Multiscale.layerScale L K Ω x ^ s)⁻¹) *
        (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hx := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) x
  have hterm : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ s)⁻¹ *
          Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
            (Multiscale.layerCorner L K Ω x))) ≤
      (L : ℝ) ^ (r + s) * (Multiscale.layerScale L K Ω x ^ r *
        (Multiscale.layerScale L K Ω x ^ s)⁻¹) *
          Real.exp (-(b * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω x)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := by
    intro p
    obtain ⟨y, hy⟩ : ∃ y : ι → ZMod (towerSize L N K), y =
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, rfl⟩
    have hb' := isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2
    have hla := Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1) hb'
    have hsa : Multiscale.layerScale L K Ω y = (L : ℝ) ^ (K - (p.1 : ℕ)) := by
      rw [hy, Multiscale.layerScale, hla.1]
    rw [← hy, Multiscale.layerDist_comm hL0.le (Multiscale.layerCorner L K Ω x) y]
    have hm : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω y
        (Multiscale.layerCorner L K Ω x) := ⟨_, rfl⟩
    rw [← hD]
    have hD0 : 0 ≤ D := by rw [hD]; exact Multiscale.layerDist_nonneg hL0.le _ _
    have r1 : (L : ℝ) ^ (K - (p.1 : ℕ)) ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) *
        Multiscale.layerScale L K Ω x := by
      have h := Multiscale.layerScale_le_mul_exp_layerDist hgeom.one_le hϱ1 hgeom.nested hsep
        (Multiscale.layerCorner L K Ω x) y
      rw [Multiscale.layerScale_layerCorner hgeom, hsa,
        Multiscale.layerDist_comm hL0.le (Multiscale.layerCorner L K Ω x) y, ← hD] at h
      calc (L : ℝ) ^ (K - (p.1 : ℕ)) ≤ L * Multiscale.layerScale L K Ω x *
            Real.exp (Real.log L / (ϱ - 1) * D) := h
        _ = _ := by ring
    have r2 : Multiscale.layerScale L K Ω x ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) *
        (L : ℝ) ^ (K - (p.1 : ℕ)) := by
      have h := Multiscale.layerScale_le_mul_exp_layerDist hgeom.one_le hϱ1 hgeom.nested hsep
        y (Multiscale.layerCorner L K Ω x)
      rw [Multiscale.layerScale_layerCorner hgeom, hsa, ← hD] at h
      calc Multiscale.layerScale L K Ω x ≤ L * (L : ℝ) ^ (K - (p.1 : ℕ)) *
            Real.exp (Real.log L / (ϱ - 1) * D) := h
        _ = _ := by ring
    have hrat := pow_mul_inv_pow_le_of_le_mul_of_le_mul hm hx r1 r2 r s
    have hexp : (L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (r + s) *
        Real.exp (-(δ * D)) ≤ (L : ℝ) ^ (r + s) * Real.exp (-(b * D)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      gcongr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hbδ hD0]
    have hE := Real.exp_pos (-(δ * D))
    calc ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ s)⁻¹ *
          Real.exp (-(δ * D))
        ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (r + s) *
            (Multiscale.layerScale L K Ω x ^ r *
              (Multiscale.layerScale L K Ω x ^ s)⁻¹) * Real.exp (-(δ * D)) :=
          mul_le_mul_of_nonneg_right hrat hE.le
      _ = ((L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (r + s) *
            Real.exp (-(δ * D))) * (Multiscale.layerScale L K Ω x ^ r *
              (Multiscale.layerScale L K Ω x ^ s)⁻¹) := by ring
      _ ≤ ((L : ℝ) ^ (r + s) * Real.exp (-(b * D))) *
            (Multiscale.layerScale L K Ω x ^ r *
              (Multiscale.layerScale L K Ω x ^ s)⁻¹) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = _ := by ring
  refine (sum_le_sum fun p _ ↦ hterm p).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 hb hθ hcond x) (by positivity)

/-- **The pairing of a field of size `(-1)` with `Δ H w`** (CMP 102b (87)–(89), the transpose of
the composite `Δ H`; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): let `Δ` be a one-colour kernel on the fine links whose composite
with the flat `H` has the `(-2)` entry bound `|(Δ H)((x, ν), c)| ≤ B₁ ℓ(x)⁻² m_c^{-d}
e^{-δ₁ D(x̄, c₋)} m_c⁻¹` (`hΔ`; for `Δ = Δ₁` this is
`Multiscale.exists_norm_curlForm_flatVariationalH_col_le`), `X` a fine field with
`‖X(l′)‖ ≤ M ℓ(l′)⁻¹` and `w` a vector of the retained rows decaying from a site `x`,
`‖w_p‖ ≤ W e^{-δ D(p₋, x̄)}`. Then `‖Σ_{l′} X(l′) (Δ H w)(l′)‖ ≤ B₁ M W d L^{d+3} C(ν)
L^{d+4} ℓ(x)^d ℓ(x)^{-4} S(b)` under the rate conditions `ν + (d + 3) θ ≤ δ₁`,
`b + (d + 4) θ ≤ δ` and the counting conditions: `Σ_{l′} X(l′) (Δ H w)(l′) = Σ_p Ỹ_p w_p` with
`Ỹ_p = m_p^d Σ_{l′} (Δ H)(l′, p) X(l′)`, the fine-site sum
(`Multiscale.sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le`) gives
`|Ỹ_p| ≤ B₁ M d L^{d+3} C(ν) m_p^{d-4}` and the coarse sum
(`sum_pow_mul_inv_pow_mul_exp_neg_layerDist_retainedAnchor_le`) closes. -/
theorem norm_sum_mul_matrix_towerFlatVariationalH_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ1 : 1 < ϱ) (o : List ι)
    (Δ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
      (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) {B₁ δ₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hΔ : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
      (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
      ‖(Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
          ((x, ν), ())‖ ≤
        B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω x)
            (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {ν b δ : ℝ} (hν : 0 < ν)
    (hνδ₁ : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₁)
    (hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (hb : 0 < b) (hθb : Real.log L / (ϱ - 1) ≤ b / 2)
    (hbδ : b + ((Fintype.card ι : ℝ) + 4) * (Real.log L / (ϱ - 1)) ≤ δ)
    (hcondb : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 4 / 2 * (ϱ - 1))
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ l', ‖X l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site)⁻¹)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (x : ι → ZMod (towerSize L N K))
    {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ j c, ‖w j c‖ ≤ W * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K))
      (L : ℝ) K Ω
      (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
        towerCorner L N K j c.1.site
      else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
        (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
      (Multiscale.layerCorner L K Ω x)))) :
    ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, X l' *
        ∑ b' : ((ι → ZMod (towerSize L N K)) × ι) × Unit, Δ ((l'.site, l'.dir), ()) b' •
          ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b'.1.1, b'.1.2⟩‖ ≤
      B₁ * M * W * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
        Multiscale.layerSumConst (Fintype.card ι) L ν)) * ((L : ℝ) ^ (Fintype.card ι + 4) *
        (Multiscale.layerScale L K Ω x ^ Fintype.card ι *
          (Multiscale.layerScale L K Ω x ^ 4)⁻¹) *
        (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))))) := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  -- the anchors, scales and decay factors of the rows
  obtain ⟨y, hy⟩ : ∃ y : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
      ι → ZMod (towerSize L N K), ∀ p, y p =
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ,
      ∀ p, m p = (L : ℝ) ^ (K - (p.1 : ℕ)) := ⟨_, fun _ ↦ rfl⟩
  have hm0 : ∀ p, 0 < m p := fun p ↦ by rw [hm]; exact pow_pos hL0 _
  -- the transpose of the composite `Δ H`
  have hZ : ∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ∑ b' : ((ι → ZMod (towerSize L N K)) × ι) × Unit, Δ ((l'.site, l'.dir), ()) b' •
          ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b'.1.1, b'.1.2⟩ =
        ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) *
            (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())) • w p.1 p.2 := by
    intro l'
    have e1 : ∀ b' : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b'.1.1, b'.1.2⟩ =
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            (((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
              Multiscale.flatVariationalH Unit o L K Ω ⟨b', Or.inl (mem_univ _)⟩
                (retainedLevelBond hΩ p.1 p.2, ())) • w p.1 p.2 := fun b' ↦
      (towerFlatVariationalH_apply hΩ o w ⟨b'.1.1, b'.1.2⟩).trans (Fintype.sum_sigma
        (fun p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦
          (((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
            Multiscale.flatVariationalH Unit o L K Ω ⟨b', Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ p.1 p.2, ())) • w p.1 p.2)).symm
    simp only [e1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ by ring
  -- the entries of the transpose
  have hcoef : ∀ (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ‖(((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) *
          (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
            (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())‖ ≤
        B₁ * ((Multiscale.layerScale L K Ω l'.site ^ 2)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site) (y p))) * (m p)⁻¹) := by
    intro l' p
    have hk := hΔ l'.site l'.dir (retainedLevelBond hΩ p.1 p.2)
    change _ ≤ B₁ * (Multiscale.layerScale L K Ω l'.site ^ 2)⁻¹ *
        (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω l'.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ at hk
    rw [← hy p, ← hm p] at hk
    have hmd : m p ^ Fintype.card ι ≠ 0 := (pow_pos (hm0 p) _).ne'
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast, ← hm p]
    calc m p ^ Fintype.card ι * ‖(Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω
          ⟨b, Or.inl (mem_univ _)⟩ (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())‖
        ≤ m p ^ Fintype.card ι * (B₁ * (Multiscale.layerScale L K Ω l'.site ^ 2)⁻¹ *
          (m p ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site) (y p))) * (m p)⁻¹) :=
          mul_le_mul_of_nonneg_left hk (pow_pos (hm0 p) _).le
      _ = (m p ^ Fintype.card ι * (m p ^ Fintype.card ι)⁻¹) *
          (B₁ * ((Multiscale.layerScale L K Ω l'.site ^ 2)⁻¹ *
            Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω l'.site) (y p))) * (m p)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hmd, one_mul]
  -- the fine-site sum at the anchor of each row
  have hlink : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site) (y p))) ≤
        Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          (m p ^ Fintype.card ι * (m p ^ 3)⁻¹) *
          Multiscale.layerSumConst (Fintype.card ι) L ν) := by
    intro p
    have hb' := isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2
    have hla := Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1) hb'
    have hsa : Multiscale.layerScale L K Ω (y p) = m p := by
      rw [hy p, hm p, Multiscale.layerScale, hla.1]
    have h := Multiscale.sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le hgeom hϱ1 hsep
      hν hνδ₁ hcondν (y p)
    rw [hsa] at h
    rw [Fintype.sum_equiv LatticeLink.equivProd
      (fun l' : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site) (y p))))
      (fun q : (ι → ZMod (towerSize L N K)) × ι ↦
        (Multiscale.layerScale L K Ω q.1 ^ 3)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω q.1) (y p)))) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  -- the coarse sum
  have hcoarse := sum_pow_mul_inv_pow_mul_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 hb hθb
    (Fintype.card ι) 4 (by exact_mod_cast hbδ) hcondb x
  simp only [← hy, ← hm] at hcoarse
  have hw' : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ‖w p.1 p.2‖ ≤
      W * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω (y p)
        (Multiscale.layerCorner L K Ω x))) := fun p ↦ by
    rw [hy p]
    exact hw p.1 p.2
  simp only [hZ]
  calc ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, X l' *
        ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) *
            (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())) • w p.1 p.2‖
      ≤ ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ‖X l'‖ * (‖(((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) *
            (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ p.1 p.2, ())) ((l'.site, l'.dir), ())‖ * ‖w p.1 p.2‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun l' _ ↦ ?_)
        refine (norm_mul_le _ _).trans ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_))
          (norm_nonneg _)
        rw [norm_smul]
    _ ≤ ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          (M * (Multiscale.layerScale L K Ω l'.site)⁻¹) *
            ((B₁ * ((Multiscale.layerScale L K Ω l'.site ^ 2)⁻¹ *
              Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω l'.site) (y p))) * (m p)⁻¹)) *
            (W * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω (y p)
              (Multiscale.layerCorner L K Ω x))))) := by
        refine sum_le_sum fun l' _ ↦ sum_le_sum fun p _ ↦ ?_
        have hm' := hm0 p
        have hℓ' := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
          l'.site
        exact mul_le_mul (hX l') (mul_le_mul (hcoef l' p) (hw' p) (norm_nonneg _)
          (by positivity)) (by positivity) (by positivity)
    _ = B₁ * M * W * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((m p)⁻¹ * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (y p) (Multiscale.layerCorner L K Ω x)))) *
          ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
              Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω l'.site) (y p))) := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun l' _ ↦ ?_
        ring
    _ ≤ B₁ * M * W * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((m p)⁻¹ * Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (y p) (Multiscale.layerCorner L K Ω x)))) *
          (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
            (m p ^ Fintype.card ι * (m p ^ 3)⁻¹) *
            Multiscale.layerSumConst (Fintype.card ι) L ν)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (hlink p) ?_) (by positivity)
        have hm' := hm0 p
        positivity
    _ = B₁ * M * W * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          Multiscale.layerSumConst (Fintype.card ι) L ν)) *
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            m p ^ Fintype.card ι * (m p ^ 4)⁻¹ *
              Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (y p) (Multiscale.layerCorner L K Ω x))) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        ring
    _ ≤ _ := by
        have hS := Multiscale.layerSumConst_pos (Fintype.card ι) L
          (Nat.pos_of_ne_zero (NeZero.ne L)) hν
        exact mul_le_mul_of_nonneg_left hcoarse (by positivity)

/-- **The pairing of a field of size `(-1)` with `Δ₁ H D′(A′)(δ_l u)`** (CMP 102b (87)–(89) with
(73), at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed): there are `a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that for
every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every
complete axial order, every `A′` of the layered ball of radius `a`, every fine field `X` with
`‖X(l′)‖ ≤ M ℓ(l′)⁻¹`, every fine link `l` and value `u`,
`‖Σ_{l′} X(l′) (Δ₁ H D′(A′)(δ_l u))(l′)‖ ≤ B M ‖A′‖ ℓ(l)^{-3} ‖u‖` — the derivative at `A′`, in
the direction `δ_l u`, of `B′ ↦ Σ_{l′} X(l′) (Δ₁ H D(B′))(l′)` (`Δ₁ = ½ Cᴴ C`, `H` the flat `H`,
`D` the linearising map of (0.4)). Inputs: (73) at any positive rate
(`exists_norm_fderiv_towerFlatLinearizingMap_single_le`), the entry kernel of `Δ₁ H`
(`Multiscale.exists_norm_curlForm_flatVariationalH_col_le`) and
`norm_sum_mul_matrix_towerFlatVariationalH_le`; `B = B₁ K₄ d L^{d+3} C(δ₁/2) L^{d+4} S(δ/2)`. -/
theorem exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (M : ℝ), 0 ≤ M →
        (∀ l', ‖X l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            X l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * M * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, K₄, hK₄, δ, hδ, ϱb, Hb⟩ :=
    exists_norm_fderiv_towerFlatLinearizingMap_single_le (ι := ι) (A := A) hL
  obtain ⟨B₁, δ₁, ϱ₁, hB₁, hδ₁, H1⟩ :=
    Multiscale.exists_norm_curlForm_flatVariationalH_col_le ι hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hCν := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₁ / 2) (by linarith)
  have hCb := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ / 2 / 2 / 4) (by linarith)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    have h2 : 0 ≤ 1 + 2 / (δ / 2 / 2) := by
      have : 0 < δ / 2 / 2 := by linarith
      positivity
    positivity
  refine ⟨a, ha, B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
      ((L : ℝ) ^ (Fintype.card ι + 4) * S), by positivity,
    max (max ϱb ϱ₁) (max (max 2 (1 + 2 * (Fintype.card ι + 3) * Real.log L / δ₁))
      (max (1 + 8 * Fintype.card ι * Real.log L / δ₁)
        (1 + 64 * (Fintype.card ι + 4) * Real.log L / δ))),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' X M hM hX l u ↦ ?_⟩
  have hϱb : ϱb ≤ ϱ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hϱ
  have hϱ₁ : ϱ₁ ≤ ϱ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hϱ
  have hϱa : 1 + 2 * (Fintype.card ι + 3) * Real.log L / δ₁ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hϱ
  have hϱc : 1 + 8 * Fintype.card ι * Real.log L / δ₁ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱd : 1 + 64 * (Fintype.card ι + 4) * Real.log L / δ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have hϱ1' : 0 < ϱ - 1 := by linarith
  have hνδ₁ : δ₁ / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₁ := by
    have h := le_sub_iff_add_le'.2 hϱa
    rw [div_le_iff₀ hδ₁] at h
    have h' : ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₁ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hϱ1']
      nlinarith
    linarith
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ δ₁ / 2 / 2 * (ϱ - 1) := by
    have h := le_sub_iff_add_le'.2 hϱc
    rw [div_le_iff₀ hδ₁] at h
    nlinarith
  have h64 := le_sub_iff_add_le'.2 hϱd
  rw [div_le_iff₀ hδ] at h64
  have hdl := mul_nonneg hd.le hlog
  have hθb : Real.log L / (ϱ - 1) ≤ δ / 2 / 2 := by
    rw [div_le_iff₀ hϱ1']
    nlinarith
  have hbδ : δ / 2 + ((Fintype.card ι : ℝ) + 4) * (Real.log L / (ϱ - 1)) ≤ δ := by
    have h' : ((Fintype.card ι : ℝ) + 4) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hϱ1']
      nlinarith
    linarith
  have hcondb : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 / 4 / 2 * (ϱ - 1) := by
    nlinarith
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hΔ := H1 ϱ hϱ₁ (towerSize L N K) K Ω o hgeom ho ho' hsep
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hW : 0 ≤ K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
      Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖ := by positivity
  have hw : ∀ j c, ‖fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
      (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      (K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
        Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖) *
      Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site))) := fun j c ↦
    (Hb ϱ hϱb N K Mc Ω hΩ hN o ho ho' A' hA' l u j c).trans (le_of_eq (by ring))
  have key := norm_sum_mul_matrix_towerFlatVariationalH_le hΩ hϱ1 o _ hB₁ hΔ
    (by linarith : (0 : ℝ) < δ₁ / 2) hνδ₁ hcondν (by linarith : (0 : ℝ) < δ / 2) hθb hbδ hcondb
    X hM hX _ l.site hW hw
  refine key.trans (le_of_eq ?_)
  have hℓ' : Multiscale.layerScale L K Ω l.site ≠ 0 := hℓ.ne'
  have e : Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
      Fintype.card ι * (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι *
        (Multiscale.layerScale L K Ω l.site ^ 4)⁻¹) =
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
    have h4 : Multiscale.layerScale L K Ω l.site ^ 4 =
        Multiscale.layerScale L K Ω l.site * Multiscale.layerScale L K Ω l.site ^ 3 := by ring
    calc Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
          Fintype.card ι * (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι *
            (Multiscale.layerScale L K Ω l.site ^ 4)⁻¹)
        = (Multiscale.layerScale L K Ω l.site * (Multiscale.layerScale L K Ω l.site)⁻¹) *
            (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ *
            (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) := by
          rw [h4, mul_inv]
          ring
      _ = (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
          rw [mul_inv_cancel₀ hℓ', div_self (pow_ne_zero _ hℓ'), one_mul, mul_one]
  rw [← e, hS]
  ring

/-- **CMP 102b P4c: (88) lines 3–4 and (89) at the flat background (U₀ = 1), the §F use of
CMP 102b** (D.md:91–105; the regular-background form is owed): there are `a > 0`, `B ≥ 0` and
`ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that for every tower with `2 (R + 1) ≤ L N`,
every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order, every `A′` of the
layered ball of radius `a`, every fine link `l` and value `u`:
* (88), lines 3–4 (`𝔇*(A′)(L^{j(·)}η)⁻¹((QGQ*)⁻¹ − a)QA′ = 𝔇*(A′) (Δ₁ H)ᵀ A′` by (87)): the
  derivative through `D` of the second term `Σ_{l′} A′(l′) (Δ₁ H D(A′))(l′)` of `V`,
  `‖Σ_{l′} A′(l′) (Δ₁ H D′(A′)(δ_l u))(l′)‖ ≤ B ‖A′‖² ℓ(l)^{-3} ‖u‖` — the print's
  `O(1) ε₃² (L^j η)^{-3}` with `ε₃ ↦ ‖A′‖` (the layered norm), `L^j η ↦ ℓ(l)`;
* (89) (`𝔇*(A′) H* Δ_n H D(A′)`): `‖Σ_{l′} (H D(A′))(l′) (Δ₁ H D′(A′)(δ_l u))(l′)‖ ≤ B ‖A′‖³
  ℓ(l)^{-3} ‖u‖` — the power of the READING of the scan (journal p. 291): `ε₃³` after (89) (the
  local extract has `ε₃²`); READING. The lane of round 19 reports no sign between the two terms of
  (89) on the scan (journal p. 291); review RV122 could not open the scan; the extract D.md:103
  shows none either. Used: their difference, the sign forced by (87); by (55),
  `‖H D(A′)‖ ≤ η 2 K ‖A′‖²`.
The products are those of `A` (for matrices the trace of the product is the pairing of
(88)–(89)); the restrictions are `d ≥ 1`, `L ≥ 2`, the guard `2 (R + 1) ≤ L N` and `ϱ ≥ ϱ₀`.

(88) lines 3–4 and (89) through `D` only: the expressions `Σ A′ · (Δ₁ H D′(A′)(δ_l u))` and
`Σ (H D(A′)) · (Δ₁ H D′(A′)(δ_l u))`, `A`-valued and untraced, at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed. Lines 1–2 of (88) are
P4a with (55). Not stated: that these expressions are the derivatives of `⟨A′, Δ₁ H D(·)⟩` and
of `½ ⟨H D(·), Δ₁ H D(·)⟩` (the chain rule; for (89) also the symmetry of `Δ₁` and of the
trace); the identification of `Δ₁` with the operator of the trace pairing; the Landau condition
on `A′` is not assumed. (89) has `‖A′‖³`, which implies the print's `ε₃²` on the ball.
ALTERNATIVE PROOF without (3.132); in this statement the guard `2 (R + 1) ≤ L N` already forces
`N ≥ 4 d + 7`, so no torus is gained here over the (3.132) route (it is gained in P4a, which has
no guard). -/
theorem exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ScaledSup.toFun A' l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A')) l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le (ι := ι) (A := A) hL
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 24 * M / ρc ^ 2 := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  refine ⟨min a (min (ρc / 8) (1 / (4 * Kc * η + 1))),
    lt_min ha (lt_min (by linarith) (by positivity)), B * (1 + η * (2 * Kc)), by positivity,
    max ϱ₀ ϱc, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' l u ↦ ?_⟩
  have hA'a : ‖A'‖ < a := hA'.trans_le (min_le_left _ _)
  have hA'b : A' ∈ Metric.ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))) := by
    rw [← hKc]
    exact mem_ball_zero_iff.2 (hA'.trans_le (min_le_right _ _))
  have hch := (Hc ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1
  obtain ⟨-, hDB⟩ := hch.linearizingMap_spec
  have hDle : ‖towerFlatLinearizingMap A L K N Ω o A'‖ ≤ 2 * Kc * ‖A'‖ ^ 2 := by
    rw [hKc]
    exact (hDB A' hA'b).2.1
  have hHD : ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ ≤
      η * (2 * Kc * ‖A'‖ ^ 2) :=
    ((towerFlatVariationalH A L K N Ω o).le_opNorm _).trans
      (mul_le_mul hch.norm_H_le hDle (norm_nonneg _) hη)
  have hX1 : ∀ l', ‖ScaledSup.toFun A' l'‖ ≤ ‖A'‖ * (Multiscale.layerScale L K Ω l'.site)⁻¹ :=
    fun l' ↦ ((CurlNorm.norm_le_iff (norm_nonneg A')).1 le_rfl).1 l'
  have hX2 : ∀ l', ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
      (towerFlatLinearizingMap A L K N Ω o A')) l'‖ ≤
      ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ *
        (Multiscale.layerScale L K Ω l'.site)⁻¹ :=
    fun l' ↦ ((CurlNorm.norm_le_iff (norm_nonneg _)).1 le_rfl).1 l'
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have h1 := H ϱ hϱ₀ N K Mc Ω hΩ hN o ho ho' A' hA'a _ ‖A'‖ (norm_nonneg _) hX1 l u
  have h2 := H ϱ hϱ₀ N K Mc Ω hΩ hN o ho ho' A' hA'a _ _ (norm_nonneg _) hX2 l u
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hA0 := norm_nonneg A'
  have hu := norm_nonneg u
  have hT : 0 ≤ B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by positivity
  have hT2 : 0 ≤ η * (2 * Kc) := by positivity
  have hP : 0 ≤ B * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by positivity
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · nlinarith [mul_nonneg hT hT2]
  · calc B * ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ *
          ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖
        = ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ *
            (B * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by ring
      _ ≤ (η * (2 * Kc * ‖A'‖ ^ 2)) *
            (B * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
          mul_le_mul_of_nonneg_right hHD hP
      _ ≤ _ := by nlinarith [mul_nonneg hP (pow_nonneg hA0 2), mul_nonneg hP hT2]

/-- **Witness of `exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le`** (P4c): on the
constant domain sequence `Ω_j = (ℤ/n)^ι` (every site of layer `K`; the retained rows are the
coarsest links), at every tower with `2 (R + 1) ≤ L N`, every depth and every complete axial
order. At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. -/
theorem exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le_univ [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∀ (N K : ℕ) [NeZero N],
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N fun _ ↦ univ), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ScaledSup.toFun A' l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N (fun _ ↦ univ) o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N (fun _ ↦ univ) o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K (fun _ ↦ univ) l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ScaledSup.toFun (towerFlatVariationalH A L K N (fun _ ↦ univ) o
              (towerFlatLinearizingMap A L K N (fun _ ↦ univ) o A')) l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N (fun _ ↦ univ) o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N (fun _ ↦ univ) o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 3 * (Multiscale.layerScale L K (fun _ ↦ univ) l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le (ι := ι) (A := A) hL
  exact ⟨a, ha, B, hB, fun N K _ hN o ho ho' ↦ H ϱ₀ le_rfl N K 1
    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
    hN o ho ho'⟩

/-- **P4c at two populated levels** (the witness of
`exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le` that exercises the layering): a
domain sequence of depth `1` with sites of layers `0` and `1` and retained rows of both levels
nonempty, under the guard `2 (R + 1) ≤ L N`, a complete axial order, every `A′` of the ball
(`towerFlatLinearizingMap_spec_hypotheses_two_levels`; its separation is vacuous at depth `1`).
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le_two_levels [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ : ℝ, ∃ N : ℕ, ∃ _ : NeZero N,
      ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
        IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
        (∃ x, Multiscale.layer 1 Ω x = 0) ∧ (∃ x, Multiscale.layer 1 Ω x = 1) ∧
        (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
        ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            ScaledSup.toFun A' l' *
            ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
              (towerFlatLinearizingMap A L 1 N Ω o A')) l' *
            ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 3 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le (ι := ι) (A := A) hL
  obtain ⟨N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_two_levels (ι := ι) (by omega : 1 ≤ L) ϱ₀
  exact ⟨a, ha, B, hB, ϱ₀, N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, o, ho, ho',
    H ϱ₀ le_rfl N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
