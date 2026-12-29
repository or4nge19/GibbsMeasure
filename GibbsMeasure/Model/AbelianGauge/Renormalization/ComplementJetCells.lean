/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementSplit
public import GibbsMeasure.Model.AbelianGauge.ReferenceCellCurvature
public import GibbsMeasure.Model.AbelianGauge.ProbeVariance

/-!
# The fourth jet of the normalized complement at the field of the marks on the cells

QED3.tex 31a47c5, prop:interacting-complement l.19085–19089 with its proof l.19157–19190 and
l.19248–19259, at the marked connections `a(t) = e⁻¹ ∑_c t_c â_c` of
eq:interacting-marked-connections (l.17154–17159): the marks on `Fin 3 → ℕ` restrict to the
finite set of cells, and at the periodized cell sources the curvature premises of the jet
statement are discharged by the norm of the field of the marks (`‖G_z‖² = v_η |z|₂² ≤ 1/4`) and
by the bound of its imaginary part.

* `exists_extend_marks_eq_sum_coe_sort`: the restriction of the marks to a finite set of cells.
* `weightedCoeffNorm_complementJet_le_pow_of_towerGood_cells`: the fourth jet of `L` at the field
  of the marks, the premise left being the bound `2` of the small-field part.

## References

* QED3.tex 31a47c5 l.17154–17159, l.17242–17269, l.19053–19089, l.19157–19207, l.19248–19259.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian Finset MvPolynomial
open scoped ComplexOrder ContDiff

namespace AbelianGauge

/-- **The restriction of the marks to a finite set of cells** (QED3.tex 31a47c5
eq:interacting-marked-connections l.17154–17159, the marks `t_c` of the cells `c`): every mark
`z` on the cells of a finite set `F` with `‖z_c‖ < t_2` is the restriction of a mark `t` on all
of `Fin 3 → ℕ` with `‖t_c‖ < t_2` (its extension by zero), and for every real field `â_c` of the
cells the field `∑_{c ∈ F} t_c â_c` is `∑_{c : F} z_c â_c`. -/
theorem exists_extend_marks_eq_sum_coe_sort {X : Type*} (Fc : Finset (Fin 3 → ℕ)) {t₂ : ℝ}
    (ht₂ : 0 < t₂) (z : Fc → ℂ) (hz : ∀ i, ‖z i‖ < t₂) (â : (Fin 3 → ℕ) → X → ℝ) :
    ∃ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < t₂) ∧
      ∀ l, ∑ u ∈ Fc, t u * (â u l : ℂ) = ∑ u : Fc, z u * (â u l : ℂ) := by
  classical
  refine ⟨fun u ↦ if h : u ∈ Fc then z ⟨u, h⟩ else 0, fun i ↦ ?_, fun l ↦ ?_⟩
  · by_cases h : i ∈ Fc
    · simp only [dite_eq_left h]
      exact hz _
    · simp only [dite_eq_right h, norm_zero]
      exact ht₂
  · rw [← Finset.sum_coe_sort Fc]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [dite_eq_left u.2]

variable {s : Type*} [DecidableEq s] [Fintype s]

variable {L : ℕ} [NeZero L]

/-- REDUCTION, premise first: `hR`, the small-field part at the marks of the finite set `F` of
cells has modulus at most two on `‖t_c‖ < t_2` (l.19191–19204; with the representation of
eq:interacting-small-field-representation it is `norm_integral_cexp_le_two_of_components`).
Weaker than the print, said next: the hypotheses of
`weightedCoeffNorm_complementJet_le_pow_of_towerGood_constants`; the probe data of the marks
statements (`β` smooth, supported in `‖y - z‖ ≤ r_β`, its second partials bounded by `B`,
`0 < η ≤ 1`, the side `L p_c` of the tower torus, the admitted placement on the mesh
`v = η w'`, l.17133–17138); any `𝐃 ≥ 48 B² (2 r_β + 4)³` (the print's
`𝐃 = 48 |β|²_{C²} (D_β^buf + 3)³` of eq:interacting-uniform-probe-constants is one, so
`v_η ≤ 𝐃`, l.17255); any `t_2 > 0` with `N_* t_2² ≤ e²` and `4 N_* 𝐃 t_2² ≤ e²` (the print's
`t_2` of eq:interacting-complement-constants satisfies both); `F` any finite set of cells of
`{0, …, 2L - 1}³` (the print's `𝒞_*`, `N_* = (2L)³`, is one), the jet in the marks of `F`.
**The fourth jet of the normalized complement at the field of the marks** (QED3.tex 31a47c5
prop:interacting-complement l.19087–19089, proof l.19157–19190, l.19248–19259): for the field
`a(t) = e⁻¹ ∑_{c ∈ F} t_c â_c` of the periodized cell sources, the truncation of the Taylor
polynomial of `L` of order `4 N_*` to exponents at most four in every mark has coefficient norm
at radius `r = t_x/4` at most `λ_L^{N_*}`; the premises `‖G_z‖ ≤ 1`, `‖G_z‖² ≤ 𝐃` and
`|d Im a(t)|² ≤ 𝐃` of the jet statement are discharged
(`norm_sq_plaquetteRelabel_coboundary_sum_mul_periodizedSource_le`,
`sum_sq_coboundary_im_sum_mul_periodizedSource_le`). -/
theorem weightedCoeffNorm_complementJet_le_pow_of_towerGood_cells (hL : Odd L) (hL2 : 2 ≤ L)
    (k N : ℕ) [NeZero N] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hside : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p)
    {pc : ℕ} (hpc : towerSize L N k = L * pc) {η e B rβ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (he : 0 < e) (hrβ : 0 ≤ rβ) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {zβ : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - zβ‖ ≤ rβ)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) (w' : ProbeLattice)
    (hadm : ∀ y : ProbeSpace, ‖y - (zβ + latticePoint η w')‖ ≤ rβ + 2 →
      ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8)
    (Fc : Finset (Fin 3 → ℕ)) (hFc : ∀ u ∈ Fc, ∀ μ, u μ < 2 * L) {D r tx t₂ lamL : ℝ}
    (hD : 48 * B ^ 2 * (2 * rβ + 4) ^ 3 ≤ D) (htN : (Fintype.card Fc : ℝ) * t₂ ^ 2 ≤ e ^ 2)
    (htD : 4 * (Fintype.card Fc : ℝ) * D * t₂ ^ 2 ≤ e ^ 2)
    (hR : ∀ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < t₂) →
      ‖(∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in towerGood (Fin 3) L b k N
              (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) k * p), fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l ↦ ∑ u ∈ Fc, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                (referenceCellForm pc η (latticePoint η w') β u)
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))‖ ≤ 2)
    (hϖ₀ : 18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4)
    (hN : 1 ≤ Fintype.card Fc) (hr : r = tx / 4) (ht₂ : 0 < t₂)
    (h8 : 8 * (Fintype.card Fc : ℝ) * t₂ ≤ tx)
    (hlamL : lamL = ((√(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) *
        Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^
          (1 / Fintype.card Fc : ℝ) * 5 * (2 * Fintype.card Fc * r / t₂) ^ 4) :
    weightedCoeffNorm r (∑ α ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : Fc ↦ 4),
      monomial α ((∑ n ∈ range (4 * Fintype.card Fc + 1), ∑ vv : Fin n → Fc,
        C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n (fun z : Fc → ℂ ↦
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in (towerGood (Fin 3) L b k N
              (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) k * p))ᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l ↦ ∑ u, z u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                (referenceCellForm pc η (latticePoint η w') β u)
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) 0
          (fun l ↦ Pi.single (vv l) 1)) * ∏ l, X (vv l)).coeff α)) ≤
      lamL ^ Fintype.card Fc := by
  have hL0 : 0 < L := NeZero.pos L
  have hadm' : ∀ μ, (pc : ℝ) * (η / 2) / 8 + (rβ + 2 * η) ≤ (zβ + latticePoint η w') μ ∧
      (zβ + latticePoint η w') μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8 - (rβ + 2 * η) := fun μ ↦ by
    have hr2 : 0 ≤ rβ + 2 := by linarith
    have h1 := (hadm (zβ + latticePoint η w' + (rβ + 2) • AbelianGauge.unitVec μ) (le_of_eq (by
      rw [add_sub_cancel_left, norm_smul, norm_unitVec, Real.norm_of_nonneg hr2, mul_one])) μ).2
    have h2 := (hadm (zβ + latticePoint η w' - (rβ + 2) • AbelianGauge.unitVec μ) (le_of_eq (by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_unitVec, Real.norm_of_nonneg hr2,
        mul_one])) μ).1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, AbelianGauge.unitVec, Pi.single_eq_same,
      smul_eq_mul, mul_one] at h1 h2 ⊢
    constructor <;> linarith
  have hvD : latticeVariance η β ≤ D := (latticeVariance_le hβ hB₂ hrβ hβz hη hη1).trans hD
  have hκ : Function.Injective (Subtype.val : Fc → Fin 3 → ℕ) := Subtype.val_injective
  have hκL : ∀ (u : Fc) μ, (u : Fin 3 → ℕ) μ < 2 * L := fun u ↦ hFc u u.2
  have key1 : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ 1 / 4 → a ≤ 1 := fun a ha h ↦ by nlinarith
  refine weightedCoeffNorm_complementJet_le_pow_of_towerGood_constants hL hL2 k N b hq hσ hσσ hw
    hρ0 hρ1 M₀ m εv hM₀ f hf hl hk hside hv h28 hC₀ hp
    (fun (u : Fc) l ↦ e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
      (referenceCellForm pc η (latticePoint η w') β u) (LatticeLink.equivCubicalCell l))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) hϖ₀ hN hr ht₂ h8 hlamL
  · have h := (norm_sq_plaquetteRelabel_coboundary_sum_mul_periodizedSource_le hβ hrβ hβz hη
      hpc hL0 w' hadm' hκ hκL he hvD htN htD x hx).1
    simp only [Equiv.apply_symm_apply]
    exact key1 _ (norm_nonneg _) h
  · have h := (norm_sq_plaquetteRelabel_coboundary_sum_mul_periodizedSource_le hβ hrβ hβz hη
      hpc hL0 w' hadm' hκ hκL he hvD htN htD x hx).2
    simp only [Equiv.apply_symm_apply]
    exact h
  · obtain ⟨t, ht, heq⟩ := exists_extend_marks_eq_sum_coe_sort Fc ht₂ ζ hζ
      (fun u l ↦ e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm pc η (latticePoint η w') β u) (LatticeLink.equivCubicalCell l))
    have h := hR t ht
    rw [funext heq] at h
    exact h
  · simp only [Equiv.apply_symm_apply]
    exact sum_sq_coboundary_im_sum_mul_periodizedSource_le hβ hrβ hβz hη hpc hL0 w' hadm' hκ
      hκL he hvD htN ζ hζ

end AbelianGauge
