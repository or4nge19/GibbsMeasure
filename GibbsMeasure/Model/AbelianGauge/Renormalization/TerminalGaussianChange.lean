/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.StdGaussianDensity
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TransverseRange
public import GibbsMeasure.Model.AbelianGauge.TowerZeroFlux
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservable
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalMatterNormalization

/-!
# The Gaussian change of variables onto the exact curvatures

QED3.tex 31a47c5 eq:external-Gaussian-change (l.16784–16800): with `F_n = d C¹ = d V_t`, `γ_n` the
standard Gaussian of `F_n` and `A(u) = d_t⁻¹ u` the transverse potential,
`∫_{V_t} G(dA) e^{-‖dA‖²/2} dσ(A) = 𝒢_n ∫ G(u) dγ_n(u)`.

At the carrier: `V_t` is parametrized by a linear isometry `f` from a Euclidean space `F` onto the
`1`-cochains orthogonal to the closed ones (the `hf` of `TerminalMatterNormalization`), `d` is the
cubical coboundary carried onto the lattice plaquettes by `plaquetteRelabel`, `γ_n` is
`stdGaussian (exactCurvatureSpace (Fin 3) n)` read in the plaquette fields (the measure of the
photon tower, `TerminalSmallFieldMass`), and `A(u)` is the tower's transverse potential
`towerTransversePotential`.

* `exists_linearMap_coboundary`: `y ↦ d (f y)` (relabelled) is an injective linear map onto the
  exact curvatures (`isCompl_cocycles_range_codiff`: `C¹ = ker d ⊕ range d*`).
* `integral_exp_neg_sum_coboundary_sq_smul_eq` (**eq:external-Gaussian-change**): for EVERY `G`
  (the print states it for nonnegative Borel and exponentially bounded complex `G`),
  `∫_F e^{-‖d f y‖²/2} • G(d f y) dy = 𝒢_n • ∫ G dγ_n`.
* `map_withDensity_coboundary_eq_stdGaussian`: **the law** of `d (f y)` under the normalized
  transverse Gaussian `𝒢_n⁻¹ e^{-‖d f y‖²/2} dy` is `γ_n`.
* `map_withDensity_coboundary_eq_stdGaussian_witness`: the witness (the inclusion of `V_t`).
* `towerTransversePotential_coboundary`: on the tower torus of side `L^k N`, `A(d f y) = f y`
  (the transverse potential of the curvature of a transverse field is the field).
* `integral_mul_exp_eq_mul_integral_stdGaussian`: the transfer of the `y`-integrals of
  `TerminalMatterNormalization` to `γ_n` with `A(F)`.
* `matterPartition_mul_integral_zeroFluxLaw_eq_stdGaussian` (route A23(c) at `γ_n`):
  `z_{r,n} E_{μ̄}[Φ(F)] = ∫ dθ/(2π)³ ∫ Φ(F) det(D^ch[τ e^{iq(A(F) + H_θ)}] + μ) dγ_n(F)`.
* `ofReal_matterPartition_eq_exp_mul_det_mul_stdGaussian` (eq:term-matter-normalization at
  `γ_n`): `z_{r,n} = e^{ε n³} D₀ ν̄(1)`, `ν̄` the twist average of the measures
  `dens^θ dγ_n` of eq:external-matter-density.

Weaker than the print: the background is the lattice one (`cubicBackground`) and the determinant
is the lattice chamber weight `chamberDetWeight`; the bridge to the tower's fine weight
(`fineWeight`, periodic, no background) is `TerminalBackgroundBridge`. `D₀` is any nonzero number
here (the print's `det(D^ch[0] + m̄η)` is antiperiodic; see `TerminalBackgroundBridge` for the
`D₀` of the tower's measure).

## References

* QED3.tex 31a47c5 §subsec:external-Gaussian-law l.16784–16867, §subsec:term-partition-bounds
  l.15002–15010.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- **`y ↦ d (f y)` is a linear bijection onto the exact curvatures** (QED3.tex 31a47c5
l.16788–16790: `d_t = d|_{V_t}` is a linear bijection onto `F_n`): for a linear isometry `f` onto
the `1`-cochains orthogonal to the closed ones, the relabelled coboundary `y ↦ d (f y)` is an
injective linear map with range `exactCurvatureSpace`. -/
theorem exists_linearMap_coboundary (n : ℕ) [NeZero n]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    ∃ T : F →ₗ[ℝ] EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod n) (Fin 3)),
      (∀ y, T y = plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1 (f y).ofLp))) ∧
      Function.Injective T ∧ LinearMap.range T = exactCurvatureSpace (Fin 3) n := by
  set e := (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) with he
  have hcodiff : ∀ y, ∃ w, (f y).ofLp = codiff (R := ℝ) e 1 w := fun y ↦
    exists_eq_codiff_iff.2 ((hf (f y)).1 ⟨y, rfl⟩)
  have hC := isCompl_cocycles_range_codiff (K := ℝ) (e := e) (k := 1)
  let T : F →ₗ[ℝ] EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod n) (Fin 3)) :=
    (plaquetteRelabel 2 n).toLinearEquiv.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (CubicalCell (Fin 3 → ZMod n) (Fin 3) 2 → ℝ)).symm.toLinearMap ∘ₗ
      coboundaryₗ ℝ (R := ℝ) e 1 ∘ₗ
      (WithLp.linearEquiv 2 ℝ (CubicalCell (Fin 3 → ZMod n) (Fin 3) 1 → ℝ)).toLinearMap ∘ₗ
      f.toLinearMap
  have hT : ∀ y, T y = plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ) e 1 (f y).ofLp)) :=
    fun y ↦ rfl
  refine ⟨T, hT, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero T).2 fun y hy ↦ ?_
    rw [hT] at hy
    have h0 : WithLp.toLp 2 (coboundary (R := ℝ) e 1 (f y).ofLp) = 0 :=
      (plaquetteRelabel 2 n).injective (hy.trans (map_zero _).symm)
    have h1 : (f y).ofLp ∈ cocycles ℝ e 1 := by
      rw [mem_cocycles_iff]
      simpa using congrArg WithLp.ofLp h0
    obtain ⟨w, hw⟩ := hcodiff y
    have h2 : (f y).ofLp ∈ LinearMap.range (codiffₗ ℝ e 1) := ⟨w, by rw [hw, codiffₗ_apply]⟩
    have h3 : (f y).ofLp = 0 := (Submodule.disjoint_def.1 hC.disjoint) _ h1 h2
    have h4 : f y = 0 := by
      have h5 := congrArg (WithLp.toLp 2) h3
      simpa using h5
    exact f.injective (h4.trans (map_zero f).symm)
  · rw [← map_exactCurvatures_plaquetteRelabel n]
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨WithLp.toLp 2 (coboundary (R := ℝ) e 1 (f y).ofLp),
        ⟨_, ⟨(f y).ofLp, rfl⟩, rfl⟩, (hT y).symm⟩
    · rintro _ ⟨_, ⟨_, ⟨A, rfl⟩, rfl⟩, rfl⟩
      have hA : A ∈ cocycles ℝ e 1 ⊔ LinearMap.range (codiffₗ ℝ e 1) := by
        rw [hC.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hA
      obtain ⟨w, rfl⟩ := hb
      have hfb : WithLp.toLp 2 (codiffₗ ℝ e 1 w) ∈ Set.range f := by
        rw [hf]
        exact exists_eq_codiff_iff.1 ⟨w, by rw [codiffₗ_apply]⟩
      obtain ⟨y, hy⟩ := hfb
      refine ⟨y, ?_⟩
      rw [hT, hy, WithLp.ofLp_toLp]
      have hda : coboundary (R := ℝ) e 1 a = 0 := (mem_cocycles_iff).1 ha
      have hsum : coboundary (R := ℝ) e 1 (codiffₗ ℝ e 1 w) = coboundaryₗ ℝ (R := ℝ) e 1 A := by
        rw [← hab, map_add, coboundaryₗ_apply, coboundaryₗ_apply, hda, zero_add]
      exact congrArg (fun v ↦ plaquetteRelabel 2 n (WithLp.toLp 2 v)) hsum

/-- **eq:external-Gaussian-change at the carrier** (QED3.tex 31a47c5 l.16788–16800): for a
linear isometry `f` onto the `1`-cochains orthogonal to the closed ones and EVERY `G` on the
plaquette fields, `∫_F e^{-‖d f y‖²/2} • G(d f y) dy = 𝒢_n • ∫ G dγ_n`, `γ_n` the standard Gaussian
of the exact curvatures and `𝒢_n = ∫_F e^{-‖d f y‖²/2} dy`. -/
theorem integral_exp_neg_sum_coboundary_sq_smul_eq (n : ℕ) [NeZero n]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod n) (Fin 3)) → V) :
    ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
          (f y).ofLp p ^ 2) / 2) •
        G (plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1 (f y).ofLp))) =
      (∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
          (f y).ofLp p ^ 2) / 2)) •
        ∫ u, G u ∂((stdGaussian (exactCurvatureSpace (Fin 3) n)).map
          (exactCurvatureSpace (Fin 3) n).subtypeL) := by
  obtain ⟨T, hT, hinj, hrange⟩ := exists_linearMap_coboundary n f hf
  have hnorm : ∀ y, ‖T y‖ ^ 2 = ∑ p, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1 (f y).ofLp p ^ 2 := by
    intro y
    simp only [hT, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  have h := integral_exp_neg_norm_sq_div_two_smul_comp_of_injective hinj hrange G
  simp only [hnorm, ← hT] at h ⊢
  exact h

/-- **The law of the curvature under the normalized transverse Gaussian** (QED3.tex 31a47c5
l.16784–16796): the image of `𝒢_n⁻¹ e^{-‖d f y‖²/2} dy` under `y ↦ d (f y)` (relabelled) is the
standard Gaussian `γ_n` of the exact curvatures. -/
theorem map_withDensity_coboundary_eq_stdGaussian (n : ℕ) [NeZero n]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    ((volume : Measure F).withDensity fun y ↦ ENNReal.ofReal
        ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
            (f y).ofLp p ^ 2) / 2))⁻¹ *
          Real.exp (-(∑ p, coboundary (R := ℝ)
            (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
              (f y).ofLp p ^ 2) / 2))).map
        (fun y ↦ plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1 (f y).ofLp))) =
      (stdGaussian (exactCurvatureSpace (Fin 3) n)).map
        (exactCurvatureSpace (Fin 3) n).subtypeL := by
  obtain ⟨T, hT, hinj, hrange⟩ := exists_linearMap_coboundary n f hf
  have hnorm : ∀ y, ‖T y‖ ^ 2 = ∑ p, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1 (f y).ofLp p ^ 2 := by
    intro y
    simp only [hT, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  have h := map_withDensity_exp_neg_norm_sq_div_two_of_injective hinj hrange
  have hfun : (fun y ↦ plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1 (f y).ofLp))) = T :=
    funext fun y ↦ (hT y).symm
  simp only [hnorm] at h
  rw [hfun]
  exact h

/-- **Witness of `map_withDensity_coboundary_eq_stdGaussian`**: on every cubic torus the inclusion
of the `1`-cochains orthogonal to the closed ones satisfies `hf`
(`matterPartition_twistAverage_hypotheses_witness`), and the law of `d y` under the normalized
transverse Gaussian of that subspace is `γ_n`. -/
theorem map_withDensity_coboundary_eq_stdGaussian_witness (n : ℕ) [NeZero n] :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ n) i)) (Fin 3) 1)),
      ((volume : Measure V).withDensity fun y ↦ ENNReal.ofReal
          ((∫ y : V, Real.exp (-(∑ p, coboundary (R := ℝ)
            (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
              (V.subtypeₗᵢ y).ofLp p ^ 2) / 2))⁻¹ *
            Real.exp (-(∑ p, coboundary (R := ℝ)
              (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
                (V.subtypeₗᵢ y).ofLp p ^ 2) / 2))).map
          (fun y ↦ plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ)
            (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
              (V.subtypeₗᵢ y).ofLp))) =
        (stdGaussian (exactCurvatureSpace (Fin 3) n)).map
          (exactCurvatureSpace (Fin 3) n).subtypeL := by
  obtain ⟨⟨V, hV⟩, -⟩ := matterPartition_twistAverage_hypotheses_witness n
  exact ⟨V, map_withDensity_coboundary_eq_stdGaussian n V.subtypeₗᵢ hV⟩

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- **The transverse potential of the curvature of a transverse field is the field** (QED3.tex
31a47c5 l.16790, `A(u) = d_t⁻¹ u`): on the tower torus of side `L^k N`, for `f` onto the
`1`-cochains orthogonal to the closed ones, `A(d f y) = f y` on the lattice links. -/
theorem towerTransversePotential_coboundary {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) (y : F) :
    towerTransversePotential (Fin 3) L k N (plaquetteRelabel 2 (towerSize L N k)
        (WithLp.toLp 2 (coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1 (f y).ofLp))) =
      (f y).ofLp ∘ LatticeLink.equivCubicalCell := by
  set A₀ : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ :=
    (f y).ofLp ∘ LatticeLink.equivCubicalCell with hA₀
  have hcurl : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
        (f y).ofLp)) = WithLp.toLp 2 (Abelian.curl (Pi.single · 1) A₀) := by
    ext p
    rw [plaquetteRelabel_apply, PiLp.toLp_apply, PiLp.toLp_apply, curl_apply_eq_coboundary]
    simp only [hA₀, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    try rfl
  have hmem : WithLp.toLp 2 A₀ ∈ (closedFields (Fin 3) (towerSize L N k))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' : Abelian.curl (Pi.single · 1) u.ofLp = 0 := LinearMap.mem_ker.1 hu
    have hcoc : u.ofLp ∘ LatticeLink.equivCubicalCell.symm ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1 := by
      rw [mem_cocycles_iff]
      funext c
      have h0 := congrFun hu' (LatticePlaquette.equivCubicalCell.symm c)
      rw [curl_apply_eq_coboundary, Equiv.apply_symm_apply] at h0
      exact h0
    have h := (hf (f y)).1 ⟨y, rfl⟩ _ hcoc
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct]
    refine (Fintype.sum_equiv LatticeLink.equivCubicalCell _ _ fun l ↦ ?_).trans h
    simp only [hA₀, Function.comp_apply, Equiv.symm_apply_apply]
    ring
  rw [hcurl, towerTransversePotential_eq hL k N A₀]
  simp only [transversePart, Submodule.starProjection_eq_self_iff.2 hmem, WithLp.ofLp_toLp]

/-- **The transfer of the transverse integrals to `γ_n`** (eq:external-Gaussian-change with
`A(u) = d_t⁻¹ u`, QED3.tex 31a47c5 l.16788–16800): on the tower torus of side `L^k N`, for every
`Ψ` of the curvature and the potential,
`∫_F Ψ(d f y, f y) e^{-‖d f y‖²/2} dy = 𝒢_n ∫ Ψ(F, A(F)) dγ_n(F)`. -/
theorem integral_mul_exp_eq_mul_integral_stdGaussian {L : ℕ} [NeZero L] (hL : Odd L)
    (k N : ℕ) [NeZero N]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    (Ψ : (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ) →
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1 → ℝ) →
        ℂ) :
    ∫ y, Ψ (coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1 (f y).ofLp)
          (f y).ofLp *
        (Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℂ) =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) *
        ∫ G, Ψ ((plaquetteRelabel 2 (towerSize L N k)).symm G).ofLp
            (towerTransversePotential (Fin 3) L k N G ∘ LatticeLink.equivCubicalCell.symm)
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have h := integral_exp_neg_sum_coboundary_sq_smul_eq (towerSize L N k) f hf
    (fun G ↦ Ψ ((plaquetteRelabel 2 (towerSize L N k)).symm G).ofLp
      (towerTransversePotential (Fin 3) L k N G ∘ LatticeLink.equivCubicalCell.symm))
  have hA : ∀ y, towerTransversePotential (Fin 3) L k N (plaquetteRelabel 2 (towerSize L N k)
      (WithLp.toLp 2 (coboundary (R := ℝ) (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1 (f y).ofLp))) ∘
        LatticeLink.equivCubicalCell.symm = (f y).ofLp := fun y ↦ by
    rw [towerTransversePotential_coboundary hL k N f hf y, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]
  simp only [LinearIsometryEquiv.symm_apply_apply, WithLp.ofLp_toLp, hA, Complex.real_smul] at h
  exact (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)).trans h

section MatterFactor

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- **Route A23(c) at `γ_n`** (QED3.tex 31a47c5 eq:external-density-zero-sector divided by its
value at `Φ = 1`, l.16846–16860, with eq:external-Gaussian-change l.16794–16800): on the tower
torus of side `L^k N`, for every measurable `Φ` of exponential growth,
`z_{r,n} E_{μ̄}[Φ(F)] = ∫ dθ/(2π)³ ∫ Φ(F) det(D^ch[τ e^{2πi(A(F) + H_θ)/r}] + μ) dγ_n(F)`,
`A(F)` the transverse potential, `τ` the lattice background `cubicBackground`. Weaker than the
print: the background and the determinant are the lattice ones (module docstring). -/
theorem matterPartition_mul_integral_zeroFluxLaw_eq_stdGaussian {L : ℕ} [NeZero L]
    (hL : Odd L) (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ)
    {Φ : (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ) →
      ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * √(∑ p, u p ^ 2)))
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition (towerSize L N k) q σ w ρ M : ℂ) *
        ∫ x, Φ (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
          (Pi.single ν 1)) (2 * Real.pi / q) 1 x)
          ∂(zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ M (2 * Real.pi / q)) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ ((plaquetteRelabel 2 (towerSize L N k)).symm G).ofLp *
          chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k)
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
            (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
            (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
              (LatticeLink.equivCubicalCell.symm b) + twistConnection
                (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                  AddCircle (2 * Real.pi / q)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  rw [matterPartition_mul_integral_zeroFluxLaw_eq (towerSize L N k) hq hσ hσσ hw hρ M hΦm hΦ f
    hf]
  have h𝒢 : 0 < ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
        (f y).ofLp p ^ 2) / 2) := by
    rw [integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal
      (closure_range_single_zmod (fun _ : Fin 3 ↦ towerSize L N k)) f hf]
    exact Real.sqrt_pos.2 (div_pos (by positivity)
      (pow_pos (scalarReducedDet_pos (closure_range_single_zmod _)) _))
  have h𝒢c : ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
        (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h𝒢.ne'
  have hθ : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
      Φ (coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (f y).ofLp) *
        (Real.exp (-(∑ p, coboundary
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℂ) *
        chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ M (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
          (fun b ↦ (((f y).ofLp + twistConnection (fun _ : Fin 3 ↦ towerSize L N k)
            (2 * Real.pi / q) θ) b : AddCircle (2 * Real.pi / q))) =
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
          (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ ((plaquetteRelabel 2 (towerSize L N k)).symm G).ofLp *
          chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k)
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
            (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
            (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
              (LatticeLink.equivCubicalCell.symm b) + twistConnection
                (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                  AddCircle (2 * Real.pi / q)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := fun θ ↦ by
    have h := integral_mul_exp_eq_mul_integral_stdGaussian hL k N f hf (fun u a ↦ Φ u *
      chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ M (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
        (fun b ↦ ((a b + twistConnection (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b :
          ℝ) : AddCircle (2 * Real.pi / q))))
    simp only [Function.comp_apply] at h
    rw [mul_smul_comm, ← h]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply]
    ring
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun θ _ ↦ hθ θ, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ h𝒢c, one_mul]

/-- **eq:external-matter-factor at `γ_n`** (QED3.tex 31a47c5 l.16812–16820): on the tower torus
of side `L^k N`, `z_{r,n} = ∫ dθ/(2π)³ ∫ det(D^ch[τ e^{2πi(A(F) + H_θ)/r}] + μ) dγ_n(F)`. -/
theorem ofReal_matterPartition_eq_twistAverage_stdGaussian {L : ℕ} [NeZero L] (hL : Odd L)
    (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition (towerSize L N k) q σ w ρ M : ℂ) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k)
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
          (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b) + twistConnection
              (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                AddCircle (2 * Real.pi / q)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have := isProbabilityMeasure_zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) hσσ hw hρ M hr
  have h := matterPartition_mul_integral_zeroFluxLaw_eq_stdGaussian hL k N hq hσ hσσ hw hρ M
    (Φ := fun _ ↦ (1 : ℂ)) measurable_const (C := 1) (fun u ↦ by simp) f hf
  rw [integral_const, probReal_univ, one_smul, mul_one] at h
  rw [h]
  simp only [one_mul]

/-- **eq:term-matter-normalization at `γ_n`** (QED3.tex 31a47c5 l.15004–15010, with the density
eq:external-matter-density l.16834–16841 against `γ_n`): on the tower torus of side `L^k N`,
`z_{r,n} = e^{ε n³} D₀ ν̄(1)`, `ν̄(1)` the twist average of
`∫ e^{-ε n³} det(D^ch[τ e^{2πi(A(F)+H_θ)/r}] + μ) / D₀ dγ_n(F)`, for any `D₀ ≠ 0`. -/
theorem ofReal_matterPartition_eq_exp_mul_det_mul_stdGaussian {L : ℕ} [NeZero L] (hL : Odd L)
    (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M εv : ℝ) {D₀ : ℂ} (hD₀ : D₀ ≠ 0)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition (towerSize L N k) q σ w ρ M : ℂ) =
      (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) * D₀ *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
            ((Real.exp (-(εv * ((towerSize L N k : ℕ) : ℝ) ^ 3)) : ℂ) *
              chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k)
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
                (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
                (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
                  (LatticeLink.equivCubicalCell.symm b) + twistConnection
                    (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                      AddCircle (2 * Real.pi / q))) / D₀)
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  rw [ofReal_matterPartition_eq_twistAverage_stdGaussian hL k N hq hσ hσσ hw hρ M f hf]
  set K : ℂ := (Real.exp (-(εv * ((towerSize L N k : ℕ) : ℝ) ^ 3)) : ℂ) / D₀ with hK
  have hin : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      ((Real.exp (-(εv * ((towerSize L N k : ℕ) : ℝ) ^ 3)) : ℂ) *
        chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k)
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
          (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b) + twistConnection
              (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                AddCircle (2 * Real.pi / q))) / D₀)
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      K * (((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k)
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
          (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b) + twistConnection
              (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                AddCircle (2 * Real.pi / q)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := fun θ ↦ by
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    rw [hK]
    ring
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun θ _ ↦ hin θ, integral_const_mul]
  have he : (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
      (Real.exp (-(εv * ((towerSize L N k : ℕ) : ℝ) ^ 3)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have h1 : (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) * D₀ * K = 1 := by
    calc (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) * D₀ * K
        = ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
          (Real.exp (-(εv * ((towerSize L N k : ℕ) : ℝ) ^ 3)) : ℂ)) * (D₀ / D₀) := by
            rw [hK]
            ring
      _ = 1 := by rw [he, div_self hD₀, one_mul]
  rw [← mul_assoc, h1, one_mul]

end MatterFactor

end AbelianGauge
