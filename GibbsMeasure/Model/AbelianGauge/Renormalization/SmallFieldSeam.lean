/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldRepresentation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBridge

/-!
# The small-field representation across the seam

QED3.tex 31a47c5, prop:interacting-complement (l.19078–19084, proof l.19114–19152) with the
antiperiodic fermions of the print (l.948–949, l.14568–14570): the density of
eq:interacting-small-field-measure is the antiperiodic `Y_*^x(A + c_θ; 0)`, carried on the
periodic torus by the seam connection `A_χ` (`chamberSeamField`, `α_χ = π/q` in every direction).
The seam is the twist shift `θ ↦ θ + π𝟙`, and the twist average over `[-π, π]³` of a function
`2π`-periodic in every twist coordinate does not see the shift.

* `fineWeight_twist_add_chamberSeamField`:
  `w_T(A + θ/(qT) + (a + A_χ)) = w_T(A + (θ + π𝟙)/(qT) + a)` at every complex external field `a`.
* `fineWeight_twist_add_two_pi_add`: `w_T(A + H_θ + a)` is `2π`-periodic in each twist coordinate,
  at every complex `a`.
* `twistAverage_fineWeight_add_chamberSeamField`: the twist average of `∫ w_T(X + H_θ + ·) dν`
  takes the same value at `a + A_χ` and at `a`, for every finite measure `ν`.
* `exists_smallFieldMeasure_representation_of_seamStop`: the measure clause of the proposition at
  base field `0` from the stop density stated at the antiperiodic base `a(t) + A_χ`.

## References

* QED3.tex 31a47c5 prop:interacting-complement l.19067–19155, l.948–949, l.14568–14570,
  l.16768.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The seam connection is the twist shift by `π𝟙`** (QED3.tex 31a47c5 l.948–949, the
antiperiodic fermions, and l.14568–14570): on the torus `(ℤ/T)³`, for `q ≠ 0`, every real `A`,
every twist `θ` and every complex external field `a`, with `A_χ` the seam connection at
`α_χ = π/q` in every direction,
`w_T(A + θ/(qT) + (a + A_χ)) = w_T(A + (θ + π𝟙)/(qT) + a)` (the seam potential
`ω = (π/q) ∑_μ x_μ / T` moves `A_χ` to the constant `π/(qT)`, `gradient_seamPotential`). -/
theorem fineWeight_twist_add_chamberSeamField (T : ℕ) [NeZero T] {q : ℝ} (hq : q ≠ 0)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv M m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (θ : Fin 3 → ℝ)
    (a : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    fineWeight (ZMod.torusCast T) γ w ρ εv q M m
        ((fun l ↦ ((A l + θ l.dir / (q * T) : ℝ) : ℂ)) +
          (a + chamberSeamField T fun _ ↦ Real.pi / q)) =
      fineWeight (ZMod.torusCast T) γ w ρ εv q M m
        ((fun l ↦ ((A l + (θ + fun _ ↦ Real.pi : Fin 3 → ℝ) l.dir / (q * T) : ℝ) : ℂ)) + a) := by
  have key : (fun l ↦ ((A l + θ l.dir / (q * T) : ℝ) : ℂ)) +
      (a + chamberSeamField T fun _ ↦ Real.pi / q) =
      ((fun l ↦ ((A l + (θ + fun _ ↦ Real.pi : Fin 3 → ℝ) l.dir / (q * T) : ℝ) : ℂ)) + a) +
        fun l ↦ (gradient (fun ν ↦ ZMod.torusCast T (Pi.single ν 1))
          (-(fun y : Fin 3 → ZMod T ↦ Real.pi / q * ∑ μ, ((y μ).val : ℝ) / T)) l : ℂ) := by
    rw [show (fun ν : Fin 3 ↦ ZMod.torusCast T (Pi.single ν 1)) = (Pi.single · 1) from
      funext fun ν ↦ ZMod.torusCast_single T ν]
    funext l
    obtain ⟨x, ν⟩ := l
    have hr : θ ν / (q * T) + CubicalCochain.seam (n := fun _ : Fin 3 ↦ T)
        (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell (⟨x, ν⟩ : LatticeLink (Fin 3 → ZMod T) (Fin 3))) =
        (θ ν + Real.pi) / (q * T) + -gradient (Pi.single · 1)
          (fun y : Fin 3 → ZMod T ↦ Real.pi / q * ∑ μ, ((y μ).val : ℝ) / T) ⟨x, ν⟩ := by
      rw [gradient_seamPotential hq x ν, seam_equivCubicalCell_mk]
      split_ifs <;> ring
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hr
    simp only [Pi.add_apply, map_neg, Pi.neg_apply, chamberSeamField]
    push_cast at hc ⊢
    linear_combination hc
  rw [key, fineWeight_add_gradient]

/-- **The fine weight is `2π`-periodic in each twist coordinate at every complex external field**:
on `(ℤ/T)³`, for `q ≠ 0`, `w_T(A + (θ + 2π e_j)/(qT) + a) = w_T(A + θ/(qT) + a)` (the twist
`e^{2πi/T}` along `j` is the gauge `x ↦ e^{2πi x_j/T}`, `constantLink_add_two_pi_single`).
GENERALISATION of `fineWeight_twist_add_two_pi` (no external field there). -/
theorem fineWeight_twist_add_two_pi_add (T : ℕ) [NeZero T] {q : ℝ} (hq : q ≠ 0)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv M m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (θ : Fin 3 → ℝ) (j : Fin 3)
    (a : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    fineWeight (ZMod.torusCast T) γ w ρ εv q M m
        ((fun l ↦ ((A l + (θ + Pi.single j (2 * Real.pi) : Fin 3 → ℝ) l.dir / (q * T) : ℝ) :
          ℂ)) + a) =
      fineWeight (ZMod.torusCast T) γ w ρ εv q M m
        ((fun l ↦ ((A l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hT' : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have hsplit : ∀ φ : Fin 3 → ℝ,
      linkPhaseC q ((fun l ↦ ((A l + φ l.dir / (q * T) : ℝ) : ℂ)) + a) =
        linkPhaseC q ((fun l ↦ (A l : ℂ)) + a) *
          fun c ↦ ((constantLink (fun μ ↦ φ μ / T) c : Circle) : ℂ) := by
    intro φ
    funext c
    obtain ⟨⟨x, ν⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
    have h1 : (q : ℂ) * ((φ ν : ℂ) / ((q : ℂ) * (T : ℂ))) = (φ ν : ℂ) / (T : ℂ) := by
      field_simp
    simp only [Pi.mul_apply, constantLink_linkEquiv, linkPhaseC_linkEquiv, Pi.add_apply,
      Circle.coe_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination Complex.I * h1
  have hc : (fun c ↦ ((constantLink
      (fun μ ↦ (θ + Pi.single j (2 * Real.pi) : Fin 3 → ℝ) μ / T) c : Circle) : ℂ)) =
      (fun c ↦ ((constantLink (fun μ ↦ θ μ / T) c : Circle) : ℂ)) *
        fun c ↦ ((gaugeLinkField (ZMod.torusCast T) (fun x ↦ ZMod.toCircle (x j)) c :
          Circle) : ℂ) := by
    rw [constantLink_add_two_pi_single (n := 2) T θ j]
    funext c
    simp only [Pi.mul_apply, Circle.coe_mul]
  have h2 := hsplit (θ + Pi.single j (2 * Real.pi) : Fin 3 → ℝ)
  rw [fineWeight, fineWeight, h2, hsplit θ, hc,
    ← mul_assoc (linkPhaseC q ((fun l ↦ (A l : ℂ)) + a)), det_chamberDiracC_mul_gaugeLinkField]

/-- **The twist average does not see the seam connection, at every complex external field**
(QED3.tex 31a47c5 l.16768, "the twist integral always runs over `[-π, π]³`", with the seam of the
antiperiodic fermions, l.948–949): on `(ℤ/T)³`, for `q ≠ 0`, every finite measure `ν`, every
measurable real field `X` and every complex `a`,
`∫_{[-π,π]³} dθ/(2π)³ ∫ w_T(X + H_θ + (a + A_χ)) dν = ∫_{[-π,π]³} dθ/(2π)³ ∫ w_T(X + H_θ + a) dν`,
`H_θ = θ/(qT)`, `α_χ = π/q` in every direction. -/
theorem twistAverage_fineWeight_add_chamberSeamField (T : ℕ) [NeZero T] {q : ℝ} (hq : q ≠ 0)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv M m : ℝ) {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] {X : E → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ}
    (hX : Measurable X) (a : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
        ∫ x, fineWeight (ZMod.torusCast T) γ w ρ εv q M m
          ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) +
            (a + chamberSeamField T fun _ ↦ Real.pi / q)) ∂ν =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
        ∫ x, fineWeight (ZMod.torusCast T) γ w ρ εv q M m
          ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) ∂ν := by
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast T) γ w ρ εv q M m a
  have hI : Continuous fun θ : Fin 3 → ℝ ↦ ∫ x, fineWeight (ZMod.torusCast T) γ w ρ εv q M m
      ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) ∂ν := by
    refine continuous_of_dominated (bound := fun _ ↦ C) (fun θ ↦ ?_) (fun θ ↦ ?_)
      (integrable_const C) ?_
    · refine ((continuous_fineWeight (ZMod.torusCast T) γ w ρ εv q M m).measurable.comp
        ?_).aestronglyMeasurable
      refine Measurable.add_const (Measurable.of_eval fun l ↦ ?_) a
      exact Complex.measurable_ofReal.comp ((hX.eval (a := l)).add_const _)
    · exact Filter.Eventually.of_forall fun x ↦ hC fun l ↦ X x l + θ l.dir / (q * T)
    · refine Filter.Eventually.of_forall fun x ↦
        (continuous_fineWeight (ZMod.torusCast T) γ w ρ εv q M m).comp ?_
      refine Continuous.add (continuous_pi fun l ↦ ?_) continuous_const
      exact Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_apply _).div_const _))
  refine Eq.trans ?_ (integral_pi_Icc_add_eq_of_periodic (F := fun θ : Fin 3 → ℝ ↦
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ x, fineWeight (ZMod.torusCast T) γ w ρ εv q M m
        ((fun l ↦ ((X x l + θ l.dir / (q * T) : ℝ) : ℂ)) + a) ∂ν)
    (by linarith [Real.pi_pos]) ((continuous_const_smul ((2 * Real.pi) ^ 3)⁻¹).comp hI)
    (fun j θ ↦ ?_) fun _ ↦ Real.pi)
  · refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    refine congrArg (fun z : ℂ ↦ ((2 * Real.pi) ^ 3)⁻¹ • z)
      (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    exact fineWeight_twist_add_chamberSeamField T hq γ w ρ εv M m (X x) θ a
  · rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    simp only [fineWeight_twist_add_two_pi_add T hq]

section Tower

variable {L : ℕ} [NeZero L]

/-- REDUCTION, premises first: `hstop`, the stop density at the external connection of the marks
IN THE FORM OF THE CONCLUSION OF
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower`
(QED3.tex 31a47c5 eq:term-iterated-density l.14140–14148 at `𝒞_* = 𝒞(t)`): its right side is the
iterated box density at the ANTIPERIODIC base `a(t) + A_χ`, `α_χ = π/q` (the print's `Y_*^x`,
l.948–949), with a factor `c(θ, A) ≠ 0` independent of the mark;
`hG`, the logarithm of the terminal ratio (prop:interacting-factor l.18094–18106); `a(0) = 0`.
Weaker than the print, said next: `Ystop`, `P`, `𝒞` abstract (the membership of the levels of
`a(t)` asked by that stop statement, and its data, are the consumer's); `Y = towerFineDensity` in
printed units; the marks run over the open polydisc `‖t_c‖ < t_x`; the hypotheses of
`exists_smallFieldMeasure_mass_mem` (weaker than the print as there); "`L` entire" and the jet
bound are not stated here.
**The small-field measure and the representation of prop:interacting-complement from the stop
density at the seam** (QED3.tex 31a47c5 l.19078–19084, l.19114–19119, l.19147–19152): there is a
finite measure `v_sf`, null off `[-π, π]³ × {χ_* = 1}`, of mass `μ̄(𝔊)` with
`1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`, such that for every mark `t` of the polydisc
`ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)`. Its density is
`1_{[-π,π]³ × {χ_* = 1}} (2π)^{-3} Y_{A_χ}(c_k (A + c_θ)) / ν̄_{A_χ}(F_N)` (the measure of
`exists_smallFieldMeasure_of_real` at the real base `A_χ`); the mass and the representation move
to the base `0` by `twistAverage_fineWeight_add_chamberSeamField`. -/
theorem exists_smallFieldMeasure_representation_of_seamStop (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i) (hm : 0 ≤ m)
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
    {σ' Cext : Type*} {Ystop : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Cext → ℂ}
    {P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {𝒞 : (σ' → ℂ) → Cext}
    {a : (σ' → ℂ) → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ}
    {G : (σ' → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ} {tx : ℝ}
    (hstop : ∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, c θ A ≠ 0) ∧ ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
        ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
          Ystop (P θ A) (𝒞 t) = c θ A * towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ m
            (a t + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q)
            (towerCurlScale L (Fin 3) k •
              (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))))
    (hG : ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
      ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
        Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) * Complex.exp (G t (θ, A)))
    (ha0 : a 0 = 0) (htx : 0 < tx) :
    ∃ vsf : Measure ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)),
      IsFiniteMeasure vsf ∧
      vsf ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p)ᶜ = 0 ∧
      vsf.real Set.univ =
        (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)).real
        ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x))) ⁻¹'
          towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)) ∧
      1 - (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) ≤ vsf.real Set.univ ∧
      vsf.real Set.univ ≤ 1 ∧
      ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) →
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ F in towerGood (Fin 3) L b k N
                (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
                (towerCurlScale L (Fin 3) k * p),
              fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
                w ρ εv q M₀ m ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
                  θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a t)
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ F, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              (fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) =
          ∫ x, Complex.exp (G t x) ∂vsf := by
  have hp0 : 0 < p := by linarith
  have hX : Measurable (towerTransversePotential (Fin 3) L k N) :=
    (continuous_towerTransversePotential k N).measurable
  obtain ⟨vsf, hfin, hsupp, -, hdens, hmass⟩ := exists_smallFieldMeasure_of_real hL k N hσ
    (fun i ↦ (hw i).le) hρ0 hM₀ hm b (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
    (fun l ↦ CubicalCochain.seam (n := fun _ : Fin 3 ↦ towerSize L N k)
      (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) (LatticeLink.equivCubicalCell l)) hp0
  obtain ⟨vsf0, -, -, -, hdens0, hreal0, hlo0, hhi0, -⟩ := exists_smallFieldMeasure_mass_mem hL
    hL2 k N b hq hσ hσσ hw hρ0 hρ1 M₀ m εv hM₀ hm f hf hl hk hside hv h28 hC₀ hp
  have hG0 := twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq.ne'
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
    (((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL).restrict
      (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p))) hX 0
  have hF0 := twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq.ne'
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
    ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) hX 0
  simp only [zero_add, add_zero] at hG0 hF0
  have h1 := hdens0 fun _ ↦ 1
  simp only [integral_const, mul_one] at h1
  rw [Complex.real_smul, mul_one] at h1
  rw [integral_indicator_towerFineDensity_prod_eq_div hL k N _ w ρ b _ εv q M₀ m 0 p] at h1
  simp only [add_zero] at h1
  have hmeq : vsf.real Set.univ = vsf0.real Set.univ := by
    refine Complex.ofReal_injective ?_
    rw [h1, ← hG0, ← hF0]
    exact hmass
  refine ⟨vsf, hfin, hsupp, hmeq.trans hreal0, (by rw [hmeq]; exact hlo0),
    (by rw [hmeq]; exact hhi0), fun t ht ↦ ?_⟩
  rw [← twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq.ne'
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
    (((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL).restrict
      (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p))) hX (a t), ← hF0]
  exact twistAverage_div_eq_integral_cexp_of_stop hL k N _ w ρ b _ εv q M₀ m p
    (ext := fun t ↦ a t + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q) hstop
    (fun t ht θ _ A hA h0 ↦ hG t ht θ A hA h0) htx
    (fun g ↦ by simp only [ha0, zero_add]; exact hdens g) ht

end Tower

end AbelianGauge
