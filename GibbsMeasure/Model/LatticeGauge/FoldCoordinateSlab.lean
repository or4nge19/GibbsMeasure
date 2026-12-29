/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ChessboardCoordinateSlab
public import GibbsMeasure.Specification.ReflectionPositivity.FaceFoldLaw

/-!
# The folded Wilson law at the coordinate faces of the cubic tori

The torus part of the proof of YM4/LP `lp:lem-fold-domination` after the chessboard
(`YM4/LP/YM4_LP.tex` L1058–1087, upstream `58f1e2e`) at the coordinate faces
`2 x_μ = m₀ + 2hk` of `ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh` (LP's `Γ_{M,J}` at `J = Mh`, `w = h e_μ`): the fold
law of `RandomField` (`FaceFoldLaw`) at the faces and slabs of `ChessboardCoordinateSlab`. The
folded law is the Wilson law tilted by `t S_f`, `S_f = RandomField.faceFoldSum` of the faces
`m₀`, `m₀ + 2h`.

* `measurePreserving_tilted_faceFoldSum_faceReflection`: the folded law is invariant under every
  face `2 x_μ = m₀ + 2hw` (L1086–1087).
* `isReflectionPositive_tilted_faceFoldSum_faceReflection`: the folded law is reflection positive
  at every face on the closed strip of height `2N` above it, LP's closed torus half by lifts
  (L1081–1086, `prop:lp-finite-rp` with the density `e^{E + θE}`).
* `log_integral_exp_sum_le_faceReflection`: **(lp:eq-fold-pressure) on the torus**,
  `log Z_u(t) ≤ log Z_f(t) ≤ 2M t μ_{Γ,t}(s)` (L1035–1078), the unfolded sum in r10's form
  `U ∘ (· + z h e_μ)`.

Generality: any group `G`, any unitary `ρ` over `ℂ`, a left- and inversion-invariant probability
prior (Haar measure of a compact group), `β ≥ 0`, any `d`, every `N = Mh ≥ 1`, every height `m₀`
(site faces for even `m₀`, bond faces for odd `m₀`), every real `t`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix CubicalCochain
open scoped ComplexConjugate ComplexOrder

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} [Fintype ((Fin d → ℤ) ⧸ Γ)] {G : Type*} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {n : Type*} [Fintype n]
  [DecidableEq n] {μ : Fin d} {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}
  {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **YM4/LP L1086–1087: the folded Wilson law is invariant under every coordinate face**: on
`ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh`, for an inversion-invariant prior, the Wilson law tilted by `t S_f`
(`S_f` the folded sum of a measurable `s` by the faces `2 x_μ = m₀`, `m₀ + 2h`) is invariant under
the reflection in the face `2 x_μ = m₀ + 2hw`. -/
theorem measurePreserving_tilted_faceFoldSum_faceReflection {ν : Measure G} [SigmaFinite ν]
    [ν.IsInvInvariant] (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M]
    (hN : N = M * h) (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β : ℝ)
    {s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ} (hsm : Measurable s) (t : ℝ)
    (w : ZMod (2 * M)) :
    MeasurePreserving
      (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * (w.val : ℤ)))).toFun
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ t * RandomField.faceFoldSum (quotientIsometry Γ G (faceReflection μ hsplit m₀))
            (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))) M s U)
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ t * RandomField.faceFoldSum (quotientIsometry Γ G (faceReflection μ hsplit m₀))
            (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))) M s U) := by
  have hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
    have h2 := smul_single_mem_piPeriods (d := d) ((2 * N : ℕ) : ℤ) μ
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods]
    push_cast at h2 ⊢
    exact h2
  have key := RandomField.measurePreserving_tilted_faceFoldSum_of_faces
    (θ := fun k : ℤ ↦ quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * k)))
    (quotientIsometry_faceReflection_mul_mul m₀ h)
    (quotientIsometry_faceReflection_wall_period hP m₀ h M (by rw [hN]; push_cast; ring))
    (w := w) (measurePreserving_quotientIsometry_wilsonMeasure _ ν
      (measurePreserving_quotientIsometry_spin ν _) (measurable_wilsonPlaquetteAction ρ hρ β)
      (wilsonAction_conj ρ β) (wilsonAction_inv ρ β)) hsm t
  rwa [show m₀ + 2 * (h : ℤ) * 0 = m₀ by ring, show m₀ + 2 * (h : ℤ) * 1 = m₀ + 2 * h by ring]
    at key

/-- **YM4/LP L1081–1086: reflection positivity of the folded Wilson law at every coordinate
face**: on `ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh`, for `β ≥ 0` and a left-invariant probability prior, the Wilson
law tilted by `t S_f` (`S_f` the folded sum of a bounded Borel `s` of the closed slab between the
faces `2 x_μ = m₀`, `m₀ + 2h`) is reflection positive for the reflection in the face
`2 x_μ = m₀ + 2hw` on the bounded Borel observables of the closed strip of height `2N` above it
(LP's closed torus half by lifts): the folded exponent is `t E + t E ∘ θ` with `E` an observable of
the slabs above the face (`prop:lp-finite-rp` with the additional density `e^{E + θE}`). -/
theorem isReflectionPositive_tilted_faceFoldSum_faceReflection {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) {s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ}
    (hsm : Measurable s) (hsd : DependsOn s (mirrorStripLinks Γ (Pi.single μ 1) m₀ (2 * h)))
    {C : ℝ} (hC : ∀ U, |s U| ≤ C) (t : ℝ) (w : ZMod (2 * M)) :
    RandomField.IsReflectionPositive
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ t * RandomField.faceFoldSum (quotientIsometry Γ G (faceReflection μ hsplit m₀))
            (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))) M s U)
      (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * (w.val : ℤ)))).toFun
      (mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * (w.val : ℤ)) (2 * N)) := by
  have : IsProbabilityMeasure (wilsonMeasure ν
      (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
    isProbabilityMeasure_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
      (abs_wilsonPlaquetteAction_le ρ β)
  have hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
    have h2 := smul_single_mem_piPeriods (d := d) ((2 * N : ℕ) : ℤ) μ
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods]
    push_cast at h2 ⊢
    exact h2
  have hpos := isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks (ν := ν)
    (hsplit := hsplit) hΓ (m₀ + 2 * h * (w.val : ℤ)) ρ hρ hβ
  have hon := hpos (Set.toFinite (mirrorStripLinks Γ (Pi.single μ 1)
    (m₀ + 2 * h * (w.val : ℤ)) (2 * N))).toFinset (Set.Finite.coe_toFinset _).subset
  rw [Set.Finite.coe_toFinset] at hon
  have hsd' : DependsOn s (mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * 0) (2 * h)) := by
    rwa [mul_zero, add_zero]
  have key := RandomField.isReflectionPositiveOn_tilted_faceFoldSum_of_faces
    (θ := fun k : ℤ ↦ quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * k)))
    (slab := fun k : ℤ ↦ mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * k) (2 * h))
    (quotientIsometry_faceReflection_mul_mul m₀ h)
    (quotientIsometry_faceReflection_wall_period hP m₀ h M (by rw [hN]; push_cast; ring))
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 0) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 0) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (-1 - k) by ring] at h')
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 1) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 1) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (1 - k) by ring] at h')
    (w := w) hon (biUnion_wallHalf_mirrorStripLinks_subset hP hN m₀ w)
    (hsm.cylinderEvents_of_dependsOn hsd') hC t
  rw [show m₀ + 2 * (h : ℤ) * 0 = m₀ by ring, show m₀ + 2 * (h : ℤ) * 1 = m₀ + 2 * h by ring]
    at key
  exact fun Λ hΛ ↦ key.mono hΛ

/-- **YM4/LP (lp:eq-fold-pressure) at the coordinate slabs, the torus inequalities**
`log Z_u(t) ≤ log Z_f(t) ≤ 2M t μ_{Γ,t}(s)` (`YM4/LP/YM4_LP.tex` L1035–1078, upstream `58f1e2e`):
on `ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh` (LP's `Γ_{M,J}` at `J = Mh`, `w = h e_μ`), for `β ≥ 0`, a left- and
inversion-invariant probability prior, a bounded real Borel observable `s` of the closed slab
between the faces `2 x_μ = m₀`, `m₀ + 2h` and real `t`: the logarithm of the Wilson expectation of
the unfolded weight `exp (t ∑_z s(T_{z h e_μ} U))` is at most `2M t` times the expectation of `s`
under the folded law `μ_{Γ,t}` (the Wilson law tilted by `t S_f`). The chessboard step
(`integral_exp_sum_le_integral_exp_faceFoldSum_faceReflection`) and Jensen for the folded law with
equal means (`RandomField.log_integral_exp_faceFoldSum_le_of_faces`). -/
theorem log_integral_exp_sum_le_faceReflection {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) {s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ}
    (hsm : Measurable s) (hsd : DependsOn s (mirrorStripLinks Γ (Pi.single μ 1) m₀ (2 * h)))
    {C : ℝ} (hC : ∀ U, |s U| ≤ C) (t : ℝ) :
    Real.log (∫ U, Real.exp (t * ∑ z : ZMod (2 * M), s (U ∘ LatticeLink.congr (Equiv.addLeft
        ((((z.val : ℤ) * h) • Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl (Fin d))))
      ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) ≤
      t * (2 * M) * ∫ U, s U ∂((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ t * RandomField.faceFoldSum (quotientIsometry Γ G (faceReflection μ hsplit m₀))
            (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))) M s U) := by
  have : IsProbabilityMeasure (wilsonMeasure ν
      (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
    isProbabilityMeasure_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
      (abs_wilsonPlaquetteAction_le ρ β)
  have hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
    have h2 := smul_single_mem_piPeriods (d := d) ((2 * N : ℕ) : ℤ) μ
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods]
    push_cast at h2 ⊢
    exact h2
  have hsd' : DependsOn s (mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * 0) (2 * h)) := by
    rwa [mul_zero, add_zero]
  have key := RandomField.log_integral_exp_sum_le_of_faces
    (θ := fun k : ℤ ↦ quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * k)))
    (slab := fun k : ℤ ↦ mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * k) (2 * h))
    (τ := fun c : ℤ ↦ quotientIsometry Γ G ⟨SemidirectProduct.inl
      (Multiplicative.ofAdd ((c * h) • Pi.single μ 1)), inl_mem_periodStabilizer _⟩)
    (quotientIsometry_faceReflection_mul_mul m₀ h)
    (quotientIsometry_faceReflection_wall_period hP m₀ h M (by rw [hN]; push_cast; ring))
    (fun _ ↦ measurePreserving_quotientIsometry_wilsonMeasure _ ν
      (measurePreserving_quotientIsometry_spin ν _) (measurable_wilsonPlaquetteAction ρ hρ β)
      (wilsonAction_conj ρ β) (wilsonAction_inv ρ β))
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 0) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 0) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (-1 - k) by ring] at h')
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 1) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 1) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (1 - k) by ring] at h')
    (isReflectionPositiveOn_wilsonMeasure_faceReflection_biUnion_wallHalf (ν := ν)
      (hsplit := hsplit) hΓ hN m₀ ρ hρ hβ)
    (fun c k ↦ quotientIsometry_inl_mul_faceReflection_mul_inv m₀ h c k)
    (fun _ ↦ measurePreserving_quotientIsometry_inl_wilsonMeasure ν _ ρ hρ β)
    (fun c ↦ sites_inv_quotientIsometry_inl_preimage_mirrorStripLinks m₀ h c (2 * h))
    (hsm.cylinderEvents_of_dependsOn hsd') hC t
  simp only [toFun_inv_quotientIsometry_inl] at key
  rwa [show m₀ + 2 * (h : ℤ) * 0 = m₀ by ring, show m₀ + 2 * (h : ℤ) * 1 = m₀ + 2 * h by ring]
    at key

end LatticeGauge
