/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FoldCoordinateSlab
public import GibbsMeasure.Model.LatticeGauge.MirrorFold

/-!
# The tangential source at the coordinate faces of the cubic tori

The upper side of YM4/LP (lp:eq-fold-pressure) in the proof of `lp:lem-fold-domination`
(`YM4/LP/YM4_LP.tex` L1035–1078, upstream `58f1e2e`) at a coordinate normal `e_μ`, for the slab
source LP uses: the tangential source `s = ∑_{a ∈ P_∥/Γ} (τ_a B)^Γ` (`mirrorTangentSum`, L1040–1041)
of a bounded Borel test `B` of the bonds of the closed slab `m₀ ≤ 2 x_μ ≤ m₀ + 2h` of `ℤᵈ`, on the
cubic tori `ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh` (LP's `Γ_{M,J}` at `J = Mh`, `w = h e_μ`).

* `log_integral_exp_mirrorUnfoldSum_le_faceReflection`:
  `log W_Γ(e^{t S_u}) ≤ 2M |P_∥/Γ| t L(B)`, `S_u` the unfolded sum of `s` (`mirrorUnfoldSum`) and
  `L` the law of the periodic continuation of the folded law `μ_{Γ,t}` (the torus inequalities
  L1073–1078 with `μ_{Γ,t}(s) = |P_∥/Γ| μ_{Γ,t}(B^Γ)`): the coordinate chessboard and fold law
  (`log_integral_exp_sum_le_faceReflection`) and the mean identity at every mirror normal
  (`integral_mirrorTangentSum_tilted_faceFoldSum`). Its diagonal twin is
  `log_integral_exp_diagUnfoldSum_le` (`FoldDomination`, with the diagonal slabs `diagSlabLinks`).

Generality: any group `G`, any unitary `ρ` over `ℂ`, a left- and inversion-invariant probability
prior (Haar measure of a compact group), `β ≥ 0`, any `d`, every `N = Mh ≥ 1`, every height `m₀`
(site faces for even `m₀`, bond faces for odd `m₀`), every real `t`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix CubicalCochain

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} [Fintype ((Fin d → ℤ) ⧸ Γ)] {G : Type*} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {n : Type*} [Fintype n]
  [DecidableEq n] {μ : Fin d} {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}
  {N : ℕ} [NeZero N]

/-- **YM4/LP (lp:eq-fold-pressure) at the coordinate slabs, the torus inequalities for the
tangential source** (`YM4/LP/YM4_LP.tex` L1035–1078, upstream `58f1e2e`): on `ℤᵈ ⧸ 2Nℤᵈ`,
`N = Mh`, for `β ≥ 0`, a left- and inversion-invariant probability prior, a bounded Borel test `B`
of the bonds of the closed slab `m₀ ≤ 2 x_μ ≤ m₀ + 2h` of `ℤᵈ` and real `t`:
`log W_Γ(e^{t S_u}) ≤ 2M |P_∥/Γ| t L(B)`, `S_u = ∑_{z < 2M} s ∘ T_{z h e_μ}` the unfolded sum of the
tangential source `s` and `L` the law of the periodic continuation of the Wilson law tilted by
`t S_f`, `S_f` the folded sum of `s` by the faces `2 x_μ = m₀`, `m₀ + 2h`. -/
theorem log_integral_exp_mirrorUnfoldSum_le_faceReflection {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      m₀ ≤ 2 * y μ ∧ 2 * y μ ≤ m₀ + 2 * h) {C : ℝ} (hBC : ∀ F, |B F| ≤ C) (t : ℝ) :
    Real.log (∫ U, Real.exp (t * mirrorUnfoldSum Γ (Pi.single μ 1) h M
        (mirrorTangentSum Γ (Pi.single μ 1) B) U)
      ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) ≤
      t * (2 * M * (mirrorTangentFinset Γ (Pi.single μ 1)).card) * ∫ ω, B ω
        ∂(((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
          (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))))
            Finset.univ).tilted fun U ↦ t * RandomField.faceFoldSum
              (quotientIsometry Γ G (faceReflection μ hsplit m₀))
              (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))) M
              (mirrorTangentSum Γ (Pi.single μ 1) B) U).map (linkQuotientPullback Γ)) := by
  have : IsProbabilityMeasure (wilsonMeasure ν
      (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
    isProbabilityMeasure_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
      (abs_wilsonPlaquetteAction_le ρ β)
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  have hslab' : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      0 ≤ 2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ y) - m₀ ∧
        2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ y) - m₀ ≤ 2 * h :=
    fun l hl y hy ↦ by
      rw [two_div_mul_single_dotProduct]
      obtain ⟨h1, h2⟩ := hslab l hl y hy
      exact ⟨by linarith, by linarith⟩
  have h1 := log_integral_exp_sum_le_faceReflection (ν := ν) (hsplit := hsplit) hΓ hN m₀ ρ hρ hβ
    (measurable_mirrorTangentSum hB) (dependsOn_mirrorTangentSum (Γ := Γ) hBm hslab')
    (abs_mirrorTangentSum_le hBC) t
  have hmean := integral_mirrorTangentSum_tilted_faceFoldSum
    (coe_faceReflection (μ := μ) (hsplit := hsplit) m₀)
    (coe_faceReflection (μ := μ) (hsplit := hsplit) (m₀ + 2 * h))
    (μ := wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
    (fun _ _ ↦ measurePreserving_comp_congr_addLeft_wilsonMeasure ν
      (measurable_wilsonPlaquetteAction ρ hρ β) _) M hB hBC t
  rw [integral_map measurable_linkQuotientPullback.aemeasurable hB.aestronglyMeasurable]
  refine h1.trans_eq ?_
  rw [hmean]
  ring

end LatticeGauge
