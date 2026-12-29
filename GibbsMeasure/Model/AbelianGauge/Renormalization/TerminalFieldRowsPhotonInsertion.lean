/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsHolderComplex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsSeamInsertion
public import GibbsMeasure.Model.ChamberDirac.FreeKernelHolder

/-!
# The field rows at the photon point with a complex insertion

QED3.tex 31a47c5 eq:interacting-global-field-rows (l.17424–17431) at the point
`B = H_k^ph A + 𝒞 + A_χ` of prop:interacting-factor (l.18077–18130), a point of the domain `𝒲`
(l.17416–17423) with real part `H_k^ph A + A_χ` and complex part `𝒞`: the premises `hH`, `hHb`
of `exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion`, from the short Hölder
rows at a complex point and the rows of `H_k`, `H̄_k` from the enlarged inverses.

* `AbelianGauge.norm_le_of_forall_norm_bondChargeC_le`: a link potential is bounded by its
  photon-bond charges.
* `AbelianGauge.exists_sum_norm_evalMatrix_chamberPairQuotient_photon_insertion_le`: the column
  sums of both substitution matrices at `B`, a REDUCTION on the gradient form of
  `W = H_k^ph A - c_θ`, the terminal input at two seams and the transport bound.

## References

* QED3.tex 31a47c5: l.14871–14882, l.17394–17431, l.18077–18130.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **A link potential is bounded by its photon-bond charges** (the converse of
`norm_bondChargeC_I_mul_ofReal_le`; QED3.tex 31a47c5 l.14876–14877): in three dimensions, if every
photon-bond charge of a complex link potential `c` has modulus at most `ε`, so has `c` on every
link (the forward photon bond of a signed permutation with `r e₀ = e_ν`,
`exists_signedPerm_right_left`). -/
theorem norm_le_of_forall_norm_bondChargeC_le {X : Type*} [AddCommGroup X]
    (p : (Fin 3 → ℤ) →+ X) {c : CubicalCell X (Fin 3) 1 → ℂ} {ε : ℝ}
    (h : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ε) (y : X) (ν : Fin 3) :
    ‖c (linkEquiv (y, ν))‖ ≤ ε := by
  obtain ⟨r, hr0, hr1⟩ := exists_signedPerm_right_left ν 1
  have e : bondChargeC p c (y, r) (Fin.last 3) = c (linkEquiv (y, ν)) := by
    simp only [bondChargeC, ↓reduceIte, hr0, hr1]
  rw [← e]
  exact h (y, r)

/-- **eq:interacting-global-field-rows at the photon point with a complex insertion: a
REDUCTION** (QED3.tex 31a47c5 l.17424–17431 at `B = H_k^ph A + 𝒞 + A_χ`, the point of
prop:interacting-factor l.18110–18120, on `𝒲`, l.17416–17423; the entries `H_*` and
`δ_{α,A} H_*` (short) of eq:interacting-terminal-input l.17394–17414). PREMISES, named first: the
gradient form of `W = H_k^ph A - c_θ` on the cube neighbourhoods, `q W` within `δ ≤ c_δ L^{-k}`
of `d g_j` (the real part in `R̃_*`, l.17416–17418); the terminal input at the two seams of the
characters `±(θ_ν + π)/q`, `‖F_k⁻¹‖ ≤ 𝒮` in the norm of weight one (l.17409–17413; at every real
character by `exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`); the transport
bound `|q| 3 sc M_X ≤ 1` (the carrier form of `3 M 𝔦 < 1/4`, l.17423). WEAKER than the print,
said first: the norm of weight one; the existential constants `𝒮_H`, `M₀`, `c_δ` of
`exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_add_le` (not the calibrated `C^F`,
l.17382–17386) and the constant `4 C` with `C ≥ 𝒮_H` and `C ≥ 2𝒮 e^{3𝔦/2}`,
`𝔦 = L^k |q| M_X`; the sup bound `M_X` of the WHOLE field `W + 𝒞` (the print bounds `Im A` on
`𝒲`, l.17418–17419), here from the bond charges of `i q W` (the bound `ε_B` of
`exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion`) and `‖𝒞‖ ≤ M`; the
smallness `|q| M L^k ≤ c_δ`; `ρ > 0`, the reference mass `0 < μ ≤ 1`; the antiperiodic seam
`α_χ = π/q`. Conclusion: verbatim the premises `hH`, `hHb` of
`exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion` at `C₀ = 4 C`. The
constants are chosen before `L`, `k`, `N`, the mass, the window, the charge, the twist and the
fields. -/
theorem exists_sum_norm_evalMatrix_chamberPairQuotient_photon_insertion_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮H : ℝ, 1 ≤ 𝒮H ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ θ : Fin 3 → ℝ,
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
        (W : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ),
      (∀ l, (W l : ℂ) = chamberPhotonField L k N hT A l - ((θ l.dir / (q * T) : ℝ) : ℂ)) →
      ∀ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * W ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) →
      ∀ (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (M : ℝ), (∀ l, ‖C l‖ ≤ M) →
      |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      ∀ εB : ℝ, (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
        (chamberPhotonField L k N hT A - fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
          ((θ l'.dir / (q * T) : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
      ∀ Mx : ℝ, ((L ^ k : ℕ) : ℝ)⁻¹ * εB / |q| + M ≤ Mx →
      (L : ℝ) ^ k * |q| * Mx ≤ 1 / 4 → ∀ 𝒮 : ℝ, 0 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤ 𝒮 →
      146 * ((L : ℝ) ^ k * |q| * Mx) * 𝒮 ≤ 1 / 2 → |q| * (3 * sc * Mx) ≤ 1 →
      ∀ Cr : ℝ, 𝒮H ≤ Cr → 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * Mx) / 2) ≤ Cr →
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q)))
        (chamberPairQuotient L k sc q α (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q)) i j‖ ≤ 4 * Cr) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q)))
        (chamberPairQuotient L k sc q α (-(chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q))) i j‖ ≤ 4 * Cr) := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_add_le hρ hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun L _ hLo hL k hk N _ T _ hT μ hμ hμ1 q hq θ sc K' _ hNK
    hdvd hodd hN3 h4 hMsc A W hWdef g δ hδ hδℓ hW C M hM h𝔦' εB hcε Mx hMx h𝔦 𝒮 h𝒮 hS hS'
    hsmall htr Cr hCH hCr ↦ ?_⟩
  subst hT
  have hRl : ∀ (y : Fin 3 → ZMod (L ^ k * N)) (ν : Fin 3),
      LatticeLink.equivCubicalCell.symm (linkEquiv (y, ν)) =
        (⟨y, ν⟩ : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3)) := fun y ν ↦ by
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  have hWb : ∀ l, |q| * ‖(W l : ℂ)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB := fun l ↦ by
    have h := norm_le_of_forall_norm_bondChargeC_le (ZMod.torusCast (L ^ k * N)) hcε l.site
      l.dir
    rw [hRl, Pi.sub_apply, ← hWdef, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real q, Real.norm_eq_abs] at h
    exact h
  have hq0 : 0 < |q| := abs_pos.2 hq
  have hX : ∀ l, ‖(W l : ℂ) + C l‖ ≤ Mx := fun l ↦ by
    have h1 : ‖(W l : ℂ)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB / |q| := by
      rw [le_div_iff₀ hq0, mul_comm ‖(W l : ℂ)‖ |q|]
      exact hWb l
    exact (norm_add_le _ _).trans ((add_le_add h1 (hM l)).trans hMx)
  have hBe : chamberPhotonField L k N rfl A + C +
      chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / q) =
      (fun l ↦ (W l : ℂ) + C l) +
        ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ)) +
          chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q) := by
    funext l
    simp only [Pi.add_apply, hWdef]
    ring
  have hBe2 : (fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) + W l +
      CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) + C l) =
      chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q := by
    rw [hBe]
    funext l
    simp only [Pi.add_apply, chamberSeamField]
    push_cast
    ring
  refine sum_norm_evalMatrix_chamberPairQuotient_twist_seam_insertion_le_of_short hρ.le hρ1 L
    hLo hL k hk N hμ hq θ sc α (fun l ↦ (W l : ℂ) + C l) _ hBe hX h𝔦 h𝒮 hS hS' hsmall htr hCr
    fun x hx ↦ ?_
  have h := H L hLo hL k hk N rfl μ hμ.le hμ1 sc K' hNK hdvd hodd hN3 h4 hMsc q
    (fun ν ↦ θ ν / (q * ((L ^ k * N : ℕ) : ℝ))) (fun _ ↦ Real.pi / q) W
    (fun l ↦ θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) + W l +
      CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell l)) (fun l ↦ rfl) g δ hδ hδℓ hW C M hM h𝔦' x hx
  rw [hBe2] at h
  exact ⟨h.1.trans hCH, h.2.trans hCH⟩

end AbelianGauge
