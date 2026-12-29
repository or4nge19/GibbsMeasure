/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.DiracPrimitiveSignedCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstFamilyCopyLiftSeam

/-!
# The clause `i = 0` of the ingredient `hV` at the levels `k ≥ 1`, with no analytic premise

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13256–13262 ("It identifies every
`M_k(X, B_i(t))`, `X ⊆ U_i`") with prop:rgcov-supported-rows l.13121–13124 (connections agreeing
on the bonds meeting `X̃`) and prop:rgcov-common-lifts l.13070–13088: the first family
`G₁(σ, X) = ⟨Ψ̄, M(X, B + Z) Ψ⟩ - ⟨Ψ̄, M(X, B) Ψ⟩` of the smaller torus is carried by the signed
generator map `copyFirstAlgMap` to that of the top torus, when the seam-free connections agree on
the links meeting the copy of the polymer. The local Dirac primitives of the two tori are compared
termwise on the walks (`weakenedDiracPrimitive_apply_eq_signed_of_cover`,
`Renormalization/DiracPrimitiveSignedCover`): there is NO smallness hypothesis of a polymer
specification, no walk majorant and no hypothesis on `(γ, w, ρ)`, `Γ` or the mass. The
sign, seam and phase lemmas of `Renormalization/CoverCopySignPullback`,
`CoverDiracCellCopySign`, `CoverPhaseCopyAgreement` and `CoverFirstFamilyCopyLiftSeam` are used.
The covering polymer `Ỹ` has spread at most `K₁ - 2` (`hYt`), the hypothesis of the comparison
of the polymer propagators; no admissibility margin is read.

* `Extraction.weakenedDiracCell_apply_eq_copySign_mul_of_agree`: `M_k(copy of X̃, B₂)(e, e') =
  σ(e) σ(e') M_k(p X̃, B₁)(r e, r e')` at the seam connections `B_i = F_i + A_χ`, `σ = copySign`.
* `Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_of_agree`: the clause at free
  phase maps (their agreement over the copy kept).
* `Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_of_agree`: the clause at the
  phase maps of the chain.
* **`Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_of_agree`**: the
  clause at a polymer `X` and its cube lift `copyLift '' X`, the form of the clause of
  `map_chamberFiniteActivity_copyLift_seam`.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
  AffineSignedPerm
open scoped Kronecker NNReal

universe v

namespace AbelianGauge.Extraction

open OddCover

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- HYPOTHESES, said first. Sizes: `N₂ = J N₁` with `J` odd, cubes of side `s_c`
(`s_c K_i = ℓ N_i`), `L ℓ ∣ s_c` with odd quotient, `3 s_c + L ℓ ≤ ℓ N₁`, `4 L ℓ < s_c`; aligned
coarse blocks `π_i`. The common lift: the reduction injective on `B_u`, the sites over the cubes
of `Ỹ` in `B`, their blocks in `B_u`, `X̃ ⊆ Ỹ`, `Ỹ` of spread at most `K₁ - 2`.
`hF`: the seam-free connections
agree on the links meeting the copy of `X̃` (the hypothesis of prop:rgcov-supported-rows, QED3.tex
31a47c5 l.13121–13124). `hτ`, `hψc`: the phases `e^{i q τ_i B_i}` agree over the copy and the
coarse phases `ψ_{c,i}(B_i)` on the coarse blocks meeting it (`τ_i`, `ψ_{c,i}` are free binders;
at the phase maps of the chain both follow from `hF`,
`copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_of_agree`).
**The local Dirac primitive of the top torus is the signed pullback at the seam connections, with
no analytic premise** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13261–13262;
prop:rgcov-supported-rows l.13121–13124): `M_k(copy of X̃, B₂)(e, e') = σ(e) σ(e')
M_k(p X̃, B₁)(r e, r e')` at every row and column, `B_i = F_i + A_χ` (`α = π / q`), `σ = copySign`
of the copy of `B_u`, `r` the reduction of the unit sites: the identities `hM`, `hMZ` of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_zero`. It is
`weakenedDiracPrimitive_apply_eq_signed_of_cover` at the unit blocks `torusBlockIndex ℓ N_i`: the
seams differ by the sign gauge of the cover on the links read
(`expLinkC_add_chamberSeamField_signedPullback_apply_of_eq`), and the sign premises are
`copySign_torusBlockIndex_eq_of_cubeIndex_mem`, `exists_cubeIndex_mem_of_copySign_ne_zero`. -/
theorem weakenedDiracCell_apply_eq_copySign_mul_of_agree {L ℓ N₁ N₂ J K₁ K₂ sc : ℕ} [NeZero L]
    [NeZero ℓ] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁] [NeZero K₂] [NeZero sc]
    {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = ℓ * N₁)
    (hK₂ : sc * K₂ = ℓ * N₂) (hdvd : L * ℓ ∣ sc) (hodd : Odd (sc / (L * ℓ)))
    (hN3 : 3 * sc + L * ℓ ≤ ℓ * N₁) (hsc : 4 * (L * ℓ) < sc)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * ℓ) (π₁ ∘ torusBlockIndex (ι := Fin 3) ℓ N₁))
    (hπ₂ : IsTorusBlocks (L * ℓ) (π₂ ∘ torusBlockIndex (ι := Fin 3) ℓ N₂))
    (Γ : Matrix s s ℂ) (m : ℝ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (ℓ * N₁)) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (ℓ * N₂)) × SignedPerm (Fin 3) → ℂ))
    (ψc₁ : (CubicalCell (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (ψc₂ : (CubicalCell (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₂) → ℂˣ)
    (q : ℝ) (hq : q ≠ 0) (a b' : ℝ) {Bu B Yt Xt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) (hBBu : ∀ z ∈ B, latticeCoarse ℓ z ∈ Bu)
    (hXt : Xt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    (F₁ : LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)
    (hF : ∀ x μ, (cubeIndex sc K₂ x ∈ Xt.image (latticeProj K₂) ∨
        cubeIndex sc K₂ (x + ZMod.torusCast (ℓ * N₂) (Pi.single μ 1)) ∈
          Xt.image (latticeProj K₂)) →
      F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left ℓ hN) x, μ⟩)
    (hτ : ∀ v : (Fin 3 → ZMod (ℓ * N₂)) × SignedPerm (Fin 3),
      cubeIndex sc K₂ v.1 ∈ Xt.image (latticeProj K₂) →
        expPhaseC q τ₁ (fun c ↦ (F₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
            (LatticeLink.equivCubicalCell.symm c))
            (torusReduce (Fin 3) (mul_dvd_mul_left ℓ hN) v.1, v.2) =
          expPhaseC q τ₂ (fun c ↦ (F₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
            (LatticeLink.equivCubicalCell.symm c)) v)
    (hψc : ∀ (e : Fin 3 → ZMod N₂) (x : Fin 3 → ZMod (ℓ * N₂)),
      π₂ e = π₂ (torusBlockIndex ℓ N₂ x) → cubeIndex sc K₂ x ∈ Xt.image (latticeProj K₂) →
        ψc₁ (fun c ↦ (F₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
            (LatticeLink.equivCubicalCell.symm c)) (torusReduce (Fin 3) hN e) =
          ψc₂ (fun c ↦ (F₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
            (LatticeLink.equivCubicalCell.symm c)) e)
    (e e' : (Fin 3 → ZMod N₂) × s) :
    weakenedDiracCell (sc := sc) γ w ρ (ZMod.torusCast (ℓ * N₂)) L (torusBlockIndex ℓ N₂) m Γ
        τ₂ π₂ ψc₂ q a b' ℓ (F₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
        (Xt.image (latticeProj K₂)) e e' =
      copySign N₁ N₂ Bu e.1 * copySign N₁ N₂ Bu e'.1 *
        weakenedDiracCell (sc := sc) γ w ρ (ZMod.torusCast (ℓ * N₁)) L (torusBlockIndex ℓ N₁)
          m Γ τ₁ π₁ ψc₁ q a b' ℓ (F₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
          (Xt.image (latticeProj K₁))
          (torusReduce (Fin 3) hN e.1, e.2) (torusReduce (Fin 3) hN e'.1, e'.2) := by
  have hT : ℓ * N₂ = J * (ℓ * N₁) := by rw [hN₂]; ring
  have hK : K₂ = J * K₁ :=
    Nat.eq_of_mul_eq_mul_left (NeZero.pos sc) (by rw [hK₂, hT, ← hK₁]; ring)
  have hX₁ : ∀ c ∈ Xt, ∀ c' ∈ Xt, ∀ ν, |c ν - c' ν| + 2 ≤ (K₁ : ℤ) :=
    fun c hc c' hc' ν ↦ hYt c (hXt hc) c' (hXt hc') ν
  have hK₁₂ : (K₁ : ℤ) ≤ K₂ := by
    have h : K₁ ≤ K₂ := by rw [hK]; exact Nat.le_mul_of_pos_left K₁ (NeZero.pos J)
    exact_mod_cast h
  have hX₂ : ∀ c ∈ Xt, ∀ c' ∈ Xt, ∀ ν, |c ν - c' ν| + 2 ≤ (K₂ : ℤ) :=
    fun c hc c' hc' ν ↦ (hX₁ c hc c' hc' ν).trans hK₁₂
  have htc : ∀ (N : ℕ) (x : Fin 3 → ℤ), ZMod.torusCast N x = latticeProj N x := fun N x ↦ by
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj]
  have himg : ∀ K : ℕ, Xt.image (latticeProj K) = Xt.image (ZMod.torusCast K) :=
    fun K ↦ Finset.image_congr fun x _ ↦ (htc K x).symm
  have hcube₁ : ∀ x : Fin 3 → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Xt →
      cubeIndex sc K₁ (ZMod.torusCast (ℓ * N₁) x) ∈ Xt.image (latticeProj K₁) := fun x hx ↦ by
    rw [htc, cubeIndex_latticeProj hK₁]
    exact mem_image_of_mem _ hx
  have hcube₂ : ∀ x : Fin 3 → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Xt →
      cubeIndex sc K₂ (ZMod.torusCast (ℓ * N₂) x) ∈ Xt.image (latticeProj K₂) := fun x hx ↦ by
    rw [htc, cubeIndex_latticeProj hK₂]
    exact mem_image_of_mem _ hx
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hχ : ∀ ν : Fin 3, Complex.exp (Complex.I * q *
      ((fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) (Set.powersetCard.ofSingleton ν) : ℝ)) =
        -1 := fun ν ↦ by
    have h : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [h, Complex.exp_pi_mul_I]
  have hβ₁ : IsTorusBlocks ℓ (torusBlockIndex (ι := Fin (2 + 1)) ℓ N₁) :=
    isTorusBlocks_torusCoarse ℓ N₁
  have hβ₂ : IsTorusBlocks ℓ (torusBlockIndex (ι := Fin (2 + 1)) ℓ N₂) :=
    isTorusBlocks_torusCoarse ℓ N₂
  have hs₁ : Surjective (torusBlockIndex (ι := Fin (2 + 1)) ℓ N₁) := surjective_torusCoarse ℓ N₁
  have hs₂ : Surjective (torusBlockIndex (ι := Fin (2 + 1)) ℓ N₂) := surjective_torusCoarse ℓ N₂
  unfold weakenedDiracCell
  rw [himg K₁, himg K₂]
  refine weakenedDiracPrimitive_apply_eq_signed_of_cover (n := 2) γ w ρ hK₁ hK₂
    (mul_dvd_mul_left ℓ hN) hdvd hodd hsc hN3
    (hN3.trans (Nat.mul_le_mul_left ℓ (Nat.le_of_dvd (NeZero.pos N₂) hN))) hβ₁ hβ₂ hs₁ hs₂ hπ₁
    hπ₂ (m + ρ / 2 * ∑ i, w i) Γ a b' hX₁ hX₂ (fun x hx μ ↦ ?_) (fun x hx σ ↦ ?_)
    (fun x hx ↦ ?_) (bp := torusReduce (Fin 3) hN) (fun y ↦ torusBlockIndex_torusReduce hN y)
    (σu := copySign N₁ N₂ Bu) (fun x hx ↦ ?_) (fun c hc h ↦ ?_) e e'
  · have h := expLinkC_add_chamberSeamField_signedPullback_apply_of_eq (q := q)
      (αχ := fun _ ↦ Real.pi / q) hT (mul_dvd_mul_left ℓ hN) hJ hχ F₁ F₂
      (hF (ZMod.torusCast (ℓ * N₂) x) μ (Or.inl (hcube₂ x hx)))
    rw [torusReduce_torusCast] at h
    exact h
  · have h := hτ (ZMod.torusCast (ℓ * N₂) x, σ) (hcube₂ x hx)
    dsimp only at h
    rw [torusReduce_torusCast] at h
    exact h
  · have h := hψc (torusBlockIndex ℓ N₂ (ZMod.torusCast (ℓ * N₂) x))
      (ZMod.torusCast (ℓ * N₂) x) rfl (hcube₂ x hx)
    rw [← torusBlockIndex_torusReduce hN, torusReduce_torusCast] at h
    exact h
  · exact copySign_torusBlockIndex_eq_of_cubeIndex_mem hJ hN₂ hK₂ hBu hBY hBBu hXt (hcube₂ x hx)
  · obtain ⟨x, hx, hxc⟩ := h
    obtain ⟨v, hvc, hv⟩ := exists_cubeIndex_mem_of_copySign_ne_zero hN hK₁ hK₂ hBu hBY hBBu hXt
      hc ⟨_, hxc, hcube₁ x hx⟩
    obtain ⟨y, hy, hyv⟩ := mem_image.1 hv
    obtain ⟨z, rfl, rfl⟩ := exists_latticeCoarse_eq_of_cubeIndex hK₂ hyv.symm
    exact ⟨z, hy, by rw [htc]; exact hvc⟩

/-- HYPOTHESES, said first: the sizes and the common lift of
`weakenedDiracCell_apply_eq_copySign_mul_of_agree`; a set `𝔉` of pairs of seam-free connections
of the two tori that contains `(𝒜₁ + 𝒞₁, 𝒜₂ + 𝒞₂)` and
`(𝒜₁ + 𝒞₁ + Z₁(s'₁), 𝒜₂ + 𝒞₂ + Z₂(s'₂))` (`t = 0, 1` of `B_i(t) = A_i + 𝒞_i + t Z_i(s')`), and at
every pair `(F₁, F₂)` of `𝔉`: the agreement of `F₁`, `F₂` on the links meeting the copy of `X̃`
(the hypothesis of prop:rgcov-supported-rows, QED3.tex 31a47c5 l.13121–13124) and, KEPT (`τ_i`,
`ψ_{c,i}` are free binders), the agreement of the phases over the copy and of the coarse phases
on the coarse blocks meeting it.
**The clause `i = 0` of the ingredient `hV` of `map_chamberFiniteActivity_copyLift`, at the seam
connections, with no analytic premise** (NLM1 eq:rgnl-G1; QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13256–13262 at `k ≥ 1`): `copyFirstAlgMap` carries `G₁(σ₁, p X̃)` of
the smaller torus to `G₁(σ₂, copy of X̃)` of the top torus
(`weakenedDiracCell_apply_eq_copySign_mul_of_agree` at `t = 0, 1`,
`copyFirstAlgMap_map_inr_weakenedFirstFamily_zero`). -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_of_agree {L ℓ N₁ N₂ J K₁ K₂ K₁' K₂'
    sc : ℕ} [NeZero L] [NeZero ℓ] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁] [NeZero K₂]
    [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    (hN : N₁ ∣ N₂) [LinearOrder (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂))]
    (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = ℓ * N₁)
    (hK₂ : sc * K₂ = ℓ * N₂) (hdvd : L * ℓ ∣ sc) (hodd : Odd (sc / (L * ℓ)))
    (hN3 : 3 * sc + L * ℓ ≤ ℓ * N₁) (hsc : 4 * (L * ℓ) < sc)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * ℓ) (π₁ ∘ torusBlockIndex (ι := Fin 3) ℓ N₁))
    (hπ₂ : IsTorusBlocks (L * ℓ) (π₂ ∘ torusBlockIndex (ι := Fin 3) ℓ N₂))
    (Γ : Matrix s s ℂ) (m : ℝ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (ℓ * N₁)) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (ℓ * N₂)) × SignedPerm (Fin 3) → ℂ))
    (ψc₁ : (CubicalCell (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (ψc₂ : (CubicalCell (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₂) → ℂˣ)
    (q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) →
      LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) →
      (LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod K₁) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) →
      LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod K₂) →
      (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod K₂) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)
    {Bu B Yt Xt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) (hBBu : ∀ z ∈ B, latticeCoarse ℓ z ∈ Bu)
    (hXt : Xt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    (σ₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁) → ℂ)
    (σ₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂) → ℂ)
    (𝔉 : Set ((LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)))
    (h0 : (𝒜₁ + 𝒞₁, 𝒜₂ + 𝒞₂) ∈ 𝔉)
    (h1 : (𝒜₁ + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)), 𝒜₂ + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i))) ∈ 𝔉)
    (h𝔉 : ∀ (F₁ : LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
        (F₂ : LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ), (F₁, F₂) ∈ 𝔉 →
      (∀ x μ, (cubeIndex sc K₂ x ∈ Xt.image (latticeProj K₂) ∨
          cubeIndex sc K₂ (x + ZMod.torusCast (ℓ * N₂) (Pi.single μ 1)) ∈
            Xt.image (latticeProj K₂)) →
        F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left ℓ hN) x, μ⟩) ∧
      (∀ v : (Fin 3 → ZMod (ℓ * N₂)) × SignedPerm (Fin 3),
        cubeIndex sc K₂ v.1 ∈ Xt.image (latticeProj K₂) →
          expPhaseC q τ₁ (fun c ↦ (F₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
              (LatticeLink.equivCubicalCell.symm c))
              (torusReduce (Fin 3) (mul_dvd_mul_left ℓ hN) v.1, v.2) =
            expPhaseC q τ₂ (fun c ↦ (F₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
              (LatticeLink.equivCubicalCell.symm c)) v) ∧
      ∀ (e : Fin 3 → ZMod N₂) (x : Fin 3 → ZMod (ℓ * N₂)),
        π₂ e = π₂ (torusBlockIndex ℓ N₂ x) → cubeIndex sc K₂ x ∈ Xt.image (latticeProj K₂) →
          ψc₁ (fun c ↦ (F₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
              (LatticeLink.equivCubicalCell.symm c)) (torusReduce (Fin 3) hN e) =
            ψc₂ (fun c ↦ (F₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
              (LatticeLink.equivCubicalCell.symm c)) e) :
    copyFirstAlgMap (mul_dvd_mul_left ℓ hN) hN Bu B sc s
        (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ (ZMod.torusCast (ℓ * N₁)) L (torusBlockIndex ℓ N₁) m Γ τ₁
            π₁ ψc₁ q a b' α ℓ V V' Z₁ (𝒜₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
            𝒞₁ E₁ y₁ 0 (Xt.image (latticeProj K₁)) σ₁)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (ℓ * N₂)) L (torusBlockIndex ℓ N₂) m Γ τ₂
          π₂ ψc₂ q a b' α ℓ V V' Z₂ (𝒜₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
          𝒞₂ E₂ y₂ 0 (Xt.image (latticeProj K₂)) σ₂) := by
  have key : ∀ F₁ F₂, (F₁, F₂) ∈ 𝔉 → ∀ e e' : (Fin 3 → ZMod N₂) × s,
      weakenedDiracCell (sc := sc) γ w ρ (ZMod.torusCast (ℓ * N₂)) L (torusBlockIndex ℓ N₂) m Γ
          τ₂ π₂ ψc₂ q a b' ℓ (F₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
          (Xt.image (latticeProj K₂)) e e' =
        copySign N₁ N₂ Bu e.1 * copySign N₁ N₂ Bu e'.1 *
          weakenedDiracCell (sc := sc) γ w ρ (ZMod.torusCast (ℓ * N₁)) L (torusBlockIndex ℓ N₁)
            m Γ τ₁ π₁ ψc₁ q a b' ℓ (F₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
            (Xt.image (latticeProj K₁))
            (torusReduce (Fin 3) hN e.1, e.2) (torusReduce (Fin 3) hN e'.1, e'.2) :=
    fun F₁ F₂ hF ↦ weakenedDiracCell_apply_eq_copySign_mul_of_agree γ w ρ hN hJ hN₂ hK₁ hK₂ hdvd
      hodd hN3 hsc π₁ π₂ hπ₁ hπ₂ Γ m τ₁ τ₂ ψc₁ ψc₂ q hq a b' hBu hBY hBBu hXt hYt F₁ F₂
      (h𝔉 F₁ F₂ hF).1 (h𝔉 F₁ F₂ hF).2.1 (h𝔉 F₁ F₂ hF).2.2
  have e₁ : 𝒜₁ + 𝒞₁ + chamberSeamField (ℓ * N₁) (fun _ ↦ Real.pi / q) =
      𝒜₁ + chamberSeamField (ℓ * N₁) (fun _ ↦ Real.pi / q) + 𝒞₁ := add_right_comm _ _ _
  have e₂ : 𝒜₂ + 𝒞₂ + chamberSeamField (ℓ * N₂) (fun _ ↦ Real.pi / q) =
      𝒜₂ + chamberSeamField (ℓ * N₂) (fun _ ↦ Real.pi / q) + 𝒞₂ := add_right_comm _ _ _
  have f₁ : 𝒜₁ + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)) +
      chamberSeamField (ℓ * N₁) (fun _ ↦ Real.pi / q) =
        𝒜₁ + chamberSeamField (ℓ * N₁) (fun _ ↦ Real.pi / q) + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)) := by
    abel
  have f₂ : 𝒜₂ + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i)) +
      chamberSeamField (ℓ * N₂) (fun _ ↦ Real.pi / q) =
        𝒜₂ + chamberSeamField (ℓ * N₂) (fun _ ↦ Real.pi / q) + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i)) := by
    abel
  have hM := key _ _ h0
  have hMZ := key _ _ h1
  rw [e₁, e₂] at hM
  rw [f₁, f₂] at hMZ
  exact copyFirstAlgMap_map_inr_weakenedFirstFamily_zero (n := ℓ) hN γ w ρ _ _ _ _ m Γ τ₁ τ₂ π₁
    π₂ ψc₁ ψc₂ q a b' α ℓ V V' Z₁ Z₂ _ 𝒞₁ _ 𝒞₂ E₁ E₂ y₁ y₂ _ _ σ₁ σ₂ hM hMZ

/-- HYPOTHESES, said first: the sizes and the common lift of
`weakenedDiracCell_apply_eq_copySign_mul_of_agree`, with `ℓ = L^k`, `L` odd, `L ∣ N₁`, `L ∣ N₂`;
a set `𝔉` of pairs of seam-free connections containing the pairs at `t = 0, 1`, and at every
pair of `𝔉` the agreement on the links meeting the copy of `X̃` (the hypothesis of
prop:rgcov-supported-rows, QED3.tex 31a47c5 l.13121–13124). Nothing else.
**The clause `i = 0` of the ingredient `hV` at the phase maps of the chain, with no analytic
premise** (NLM1 eq:rgnl-G1; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13256–13262
at `k ≥ 1`): at `τ_i = nestedPhaseMap` (depth `k`, the canonical lift) and the coarse phases
`e^{i q τ B(z', z)}` (`coarseTransportMap`), `copyFirstAlgMap` carries `G₁(σ₁, p X̃)` of the
smaller torus to `G₁(σ₂, copy of X̃)` of the top torus. The agreements of the phases follow from
that of the connections (`expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree`,
`expPhaseC_coarseTransportMap_add_chamberSeamField_eq_of_agree`). -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_of_agree {L k ℓ N₁ N₂ J K₁ K₂
    K₁' K₂' sc : ℕ} [NeZero L] [NeZero ℓ] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁]
    [NeZero K₂] [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂]
    [Finite Bc₂] (hN : N₁ ∣ N₂) [LinearOrder (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂))]
    (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = ℓ * N₁)
    (hK₂ : sc * K₂ = ℓ * N₂) (hdvd : L * ℓ ∣ sc) (hodd : Odd (sc / (L * ℓ)))
    (hN3 : 3 * sc + L * ℓ ≤ ℓ * N₁) (hsc : 4 * (L * ℓ) < sc) (hL : Odd L) (hℓ : ℓ = L ^ k)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * ℓ) (π₁ ∘ torusBlockIndex (ι := Fin 3) ℓ N₁))
    (hπ₂ : IsTorusBlocks (L * ℓ) (π₂ ∘ torusBlockIndex (ι := Fin 3) ℓ N₂))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) →
      LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) →
      (LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod K₁) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) →
      LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod K₂) →
      (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod K₂) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)
    {Bu B Yt Xt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) (hBBu : ∀ z ∈ B, latticeCoarse ℓ z ∈ Bu)
    (hXt : Xt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    (σ₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁) → ℂ)
    (σ₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂) → ℂ)
    (𝔉 : Set ((LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)))
    (h0 : (𝒜₁ + 𝒞₁, 𝒜₂ + 𝒞₂) ∈ 𝔉)
    (h1 : (𝒜₁ + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)), 𝒜₂ + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i))) ∈ 𝔉)
    (h𝔉 : ∀ (F₁ : LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
        (F₂ : LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ), (F₁, F₂) ∈ 𝔉 →
      ∀ x μ, (cubeIndex sc K₂ x ∈ Xt.image (latticeProj K₂) ∨
          cubeIndex sc K₂ (x + ZMod.torusCast (ℓ * N₂) (Pi.single μ 1)) ∈
            Xt.image (latticeProj K₂)) →
        F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left ℓ hN) x, μ⟩) :
    copyFirstAlgMap (mul_dvd_mul_left ℓ hN) hN Bu B sc s
        (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ (ZMod.torusCast (ℓ * N₁)) L (torusBlockIndex ℓ N₁) m Γ
            (nestedPhaseMap (ZMod.torusCast (ℓ * N₁)) L k ZMod.torusLift) π₁
            (expPhaseC q (coarseTransportMap (ZMod.torusCast (ℓ * N₁)) L k N₁))
            q a b' α ℓ V V' Z₁ (𝒜₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
            𝒞₁ E₁ y₁ 0 (Xt.image (latticeProj K₁)) σ₁)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (ℓ * N₂)) L (torusBlockIndex ℓ N₂) m Γ
          (nestedPhaseMap (ZMod.torusCast (ℓ * N₂)) L k ZMod.torusLift) π₂
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (ℓ * N₂)) L k N₂))
          q a b' α ℓ V V' Z₂ (𝒜₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
          𝒞₂ E₂ y₂ 0 (Xt.image (latticeProj K₂)) σ₂) := by
  subst hℓ
  refine copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_of_agree γ w ρ hN hJ hN₂ hK₁ hK₂ hdvd
    hodd hN3 hsc π₁ π₂ hπ₁ hπ₂ Γ m
    (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift)
    (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift)
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁))
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q hq a b' α V V' Z₁
    E₁ y₁ 𝒜₁ 𝒞₁ Z₂ E₂ y₂ 𝒜₂ 𝒞₂ hBu hBY hBBu hXt hYt σ₁ σ₂ 𝔉 h0 h1
    fun F₁ F₂ hF ↦ ⟨h𝔉 F₁ F₂ hF, fun v hv ↦ ?_, fun e x he hx ↦ ?_⟩
  · exact expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree hN₂ hN hL
      ((dvd_mul_left (L ^ k) L).trans hdvd) q _ F₁ F₂
      (fun x μ hx ↦ h𝔉 F₁ F₂ hF x μ (Or.inl hx)) v hv
  · exact expPhaseC_coarseTransportMap_add_chamberSeamField_eq_of_agree hN hLN₁ hLN₂ hdvd q _ F₁
      F₂ hπ₂ (fun x μ hx ↦ h𝔉 F₁ F₂ hF x μ (Or.inl hx)) e x he hx

/-- HYPOTHESES, said first: those of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_of_agree`, with `X̃` replaced by a polymer
`X` of the smaller cube torus inside the reduction of `Ỹ`, and the copy of `X̃` by the cube lift
`copyLift '' X` (`K₁ ∣ K₂`); the agreement of the seam-free connections is on the links meeting
the cube lift (QED3.tex 31a47c5 prop:rgcov-supported-rows l.13121–13124). No analytic premise.
**The clause `i = 0` of the ingredient `hV` of `map_chamberFiniteActivity_copyLift_seam`, with no
analytic premise** (NLM1 eq:rgnl-G1; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13256–13262 at `k ≥ 1`; prop:rgcov-common-lifts l.13070–13088): `copyFirstAlgMap` carries
`G₁(σ₁, X)` of the smaller torus to `G₁(σ₂, copyLift '' X)` of the top torus, at the seam
connections and the phase maps of the chain. This is the equation of that clause at `ℓ = L^k`,
`K₁ = L K'`, `K₂ = L K''`, `β_i = torusBlockIndex (L^k) N_i`, `ℓ₁ = L^k`, for the parameters
`σ₁`, `σ₂` of the clause (`exists_subset_image_latticeProj_eq_image_copyLift`). -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_of_agree {L k ℓ N₁ N₂ J
    K₁ K₂ K₁' K₂' sc : ℕ} [NeZero L] [NeZero ℓ] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁]
    [NeZero K₂] [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂]
    [Finite Bc₂] (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂)
    [LinearOrder (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂))]
    (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = ℓ * N₁)
    (hK₂ : sc * K₂ = ℓ * N₂) (hdvd : L * ℓ ∣ sc) (hodd : Odd (sc / (L * ℓ)))
    (hN3 : 3 * sc + L * ℓ ≤ ℓ * N₁) (hsc : 4 * (L * ℓ) < sc) (hL : Odd L) (hℓ : ℓ = L ^ k)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * ℓ) (π₁ ∘ torusBlockIndex (ι := Fin 3) ℓ N₁))
    (hπ₂ : IsTorusBlocks (L * ℓ) (π₂ ∘ torusBlockIndex (ι := Fin 3) ℓ N₂))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) →
      LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) →
      (LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod K₁) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) →
      LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod K₂) →
      (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod K₂) →
      ExteriorAlgebra ℂ (FirstLeg (ℓ * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)
    {Bu B Yt : Finset (Fin 3 → ℤ)} {X : Finset (Fin 3 → ZMod K₁)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) (hBBu : ∀ z ∈ B, latticeCoarse ℓ z ∈ Bu)
    (hX : X ⊆ Yt.image (latticeProj K₁))
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    (σ₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁) → ℂ)
    (σ₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂) → ℂ)
    (𝔉 : Set ((LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ)))
    (h0 : (𝒜₁ + 𝒞₁, 𝒜₂ + 𝒞₂) ∈ 𝔉)
    (h1 : (𝒜₁ + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)), 𝒜₂ + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i))) ∈ 𝔉)
    (h𝔉 : ∀ (F₁ : LatticeLink (Fin 3 → ZMod (ℓ * N₁)) (Fin 3) → ℂ)
        (F₂ : LatticeLink (Fin 3 → ZMod (ℓ * N₂)) (Fin 3) → ℂ), (F₁, F₂) ∈ 𝔉 →
      ∀ x μ, (cubeIndex sc K₂ x ∈ X.image (copyLift hK Yt) ∨
          cubeIndex sc K₂ (x + ZMod.torusCast (ℓ * N₂) (Pi.single μ 1)) ∈
            X.image (copyLift hK Yt)) →
        F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left ℓ hN) x, μ⟩) :
    copyFirstAlgMap (mul_dvd_mul_left ℓ hN) hN Bu B sc s
        (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ (ZMod.torusCast (ℓ * N₁)) L (torusBlockIndex ℓ N₁) m Γ
            (nestedPhaseMap (ZMod.torusCast (ℓ * N₁)) L k ZMod.torusLift) π₁
            (expPhaseC q (coarseTransportMap (ZMod.torusCast (ℓ * N₁)) L k N₁))
            q a b' α ℓ V V' Z₁ (𝒜₁ + chamberSeamField (ℓ * N₁) fun _ ↦ Real.pi / q)
            𝒞₁ E₁ y₁ 0 X σ₁)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (ℓ * N₂)) L (torusBlockIndex ℓ N₂) m Γ
          (nestedPhaseMap (ZMod.torusCast (ℓ * N₂)) L k ZMod.torusLift) π₂
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (ℓ * N₂)) L k N₂))
          q a b' α ℓ V V' Z₂ (𝒜₂ + chamberSeamField (ℓ * N₂) fun _ ↦ Real.pi / q)
          𝒞₂ E₂ y₂ 0 (X.image (copyLift hK Yt)) σ₂) := by
  have hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)) :=
    injOn_latticeProj_of_span fun y hy y' hy' μ ↦ by
      have h := hYt y hy y' hy' μ
      have h1 := le_abs_self (y μ - y' μ)
      linarith
  obtain ⟨Xt, hXt, rfl, e2⟩ := exists_subset_image_latticeProj_eq_image_copyLift hK hinj hX
  rw [← e2] at h𝔉 ⊢
  exact copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_of_agree γ w ρ hN hJ hN₂ hK₁ hK₂
    hdvd hodd hN3 hsc hL hℓ hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' Z₁ E₁ y₁ 𝒜₁ 𝒞₁ Z₂ E₂ y₂
    𝒜₂ 𝒞₂ hBu hBY hBBu hXt hYt σ₁ σ₂ 𝔉 h0 h1 h𝔉

end AbelianGauge.Extraction
