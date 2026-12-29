/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity

/-!
# The photon block field of the step and the background identity

The photon objects of the step (QED3.tex 31a47c5 eq:rg-step-photon-fields l.10574–10581) in the
print's normalisation, on the carrier's photon side (`LatticeGauge.Abelian.blockMinimizer`,
`sliceSqrt`, `sliceBasis`, `lineLandauMinimizer`):

* `chamberBlockMinimizer`: `A_k^min(A')`, the minimiser of `⟨A, Δ_k A⟩` under `𝐐A = A'_L`,
  `τA = 0` (l.5744–5747), `A'_L(b) = L^{-1/2} A'(b/L)`. In link variables the one-step average
  `𝐐` is the line sum `torusLineAverage` (`L` times the printed constant-preserving average on the
  `L`-bonds; the one-step `𝐐` and `τ` are l.4428–4436), so the constraint reads
  `torusLineAverage A = L^{1/2} A'`
  (`torusLineAverage_chamberBlockField`) and the minimiser is `L^{1/2} blockMinimizer L N k A'`
  (`blockMinimizer` minimises on `{Q A = A', τA = 0}`, `isLeast_blockMinimizer`, and is linear).
* `chamberBlockFluctuation`: `Sq_k ζ`, `Sq_k = C C_k^{1/2}` (l.5763–5768), normalised by
  `⟨Sq_k ζ, Δ_k Sq_k ζ'⟩ = ⟨ζ, ζ'⟩` for the printed `Δ_k = (dH_k^ph)ᵀ dH_k^ph` (pairing `η³ ∑`,
  mesh-normalised `d`, l.4260–4262, l.4281–4285), which is `L^k` times the carrier's
  `lineCoarseForm` (`⟨A, Δ A⟩ = ‖curl H_k A‖²` in link variables). The carrier's
  `sliceSqrt = √s C C_k^{1/2}`, `s = L^{(4-d)k} = L^k`, is normalised for `lineCoarseForm`, so
  `Sq_k = L^{-k/2} sliceSqrt` (`dotProduct_chamberBlockFluctuation`: `= ⟨B ζ, P B ζ'⟩`, `B` the
  basis, `P` the slice projection; `= ζ ⬝ᵥ ζ'` for odd `L` is its corollary
  `dotProduct_chamberBlockFluctuation_eq` in `ChamberBackgroundGauge`); `ζ` in the coordinates of
  `sliceBasis`, as in `towerFineDensity_succ` and `pi_gaussianReal_sliceBox_toReal`.
* `chamberBlockField`: `A_k(ζ) = A_k^min(A') + Sq_k ζ`, a real block field on the level-`k` unit
  lattice `(ℤ/L N)³`, read on the level-`k` torus `(ℤ/L^k (L N))³` as the complex link field
  `chamberPhotonField L k (L N) rfl (A_k(ζ))`.
* `rpow_smul_chamberBlockField`: `(L^k)^{1/2} A_k(ζ) = blockMinimizer ((L^{k+1})^{1/2} A') +
  sliceSqrt ζ`, the field of the carrier's TP1 tower recursion `towerFineDensity_succ` (lattice
  units of the fixed fine torus: there the level-`k` fields are `(L^k)^{1/2}` times the printed
  ones).

**The background identity** (eq:photon-background-one-step l.5804–5809 and its proof
l.5817–5847; eq:rg-step-photon-fields l.10577–10579, l.10601–10604):
`existsUnique_chamberPhotonField_chamberBlockMinimizer`: there is a unique real scalar `ω` with
zero `(k+1)`-step average such that `H_k^ph A_k^min(A') = (H_{k+1}^ph A')_L - dω`, in link
variables: `chamberPhotonField (A_k^min) = L^{1/2} chamberPhotonField_{k+1} A' - ∇ω`, the right side
read on the level-`k` torus (`connectionScale_chamberPhotonField_fst`: this is `𝒜 = 𝒜'_L` of
`Extraction.connectionScale`). It is the chamber instance of the photon side's
`exists_lineLandauMinimizer_blockMinimizer_eq_add` and
`eq_of_gradient_eq_of_iterSiteAverage_eq_zero` (`ω = -L^{1/2} ω_Lean`).
`existsUnique_chamberPhotonField_chamberBlockField`: `H_k^ph A_k(ζ) = 𝒜 + 𝒵(ζ) - dω_k`,
`𝒵(ζ) = H_k^ph Sq_k ζ`.

## References

* QED3.tex 31a47c5: §photon primitives l.4250–4362, l.5739–5847; §RG step l.10560–10604.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

/-! ### Linearity and relabelling of the photon field -/

section PhotonField

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- The photon field is additive in the block field. -/
theorem chamberPhotonField_add {T : ℕ} (hT : T = L ^ k * N)
    (A B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberPhotonField L k N hT (A + B) =
      chamberPhotonField L k N hT A + chamberPhotonField L k N hT B := by
  funext l
  simp only [chamberPhotonField, map_add, Pi.add_apply, Complex.ofReal_add]

/-- **Reading the photon field on a relabelled torus**: for two fine sides `T₁ = T₂ = L^k N`, the
field on `(ℤ/T₂)³` read through `siteCast` is the field on `(ℤ/T₁)³`. -/
theorem chamberPhotonField_congr_symm {T₁ T₂ : ℕ} (h₁ : T₁ = L ^ k * N) (h₂ : T₂ = L ^ k * N)
    (e : T₂ = T₁) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (l : LatticeLink (Fin 3 → ZMod T₁) (Fin 3)) :
    chamberPhotonField L k N h₂ A
        ((LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3))).symm l) =
      chamberPhotonField L k N h₁ A l := by
  subst e
  have hl : (LatticeLink.congr (siteCast (rfl : T₂ = T₂)) (Equiv.refl (Fin 3))).symm l = l := by
    rw [Equiv.symm_apply_eq]
    obtain ⟨x, μ⟩ := l
    simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]
  rw [hl]

/-- **The scaled outgoing photon field** `𝒜 = 𝒜'_L` of `Extraction.connectionScale`
(eq:rg-connection-scaling, `L^{1/2}` in link variables) is `L^{1/2}` times the level-`k+1` photon
field read on the level-`k` torus `(ℤ/L^k (L N))³`. -/
theorem connectionScale_chamberPhotonField_fst (hT : L * L ^ k * N = L ^ (k + 1) * N)
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    (Extraction.connectionScale L (L ^ k) N (chamberPhotonField L (k + 1) N hT A', C)).1 =
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' := by
  funext l
  simp only [Extraction.connectionScale, Pi.smul_apply, smul_eq_mul]
  rw [chamberPhotonField_congr_symm L (k + 1) N h hT]

end PhotonField

/-! ### The photon block field -/

section BlockField

variable (L : ℕ) [NeZero L] (N k : ℕ) [NeZero N] {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The block minimiser of the step** `A_k^min(A')` (QED3.tex 31a47c5 l.5744–5747, l.10575),
in the print's normalisation: `L^{1/2} blockMinimizer L N k A'` (the minimiser of
`‖curl H_k A‖²` on `{torusLineAverage A = L^{1/2} A', τA = 0}`, the printed `𝐐A = A'_L` in link
variables), a real field on the level-`k` unit lattice `(ℤ/L N)³`. -/
def chamberBlockMinimizer (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ :=
  (L : ℝ) ^ (1 / 2 : ℝ) • blockMinimizer L N k A'

/-- **`A_k^min(A')` is the carrier's block minimiser at `L^{1/2} A'`**: hence it is the unique
minimiser of `‖curl H_k A‖²` on `{torusLineAverage A = L^{1/2} A', τA = 0}`
(`isLeast_blockMinimizer`, `eq_blockMinimizer_of_isMin` at `L^{1/2} A'`). -/
theorem chamberBlockMinimizer_eq (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberBlockMinimizer L N k A' = blockMinimizer L N k ((L : ℝ) ^ (1 / 2 : ℝ) • A') :=
  (map_smul _ _ _).symm

/-- **The photon fluctuation of the step** `Sq_k ζ` (QED3.tex 31a47c5 l.5763–5768, l.10575), in
the print's normalisation: `L^{-k/2} sliceSqrt (sliceBasis ζ)` (the carrier's `sliceSqrt` is
normalised for `lineCoarseForm = L^{-k} Δ_k`; `dotProduct_chamberBlockFluctuation`). -/
def chamberBlockFluctuation (ζ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ :=
  ((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) • (sliceSqrt (Fin 3) L N k *ᵥ (sliceBasis N b *ᵥ ζ))

/-- **The photon block field of the step** `A_k(ζ) = A_k^min(A') + Sq_k ζ` (QED3.tex 31a47c5
eq:rg-step-photon-fields l.10574–10576), a real block field on the level-`k` unit lattice
`(ℤ/L N)³` (its photon field on the level-`k` torus is `chamberPhotonField L k (L N) rfl`). -/
def chamberBlockField (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ :=
  chamberBlockMinimizer L N k A' + chamberBlockFluctuation L N k b ζ

/-- **`A_k(ζ)` lies on the printed affine slice** `{𝐐A = A'_L, τA = 0}` (QED3.tex 31a47c5
l.5744–5747, l.5779–5784), in link variables `torusLineAverage A_k(ζ) = L^{1/2} A'`, for odd `L`
(l.10240). -/
theorem torusLineAverage_chamberBlockField (hL : Odd L)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    torusLineAverage L N (chamberBlockField L N k b A' ζ) = (L : ℝ) ^ (1 / 2 : ℝ) • A' ∧
      torusAxialAverage L N (chamberBlockField L N k b A' ζ) = 0 := by
  obtain ⟨hQ, hτ⟩ := torusLineAverage_blockMinimizer (L := L) (ι := Fin 3) k A'
  obtain ⟨hQ', hτ'⟩ := sliceSqrt_mulVec_mem_slice hL k (sliceBasis N b *ᵥ ζ)
  simp only [chamberBlockField, chamberBlockMinimizer, chamberBlockFluctuation, map_add, map_smul,
    hQ, hτ, hQ', hτ', smul_zero, add_zero, and_self]

/-- **The normalisation of `Sq_k`** (QED3.tex 31a47c5 l.5765–5768): with the printed
`Δ_k = L^k lineCoarseForm`, `⟨Sq_k ζ, Δ_k Sq_k ζ'⟩ = ⟨B ζ, P B ζ'⟩`, `B = sliceBasis`, `P` the
orthogonal projection onto the fluctuation coordinates (odd `L`). -/
theorem dotProduct_chamberBlockFluctuation (hL : Odd L)
    (ζ ζ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    chamberBlockFluctuation L N k b ζ ⬝ᵥ
        (((L : ℝ) ^ k • lineCoarseForm L (L * N) k) *ᵥ chamberBlockFluctuation L N k b ζ') =
      (sliceBasis N b *ᵥ ζ) ⬝ᵥ (sliceProjection (Fin 3) L N *ᵥ (sliceBasis N b *ᵥ ζ')) := by
  have hs : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hrr : ((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * ((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ k = 1 := by
    rw [← Real.rpow_add hs, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one,
      inv_mul_cancel₀ hs.ne']
  have key := dotProduct_sliceSqrt_mulVec hL k (sliceBasis N b *ᵥ ζ) (sliceBasis N b *ᵥ ζ')
  simp only [chamberBlockFluctuation, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, key]
  linear_combination ((sliceBasis N b *ᵥ ζ) ⬝ᵥ
    (sliceProjection (Fin 3) L N *ᵥ (sliceBasis N b *ᵥ ζ'))) * hrr

/-- **The printed block field in the units of the TP1 tower**: `(L^k)^{1/2} A_k(ζ)` is the field
`blockMinimizer A'' + sliceSqrt ζ` of `towerFineDensity_succ` at `A'' = (L^{k+1})^{1/2} A'`. -/
theorem rpow_smul_chamberBlockField (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • chamberBlockField L N k b A' ζ =
      blockMinimizer L N k (((L : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) • A') +
        sliceSqrt (Fin 3) L N k *ᵥ (sliceBasis N b *ᵥ ζ) := by
  have hs : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have h1 : ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) =
      ((L : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow hs.le (Nat.cast_nonneg _), pow_succ]
  have h2 : ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) * ((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  rw [chamberBlockField, chamberBlockMinimizer, chamberBlockFluctuation, smul_add, smul_smul,
    smul_smul, h1, h2, one_smul, map_smul]

/-! ### The background identity -/

/-- **The background identity of the block minimiser** (QED3.tex 31a47c5
eq:photon-background-one-step l.5804–5809, proof l.5817–5847; `𝓑_k = 𝒜 - dω_k`, l.10577–10579):
there is a unique real scalar `ω` on the level-`k` torus with zero `(k+1)`-step average such that
`H_k^ph A_k^min(A') = (H_{k+1}^ph A')_L - dω`, in link variables
`chamberPhotonField (A_k^min(A')) = L^{1/2} H_{k+1}^ph A' - ∇ω` (the right side read on the
level-`k` torus: `connectionScale_chamberPhotonField_fst`). The harmonic part of `A'` is
arbitrary. -/
theorem existsUnique_chamberPhotonField_chamberBlockMinimizer
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    ∃! ω : (Fin 3 → ZMod (towerSize L (L * N) k)) → ℝ,
      torusSiteAverage L N (iterSiteAverage L (L * N) k ω) = 0 ∧
      chamberPhotonField L k (L * N) rfl (chamberBlockMinimizer L N k A') =
        (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' -
          fun l ↦ (linkTransport (towerSize_eq k) (gradient (Pi.single · 1) ω) l : ℂ) := by
  obtain ⟨ω₀, h0, hsplit⟩ :=
    exists_lineLandauMinimizer_blockMinimizer_eq_add (ι := Fin 3) (L := L) (N := N) k A'
  have hw0 : torusSiteAverage L N (iterSiteAverage L (L * N) k
      (-((L : ℝ) ^ (1 / 2 : ℝ)) • ω₀)) = 0 := by
    rw [map_smul, map_smul, h0, smul_zero]
  have key : chamberPhotonField L k (L * N) rfl (chamberBlockMinimizer L N k A') =
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' -
        fun l ↦ (linkTransport (towerSize_eq k)
          (gradient (Pi.single · 1) (-((L : ℝ) ^ (1 / 2 : ℝ)) • ω₀)) l : ℂ) := by
    funext l
    simp only [chamberPhotonField, chamberBlockMinimizer, map_smul, hsplit, map_add,
      linkTransport_linkTransport, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg]
    ring
  refine ⟨-((L : ℝ) ^ (1 / 2 : ℝ)) • ω₀, ⟨hw0, key⟩, fun ω ⟨hω, heq⟩ ↦ ?_⟩
  have hg : (fun l ↦ (linkTransport (towerSize_eq k) (gradient (Pi.single · 1) ω) l : ℂ)) =
      fun l ↦ (linkTransport (towerSize_eq k)
        (gradient (Pi.single · 1) (-((L : ℝ) ^ (1 / 2 : ℝ)) • ω₀)) l : ℂ) :=
    sub_right_injective (heq.symm.trans key)
  have hg' : gradient (Pi.single · 1) ω =
      gradient (Pi.single · 1) (-((L : ℝ) ^ (1 / 2 : ℝ)) • ω₀) := by
    apply (linkTransport (ι := Fin 3) (towerSize_eq (L := L) (N := L * N) k)).injective
    funext l
    exact Complex.ofReal_injective (congrFun hg l)
  exact eq_of_gradient_eq_of_iterSiteAverage_eq_zero k hω hw0 hg'

/-- **The background identity of the photon block field** (QED3.tex 31a47c5 l.10601–10604:
`H_k^ph A_k(ζ) = 𝒜 + 𝒵(ζ) - dω_k`): with `𝒜 = L^{1/2} H_{k+1}^ph A'` (`= 𝒜'_L`) and
`𝒵(ζ) = H_k^ph Sq_k ζ`, for the unique real `ω` with zero `(k+1)`-step average of
`existsUnique_chamberPhotonField_chamberBlockMinimizer`. -/
theorem existsUnique_chamberPhotonField_chamberBlockField
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    ∃! ω : (Fin 3 → ZMod (towerSize L (L * N) k)) → ℝ,
      torusSiteAverage L N (iterSiteAverage L (L * N) k ω) = 0 ∧
      chamberPhotonField L k (L * N) rfl (chamberBlockField L N k b A' ζ) =
        (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k b ζ) -
          fun l ↦ (linkTransport (towerSize_eq k) (gradient (Pi.single · 1) ω) l : ℂ) := by
  obtain ⟨ω, ⟨hω, he⟩, hu⟩ := existsUnique_chamberPhotonField_chamberBlockMinimizer L N k h A'
  refine ⟨ω, ⟨hω, ?_⟩, fun ω' ⟨hω', he'⟩ ↦ hu ω' ⟨hω', ?_⟩⟩
  · rw [chamberBlockField, chamberPhotonField_add, he]
    abel
  · rw [chamberBlockField, chamberPhotonField_add] at he'
    calc chamberPhotonField L k (L * N) rfl (chamberBlockMinimizer L N k A')
        = (chamberPhotonField L k (L * N) rfl (chamberBlockMinimizer L N k A') +
            chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k b ζ)) -
            chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k b ζ) := by abel
      _ = _ := by rw [he']; abel

end BlockField

end AbelianGauge
