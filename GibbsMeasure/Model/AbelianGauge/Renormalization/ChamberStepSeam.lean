/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepAdjustment
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLatticeSign
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionSubstitutionLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermLattice

/-!
# The transports of the step: charge scaling and the antiperiodic seam

Route step B5 of the proof of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12826–12830): "On
inserted fields adjustment changes no value: `ev R𝓔(X) = ev (R𝓔)^nat(X)`. The equality is the
telescoping reconstruction identity for a small polymer and the definition for a large one."
`map_adjustFamily_chamberChainImg` (ChamberStepAdjustment) proves it for the evaluation
`ev = pairMap (evalMatrix H δ) (evalMatrix H̄ δ̄) ∘ S_L` of the level-`k + 1` density, given the
transport identity `hU` on the chain pairs of the small polymers. This file proves `hU` at the
data of the step, so the adjustment identity holds there with no further premise.

* `pairTransport_ofReal_smul`, `pairTransport_linkCongr_symm`: a real factor of the connection is
  a factor of the charge; a relabelled torus reads the same transports.
* `pairTransport_connectionScale`: the charge scaling `q' = L^{1/2} q` of the scaled pair
  `ζ_L = connectionScale ζ` (eq:rg-connection-scaling).
* `pairTransport_chamberSeamField_siteCast`, `pairTransport_chamberSeamField_scale`: the character
  `L^{-1/2} α_χ` of the output density at the charge `L^{1/2} q` reads the transports of `α_χ` at
  the charge `q`.
* `pairTransport_chamberSeamField_eq_polymerLiftSign_mul`: at the antiperiodic character the seam
  transport between two sites over a small wall-connected polymer `X` is the product
  `σ_X(a) σ_X(b)` of the extraction signs (`polymerLiftSign`, RN1 eq:rg-local-extractions): on a
  lift of `X` with fine sites within half a period the seam is a gradient.
* `pairTransport_chamberStep_chainPair`: the premise `hU` at the step: on every chain pair of a
  small polymer the level-`k + 1` transport of `B' = 𝒜 + 𝒞 + A_{χ'}` at `L^{1/2} q` is the
  level-`k` transport of `ζ_L` times `σ_X(a) σ_X(b)`.
* `map_adjustFamily_chamberChainImg_chamberStep`: route step B5 at the data of the step.
* `exists_chamberStepSeam_data`: witness of its hypotheses.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm SimpleGraph
  EuclideanSpace

namespace AbelianGauge.Extraction

open OddCover Polymer

section Relabel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A real factor of the connection is a factor of the charge**: `U_q(r B) = U_{q r}(B)` for
real `r`. -/
theorem pairTransport_ofReal_smul {m : ℕ} (q r : ℝ) (B : LatticeLink (ι → ZMod m) ι → ℂ)
    (c c' : ι → ZMod m) :
    pairTransport q (((r : ℝ) : ℂ) • B) c c' = pairTransport (q * r) B c c' := by
  simp only [pairTransport, map_smul, smul_eq_mul, Complex.ofReal_mul]
  congr 1
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Reading the links of `(ℤ/T)^ι` on `(ℤ/T)^ι` backwards is the identity. -/
theorem linkCongr_siteCast_rfl_symm {T : ℕ} (l : LatticeLink (ι → ZMod T) ι) :
    (LatticeLink.congr (siteCast (rfl : T = T)) (Equiv.refl ι)).symm l = l := by
  rw [Equiv.symm_apply_eq]
  exact (linkCongr_siteCast_rfl l).symm

/-- **A relabelled torus reads the same transports**: for `T' = T` and a field `B` on the links of
`(ℤ/T')^ι` read on `(ℤ/T)^ι`, `U(B ∘ cast⁻¹)(a, b) = U(B)(cast a, cast b)`. -/
theorem pairTransport_linkCongr_symm {T T' : ℕ} (h : T' = T) (e : T = T') (q : ℝ)
    (B : LatticeLink (ι → ZMod T') ι → ℂ) (a b : ι → ZMod T) :
    pairTransport q (fun l ↦ B ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l)) a b =
      pairTransport q B (siteCast e a) (siteCast e b) := by
  subst h
  simp only [linkCongr_siteCast_rfl_symm, siteCast_rfl]

end Relabel

section Step

/-- **The charge scaling of the scaled connections** (eq:rg-connection-scaling, `q' = L^{1/2} q`):
the level-`k` transport at `q` of the scaled pair `(𝒜_L, 𝒞_L) = connectionScale L n N' (𝒜, 𝒞)`
(`L^{1/2} (𝒜, 𝒞)` read on `(ℤ/n (L N'))³`) is the level-`k + 1` transport of `𝒜 + 𝒞` at
`L^{1/2} q`, at the relabelled sites. -/
theorem pairTransport_connectionScale (L n N' : ℕ) (e : n * (L * N') = L * n * N') (q : ℝ)
    (𝒜 C : LatticeLink (Fin 3 → ZMod (L * n * N')) (Fin 3) → ℂ)
    (a b : Fin 3 → ZMod (n * (L * N'))) :
    pairTransport q ((connectionScale L n N' (𝒜, C)).1 + (connectionScale L n N' (𝒜, C)).2) a b =
      pairTransport ((L : ℝ) ^ (1 / 2 : ℝ) * q) (𝒜 + C) (siteCast e a) (siteCast e b) := by
  have h1 : (connectionScale L n N' (𝒜, C)).1 + (connectionScale L n N' (𝒜, C)).2 =
      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • fun l ↦ (𝒜 + C)
        ((LatticeLink.congr (siteCast (show L * n * N' = n * (L * N') by ring))
          (Equiv.refl (Fin 3))).symm l)) := by
    funext l
    simp only [connectionScale, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [h1, pairTransport_ofReal_smul, pairTransport_linkCongr_symm _ e, mul_comm q]

/-- **The seam read on a relabelled torus**: for `T = T'`, the transports of the seam connection
of `(ℤ/T')³` at the relabelled sites are those of the seam connection of `(ℤ/T)³`. -/
theorem pairTransport_chamberSeamField_siteCast {T T' : ℕ} (e : T = T') (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (a b : Fin 3 → ZMod T) :
    pairTransport q (chamberSeamField T' αχ) (siteCast e a) (siteCast e b) =
      pairTransport q (chamberSeamField T αχ) a b := by
  subst e
  rw [siteCast_rfl, siteCast_rfl]

/-- **The character of the output density at the scaled charge** (the data of the level-`k + 1`
density, charge `L^{1/2} q` and character `L^{-1/2} α_χ`; QED3.tex 31a47c5 l.10444–10454): the
seam transports of `L^{-1/2} α_χ` at the charge `L^{1/2} q` on `(ℤ/T')³` are those of `α_χ` at the
charge `q` on `(ℤ/T)³`, `T = T'`. -/
theorem pairTransport_chamberSeamField_scale (L : ℕ) [NeZero L] {T T' : ℕ} (e : T = T') (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (a b : Fin 3 → ZMod T) :
    pairTransport ((L : ℝ) ^ (1 / 2 : ℝ) * q)
        (chamberSeamField T' ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)) (siteCast e a) (siteCast e b) =
      pairTransport q (chamberSeamField T αχ) a b := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hs : chamberSeamField T' ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) =
      ((((L : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • chamberSeamField T' αχ) := by
    funext l
    simp only [chamberSeamField, map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hr : (L : ℝ) ^ (1 / 2 : ℝ) * q * (L : ℝ) ^ (-(1 / 2) : ℝ) = q := by
    rw [Real.rpow_neg hL.le, mul_right_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hL _).ne',
      one_mul]
  rw [hs, pairTransport_ofReal_smul, hr, pairTransport_chamberSeamField_siteCast]

/-- **The seam transport over a small polymer is the product of the extraction signs**
(antiperiodic character `e^{i q α_χ{ν}} = -1`, QED3.tex 31a47c5 l.948–949; RN1
eq:rg-local-extractions): for a wall-connected `X` of `(ℤ/K)³` with `d_M(X) ≤ L`,
`2 (L + 2) ≤ K`, and sites `x`, `x'` of the fine torus `T = s_c K` over `X`,
`U_{A_χ}(x, x') = σ_X(x) σ_X(x')` (`σ = polymerLiftSign`): on a lift of `X` with fine sites within
half a period (`exists_image_latticeProj_eq_of_size_le`) the seam transport is `sgn(z') sgn(z)`
(`pairTransport_seam_latticeProj`), and `σ_X = ε sgn` there with `ε² = 1`
(`exists_polymerLiftSign_eq_mul`). -/
theorem pairTransport_chamberSeamField_eq_polymerLiftSign_mul {sc K T L : ℕ} [NeZero sc]
    [NeZero K] (hT : sc * K = T) (hK : 2 * (L + 2) ≤ K) {q : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    {X : Finset (Fin 3 → ZMod K)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hsz : size K X ≤ L) {x x' : ChamberSite T} (hx : cubeIndex sc K x.1 ∈ X)
    (hx' : cubeIndex sc K x'.1 ∈ X) :
    pairTransport q (chamberSeamField T αχ) x.1 x'.1 =
      polymerLiftSign sc K X x * polymerLiftSign sc K X x' := by
  subst hT
  have : NeZero (sc * K) := ⟨Nat.mul_ne_zero (NeZero.ne sc) (NeZero.ne K)⟩
  obtain ⟨Z, hZ, hsmall⟩ := exists_image_latticeProj_eq_of_size_le (sc := sc) hK hX hsz
  obtain ⟨η, hη, hσ⟩ := exists_polymerLiftSign_eq_mul sc K hsmall
  rw [hZ] at hσ
  have hlift : ∀ y : Fin 3 → ZMod (sc * K), cubeIndex sc K y ∈ X →
      ∃ z, latticeCoarse sc z ∈ Z ∧ latticeProj (sc * K) z = y := by
    intro y hy
    rw [← hZ] at hy
    obtain ⟨c, hc, hcy⟩ := mem_image.1 hy
    obtain ⟨z, hzc, hzy⟩ := exists_latticeCoarse_eq (L := sc) (N' := K) (x := y) hcy.symm
    exact ⟨z, hzc ▸ hc, hzy⟩
  obtain ⟨x, g⟩ := x
  obtain ⟨x', g'⟩ := x'
  obtain ⟨z, hz, rfl⟩ := hlift x hx
  obtain ⟨z', hz', rfl⟩ := hlift x' hx'
  have hd : ∀ μ, 2 * |z' μ - z μ| < ((sc * K : ℕ) : ℤ) := fun μ ↦ by
    have h := hsmall z' z hz' hz μ
    push_cast
    exact h
  have ht := pairTransport_seam_latticeProj (q := q) (α := αχ) hχ hd
  rw [hσ z hz g, hσ z' hz' g']
  refine ht.trans ?_
  linear_combination (-(latticeFermionSign (sc * K) z * latticeFermionSign (sc * K) z')) * hη

/-- **Route step B5b: the transport identity `hU` at the step** (QED3.tex 31a47c5 l.12826–12830,
the chain images of l.9371–9407 and the data of the output density l.10444–10454): for the
antiperiodic character `α_χ`, `K' ≥ 13` and every chain pair `(a, b)` of a small polymer `X`
(`smallPolymers (L K') L`, cubes of side `L^k M` on `(ℤ/L^k (L (M K')))³`), the level-`k + 1`
transport of `B' = 𝒜 + 𝒞 + A_{χ'}` (`χ' = L^{-1/2} α_χ`) at the charge `L^{1/2} q` is the level-`k`
transport of the scaled pair `ζ_L = connectionScale … (𝒜, 𝒞)` at the charge `q` times
`σ_X(a) σ_X(b)` (`σ = polymerLiftSign`). -/
theorem pairTransport_chamberStep_chainPair (L : ℕ) [NeZero L] (k M K' : ℕ) [NeZero M]
    [NeZero K'] (hK' : 13 ≤ K') {q : ℝ} {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) = -1)
    (𝒜 C : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ∈ smallPolymers (L * K') L)
    {a b : ChamberSite (L ^ k * (L * (M * K')))}
    (hab : IsChainPair (cubeWallGraph (Fin 3) (ZMod (L * K')))
      (fun v ↦ cubeIndex (L ^ k * M) (L * K') v.1)
      (cubeCentreSite (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)) X a b) :
    pairTransport ((L : ℝ) ^ (1 / 2 : ℝ) * q)
        (𝒜 + C + chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
        (siteCast (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring) a.1)
        (siteCast (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring) b.1) =
      pairTransport q ((connectionScale L (L ^ k) (M * K') (𝒜, C)).1 +
          (connectionScale L (L ^ k) (M * K') (𝒜, C)).2) a.1 b.1 *
        (polymerLiftSign (L ^ k * M) (L * K') X a * polymerLiftSign (L ^ k * M) (L * K') X b) := by
  have hK : 2 * (L + 2) ≤ L * K' := by
    have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    calc 2 * (L + 2) ≤ L * 13 := by omega
      _ ≤ L * K' := Nat.mul_le_mul_left L hK'
  rw [← filter_connectedPolymers_size_le, mem_filter, mem_connectedPolymers] at hX
  have hm := IsChainPair.cube_mem_and
    (cube := fun v : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') v.1)
    (ctr := cubeCentreSite (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring))
    (fun c w ↦ cubeIndex_cubeCentreSite
      (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring) c w) hab
  rw [pairTransport_add ((L : ℝ) ^ (1 / 2 : ℝ) * q) (𝒜 + C),
    pairTransport_connectionScale L (L ^ k) (M * K')
      (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring),
    pairTransport_chamberSeamField_scale L
      (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring),
    pairTransport_chamberSeamField_eq_polymerLiftSign_mul
      (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring) hK
      (fun ν ↦ hχ _) hX.1 hX.2 hm.1 hm.2.1]

/-- **Route step B5 at the data of the step, closed** (QED3.tex 31a47c5 l.12826–12830: "On
inserted fields adjustment changes no value: `ev R𝓔(X) = ev (R𝓔)^nat(X)`"): for the antiperiodic
character `α_χ`, `K' ≥ 13`, every family `E` (in particular `R𝓔`), selector `P`, every connected
polymer `X` of `𝒫_k = connectedPolymers (L K')` and every outgoing pair `(𝒜, 𝒞)`, the evaluation
`ev = pairMap (evalMatrix H δ') (evalMatrix H̄ δ̄') ∘ S_L` of the level-`k + 1` density (Hölder
quotients `δ'` of `B' = 𝒜 + 𝒞 + A_{χ'}` at the charge `L^{1/2} q`, block scaling
`chamberLegScaling`) does not see the adjustment `(·)^nat` of `E` on the small polymers
`smallPolymers (L K') L` with lane C9's chain images (`chamberChainImg` at the extraction signs
`polymerLiftSign`), read at `ζ_L = connectionScale … (𝒜, 𝒞)`: `map_adjustFamily_chamberChainImg`
with its premise `hU` proved (`pairTransport_chamberStep_chainPair`) and `σ² = 1`
(`polymerLiftSign_mul_self`). -/
theorem map_adjustFamily_chamberChainImg_chamberStep (L : ℕ) [NeZero L] (k M K' : ℕ) [NeZero M]
    [NeZero K'] (hK' : 13 ≤ K')
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {V : Type*} [Finite V] [LinearOrder V]
    (H Hb : Matrix (ChamberSite (L * L ^ k * (M * K')) × (Fin 2 ⊕ Fin 2)) V ℂ) {q : ℝ} (α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ} (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) = -1)
    (P : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Prop)
    [DecidablePred P]
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2 → ℂ))
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ∈ connectedPolymers (L * K'))
    (𝒜 C : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    ExteriorAlgebra.map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) (L * L ^ k * M)
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          (𝒜 + C + chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))
        (evalMatrix Hb (chamberPairQuotient L (k + 1) (L * L ^ k * M)
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          (-(𝒜 + C + chamberSeamField (L * L ^ k * (M * K'))
            ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))))
        (ExteriorAlgebra.map (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (adjustFamily P (smallPolymers (L * K') L)
            (fun X ζ ↦ chamberChainImg
              (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring) (L ^ k) q α
              (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
            E X (connectionScale L (L ^ k) (M * K') (𝒜, C)))) =
      ExteriorAlgebra.map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) (L * L ^ k * M)
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          (𝒜 + C + chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))
        (evalMatrix Hb (chamberPairQuotient L (k + 1) (L * L ^ k * M)
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          (-(𝒜 + C + chamberSeamField (L * L ^ k * (M * K'))
            ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))))
        (ExteriorAlgebra.map (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (E X (connectionScale L (L ^ k) (M * K') (𝒜, C)))) :=
  map_adjustFamily_chamberChainImg L k
    (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
    (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
    (show L ^ k * M ≤ L * L ^ k * M by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) H Hb q
    ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
    (𝒜 + C + chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
    (polymerLiftSign (L ^ k * M) (L * K')) (fun Y a ↦ polymerLiftSign_mul_self _ _ Y a) P
    (smallPolymers (L * K') L) E hX (connectionScale L (L ^ k) (M * K') (𝒜, C))
    (fun hXS _ _ _ hc ↦ pairTransport_chamberStep_chainPair L k M K' hK' hχ 𝒜 C hXS hc)

/-- **Witness of the hypotheses of the step's adjustment identity**: at every charge `q ≠ 0` the
antiperiodic character `α_χ = π / q` (`exists_antiperiodic_character_comp_right`) and `K' = 13`
satisfy them (the printed regime: `ℓ/(L M)` odd and at least `13`, l.10243). -/
theorem exists_chamberStepSeam_data {q : ℝ} (hq : q ≠ 0) :
    ∃ (K' : ℕ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ), 13 ≤ K' ∧ Odd K' ∧
      ∀ I, Complex.exp (Complex.I * q * αχ I) = -1 := by
  obtain ⟨α, hα, -⟩ := exists_antiperiodic_character_comp_right hq
  exact ⟨13, α, le_rfl, by decide, hα⟩

end Step

end AbelianGauge.Extraction
