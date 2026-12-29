/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CharacterParity
public import GibbsMeasure.Model.ChamberDirac.CentredCharacter
public import GibbsMeasure.Model.ChamberDirac.CentredDepth

/-!
# The boundary-character defect on FBM1's centred level-zero objects

QED3 (`QED3/QED3.tex` 31a47c5 l.6428–6431) runs FBM1's chamber analysis on the torus with any
unitary character, and prop:local-determinant-expansion asserts at fixed character
`δZ_k(A) / δZ_k(0) = exp (∑_X E^det_k(X, A))` for every `A ∈ G̃_k` (eq:local-determinant-quotient
l.8291–8292), with the source family of l.8259–8272, by way of `δZ_k(-A) = δZ_k(A)` (l.8384–8385).
`ChamberDirac/CharacterParity` refutes this on the carrier's cornered level-zero objects
(cornered obstruction). This file holds the paper-defect triple (Divergences
QED3-CHAR-EVENNESS, Codex rs97, RV9, RV23, RV24) on FBM1's centred objects (centred `L`-blocks and
phases, l.6884–6889, 7096–7125, `δZ_0 = det F₀`, l.7730–7735), with the character the centred seam
`B_χ = g* (seam α)`, `g = blockSymm 1 1 ⌊sc/2⌋`, and the witness fields in the source's STRICT
centred domain `G̃₀` (l.7215–7219) at the bound `e^{-1+ε} > 0`, all at level zero: the
counterexample, the negated printed sentences, and the corrected theorems of rs97 §4.

Scope of the defect: l.6428–6431 is a sentence of the propagator subsection; the false step is
carrying it into the fixed-character quotient l.8291–8292 and the determinant evenness
l.8384–8385. FBM1 (`QED3/OLD/Submanuscripts`) l.333–341 and l.1943–1944 fix antiperiodic
fermions for integration; neither they nor QED3 thm:main are refuted here.

## Main results

* Inputs: from `ChamberDirac/LatticeCovariance`, `pullback_blockSymm_one_one_add`,
  `pullback_blockSymm_one_one_const`, `pullback_blockSymm_one_one_neg_const` (the translation
  pullback is additive and fixes the constant directional fields); from
  `ChamberDirac/CentredTransport`, `det_levelZeroOperator_add_pullback_of_invariant`
  (`det F₀^c(A + g* C) = det F₀(A + C)` for a translation-invariant `A`); from
  `ChamberDirac/CentredCharacter`, `const_mem_centred_levelZero_domain` (the constant field lies
  in the strict centred `G̃₀`); from `ChamberDirac/ComplexLinkField`, `neg_const_linkField`.
* Counterexample: `finite_setOf_det_centred_levelZero_const_add_seam_eq` (`δZ^c(A + B_χ) =
  δZ^c(-A + B_χ)` for only finitely many masses);
  `exists_finite_not_fixedCharacter_quotient_centred`: the no-family obstruction at `A` and `-A`.
* Negated printed sentences: `exists_not_fixedCharacter_quotient_centred` (the quotient
  l.8291–8292 for the source family), `exists_det_centred_levelZero_neg_ne` (the evenness
  `δZ_k(-A) = δZ_k(A)` of l.8384–8385).
* Corrected theorems (rs97 §4): `det_centred_levelZero_neg_conj_star`
  (`det F₀^c(-T) = det F₀^c(T)`, `conj det F₀^c(T̄) = det F₀^c(T)` at every connection `T`);
  `det_centred_levelZero_conj_star_add_seam` (reality `conj δZ_θ(B̄) = δZ_θ(B)` at every
  character, charge relation `δZ_{-θ}(-B) = δZ_θ(B)`); `symmetrizedTerm_add_pullback_seam` (the
  total-connection `E^d` is rs97's `θ ↦ -θ` average (4.5), with its parity and reality (4.6));
  `symmetrizedTerm_centred_levelZero_add_seam_of_sq_eq_one` (at real characters `δZ_θ` is even
  and the fixed-character `E^d_χ` is the total-connection term) and
  `exists_chargeCeiling_centred_levelZero_quotient_of_sq_eq_one` (the printed quotient at the real
  characters, on the strict centred domain); `exp_mul_int_pi_div_sq_eq_one` witnesses the real
  characters. The general character's corrected quotient is
  `exists_chargeCeiling_centred_expansion_add_seam_forall_level` (`ChamberDirac/CentredDepth`).
* Generic inputs at their homes: `det_chamberDiracC_expLinkC_neg_add_smul_blockMeanUnits`,
  `conj_det_chamberDiracC_expLinkC_star_add_smul_blockMeanUnits`
  (`ChamberDirac/LocalDeterminantExpansion`), `star_pullback_blockSymm_one_one_ofReal`,
  `pullback_blockSymm_one_one_seam_neg` (`ChamberDirac/LatticeCovariance`).
* `source_geometry_admissible`: the source's geometry satisfies its hypotheses.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain ZMod EuclideanSpace
open LatticeGauge LatticeGauge.Abelian Parametrix SimpleGraph
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ}

section Assembly

/-- **The fixed-character quotient fails on FBM1's centred level-zero objects** (Divergences
QED3-CHAR-EVENNESS; the centred transport of `exists_finite_not_fixedCharacter_quotient`; the
no-family form from which `exists_not_fixedCharacter_quotient_centred` is derived): on the torus
`(ℤ/N)^3`, `N = L N'`, odd `L ≥ 3`, `N' ≥ 2`, centred translation `g = blockSymm 1 1 ⌊sc/2⌋` with
`L ∣ sc` and `sc / L` odd, FBM1's weights, `b_L = L⁻¹`, any `ρ > 0` and charge `e`, a seam character
with `χ₁ = χ₂ = 1` on the centred fundamental domain, `B_χ = g* (seam α)`, and a constant field
`a₀` along `0` with total phases `e^{i e (α {0} ± N a₀)} = ±1`: outside a finite set of masses
`m > 0`, with `δZ^c = det F₀^c` FBM1's centred level-zero determinant (centred `L`-blocks and
phases, QED3.tex 31a47c5 l.6884–6889, 7096–7125, 7730–7735), no family `Ẽ` of local terms over
any finite set of polymers satisfies the fixed-character quotient
`δZ^c(B + B_χ) / δZ^c(B_χ) = exp (∑_X (E^d_χ(X, B) - E^d_χ(X, 0)))` (l.8291–8292, `E^d_χ` the
four-term average of `Ẽ(X, · + B_χ)`, l.8268–8272) at both `B = A` and `B = -A`.
Proof: `A` is translation invariant, so `A + B_χ = g* (A + seam α)` and
`δZ^c(± A + B_χ) = δZ(± A + seam α)` (`det_levelZeroOperator_add_pullback_of_invariant`); the
cornered determinants differ outside a finite set (`finite_setOf_det_levelZero_const_add_seam_eq`);
then `not_div_eq_exp_symmetrizedTerm_of_ne`. -/
theorem exists_finite_not_fixedCharacter_quotient_centred {L N' sc : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (hL3 : 3 ≤ L) (hN' : 2 ≤ N') (hdvd : L ∣ sc) (hodd : Odd (sc / L)) {ρ : ℝ}
    (hρ : 0 < ρ) (e a₀ : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (hα : ∀ ν, ν ≠ 0 → Complex.exp (Complex.I * e * α (Set.powersetCard.ofSingleton ν)) = 1)
    (hp : Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
      (L ^ 0 * (L * N') : ℕ) * a₀)) = 1)
    (hm' : Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
      (L ^ 0 * (L * N') : ℕ) * -a₀)) = -1) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ m : ℝ, 0 < m → m ∉ S → ∀ {ι : Type} (P : Finset ι)
      (Et : ι → (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ),
      let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))
      let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
      let A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0
      let δZc : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun C ↦
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e C) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) C)).det
      ¬(δZc (A + Bχ) / δZc Bχ = Complex.exp (∑ X ∈ P,
          (symmetrizedTerm (fun B ↦ Et X (B + Bχ)) A - symmetrizedTerm (fun B ↦ Et X (B + Bχ)) 0)) ∧
        δZc (-A + Bχ) / δZc Bχ = Complex.exp (∑ X ∈ P,
          (symmetrizedTerm (fun B ↦ Et X (B + Bχ)) (-A) -
            symmetrizedTerm (fun B ↦ Et X (B + Bχ)) 0))) := by
  refine ⟨_, finite_setOf_det_levelZero_const_add_seam_eq hL3 hN' hρ e a₀ α hα hp hm',
    fun m hm hS ι P Et ↦ ?_⟩
  intro ψ Bχ A δZc
  refine not_div_eq_exp_symmetrizedTerm_of_ne P Et δZc fun h ↦ hS ⟨hm, ?_⟩
  have h1 := det_levelZeroOperator_add_pullback_of_invariant hL hdvd hodd
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (((L : ℝ)⁻¹ : ℝ) : ℂ)
    (fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0)
    (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
    (pullback_blockSymm_one_one_const _ _)
  have h2 := det_levelZeroOperator_add_pullback_of_invariant hL hdvd hodd
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (((L : ℝ)⁻¹ : ℝ) : ℂ)
    (-fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0)
    (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
    (pullback_blockSymm_one_one_neg_const _ _)
  exact h1.symm.trans (h.trans h2)

/-- **Negation of the printed sentence** (Divergences QED3-CHAR-EVENNESS; QED3.tex 31a47c5
l.6428–6431 extend the chamber analysis to any unitary character, and
prop:local-determinant-expansion asserts at fixed character, for every `A ∈ G̃_k`,
`δZ_k(A) / δZ_k(0) = exp (∑_X E^det_k(X, A))`, eq:local-determinant-quotient l.8291–8292, with
the source family of l.8259–8272: `Ẽ_0(X, ·)` from the constructed polymer propagators,
`E^d_0(X, ·)` its four-term average over `A ↦ -A`, `A ↦ Ā` at the fixed character and
`E^det_0 = E^d_0(X, ·) - E^d_0(X, 0)`). At level zero on FBM1's centred objects: for every odd
`L ≥ 3` (the source's odd `L ≥ 5`, l.6878), every `sc` with `L ∣ sc` and `sc / L` odd (the source's
`M = L^j`, `j ≥ 1`), every `N'` with `11 sc + 2 ≤ L N'` (the source's `ℓ / (L M) ≥ 13`,
l.7208–7210), every `K`, every `ρ > 0` (the source's `0 < ρ < 1`, l.6426), every charge `e > 0`
(the source's `0 < e_0 ≤ ē₀`, l.6879–6880) and every `ε`, there are a mass `0 < m ≤ 1` (the
source's range, l.7444–7447), a character `χ_ν = e^{i e α {ν}}` (`θ = (π/2, π, π)`,
`exp_seam_pi_div_two`) and a connection `B` in the source's STRICT centred domain `G̃₀` at the
bound `e^{-1+ε} > 0` (l.7215–7219: `B = A₀ + A₁`, `A₀` real, `‖A₁‖_∞ < e^{-1+ε}`, and on the
`11 M` enlargement of every centred `M`-cube `A₀ = B₀ + dλ`, `‖B₀‖_∞ < e^{-1+ε}`) at which the
fixed-character quotient fails for the source family: FBM1's centred
`F₀^c(C) = D_{e^{i e C}} + m + L⁻¹ Π^c_L(C)` (centred `L`-blocks and phases, l.6884–6889,
7096–7125, `δZ_0 = det F₀`, l.7730–7735), the centred polymer propagators `K^c(Z, y, C)`, the
level-zero term `Ẽ^c(Z, C) = localDeterminantZero (F₀^c C) (1 ⊗ S) (K^c(Z, ·, C))`,
`S = fromBlocks 0 1 1 0`, over the connected polymers `𝒫`, the character as the centred seam
`B_χ = g* (seam α)`, `g = blockSymm 1 1 ⌊sc/2⌋`, so `δZ_χ(B) = det F₀^c(B + B_χ)` and
`Ẽ_χ(X, B) = Ẽ^c(X, B + B_χ)` (the same source family as
`exists_chargeCeiling_centred_expansion_add_seam_forall_level`). The witness `B` is `A` or `-A`, `A`
the constant field `π / (2 e N)` along `0` (`exists_finite_not_fixedCharacter_quotient_centred`,
`const_mem_centred_levelZero_domain`); a finite exceptional set of masses cannot cover `(0, 1]`. The
source data satisfy the hypotheses (`source_geometry_admissible`). Scope: l.6428–6431 is a
propagator sentence; FBM1 (`QED3/OLD/Submanuscripts`) l.333–341, l.1943–1944 (antiperiodic
integration) and QED3 thm:main are not refuted. -/
theorem exists_not_fixedCharacter_quotient_centred {L N' sc K : ℕ} [NeZero L] [NeZero N']
    [NeZero K] (hL : Odd L) (hL3 : 3 ≤ L) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hwrap : 11 * sc + 2 ≤ L ^ 0 * (L * N')) {ρ : ℝ} (hρ : 0 < ρ) {e : ℝ} (he : 0 < e) (ε : ℝ) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∃ α : Set.powersetCard (Fin 3) 1 → ℝ,
      let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))
      let Φ : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
          ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
        (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
          1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
      let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
      let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) C)
      let Kc : Finset (Fin 3 → ZMod K) → ℝ →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun Z y C ↦ (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ 0 * (L * N')))
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
            (L : ℝ)⁻¹ sc (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
              ((ψ.pullbackEquiv ℂ 1).symm C))
            (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
      let Et : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
        localDeterminantZero (F₀c C) (1 ⊗ₖ fromBlocks 0 1 1 0) (fun y ↦ Kc Z y C)
      let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
      ∃ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
        (∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ,
          (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
          (∀ l, ‖A₁ l‖ < e ^ (-1 + ε)) ∧ ∀ k : Fin 3 → ZMod K,
            ∃ lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ,
            ∀ (y : Fin 3 → ZMod (L ^ 0 * (L * N'))) (μ : Fin 3),
              ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
                11 * (sc : ℝ) / 2 →
              ‖fun σ ↦ ((y + Pi.single μ 1 : Fin 3 → ZMod (L ^ 0 * (L * N'))) σ -
                ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
                  11 * (sc : ℝ) / 2 →
              ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < e ^ (-1 + ε)) ∧
        ¬((F₀c (B + Bχ)).det / (F₀c Bχ).det = Complex.exp (∑ X ∈ Pk,
          (symmetrizedTerm (fun C ↦ Et X (C + Bχ)) B -
            symmetrizedTerm (fun C ↦ Et X (C + Bχ)) 0))) := by
  have hsc0 : 0 < sc := by
    rcases Nat.eq_zero_or_pos sc with h | h
    · have h2 := Nat.odd_iff.1 hodd
      rw [h, Nat.zero_div] at h2
      omega
    · exact h
  have hN' : 2 ≤ N' := by
    have hLsc : L ≤ sc := Nat.le_of_dvd hsc0 hdvd
    by_contra h
    have h1 : L * N' ≤ L * 1 := Nat.mul_le_mul_left L (by omega)
    rw [pow_zero, one_mul] at hwrap
    omega
  have hN0 : L ^ 0 * (L * N') ≠ 0 := NeZero.ne _
  obtain ⟨hα, hp, hm'⟩ := exp_seam_pi_div_two hN0 he.ne'
  obtain ⟨S, hS, H⟩ := exists_finite_not_fixedCharacter_quotient_centred (sc := sc) hL hL3 hN'
    hdvd hodd hρ e (Real.pi / (2 * e * ((L ^ 0 * (L * N') : ℕ) : ℝ)))
    (fun I ↦ if (0 : Fin 3) ∈ (I : Finset (Fin 3)) then (Real.pi / 2 + Real.pi) / e
      else (Real.pi + Real.pi) / e) hα hp hm'
  obtain ⟨m, ⟨hm0, hm1⟩, hmS⟩ := ((Set.Ioc_infinite (zero_lt_one' ℝ)).sdiff hS).nonempty
  refine ⟨m, hm0, hm1, fun I ↦ if (0 : Fin 3) ∈ (I : Finset (Fin 3))
      then (Real.pi / 2 + Real.pi) / e else (Real.pi + Real.pi) / e, ?_⟩
  intro ψ Φ Bχ F₀c Kc Et Pk
  have H' := H m hm0 hmS Pk Et
  have ht : 0 < e ^ (-1 + ε) := Real.rpow_pos_of_pos he _
  set a₀ : ℝ := Real.pi / (2 * e * ((L ^ 0 * (L * N') : ℕ) : ℝ)) with ha₀
  set A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
    fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0 with hA
  by_cases hI : (F₀c (A + Bχ)).det / (F₀c Bχ).det = Complex.exp (∑ X ∈ Pk,
      (symmetrizedTerm (fun C ↦ Et X (C + Bχ)) A - symmetrizedTerm (fun C ↦ Et X (C + Bχ)) 0))
  · refine ⟨-A, ?_, fun hI' ↦ H' ⟨hI, hI'⟩⟩
    have hnegA : -A = fun b ↦ if (linkEquiv.symm b).2 = 0 then ((-a₀ : ℝ) : ℂ) else 0 :=
      (neg_const_linkField (a₀ : ℂ)).trans (by rw [Complex.ofReal_neg])
    rw [hnegA]
    exact const_mem_centred_levelZero_domain hwrap ht (-a₀)
  · exact ⟨A, const_mem_centred_levelZero_domain hwrap ht a₀, hI⟩

/-- **The source's level-zero geometry satisfies the hypotheses** of
`exists_not_fixedCharacter_quotient_centred` and of
`exists_chargeCeiling_centred_expansion_add_seam_forall_level` (QED3.tex 31a47c5 l.6878: odd
`L ≥ 5`; l.7208–7210: `M = L^j` with `M ≥ L²`, side `ℓ = L N'` with `ℓ / (L M)` odd and `≥ 13`;
at level zero `sc = M`, `N' = q M` and `K = ℓ / M = q L`). -/
theorem source_geometry_admissible {L j q : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (hj : 2 ≤ j)
    (hq : Odd q) (hq13 : 13 ≤ q) :
    3 ≤ L ∧ L ∣ L ^ j ∧ Odd (L ^ j / L) ∧ 11 * L ^ j + 2 ≤ L ^ 0 * (L * (q * L ^ j)) ∧
      L ^ j * (q * L) = L ^ 0 * (L * (q * L ^ j)) ∧ L * L ^ j ∣ L * (q * L ^ j) ∧
      Odd ((L * (q * L ^ j)) / (L * L ^ j)) ∧ 13 ≤ (L * (q * L ^ j)) / (L * L ^ j) := by
  have hL0 : 0 < L := by omega
  have hP : 1 ≤ L ^ j := Nat.one_le_pow _ _ hL0
  have hdiv : (L * (q * L ^ j)) / (L * L ^ j) = q :=
    Nat.div_eq_of_eq_mul_left (Nat.mul_pos hL0 (by omega)) (by ring)
  have h65 : 65 ≤ L * q := Nat.mul_le_mul hL5 hq13
  refine ⟨by omega, dvd_pow_self L (by omega), ?_, ?_, by ring, ⟨q, by ring⟩, by rwa [hdiv],
    by rw [hdiv]; exact hq13⟩
  · have h := Nat.pow_div (show 1 ≤ j by omega) hL0
    rw [pow_one] at h
    rw [h]
    exact hL.pow
  · have h1 : L ^ 0 * (L * (q * L ^ j)) = (L * q) * L ^ j := by ring
    rw [h1]
    nlinarith

end Assembly

section Certificate

/-- **The counterexample on FBM1's centred level-zero objects** (Divergences
QED3-CHAR-EVENNESS, Codex rs97 §3.2: `δZ_θ` is not even in `A`): in the setting of
`exists_finite_not_fixedCharacter_quotient_centred`, FBM1's centred level-zero determinant
`δZ^c = det F₀^c` (centred `L`-blocks and phases, QED3.tex 31a47c5 l.6884–6889, 7096–7125,
7730–7735) at the centred seam `B_χ = g* (seam α)` satisfies `δZ^c(A + B_χ) = δZ^c(-A + B_χ)`
for only finitely many masses `m > 0`. Proof: `A` is translation invariant, so
`δZ^c(± A + B_χ) = δZ(± A + seam α)` (`det_levelZeroOperator_add_pullback_of_invariant`), and
the cornered determinants agree for finitely many masses
(`finite_setOf_det_levelZero_const_add_seam_eq`). -/
theorem finite_setOf_det_centred_levelZero_const_add_seam_eq {L N' sc : ℕ} [NeZero L]
    [NeZero N'] (hL : Odd L) (hL3 : 3 ≤ L) (hN' : 2 ≤ N') (hdvd : L ∣ sc)
    (hodd : Odd (sc / L)) {ρ : ℝ} (hρ : 0 < ρ) (e a₀ : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (hα : ∀ ν, ν ≠ 0 → Complex.exp (Complex.I * e * α (Set.powersetCard.ofSingleton ν)) = 1)
    (hp : Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
      (L ^ 0 * (L * N') : ℕ) * a₀)) = 1)
    (hm' : Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
      (L ^ 0 * (L * N') : ℕ) * -a₀)) = -1) :
    let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single (L ^ 0 * (L * N')))
    let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
      pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
    let A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
      fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0
    {m : ℝ | 0 < m ∧
      (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e (A + Bχ)) +
        (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
            fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
            (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
            (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ 0 * (L * N'))
              ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
            (torusLift v.1 -
              (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) (A + Bχ))).det =
      (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e (-A + Bχ)) +
        (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
            fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
            (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
            (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ 0 * (L * N'))
              ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
            (torusLift v.1 -
              (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) (-A + Bχ))).det}.Finite := by
  intro ψ Bχ A
  refine (finite_setOf_det_levelZero_const_add_seam_eq hL3 hN' hρ e a₀ α hα hp hm').subset
    fun m hm ↦ ⟨hm.1, ?_⟩
  have h1 := det_levelZeroOperator_add_pullback_of_invariant hL hdvd hodd
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (((L : ℝ)⁻¹ : ℝ) : ℂ)
    (fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0)
    (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
    (pullback_blockSymm_one_one_const _ _)
  have h2 := det_levelZeroOperator_add_pullback_of_invariant hL hdvd hodd
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (((L : ℝ)⁻¹ : ℝ) : ℂ)
    (-fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0)
    (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
    (pullback_blockSymm_one_one_neg_const _ _)
  exact h1.symm.trans (hm.2.trans h2)

/-- **Negation of the printed evenness `δZ_k(-A) = δZ_k(A)`** (QED3.tex 31a47c5 l.8384–8385,
proof of prop:local-determinant-expansion, at the characters of l.6428–6431; Divergences
QED3-CHAR-EVENNESS, RV9: false at the arbitrary-character generality). At level zero on FBM1's
centred objects, in the setting of `exists_not_fixedCharacter_quotient_centred` (every odd
`L ≥ 3`, `L ∣ sc` with `sc / L` odd, `11 sc + 2 ≤ L N'`, every `K`, `ρ > 0`, `e > 0`, `ε`): there
are a mass `0 < m ≤ 1`, a character (`θ = (π/2, π, π)`, `exp_seam_pi_div_two`) and a connection
`B` in the source's STRICT centred domain `G̃₀` at the bound `e^{-1+ε}` (l.7215–7219) with
`δZ_θ(-B) ≠ δZ_θ(B)`, `δZ_θ(B) = det F₀^c(B + B_χ)`. The witness is the constant field
`π / (2 e N)` along `0` (`finite_setOf_det_centred_levelZero_const_add_seam_eq`,
`const_mem_centred_levelZero_domain`). The other half of the printed line,
`δZ_k(A) = conj δZ_k(Ā)`, is TRUE at every character (`det_centred_levelZero_conj_star_add_seam`);
evenness holds at the real characters (`symmetrizedTerm_centred_levelZero_add_seam_of_sq_eq_one`,
first conjunct). -/
theorem exists_det_centred_levelZero_neg_ne {L N' sc K : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (hL3 : 3 ≤ L) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hwrap : 11 * sc + 2 ≤ L ^ 0 * (L * N')) {ρ : ℝ} (hρ : 0 < ρ) {e : ℝ} (he : 0 < e) (ε : ℝ) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∃ α : Set.powersetCard (Fin 3) 1 → ℝ,
      let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))
      let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
      let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) C)
      ∃ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
        (∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ,
          (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
          (∀ l, ‖A₁ l‖ < e ^ (-1 + ε)) ∧ ∀ k : Fin 3 → ZMod K,
            ∃ lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ,
            ∀ (y : Fin 3 → ZMod (L ^ 0 * (L * N'))) (μ : Fin 3),
              ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
                11 * (sc : ℝ) / 2 →
              ‖fun σ ↦ ((y + Pi.single μ 1 : Fin 3 → ZMod (L ^ 0 * (L * N'))) σ -
                ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
                  11 * (sc : ℝ) / 2 →
              ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < e ^ (-1 + ε)) ∧
        (F₀c (-B + Bχ)).det ≠ (F₀c (B + Bχ)).det := by
  have hsc0 : 0 < sc := by
    rcases Nat.eq_zero_or_pos sc with h | h
    · have h2 := Nat.odd_iff.1 hodd
      rw [h, Nat.zero_div] at h2
      omega
    · exact h
  have hN' : 2 ≤ N' := by
    have hLsc : L ≤ sc := Nat.le_of_dvd hsc0 hdvd
    by_contra h
    have h1 : L * N' ≤ L * 1 := Nat.mul_le_mul_left L (by omega)
    rw [pow_zero, one_mul] at hwrap
    omega
  have hN0 : L ^ 0 * (L * N') ≠ 0 := NeZero.ne _
  obtain ⟨hα, hp, hm'⟩ := exp_seam_pi_div_two hN0 he.ne'
  have hS := finite_setOf_det_centred_levelZero_const_add_seam_eq (sc := sc) hL hL3 hN' hdvd hodd
    hρ e (Real.pi / (2 * e * ((L ^ 0 * (L * N') : ℕ) : ℝ)))
    (fun I ↦ if (0 : Fin 3) ∈ (I : Finset (Fin 3)) then (Real.pi / 2 + Real.pi) / e
      else (Real.pi + Real.pi) / e) hα hp hm'
  obtain ⟨m, ⟨hm0, hm1⟩, hmS⟩ := ((Set.Ioc_infinite (zero_lt_one' ℝ)).sdiff hS).nonempty
  refine ⟨m, hm0, hm1, fun I ↦ if (0 : Fin 3) ∈ (I : Finset (Fin 3))
      then (Real.pi / 2 + Real.pi) / e else (Real.pi + Real.pi) / e, ?_⟩
  intro ψ Bχ F₀c
  have ht : 0 < e ^ (-1 + ε) := Real.rpow_pos_of_pos he _
  exact ⟨fun b ↦ if (linkEquiv.symm b).2 = 0
      then ((Real.pi / (2 * e * ((L ^ 0 * (L * N') : ℕ) : ℝ)) : ℝ) : ℂ) else 0,
    const_mem_centred_levelZero_domain (K := K) hwrap ht _, fun h ↦ hmS ⟨hm0, h.symm⟩⟩

end Certificate

section Corrected

/-! ### The corrected theorems (Codex rs97 §4) on FBM1's centred level-zero objects -/

/-- **Charge conjugation and reality of FBM1's centred level-zero determinant** (Codex rs97
(2.5) at `k = 0`; QED3.tex 31a47c5 l.8384–8385 read at the TOTAL connection): for every complex
connection `T`, FBM1's centred `F₀^c(T) = D_{e^{i e T}} + m + L⁻¹ Π^c_L(T)` (centred `L`-blocks
and phases, l.6884–6889, 7096–7125, `δZ_0 = det F₀`, l.7730–7735) satisfies
`det F₀^c(-T) = det F₀^c(T)` and `conj det F₀^c(T̄) = det F₀^c(T)`, at every `ρ`, `m`, `e`
(no domain hypothesis). FBM1's `𝖢`, `ϰ` from `exists_chargeConjugation_fromBlocks_pauli`; the
centred phase map is odd and real (`LinearMap.complexExtend_star`). -/
theorem det_centred_levelZero_neg_conj_star {L N' : ℕ} [NeZero L] [NeZero N'] (ρ m e : ℝ) :
    let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
        Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
            fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
            (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
            (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ 0 * (L * N'))
              ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
            (torusLift v.1 -
              (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) C)
    ∀ T : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      (F₀c (-T)).det = (F₀c T).det ∧ starRingEnd ℂ (F₀c (star T)).det = (F₀c T).det := by
  intro F₀c T
  obtain ⟨V, V', W, W', hV, hγV, -, hW, hγW, -⟩ := exists_chargeConjugation_fromBlocks_pauli
  refine ⟨det_chamberDiracC_expLinkC_neg_add_smul_blockMeanUnits _ _ _ _ _ _ hV hγV _ _ _
    (fun D ↦ ?_) T, conj_det_chamberDiracC_expLinkC_star_add_smul_blockMeanUnits _ _ _ _ _ _
    hV hγV hW hγW _ _ _ (fun D ↦ ?_) T⟩
  · funext v
    exact map_neg _ (latticeLinkField D)
  · funext v
    exact LinearMap.complexExtend_star _ (latticeLinkField D)

/-- **Reality at every unitary character and the charge relation** (the CORRECTED form of the
printed line `δZ_k(-A) = δZ_k(A) = conj δZ_k(Ā)`, QED3.tex 31a47c5 l.8384–8385, at `k = 0` on
FBM1's centred objects, after a counterexample: Divergences QED3-CHAR-EVENNESS, Codex rs97
(2.5)): at the character `χ = e^{i e α}`, `B_χ = g* (seam α)` (real), and
`δZ_θ(B) = det F₀^c(B + B_χ)`, for every connection `B`: `conj δZ_θ(B̄) = δZ_θ(B)` (the printed
reality, TRUE at every `θ`) and `δZ_{-θ}(-B) = δZ_θ(B)` (`B_{χ⁻¹} = g* (seam (-α)) = -B_χ`). The
printed `δZ_θ(-B) = δZ_θ(B)` holds at the real characters
(`symmetrizedTerm_centred_levelZero_add_seam_of_sq_eq_one`, first conjunct) and fails at
`θ = (π/2, π, π)` (`exists_det_centred_levelZero_neg_ne`). -/
theorem det_centred_levelZero_conj_star_add_seam {L N' sc : ℕ} [NeZero L] [NeZero N']
    (ρ m e : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) :
    let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single (L ^ 0 * (L * N')))
    let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
      pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
    let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
        Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
            fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
            (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
            (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ 0 * (L * N'))
              ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
            (torusLift v.1 -
              (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) C)
    starRingEnd ℂ (F₀c (star B + Bχ)).det = (F₀c (B + Bχ)).det ∧
      (F₀c (-B + pullback ψ.toFun ψ.dirs ψ.sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) (-α) b : ℝ) : ℂ))).det =
        (F₀c (B + Bχ)).det := by
  intro ψ Bχ F₀c
  have hT : ∀ T, (F₀c (-T)).det = (F₀c T).det ∧
      starRingEnd ℂ (F₀c (star T)).det = (F₀c T).det :=
    det_centred_levelZero_neg_conj_star (L := L) (N' := N') ρ m e
  have hS : star Bχ = Bχ := star_pullback_blockSymm_one_one_ofReal _ _
  have hn : pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
      (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) (-α) b : ℝ) : ℂ)) = -Bχ :=
    pullback_blockSymm_one_one_seam_neg _ α
  refine ⟨?_, ?_⟩
  · have h := (hT (B + Bχ)).2
    rwa [star_add, hS] at h
  · have h := (hT (B + Bχ)).1
    rwa [neg_add, ← hn] at h

/-- **The corrected local terms in rs97's `θ ↦ -θ` form** (Codex rs97 (4.5)–(4.6); the carrier's
total-connection `E^d`): for every function `Ẽ` of connections (e.g. the source family `Ẽ^c(X, ·)`
of `exists_chargeCeiling_centred_expansion_add_seam_forall_level`) and the centred seam
`B_χ(α) = g* (seam α)` on the torus `(ℤ/N)^3`, with `e_θ(B) = Ẽ(B + B_χ(α))`:
`symmetrizedTerm Ẽ (B + B_χ(α)) = ¼ (e_θ(B) + e_{-θ}(-B) + conj e_θ(B̄) + conj e_{-θ}(-B̄))`
(`E^cov_θ(B)`), `E^cov_{-θ}(-B) = E^cov_θ(B)` and `conj E^cov_θ(B̄) = E^cov_θ(B)`. So the
corrected quotient of `exists_chargeCeiling_centred_expansion_add_seam_forall_level`,
normalized at `B_χ` (`E^cov_θ(0)`), is rs97's (4.6). -/
theorem symmetrizedTerm_add_pullback_seam {N sc : ℕ} (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (Et : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) → ℂ)
    (B : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) :
    let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single N)
    let Bχ : (Set.powersetCard (Fin 3) 1 → ℝ) → CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ :=
      fun α' ↦ pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast N (Pi.single μ 1)) 1
        fun b ↦ ((seam (n := fun _ ↦ N) α' b : ℝ) : ℂ)
    symmetrizedTerm Et (B + Bχ α) = fourTermMean (Et (B + Bχ α)) (Et (-B + Bχ (-α)))
        (Et (star B + Bχ α)) (Et (-star B + Bχ (-α))) ∧
      symmetrizedTerm Et (-B + Bχ (-α)) = symmetrizedTerm Et (B + Bχ α) ∧
      starRingEnd ℂ (symmetrizedTerm Et (star B + Bχ α)) = symmetrizedTerm Et (B + Bχ α) := by
  intro ψ Bχ
  have hS : star (Bχ α) = Bχ α := star_pullback_blockSymm_one_one_ofReal _ _
  have hn : Bχ (-α) = -Bχ α := pullback_blockSymm_one_one_seam_neg _ α
  have hs : star B + Bχ α = star (B + Bχ α) := by rw [star_add, hS]
  refine ⟨?_, ?_, ?_⟩
  · simp only [symmetrizedTerm, hn, star_add, hS, neg_add]
  · rw [hn, ← neg_add, symmetrizedTerm_neg]
  · rw [hs, conj_symmetrizedTerm_star]

end Corrected

section RealCharacter

/-- **Witness for the real-character hypothesis**: the source's real characters
`θ_ν ∈ {0, π}` (QED3.tex 31a47c5 l.6428–6430, `f(c + R e_μ) = -e^{i θ_μ} f(c)`; the carrier's
`χ_ν = e^{i e α {ν}}`) are the seams `α I = b I π / e` with integers `b I`, at every charge
`e ≠ 0`; they satisfy `e^{2 i e α I} = 1`, the hypothesis of
`symmetrizedTerm_centred_levelZero_add_seam_of_sq_eq_one` and
`exists_chargeCeiling_centred_levelZero_quotient_of_sq_eq_one`. -/
theorem exp_mul_int_pi_div_sq_eq_one {e : ℝ} (he : e ≠ 0) (b : Set.powersetCard (Fin 3) 1 → ℤ)
    (I : Set.powersetCard (Fin 3) 1) :
    Complex.exp (Complex.I * e * ((b I : ℝ) * Real.pi / e : ℝ)) ^ 2 = 1 := by
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  rw [← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (Complex.I * e * ((b I : ℝ) * Real.pi / e : ℝ)) =
      ((b I : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (b I)

/-- **At a real character the source's fixed-character `E^d_χ` is the total-connection term, and
`δZ_θ` is even** (the CORRECTED theorem at the real characters, Codex rs97 §4.2, after a
counterexample: Divergences QED3-CHAR-EVENNESS; WEAKER than the printed arbitrary-character
sentence, QED3.tex 31a47c5 l.6428–6431): at level zero on FBM1's centred objects (the lets of
`exists_chargeCeiling_centred_expansion_add_seam_forall_level`), if `χ_ν = e^{i e α {ν}} = ±1`
(`e^{2 i e α I} = 1`, `θ_ν ∈ {0, π}`), then for every connection `B`,
`δZ_θ(-B) = δZ_θ(B)` (`δZ_θ(B) = det F₀^c(B + B_χ)`, l.8384–8385), and for every polymer `Z`
the source's four-term average at the fixed character (l.8268–8272) is the carrier's
total-connection term: `symmetrizedTerm (Ẽ^c(Z, · + B_χ)) B = symmetrizedTerm Ẽ^c(Z, ·) (B + B_χ)`.
Proof: `F₀^c` and the centred propagators do not see `2 B_χ` (`(g*)⁻¹ B_χ = seam α`,
`submatrix_levelZeroOperator_translate_half`, `expLinkC_add_seam_add_seam`,
`nestedPhaseMap_seam_eq_zero`), so `symmetrizedTerm_comp_add` applies; evenness is
`det_centred_levelZero_neg_conj_star` at `-(B + B_χ) + 2 B_χ = -B + B_χ`. -/
theorem symmetrizedTerm_centred_levelZero_add_seam_of_sq_eq_one {L N' sc K : ℕ} [NeZero L]
    [NeZero N'] [NeZero K] (hL : Odd L) (hdvd : L ∣ sc) (hodd : Odd (sc / L)) (ρ m e : ℝ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (hχ : ∀ I, Complex.exp (Complex.I * e * α I) ^ 2 = 1) :
    let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single (L ^ 0 * (L * N')))
    let Φ : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
        ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
      (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
        1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
    let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
      pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
    let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
        Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
            fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
            (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
            (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ 0 * (L * N'))
              ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
            (torusLift v.1 -
              (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) C)
    let Kc : Finset (Fin 3 → ZMod K) → ℝ →
        (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
        Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun Z y C ↦ (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ 0 * (L * N')))
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
          (L : ℝ)⁻¹ sc (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
          (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            ((ψ.pullbackEquiv ℂ 1).symm C))
          (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
    let Et : Finset (Fin 3 → ZMod K) →
        (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
      localDeterminantZero (F₀c C) (1 ⊗ₖ fromBlocks 0 1 1 0) (fun y ↦ Kc Z y C)
    (∀ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      (F₀c (-B + Bχ)).det = (F₀c (B + Bχ)).det) ∧
    ∀ (Z : Finset (Fin 3 → ZMod K))
      (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
      symmetrizedTerm (fun C ↦ Et Z (C + Bχ)) B = symmetrizedTerm (Et Z) (B + Bχ) := by
  intro ψ Φ Bχ F₀c Kc Et
  have hT : ∀ T, (F₀c (-T)).det = (F₀c T).det ∧
      starRingEnd ℂ (F₀c (star T)).det = (F₀c T).det :=
    det_centred_levelZero_neg_conj_star (L := L) (N' := N') ρ m e
  have hS : star Bχ = Bχ := star_pullback_blockSymm_one_one_ofReal _ _
  have hlink := expLinkC_add_seam_add_seam e α hχ
    (K := L ^ 0 * (L * N'))
  have hphase : ∀ D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
        (D + (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) =
        expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) D := fun D ↦ by
    have hτ : nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift
        (D + (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) =
        nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift D := by
      rw [map_add, map_add, nestedPhaseMap_seam_eq_zero (NeZero.pos L) (by simp) α, add_zero,
        add_zero]
    funext v
    exact Units.ext (by rw [coe_expPhaseC, coe_expPhaseC, hτ])
  have hF : ∀ C, F₀c (C + Bχ + Bχ) = F₀c C := fun C ↦ by
    obtain ⟨A, rfl⟩ := (ψ.pullbackEquiv ℂ 1).surjective C
    have e1 := submatrix_levelZeroOperator_translate_half hL hdvd hodd
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (((L : ℝ)⁻¹ : ℝ) : ℂ)
      (A + (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) +
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
    have e2 := submatrix_levelZeroOperator_translate_half hL hdvd hodd
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (((L : ℝ)⁻¹ : ℝ) : ℂ) A
    rw [hlink, hphase, pullback_blockSymm_one_one_add, pullback_blockSymm_one_one_add] at e1
    exact e1.symm.trans e2
  have hB : (ψ.pullbackEquiv ℂ 1).symm Bχ =
      fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ) :=
    (ψ.pullbackEquiv ℂ 1).symm_apply_apply _
  have hsymm : ∀ C, (ψ.pullbackEquiv ℂ 1).symm (C + Bχ + Bχ) =
      (ψ.pullbackEquiv ℂ 1).symm C +
        (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) +
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ) := fun C ↦ by
    rw [map_add, map_add, hB]
  have hK : ∀ Z y C, Kc Z y (C + Bχ + Bχ) = Kc Z y C := fun Z y C ↦ by
    simp only [Kc, hsymm, hlink, hphase]
  have hE : ∀ Z C, Et Z (C + Bχ + Bχ) = Et Z C := fun Z C ↦ by
    simp only [Et, hF, hK]
  refine ⟨fun B ↦ ?_, fun Z B ↦ symmetrizedTerm_comp_add hS (hE Z) B⟩
  rw [← (hT (B + Bχ)).1, ← hF (-(B + Bχ)), show -(B + Bχ) + Bχ + Bχ = -B + Bχ by abel]

/-- **The printed quotient at the real characters** (the CORRECTED theorem, Codex rs97 §4.2,
after a counterexample: Divergences QED3-CHAR-EVENNESS; WEAKER than the printed
arbitrary-character sentence QED3.tex 31a47c5 l.6428–6431 carried into
eq:local-determinant-quotient l.8291–8292: the restriction is to `θ_ν ∈ {0, π}`; rs97 §4.2's
argument that no larger character class works is not formalized). At level zero on FBM1's
centred objects with the constants of `exists_chargeCeiling_centred_expansion_add_seam_forall_level`
at `κ = 0` (`a'` FBM1's admissible `a'`, every `κ_w ≥ 2`, threshold `M ≥ M_F(a', C_V, κ_w)`,
eq:constants-M), for every `B` in the
source's STRICT centred domain `G̃₀` at the bound `e^{-1+ε}` and every real character
`χ_ν = e^{i e α {ν}} = ±1`: `δZ_θ(B) / δZ_θ(0) = exp (∑_{X ∈ 𝒫} (E^d_χ(X, B) - E^d_χ(X, 0)))`
with the source's fixed-character `E^d_χ(X, B) = symmetrizedTerm (Ẽ^c(X, · + B_χ)) B`
(l.8268–8272) and the source family `Ẽ^c` of l.8264–8267, and `δZ_θ(-B) = δZ_θ(B)`
(`δZ_θ(B) = det F₀^c(B + B_χ)`). At `θ = (π/2, π, π)` the quotient fails
(`exists_not_fixedCharacter_quotient_centred`). Proof: the corrected total-connection quotient of
`exists_chargeCeiling_centred_expansion_add_seam_forall_level` and
`symmetrizedTerm_centred_levelZero_add_seam_of_sq_eq_one`. -/
theorem exists_chargeCeiling_centred_levelZero_quotient_of_sq_eq_one (ρ : ℝ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧
      (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κw : ℝ, 2 ≤ κw → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' κw ≤ (sc : ℝ) →
      L * sc ∣ L * N' → Odd ((L * N') / (L * sc)) → 13 ≤ (L * N') / (L * sc) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      (∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ,
        (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
        (∀ l, ‖A₁ l‖ < e ^ (-1 + ε)) ∧ ∀ k : Fin 3 → ZMod K,
          ∃ lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ,
          ∀ (y : Fin 3 → ZMod (L ^ 0 * (L * N'))) (μ : Fin 3),
            ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
              11 * (sc : ℝ) / 2 →
            ‖fun σ ↦ ((y + Pi.single μ 1 : Fin 3 → ZMod (L ^ 0 * (L * N'))) σ -
              ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
                11 * (sc : ℝ) / 2 →
            ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < e ^ (-1 + ε)) →
      ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * α I) ^ 2 = 1) →
      let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))
      let Φ : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
          ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
        (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
          1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
      let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
      let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) C)
      let Kc : Finset (Fin 3 → ZMod K) → ℝ →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun Z y C ↦ (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ 0 * (L * N')))
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
            (L : ℝ)⁻¹ sc (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
              ((ψ.pullbackEquiv ℂ 1).symm C))
            (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
      let Et : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
        localDeterminantZero (F₀c C) (1 ⊗ₖ fromBlocks 0 1 1 0) (fun y ↦ Kc Z y C)
      let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
      (F₀c (B + Bχ)).det / (F₀c Bχ).det = Complex.exp (∑ X ∈ Pk,
          (symmetrizedTerm (fun C ↦ Et X (C + Bχ)) B -
            symmetrizedTerm (fun C ↦ Et X (C + Bχ)) 0)) ∧
        (F₀c (-B + Bχ)).det = (F₀c (B + Bχ)).det := by
  obtain ⟨_, _, _, _, _, _, _, _, _, γd, _, a', _, hγd, ha', hrow, H⟩ :=
    exists_chargeCeiling_centred_expansion_add_seam_forall_level ρ hρ hρ1 L hL hL1 hε hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hrow, fun κw hκw ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H'⟩ := H 0 le_rfl κw (by linarith)
  refine ⟨ē₀, hē₀, fun N' _ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM hLM hoddM h13 e he he₀ B hB
    α hχ ↦ ?_⟩
  intro ψ Φ Bχ F₀c Kc Et Pk
  have hsym : (∀ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      (F₀c (-B + Bχ)).det = (F₀c (B + Bχ)).det) ∧
      ∀ (Z : Finset (Fin 3 → ZMod K))
        (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (fun C ↦ Et Z (C + Bχ)) B = symmetrizedTerm (Et Z) (B + Bχ) :=
    symmetrizedTerm_centred_levelZero_add_seam_of_sq_eq_one (N' := N') (sc := sc) (K := K) hL hdvd
      hodd ρ m e α hχ
  have hq : (F₀c (B + Bχ)).det / (F₀c Bχ).det = Complex.exp (∑ X ∈ Pk,
      (symmetrizedTerm (Et X) (B + Bχ) - symmetrizedTerm (Et X) Bχ)) :=
    ((H' (32 * a' * Real.exp (27 * κw)) 0 0 le_rfl le_rfl).1 N' m hm0 hm1 sc K hNK hdvd hodd hN3
      hsc hM hLM hoddM h13 e he he₀ B hB α).2.2.1
  refine ⟨hq.trans (congrArg Complex.exp (Finset.sum_congr rfl fun X _ ↦ ?_)), hsym.1 B⟩
  rw [hsym.2 X B, hsym.2 X 0, zero_add]

end RealCharacter

end AffineSignedPerm
