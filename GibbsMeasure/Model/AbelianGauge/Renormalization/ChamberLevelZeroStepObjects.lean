/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators

/-!
# The level-zero objects of the step: the photon field and the block phases

Two lemmas on carrier objects that the level-zero case of `thm:rgnl-current-step` reads (QED3.tex
31a47c5 l.12730–12741, "At level zero this formula integrates all `192 n_0` incoming pairs of
generators, with chamber measure `1/48`"); readings O1 and O2 of review RV115, section E. They are
not statements of the print: they identify the carrier's spelling of the level-zero data with the
printed objects. Nothing here states the level-zero exact or integrated identity.

* **O1, the photon field at level zero** (`chamberPhotonField_zero_eq_linkTransport`): the
  identity field maps of level zero (l.10630; `H_0^ph = 1`, `lineLandauMinimizer_zero`) make the
  level-zero photon field of a block field its relabelling `linkTransport` to the level-zero torus
  `T₀ = L^0 (L N)`; at the photon block field `A_0(ζ)` (`linkTransport_chamberBlockField_zero`)
  the level-zero density's field is the `k`-level typing's `chamberPhotonField` at `k = 0`.
  Witness: `chamberPhotonField_zero_ne_zero`.
* **O2, the block phases at level zero** (`coe_chamberStepBlockPhase_zero`): the one-step block
  phase of the step at `k = 0` is the block transport `U_{B₀}(z', z) = e^{i q τB₀(z', z)}` of the
  print (l.7106–7118, l.7640–7643 at `η_0 = 1`): `τ` the six-path average of the bond sums from
  the centre `z'` of the `L`-block of `z` to `z` itself, at `B₀ = A_0^min(A') + 𝒞'_L + A_χ`. It is
  a function of the photon site only, so the chamber phase `x ↦ χ₀(x.1)` does not read the chamber
  label (l.7123: at `k = 0` only `Π_L = J Qᵀ(-A) Q(A) J*` is used).
* **O2, the kernel of the level-zero average** (`blockAverageUnits_chamberSite_siteCast_apply`):
  averaging over the chamber sites of the `L`-blocks of `(ℤ/T)³`, `T = L N`, with the phases of
  their photon sites has the entries `χ(v) / (48 L³)` on the block
  (`card_filter_chamberSite_torusBlockIndex_siteCast`: `L³ · 48` chamber sites per block); it is
  `Q(χ) J*` (`blockAverageUnits_chamberSite_eq_mul`), the printed `𝒜_0 = Q(B) J*`
  (l.10252–10258; the cluster count `48/48 = 1`, l.10283–10285). Witness:
  `blockAverageUnits_chamberSite_siteCast_apply_ne_zero`.

## References

* QED3.tex 31a47c5: l.7100–7125 and l.7636–7652 (the phases), l.10236–10290 (the step operators),
  l.10574–10576 and l.10630 (the photon fields), l.12730–12741 (level zero).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian EuclideanSpace AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **A link field read through the cubical cells is itself**: the lattice link field of
`c ↦ B(equivCubicalCell⁻¹ c)` is `B`. -/
theorem latticeLinkField_comp_equivCubicalCell_symm {n : ℕ} {X : Type*} [AddCommGroup X]
    (B : LatticeLink X (Fin (n + 1)) → ℂ) :
    latticeLinkField (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) = B := by
  funext l
  exact congrArg B (LatticeLink.equivCubicalCell.symm_apply_apply l)

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

/-- **O1: the photon field at level zero is the relabelled block field** (QED3.tex 31a47c5
l.10630, identity field maps at `k = 0`; `H_0^ph = 1`, `lineLandauMinimizer_zero`; review RV115,
section E, O1): on the level-zero torus `T = L^0 N`, `chamberPhotonField L 0 N hT A` is the real
field `A` relabelled to `(ℤ/T)³` (`linkTransport`) and complexified. Not a statement of the print:
it identifies the carrier's two spellings of the level-zero photon field. -/
theorem chamberPhotonField_zero_eq_linkTransport {T : ℕ} [NeZero T] (hT : T = L ^ 0 * N)
    (h : N = T) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberPhotonField L 0 N hT A = fun l ↦ ((linkTransport h A l : ℝ) : ℂ) := by
  funext l
  change ((linkTransport _ (lineLandauMinimizer L N 0 A) l : ℝ) : ℂ) = _
  rw [lineLandauMinimizer_zero]
  rfl

/-- **O1 at the photon block field** (QED3.tex 31a47c5 eq:rg-step-photon-fields l.10574–10576 at
`k = 0`, l.10630): the level-zero density reads the photon block field `A_0(ζ) = A_0^min(A') +
Sq_0 ζ` on the level-zero torus `T₀ = L^0 (L N)` through `linkTransport`; that field is the
`k`-level typing's `chamberPhotonField L k (L N) rfl (chamberBlockField …)` at `k = 0`. -/
theorem linkTransport_chamberBlockField_zero {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ) (h : L * N = L ^ 0 * (L * N)) :
    (fun l ↦ ((linkTransport h (chamberBlockField L N 0 b A' ζ) l : ℝ) : ℂ)) =
      chamberPhotonField L 0 (L * N) rfl (chamberBlockField L N 0 b A' ζ) :=
  (chamberPhotonField_zero_eq_linkTransport L (L * N) rfl h _).symm

/-- **Witness for O1**: the level-zero photon field of a nonzero real field is nonzero. -/
theorem chamberPhotonField_zero_ne_zero {T : ℕ} [NeZero T] (hT : T = L ^ 0 * N)
    {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ} (hA : A ≠ 0) :
    chamberPhotonField L 0 N hT A ≠ 0 := by
  have h : N = T := by rw [hT, pow_zero, one_mul]
  rw [chamberPhotonField_zero_eq_linkTransport L N hT h A]
  intro h0
  apply hA
  apply (linkTransport h).injective
  rw [map_zero]
  funext l
  have hl := congrFun h0 l
  simpa using hl

/-- **O2: the block phase of the step at level zero is the block transport** (QED3.tex 31a47c5
l.7106–7118 and l.7640–7643 at `k = 0`, `η_0 = 1`: `U_A(z', z) = e^{i e_0 τA(z', z)}`, `τA` the
mean of the oriented bond sums in the six coordinate orders between the two unit sites; review
RV115, section E, O2): `chamberStepBlockPhase L 0 N q α_χ A' C'` at a unit site `z` of
`(ℤ/L N)³` is `e^{i q τB₀(z', z)}`, `z'` the centre of the `L`-block of `z`, at the total
connection `B₀ = A_0^min(A') + 𝒞'_L + A_χ` with the real minimiser relabelled to the level-zero
torus (O1). It depends on the photon site only. Not a statement of the print: it identifies the
carrier's `χ₀` with the printed phase. -/
theorem coe_chamberStepBlockPhase_zero (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h : L * N = L ^ 0 * (L * N)) (z : Fin 3 → ZMod (L * N)) :
    (chamberStepBlockPhase L 0 N q αχ A' C' z : ℂ) = Complex.exp (Complex.I * q *
      (contourSumₗ (fun ν ↦ ZMod.torusCast (L ^ 0 * (L * N)) (Pi.single ν 1))
        (ZMod.torusCast (L ^ 0 * (L * N)) (blockCenter L (blockIndex L (ZMod.torusLift z))))
        (ZMod.torusLift z - blockCenter L (blockIndex L (ZMod.torusLift z)))).complexExtend
        ((fun l ↦ ((linkTransport h (chamberBlockMinimizer L N 0 A') l : ℝ) : ℂ)) +
          (Extraction.connectionScale L (L ^ 0) N (C', 0)).1 +
          chamberSeamField (L ^ 0 * (L * N)) αχ)) := by
  have h0 : blockCenter (L ^ 0) (ZMod.torusLift z) = ZMod.torusLift z := by
    funext μ
    simp [blockCenter]
  have h1 : blockCenter (ι := Fin 3) (L ^ (0 + 1)) = blockCenter L := by
    rw [zero_add, pow_one]
  rw [chamberStepBlockPhase, chamberPhotonField_zero_eq_linkTransport L (L * N) rfl h,
    chamberBlockPhase, coe_expPhaseC, coarseTransportMap_apply,
    latticeLinkField_comp_equivCubicalCell_symm, h0, h1]

/-- **The chamber sites of a block** (the normalisation of `𝒜_0 = Q(B) J*`, QED3.tex 31a47c5
l.10252–10258 and l.10283–10285: `L^{-3}` and the cluster mean `1/48`): on the level-zero torus
`T = L N`, each `L`-block holds `L³ · 48` chamber sites. -/
theorem card_filter_chamberSite_torusBlockIndex_siteCast {T : ℕ} [NeZero T] (hT : T = L * N)
    (y : Fin 3 → ZMod N) :
    #{v : ChamberSite T | torusBlockIndex L N (siteCast hT v.1) = y} = L ^ 3 * 48 := by
  rw [card_filter_chamber_eq (n := 2) (fun x : Fin 3 → ZMod T ↦ torusBlockIndex L N (siteCast hT x))
    (card_filter_torusBlockIndex_siteCast L hT) y, AbelianGauge.card_signedPerm_fin_three]

/-- **O2: the kernel of the level-zero average** (QED3.tex 31a47c5 l.10252–10258,
`𝒜_0(B) = Q(B) J*`; l.7648–7651 and l.10283–10285, the cluster mean `1/48`; review RV115,
section E, O2): the block average over the chamber sites of the `L`-blocks of `(ℤ/T)³`, `T = L N`,
with the phases `χ` of their photon sites, has the entry `χ(v) / (L³ · 48)` between a block and
a chamber site `v` of it with the same spin label, and `0` otherwise. At the step's phase
`χ = chamberStepBlockPhase L 0 N q α_χ A' C'` this is the printed kernel `U_{B₀}(z', z) / (48 L³)`
(`coe_chamberStepBlockPhase_zero`); as a product it is `Q(χ) J*`
(`blockAverageUnits_chamberSite_eq_mul`). -/
theorem blockAverageUnits_chamberSite_siteCast_apply {s : Type*} [DecidableEq s] {T : ℕ}
    [NeZero T] (hT : T = L * N) (χ : (Fin 3 → ZMod (L * N)) → ℂˣ) (a : (Fin 3 → ZMod N) × s)
    (b : ChamberSite T × s) :
    blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast hT v.1))
        (fun v ↦ χ (siteCast hT v.1)) a b =
      if torusBlockIndex L N (siteCast hT b.1.1) = a.1 ∧ b.2 = a.2 then
        (χ (siteCast hT b.1.1) : ℂ) * ((L ^ 3 * 48 : ℕ) : ℂ)⁻¹ else 0 := by
  rw [blockAverageUnits_apply, card_filter_chamberSite_torusBlockIndex_siteCast L N hT a.1]

/-- **Witness for O2**: the entry of the level-zero average between the block of a chamber site
and that site is nonzero. -/
theorem blockAverageUnits_chamberSite_siteCast_apply_ne_zero {s : Type*} [DecidableEq s]
    {T : ℕ} [NeZero T] (hT : T = L * N) (χ : (Fin 3 → ZMod (L * N)) → ℂˣ) (v : ChamberSite T)
    (σ : s) :
    blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast hT v.1))
        (fun v ↦ χ (siteCast hT v.1)) (torusBlockIndex L N (siteCast hT v.1), σ) (v, σ) ≠ 0 := by
  rw [blockAverageUnits_chamberSite_siteCast_apply L N hT χ]
  split_ifs with h
  · exact mul_ne_zero (Units.ne_zero _) (inv_ne_zero (Nat.cast_ne_zero.2
      (mul_ne_zero (pow_ne_zero 3 (NeZero.ne L)) (by norm_num))))
  · exact absurd ⟨rfl, rfl⟩ h

end AbelianGauge
