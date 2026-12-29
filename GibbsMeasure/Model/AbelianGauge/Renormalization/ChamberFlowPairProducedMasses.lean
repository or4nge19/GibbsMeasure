/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIntegratedStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationLogarithmReality

/-!
# The produced masses and vacua of the pair trajectory

QED3.tex 31a47c5 §RGFL l.13520–13530: for a real pair `(m_in, ε_in^v)` with
`E_0 = 𝓔_0 = 𝔓_0 = 0`, the coupling recursion eq:rgfl-coupling-recursion
`m_{j+1} = L(m_j + m(E_j))`, `ε^v_{j+1} = L³(ε^v_j + ε_v(E_j) + δε_j^0)` (l.13527–13531) and the
slot recursion eq:rgfl-slot-recursion `𝓔_{j+1} = Φ_j^x(m_j, 𝓔_j)` (l.13536–13540). Here: the
masses produced recursively along the pair trajectory, jointly with its activities, the produced
vacua, and the proof that the mass and the vacuum that the integrated step gives at the output of
a level are the produced ones of the next level (thm:term-density, proof l.14185–14186: "Its
coupling maps are the actual trajectory maps, and its vacuum includes the box normalization", for
the mass and the vacuum).

* `AbelianGauge.chamberFlowPairMassExtraction`, `AbelianGauge.chamberFlowPairVacuumExtraction`
  (definitions): `m(E_j)` and `ε_v(E_j)` of a pair activity of level `j`, `0` at level `0`.
* `AbelianGauge.chamberFlowPairProduced` (definition): the pairs `(m_j, 𝓔_j)` of the joint
  recursion from `(m_in, 0)`.
* `AbelianGauge.chamberFlowPairVacuum` (definition): the produced vacua from `ε_in^v`.
* `AbelianGauge.chamberFlowPairActivity_chamberFlowPairProduced`: the trajectory of
  `chamberFlowPairActivity` along the produced masses is the produced one.
* `AbelianGauge.ofReal_mul_add_chamberMassExtraction_eq_chamberFlowPairProduced`,
  `AbelianGauge.ofReal_pow_mul_add_chamberVacuumExtraction_eq_chamberFlowPairVacuum`: the output
  mass and vacuum of the integrated step at a level of the trajectory are the next produced ones.

## References

* QED3.tex 31a47c5: l.13520–13540, l.13602–13614, l.14182–14186.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer SimpleGraph

section Produced

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

/-- Label RV138-a. DATA: THE PRINT'S m(E_j) AT THE PAIR LEVELS. QED3.tex 31a47c5 l.13528,
eq:rg-counterterm-maps l.8830–8836, the measure η_k³/48 of l.8823, and l.10716 ('At k = 0 the
activity and its extracted terms vanish'). At a level j ≥ 1: the carrier's chamberMassExtraction of
the family of the member at the site measure L^(−3j)/48, read at the zero connection pair; the pair
copy of chamberFlowMass with the same data, complex-valued. At level 0: the value 0 on the one-point
space, which is the print's m(E_0) = m(0) = 0 (l.13524) and not a free choice. Its imaginary part
vanishes at a member when the cube side L^j M is odd and 2(L + 2) ≤ L K′_j
(im_chamberMassExtraction_eq_zero_of_mem_chamberActivitySpace); without these it is not shown real.
Where the level is no level of the print (label RV130-e) no statement reads the value.

**The extracted mass `m(E_j)` of a pair activity of the flow** (QED3.tex 31a47c5
eq:rgfl-coupling-recursion l.13527–13528; [RN1, eq:rg-counterterm-maps]): `0` on the one-point
space of level `0` (`E_0 = 0`, l.13524), and at a level `j ≥ 1` `chamberMassExtraction` of the
family of the member (site measure `ν' = L^{-3j}/48`, the frozen step typing's), which reads the
pair activity at the zero connection pair, so it is `m(E_j)` with `E_j = 𝓔_j` at `𝒞 = 0`
(l.13612). The pair copy of `chamberFlowMass`; complex-valued (real on `K_j^x`:
`im_chamberMassExtraction_eq_zero_of_mem_chamberActivitySpace`). -/
def chamberFlowPairMassExtraction : ∀ j, chamberFlowPairSpace L m T K vK ε α κ j → ℂ
  | 0 => fun _ ↦ 0
  | j + 1 => fun E ↦ chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
      (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) E.1.1

/-- Label RV138-b. DATA: THE PRINT'S ε_v(E_j) AT THE PAIR LEVELS. QED3.tex 31a47c5 l.13529–13531,
eq:rg-counterterm-maps l.8830–8836, l.10716. As label RV138-a with chamberVacuumExtraction: the site
measure L^(−3j)/48 at j ≥ 1, read at the zero connection pair; 0 at level 0, the print's ε_v(E_0) =
0. Real at every member, with no hypothesis on the sides.

**The extracted vacuum `ε_v(E_j)` of a pair activity of the flow** (QED3.tex 31a47c5
eq:rgfl-coupling-recursion l.13529–13531): `0` at level `0`, `chamberVacuumExtraction` of the
family of the member at a level `j ≥ 1` (site measure `L^{-3j}/48`), read at the zero connection
pair. The pair copy of `chamberFlowVacuum`; complex-valued (real on `K_j^x`:
`im_chamberVacuumExtraction_eq_zero_of_isRealFamily_connectionDomain`). -/
def chamberFlowPairVacuumExtraction : ∀ j, chamberFlowPairSpace L m T K vK ε α κ j → ℂ
  | 0 => fun _ ↦ 0
  | j + 1 => fun E ↦ chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
      (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) E.1.1

/-- Label RV138-c. THE FORWARD RECURSION OF QED3.tex 31a47c5 l.13521–13540 WITH THE TRUNCATED STEP
MAPS; CONDITIONAL IDENTIFICATION. The pairs (m_j, 𝓔_j): (m_0, 𝓔_0) = (m_in, 0), m_{j+1} = L(m_j + Re
m(𝓔_j)), 𝓔_{j+1} = chamberFlowPairStep j m_j 𝓔_j. NOT the print's object as it stands, said first:
(i) the step maps are the truncated ones (label RV130-f: 0 at degenerate level data, off
Ball_j^x(4), and where the restricted printed sum is no member of the next pair space); after a
truncated step the masses and activities continue from 0 and are no data of the print; (ii) the real
part of the extraction is taken; it is the extraction itself at the levels where the cube side is
odd and 2(L + 2) ≤ L K′_j (label RV138-a). The first coordinates are the print's recursively
produced masses m_i (l.13528; prop:rgfl-continuation l.13603) for i ≤ j when no step below j is
truncated; that holds under |m_i| ≤ w_i^m for i < j ≤ k_* in the frame of
exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate_of_le, through
chamberFlowPairActivity_chamberFlowPairProduced, with the weaker-than-print items of that statement
and the READINGS of labels RV130-e, -f, -m. IDENTIFIED with the tuned masses at the tuned initial
mass, up to the stop, in the frame of the tuned statements (l.13700–13705):
`exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate`. At another initial mass no
statement of this file relates the two. Units: the print's level-j lattice units; no terminal
statement.

**The produced masses and activities of the pair trajectory** (QED3.tex 31a47c5 l.13520–13540:
"the initial member of the mass sequence is `m_in`, and `E_0 = 𝓔_0 = 𝔓_0 = 0`",
`m_{j+1} = L(m_j + m(E_j))`, `𝓔_{j+1} = Φ_j^x(m_j, 𝓔_j)`): the pairs `(m_j, 𝓔_j)` of the joint
recursion from `(m_in, 0)`, with `m(E_j)` the real part of `chamberFlowPairMassExtraction` and
`Φ_j^x` the pair step maps `chamberFlowPairStep`. DEFINITIONAL CHOICES, said first: the step maps
are the truncated ones (`0` off `Ball_j^x(4)` and where the restricted printed sum is not a member
of the next pair space, label RV130-f), and the real part is taken. The identification with the
tuned masses at the tuned initial mass, in the frame of the tuned statements, is
`exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate`. -/
def chamberFlowPairProduced (min : ℝ) : ∀ j, ℝ × chamberFlowPairSpace L m T K vK ε α κ j
  | 0 => (min, 0)
  | j + 1 => ((L : ℝ) * ((chamberFlowPairProduced min j).1 +
        (chamberFlowPairMassExtraction L m T K vK ε α κ j (chamberFlowPairProduced min j).2).re),
      chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 j (chamberFlowPairProduced min j).1
        (chamberFlowPairProduced min j).2)

/-- Label RV138-d. THE VACUUM RECURSION OF QED3.tex 31a47c5 l.13529–13531 ALONG label RV138-c. ε^v_0
= ε_in^v, ε^v_{j+1} = L³(ε^v_j + Re ε_v(𝓔_j) + δε_j^0), with 𝓔_j the produced activity (truncated
maps, label RV138-c) and δε_j^0 the carrier's sliceBoxEnergy at the side L^m K′_j and the radius
v̂_{K−j}^{p₀} (p_{0,j} = (−log e_j)^{p₀}, l.6237–6238), the expression of the output vacuum of the
integrated step. It is the print's ε^v_j while no step below j is truncated. ε^v_1 = L³(ε_in^v +
δε_0^0) is the level-zero datum of l.12735–12737. At the tuned initial pair it is `tunedFlowVacuum`
up to the stop, which has the form eq:rgfl-backward-vacuum (l.13660–13666): the second conjunct of
`exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate`.

**The produced vacua of the pair trajectory** (QED3.tex 31a47c5 l.13520–13531: "the initial
vacuum is `ε_in^v`", `ε^v_{j+1} = L³(ε^v_j + ε_v(E_j) + δε_j^0)`): from `ε_in^v`, with `ε_v(E_j)`
the real part of `chamberFlowPairVacuumExtraction` at the produced activity and the box energy
`δε_j^0 = sliceBoxEnergy (Fin 3) L κb (M K'_j) v_j^{p₀}` of the level (`M = L^m`,
`v_j = v̂_{K-j}`), as in `chamberTunedFlowPair`. -/
def chamberFlowPairVacuum (min εin : ℝ) : ℕ → ℝ
  | 0 => εin
  | j + 1 => (L : ℝ) ^ 3 * (chamberFlowPairVacuum min εin j +
      (chamberFlowPairVacuumExtraction L m T K vK ε α κ j
        (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min j).2).re +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
        (depthLogCharge L vK (K - j) ^ p0))

/-- **The trajectory along the produced masses is the produced one** (QED3.tex 31a47c5
l.13536–13540): the family `chamberFlowPairActivity` driven by the produced masses `m_j` is the
second coordinate of `chamberFlowPairProduced`, at every level. -/
theorem chamberFlowPairActivity_chamberFlowPairProduced (min : ℝ) (j : ℕ) :
    chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0
        (fun i ↦ (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min i).1) j =
      (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min j).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [chamberFlowPairActivity_succ, ih]
    rfl

/-- **The mass recursion** `m_{j+1} = L(m_j + m(E_j))` (QED3.tex 31a47c5
eq:rgfl-coupling-recursion l.13527–13528) at the produced pairs. -/
theorem chamberFlowPairProduced_fst_succ (min : ℝ) (j : ℕ) :
    (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min (j + 1)).1 =
      (L : ℝ) * ((chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min j).1 +
        (chamberFlowPairMassExtraction L m T K vK ε α κ j
          (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min j).2).re) :=
  rfl

/-- **The first produced mass** `m_1 = L m_in` (QED3.tex 31a47c5 l.13524, l.13527–13528:
`E_0 = 0`, so `m(E_0) = 0`). -/
theorem chamberFlowPairProduced_fst_one (min : ℝ) :
    (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min 1).1 = (L : ℝ) * min := by
  rw [chamberFlowPairProduced_fst_succ]
  change (L : ℝ) * (min + (0 : ℂ).re) = (L : ℝ) * min
  rw [Complex.zero_re, add_zero]

/-- **The vacuum recursion** `ε^v_{j+1} = L³(ε^v_j + ε_v(E_j) + δε_j^0)` (QED3.tex 31a47c5
eq:rgfl-coupling-recursion l.13529–13531) at the produced pairs. -/
theorem chamberFlowPairVacuum_succ (min εin : ℝ) (j : ℕ) :
    chamberFlowPairVacuum ρ L m T K vK ε α κ bE mbar p0 min εin (j + 1) =
      (L : ℝ) ^ 3 * (chamberFlowPairVacuum ρ L m T K vK ε α κ bE mbar p0 min εin j +
        (chamberFlowPairVacuumExtraction L m T K vK ε α κ j
          (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min j).2).re +
        sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
          (depthLogCharge L vK (K - j) ^ p0)) :=
  rfl

/-- **The first produced vacuum** `ε^v_1 = L³(ε_in^v + δε_0^0)` (QED3.tex 31a47c5 l.13524,
l.13529–13531, `ε_v(E_0) = 0`), with the box energy of level `0` at the radius `v̂_K^{p₀}`, as in
the output vacuum of the exact step at level zero (l.12733–12737). -/
theorem chamberFlowPairVacuum_one (min εin : ℝ) :
    chamberFlowPairVacuum ρ L m T K vK ε α κ bE mbar p0 min εin 1 =
      (L : ℝ) ^ 3 * (εin + sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
        (depthLogCharge L vK K ^ p0)) := by
  rw [chamberFlowPairVacuum_succ]
  change (L : ℝ) ^ 3 * (εin + (0 : ℂ).re + sliceBoxEnergy (Fin 3) L κb
      (L ^ m * chamberFlowSide L m T K 0) (depthLogCharge L vK (K - 0) ^ p0)) = _
  rw [Complex.zero_re, add_zero, Nat.sub_zero]

/-- Label RV138-e. AN IDENTITY OF EXPRESSIONS, NOT AN APPLICATION OF THE STEP. Said first: the
integrated step is not applied. The output-mass (resp. output-vacuum) expression of
exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity at the level
j + 1 ≥ 1, at μ := the produced masses and ε^v := the produced vacuum of level j + 1, equals the
produced datum of level j + 2 read in ℂ. The hypotheses of that step at the produced masses (the
window |m_i| ≤ w_i^m, the frame, μ_k, α_χ, 𝔓, A′) are not instantiated; the output activity and the
external scalars are not compared with the trajectory's (the activity part of hW is
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`, at
the zero external connection; the external scalars are not compared); after a truncated step (label
RV138-c) the identity still holds and is then no identity of the print. Mass: under Odd (L^(j+1)
L^m) and 2(L + 2) ≤ L K′_{j+1}; vacuum: no hypothesis. Print: l.14185–14186 ('Its coupling maps are
the actual trajectory maps, and its vacuum includes the box normalization'), l.13528–13531.

**The output mass of the integrated step at a level of the trajectory is the next produced
mass** (QED3.tex 31a47c5 thm:term-density, proof l.14185–14186, the mass part of "Its coupling
maps are the actual trajectory maps", with eq:rgfl-coupling-recursion l.13527–13528): at the level
`j + 1 ≥ 1`, the output mass `L(m + m(𝓔))` of
`eventually_chamberTerminalDensity_succ_eq_setIntegral` at the mass `m = m_{j+1}` and the activity
`𝓔 = 𝓔_{j+1}` of the trajectory along the produced masses (the form of the output mass in
`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`) is the
produced `m_{j+2}`, as a complex number. HYPOTHESES (for the reality of `m(𝓔)`,
l.8849–8850): the cube side `L^{j+1} M` odd and `2(L + 2) ≤ L K'_{j+1}`; at the flow these hold
for odd `L` and `K'_{j+1} ≥ 13`. The activity part is
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`. -/
theorem ofReal_mul_add_chamberMassExtraction_eq_chamberFlowPairProduced (min : ℝ) (j : ℕ)
    (hnM : Odd (L ^ (j + 1) * L ^ m))
    (hK' : 2 * (L + 2) ≤ L * chamberFlowSide L m T K (j + 1)) :
    (L : ℂ) * (((chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min (j + 1)).1 : ℂ) +
      chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
        (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0
          (fun i ↦ (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min i).1)
          (j + 1)).1.1) =
      ((chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min (j + 1 + 1)).1 : ℂ) := by
  have key : ∀ (a : ℝ) (X : ℂ), X.im = 0 →
      (L : ℂ) * ((a : ℂ) + X) = (((L : ℝ) * (a + X.re) : ℝ) : ℂ) := fun a X hX ↦ by
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, X = x := ⟨X.re, Complex.ext (by simp) (by simp [hX])⟩
    rw [Complex.ofReal_re]
    push_cast
    ring
  rw [chamberFlowPairActivity_chamberFlowPairProduced, chamberFlowPairProduced_fst_succ]
  exact key _ _ (im_chamberMassExtraction_eq_zero_of_mem_chamberActivitySpace (Real.exp_pos _)
    hnM hK' (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (chamberRealActivitySpace.val_mem_chamberActivitySpace
      (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min (j + 1)).2)
    (chamberRealActivitySpace.isRealFamily_extendFamily
      (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min (j + 1)).2))

/-- Label RV138-e. AN IDENTITY OF EXPRESSIONS, NOT AN APPLICATION OF THE STEP. Said first: the
integrated step is not applied. The output-mass (resp. output-vacuum) expression of
exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity at the level
j + 1 ≥ 1, at μ := the produced masses and ε^v := the produced vacuum of level j + 1, equals the
produced datum of level j + 2 read in ℂ. The hypotheses of that step at the produced masses (the
window |m_i| ≤ w_i^m, the frame, μ_k, α_χ, 𝔓, A′) are not instantiated; the output activity and the
external scalars are not compared with the trajectory's (the activity part of hW is
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`, at
the zero external connection; the external scalars are not compared); after a truncated step (label
RV138-c) the identity still holds and is then no identity of the print. Mass: under Odd (L^(j+1)
L^m) and 2(L + 2) ≤ L K′_{j+1}; vacuum: no hypothesis. Print: l.14185–14186 ('Its coupling maps are
the actual trajectory maps, and its vacuum includes the box normalization'), l.13528–13531.

**The output vacuum of the integrated step at a level of the trajectory is the next produced
vacuum** (QED3.tex 31a47c5 thm:term-density, proof l.14185–14186, the vacuum part, "its vacuum
includes the box normalization", with eq:rgfl-coupling-recursion l.13529–13531): at the level
`j + 1 ≥ 1`, the output vacuum `L³(ε^v + ε_v(𝓔) + δε^0)` of
`eventually_chamberTerminalDensity_succ_eq_setIntegral` at `ε^v = ε^v_{j+1}`, the activity
`𝓔 = 𝓔_{j+1}` of the trajectory along the produced masses and the box radius `v̂_{K-(j+1)}^{p₀}` is
the produced `ε^v_{j+2}`, as a complex number (`ε_v(𝓔)` is real on `K_{j+1}^x`). -/
theorem ofReal_pow_mul_add_chamberVacuumExtraction_eq_chamberFlowPairVacuum (min εin : ℝ) (j : ℕ) :
    (L : ℂ) ^ 3 * ((chamberFlowPairVacuum ρ L m T K vK ε α κ bE mbar p0 min εin (j + 1) : ℂ) +
      chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
        (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0
          (fun i ↦ (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min i).1)
          (j + 1)).1.1 +
      (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K (j + 1))
        (depthLogCharge L vK (K - (j + 1)) ^ p0) : ℂ)) =
      (chamberFlowPairVacuum ρ L m T K vK ε α κ bE mbar p0 min εin (j + 1 + 1) : ℂ) := by
  have key : ∀ (a b : ℝ) (X : ℂ), X.im = 0 →
      (L : ℂ) ^ 3 * ((a : ℂ) + X + (b : ℂ)) = (((L : ℝ) ^ 3 * (a + X.re + b) : ℝ) : ℂ) :=
    fun a b X hX ↦ by
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, X = x := ⟨X.re, Complex.ext (by simp) (by simp [hX])⟩
      rw [Complex.ofReal_re]
      push_cast
      ring
  rw [chamberFlowPairActivity_chamberFlowPairProduced,
    chamberFlowPairVacuum_succ ρ L m T K vK ε α κ bE mbar p0 min εin (j + 1)]
  exact key _ _ _ (im_chamberVacuumExtraction_eq_zero_of_isRealFamily_connectionDomain
    (Real.exp_pos _) (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (chamberRealActivitySpace.isRealFamily_extendFamily
      (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min (j + 1)).2))

end Produced

end AbelianGauge
