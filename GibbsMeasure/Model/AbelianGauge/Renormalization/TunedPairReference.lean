/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairSideTrajectory
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairControlled

/-!
# The tuned pair `P_N(e)` on the reference torus

QED3.tex 31a47c5 thm:rgfl-common-pair (l.13749–13770): "The pair `P_N(e)` is controlled on every
`R ∈ 𝒯(e)` … Up to its stop, its mass and vacuum sequence agree with those on the top torus"
with eq:rgfl-common-bounds, and its proof (l.13773–13793) on the reference torus `R^* = R_top/L`
(the side family `𝒯(e) = {R^*(e), R_top(e)}`, l.13380–13392). On the carrier the top side is
`h L^{T_r + 1}` with `T_r + 1 = n + i_0` and the reference side is `h L^{T_r}`.

* `chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference` (a REDUCTION): under
  the scale hypotheses, the reference stop is at most the top stop ("`k_*(R) ≤ k_top`",
  l.13776), and the produced masses and vacua on the two sides from one initial pair agree up to
  the reference stop when the produced activities agree on flat polymers (read through their local
  coefficients) below it; the conditions `L K'_i > 2(L + 1)` are discharged below the stop;
* `eventually_exists_chargeCeiling_chamberTunedPair_reference_of_coeff_eq` (a REDUCTION, in the
  frame of `eventually_exists_chargeCeiling_chamberTunedPair_controlled`): from `P_N(e)`, up to the
  reference stop, the masses and vacua on the reference torus are those of the top torus and obey
  the scalar bounds of eq:rgfl-common-bounds.

The agreement of the produced activities on flat polymers (the outgoing clause of
thm:rgcov-step-comparison along the trajectories) is a premise of both statements and is not
proved on the carrier; the activity norm bound on the reference torus is not stated here.

## References

* QED3.tex (31a47c5): the side family (l.13380–13392), prop:rgfl-scales (l.13403–13431),
  thm:rgfl-terminal-zero-pair (l.13647–13667), `P_N(e)` (l.13738–13747), thm:rgfl-common-pair and
  its proof (l.13749–13804).
-/

@[expose] public section

open Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace SimpleGraph Filter
  Topology

namespace AbelianGauge

open Extraction Polymer ExteriorAlgebra

/-- NATIVE FLOWS, said first (RV215, ruling 218): the premise `hagree` is an agreement between the
NATIVE flows of the top and the reference torus; by the review RV215 it is expected to have
no instance when the reference stop `k_*(R^*)` is above level one (it is vacuous at level
one), not proved empty. The print's premise is the agreement of the top flow with the reference
flow run at the PROJECTED photon family (QED3.tex 31a47c5 l.13497–13500): as it stands this
statement is not a step of the print's proof.
REDUCTION, NOT the source statement. PREMISE, named first: `hagree`, at every level
`1 ≤ i < k_*(R^*)` the produced activities on the top side `T_r + 1` and on the reference side
`T_r` have equal local mass and vacuum coefficients at the reductions of every small covering
polymer through the base cube (the outgoing clause of thm:rgcov-step-comparison, QED3.tex 31a47c5
l.13186–13190, along the trajectories; not proved on the carrier). The hypotheses on `L`, `v_K`
and the sides are closed conditions (eq:rgfl-scale-smallness, l.13358–13380).
**On the reference torus the produced scalars agree with the top torus up to the reference stop**
(QED3.tex 31a47c5, proof of thm:rgfl-common-pair l.13775–13789): for odd `L ≥ 13`, `v_K > 0` with
the scale condition and `v_K^r > 31 L + 16`, the reference side `T_r` with `T_r + 1 = m + i_0`
(the top side `T_r + 1`, `R^* = R_top/L`) and a cutoff level `K > s_*(R^*)`: the reference stop
is at most the top stop, and from one initial pair `(m_in, ε^v_in)` the produced masses and vacua
on the two sides are equal at every level `j ≤ k_*(R^*)`. -/
theorem chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference (ρ : ℝ)
    (L : ℕ) [NeZero L] (hL13 : 13 ≤ L) (hL : Odd L) (m r Tr K : ℕ) (vK ε α κ : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (min εin : ℝ) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hTr : Tr + 1 = m + depthSizeExp L r vK 0)
    (hK : stopDepth L m r Tr vK < K)
    (hagree : ∀ i, i + 1 < stopLevel L m r Tr K vK →
      (∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
            ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
            treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
          massCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ m *
              chamberFlowSide L m Tr K (i + 1)))) ↦
              cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m Tr K (i + 1)) x.1)
            (ordinaryGen (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (i + 1))))
              (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (i + 1)))) 0)
            (ordinaryGen (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (i + 1))))
              (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (i + 1)))) 1)
            (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (polymerLiftSign (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m Tr K (i + 1)))
            (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
              ActivityLeg (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (i + 1))))
                  (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (i + 1))))
                  (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (i + 1)))))))
              (extendFamily _
                (chamberFlowPairProduced ρ L m Tr K vK ε α κ bE mbar p0
                  min (i + 1)).2.1.1 X 0))
            (Z.1.image fun z μ ↦ (z μ : ZMod (L * chamberFlowSide L m Tr K (i + 1)))) =
          massCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ m *
              chamberFlowSide L m (Tr + 1) K (i + 1)))) ↦
              cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m (Tr + 1) K (i + 1)) x.1)
            (ordinaryGen (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (i + 1))))
              (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (i + 1)))) 0)
            (ordinaryGen (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (i + 1))))
              (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (i + 1)))) 1)
            (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (polymerLiftSign (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m (Tr + 1) K (i + 1)))
            (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
              ActivityLeg (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (i + 1))))
                  (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (i + 1))))
                  (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (i + 1)))))))
              (extendFamily _
                (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κ bE mbar p0
                  min (i + 1)).2.1.1 X 0))
            (Z.1.image fun z μ ↦ (z μ : ZMod (L * chamberFlowSide L m (Tr + 1) K (i + 1))))) ∧
      (∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
            ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
            treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
          vacuumCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ m *
              chamberFlowSide L m Tr K (i + 1)))) ↦
              cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m Tr K (i + 1)) x.1)
            (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (fun X ↦ extendFamily _
              (chamberFlowPairProduced ρ L m Tr K vK ε α κ bE mbar p0
                min (i + 1)).2.1.1 X 0)
            (Z.1.image fun z μ ↦ (z μ : ZMod (L * chamberFlowSide L m Tr K (i + 1)))) =
          vacuumCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ m *
              chamberFlowSide L m (Tr + 1) K (i + 1)))) ↦
              cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m (Tr + 1) K (i + 1)) x.1)
            (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (fun X ↦ extendFamily _
              (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κ bE mbar p0
                min (i + 1)).2.1.1 X 0)
            (Z.1.image fun z μ ↦ (z μ : ZMod (L * chamberFlowSide L m (Tr + 1) K (i + 1)))))) :
    stopLevel L m r Tr K vK ≤ stopLevel L m r (Tr + 1) K vK ∧
      ∀ j ≤ stopLevel L m r Tr K vK,
        (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κ bE mbar p0 min j).1 =
          (chamberFlowPairProduced ρ L m Tr K vK ε α κ bE mbar p0 min j).1 ∧
        chamberFlowPairVacuum ρ L m (Tr + 1) K vK ε α κ bE mbar p0 min εin j =
          chamberFlowPairVacuum ρ L m Tr K vK ε α κ bE mbar p0 min εin j := by
  have hL1 : 1 < L := by omega
  have h0r : depthSizeIndex L m r Tr vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have h0t : depthSizeIndex L m r (Tr + 1) vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have href := (stopDepth_reference hL1 hvK hscale hTr).1
  have htop := stopDepth_top (T := Tr + 1) hL1 hvK hscale hTr
  have hKt : stopDepth L m r (Tr + 1) vK < K := by omega
  have hlr := (stopLevel_eq hL1 hvK hscale h0r hK).1
  have hlt := (stopLevel_eq hL1 hvK hscale h0t hKt).1
  refine ⟨by omega, ?_⟩
  refine chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_coeff_eq ρ L hL m (Tr + 1)
    Tr K vK ε α κ bE mbar p0 min εin (stopLevel L m r Tr K vK) hagree (fun i hi ↦ ?_)
    (fun i hi ↦ ?_)
  · have h13 := (unitSide_eq_chamberFlowSide (K := K) (j := i + 1) hL13 hL hvK hscale h31 h0t
      (by omega)).2.2
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left L h13)
  · have h13 := (unitSide_eq_chamberFlowSide (K := K) (j := i + 1) hL13 hL hvK hscale h31 h0r
      (by omega)).2.2
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left L h13)


/-- NATIVE FLOWS, said first (RV215, ruling 218): the premise `hagree` is an agreement between the
NATIVE flows of the top and the reference torus; by the review RV215 it is expected to have
no instance when the reference stop `k_*(R^*)` is above level one (it is vacuous at level
one), not proved empty. The print's premise is the agreement of the top flow with the reference
flow run at the PROJECTED photon family (QED3.tex 31a47c5 l.13497–13500): as it stands this
statement is not a step of the print's proof.
REDUCTION, NOT the source statement. PREMISE, named first: `hagree`, at every level
`1 ≤ i < k_*(R^*)` the activities produced from `P_N(e)` on the top side `T_r + 1` and on the
reference side `T_r` have equal local mass and vacuum coefficients at the reductions of every
small covering polymer through the base cube (the outgoing clause of thm:rgcov-step-comparison,
QED3.tex 31a47c5 l.13186–13190, along the two trajectories; not proved on the carrier). WEAKER
THAN THE PRINT, said first: that premise; the threshold on `n` and the ceiling `ē` are
existential; of eq:rgfl-common-bounds only the scalar bounds are stated (the activity norm on the
reference torus, bounded in the print by its own continuation estimate, l.13791–13793, is not).
**`P_N(e)` on the reference torus: its scalars are those of the top torus, with the common
scalar bounds** (QED3.tex 31a47c5 thm:rgfl-common-pair l.13749–13770 and eq:rgfl-common-bounds
l.13756–13760, proof l.13774–13793): with the parameters of
`eventually_exists_chargeCeiling_chamberTunedPair_controlled`, eventually in `n` there is `ē > 0`
such that for every `0 < e₁ ≤ ē` with `e₁ ≤ 1/3`, every `0 < m̄ ≤ 1`, every cutoff `N` with
`N + log_L h ≥ 3` and every charge `e > 0` with `e √h ≤ e₁`, at `v_K = -log(e √h)`, the reference
side `T_r` with `T_r + 1 = n + i_0` (`R^* = R_top/L`), `K = N + log_L h` and
`e_j = exp(-v̂_{K-j})`: the reference stop is at most the top stop, and for `j ≤ k_*(R^*)` the
masses and vacua produced from `P_N(e)` on the reference torus equal those on the top torus,
`|m_j| ≤ ⅛ e_j^{3/4-8ε}` and `|ε^v_j| ≤ 5 c_fl e_j^{1/4-6ε}`. Proof:
`chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference` with the scale
hypotheses of `exists_chargeCeiling_scaleSmallness_of_three_le` on the reference torus, and
clauses (0) and (5) of `eventually_exists_chargeCeiling_chamberTunedPair_controlled` on the top
torus. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_reference_of_coeff_eq
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α)
    (p0 : ℝ) (hp0 : 1 ≤ p0) (r : ℕ) (hr : 2 ≤ r) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e₁ : ℝ, 0 < e₁ → e₁ ≤ ē → e₁ ≤ 1 / 3 →
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
      ∀ (N : ℕ) (e : ℝ), 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
      3 ≤ N + (Int.log L mbar⁻¹).toNat → ∀ (vK : ℝ) (Tr K : ℕ) (ej : ℕ → ℝ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = n + depthSizeExp L r vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      ej = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
      (∀ i, i + 1 < stopLevel L n r Tr K vK →
        (∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
              ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
              treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
            massCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ n *
                chamberFlowSide L n Tr K (i + 1)))) ↦
                cubeIndex (L ^ (i + 1) * L ^ n) (L * chamberFlowSide L n Tr K (i + 1)) x.1)
              (ordinaryGen (L ^ (i + 1) * (L * (L ^ n * chamberFlowSide L n Tr K (i + 1))))
                (L ^ (i + 1) * L ^ n) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ n * chamberFlowSide L n Tr K (i + 1)))) 0)
              (ordinaryGen (L ^ (i + 1) * (L * (L ^ n * chamberFlowSide L n Tr K (i + 1))))
                (L ^ (i + 1) * L ^ n) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ n * chamberFlowSide L n Tr K (i + 1)))) 1)
              (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (polymerLiftSign (L ^ (i + 1) * L ^ n) (L * chamberFlowSide L n Tr K (i + 1)))
              (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
                ActivityLeg (L ^ (i + 1) * (L * (L ^ n * chamberFlowSide L n Tr K (i + 1))))
                    (L ^ (i + 1) * L ^ n) (Fin 2 ⊕ Fin 2) →
                  FirstLeg (L ^ (i + 1) * (L * (L ^ n * chamberFlowSide L n Tr K (i + 1))))
                    (L ^ (i + 1) * L ^ n) (Fin 2 ⊕ Fin 2)
                    (Fin 3 → ZMod (L * (L ^ n * chamberFlowSide L n Tr K (i + 1)))))))
                (extendFamily _
                  (chamberFlowPairProduced ρ L n Tr K vK ε α κd bE mbar p0
                    (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 (i + 1)).2.1.1 X 0))
              (Z.1.image fun z μ ↦ (z μ : ZMod (L * chamberFlowSide L n Tr K (i + 1)))) =
            massCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ n *
                chamberFlowSide L n (Tr + 1) K (i + 1)))) ↦
                cubeIndex (L ^ (i + 1) * L ^ n) (L * chamberFlowSide L n (Tr + 1) K (i + 1)) x.1)
              (ordinaryGen (L ^ (i + 1) * (L * (L ^ n * chamberFlowSide L n (Tr + 1) K (i + 1))))
                (L ^ (i + 1) * L ^ n) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ n * chamberFlowSide L n (Tr + 1) K (i + 1)))) 0)
              (ordinaryGen (L ^ (i + 1) * (L * (L ^ n * chamberFlowSide L n (Tr + 1) K (i + 1))))
                (L ^ (i + 1) * L ^ n) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ n * chamberFlowSide L n (Tr + 1) K (i + 1)))) 1)
              (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (polymerLiftSign (L ^ (i + 1) * L ^ n) (L * chamberFlowSide L n (Tr + 1) K (i + 1)))
              (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
                ActivityLeg (L ^ (i + 1) * (L * (L ^ n * chamberFlowSide L n (Tr + 1) K (i + 1))))
                    (L ^ (i + 1) * L ^ n) (Fin 2 ⊕ Fin 2) →
                  FirstLeg (L ^ (i + 1) * (L * (L ^ n * chamberFlowSide L n (Tr + 1) K (i + 1))))
                    (L ^ (i + 1) * L ^ n) (Fin 2 ⊕ Fin 2)
                    (Fin 3 → ZMod (L * (L ^ n * chamberFlowSide L n (Tr + 1) K (i + 1)))))))
                (extendFamily _
                  (chamberFlowPairProduced ρ L n (Tr + 1) K vK ε α κd bE mbar p0
                    (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 (i + 1)).2.1.1 X 0))
              (Z.1.image fun z μ ↦ (z μ : ZMod (L * chamberFlowSide L n (Tr + 1) K (i + 1))))) ∧
        (∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
              ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
              treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
            vacuumCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ n *
                chamberFlowSide L n Tr K (i + 1)))) ↦
                cubeIndex (L ^ (i + 1) * L ^ n) (L * chamberFlowSide L n Tr K (i + 1)) x.1)
              (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (fun X ↦ extendFamily _
                (chamberFlowPairProduced ρ L n Tr K vK ε α κd bE mbar p0
                  (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 (i + 1)).2.1.1 X 0)
              (Z.1.image fun z μ ↦ (z μ : ZMod (L * chamberFlowSide L n Tr K (i + 1)))) =
            vacuumCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ n *
                chamberFlowSide L n (Tr + 1) K (i + 1)))) ↦
                cubeIndex (L ^ (i + 1) * L ^ n) (L * chamberFlowSide L n (Tr + 1) K (i + 1)) x.1)
              (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (fun X ↦ extendFamily _
                (chamberFlowPairProduced ρ L n (Tr + 1) K vK ε α κd bE mbar p0
                  (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 (i + 1)).2.1.1 X 0)
              (Z.1.image fun z μ ↦ (z μ : ZMod (L * chamberFlowSide L n (Tr + 1) K (i + 1)))))) →
      stopLevel L n r Tr K vK ≤ stopLevel L n r (Tr + 1) K vK ∧
      ∀ j ≤ stopLevel L n r Tr K vK,
        (chamberFlowPairProduced ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1 =
          (chamberFlowPairProduced ρ L n (Tr + 1) K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1 ∧
        chamberFlowPairVacuum ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).2 j =
          chamberFlowPairVacuum ρ L n (Tr + 1) K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).2 j ∧
        |(chamberFlowPairProduced ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1| ≤
          1 / 8 * ej j ^ (3 / 4 - 8 * ε) ∧
        |chamberFlowPairVacuum ρ L n Tr K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).2 j| ≤
          5 * (61 * (sizeConst * count₀)) * ej j ^ (1 / 4 - 6 * ε) := by
  have hL13 : 13 ≤ L :=
    le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := by omega
  obtain ⟨ēs, hēs, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε hr
    (le_refl (0 : ℝ)) one_pos
  refine (eventually_exists_chargeCeiling_chamberTunedPair_controlled hρ hρ1 L hL hLfl hα0 hα1 bE
    hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 r hr).mono fun n hn ↦ ?_
  obtain ⟨ē, hē, hA⟩ := hn
  refine ⟨min ē ēs, lt_min hē hēs, fun e₁ he₁ he₁ē he₁3 mbar hmbar hmbar1 N e he hceil hK ↦ ?_⟩
  intro vK Tr K ej hvK hTr hKN hej hagree
  obtain ⟨-, hvK15, hscale, h31, -, hsd, -⟩ := hsc n (Int.log L mbar⁻¹).toNat N e he
    (hceil.trans (he₁ē.trans (min_le_right _ _))) hK vK Tr K ej hvK (Or.inr hTr) hKN hej
  have href := chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_reference ρ L hL13
    hL n r Tr K vK ε α κd bE mbar p0 (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1
    (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).2 (by linarith) hscale h31 hTr hsd hagree
  obtain ⟨h0, -, -, -, -, -, h6, -, -⟩ := hA e₁ he₁ (he₁ē.trans (min_le_left _ _)) he₁3 mbar
    hmbar hmbar1 N e he hceil hK vK (Tr + 1) K ej hvK hTr hKN hej
  refine ⟨href.1, fun j hj ↦ ?_⟩
  obtain ⟨hm, hv⟩ := href.2 j hj
  obtain ⟨hμ, -, -, hvb⟩ := h6 j (hj.trans href.1)
  refine ⟨hm.symm, hv.symm, ?_, ?_⟩
  · rw [← hm, congrArg Prod.fst h0]
    exact hμ
  · rw [← hv, congrArg Prod.fst h0, congrArg Prod.snd h0]
    exact hvb

end AbelianGauge
