/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularCoefficientBound
public import GibbsMeasure.Model.LatticeGauge.PolarizationIsometry

/-!
# The regular coefficient is the second-moment coefficient of the regular companion

`YM3/YM3_main.tex` @5d883a6: the canonical increment is `e_j = 𝖼𝖿(Ê^{(j+1)}[x₀, …, x_j])`
(eq:real-progression-coefficient, L43824–43832; II-146-28), the coefficient of (II-56-18) in the
second-moment form (II-129-75) of the kernel `Π` (II-56-15) of the regular companion
(Proposition II-56-86, L42705–42796; proof L43166–43229).

* `hessianKernel_localizedHessianOfPointed_comm`: the kernel of a localised Hessian is symmetric
  in its two bonds when every reading is analytic at `0` (the exchange of a Hessian);
* `hasMoments3_hessianKernel_of_abs_pointedKernel_le`: a bound
  `|Π(x, y, z)| ≤ C e^{-m (|x - z|₁ + |y - z|₁)}`, `m > 0`, on the pointed kernel gives finite
  third moments of `Π((u, μ), (0, ν))`;
* `hasMoments3_regularHessianKernel`: the moment series of the regular Hessian kernel converge
  absolutely (II-56-86: "All these moment series converge absolutely", L42794) under the core
  estimate on the usable ball and II-56-6 — the estimates of (7.2) (`RegularCoefficientBound`);
* `moment2_regularHessianKernel_eq` (**reduction of II-129-75 at the regular companion**): on an
  admitted prefix, `∑_u Π_{μν}(u) u_ρ u_σ = e_j (δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ} - 2 δ_{μν} δ_{ρσ})`,
  `Π_{μν}(u) = Π(⟨0, μ⟩, ⟨u, ν⟩)` the source displacement kernel of the regular Hessian;
  `regularCoefficient_eq_betaCoefficient`: `e_j = ∑_u Π_{μν}(u) u_μ u_ν` for every `μ ≠ ν`
  (`e_j = 𝖼𝖿(Ê^{(j+1)})`, II-56-18).

The two reductions assume, at the regular Hessian kernel, the signed bond law (II-129-77 with the
translations; the source derives it from the isometry invariance of the finite totals through the
limit (II-129-74)) and the Ward identity (II-129-76; the source: every local Hessian annihilates
the response of a coarse gradient, II-129-31). Both are owed at the actual objects, with the
isometry covariance of the finite totals (Proposition II-55-67) — Divergences row
YM3-STEP-PROGRAMME.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]

/-- **The exchange of the kernel of a localised Hessian**: if every reading
`v ↦ Ê(X, P[v], z - h_M)` of a wall-connected domain `X ∋ cubeOf M z` is analytic at `0`, then
`Π(c', c) = Π(c, c')` (the symmetry of the second derivative, `localizedHessianOfPointed_comm`). -/
theorem hessianKernel_localizedHessianOfPointed_comm {L M j : ℕ}
    {E : Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ}
    {H : (LatticeLink (ι → ℤ) ι → tracelessSubmodule n) → Form ι n (ι → ℤ)}
    {b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)}
    (hf : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
        E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) 0)
    (c c' : LatticeLink (ι → ℤ) ι) :
    hessianKernel M (localizedHessianOfPointed L M j E H b) c' c =
      hessianKernel M (localizedHessianOfPointed L M j E H b) c c' := by
  unfold hessianKernel pointedKernel
  exact tsum_congr fun z ↦ tsum_congr fun X ↦
    localizedHessianOfPointed_comm (hf X z X.2.1 X.2.2) c' c

/-- **Finite third moments from a bound on the pointed kernel**: if
`|Π(x, y, z)| ≤ C e^{-m (|x - z|₁ + |y - z|₁)}` for all bonds and base points, `m > 0`, then
`∑_u |Π((u, μ), (0, ν))| (1 + |u|₁)³ < ∞` (the family on the one-cube domains,
`exists_hessianDecay_pointedKernel_eq`, and `HessianDecay.hasMoments3_hessianKernel`). -/
theorem hasMoments3_hessianKernel_of_abs_pointedKernel_le [Nonempty ι] {M : ℕ}
    {Q : LocalHessian ι} {C m : ℝ} (hm : 0 < m)
    (hQ : ∀ x y z, |pointedKernel M Q x y z| ≤
      C * Real.exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z)))) :
    HasMoments3 fun μ ν u ↦ hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ := by
  obtain ⟨Q', hdec, hpt⟩ := exists_hessianDecay_pointedKernel_eq (M := M) hQ
  have hk (x y : LatticeLink (ι → ℤ) ι) : hessianKernel M Q' x y = hessianKernel M Q x y := by
    simp only [hessianKernel, hpt]
  simpa only [hk] using hdec.hasMoments3_hessianKernel (M := M) le_rfl hm

/-- **The domain series of the regular Hessian converge absolutely and its pointed kernel decays**
(II-56-86, L42752–42760): under the estimates of (7.2) at the usable norm (see
`hasMoments3_regularHessianKernel`), the series over the domains of `Π(x, y, z)` is summable and
`|Π(x, y, z)| ≤ C e^{-m (|x - z|₁ + |y - z|₁)}` for one constant `C`. -/
theorem exists_abs_pointedKernel_regularHessian_le (D : ConstructionData (Fin 3) (Fin 2))
    [NeZero D.L] (j : ℕ) (p : Prefix j) {r 𝒜 κa CH δH m : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜)
    (hCH : 0 ≤ CH) (hm : 0 < m) (hmδ : m ≤ δH / 3) (hmA : m * (D.M * 3) ≤ κa / 4)
    (hκ : 4 * Real.log 9216 + 9 ≤ κa)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
          regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) v)
    (hA : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        ‖regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)‖ ≤
          𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hk : ∀ c b : LatticeLink (Fin 3 → ℤ) (Fin 3), |freeResponseKernel D.L (j + 1) c b| ≤
      CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (hg : ∀ (c b : LatticeLink (Fin 3 → ℤ) (Fin 3)) (ν : Fin 3), (D.L : ℝ) ^ (j + 1) *
      |freeResponseKernel D.L (j + 1) c ⟨b.site + Pi.single ν 1, b.dir⟩ -
        freeResponseKernel D.L (j + 1) c b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (hDD : ∀ c b : LatticeLink (Fin 3 → ℤ) (Fin 3), |fineCurlTranspose D.L (j + 1)
      (fineCurl D.L (j + 1) (freeResponseKernel D.L (j + 1) c)) b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖)) :
    ∃ C : ℝ, ∀ (x y : LatticeLink (Fin 3 → ℤ) (Fin 3)) (z : Fin 3 → ℤ),
      Summable (fun X : CubeDomain (cubeOf D.M z) ↦
        regularHessian D Matrix.pauliTracelessBasis j p X z x y) ∧
      |pointedKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) x y z| ≤
        C * Real.exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z))) := by
  have hM : 0 < D.M := pow_pos (Nat.pos_of_ne_zero (NeZero.ne D.L)) _
  have hMr : (0 : ℝ) < D.M := by exact_mod_cast hM
  have hδ : 0 ≤ δH := by linarith
  have hmδ' : m ≤ δH * D.M / 3 / D.M := by
    have e : δH * D.M / 3 / D.M = δH / 3 := by field_simp
    rw [e]
    exact hmδ
  have hmA' : m * (D.M * (Fintype.card (Fin 3) : ℕ)) ≤ κa / 4 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hmA
  have hκ' : Real.log (2 * ((2 * Fintype.card (Fin 3)) ^ 2 * 2 ^ 2 ^ Fintype.card (Fin 3))) ≤
      κa / 2 := by
    have h18 : Real.log 18432 = Real.log 2 + Real.log 9216 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h2 : Real.log 2 ≤ Real.log 9216 := Real.log_le_log (by norm_num) (by norm_num)
    have h0 : 0 ≤ Real.log 9216 := Real.log_nonneg (by norm_num)
    norm_num only [Fintype.card_fin]
    linarith
  have hH : ∀ (X : Finset (Fin 3 → ℤ)) (c : LatticeLink (Fin 3 → ℤ) (Fin 3)) (a : Fin 3),
      usableNorm (Fin 2) D.L D.M (j + 1) X (responsePair D.L D.M (j + 1) X
        (freeResponseInfinite D (j + 1))
          (Pi.single c (colourVector Matrix.pauliTracelessBasis a))) ≤
        (∑ a, ‖colourVector Matrix.pauliTracelessBasis a‖) * CH *
          Real.exp (δH * (2 * D.M + 1)) * Real.exp (-(δH * D.M / 3) * cubeDist D.M c X) :=
    fun X c a ↦ by
      refine (usableNorm_responsePair_le D hM hCH hδ hk hg hDD c _).trans ?_
      have hT : ‖colourVector Matrix.pauliTracelessBasis a‖ ≤
          ∑ a, ‖colourVector Matrix.pauliTracelessBasis a‖ :=
        Finset.single_le_sum (f := fun a ↦ ‖colourVector Matrix.pauliTracelessBasis a‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
      rw [Fintype.card_fin]
      push_cast
      gcongr
  exact ⟨_, fun x y z ↦ abs_pointedKernel_localizedHessianOfPointed_le hM
    (fun X ↦ usableNorm (Fin 2) D.L D.M (j + 1) X) hr h𝒜 hm.le hmδ' hmA' hκ' hf hA hH x y z⟩

/-- **The moment series of the regular Hessian kernel converge absolutely** (II-56-86, L42794;
the series (II-56-15) and the coefficient sums, L42752–42760): under the estimates of (7.2) at
the usable norm (`abs_regularCoefficient_le_usableNorm`: `κ ≥ κ_am`, the core estimate of the
regular companion on the `‖·‖_X`-balls of radius `r`, II-56-6 at level `j + 1`, `0 < m ≤ δ_𝖧/3`,
`3 m M ≤ κ/4`), `∑_u |Π((u, μ), (0, ν))| (1 + |u|₁)³ < ∞`. II-56-6 is
`exists_freeResponseKernel_bounds` (its constants at level `j + 1`:
`exists_freeResponseKernel_regularConstants`); the core estimate is owed at the actual objects
(YM3-STEP-PROGRAMME). -/
theorem hasMoments3_regularHessianKernel (D : ConstructionData (Fin 3) (Fin 2)) [NeZero D.L]
    (j : ℕ) (p : Prefix j) {r 𝒜 κa CH δH m : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜) (hCH : 0 ≤ CH)
    (hm : 0 < m) (hmδ : m ≤ δH / 3) (hmA : m * (D.M * 3) ≤ κa / 4)
    (hκ : 4 * Real.log 9216 + 9 ≤ κa)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
          regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) v)
    (hA : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        ‖regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)‖ ≤
          𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hk : ∀ c b : LatticeLink (Fin 3 → ℤ) (Fin 3), |freeResponseKernel D.L (j + 1) c b| ≤
      CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (hg : ∀ (c b : LatticeLink (Fin 3 → ℤ) (Fin 3)) (ν : Fin 3), (D.L : ℝ) ^ (j + 1) *
      |freeResponseKernel D.L (j + 1) c ⟨b.site + Pi.single ν 1, b.dir⟩ -
        freeResponseKernel D.L (j + 1) c b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (hDD : ∀ c b : LatticeLink (Fin 3 → ℤ) (Fin 3), |fineCurlTranspose D.L (j + 1)
      (fineCurl D.L (j + 1) (freeResponseKernel D.L (j + 1) c)) b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖)) :
    HasMoments3 fun μ ν u ↦
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) ⟨u, μ⟩ ⟨0, ν⟩ := by
  obtain ⟨C, hC⟩ := exists_abs_pointedKernel_regularHessian_le D j p hr h𝒜 hCH hm hmδ hmA hκ hf hA
    hk hg hDD
  exact hasMoments3_hessianKernel_of_abs_pointedKernel_le hm fun x y z ↦ (hC x y z).2

/-- **Reduction of (II-129-75) at the regular companion: `e_j = 𝖼𝖿(Ê^{(j+1)})`**
(eq:real-progression-coefficient, L43824–43832; II-129-75, L42772–42784; proof L43166–43229):
on an admitted prefix, if the readings of the regular companion are analytic at `0`, the regular
Hessian kernel `Π` has finite third moments (`hasMoments3_regularHessianKernel`), the signed bond
law (II-129-77 with the translations) and the Ward identity (II-129-76 at `χ = δ_x`), then the
source displacement kernel `Π_{μν}(u) = Π(⟨0, μ⟩, ⟨u, ν⟩)` has
`∑_u Π_{μν}(u) u_ρ u_σ = e_j (δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ} - 2 δ_{μν} δ_{ρσ})`. The bond law and
the Ward identity are owed at the actual objects (YM3-STEP-PROGRAMME). -/
theorem moment2_regularHessianKernel_eq (D : ConstructionData (Fin 3) (Fin 2)) {j : ℕ}
    {p : Prefix j} (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
        regularCompanion D Matrix.pauliTracelessBasis j p X
          (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) 0)
    (hm : HasMoments3 fun μ ν u ↦
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) ⟨u, μ⟩ ⟨0, ν⟩)
    (hcov : ∀ (g : AffineSignedPerm (Fin 3)) (c c' : LatticeLink (Fin 3 → ℤ) (Fin 3)),
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p)
          (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
            (fun i ↦ g.right.left (g.right.right i)) c)
          (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
            (fun i ↦ g.right.left (g.right.right i)) c') =
        ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
          ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) *
            hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c c')
    (hward : ∀ (c : LatticeLink (Fin 3 → ℤ) (Fin 3)) (x : Fin 3 → ℤ),
      ∑ ν, (hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c
          ⟨x - Pi.single ν 1, ν⟩ -
        hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c ⟨x, ν⟩) = 0)
    (μ ν ρ σ : Fin 3) :
    moment2 (fun μ ν u ↦
        hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) ⟨0, μ⟩ ⟨u, ν⟩)
          μ ν ρ σ =
      regularCoefficient D j p *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) μ ρ * (1 : Matrix (Fin 3) (Fin 3) ℝ) ν σ +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) μ σ * (1 : Matrix (Fin 3) (Fin 3) ℝ) ν ρ -
            2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * (1 : Matrix (Fin 3) (Fin 3) ℝ) ρ σ) := by
  have hsymm := hessianKernel_localizedHessianOfPointed_comm
    (H := freeResponseInfinite D (j + 1)) (b := Matrix.pauliTracelessBasis) hf
  rw [moment2_eq_of_signedBondLaw hcov hsymm hward hm (a := 0) (b := 1) (by decide),
    regularCoefficient_of_admissible D hp, betaCoefficient_displacement_eq hcov]
  congr 1
  simp only [betaCoefficient, couplingIncrement, mul_assoc]

/-- **`e_j` is the source coefficient at every distinct pair** (II-56-18, L42786–42792:
`𝖼𝖿(Ê) = ∑_u Π_{μν}(u) u_μ u_ν`, `μ ≠ ν`), reduced as in `moment2_regularHessianKernel_eq`. -/
theorem regularCoefficient_eq_betaCoefficient (D : ConstructionData (Fin 3) (Fin 2)) {j : ℕ}
    {p : Prefix j} (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
        regularCompanion D Matrix.pauliTracelessBasis j p X
          (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) 0)
    (hm : HasMoments3 fun μ ν u ↦
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) ⟨u, μ⟩ ⟨0, ν⟩)
    (hcov : ∀ (g : AffineSignedPerm (Fin 3)) (c c' : LatticeLink (Fin 3 → ℤ) (Fin 3)),
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p)
          (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
            (fun i ↦ g.right.left (g.right.right i)) c)
          (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ℤ)) (MulAction.toPerm g) g.right.right
            (fun i ↦ g.right.left (g.right.right i)) c') =
        ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
          ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) *
            hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c c')
    (hward : ∀ (c : LatticeLink (Fin 3 → ℤ) (Fin 3)) (x : Fin 3 → ℤ),
      ∑ ν, (hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c
          ⟨x - Pi.single ν 1, ν⟩ -
        hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) c ⟨x, ν⟩) = 0)
    {μ ν : Fin 3} (hμν : μ ≠ ν) :
    regularCoefficient D j p = betaCoefficient (fun u ↦
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) ⟨0, μ⟩ ⟨u, ν⟩) μ ν := by
  have hsymm := hessianKernel_localizedHessianOfPointed_comm
    (H := freeResponseInfinite D (j + 1)) (b := Matrix.pauliTracelessBasis) hf
  rw [betaCoefficient_eq_of_signedBondLaw hcov hsymm hward hm hμν
      (show (0 : Fin 3) ≠ 1 by decide), betaCoefficient_displacement_eq hcov,
    regularCoefficient_of_admissible D hp]
  simp only [betaCoefficient, couplingIncrement, mul_assoc]

end LatticeGauge.LargeField
