/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariation
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalReal
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceDualStar
public import GibbsMeasure.Mathlib.Analysis.Complex.SelfAdjointIdentity
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapConj

/-!
# The Hermitian clause of CMP 102b Proposition 4 at `U₀ = 1`

T. Bałaban, CMP 102 (1985) 277, Proposition 4 (D.md:157–169) on the configurations `A′` with
values in `𝔤^c`: at a configuration with values in `𝔤` (Hermitian fields `A′`) the functional `V`
of (157) (F.md:87–93) is real, so its functional derivative `δV/δA′` takes values in `𝔤`. The
chart enters as a VARIABLE `Φ` with the hypotheses (1) holomorphic, bounded and zero at `0` on the
layered ball, (2) `Φ′(0) H = 1`, (4) `Φ(Z⋆) = Φ(Z)⋆` (the list of lane BAL-AVG; (3), locality, is
not used here); the (0.4) chart `structureNewCoordC contourFamily 1 (retainedBonds …)` and
`H = towerFlatVariationalH` are the instance.

* `norm_ofFun_star_curlScaling`, `exists_starCLM_curlScaling`: the adjoint is a real-linear
  isometry of the curl-aware norms;
* `weightedWilsonActionC_one_star`: the action of the flat background is conjugation real;
* `exists_structureNewCoordC_star`: the (0.4) chart satisfies (1) and (4) on the layered ball —
  (4) from `towerNewCoordC = towerNewCoord` (self-adjoint values) on Hermitian fields near `0`
  (`exists_towerNewCoordC`) and the identity principle on the self-adjoint part
  (`AnalyticOnNhd.apply_star_eq`);
* `exists_towerFlatLinearizingMap_star`: `D(A′⋆) = D(A′)⋆` at the (0.4) chart, the instance of
  `linearizingMap_conj_of_fderiv` (CMP 102b (49)–(55) on `𝔤^c`);
* `isHermitian_of_hasFDerivAt_linearizingMap_action` (**(ii) of the interface of (98) for a
  variable chart**, (1), (2), (4), `H` real): at a Hermitian `A′` every field `f` representing the
  derivative of `V` in the trace pairing is Hermitian (`Matrix.isHermitian_of_hasFDerivAt_of_conj`);
  `exists_isHermitian_towerFlatLinearizingMap_action`: its (0.4) instance;
  `exists_hasFDerivAt_towerFlatLinearizingMap_action_isHermitian`: (i) and (ii) together;
  witness of the Hermitian ball hypothesis: `exists_mem_ball_ne_zero_star_eq_layerCurlScaling`.

Properties of the averaging used by the instance: the root average (0.4) only through
`exists_towerNewCoordC` (any contour choice in the normaliser) and
`exists_structureNewCoordC_domain`; `contourFamily` (CMP 109 (0.4); DATA-ID) for `D` because
`towerFlatVariationalH` is a right inverse of `Φ′(0)` for that family. For `Ω₀` a proper subset of
the torus `H` is the torus-geometry operator (Divergences E2-ROUTE).
-/

@[expose] public section

open Complex Metric Filter Topology Finset
open scoped ComplexConjugate

namespace LatticeGauge

/-! ### The adjoint on the curl-aware norms -/

section Norm

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)
  [Fintype X] [Fintype ι]

/-- **The adjoint is an isometry of the curl-aware norms**: `‖Z⋆‖ = ‖Z‖`, since `‖a⋆‖ = ‖a‖` and
`curl (Z⋆) = (curl Z)⋆` (`curlC_star`). -/
theorem norm_ofFun_star_curlScaling {sc : X → ℝ} {hsc : ∀ x, 0 < sc x}
    (Z : ScaledSup (curlScaling (A := A) e sc hsc)) :
    ‖ScaledSup.ofFun (curlScaling (A := A) e sc hsc) (star (ScaledSup.toFun Z))‖ = ‖Z‖ := by
  have key (W : ScaledSup (curlScaling (A := A) e sc hsc)) :
      ‖ScaledSup.ofFun (curlScaling (A := A) e sc hsc) (star (ScaledSup.toFun W))‖ ≤ ‖W‖ := by
    refine (ScaledSup.norm_le_iff (norm_nonneg W)).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
    · rw [ScaledSup.toFun_ofFun, Pi.star_apply, norm_star]
      exact ScaledSup.weight_mul_norm_le W l
    · have hd : (curlScaling (A := A) e sc hsc).der (ScaledSup.toFun
          (ScaledSup.ofFun (curlScaling (A := A) e sc hsc) (star (ScaledSup.toFun W)))) p =
          star ((curlScaling (A := A) e sc hsc).der (ScaledSup.toFun W) p) :=
        curlC_star e _ p
      rw [hd, norm_star]
      exact ScaledSup.derWeight_mul_norm_le W p
  refine le_antisymm (key Z) ?_
  have h := key (ScaledSup.ofFun (curlScaling (A := A) e sc hsc) (star (ScaledSup.toFun Z)))
  rwa [ScaledSup.toFun_ofFun, star_star, ScaledSup.ofFun_toFun] at h

/-- **The adjoint of the curl-aware fields is a real-linear isometry**: `Z ↦ Z⋆` as a continuous
real-linear map of the scaled space (`norm_ofFun_star_curlScaling`). -/
theorem exists_starCLM_curlScaling {sc : X → ℝ} {hsc : ∀ x, 0 < sc x} :
    ∃ σ : ScaledSup (curlScaling (A := A) e sc hsc) →L[ℝ] ScaledSup (curlScaling (A := A) e sc hsc),
      ∀ Z, σ Z = ScaledSup.ofFun (curlScaling (A := A) e sc hsc) (star (ScaledSup.toFun Z)) := by
  let σl : ScaledSup (curlScaling (A := A) e sc hsc) →ₗ[ℝ]
      ScaledSup (curlScaling (A := A) e sc hsc) :=
    { toFun := fun Z ↦ ScaledSup.ofFun _ (star (ScaledSup.toFun Z))
      map_add' := fun Z W ↦ by
        rw [ScaledSup.toFun_add, star_add]
        rfl
      map_smul' := fun c Z ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, ScaledSup.toFun_smul,
          star_smul, Complex.star_def, Complex.conj_ofReal]
        rfl }
  exact ⟨σl.mkContinuous 1 fun Z ↦ by
    rw [one_mul]
    exact (norm_ofFun_star_curlScaling e Z).le, fun Z ↦ rfl⟩

end Norm

/-! ### The action of the flat background is real -/

section Wilson

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
  (e : ι → X)

/-- **The weighted holomorphic Wilson action at the flat background is conjugation real** for a
trace with `τ (a⋆) = conj (τ a)` and real weights: `𝒜(Z⋆) = conj 𝒜(Z)` (the transports of
`exp (i Z⋆)` are the `u ↦ (u⁻¹)⋆` images of those of `exp (i Z)`,
`coe_plaquetteHolonomy_expField_star`), for every group `Γ` of the background. -/
theorem weightedWilsonActionC_one_star {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] (τ : A →L[ℂ] ℂ) (hτ : ∀ a, τ (star a) = conj (τ a))
    (c : LatticePlaquette X ι → ℂ) (hc : ∀ p, conj (c p) = c p) (Z : LatticeLink X ι → A) :
    weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) (fun l ↦ star (Z l)) =
      conj (weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) Z) := by
  have h1 : τ 1 = conj (τ 1) := by rw [← hτ, star_one]
  rw [weightedWilsonActionC_flat, weightedWilsonActionC_flat, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coe_plaquetteHolonomy_expField_star, coe_plaquetteHolonomy_expField_star_inv, hτ, hτ, map_mul,
    hc, map_sub, map_div₀, map_add, map_ofNat, ← h1, add_comm (conj _)]

end Wilson

/-! ### The chart and the linearising map commute with the adjoint -/

section Chart

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The retained rows at `U₀ = 1` satisfy hypotheses (1) and (4) of a chart** (CMP 102b
(156)–(157) at `U₀ = 1`; the chart `Q_j(1, ·)` of CMP 99 (3.13) is real on `𝔤`): with the radius
`r` and bound `M` of `exists_structureNewCoordC_domain` (depending on `A`, `L` only), for every
contour choice, volume, depth and separated domain sequence,
`Φ = structureNewCoordC F 1 (retainedBonds …)` is holomorphic on the layered ball of radius `r`,
`Φ(0) = 0`, `‖Φ‖ ≤ M` there, and `Φ(Z⋆) = Φ(Z)⋆` there. The last clause is proved from
`towerNewCoordC = towerNewCoord` (self-adjoint values) on Hermitian fields near `0`
(`exists_towerNewCoordC`, the root average (0.4) with any contour choice in the normaliser) and
the identity principle on the self-adjoint part (`AnalyticOnNhd.apply_star_eq`). -/
theorem exists_structureNewCoordC_star [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
        AnalyticOnNhd ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z)) (ball 0 r) ∧
        structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) 0 = 0 ∧
        (∀ Z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r,
          ‖structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z)‖ ≤ M) ∧
        ∀ Z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r,
          structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω) (star (ScaledSup.toFun Z)) =
            star (structureNewCoordC F
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω) (ScaledSup.toFun Z)) := by
  obtain ⟨r, hr, M, hM, Hdom⟩ := exists_structureNewCoordC_domain (ι := ι) A L hL
  obtain ⟨r₁, hr₁, Hc⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, M, hM, fun F hF N K Mc _ ϱ Ω hΩ hN hϱ ↦ ?_⟩
  obtain ⟨han, hzero, hbd⟩ := Hdom F hF N K Mc ϱ Ω hΩ hN hϱ
  have hU : IsPreconnected ((ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
      ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r) :=
    (convex_ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r).isPreconnected.image _
      (ScaledSup.equiv (layerCurlScaling A L K N Ω)).continuous.continuousOn
  have h0 : (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ∈
      (ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r :=
    ⟨0, mem_ball_self hr, map_zero _⟩
  have hstar : ∀ x ∈ (ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
      ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r,
      star x ∈ (ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r := by
    rintro _ ⟨Z, hZ, rfl⟩
    refine ⟨ScaledSup.ofFun _ (star (ScaledSup.toFun Z)), ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_ofFun_star_curlScaling]
    exact mem_ball_zero_iff.1 hZ
  have hf : AnalyticOnNhd ℂ (structureNewCoordC F
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (retainedBonds L N K Ω))
      ((ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r) := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact (han Z hZ).comp_of_eq
      ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).symm.analyticAt _)
      ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).symm_apply_apply Z)
  have hreal : ∀ᶠ x in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      star x = x → star (structureNewCoordC F
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (retainedBonds L N K Ω) x) =
        structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) x := by
    have hP : Tendsto (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        fun l ↦ selfAdjointPartL ℝ A (x l)) (𝓝 0) (𝓝 0) :=
      (continuous_pi fun l ↦ (selfAdjointPartL ℝ A).continuous.comp (continuous_apply l)).tendsto'
        0 0 (funext fun l ↦ map_zero _)
    have hev : ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), ∀ j : Fin (K + 1),
        towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
            (fun l ↦ (Y l : A)) = fun c ↦ (towerNewCoord F
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ) Y c : A) :=
      eventually_all.2 fun j ↦
        (Hc N K 1 (towerLoopsNear_one hr₁) F (Nat.le_of_lt_succ j.2)).2.2
    filter_upwards [hP.eventually hev] with x hx hxs
    have hxe : (fun l ↦ ((selfAdjointPartL ℝ A (x l) : selfAdjoint A) : A)) = x :=
      funext fun l ↦ by
        have hm : x l ∈ selfAdjoint A := selfAdjoint.mem_iff.2 (congrFun hxs l)
        exact congrArg Subtype.val (selfAdjointPartL_coe (⟨x l, hm⟩ : selfAdjoint A))
    funext j b
    have h := congrFun (hx j) (b : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    rw [hxe] at h
    change star (towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (j : ℕ) x b) = towerNewCoordC F _ (j : ℕ) x b
    rw [h]
    exact selfAdjoint.mem_iff.1 (towerNewCoord F _ (j : ℕ) _ _).2
  exact ⟨han, hzero, hbd, fun Z hZ ↦ hf.apply_star_eq hU h0 hstar hreal ⟨Z, hZ, rfl⟩⟩

variable (A L) in
/-- **The linearising map commutes with the adjoint at the (0.4) chart** (CMP 102b (49)–(55) at
`U₀ = 1`; `D(A′)` takes values in `𝔤` on configurations with values in `𝔤`): the instance of
`linearizingMap_conj_of_fderiv` at `Φ = structureNewCoordC contourFamily 1 (retainedBonds …)`
(hypotheses (1), (4): `exists_structureNewCoordC_star`; (2): `Φ′(0) H = 1`,
`exists_rightInverse_towerFlatVariationalH`) and `H = towerFlatVariationalH` (real,
`towerFlatVariationalH_star`): there are `a > 0` and `ϱ₀`, depending on `d`, `L` and `A` only,
such that for every volume, depth, domain sequence separated by `ϱ ≥ ϱ₀`, axial order and `A′` in
the layered ball of radius `a`, `D(A′⋆) = D(A′)⋆`. -/
theorem exists_towerFlatLinearizingMap_star [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) a,
        towerFlatLinearizingMap A L K N Ω o
            (ScaledSup.ofFun (layerCurlScaling A L K N Ω) (star (ScaledSup.toFun A'))) =
          star (towerFlatLinearizingMap A L K N Ω o A') := by
  obtain ⟨r, hr, M, hM, Hst⟩ := exists_structureNewCoordC_star (ι := ι) A L hL
  obtain ⟨η', ϱ₁, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  refine ⟨min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)),
    lt_min (by positivity) (one_div_pos.2 (by positivity)),
    max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' ↦ ?_⟩
  obtain ⟨hri, -, hHn⟩ := Hri ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
  obtain ⟨han, hzero, hbd, hΦs⟩ := Hst contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ
    hN ((le_max_right _ _).trans hϱ)
  obtain ⟨σE, hσE⟩ : ∃ σ : ScaledSup (layerCurlScaling A L K N Ω) →L[ℝ]
      ScaledSup (layerCurlScaling A L K N Ω),
      ∀ Z, σ Z = ScaledSup.ofFun _ (star (ScaledSup.toFun Z)) :=
    exists_starCLM_curlScaling _
  have key := linearizingMap_conj_of_fderiv (towerFlatVariationalH A L K N Ω o) hr han hbd
    hzero hri hHn σE (starL' ℝ : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) ≃L[ℝ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A)).toContinuousLinearMap
    (fun Z ↦ by rw [hσE]; exact norm_ofFun_star_curlScaling _ Z) (fun y ↦ norm_star y)
    (fun z hz ↦ by rw [hσE]; exact hΦs z hz)
    (fun w ↦ by rw [hσE, ← towerFlatVariationalH_star hΩ o w]; rfl) hA'
  rw [hσE] at key
  exact key

end Chart

/-! ### The Hermitian clause -/

section Hermitian

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

open Classical in
/-- **(ii) of the interface of CMP 102b (98) for a variable chart** (Proposition 4, D.md:157: `V`
on configurations with values in `𝔤^c`, real on `𝔤`): let `Φ` be a chart of the layered space of
`n × n` matrix fields with hypotheses (1) holomorphic, bounded by `M` and zero at `0` on the ball
of radius `ρ`, (2) `Φ′(0) H = 1` with `‖H‖ ≤ η`, and (4) `Φ(Z⋆) = σ(Φ Z)` on the ball for a
real-linear isometry `σ` of the data with `H (σ w) = (H w)⋆` (`H` real). Then on the ball of
`linearizingMap_spec_of_fderiv`, at a Hermitian `A′`, every field `f` representing the
derivative `ℓ` of `V(A′) = 𝒜(A′ - H D(A′)) - ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl A′(p)²)`,
`D = linearizingMap (Φ - Φ′(0)) H`, in the trace pairing (`ℓ δ = ∑_b tr (δ(b) f(b))`) is
Hermitian on every link. Hypothesis (3) (locality) is not used. -/
theorem isHermitian_of_hasFDerivAt_linearizingMap_action {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y]
    (Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → Y)
    (H : Y →L[ℂ] ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (σY : Y →L[ℝ] Y)
    {ρ M η : ℝ} (hρ : 0 < ρ) (hΦ : AnalyticOnNhd ℂ Φ (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ, ‖Φ z‖ ≤ M)
    (hΦ0 : Φ 0 = 0) (hΦH : ∀ w, fderiv ℂ Φ 0 (H w) = w) (hη : ‖H‖ ≤ η)
    (hσY : ∀ y, ‖σY y‖ = ‖y‖)
    (hΦσ : ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ,
      Φ (ScaledSup.ofFun _ (star (ScaledSup.toFun z))) = σY (Φ z))
    (hHσ : ∀ w, ScaledSup.toFun (H (σY w)) = star (ScaledSup.toFun (H w)))
    {A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)}
    (hA' : A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))))
    (hs : star (ScaledSup.toFun A') = ScaledSup.toFun A')
    {ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ}
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    (hℓ : HasFDerivAt
      (fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (ScaledSup.toFun (B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B))) -
        ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
            curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A')
    (hf : ∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) : (f b).IsHermitian := by
  obtain ⟨σE, hσE⟩ : ∃ σ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℝ]
      ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
      ∀ Z, σ Z = ScaledSup.ofFun _ (star (ScaledSup.toFun Z)) :=
    exists_starCLM_curlScaling _
  have hDs : ∀ B ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))),
      linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H (σE B) =
        σY (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B) := fun B hB ↦
    linearizingMap_conj_of_fderiv H hρ hΦ hM hΦ0 hΦH hη σE σY
      (fun Z ↦ by rw [hσE]; exact norm_ofFun_star_curlScaling _ Z) hσY
      (fun z hz ↦ by rw [hσE]; exact hΦσ z hz) (fun w ↦ by rw [hσE, ← hHσ]; rfl) hB
  obtain ⟨V, hVdef⟩ : ∃ V : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → ℂ,
      V = fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (ScaledSup.toFun (B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B))) -
        ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
            curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2) := ⟨_, rfl⟩
  rw [← hVdef] at hℓ
  have hVapp (B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) :
      V B = weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (ScaledSup.toFun (B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B))) -
        ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
            curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2) :=
    congrFun hVdef B
  have hτ (x : Matrix n n ℂ) : ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (star x) =
      conj (((Fintype.card n : ℂ)⁻¹ • traceCLM n) x) := by
    simp only [_root_.smul_apply, traceCLM_apply, smul_eq_mul, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, map_mul, map_inv₀, map_natCast]
    rfl
  have hc (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      conj (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then (1 : ℂ) else 0) =
      if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then (1 : ℂ) else 0 := by
    split_ifs <;> simp
  -- `V` is conjugation real on the ball
  have hV : ∀ B ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))), V (σE B) = conj (V B) := fun B hB ↦ by
    have h2 : ScaledSup.toFun (σE B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
        (σE B))) = fun l ↦ star (ScaledSup.toFun (B - H (linearizingMap
          (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B)) l) := by
      rw [hDs B hB, ScaledSup.toFun_sub, ScaledSup.toFun_sub, hHσ, hσE, ScaledSup.toFun_ofFun,
        ← star_sub]
      rfl
    have hcurl (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
        curlC (Pi.single · 1) (ScaledSup.toFun (σE B)) p =
          star (curlC (Pi.single · 1) (ScaledSup.toFun B) p) := by
      rw [hσE]
      exact curlC_star _ _ p
    rw [hVapp, hVapp, h2, weightedWilsonActionC_one_star _ _ hτ _ hc, map_sub, map_sum]
    refine sub_right_inj.2 (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [hcurl, ← star_mul, hτ, map_mul (starRingEnd ℂ), hc, map_div₀, map_ofNat]
  let e : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →ₗ[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) :=
    { toFun := ScaledSup.toFun
      map_add' := ScaledSup.toFun_add
      map_smul' := ScaledSup.toFun_smul }
  have he : Function.Surjective e := fun M ↦ ⟨ScaledSup.ofFun _ M, rfl⟩
  have heσ (Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) :
      e (σE Z) = star (e Z) := by
    rw [hσE]
    rfl
  have hx₀ : σE A' = A' := by
    rw [hσE, hs]
    rfl
  have hreal : ∀ᶠ z in 𝓝 A', V (σE z) = star (V z) := by
    filter_upwards [isOpen_ball.mem_nhds hA'] with z hz
    exact hV z hz
  have hfe (δ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) :
      ℓ δ = ∑ b, (e δ b * f b).trace := hf δ
  exact Matrix.isHermitian_of_hasFDerivAt_of_conj σE e he heσ hx₀ hreal hℓ hfe b

open Classical in
/-- **(ii) of the interface of CMP 102b (98) at `U₀ = 1`, the (0.4) instance**: there are `a > 0`
and `ϱ₀`, depending on `d`, `L` and `n` only, such that for every volume, depth, domain sequence
separated by `ϱ ≥ ϱ₀`, axial order and Hermitian `A′` in the layered ball of radius `a`, every
field `f` representing the derivative `ℓ` of
`V(A′) = 𝒜(A′ - H D(A′)) - ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl A′(p)²)` (`D = towerFlatLinearizingMap`,
`H = towerFlatVariationalH`) in the trace pairing is Hermitian on every link: the instance of
`isHermitian_of_hasFDerivAt_linearizingMap_action` at the chart
`structureNewCoordC contourFamily 1 (retainedBonds …)` (hypotheses (1), (4):
`exists_structureNewCoordC_star`; (2): `exists_rightInverse_towerFlatVariationalH`) and the real
`H` (`towerFlatVariationalH_star`). -/
theorem exists_isHermitian_towerFlatLinearizingMap_action [Nonempty ι] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
      star (ScaledSup.toFun A') = ScaledSup.toFun A' →
      ∀ (ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ)
        (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      HasFDerivAt
        (fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
              (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
          ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' →
      (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) → ∀ b, (f b).IsHermitian := by
  obtain ⟨r, hr, M, hM, Hst⟩ := exists_structureNewCoordC_star (ι := ι) (Matrix n n ℂ) L hL
  obtain ⟨η', ϱ₁, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι)
    (Matrix n n ℂ) L hL
  refine ⟨min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)),
    lt_min (by positivity) (one_div_pos.2 (by positivity)),
    max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' hs ℓ f hℓ hf b ↦ ?_⟩
  obtain ⟨hri, -, hHn⟩ := Hri ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
  obtain ⟨han, hzero, hbd, hΦs⟩ := Hst contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ
    hN ((le_max_right _ _).trans hϱ)
  -- the adjoint of the data, continuous for the norm of the data
  let σl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ) →ₗ[ℝ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ) :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun c y ↦ by rw [RingHom.id_apply, star_smul, star_trivial] }
  let σY := σl.mkContinuous 1 fun y ↦ by
    rw [one_mul]
    exact (norm_star y).le
  have hσY (y : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ) : σY y = star y :=
    rfl
  exact isHermitian_of_hasFDerivAt_linearizingMap_action
    (fun Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦ structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (retainedBonds L N K Ω) (ScaledSup.toFun Z))
    (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) σY hr han hbd hzero hri hHn
    (fun y ↦ by rw [hσY]; exact norm_star y) (fun z hz ↦ by rw [hσY]; exact hΦs z hz)
    (fun w ↦ by rw [hσY]; exact towerFlatVariationalH_star hΩ o w) hA' hs hℓ hf b

open Classical in
/-- **(i) and (ii) of the interface of CMP 102b (98) at `U₀ = 1`** (Proposition 4, D.md:157;
(84), (90) at `J = 0`): there are `a > 0` and `ϱ₀`, depending on `d`, `L` and `n` only, such that
for every volume, depth, domain sequence separated by `ϱ ≥ ϱ₀`, axial order and `A′` in the
layered ball of radius `a`, `V` has a derivative `ℓ` at `A′` represented by a field `f` in the
trace pairing (`ℓ δ = ∑_b tr (δ(b) f(b))`, `f` the closed form of
`exists_hasFDerivAt_towerFlatLinearizingMap_action`), and `f` is Hermitian on every link when
`A′` is Hermitian. Witness of the Hermitian ball hypothesis at a nonzero field:
`exists_mem_ball_ne_zero_star_eq_layerCurlScaling`. -/
theorem exists_hasFDerivAt_towerFlatLinearizingMap_action_isHermitian [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
      ∃ (ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ)
        (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      HasFDerivAt
        (fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
              (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
          ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
      (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
      (star (ScaledSup.toFun A') = ScaledSup.toFun A' → ∀ b, (f b).IsHermitian) := by
  obtain ⟨a₁, ha₁, ϱ₁, H1⟩ := exists_hasFDerivAt_towerFlatLinearizingMap_action (ι := ι) (n := n)
    hL
  obtain ⟨a₂, ha₂, ϱ₂, H2⟩ := exists_isHermitian_towerFlatLinearizingMap_action (ι := ι) (n := n)
    hL
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, max ϱ₁ ϱ₂, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' ↦ ?_⟩
  obtain ⟨ℓ, hℓ, hℓδ⟩ := H1 ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A'
    (ball_subset_ball (min_le_left _ _) hA')
  exact ⟨ℓ, _, hℓ, hℓδ, fun hs ↦ H2 ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A'
    (ball_subset_ball (min_le_right _ _) hA') hs ℓ _ hℓ hℓδ⟩

/-- **Witness of the Hermitian ball hypothesis at a nonzero field**: for nonempty colours, every
radius `a > 0` and every layered space of `n × n` matrix fields, the ball of radius `a` contains a
nonzero Hermitian field (a real multiple of the constant field `1`). -/
theorem exists_mem_ball_ne_zero_star_eq_layerCurlScaling [Nonempty n] (N K : ℕ) [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) [Nonempty ι] {a : ℝ} (ha : 0 < a) :
    ∃ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
      A' ≠ 0 ∧ star (ScaledSup.toFun A') = ScaledSup.toFun A' := by
  obtain ⟨v, hv⟩ : ∃ v : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
      v = ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω) fun _ ↦ 1 := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg ScaledSup.toFun (hv.symm.trans h))
      ⟨0, Classical.arbitrary ι⟩
    simp only [ScaledSup.toFun_ofFun, ScaledSup.toFun_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨((a / (2 * ‖v‖) : ℝ) : ℂ) • v, ?_, smul_ne_zero (by
    exact_mod_cast (div_pos ha (by positivity)).ne') hv0, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc a / (2 * ‖v‖) * ‖v‖ = a / 2 := by field_simp
      _ < a := by linarith
  · rw [ScaledSup.toFun_smul, star_smul, Complex.star_def, Complex.conj_ofReal, hv,
      ScaledSup.toFun_ofFun]
    congr 1
    funext l
    rw [Pi.star_apply, star_one]

end Hermitian

end LatticeGauge
