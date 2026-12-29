/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariationCubic
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapRange

/-!
# A chart of the retained rows on the layered space

T. Bałaban, CMP 102 (1985) 277, §C (journal pp. 285–289, (44)–(73)) and §F at `U₀ = 1` (F.md:87–93,
(156)–(157)): the change of variables `A = A′ − H D(A′)` (47) is built from two objects only — the
averaging operations `Q_j(η A)` of the retained rows (on `Λ_j`) and an operator `H` with
`L^j η Q_j H B = B` (45) and the bound (46). `IsLayeredChart Φ H ρ M η` is a READING: the list of
properties of the pair (`Φ` = the retained rows as a function of the field, `H`) that the abstract
pipeline of Proposition 3 without the kernel bound (73) uses (CMP 109 p. 254 says that a list of
the properties of the averaging used "is not interesting enough to do it here"), on the layered
space of `layerCurlScaling` (the norm of (43)/(152) with the curl, at the site-dependent scale):

1. `Φ` is holomorphic and bounded by `M` on the ball of radius `ρ`, `Φ 0 = 0` ((44));
2. `Φ′(0) H = 1` ((45)) and `‖H‖ ≤ η` ((46)).

`IsLayeredChart.IsReal Φ H ρ` adds reality: `Φ(Z⋆) = Φ(Z)⋆` on the ball and `H(w⋆) = (H w)⋆`
(`Q_j` and `H` map configurations with values in `𝔤` to such configurations; a READING, implicit
in the construction). Every field is a hypothesis on the data; none is a conclusion of
Propositions 3 or 4. The kernel bound (73) of Proposition 3 and the bound (98) of Proposition 4
need more: the averaging weight (72) of one fine link (a theorem about the composite of the
one-step averages, CMP 98 Proposition 5, (148)–(157)), the kernel decay of `H` and the formula
(87) of `H`. The weight (72) does not follow from these fields uniformly in the depth
(`LayeredChartCounterexample`). Both predicates hold for the (0.4) chart
`structureNewCoordC contourFamily 1 (retainedBonds …)` with `H = towerFlatVariationalH`
(`TowerLayeredChart`).

## Main definitions

* `IsLayeredChart Φ H ρ M η`: the predicate.
* `IsLayeredChart.IsReal Φ H ρ`: reality of the chart.

## Main statements (for every chart; `D = linearizingMap (Φ - Φ′(0)) H`)

* `IsLayeredChart.linearizingMap_spec` ((48)–(55) of the proof of Proposition 3, fields 1–2):
  analytic on the ball of radius `b = min (ρ / 8) (1 / (4 K η + 1))`, `K = 24 M / ρ²`;
  `Φ(A′ − H D(A′)) = Φ′(0) A′`; `‖D(A′)‖ ≤ 2 K ‖A′‖²`; the only solution in the closed ball of
  radius `4 K b²`.
* `IsLayeredChart.exists_unique_sub_linearizingMap_eq` (the range clause of Proposition 3, fields
  1–2): the constants `9`, `36` of F.md:87.
* `IsLayeredChart.exists_hasFDerivAt_action_sub_trace` ((84), (90) at `J = 0`; fields 1–2): the
  first variation of `V(A′) = 𝒜(A′ − H D(A′)) − ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl A′(p)²)` in closed form.
* `IsLayeredChart.isHermitian_of_hasFDerivAt_action`,
  `IsLayeredChart.exists_hasFDerivAt_action_isHermitian` ((i), (ii) of the interface of (98);
  fields 1–2 and `IsReal`): `f(b)` Hermitian at Hermitian `A′`.
* `IsLayeredChart.norm_action_sub_quadratic_le` ((157), fields 1–2):
  `|V(A′)| ≤ (∑_p ‖c_p‖) ‖τ‖ (36 e^{6b} + 3 K η) ‖A′‖³`, with the volume factor `∑_p ‖c_p‖`.
-/

@[expose] public section

open Complex Metric
open scoped ComplexConjugate

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **A chart of the retained rows on the layered space** (CMP 102b §C, (44)–(46), and §F at
`U₀ = 1`; a READING: the properties of the averaging operations used by the abstract pipeline of
Proposition 3 without (73)): `Φ` maps the layered space (`layerCurlScaling`) to the data of the
retained rows of every level (`retainedBonds`), `H` maps the data back. The fields: (1) `Φ` is
holomorphic and bounded by `M` on the ball of radius `ρ > 0` and `Φ 0 = 0`; (2) `Φ′(0) H = 1` and
`‖H‖ ≤ η`. The numbers `ρ`, `M`, `η` are parameters: no field is an owed bound. -/
structure IsLayeredChart {K N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω))
    (ρ M η : ℝ) : Prop where
  /-- (1) the radius is positive. -/
  pos : 0 < ρ
  /-- (1) `Φ` is holomorphic on the ball (CMP 102b (44); CMP 99a (1.12)–(1.13)). -/
  analyticOnNhd : AnalyticOnNhd ℂ Φ (ball 0 ρ)
  /-- (1) `Φ` is bounded on the ball. -/
  norm_le : ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ, ‖Φ z‖ ≤ M
  /-- (1) the flat field has the flat data. -/
  map_zero : Φ 0 = 0
  /-- (2) `L^j η Q_j H B = B` on `Λ_j` (CMP 102b (45)). -/
  fderiv_apply_H : ∀ w, fderiv ℂ Φ 0 (H w) = w
  /-- (2) `|H B| ≤ B₀ (L^j η)⁻¹ |B|` in the layered norm (CMP 102b (46)). -/
  norm_H_le : ‖H‖ ≤ η

/-- **A real chart** (a READING, implicit in the construction: `Q_j` and `H` are defined on
configurations with values in `𝔤`, CMP 109 (0.9), CMP 98 (138)): `Φ(Z⋆) = Φ(Z)⋆` on the ball of
radius `ρ` and `H(w⋆) = (H w)⋆`. -/
structure IsLayeredChart.IsReal {K N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω))
    (ρ : ℝ) : Prop where
  /-- `Φ` is real: it maps configurations with values in `𝔤` to such data. -/
  star_apply : ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
    Φ (ScaledSup.ofFun _ (star (ScaledSup.toFun z))) = star (Φ z)
  /-- `H` is real. -/
  toFun_H_star : ∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w))

namespace IsLayeredChart

variable {K N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
  {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
    ScaledSup (layerCurlScaling A L K N Ω)} {ρ M η : ℝ}

/-- **The linearising map of a chart** ((48)–(55) of the proof of CMP 102b Proposition 3, journal
pp. 285–286, for every chart; fields (1), (2)): with `K = 24 M / ρ²` and
`b = min (ρ / 8) (1 / (4 K η + 1))`, `D = linearizingMap (Φ - Φ′(0)) H` is holomorphic on the
layered ball of radius `b` and, for `‖A′‖ < b`: `Φ(A′ − H D(A′)) = Φ′(0) A′` ((48), (49)),
`‖D(A′)‖ ≤ 2 K ‖A′‖²` ((55)), and every `X` with `‖X‖ ≤ 4 K b²` and `Φ(A′ − H X) = Φ′(0) A′` is
`D(A′)` (p. 286: "there exists exactly one fixed point"). -/
theorem linearizingMap_spec (hΦ : IsLayeredChart Φ H ρ M η) :
    AnalyticOnNhd ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H)
        (ball 0 (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))) ∧
      ∀ B ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
          (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))),
        Φ (B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B)) = fderiv ℂ Φ 0 B ∧
        ‖linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B‖ ≤
          2 * (24 * M / ρ ^ 2) * ‖B‖ ^ 2 ∧
        ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          ‖X‖ ≤ 4 * (24 * M / ρ ^ 2) * min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) ^ 2 →
          Φ (B - H X) = fderiv ℂ Φ 0 B →
            X = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B := by
  obtain ⟨hDan, hD⟩ := linearizingMap_spec_of_fderiv H hΦ.pos hΦ.analyticOnNhd hΦ.norm_le
    hΦ.map_zero hΦ.fderiv_apply_H hΦ.norm_H_le
  exact ⟨hDan, fun B hB ↦ ⟨(hD B hB).1, (hD B hB).2.1,
    fun X hX hXe ↦ (hD B hB).2.2 X (mem_closedBall_zero_iff.2 hX) hXe⟩⟩

/-- **The range of the change of variables of a chart** (CMP 102b Proposition 3, p. 289: "the
range of this transformation contains the set (43) with `ε₂ ≤ ¼ ε₃`"; (59)–(62); the constants
`9`, `36` of F.md:87; fields (1), (2)): with `K = 24 M / ρ²`,
`β = min (min (ρ / 8) (1 / (4 K η + 1))) (1 / (4 η (2 K) + 1))`, for `36 c ≤ β / 2` every `A₀`
with `‖A₀‖ < 9 c` is `A′ − H D(A′)` for exactly one `A′` with `‖A′‖ ≤ 36 c`, and `‖A′‖ < 36 c`
(`exists_unique_sub_linearizingMap_eq_of_fderiv`). -/
theorem exists_unique_sub_linearizingMap_eq [FiniteDimensional ℂ A]
    (hΦ : IsLayeredChart Φ H ρ M η) {c : ℝ}
    (hc : 36 * c ≤ min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))
      (1 / (4 * η * (2 * (24 * M / ρ ^ 2)) + 1)) / 2)
    {A₀ : ScaledSup (layerCurlScaling A L K N Ω)} (hA₀ : ‖A₀‖ < 9 * c) :
    ∃ A', ‖A'‖ < 36 * c ∧ A' - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H A') = A₀ ∧
      ∀ A'' : ScaledSup (layerCurlScaling A L K N Ω), ‖A''‖ ≤ 36 * c →
        A'' - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H A'') = A₀ → A'' = A' :=
  exists_unique_sub_linearizingMap_eq_of_fderiv H hΦ.pos hΦ.analyticOnNhd hΦ.norm_le
    hΦ.map_zero hΦ.fderiv_apply_H hΦ.norm_H_le hc hA₀

/-- **`V` vanishes to third order, for every chart** ((55), (157) at `U₀ = 1`; fields (1), (2);
`norm_action_sub_quadratic_linearizingMap_le`): for every trace `τ`, plaquette weights `c`, group
`Γ` of the flat background and `‖A′‖ < b`,
`‖𝒜(A′ − H D(A′)) − ½ ∑_p c_p τ (curl A′(p)²)‖ ≤ (∑_p ‖c_p‖) ‖τ‖ (36 e^{6b} + 3 K η) ‖A′‖³`. -/
theorem norm_action_sub_quadratic_le (hΦ : IsLayeredChart Φ H ρ M η) {Γ : Type*} [Group Γ]
    [MulAction Γ A] [IsScalarTower Γ A A] (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ)
    {B : ScaledSup (layerCurlScaling A L K N Ω)}
    (hB : B ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))) :
    ‖weightedWilsonActionC (Pi.single · 1) τ c (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Γ)
        (ScaledSup.toFun (B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B))) -
      ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
        curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)‖ ≤
      (∑ p, ‖c p‖) * ‖τ‖ * (36 * Real.exp (6 * min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) +
        3 * (24 * M / ρ ^ 2) * η) * ‖B‖ ^ 3 :=
  norm_action_sub_quadratic_linearizingMap_le τ hτ c Φ H hΦ.pos hΦ.analyticOnNhd hΦ.norm_le
    hΦ.map_zero hΦ.fderiv_apply_H hΦ.norm_H_le hB

end IsLayeredChart

/-! ### The first variation and the Hermitian clause for `n × n` matrices -/

namespace IsLayeredChart

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {K N : ℕ} [NeZero N]
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  {Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → (j : Fin (K + 1)) →
    retainedBonds L N K Ω j → Matrix n n ℂ}
  {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ) →L[ℂ]
    ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)} {ρ M η : ℝ}

open Classical in
/-- **The first variation of `V` for every chart** ((84), (90) at `J = 0`, D.md:67, :111;
F.md:87–93; fields (1), (2)): for `A′` in the layered ball of radius
`b = min (ρ / 8) (1 / (4 K η + 1))`, `V(A′) = 𝒜(A′ − H D(A′)) − ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl A′(p)²)`
(`𝒜` the Wilson action of the plaquettes contained in `Ω₀ = Ω 0` at the flat background,
`D = linearizingMap (Φ - Φ′(0)) H`) has a derivative `ℓ` at `A′` with `ℓ δ = ∑_b tr (δ(b) f(b))`,
`f = (1 − 𝔇ᵀ Hᵀ) ∇𝒜(A′ − H D(A′)) − n⁻¹ ∂ᵀ c ∂ A′` in the matrix units, `𝔇 = D′(A′)`
(`exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub_trace`). Bałaban's `δV/δA′` is `n f`. -/
theorem exists_hasFDerivAt_action_sub_trace (hΦ : IsLayeredChart Φ H ρ M η)
    {A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)}
    (hA' : A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))) :
    ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ, HasFDerivAt
      (fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (ScaledSup.toFun (B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B))) -
        ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
            then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
          (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
            curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
      ∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * (∑ i, ∑ j,
        (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
            (ScaledSup.toFun (A' - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H A')))
            (Pi.single b (Matrix.single i j (1 : ℂ))) -
          fderiv ℂ (weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
            (ScaledSup.toFun (A' - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H A')))
            (ScaledSup.toFun (H (fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H) A'
              (ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω)
                (Pi.single b (Matrix.single i j (1 : ℂ)))))))) • Matrix.single j i (1 : ℂ) -
        (Fintype.card n : ℂ)⁻¹ • ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          ((if p.corners (Pi.single · 1) ⊆
            (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0) *
          curl (Pi.single · 1) (Pi.single b (1 : ℂ)) p) •
          curlC (Pi.single · 1) (ScaledSup.toFun A') p)).trace :=
  exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub_trace (Pi.single · 1) _
    (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)) H
    ((hΦ.linearizingMap_spec.1 A' hA').differentiableAt)

open Classical in
/-- **(ii) of the interface of CMP 102b (98) for every chart** (Proposition 4, journal p. 292, on
configurations with values in `𝔤^c`; fields (1), (2) and `IsReal`): at a Hermitian `A′` in the
layered ball of radius `b`, every field `f` representing the derivative `ℓ` of
`V(A′) = 𝒜(A′ − H D(A′)) − ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl A′(p)²)` in the trace pairing is Hermitian
on every link (`isHermitian_of_hasFDerivAt_linearizingMap_action`, with the adjoint of the data as
the real structure). -/
theorem isHermitian_of_hasFDerivAt_action (hΦ : IsLayeredChart Φ H ρ M η)
    (hR : IsLayeredChart.IsReal Φ H ρ)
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
  exact isHermitian_of_hasFDerivAt_linearizingMap_action Φ H σY hΦ.pos hΦ.analyticOnNhd
    hΦ.norm_le hΦ.map_zero hΦ.fderiv_apply_H hΦ.norm_H_le (fun y ↦ by rw [hσY]; exact norm_star y)
    (fun z hz ↦ by rw [hσY]; exact hR.star_apply z hz)
    (fun w ↦ by rw [hσY]; exact hR.toFun_H_star w) hA' hs hℓ hf b

open Classical in
/-- **(i) and (ii) of the interface of CMP 102b (98) for every chart** (Proposition 4, journal
p. 292; (84), (90) at `J = 0`; fields (1), (2) and `IsReal`): for `A′` in the layered ball of
radius `b`, `V` has a derivative `ℓ` at `A′` represented by a field `f` in the trace pairing
(`ℓ δ = ∑_b tr (δ(b) f(b))`), and `f` is Hermitian on every link when `A′` is Hermitian. -/
theorem exists_hasFDerivAt_action_isHermitian (hΦ : IsLayeredChart Φ H ρ M η)
    (hR : IsLayeredChart.IsReal Φ H ρ)
    {A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)}
    (hA' : A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))) :
    ∃ (ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ)
      (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      HasFDerivAt
        (fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B))) -
          ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
      (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
      (star (ScaledSup.toFun A') = ScaledSup.toFun A' → ∀ b, (f b).IsHermitian) := by
  obtain ⟨ℓ, hℓ, hℓδ⟩ := hΦ.exists_hasFDerivAt_action_sub_trace hA'
  exact ⟨ℓ, _, hℓ, hℓδ, fun hs ↦ hΦ.isHermitian_of_hasFDerivAt_action hR hA' hs hℓ hℓδ⟩

end IsLayeredChart

end LatticeGauge
