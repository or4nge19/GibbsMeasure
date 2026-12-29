/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChart

/-!
# The averaging weight of one fine link and tracelessness of a layered chart: two conclusions

Two properties of a layered chart (`IsLayeredChart`) that its structural fields do not give
(`LayeredChartCounterexample`: the (0.4) chart and a quadratic perturbation of one fine link, both
layered charts with depth-free constants, have the first with no common constant at every depth, and
are not both traceless). They are named here as conclusions of the instance theorems; a premise only
in REDUCTIONS for a variable chart, with T1 and explicit constants: at a fixed depth every analytic
chart has the first with some constant, so its content is the order of constants of
an instance theorem (the constant before the depth).

* `IsLayeredLinkAveraging Φ ρ C` — **the averaging weight of one fine link**: the bound (72) of
  T. Bałaban, CMP 102 (1985) 277 (PDF p. 289), used in the kernel bound (73) of
  Proposition 3. (72) is derived in the print from T. Bałaban, *Averaging operations for lattice
  gauge theories*, CMP 98 (1985) 17 (reference [4] of CMP 102b), Proposition 5, (148)–(157): the
  one-step bound (148) `|⟨δC/δA, δA⟩| ≤ C₁″ |A| Q″|δA|`, the composition (150), the chain rule
  (153) and `Q″ Q_j″ ≤ 2 d Q″_{j+1}` (142) give (149) `|⟨δC_j/δA, δA⟩| ≤ C₃ |A| Q_j″|δA|`, `Q_j″`
  the uniform average with weight `η^d` over every link of `B^j(c₋) ∪ B^j(c₊)` (141), uniformly in
  `j`; (157) is its kernel. In the coordinates of the carrier (fine spacing `1`, `Z = η A`, rows
  dimensionless: the print's `L^j η Q_j` at the layer `K - j`; partial derivative =
  `η^{d-1}` × the `η`-scale functional derivative, CMP 98 (138)) this is
  `‖(Φ′(z) − Φ′(0)) (δ_l u) (j, c)‖ ≤ C ‖z‖ L^{K-j} / L^{(K-j) d} ‖u‖` for every fine link `l`:
  (72) with `C₃ ↦ C`, `2 ε₃ ↦ ‖z‖`. It is the single-link form of the hypothesis `hC'` of
  `norm_fderiv_linearizingChange_single_apply_le`. Its instance at the (0.4) chart at the flat
  background (`U₀ = 1`; the §F use of CMP 102b) is `isLayeredLinkAveraging_structureNewCoordC`;
  the regular-background instance is owed (T2′).
* `IsTracelessLayeredChart Φ ρ` (`n × n` matrices) — `Φ` maps traceless fields of the ball to
  traceless data (for `𝔤 = su(n)`; implicit in the print, where the averages act on
  `𝔤^c`-valued configurations). Its instance at the (0.4) chart is owed (central decoupling).

## Main definitions

* `IsLayeredLinkAveraging Φ ρ C`
* `IsTracelessLayeredChart Φ ρ`
-/

@[expose] public section

open Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The averaging weight of one fine link: the CONCLUSION of CMP 102b (72)** (PDF p. 289; the
remainder bound (157) of CMP 98 Proposition 5 on the `η`-scale; at the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed. Instances at backgrounds that are not flat:
`exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField` (at a cube field per row) and
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball` (at the plaquette bound (52)
in ball form)), entry by entry: for every `z` of the
layered ball of radius `ρ`, every row `(j, c)`, fine link `l` and value `u`, `‖(Φ′(z) − Φ′(0)) (δ_l
u) (j, c)‖ ≤ C ‖z‖ L^{K-j} / L^{(K-j) d} ‖u‖`. WEAKER than (72) in the norm on the right (`‖z‖` is
the norm of CMP 102b (43) with links and curls) and without the support statement of (149): the
locality of the rows is a separate premise. `fderiv` is total: where `Φ` is not differentiable it is
`0`, so the predicate ALONE is met by families differentiable nowhere on the ball and is NOT a
hypothesis class by itself. CERTIFIED (review RV122) AS A PREMISE ONLY together with the
differentiability of `Φ` where the bound is read: T1 (`IsLayeredChart`, analytic on the ball of
radius `ρc`) with the bound read inside the ball of radius `min ρ ρc`, or the companion E6 (every
row differentiable on the ball of radius `ρ`). At a fixed tower every chart analytic on a larger
ball has it with some `C`: its content is the constant, which every statement taking it keeps
explicit; it is falsifiable at fixed constants (`not_isLayeredLinkAveraging_and_add_sq_link`).
Instances are theorems with `ρ`, `C` before the tower: `isLayeredLinkAveraging_towerStepUnits` (with
differentiability: `isLayeredLinkAveraging_towerStepUnits_and_differentiableAt`),
`isLayeredLinkAveraging_structureNewCoordC`. Never a premise of a statement about a fixed averaging
operation. -/
def IsLayeredLinkAveraging {K N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (ρ C : ℝ) : Prop :=
  ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ, ∀ (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
    ‖fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c -
        fderiv ℂ Φ 0 (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) * ‖u‖

open scoped Matrix.Norms.L2Operator in
/-- **A traceless chart** (property (5) of a layered chart, for `𝔤 = su(n)`; not printed): `Φ`
maps the fields of the layered ball of radius `ρ` with traceless values on every link to data
with traceless values on every row. -/
def IsTracelessLayeredChart {n : Type*} [Fintype n] [DecidableEq n] {K N : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → Matrix n n ℂ)
    (ρ : ℝ) : Prop :=
  ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ,
    (∀ l, (ScaledSup.toFun z l).trace = 0) → ∀ j c, (Φ z j c).trace = 0

end LatticeGauge
