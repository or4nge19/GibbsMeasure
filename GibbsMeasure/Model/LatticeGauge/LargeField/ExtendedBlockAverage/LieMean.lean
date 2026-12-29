/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Faithful
public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter.LieMean
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.NondegenerateMatrix
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.Inverse

/-!
# The threshold of the block average on the mean in `sl(n, ℂ)`, and [CA]'s branch (a)

[CA] I:L808–812 (`theorem_0_complete_account_raw_I.tex` @5d883a6) fixes `ω_M(L) > 0` "such that
the formulas of [B-CMP109, (0.10)–(0.12)] are defined on configurations whose plaquette variables
lie within `ω_M(L)` of `1`", and (a) (L828–833) is the symmetrised average (0.11)–(0.12) on the
inner mean (0.10), every logarithm the intrinsic one of `G`. For `G = SU(n)`, `Gᶜ = SL(n, ℂ)`,
the mean read here is the Lie mean `NormedSpace.lieExpMean sl(n, ℂ)` (CMP 109 (0.10) in
`𝔤ᶜ = sl(n, ℂ)`, no radius and no tolerance; `Matrix.eventually_lieExpMean_sl_eq`). The Lie-mean
predicate `IsLieMeanThreshold` and the Lie-mean `𝓜` (`lieMeanExtendedBlockAverageMap`) are a
reading of CMP 109 §0, DIFFERENT: the predicate asks for NONDEGENERATE barycenters of the
families it reads (the analytic reading of CMP 109 p. 253, Divergences DEF-AVERAGE-BRANCH,
coordinator ruling r107), so at every threshold the Lie mean of every family it reads is CMP 109's
analytic operation (`LatticeGauge.IsLieMeanThreshold.exists_analyticAt_lieExpMean`, from
`Matrix.eventually_lieExpMean_sl_eq_of_isNondegenerate`); the predicate is NOT proved equal to
the source domain (Codex RV27 §1).

* `LatticeGauge.IsLieMeanThreshold ι n L ω`: the Lie-mean predicate. `ω > 0` and, on every torus,
  for every coarse link `c`, every field of `S_c(ω)` and every offset `m` of a block, the two
  families of transports read by (0.12) (the contours from `c₋` to `x`, and from `x'` to `c₊`)
  have nondegenerate barycenters in `sl(n, ℂ)` (so they lie in the domain of the mean,
  `LatticeGauge.IsLieMeanThreshold.mem_lieExpMeanDomain`), and the loop
  `𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(-c)` on the means (`LatticeGauge.lieMeanBlockLoop`) lies in the
  domain of the intrinsic logarithm (it is `exp (i Y)`, `Y` in `Matrix.intrinsicLogDomain`);
* `LatticeGauge.eventually_isNondegenerate_of_mem_smallContourSet`: for all small `ε`, families
  of transports along contours within `ε` of each other, and their reversals, are nondegenerate;
* `LatticeGauge.lieMeanBlockAverage L N U c`: [CA]'s branch (a) on `c`,
  `exp (i ∑ₘ L^{-d} log_G(loop m)) U(c)`, `log_G = Matrix.intrinsicLog`;
* `LatticeGauge.eventually_contourLieMean_eq_of_isFaithfulOn`: for all small chart radii `r`, at
  every pair `(r, ε)` faithful on `S_c(ω)` the carrier's averaged contour variables at both ends
  are the means in `sl(n, ℂ)`, and the families are in the domain (the determinant argument,
  `Matrix.eventually_isExpBarycenter_isLieExpBarycenter_sl`, and uniqueness within `r`);
* `LatticeGauge.eventually_toUnitary_torusSpecialUnitaryExtendedBlockAverageMap_eq_fin_two`
  ((C1) for `SU(2)`): for all small `r`, at every threshold of the Lie-mean predicate and every
  pair `(r, ε)` faithful on `S_c(ω)`, the carrier's extended map on `S_c(ω)` is [CA]'s branch (a)
  built from the mean in `sl(2, ℂ)` with intrinsic logarithms;
* `LatticeGauge.eventually_isLieMeanThreshold_fin_two` (witness): every small threshold satisfies
  the Lie-mean predicate, for `SU(2)`; and
  `LatticeGauge.eventually_eventually_isLieMeanThreshold_and_extendedBlockAverageMap_eq_fin_two`:
  for all small `r`, all small `ω` are thresholds of the Lie-mean predicate at which the pair
  `(r, κ ω)` is faithful on `S_c(ω)` and the carrier's extended map on `S_c(ω)` is branch (a).
* `LatticeGauge.lieMeanExtendedBlockAverageMap ω`: the Lie-mean `𝓜` ([CA] L828–842) as a
  definition, without tolerances: branch (a) on `S_c(ω)` (`lieMeanBlockGenerator`), branch (b)
  the double-contour average (0.4) of intrinsic logarithms where all of them are defined
  (`intrinsicBlockAverageGenerator`, `intrinsicBlockAverageDomain`), the straight transport
  otherwise; on `S_c(ω)` at a threshold of the Lie-mean predicate it is `lieMeanBlockAverage`
  (`coe_lieMeanExtendedBlockAverageMap_of_mem`), and for `SU(2)` the carrier's extended map at
  every pair faithful on `S_c(ω)` of small radius is this map
  (`eventually_torusSpecialUnitaryExtendedBlockAverageMap_eq_lieMean_fin_two`), so it is a
  tolerance-free `𝓜` of every [CA]-order statement of the carrier
  (`exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two`).

NOT proved: that every threshold of the Lie-mean predicate is admissible at a pair faithful on
`S_c(ω)` (one radius for all of `S_c(ω)`; Divergences DEF-AVERAGE-BRANCH). The predicate's witness
for every `n ≥ 1`, at the explicit window `(2 (d + 1) L)² √n ω < 1 / (200 n)`, is
`LatticeGauge.isLieMeanThreshold_of_lt` (`…ExtendedBlockAverage.LieMeanNondegenerate`).
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

variable (ι n L) in
/-- **The Lie-mean threshold of the block average** ([CA] I:L808–812: `ω_M(L) > 0` such that the
formulas of CMP 109 (0.10)–(0.12) are defined on the configurations whose plaquette variables lie
within `ω_M(L)` of `1`), with the Lie mean in `sl(n, ℂ)` and [CA]'s intrinsic logarithms:
`ω > 0` and, on every torus, for every coarse link `c`, every field of `S_c(ω)` and every offset
`m` of a block, (0.10)–(0.11) are defined and analytic on the two families of transports that
(0.12) reads (the contours of `contourFamily m` from `c₋`, and of `contourFamily (-m)` from
`x' = c₋ + ∑ m ν e ν + L e_μ`, which end at `c₊`): each has a NONDEGENERATE barycenter in
`sl(n, ℂ)` within some radius (`NormedSpace.IsNondegenerateLieExpBarycenter`; so it lies in
`lieExpMeanDomain sl(n, ℂ)`, `IsLieMeanThreshold.mem_lieExpMeanDomain`, and its Lie mean is
analytic there, `IsLieMeanThreshold.exists_analyticAt_lieExpMean`); and the logarithm of (0.12)
is defined: the loop on the means (`lieMeanBlockLoop`) is `exp (i Y)` with `Y` in the
intrinsic-logarithm domain. No chart radius and no contour tolerance. The analytic
(nondegenerate) reading of CMP 109 (0.10), DIFFERENT: CMP 109 p. 253 asks for an analytic
operation and nondegeneracy is the sufficient condition proved here; NOT proved equal to the
source domain (Divergences DEF-AVERAGE-BRANCH). Witness, every `n ≥ 1`: every `ω > 0` with
`(2 (d + 1) L)² √n ω < 1 / (200 n)` (`isLieMeanThreshold_of_lt`, `eventually_isLieMeanThreshold`);
for `SU(2)` also `eventually_isLieMeanThreshold_fin_two`. -/
def IsLieMeanThreshold (ω : ℝ) : Prop :=
  0 < ω ∧ ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
    ∀ U ∈ doubleBlockSmallSet n L N ω c, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      (∃ (r : ℝ) (X : contourFamily m → Matrix n n ℂ) (V : Matrix n n ℂ),
        IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r
          (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
            (torusBlockCenter L N c.site) Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) X V) ∧
      (∃ (r : ℝ) (X : contourFamily (-m) → Matrix n n ℂ) (V : Matrix n n ℂ),
        IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r
          (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
            (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
              L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ)) X V) ∧
      lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L
          (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m ∈
        (fun Y : selfAdjoint (Matrix n n ℂ) ↦ exp (Complex.I • (Y : Matrix n n ℂ))) ''
          Matrix.intrinsicLogDomain n

/-- **At a threshold of the Lie-mean predicate both families read by (0.12) lie in the domain of
the Lie mean** (a nondegenerate barycenter is the mean,
`NormedSpace.IsNondegenerateLieExpBarycenter.mem_lieExpMeanDomain_and_lieExpMean_eq`), and the
loop on the means lies in the image of the intrinsic-logarithm domain. -/
theorem IsLieMeanThreshold.mem_lieExpMeanDomain {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω)
    (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (hU : U ∈ doubleBlockSmallSet n L N ω c) (m : ι → ℤ)
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site) Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
      lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
    (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) ∈
      lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
    lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L
        (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m ∈
      (fun Y : selfAdjoint (Matrix n n ℂ) ↦ exp (Complex.I • (Y : Matrix n n ℂ))) ''
        Matrix.intrinsicLogDomain n := by
  obtain ⟨⟨_, _, _, h₁⟩, ⟨_, _, _, h₂⟩, h₃⟩ := hT.2 N c U hU m hm
  exact ⟨h₁.mem_lieExpMeanDomain_and_lieExpMean_eq.1, h₂.mem_lieExpMeanDomain_and_lieExpMean_eq.1,
    h₃⟩

/-- **At every threshold of the Lie-mean predicate the Lie mean of every family it reads is
analytic there** ((M1)–(M2) on the predicate's whole domain; CMP 109 p. 253 and (0.10): the mean
is an analytic operation): on every torus, for every coarse link `c`, every field of `S_c(ω)` and
every offset `m` of a block, each of the two families `F` read by (0.12) has a function `ψ` with
`ψ F = lieExpMean sl(n, ℂ) F`, analytic at every family near `F`, such that every family of
determinant `1` near `F` lies in the domain of the Lie mean with mean `ψ`: the Lie mean is, near
`F`, the restriction to `SL(n, ℂ)^ι` of an analytic function
(`Matrix.exists_analyticAt_lieExpMean_sl_of_isNondegenerate`). -/
theorem IsLieMeanThreshold.exists_analyticAt_lieExpMean {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (hU : U ∈ doubleBlockSmallSet n L N ω c) (m : ι → ℤ)
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    (∃ ψ : (contourFamily m → Matrix n n ℂ) → Matrix n n ℂ,
      ψ (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site) Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) =
        lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
          (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
            (torusBlockCenter L N c.site) Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∧
      ∀ᶠ F in 𝓝 (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site) Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)),
        AnalyticAt ℂ ψ F ∧ ((∀ j, (F j).det = 1) →
          F ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
            lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule F = ψ F)) ∧
    (∃ ψ : (contourFamily (-m) → Matrix n n ℂ) → Matrix n n ℂ,
      ψ (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) =
        lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
          (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
            (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
              L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ)) ∧
      ∀ᶠ F in 𝓝 (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)),
        AnalyticAt ℂ ψ F ∧ ((∀ j, (F j).det = 1) →
          F ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
            lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule F = ψ F)) := by
  obtain ⟨h₁, h₂, -⟩ := hT.2 N c U hU m hm
  exact ⟨Matrix.exists_analyticAt_lieExpMean_sl_of_isNondegenerate h₁,
    Matrix.exists_analyticAt_lieExpMean_sl_of_isNondegenerate h₂⟩

/-- **[CA]'s branch (a) of the extended block average** ([CA] I:L831–833) on the coarse link `c`:
Bałaban's symmetrised average CMP 109 (0.12) on the inner mean (0.10) in `sl(n, ℂ)`,
`exp (i ∑ₘ L^{-d} log_G (𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(-c))) U(c)`, every logarithm the intrinsic
logarithm of `SU(n)` (`Matrix.intrinsicLog`); `U(c)` is the transport along the straight path of
`c`. A matrix; [CA] reads it on `S_c(ω)` at a threshold of `IsLieMeanThreshold`. -/
noncomputable def lieMeanBlockAverage (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) : Matrix n n ℂ :=
  exp (Complex.I • ∑ m ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      (Matrix.intrinsicLog (lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
        (Pi.single · 1) L (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m) :
          Matrix n n ℂ)) *
    ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)

/-- **At a pair faithful on `S_c(ω)` of small chart radius the carrier's averaged contour
variables are the Lie means in `sl(n, ℂ)`**: for all small `r`, every `ε`, `ω` with
`IsFaithfulOn r ε ω`, on every torus, coarse link `c`, field of `S_c(ω)`, offset `m` of a block
and end `y` of `c`, the family `F` of transports along the contours of `contourFamily m` from `y`
and the family of their adjoints are in `lieExpMeanDomain sl(n, ℂ)`, with means
`contourBarycenter r ε` and its adjoint. The barycenter within `r` of a family of determinant `1`
is a barycenter in `sl(n, ℂ)` (`Matrix.eventually_isExpBarycenter_isLieExpBarycenter_sl`), the
only one within `r` (`NormedSpace.eventually_isExpBarycenter_unique`), and so is its adjoint for
the adjoint family (`NormedSpace.eventually_isExpBarycenter_star`). -/
theorem eventually_contourLieMean_eq_of_isFaithfulOn :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε ω : ℝ, IsFaithfulOn ι n L r ε ω →
      ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
        ∀ U ∈ doubleBlockSmallSet n L N ω c, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
          ∀ y : ι → ZMod (L * N), (y = torusBlockCenter L N c.site ∨
            y = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) →
            ((fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
                  lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
              contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1)
                  (toUnitaryField U) y m =
                ((contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m :
                  unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∧
            ((fun Γ : contourFamily m ↦ star ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y
                Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
                  lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
              lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
                  (fun Γ : contourFamily m ↦ star ((pathHolonomy (Pi.single · 1)
                    (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) =
                star ((contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m :
                  unitary (Matrix n n ℂ)) : Matrix n n ℂ)) := by
  have hsl := (eventually_all_finset (blockOffsets (ι := ι) L)).2 fun m _ ↦
    Matrix.eventually_isExpBarycenter_isLieExpBarycenter_sl (n := n) (ι := contourFamily m)
  have hst := (eventually_all_finset (blockOffsets (ι := ι) L)).2 fun m _ ↦
    eventually_isExpBarycenter_star (A := Matrix n n ℂ) (ι := contourFamily m)
  have hun := (eventually_all_finset (blockOffsets (ι := ι) L)).2 fun m _ ↦
    eventually_isExpBarycenter_unique ℂ (A := Matrix n n ℂ) (ι := contourFamily m)
  filter_upwards [hsl, hst, hun] with r hsl hst hun ε ω hf N _ c U hU m hm y hy
  have hB := (hf N c U hU m hm y hy).1
  set B := contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m
  set F := fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
    unitary (Matrix n n ℂ)) : Matrix n n ℂ) with hF
  have hSU (Γ : contourFamily m) : F Γ ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [hF]
    dsimp only
    rw [pathHolonomy_toUnitaryField]
    exact (pathHolonomy (Pi.single · 1) U y Γ).2
  have hdet (Γ : contourFamily m) : (F Γ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.1 (hSU Γ)).2
  have hdet' (Γ : contourFamily m) : (star (F Γ)).det = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hdet Γ, star_one]
  have hunit (Γ : contourFamily m) : F Γ ∈ unitary (Matrix n n ℂ) :=
    (pathHolonomy (Pi.single · 1) (toUnitaryField U) y (Γ : List (ι × Bool))).2
  have hUu (Γ : contourFamily m) : IsUnit (F Γ) := (Unitary.isUnit_coe (U := ⟨_, hunit Γ⟩))
  have hUu' (Γ : contourFamily m) : IsUnit (star (F Γ)) :=
    Unitary.isUnit_coe (U := star ⟨_, hunit Γ⟩)
  have h₁ := hsl m hm F B hdet hB
  have hu₁ (W : Matrix n n ℂ) (hW : IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
      r F W) : W = B := hun m hm F W B hUu hW.isExpBarycenter hB
  have hB' := hst m hm F B hunit hB
  have h₂ := hsl m hm (fun Γ ↦ star (F Γ)) (star (B : Matrix n n ℂ)) hdet' hB'
  have hu₂ (W : Matrix n n ℂ) (hW : IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
      r (fun Γ ↦ star (F Γ)) W) : W = star (B : Matrix n n ℂ) :=
    hun m hm _ W _ hUu' hW.isExpBarycenter hB'
  exact ⟨⟨mem_lieExpMeanDomain_of_unique h₁ hu₁, lieExpMean_eq_of_unique h₁ hu₁⟩,
    ⟨mem_lieExpMeanDomain_of_unique h₂ hu₂, lieExpMean_eq_of_unique h₂ hu₂⟩⟩

/-- **(C1) for `SU(2)`: on `S_c(ω)` the carrier's extended map is [CA]'s branch (a)** ([CA]
I:L808–812, L831–833): for all small chart radii `r`, at every threshold `ω` of the Lie-mean
predicate (`IsLieMeanThreshold`) and every pair `(r, ε)` faithful on `S_c(ω)`, on every torus,
for every coarse link `c` and every field of `S_c(ω)`, the extended map
`torusSpecialUnitaryExtendedBlockAverageMap r ε ω` on `c` is `lieMeanBlockAverage`: its averaged
contour variables are the Lie means in `sl(2, ℂ)`
(`eventually_contourLieMean_eq_of_isFaithfulOn`), its loops are the loops on the means
(`coe_barycentricBlockLoop_eq_lieMeanBlockLoop`), in `SU(2) ∖ {-1}` by the predicate
(`Matrix.mem_image_intrinsicLogDomain_fin_two_iff`), where the principal logarithm is the
intrinsic one (`Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`) and the generator is traceless. -/
theorem eventually_toUnitary_torusSpecialUnitaryExtendedBlockAverageMap_eq_fin_two :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε ω : ℝ, IsLieMeanThreshold ι (Fin 2) L ω →
      IsFaithfulOn ι (Fin 2) L r ε ω → ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
        ∀ U ∈ doubleBlockSmallSet (Fin 2) L N ω c,
          ((torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U c :
              Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
            lieMeanBlockAverage L N U c := by
  filter_upwards [eventually_contourLieMean_eq_of_isFaithfulOn (ι := ι) (n := Fin 2) (L := L)]
    with r h ε ω hT hf N _ c U hU
  have hloop (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      ((barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U)
        (torusBlockCenter L N c.site) c.dir m : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) =
      lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1) L
        (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m :=
    coe_barycentricBlockLoop_eq_lieMeanBlockLoop (h ε ω hf N c U hU m hm _ (Or.inl rfl)).1.2
      (h ε ω hf N c U hU m hm _ (Or.inr rfl)).2.2
  have hSU (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      ((barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U)
        (torusBlockCenter L N c.site) c.dir m : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ((barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U)
        (torusBlockCenter L N c.site) c.dir m : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
    have h' := (hT.2 N c U hU m hm).2.2
    rw [← hloop m hm] at h'
    exact Matrix.mem_image_intrinsicLogDomain_fin_two_iff.1 h'
  have hlog (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      (Matrix.intrinsicLog (lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule
        (Pi.single · 1) L (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        (Unitary.argSelfAdjoint (barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U)
          (torusBlockCenter L N c.site) c.dir m) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← hloop m hm, Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two (hSU m hm).1 (hSU m hm).2]
  have htr : ((torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator, barycentricBlockAverageGenerator]
    simp only [Matrix.trace_sum, Matrix.trace_smul, neg_I_smul_cfc_log_coe_unitary]
    exact Finset.sum_eq_zero fun q hq ↦ smul_eq_zero_of_right _
      (Matrix.specialUnitaryGroup.trace_argSelfAdjoint_eq_zero_fin_two (hSU q hq).1 (hSU q hq).2)
  have key := toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_of_trace_eq_zero r ε U c htr
  rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem hU]
  have hc : ((torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c :
      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBarycentricBlockAverageMap r ε L
        N U c) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hc, key, torusBarycentricBlockAverageMap, barycentricBlockAverage, lieMeanBlockAverage,
    Submonoid.coe_mul, selfAdjoint.expUnitary_coe, pathHolonomy_toUnitaryField]
  refine congrArg₂ (· * ·) (congrArg exp (congrArg (Complex.I • ·) ?_)) rfl
  change barycentricBlockAverageGenerator r ε (Pi.single · 1) L (toUnitaryField U)
    (torusBlockCenter L N c.site) c.dir = _
  rw [barycentricBlockAverageGenerator]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [neg_I_smul_cfc_log_coe_unitary, hlog m hm]

/-- **Small pairs `(r, κ ω)` are faithful on `S_c(ω)` and admissible**: for all small chart radii
`r`, then all small thresholds `ω`, at the contour tolerance `κ ω` (`contourToleranceFactor`)
(`eventually_isFaithfulTolerance`, `eventually_isBarycentricThreshold_mul`,
`IsFaithfulTolerance.isFaithfulOn`). -/
theorem eventually_eventually_isFaithfulOn_isBarycentricThreshold [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      IsFaithfulOn ι n L r (contourToleranceFactor ι n L * ω) ω ∧
        IsBarycentricThreshold ι n L r (contourToleranceFactor ι n L * ω) ω := by
  have hκ := contourToleranceFactor_pos (ι := ι) (n := n) L
  filter_upwards [eventually_isFaithfulTolerance (ι := ι) (n := n) L,
    eventually_isBarycentricThreshold_mul (ι := ι) (n := n) (L := L)] with r hf ha
  filter_upwards [eventually_nhdsGT_zero_mul_left hκ hf, ha] with ω hf' ha'
  exact ⟨hf'.isFaithfulOn ha', ha'⟩

/-- **Close contours carry nondegenerate families**, for `SU(n)` and every `n`: for all small `ε`,
for every offset `m` of a block, every field `U` and every site `y`, if the contours of
`contourFamily m` from `y` carry transports within `ε` of each other, then the family of those
transports and the family of the transports along the reversed contours (`contourFamily (-m)`
from `y + ∑ m ν e ν`, the adjoints, `pathHolonomy_comp_contourFamilyNegEquiv`) have nondegenerate
barycenters in `sl(n, ℂ)` (`Matrix.eventually_isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt`).
-/
theorem eventually_isNondegenerate_of_mem_smallContourSet :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ (N : ℕ)
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (y : ι → ZMod (L * N)), toUnitaryField U ∈ smallContourSet ε (Pi.single · 1) y m →
        (∃ (r : ℝ) (X : contourFamily m → Matrix n n ℂ) (V : Matrix n n ℂ),
          IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r
            (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ)) X V) ∧
        (∃ (r : ℝ) (X : contourFamily (-m) → Matrix n n ℂ) (V : Matrix n n ℂ),
          IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r
            (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
              (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) Γ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ)) X V) := by
  have hδ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      (∀ F : contourFamily m → Matrix n n ℂ, (∀ j, F j ∈ Matrix.specialUnitaryGroup n ℂ) →
        (∀ j k, ‖F j - F k‖ < ε) → ∃ (r : ℝ) (X : contourFamily m → Matrix n n ℂ)
          (V : Matrix n n ℂ), IsNondegenerateLieExpBarycenter ℂ
            (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r F X V) ∧
      (∀ F : contourFamily (-m) → Matrix n n ℂ, (∀ j, F j ∈ Matrix.specialUnitaryGroup n ℂ) →
        (∀ j k, ‖F j - F k‖ < ε) → ∃ (r : ℝ) (X : contourFamily (-m) → Matrix n n ℂ)
          (V : Matrix n n ℂ), IsNondegenerateLieExpBarycenter ℂ
            (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r F X V) :=
    (Filter.eventually_all_finset _).2 fun m _ ↦
      (Matrix.eventually_isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt (n := n)
        (ι := contourFamily m)).and
      (Matrix.eventually_isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt (n := n)
        (ι := contourFamily (-m)))
  filter_upwards [hδ] with ε hε m hm N U y hs
  refine ⟨(hε m hm).1 _ (fun Γ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
    fun Γ Γ' ↦ hs Γ Γ.2 Γ' Γ'.2, ?_⟩
  have hneg := pathHolonomy_comp_contourFamilyNegEquiv (Pi.single · 1) (toUnitaryField U) y m
  refine (hε m hm).2 _ (fun Γ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
    fun Γ Γ' ↦ ?_
  have hF (Γ : contourFamily (-m)) :
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) =
        star ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y
          ((contourFamilyNegEquiv m).symm Γ) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    have h := congrFun hneg ((contourFamilyNegEquiv m).symm Γ)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h
  rw [hF Γ, hF Γ', ← star_sub, norm_star]
  exact hs _ ((contourFamilyNegEquiv m).symm Γ).2 _ ((contourFamilyNegEquiv m).symm Γ').2

/-- **A threshold admissible at a pair faithful on `S_c(ω)` of small radius satisfies the Lie-mean
predicate**, for `SU(2)`: for all small `r`, then all small `ε`, at every `ω` with
`IsFaithfulOn r ε ω` and `IsBarycentricThreshold r ε ω`, the families read by (0.12) have
nondegenerate barycenters in `sl(2, ℂ)` (their contours carry transports within `ε`,
`eventually_isNondegenerate_of_mem_smallContourSet`), and the loop on the means is the carrier's
loop (`eventually_contourLieMean_eq_of_isFaithfulOn`), special unitary
(`eventually_barycentricBlockLoop_mem_range_toUnitary_uniform`) with spectrum in the slit plane, so
not `-1`, in the image of the intrinsic-logarithm domain
(`Matrix.mem_image_intrinsicLogDomain_fin_two_iff`). -/
theorem eventually_isLieMeanThreshold_of_isFaithfulOn_fin_two :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, IsFaithfulOn ι (Fin 2) L r ε ω →
      IsBarycentricThreshold ι (Fin 2) L r ε ω → IsLieMeanThreshold ι (Fin 2) L ω := by
  filter_upwards [eventually_contourLieMean_eq_of_isFaithfulOn (ι := ι) (n := Fin 2) (L := L),
    eventually_barycentricBlockLoop_mem_range_toUnitary_uniform (ι := ι) (n := Fin 2) (L := L)]
    with r hC hsu
  filter_upwards [hsu, eventually_isNondegenerate_of_mem_smallContourSet (ι := ι) (n := Fin 2)
    (L := L)] with ε hsu' hnd ω hf hb
  refine ⟨hb.1, fun N _ c U hU m hm ↦ ?_⟩
  have hlo := hC _ ω hf N c U hU m hm _ (Or.inl rfl)
  have hhi := hC _ ω hf N c U hU m hm _ (Or.inr rfl)
  have hloop := coe_barycentricBlockLoop_eq_lieMeanBlockLoop hlo.1.2 hhi.2.2
  have hd := hb.2 N c U hU m hm
  refine ⟨(hnd m hm N U _ hd.1).1, ?_, ?_⟩
  · have hx : torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single c.dir 1 : ι → ZMod (L * N)) = torusBlockCenter L N c.site +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N)) +
            ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) := by abel
    rw [hx]
    exact (hnd m hm N U _ hd.2.1).2
  · obtain ⟨g, hg⟩ := hsu' N U (torusBlockCenter L N c.site) c.dir m hm
    have hspec := (hb.2 N c U hU m hm).2.2
    rw [← hloop, ← hg]
    rw [← hg] at hspec
    exact Matrix.mem_image_intrinsicLogDomain_fin_two_iff.2
      ⟨g.2, (Matrix.specialUnitaryGroup.spectrum_subset_slitPlane_iff_fin_two g).1 hspec⟩

/-- **Every small threshold satisfies the Lie-mean predicate**, for `SU(2)` (witness of
`IsLieMeanThreshold`): it is admissible at a pair `(r, κ ω)` faithful on `S_c(ω)` of small chart
radius (`eventually_eventually_isFaithfulOn_isBarycentricThreshold`,
`eventually_isLieMeanThreshold_of_isFaithfulOn_fin_two`). -/
theorem eventually_isLieMeanThreshold_fin_two [NeZero L] :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), IsLieMeanThreshold ι (Fin 2) L ω := by
  have hκ := contourToleranceFactor_pos (ι := ι) (n := Fin 2) L
  obtain ⟨r, hT, hfa⟩ :=
    ((eventually_isLieMeanThreshold_of_isFaithfulOn_fin_two (ι := ι) (L := L)).and
      (eventually_eventually_isFaithfulOn_isBarycentricThreshold (ι := ι) (n := Fin 2)
        (L := L))).exists
  filter_upwards [hfa, eventually_nhdsGT_zero_mul_left hκ hT] with ω hω hT'
  exact hT' ω hω.1 hω.2

/-- **(C1) for `SU(2)` in [CA]'s order** (`ω_M(L)` fixed before every later constant; the
tolerances are formalization data): for all small chart radii `r`, all small thresholds `ω` are
thresholds of the Lie-mean predicate (`IsLieMeanThreshold`) at which the pair `(r, κ ω)` is
faithful on `S_c(ω)`, and there the carrier's extended map on `S_c(ω)` is [CA]'s branch (a) on
the Lie mean in `sl(2, ℂ)` with intrinsic logarithms (`lieMeanBlockAverage`). -/
theorem eventually_eventually_isLieMeanThreshold_and_extendedBlockAverageMap_eq_fin_two
    [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), IsLieMeanThreshold ι (Fin 2) L ω ∧
      IsFaithfulOn ι (Fin 2) L r (contourToleranceFactor ι (Fin 2) L * ω) ω ∧
        ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
          ∀ U ∈ doubleBlockSmallSet (Fin 2) L N ω c,
            ((torusSpecialUnitaryExtendedBlockAverageMap r (contourToleranceFactor ι (Fin 2) L * ω)
                ω L N U c : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
              lieMeanBlockAverage L N U c := by
  filter_upwards [eventually_toUnitary_torusSpecialUnitaryExtendedBlockAverageMap_eq_fin_two
    (ι := ι) (L := L), eventually_eventually_isFaithfulOn_isBarycentricThreshold (ι := ι)
      (n := Fin 2) (L := L)] with r h₁ h₂
  filter_upwards [h₂, eventually_isLieMeanThreshold_fin_two (ι := ι) (L := L)] with ω hω hT
  exact ⟨hT, hω.1, h₁ _ ω hT hω.1⟩

/-! ### The Lie-mean `𝓜`, without tolerances

[CA] I:L828–842 constructs `𝓜` bond by bond at the threshold `ω_M(L)`; here it is a definition
(`lieMeanExtendedBlockAverageMap ω`), with the Lie mean in `sl(n, ℂ)` and intrinsic logarithms
in both branches, and no chart radius or contour tolerance. The values lie in `SU(n)` through the
traceless part of the generator (`Matrix.specialUnitaryGroup.expTracelessPart`), which is the
generator itself wherever every logarithm is defined
(`coe_lieMeanExtendedBlockAverageMap_of_mem`). For `SU(2)` the carrier's extended map at every pair
faithful on `S_c(ω)` of small radius IS this map, at every threshold of `IsLieMeanThreshold`
(`eventually_torusSpecialUnitaryExtendedBlockAverageMap_eq_lieMean_fin_two`).
-/

/-- **The generator of [CA]'s branch (a)**: `∑ₘ L^{-d} log_G (𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(-c))`
on the means in `sl(n, ℂ)`, `log_G = Matrix.intrinsicLog`. -/
noncomputable def lieMeanBlockGenerator (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) : Matrix n n ℂ :=
  ∑ m ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    (Matrix.intrinsicLog (lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
      (Pi.single · 1) L (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m) : Matrix n n ℂ)

theorem lieMeanBlockGenerator_mem_selfAdjoint (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) : lieMeanBlockGenerator L N U c ∈ selfAdjoint (Matrix n n ℂ) :=
  sum_mem fun _ _ ↦ (IsSelfAdjoint.all _).smul (Matrix.intrinsicLog _).2

/-- **The generator of [CA]'s branch (b)**: the double-contour average CMP 109 (0.4) of intrinsic
logarithms, `∑ₘ L^{-d} |G|⁻¹ ∑_Γ |G|⁻¹ ∑_Γ' log_G U(Γ ∪ [x, x'] ∪ (-Γ') ∪ (-c))`, with the contours
of `contourFamily m` from both ends of `c` (`blockLoopWord`). -/
noncomputable def intrinsicBlockAverageGenerator (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) : Matrix n n ℂ :=
  ∑ m ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ Γ ∈ contourFamily m, ((contourFamily m).card : ℝ)⁻¹ •
      ∑ Γ' ∈ contourFamily m, ((contourFamily m).card : ℝ)⁻¹ •
        (Matrix.intrinsicLog ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir Γ Γ') : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) :
            Matrix n n ℂ)

theorem intrinsicBlockAverageGenerator_mem_selfAdjoint (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) :
    intrinsicBlockAverageGenerator L N U c ∈ selfAdjoint (Matrix n n ℂ) := by
  refine sum_mem fun m _ ↦ (IsSelfAdjoint.all _).smul ?_
  refine selfAdjoint.mem_iff.1 (sum_mem fun Γ _ ↦ (IsSelfAdjoint.all _).smul ?_)
  exact selfAdjoint.mem_iff.1
    (sum_mem fun Γ' _ ↦ (IsSelfAdjoint.all _).smul (Matrix.intrinsicLog _).2)

variable (n L) in
/-- **The domain of [CA]'s branch (b)** ([CA] I:L834–838): the fields at which every logarithm of
(0.4) on `c` is defined, every loop `exp (i Y)` with `Y` in the intrinsic-logarithm domain. -/
def intrinsicBlockAverageDomain (N : ℕ) (c : LatticeLink (ι → ZMod N) ι) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
  {U | ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
    ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ') :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) ∈
        (fun Y : selfAdjoint (Matrix n n ℂ) ↦ exp (Complex.I • (Y : Matrix n n ℂ))) ''
          Matrix.intrinsicLogDomain n}

open scoped Classical in
/-- **The Lie-mean `𝓜`** ([CA] I:L828–842, a reading of CMP 109 §0, DIFFERENT) at `ω`, on the
coarse bond `c`: (a) on `S_c(ω)`, Bałaban's symmetrised average CMP 109 (0.11)–(0.12) on the
inner mean (0.10) in `sl(n, ℂ)` (`lieMeanBlockGenerator`); (b) off `S_c(ω)`, the double-contour
average (0.4) of intrinsic logarithms where all of them are defined
(`intrinsicBlockAverageDomain`); the straight transport of `c` otherwise. Every logarithm is the
intrinsic one; the exponentials are taken of the traceless part of the generator, the generator
itself where the logarithms are defined. No chart radius and no contour tolerance. -/
noncomputable def lieMeanExtendedBlockAverageMap (ω : ℝ) (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ := fun c ↦
  if U ∈ doubleBlockSmallSet n L N ω c then
    Matrix.specialUnitaryGroup.expTracelessPart ⟨_, lieMeanBlockGenerator_mem_selfAdjoint L N U c⟩ *
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
  else if U ∈ intrinsicBlockAverageDomain n L N c then
    Matrix.specialUnitaryGroup.expTracelessPart
        ⟨_, intrinsicBlockAverageGenerator_mem_selfAdjoint L N U c⟩ *
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
  else pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))

/-- **On `S_c(ω)` at a threshold of the Lie-mean predicate, the Lie-mean `𝓜` is branch (a)**
(`lieMeanBlockAverage`), with no traceless projection: every loop is `exp (i Y)`, `Y` in the
intrinsic-logarithm domain, so every intrinsic logarithm is traceless
(`Matrix.intrinsicLog_mem_and_exp`). -/
theorem coe_lieMeanExtendedBlockAverageMap_of_mem {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω)
    {N : ℕ} [NeZero N] {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c) :
    (lieMeanExtendedBlockAverageMap ω L N U c : Matrix n n ℂ) = lieMeanBlockAverage L N U c := by
  have htr : (lieMeanBlockGenerator L N U c).trace = 0 := by
    rw [lieMeanBlockGenerator, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [Matrix.trace_smul, (Matrix.intrinsicLog_mem_and_exp (hT.2 N c U hU m hm).2.2).1.1,
        smul_zero]
  have hY : ((Matrix.tracelessPart n ⟨_, lieMeanBlockGenerator_mem_selfAdjoint L N U c⟩ :
      Matrix.tracelessSelfAdjoint n) : Matrix n n ℂ) = lieMeanBlockGenerator L N U c := by
    rw [Matrix.coe_tracelessPart]
    change lieMeanBlockGenerator L N U c - ((lieMeanBlockGenerator L N U c).trace.re /
      Fintype.card n) • 1 = _
    rw [htr, Complex.zero_re, zero_div, zero_smul, sub_zero]
  simp only [lieMeanExtendedBlockAverageMap, hU, ↓reduceIte, Submonoid.coe_mul,
    Matrix.specialUnitaryGroup.coe_expTracelessPart, hY]
  rfl

/-- **For `SU(2)` the carrier's extended map IS the Lie-mean `𝓜`** at every threshold of the
Lie-mean predicate and every pair faithful on `S_c(ω)` of small chart radius, on every torus and
every field: on `S_c(ω)` by (C1)
(`eventually_toUnitary_torusSpecialUnitaryExtendedBlockAverageMap_eq_fin_two`); off it the
domains of (0.4) agree (`toUnitaryField_mem_blockAverageDomain_iff_fin_two`,
`Matrix.mem_image_intrinsicLogDomain_fin_two_iff`) and so do the generators (the principal
argument is the intrinsic logarithm off `-1`, `Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`). -/
theorem eventually_torusSpecialUnitaryExtendedBlockAverageMap_eq_lieMean_fin_two :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε ω : ℝ, IsLieMeanThreshold ι (Fin 2) L ω →
      IsFaithfulOn ι (Fin 2) L r ε ω → ∀ (N : ℕ) [NeZero N],
        torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N =
          lieMeanExtendedBlockAverageMap (ι := ι) (n := Fin 2) ω L N := by
  filter_upwards [eventually_toUnitary_torusSpecialUnitaryExtendedBlockAverageMap_eq_fin_two
    (ι := ι) (L := L)] with r h ε ω hT hf N _
  funext U c
  by_cases hU : U ∈ doubleBlockSmallSet (Fin 2) L N ω c
  · exact Subtype.ext ((h ε ω hT hf N c U hU).trans
      (coe_lieMeanExtendedBlockAverageMap_of_mem hT hU).symm)
  have hloop (m : ι → ℤ) (Γ Γ' : List (ι × Bool)) :
      ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ') :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
          (fun Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
            exp (Complex.I • (Y : Matrix (Fin 2) (Fin 2) ℂ))) '' Matrix.intrinsicLogDomain (Fin 2) ↔
        ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir Γ Γ') : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
    have h' := Matrix.mem_image_intrinsicLogDomain_fin_two_iff
      (u := Matrix.specialUnitaryGroup.toUnitary (pathHolonomy (Pi.single · 1) U
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')))
    simp only [Matrix.specialUnitaryGroup.coe_toUnitary] at h'
    rw [h']
    exact and_iff_right (pathHolonomy _ U _ _).2
  have hdom : toUnitaryField U ∈ blockAverageDomain (A := Matrix (Fin 2) (Fin 2) ℂ)
      (Pi.single · 1) L (torusBlockCenter L N c.site) c.dir ↔
        U ∈ intrinsicBlockAverageDomain (Fin 2) L N c := by
    rw [toUnitaryField_mem_blockAverageDomain_iff_fin_two]
    change _ ↔ ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily m,
      ∀ Γ' ∈ contourFamily m, _
    exact forall₂_congr fun m _ ↦ forall₂_congr fun Γ _ ↦ forall₂_congr fun Γ' _ ↦
      (hloop m Γ Γ').symm
  by_cases hD : U ∈ intrinsicBlockAverageDomain (Fin 2) L N c
  · have hterm : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily m,
        ∀ Γ' ∈ contourFamily m, -(Complex.I • cfc Complex.log
          ((pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
            (blockLoopWord L c.dir Γ Γ') : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ)) =
          (Matrix.intrinsicLog ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
            (blockLoopWord L c.dir Γ Γ') : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro m hm Γ hΓ Γ' hΓ'
      set g := pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (blockLoopWord L c.dir Γ Γ')
      have hne := (hloop m Γ Γ').1 (hD m hm Γ hΓ Γ' hΓ')
      rw [neg_I_smul_cfc_log_coe_unitary, pathHolonomy_toUnitaryField]
      exact congrArg Subtype.val (Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two
        (u := Matrix.specialUnitaryGroup.toUnitary g) g.2 hne).symm
    rw [torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_mem hU (hdom.2 hD)]
    simp only [lieMeanExtendedBlockAverageMap, hU, hD, ↓reduceIte,
      torusSpecialUnitaryBlockAverageMap]
    refine congrArg (· * _) (congrArg _ (Subtype.ext ?_))
    change _ = intrinsicBlockAverageGenerator L N U c
    rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator,
      intrinsicBlockAverageGenerator]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun Γ' hΓ' ↦ ?_
    congr 1
    exact hterm m hm Γ hΓ Γ' hΓ'
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_notMem hU (mt hdom.1 hD)]
    simp only [lieMeanExtendedBlockAverageMap, hU, hD, ↓reduceIte]

/-- **For `SU(2)`, the Lie-mean `𝓜` is a tolerance-free `𝓜` of the carrier's [CA]-order
statements**: there is a set `G` of pairs `(r, ε)` containing, for all small `r`, all small `ε`
(`Filter.mem_curry_iff`), such that every small threshold is admissible at some pair of `G`, and
at EVERY pair of `G` at which `ω` is admissible the carrier's extended block average at `ω` is
the Lie-mean `𝓜 = lieMeanExtendedBlockAverageMap ω` on every torus. So every statement over a
tolerance-free `𝓜` with such `(G, hG, hGeq)`
(`exists_eq_torusSpecialUnitaryExtendedBlockAverageMap`,
`eventually_and_extendedBlockAverageMap_eq_of_mem_curry` and its consumers) holds at the Lie-mean
`𝓜`.
`G`: the pairs of small radius that are faithful (`IsFaithfulTolerance`), where an admissible
threshold satisfies the Lie-mean predicate
(`eventually_isLieMeanThreshold_of_isFaithfulOn_fin_two`) and the maps agree
(`eventually_torusSpecialUnitaryExtendedBlockAverageMap_eq_lieMean_fin_two`). -/
theorem exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two [NeZero L] :
    ∃ G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)),
      (∀ᶠ ω in 𝓝[>] (0 : ℝ), ∃ p ∈ G, IsBarycentricThreshold ι (Fin 2) L p.1 p.2 ω) ∧
      ∀ p ∈ G, ∀ ω : ℝ, IsBarycentricThreshold ι (Fin 2) L p.1 p.2 ω → ∀ (N : ℕ) [NeZero N],
        torusSpecialUnitaryExtendedBlockAverageMap p.1 p.2 ω L N =
          lieMeanExtendedBlockAverageMap (ι := ι) (n := Fin 2) ω L N := by
  set G : Set (ℝ × ℝ) := {p | (∀ ε ω : ℝ, IsLieMeanThreshold ι (Fin 2) L ω →
      IsFaithfulOn ι (Fin 2) L p.1 ε ω → ∀ (N : ℕ) [NeZero N],
        torusSpecialUnitaryExtendedBlockAverageMap p.1 ε ω L N =
          lieMeanExtendedBlockAverageMap (ι := ι) (n := Fin 2) ω L N) ∧
      IsFaithfulTolerance ι (Fin 2) L p.1 p.2 ∧ ∀ ω : ℝ, IsFaithfulOn ι (Fin 2) L p.1 p.2 ω →
        IsBarycentricThreshold ι (Fin 2) L p.1 p.2 ω → IsLieMeanThreshold ι (Fin 2) L ω}
  have hG : G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)) := by
    refine Filter.mem_curry_iff.2 ?_
    filter_upwards [eventually_torusSpecialUnitaryExtendedBlockAverageMap_eq_lieMean_fin_two
      (ι := ι) (L := L), eventually_isFaithfulTolerance (ι := ι) (n := Fin 2) L,
      eventually_isLieMeanThreshold_of_isFaithfulOn_fin_two (ι := ι) (L := L)] with r h₁ h₂ h₃
    filter_upwards [h₂, h₃] with ε h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  refine ⟨G, hG, ?_, fun p hp ω hb N _ ↦ ?_⟩
  · have hκ := contourToleranceFactor_pos (ι := ι) (n := Fin 2) L
    obtain ⟨r, hr, ha⟩ := ((Filter.mem_curry_iff.1 hG).and
      (eventually_isBarycentricThreshold_mul (ι := ι) (n := Fin 2) (L := L))).exists
    filter_upwards [eventually_nhdsGT_zero_mul_left hκ hr, ha] with ω hω ha'
    exact ⟨(r, contourToleranceFactor ι (Fin 2) L * ω), hω, ha'⟩
  · have hf := hp.2.1.isFaithfulOn hb
    exact hp.1 p.2 ω (hp.2.2 ω hf hb) hf N

end LatticeGauge
