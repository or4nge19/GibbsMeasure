/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChart

/-!
# The scalar operations of the interaction potentials

The potentials `𝕍^J`, `𝕍^G`, `𝕍^A` of YM3_main.tex (upstream `5d883a6`; II-41-36/37/39–42,
L39041–39090) are built from three scalar operations; two are defined here, then the Jacobian and
gauge potentials at a block field:

* `taylorRemainderThree f B = f(B) - ∑_{n=0}^{2} (n!)⁻¹ ∂_z^n f(zB)|_{z=0}` (`𝓡₃`, L39043–39045),
  with the native iterated complex derivative in the line variable `z`;
  `taylorRemainderThree_comp_apply`: it commutes with a linear change of the variable.
* `sigmaOne w = (∑_{n ≥ 0} (-w)^n / (2n+1)!)²` (`σ₁`, L39046), the square of the series
  `sin √w / √w`; `summable_sigmaOneSeries` (it converges at every `w`), `sigmaOne_zero`.

The third, the logarithm by its series at `1` ("All logarithms below are their series at `1`",
L39048; `tr log (1 - 𝖩𝖻_c)` and `log σ₁`, L39059–39066), is the normed-algebra series
`NormedSpace.seriesLog`, at `𝔸 = ℂ` and at the endomorphisms of `𝔰𝔩(n, ℂ)`.

* `colourPairing n`: `⟨X, Y⟩ = ½ tr (XY)` (L38768), a bilinear form on the colour matrices.
* `jacobianPotentialOn` (II-41-37, L39059–39066), `contourRatio` (the relative contour variable
  `(e^{i𝒜} V)(y, x) V(y, x)⁻¹`, L39054, L38833), `gaugeActionOn` (`Ψ^G`, L39049–39056) and
  `gaugePotentialOn` (II-41-36, L39067–39069) at a block field `V`, on explicit selections of
  coarse bonds, nonpivot bonds and coarse sites; `StepPotential` makes the source selections.
  `Ψ^G` reads the nonpivot argument with its pivot coordinate eliminated, `𝒜 = g 𝖢_V B̌`
  (coordinator ruling R2-5: the reading consistent with the Gaussian gauge form `𝖢ᵀ G_V^{(2)} 𝖢`
  from which `𝓡₃` removes the quadratic part, L31398, L39093–39099).
-/
@[expose] public section

open Finset

namespace LatticeGauge.LargeField

/-! ### The Taylor remainder of order three -/

section Taylor

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **The Taylor remainder of order three** `𝓡₃ f(B) = f(B) - ∑_{n=0}^{2} (n!)⁻¹ ∂_z^n f(zB)|_{z=0}`
along the complex line through `B` (L39039–39040). -/
noncomputable def taylorRemainderThree (f : E → ℂ) (B : E) : ℂ :=
  f B - ∑ q ∈ range 3, ((q.factorial : ℂ))⁻¹ * iteratedDeriv q (fun z : ℂ ↦ f (z • B)) 0

/-- `𝓡₃` vanishes on constant functions. -/
@[simp]
theorem taylorRemainderThree_const (c : ℂ) (B : E) :
    taylorRemainderThree (fun _ ↦ c) B = 0 := by
  simp [taylorRemainderThree, iteratedDeriv_const]

/-- `𝓡₃` commutes with a linear change of the variable: `𝓡₃ (f ∘ A)(B) = 𝓡₃ f(A B)`. -/
theorem taylorRemainderThree_comp_apply {F G : Type*} [AddCommGroup F] [Module ℂ F]
    [FunLike G F E] [LinearMapClass G ℂ F E] (f : E → ℂ) (A : G) (B : F) :
    taylorRemainderThree (fun B' ↦ f (A B')) B = taylorRemainderThree f (A B) := by
  simp only [taylorRemainderThree, map_smul]

end Taylor

/-! ### The Jacobian series `σ₁` -/

section Sigma

/-- The terms `(-w)^n / (2n+1)!` of the series `sin √w / √w` (L39042). -/
noncomputable def sigmaOneSeries (w : ℂ) (q : ℕ) : ℂ :=
  (-w) ^ q / ((2 * q + 1).factorial : ℂ)

/-- The series `∑_n (-w)^n / (2n+1)!` converges at every `w`. -/
theorem summable_sigmaOneSeries (w : ℂ) : Summable (sigmaOneSeries w) := by
  refine (Real.summable_pow_div_factorial ‖w‖).of_norm_bounded fun q ↦ ?_
  simp only [sigmaOneSeries, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  gcongr
  omega

/-- **The Jacobian function** `σ₁(w) = (∑_{n ≥ 0} (-w)^n / (2n+1)!)²` (L39041–39043). -/
noncomputable def sigmaOne (w : ℂ) : ℂ :=
  (∑' q : ℕ, sigmaOneSeries w q) ^ 2

@[simp]
theorem sigmaOne_zero : sigmaOne 0 = 1 := by
  have h : sigmaOneSeries 0 = Pi.single 0 1 := by
    funext q
    rcases q with _ | q
    · simp [sigmaOneSeries]
    · simp [sigmaOneSeries]
  rw [sigmaOne, h, tsum_pi_single]
  norm_num

end Sigma

/-! ### The Jacobian and gauge potentials at a block field -/

section Potentials

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

variable (n) in
/-- **The colour pairing** `⟨X, Y⟩ = ½ tr (XY)` (L38768), a bilinear form on the colour matrices. -/
noncomputable def colourPairing : LinearMap.BilinForm ℂ (Matrix n n ℂ) :=
  LinearMap.mk₂ ℂ (fun X Y ↦ (1 / 2 : ℂ) * (X * Y).trace)
    (fun X X' Y ↦ by simp only [Matrix.add_mul, Matrix.trace_add, mul_add])
    (fun c X Y ↦ by simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring)
    (fun X Y Y' ↦ by simp only [Matrix.trace_add, mul_add])
    (fun c X Y ↦ by simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring)

theorem colourPairing_apply (X Y : Matrix n n ℂ) :
    colourPairing n X Y = (1 / 2 : ℂ) * (X * Y).trace :=
  rfl

/-- The coupling `g = t^{-1/2}` of the potentials (L39041: `𝒜 = g B`). -/
noncomputable def potentialCoupling (t : ℝ) : ℂ :=
  ((Real.sqrt t)⁻¹ : ℝ)

variable (L N) in
/-- **The Jacobian potential** `𝕍^J` (II-41-37, L39059–39066) on the coarse bonds `Γ` and the
nonpivot fine bonds `X` it collects (the source collects `□(c) = Y`, `□(b) = Y`), at the block
field `V`: `∑_{c ∈ Γ} {tr log (1 - 𝖩𝖻_c) + log σ₁(⟨β_c, β_c⟩)} + ∑_{b ∈ X} log σ₁(⟨gB(b), gB(b)⟩)`,
`β_c = β_c(P, gB)`, `𝖩𝖻_c = 𝖩𝖻_c(P, gB)`, every logarithm the series at `1` (L39048,
`NormedSpace.seriesLog`; on the endomorphisms of `𝔰𝔩(n, ℂ)` for `tr log`). -/
noncomputable def jacobianPotentialOn
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (t : ℝ)
    (Γ : Finset (LatticeLink (ι → ZMod N) ι))
    (X : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N})
    (B : NonpivotField ι n L N) : ℂ :=
  ∑ c ∈ Γ, (LinearMap.trace ℂ (tracelessSubmodule n)
      ((seriesLog ℂ (1 - pivotJacobian L N V (potentialCoupling t • B) c) :
        tracelessSubmodule n →L[ℂ] tracelessSubmodule n) : Module.End ℂ (tracelessSubmodule n)) +
    seriesLog ℂ (sigmaOne (colourPairing n
      (pivotValue L N V (potentialCoupling t • B) c : Matrix n n ℂ)
      (pivotValue L N V (potentialCoupling t • B) c : Matrix n n ℂ)))) +
  ∑ b ∈ X, seriesLog ℂ (sigmaOne (colourPairing n
    (potentialCoupling t • (B b : Matrix n n ℂ)) (potentialCoupling t • (B b : Matrix n n ℂ))))

omit [NeZero L] [NeZero N] in
variable (L N) in
/-- **The relative contour variable** `(e^{i𝒜} V)(y, x) V(y, x)⁻¹` (L39054, L38833) of a fine field
`𝒜` at the coarse site `y` (its block centre) and `x = y + m`, `m` a block offset: `V(y, x)` is the
averaged contour variable of the mean chart (I-3-48, `complexContourMean`), its inverse the native
`Ring.inverse`. -/
noncomputable def contourRatio (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (𝒜 : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N) (m : ι → ℤ) : Matrix n n ℂ :=
  complexContourMean (Pi.single · 1) (fun l ↦ expUnit (Complex.I • (𝒜 l : Matrix n n ℂ)) * V l)
      (torusBlockCenter L N y) m *
    Ring.inverse (complexContourMean (Pi.single · 1) V (torusBlockCenter L N y) m)

variable (L N) in
/-- **The gauge action** `Ψ^G` of a set `S` of coarse sites (L39049–39056) at a nonpivot field
`B̌`: `∑_{y ∈ S} ∑_{x ∈ B(y) \ {y}} (1 - ½ tr [(e^{i𝒜} V)(y, x) V(y, x)⁻¹])`, `x = y + m`, `m ≠ 0`
a block offset, read at `𝒜 = g 𝖢_V B̌`, the pivot coordinate eliminated (coordinator ruling R2-5;
the source prints `e^{igB} V`). -/
noncomputable def gaugeActionOn (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (t : ℝ) (S : Finset (ι → ZMod N)) (B : NonpivotField ι n L N) : ℂ :=
  ∑ y ∈ S, ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)).erase 0,
    (1 - (1 / 2 : ℂ) *
      (contourRatio L N V (potentialCoupling t • pivotElimination L N V B) y m).trace)

variable (L N) in
/-- **The gauge potential** `𝕍^G = -t 𝓡₃ Ψ^G(·)(B)` (II-41-36, L39067–39069). -/
noncomputable def gaugePotentialOn (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (t : ℝ) (S : Finset (ι → ZMod N)) (B : NonpivotField ι n L N) : ℂ :=
  -(t : ℂ) * taylorRemainderThree (gaugeActionOn L N V t S) B

omit [NeZero L] in
/-- **Witness**: the gauge action vanishes at `B̌ = 0` whenever the contour variables of `V` are
invertible (`V(y, x) V(y, x)⁻¹ = 1`, `tr 1 = 2` on `2 × 2` colours). -/
theorem gaugeActionOn_zero_of_isUnit (hn : Fintype.card n = 2)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (t : ℝ) (S : Finset (ι → ZMod N))
    (hV : ∀ y ∈ S, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)).erase 0,
      IsUnit (complexContourMean (Pi.single · 1) V (torusBlockCenter L N y) m)) :
    gaugeActionOn L N V t S 0 = 0 := by
  refine Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun m hm ↦ ?_
  have h1 : (fun l ↦ expUnit (Complex.I • ((potentialCoupling t •
      pivotElimination L N V 0 : Form ι n (ι → ZMod (L * N))) l : Matrix n n ℂ)) * V l) = V := by
    funext l
    simp [expUnit_zero]
  rw [contourRatio, h1, Ring.mul_inverse_cancel _ (hV y hy m hm), Matrix.trace_one, hn]
  norm_num

end Potentials

end LatticeGauge.LargeField
