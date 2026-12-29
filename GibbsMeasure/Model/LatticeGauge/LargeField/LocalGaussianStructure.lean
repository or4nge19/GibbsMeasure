/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.SharpRegion
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Conditioning

/-!
# The local Gaussian data of a step

YM3_main.tex (upstream `5d883a6`), "The operators" (L37548–37584): at the step `k → k + 1`, for a
coarse region `R` and a level-`k` region `Z₀` with `Z₀^♯ ⊆ R`, the parameters `s` of the coarse
cubes of `R \ Z₀^♯` are completed to `s̄` (`1` on `Z₀^♯`, `0` off `R`), and (II-38-15)

`𝐂 = (χ₀ 𝖠(s̄; p) χ₀ᵀ)⁻¹`, `𝚪 = χ₀ 𝖠(s̄; p) (1 - E₀) r(s̄; p) χ_{𝔛⟨R⟩}ᵀ`,

`χ₀ = χ_{𝔛⟨Z₀⟩}`, `E₀ = χ₀ᵀ χ₀`, `𝖠(s; p)` the decoupled fluctuation form and `r(s; p)` its
decoupled inverse square root.

* `completedParameters L N K M k Z₀ R s`: `s̄` (L37571–37573), with YM3-D's `sharpRegion`;
  `completedParameters_of_mem_sharpRegion`, `completedParameters_of_notMem`: its two printed
  values;
* `localGaussianOn D N K k A r Z₀ R`: the pair `(𝐂, 𝚪)` of (II-38-15) at forms `A = 𝖠(s̄; p)` and
  `r = r(s̄; p)` on the level-`k` bonds and colours `κ`, as the existing conditional Gaussian
  data `ConditionalGaussianData` on the incident nonpivot coordinates of `Z₀` and of the
  refinement of `R` (`NonpivotIncidentCoord`); `𝐂` is the native matrix inverse.

* `decoupledSum X c s = ∑_i ∏_{Δ ∈ X(i)} s(Δ) c_i` (L37559–37568): the decoupled form
  `𝖠(s; p) = ∑_S ∏_{Δ ⊆ X(S)} s(Δ) a_S[p]` and root `r(s; p) = ∑_ω ∏_{Δ ⊆ X(ω)} s(Δ) r_ω[p]` at
  coefficient families with hulls; `decoupledSum_one`: at `s = 1` the plain sum (L37557–37558);
* `ResolventString`, `stringResolvent`, `stringRoot`: the strings
  `ω = (□₀; (S₁, □₁), …, (S_n, □_n))`, the products `g_ω^μ` and the roots
  `r_ω = π⁻¹ ∫_0^∞ μ^{-1/2} g_ω^μ dμ` (II-37-69, L38051–38060) at given cutoffs, local resolvents
  and commutators; `compressedResolvent` (`g_□^μ`), `stringCommutator` (`k_{□,S}`) and
  `localStringRoot` (L38034–38060): the strings at the local data of coefficients `a_S`;
* `localGaussianOfCoefficients`: `(𝐂, 𝚪)` at the decoupled form and root of coefficient families.

The actual coefficients — the connected coefficients `a_S` (`connectedCoefficient`, II-29-11) of
the regional forms `g_Y` of the maximal separated towers over the grain regions, the mesh cutoffs
`h_□`, the local resolvents and commutators of L38039–38047 — read the actual fluctuation forms and
the grain and mesh geometry; they, and hence the export `localGaussian` at a triple, are owed.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N K M k : ℕ}

/-! ### The completed parameters -/

variable (L N K M k) in
/-- **The completed parameters** `s̄` (L37571–37573): `1` on the coarse cubes of `Z₀^♯`, the given
parameter `s` on the other coarse cubes of `R`, and `0` off `R`. -/
def completedParameters (Z₀ : Region ι L N K M k) (R : Region ι L N K M (k + 1))
    (s : Cubes ι L N K M (k + 1) → ℂ) (q : Cubes ι L N K M (k + 1)) : ℂ :=
  if q ∈ sharpRegion L N K M k Z₀ then 1 else if q ∈ R then s q else 0

theorem completedParameters_of_mem_sharpRegion {Z₀ : Region ι L N K M k}
    {R : Region ι L N K M (k + 1)} (s : Cubes ι L N K M (k + 1) → ℂ)
    {q : Cubes ι L N K M (k + 1)} (hq : q ∈ sharpRegion L N K M k Z₀) :
    completedParameters L N K M k Z₀ R s q = 1 :=
  ite_eq_left hq

theorem completedParameters_of_notMem {Z₀ : Region ι L N K M k}
    {R : Region ι L N K M (k + 1)} (s : Cubes ι L N K M (k + 1) → ℂ)
    {q : Cubes ι L N K M (k + 1)} (hR : sharpRegion L N K M k Z₀ ⊆ R)
    (hq : q ∉ R) : completedParameters L N K M k Z₀ R s q = 0 := by
  have h1 : q ∉ sharpRegion L N K M k Z₀ := fun h ↦ hq (hR h)
  rw [completedParameters, ite_eq_right h1, ite_eq_right hq]

/-! ### The Gaussian operators -/

variable {n κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The local Gaussian operators** `(𝐂, 𝚪)` (II-38-15, L37574–37579) at forms `A = 𝖠(s̄; p)` and
`r = r(s̄; p)` on the level-`k` bonds and colours: `𝐂 = (χ₀ A χ₀ᵀ)⁻¹` on the incident nonpivot
coordinates `𝔛⟨Z₀⟩ × κ` (native matrix inverse) and `𝚪 = χ₀ A (1 - E₀) r χ_{𝔛⟨R⟩}ᵀ` into them from
the incident nonpivot coordinates of the refinement of `R`, `E₀ = χ₀ᵀ χ₀` the diagonal projection
onto `𝔛⟨Z₀⟩ × κ`. -/
noncomputable def localGaussianOn (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (A r : Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ)
    (Z₀ : Region ι D.L N K D.M k) (R : Region ι D.L N K D.M (k + 1)) :
    ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀)
      (NonpivotIncidentCoord κ D N K k (refineRegion D.L N K D.M k R)) where
  covariance := (A.submatrix (fun i ↦ (i.1.1, i.2)) (fun i ↦ (i.1.1, i.2)))⁻¹
  coupling :=
    let E₀ : Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
        (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ :=
      Matrix.diagonal fun i ↦ if i.1 ∈ nonpivotIncidentLinks D.L N K D.M k Z₀ then 1 else 0
    (A * (1 - E₀) * r).submatrix (fun i ↦ (i.1.1, i.2)) (fun i ↦ (i.1.1, i.2))

/-- **The covariance is the inverse of the compressed form** (II-38-15): `𝐂 (χ₀ A χ₀ᵀ) = 1` when
the compression is invertible. -/
theorem localGaussianOn_covariance_mul (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (A r : Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ)
    (Z₀ : Region ι D.L N K D.M k) (R : Region ι D.L N K D.M (k + 1))
    (h : IsUnit (A.submatrix (fun i : NonpivotIncidentCoord κ D N K k Z₀ ↦ (i.1.1, i.2))
      (fun i ↦ (i.1.1, i.2))).det) :
    (localGaussianOn D N K k A r Z₀ R).covariance *
      A.submatrix (fun i ↦ (i.1.1, i.2)) (fun i ↦ (i.1.1, i.2)) = 1 :=
  Matrix.nonsing_inv_mul _ h

/-! ### The decoupled form, the strings and the decoupled root -/

section Decoupled

variable {Δ F I : Type*}

/-- **The decoupled sum** `∑_i ∏_{Δ ∈ X(i)} s(Δ) c_i` (L37559–37568: "A coefficient is multiplied
once by each parameter in its domain"): at the connected coefficients `c = a_S` of the connected
grain regions `S` with their coarse-cube hulls `X(S)` it is the decoupled form `𝖠(s; p)`, at the
resolvent strings `c = r_ω` with their hulls `X(ω)` the decoupled root `r(s; p)`. A `tsum` (the
strings are infinitely many); terms with a vanishing monomial contribute `0`. -/
noncomputable def decoupledSum (X : F → Finset Δ) (c : F → Matrix I I ℂ) (s : Δ → ℂ) :
    Matrix I I ℂ :=
  ∑' i, (∏ q ∈ X i, s q) • c i

/-- At the parameters `s = 1` the decoupled sum is the plain sum `∑_i c_i` (L37557–37558:
`𝖠 = ∑_S a_S`, `𝖠^{-1/2} = ∑_ω r_ω` on the whole torus). -/
theorem decoupledSum_one (X : F → Finset Δ) (c : F → Matrix I I ℂ) :
    decoupledSum X c 1 = ∑' i, c i := by
  simp [decoupledSum]

/-- **A resolvent string** `ω = (□₀; (S₁, □₁), …, (S_n, □_n))` (L38051–38053): a mesh cube and a
finite list of steps, each a grain region and a mesh cube. -/
abbrev ResolventString (Q G : Type*) : Type _ :=
  Q × List (Finset G × Q)

variable {Q G : Type*}

/-- **The string product**
`g_ω^μ = h_{□₀} g^μ_{□₀} h_{□₀} ∏_{i=1}^n (-k_{□_i, S_i} g^μ_{□_i} h_{□_i})` (II-37-69,
L38057–38059) at the cutoffs `h □` (the diagonal operators of `h_□`, L37966–37970), the local
resolvents `g μ □ = (μ + E_□ a^□ E_□)⁻¹` and the commutators
`k □ S = 1_Y (a_S h_□ - 1_{S^∼ ⊆ □^{∼2}} h_□ a_S) E_□` (L38045–38047). -/
noncomputable def stringResolvent [Fintype I] [DecidableEq I] (h : Q → Matrix I I ℂ)
    (g : ℝ → Q → Matrix I I ℂ) (k : Q → Finset G → Matrix I I ℂ) (μ : ℝ)
    (ω : ResolventString Q G) : Matrix I I ℂ :=
  h ω.1 * g μ ω.1 * h ω.1 * (ω.2.map fun p ↦ -(k p.2 p.1 * g μ p.2 * h p.2)).prod

open scoped Matrix.Norms.L2Operator in
/-- **The string root** `r_ω = π⁻¹ ∫_0^∞ μ^{-1/2} g_ω^μ dμ` (II-37-69, L38059–38060): the Bochner
integral of the string product in the `L²` operator norm (`0` where it is not integrable; its
convergence is the source's resolvent estimate II-37-38). -/
noncomputable def stringRoot [Fintype I] [DecidableEq I] (h : Q → Matrix I I ℂ)
    (g : ℝ → Q → Matrix I I ℂ) (k : Q → Finset G → Matrix I I ℂ) (ω : ResolventString Q G) :
    Matrix I I ℂ :=
  (Real.pi : ℂ)⁻¹ •
    ∫ μ in Set.Ioi (0 : ℝ), ((μ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • stringResolvent h g k μ ω

/-- **The local resolvent** `g_□^μ = (μ + E_□ a^□ E_□)⁻¹` on the bonds `W = Y^□`, extended by zero
(L38038–38044: "All operators in the following formulas are extended by zero to `Y`"): the native
inverse of the compression of `μ + a` to `W`. At the local coefficient sum
`a = ∑_{S^∼ ⊆ □^{∼2}} a_S` it is the source's, since `Y^□ ⊆ 𝔛^▷⟨□^∼⟩` (L37989–37990,
L38038–38039). -/
noncomputable def compressedResolvent [Fintype I] [DecidableEq I] (W : Finset I)
    (a : Matrix I I ℂ) (μ : ℝ) : Matrix I I ℂ :=
  Matrix.of fun i j ↦ if hi : i ∈ W then if hj : j ∈ W then
    ((((μ : ℂ) • (1 : Matrix W W ℂ) + a.submatrix Subtype.val Subtype.val)⁻¹ : Matrix W W ℂ)
      ⟨i, hi⟩ ⟨j, hj⟩) else 0 else 0

/-- **The commutator** `k_{□,S} = 1_Y (a_S h_□ - 1_{S^∼ ⊆ □^{∼2}} h_□ a_S) E_□` (L38045–38047) of a
coefficient `a_S` with a cutoff `h_□`: `1_Y`, `E_□` the diagonal projections onto `Y` and `W = Y^□`,
`inside` the condition `S^∼ ⊆ □^{∼2}`. -/
noncomputable def stringCommutator [Fintype I] [DecidableEq I] (Y W : Finset I)
    (h aS : Matrix I I ℂ) (inside : Prop) [Decidable inside] : Matrix I I ℂ :=
  Matrix.diagonal (fun i ↦ if i ∈ Y then 1 else 0) * (aS * h - if inside then h * aS else 0) *
    Matrix.diagonal (fun i ↦ if i ∈ W then 1 else 0)

/-- **The string root of local data** (L38034–38060): `stringRoot` at the local resolvents
`compressedResolvent (W □) (∑_{S ∈ 𝒲, S^∼ ⊆ □^{∼2}} a_S)` and the commutators
`stringCommutator Y (W □) (h □) a_S`, for coefficients `a`, the bonds `Y`, the sets `W □ = Y^□`, the
cutoffs `h □`, the full partial sum `𝒲` (`full`) and the condition `inside S □ : S^∼ ⊆ □^{∼2}`. The
mesh and grain geometry (cubes, cutoffs, enlargements) are the owed inputs. -/
noncomputable def localStringRoot [Fintype I] [DecidableEq I] (Y : Finset I) (W : Q → Finset I)
    (h : Q → Matrix I I ℂ) (a : Finset G → Matrix I I ℂ) (full : Finset (Finset G))
    (inside : Finset G → Q → Prop) [∀ S q, Decidable (inside S q)] (ω : ResolventString Q G) :
    Matrix I I ℂ :=
  stringRoot h (fun μ q ↦ compressedResolvent (W q) (∑ S ∈ full with inside S q, a S) μ)
    (fun q S ↦ stringCommutator Y (W q) (h q) (a S) (inside S q)) ω

end Decoupled

/-- **The local Gaussian operators of decoupled coefficients** (II-38-15, L37559–37579):
`localGaussianOn` at the decoupled form `𝖠(s̄; p) = ∑_S ∏_{Δ ⊆ X(S)} s̄(Δ) a_S` and the decoupled
root `r(s̄; p) = ∑_ω ∏_{Δ ⊆ X(ω)} s̄(Δ) r_ω` (`decoupledSum`) at the completed parameters `s̄`
(`completedParameters`), for families `a`, `r` of coefficients with hulls `XS`, `Xω`. The export
`localGaussian` at a triple is this at the connected coefficients `connectedCoefficient` of the
regional forms and the string roots `stringRoot` of their local resolvents (owed: the actual
regional forms `g_Y`, the grain and mesh geometry). -/
noncomputable def localGaussianOfCoefficients {F F' : Type*} (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N] (XS : F → Region ι D.L N K D.M (k + 1))
    (a : F → Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ)
    (Xω : F' → Region ι D.L N K D.M (k + 1))
    (r : F' → Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ)
    (Z₀ : Region ι D.L N K D.M k) (R : Region ι D.L N K D.M (k + 1))
    (s : Cubes ι D.L N K D.M (k + 1) → ℂ) :
    ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀)
      (NonpivotIncidentCoord κ D N K k (refineRegion D.L N K D.M k R)) :=
  localGaussianOn D N K k (decoupledSum XS a (completedParameters D.L N K D.M k Z₀ R s))
    (decoupledSum Xω r (completedParameters D.L N K D.M k Z₀ R s)) Z₀ R

end LatticeGauge.LargeField
