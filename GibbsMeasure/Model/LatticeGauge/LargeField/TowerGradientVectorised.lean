/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionVariationBoundStepEndpoint
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The gradient of the tower in the form of the carrier's CMP 102b (165)–(167)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), the extract `balaban1985-3/sections` (not a scan):
F.md:145–149, (165), bounds the `A₁` term through `δV/δA′` at `A′ = A₁ + HB`. On the carrier the
`A₁` term at every colour type is `exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`
(`LargeField.FlatCriticalColour`): its gradient `f` is a vector on `BondOn univ (n × n)` (the
matrix entries as colours), paired by `star δ ⬝ᵥ f`, with the hypothesis
`‖f ⟨((x, ν), i), _⟩‖ ≤ F (ℓ(x)³)⁻¹`, and `c = n` (its `f` is the gradient of `n S`, `S` the action
normalised by `n⁻¹ tr`). The step statement with (97) at the end points
(`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits`) gives
the gradient as a field of `n × n` matrices, `ℓ v = ∑_b tr (v(b) f(b))`, with the `L²` operator
norm bound `‖f(b)‖ ≤ C r² ℓ(b)^{-3}`. This file puts the second in the form of the first.
WEAKER THAN THE CONSUMER'S HYPOTHESES: the pairing is stated for Hermitian-valued directions only;
the chart `Ψ` of the consumer, with its real derivative over every complex direction, is not built
here.

* `card_mul_trace_mul_eq_sum_star_mul`: `n tr (V M) = ∑_{a,c} conj (V a c) (n M a c)` for
  Hermitian `V`;
* `sum_bondOn_univ_eq_sum_link`: a sum over the `1`-form coordinates of the torus with colours
  `κ` is the sum over the links and the colours;
* `card_mul_sum_trace_eq_star_dotProduct_and_norm_le`: the vectorisation `g = n f` entrywise:
  the pairing for Hermitian-valued directions and the entry bound from the operator norm bound;
* `exists_hasFDerivAt_towerFlatAction_sub_and_vec_norm_le_endpoint_towerStepUnits`: at every step
  with the bundle, the derivative of `V` and its vectorised gradient with the hypothesis of the
  consumer at `F = n C r²`, a THEOREM on the bundle.
-/

@[expose] public section

open Finset Matrix Metric NormedSpace

namespace LatticeGauge

section Vec

open scoped Matrix.Norms.L2Operator

/-- **The trace pairing of a Hermitian matrix is the entrywise one**: for `V` with `star V = V`,
`n tr (V M) = ∑_{a, c} conj (V a c) (n M a c)` (`n` the number of rows). At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem card_mul_trace_mul_eq_sum_star_mul {n : Type*} [Fintype n] (V M : Matrix n n ℂ)
    (hV : star V = V) :
    (Fintype.card n : ℂ) * (V * M).trace =
      ∑ a, ∑ c, star (V a c) * ((Fintype.card n : ℂ) * M a c) := by
  have hs (a c : n) : star (V a c) = V c a := by
    have h := congrFun (congrFun hV c) a
    rwa [Matrix.star_apply] at h
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- **A sum over the `1`-form coordinates of the whole torus is a sum over the links**: for
`G : link → κ → ℂ`, `∑_{y ∈ BondOn univ κ} G (y.link) (y.colour) = ∑_b ∑_i G b i`. At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem sum_bondOn_univ_eq_sum_link {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ} [NeZero T]
    {κ : Type*} [Fintype κ] (G : LatticeLink (ι → ZMod T) ι → κ → ℂ) :
    ∑ y : Multiscale.BondOn (univ : Finset (ι → ZMod T)) κ, G ⟨y.1.1.1, y.1.1.2⟩ y.1.2 =
      ∑ b, ∑ i, G b i := by
  refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ ↦ Or.inl (mem_univ _) :
      Multiscale.BondOn (univ : Finset (ι → ZMod T)) κ ≃ ((ι → ZMod T) × ι) × κ)
      (fun y ↦ G ⟨y.1.1.1, y.1.1.2⟩ y.1.2) (fun y ↦ G ⟨y.1.1, y.1.2⟩ y.2)
      (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  exact (Fintype.sum_equiv LatticeLink.equivProd (fun b ↦ ∑ i, G b i)
    (fun p ↦ ∑ i, G ⟨p.1, p.2⟩ i) fun _ ↦ rfl).symm

/-- **The gradient of a link field of matrices vectorised for the flat critical statement**
(CMP 102b F.md:145–149, (165), the extract). At the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed. WEAKER THAN THE CONSUMER'S HYPOTHESIS: the pairing
is stated for Hermitian-valued directions only. For `f : link → Matrix n n ℂ` and its
vectorisation `g ⟨((x, ν), (a, c)), _⟩ = n f(x, ν) a c` on `BondOn univ (n × n)` (`n` the number
of colours, the factor `c = n` of
`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`): (i) for every Hermitian-valued
`v`, `n ∑_b tr (v(b) f(b)) = star (vec v) ⬝ᵥ g`; (ii) if `‖f(b)‖ ≤ F (w(b.site))⁻¹` in the `L²`
operator norm for every link, then every entry of `g` at `(x, ν)` is at most `n F (w x)⁻¹`: at
`w = ℓ³` this is the hypothesis `hf` of that statement with `n F` in the place of `F`. -/
theorem card_mul_sum_trace_eq_star_dotProduct_and_norm_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : ℕ} [NeZero T] {n : Type*} [Fintype n] [DecidableEq n]
    (f : LatticeLink (ι → ZMod T) ι → Matrix n n ℂ) :
    (∀ v : LatticeLink (ι → ZMod T) ι → Matrix n n ℂ, (∀ b, star (v b) = v b) →
      (Fintype.card n : ℂ) * ∑ b, (v b * f b).trace =
        star (fun y : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (n × n) ↦
          v ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) ⬝ᵥ
          fun y ↦ (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) ∧
    ∀ (F : ℝ) (w : (ι → ZMod T) → ℝ), (∀ b, ‖f b‖ ≤ F * (w b.site)⁻¹) →
      ∀ (x : ι → ZMod T) (ν : ι) (i : n × n),
        ‖(fun y : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (n × n) ↦
          (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)
            ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ Fintype.card n * F * (w x)⁻¹ := by
  refine ⟨fun v hv ↦ ?_, fun F w hf x ν i ↦ ?_⟩
  · simp only [dotProduct, Pi.star_apply]
    refine Eq.trans ?_ (sum_bondOn_univ_eq_sum_link (fun b (i : n × n) ↦
      star (v b i.1 i.2) * ((Fintype.card n : ℂ) * f b i.1 i.2))).symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [card_mul_trace_mul_eq_sum_star_mul (v b) (f b) (hv b), Fintype.sum_prod_type]
  · change ‖(Fintype.card n : ℂ) * f ⟨x, ν⟩ i.1 i.2‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    calc (Fintype.card n : ℝ) * ‖f ⟨x, ν⟩ i.1 i.2‖ ≤ Fintype.card n * (F * (w x)⁻¹) :=
          mul_le_mul_of_nonneg_left ((Matrix.norm_apply_le_l2_opNorm _ _ _).trans (hf ⟨x, ν⟩))
            (Nat.cast_nonneg _)
      _ = Fintype.card n * F * (w x)⁻¹ := by ring

end Vec

section Step

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **CMP 102b (98) at every step with the bundle, the gradient vectorised in the form of the
carrier's form of (165)–(167)** (D.md:157–169 and F.md:145–149, the extract). At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. WEAKER THAN THE PRINT, said
first: S4 PART (a READING at a fixed group): `a`, `C`, `ϱ₀` are bound BEFORE the step, the tower
and the domains and depend on `d`, `L ≥ 2`, the kernel constants, `(rS, BS)` and `n`; S1 PART
(fields with values in `Matrix n n ℂ`; the ball (77) read as in
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits`); for
`Ω₀` a proper subset of the torus `H` is that of the torus geometry and its identification with
the print's `H` for the sequence `{Ω_j}` is owed (Divergences E2-ROUTE); the pairing is stated for
Hermitian-valued directions only. At every step `S` with `IsStepChart L M₀ S rS BS`, every tower,
depth, domain sequence with `ϱ ≥ ϱ₀`, complete axial order, `Φ` the retained rows of the
composite of `S` and `D = linearizingMap (Φ - Φ′(0)) H`, at every `A′` of the ball (77): the
derivative `ℓ` of `V` at `n⁻¹ tr` (with `c = 1_{p ⊂ Ω₀}`) and a vector `g` on `BondOn univ (n × n)`
with `n ℓ v = star (vec v) ⬝ᵥ g` for every Hermitian-valued `v` and every entry of `g` at
`(x, ν)` at most `n C r² ℓ(x)^{-3}`: the hypothesis `hf` of
`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour` with `F = n C r²` (its `c = n`).
A THEOREM on the bundle: the step statement with (97) at the end points and
`card_mul_sum_trace_eq_star_dotProduct_and_norm_le`. Not given here: the chart `Ψ` with `Ψ A = U`
and its real derivative over every complex direction (the consumer's `hS`, `hφ`). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_and_vec_norm_le_endpoint_towerStepUnits
    [Nonempty ι] (hL : 2 ≤ L) {rS BS : ℝ} (hrS : 0 < rS) (hBS : 0 ≤ BS) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ),
      IsStepChart L M₀ S rS BS → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ,
          Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
        ∀ D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → (j : Fin (K + 1)) →
            retainedBonds L N K Ω j → Matrix n n ℂ,
          D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
            (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) →
        ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ,
        ∃ g : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (D B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ v : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
            (∀ b, star (ScaledSup.toFun v b) = ScaledSup.toFun v b) →
            (Fintype.card n : ℂ) * ℓ v = star (fun y : Multiscale.BondOn
              (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) ↦
              ScaledSup.toFun v ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) ⬝ᵥ g) ∧
          ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι) (i : n × n),
            ‖g ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
              Fintype.card n * (C * r ^ 2) * (Multiscale.layerScale L K Ω x ^ 3)⁻¹ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits
      (ι := ι) (n := n) hL hrS hBS
  refine ⟨a, ha, C, hC, ϱ₀, fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ D hD A' hA' r hr hd ↦
    ?_⟩
  obtain ⟨ℓ, f, hℓ, hlf, hf, -⟩ :=
    ((H M₀ S hS ϱ hϱ N K Mc Ω hΩ hN o ho ho' Φ hΦ D hD).2 A' hA' r hr hd).2
  have hv := card_mul_sum_trace_eq_star_dotProduct_and_norm_le f
  refine ⟨ℓ, fun y ↦ (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2, hℓ,
    fun v hv' ↦ ?_, fun x ν i ↦ ?_⟩
  · rw [hlf v]
    exact hv.1 _ hv'
  · exact hv.2 (C * r ^ 2) (fun x ↦ Multiscale.layerScale L K Ω x ^ 3) hf x ν i

end Step

end LatticeGauge
