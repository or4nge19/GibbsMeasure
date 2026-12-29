/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliser
public import GibbsMeasure.Model.LatticeGauge.NewAveragePureGauge
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# The pair gauge average on units

The relative normaliser transformation of T. Bałaban, CMP 98 (1985), 17, pp. 31–32, (89)–(91),
(105), on unit-valued fields and gauge functions. Host: `stepPairGaugeAverage` is its unitary form;
searched by type (`Aˣ`-valued gauge averages) in Mathlib and the carrier.

## Main results

* `stepPairGaugeAverageUnits`: the definition;
* `coe_stepPairGaugeAverageUnits_toUnits`: on unitary data it is `stepPairGaugeAverage`;
* `stepPairGaugeAverageUnits_one_gaugeTransform_inv`: its value at the flat background and the
  field `1^{h⁻¹}`.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The pair gauge average on units** (CMP 98 (1985), 17, pp. 31–32, (89)–(91), (105)): at the
background `V₀`, `exp(-θ(h · V)) h(c) exp(θ(V))`, `θ` the relative logarithmic average at the
centre `c` of the block of `z`. -/
noncomputable def stepPairGaugeAverageUnits (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (h : (ι → ZMod (L * M)) → Aˣ)
    (z : ι → ZMod M) : Aˣ :=
  expUnit (-relativeLogAverageUnits (Pi.single · 1) F L V₀
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V)
      (torusBlockCenter L M z)) *
    h (torusBlockCenter L M z) *
    expUnit (relativeLogAverageUnits (Pi.single · 1) F L V₀ V (torusBlockCenter L M z))

/-- **On unitary data it is the pair gauge average** `stepPairGaugeAverage`, where the relative
contour variables of `V` and of `h · V` lie in the ball on which `log` is `i` times the argument. -/
theorem coe_stepPairGaugeAverageUnits_toUnits (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {L M : ℕ} {r : ℝ} (hlog : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      NormedSpace.localLog ℂ A u = Complex.I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (h : (ι → ZMod (L * M)) → unitary A)
    (z : ι → ZMod M)
    (hrel : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) - 1‖ < r)
    (hrel' : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V)
          (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) - 1‖ < r) :
    (stepPairGaugeAverageUnits F L M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V)
        (Unitary.toUnits ∘ h) z : A) = (stepPairGaugeAverage F L M V₀ V h z : A) := by
  have hg : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ h) (Unitary.toUnits ∘ V) = Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V :=
    (map_gaugeTransform _ _ Unitary.toUnits h V).symm
  have h1 := I_smul_stepNewGauge_eq_of_localLog F hlog V₀ V z hrel
  have h2 := I_smul_stepNewGauge_eq_of_localLog F hlog V₀
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) z hrel'
  rw [stepPairGaugeAverageUnits, hg, relativeLogAverageUnits_toUnits,
    relativeLogAverageUnits_toUnits, ← h1, ← h2, stepPairGaugeAverage, expUnitary_inv]
  simp only [Units.val_mul, coe_expUnit, Function.comp_apply, Unitary.val_toUnits_apply,
    Submonoid.coe_mul, selfAdjoint.expUnitary_coe, NegMemClass.coe_neg, smul_neg]

/-- **The pair gauge average at the flat background and the field `1^{h⁻¹}`**: the first factor is
`1`, and the value is `h(c) exp(∑ₙ L^{-d} log(h(c)⁻¹ h(c + n)))` (`n` over the block offsets). -/
theorem stepPairGaugeAverageUnits_one_gaugeTransform_inv {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (L M : ℕ) (h : (ι → ZMod (L * M)) → Aˣ) (z : ι → ZMod M) :
    stepPairGaugeAverageUnits F L M 1 (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (fun x ↦ (h x)⁻¹) 1) h z =
      h (torusBlockCenter L M z) * expUnit (∑ n ∈ blockOffsets L,
        ((L : ℝ) ^ Fintype.card ι)⁻¹ • NormedSpace.localLog ℂ A (((h (torusBlockCenter L M z))⁻¹ *
          ((h (torusBlockCenter L M z + ∑ ν, n ν • Pi.single ν 1))⁻¹)⁻¹ : Aˣ) : A)) := by
  have hgg : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ (h x)⁻¹) 1) = 1 := by
    funext l
    simp [gaugeTransform_apply]
  rw [stepPairGaugeAverageUnits, hgg, relativeLogAverageUnits_self, neg_zero, expUnit_zero,
    one_mul, relativeLogAverageUnits_one_gaugeTransform_one _ hF]

open scoped Matrix.Norms.L2Operator in
/-- **A non-degenerate instance at `M₂(ℂ)`** of `stepPairGaugeAverageUnits_one_gaugeTransform_inv`:
on the two-site torus with one direction, the gauge `h` equal to `σ₃` at `0` and to `1` elsewhere.
Exercises: (iii) non-degeneracy: the field `V = 1^{h⁻¹}` differs from the background `V₀ = 1`
and `h(0) = σ₃` does not commute with `σ₁`, in the same example. -/
theorem exists_stepPairGaugeAverageUnits_witness_pauli
    {F : (Fin 1 → ℤ) → Finset (List (Fin 1 × Bool))} (hF : IsContourChoice F) :
    ∃ h : (Fin 1 → ZMod (2 * 1)) → (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ (h x)⁻¹) 1 ≠ 1 ∧
      (h 0 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.pauli 0 ≠
        Matrix.pauli 0 * (h 0 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∀ z : Fin 1 → ZMod 1, stepPairGaugeAverageUnits F 2 1 1 (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (fun x ↦ (h x)⁻¹) 1) h z =
        h (torusBlockCenter 2 1 z) * expUnit (∑ n ∈ blockOffsets 2,
          (((2 : ℕ) : ℝ) ^ Fintype.card (Fin 1))⁻¹ •
            NormedSpace.localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
            (((h (torusBlockCenter 2 1 z))⁻¹ * ((h (torusBlockCenter 2 1 z +
              ∑ ν, n ν • Pi.single ν 1))⁻¹)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
                Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨u, hu, hui⟩ : ∃ u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (u : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.pauli 2 ∧ u⁻¹ = u :=
    ⟨⟨Matrix.pauli 2, Matrix.pauli 2, Matrix.pauli_mul_self 2, Matrix.pauli_mul_self 2⟩, rfl,
      Units.ext rfl⟩
  have hu1 : u ≠ 1 := fun h1 ↦ by
    have h11 := congrArg (fun v : (Matrix (Fin 2) (Fin 2) ℂ)ˣ ↦
      (v : Matrix (Fin 2) (Fin 2) ℂ) 1 1) h1
    norm_num [hu, Matrix.pauli] at h11
  refine ⟨fun x ↦ if x = 0 then u else 1, fun hc ↦ ?_, ?_,
    fun z ↦ stepPairGaugeAverageUnits_one_gaugeTransform_inv hF 2 1 _ z⟩
  · have hx : LatticeLink.target (Pi.single · 1)
        (⟨0, 0⟩ : LatticeLink (Fin 1 → ZMod (2 * 1)) (Fin 1)) ≠ 0 := by decide
    have h1 := congrFun hc ⟨0, 0⟩
    simp only [gaugeTransform_apply, Pi.one_apply, mul_one] at h1
    change (if (0 : Fin 1 → ZMod (2 * 1)) = 0 then u else 1)⁻¹ *
      ((if LatticeLink.target (Pi.single · 1)
        (⟨0, 0⟩ : LatticeLink (Fin 1 → ZMod (2 * 1)) (Fin 1)) = 0 then u else 1)⁻¹)⁻¹ = 1 at h1
    rw [ite_eq_left rfl, ite_eq_right hx, hui, inv_one, inv_one, mul_one] at h1
    exact hu1 h1
  · change ((if (0 : Fin 1 → ZMod (2 * 1)) = 0 then u else 1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℂ) * Matrix.pauli 0 ≠ Matrix.pauli 0 *
        ((if (0 : Fin 1 → ZMod (2 * 1)) = 0 then u else 1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℂ)
    rw [ite_eq_left rfl, hu]
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [Matrix.pauli, Matrix.mul_apply, Fin.sum_univ_two] at h01

end LatticeGauge

/-- info:
'LatticeGauge.stepPairGaugeAverageUnits' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPairGaugeAverageUnits

/-- info:
'LatticeGauge.coe_stepPairGaugeAverageUnits_toUnits' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_stepPairGaugeAverageUnits_toUnits

/-- info:
'LatticeGauge.stepPairGaugeAverageUnits_one_gaugeTransform_inv' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPairGaugeAverageUnits_one_gaugeTransform_inv

/-- info:
'LatticeGauge.exists_stepPairGaugeAverageUnits_witness_pauli' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_stepPairGaugeAverageUnits_witness_pauli
