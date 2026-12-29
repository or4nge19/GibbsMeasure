/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransformOf
public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Mathlib.Analysis.Analytic.ScaledComposition

/-!
# Transported double-bar coordinates

The coordinates of CMP 98 (89)-(91) compose the corrected steps at successive plain
backgrounds. The contour input is a finite family of transports at each block offset.
A singleton gives the logarithm-after-mean ordering of CMP 109 (0.11)-(0.12); the family
of individual paths gives the existing (0.4) contour construction. `embed` and `read`
select the existing Lie algebra chart, including its native projection.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A E : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- The relative coordinate of the transported double-bar step, in the supplied Lie
algebra chart. The two endpoint corrections are those of `stepNewAverageOf`. -/
noncomputable def stepNewCoordOf (L M : ℕ) (embed : E → A) (read : A → E) (log : A → A)
    (𝓜 : (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (transports : (ι → ℤ) → List
      ((LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → (ι → ZMod (L * M)) → Aˣ))
    (U : LatticeLink (ι → ZMod (L * M)) ι → Aˣ)
    (a : LatticeLink (ι → ZMod (L * M)) ι → E) : LatticeLink (ι → ZMod M) ι → E :=
  fun c ↦ read ((-Complex.I) • log
    ((stepNewAverageOf L (MonoidHom.id Aˣ) (fun _ _ ↦ 1) 𝓜 U
      (expField (embed ∘ a) * U) log transports c * (𝓜 U c)⁻¹ : Aˣ) : A))

/-- CMP 98 (90)-(91) in coordinates at a supplied background tower. The corrected
step on level `i` uses the background on level `i + 1`; the finest coordinate is the
input. The function is zero above the finest level, as are the source tower charts. -/
noncomputable def towerNewCoordOf [Zero E] (L N K : ℕ)
    (embed : E → A) (read : A → E) (log : A → A)
    (𝓜 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      LatticeLink (ι → ZMod M) ι → Aˣ)
    (transports : (M : ℕ) → (ι → ℤ) → List
      ((LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → (ι → ZMod (L * M)) → Aˣ))
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
    (a : LatticeLink (ι → ZMod (towerSize L N K)) ι → E) (i : ℕ) :
      LatticeLink (ι → ZMod (towerSize L N i)) ι → E :=
  if i < K then
    stepNewCoordOf L (towerSize L N i) embed read log
      (𝓜 (towerSize L N i)) (transports (towerSize L N i)) (W (i + 1))
      (towerNewCoordOf L N K embed read log 𝓜 transports W a (i + 1))
  else if h : i = K then cast (by rw [h]) a else 0
termination_by K - i

section Tower

variable [Zero E] {L N K : ℕ} (embed : E → A) (read : A → E) (log : A → A)
    (𝓜 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      LatticeLink (ι → ZMod M) ι → Aˣ)
    (transports : (M : ℕ) → (ι → ℤ) → List
      ((LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → (ι → ZMod (L * M)) → Aˣ))
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)

/-- The transported tower starts with the input coordinate. -/
@[simp]
theorem towerNewCoordOf_self
    (a : LatticeLink (ι → ZMod (towerSize L N K)) ι → E) :
    towerNewCoordOf L N K embed read log 𝓜 transports W a K = a := by
  rw [towerNewCoordOf, ite_eq_right (lt_irrefl K), dite_eq_left rfl]
  rfl

/-- Each lower level is the transported corrected step of the next coordinate. -/
theorem towerNewCoordOf_of_lt
    (a : LatticeLink (ι → ZMod (towerSize L N K)) ι → E) {i : ℕ} (hi : i < K) :
    towerNewCoordOf L N K embed read log 𝓜 transports W a i =
      stepNewCoordOf L (towerSize L N i) embed read log
        (𝓜 (towerSize L N i)) (transports (towerSize L N i)) (W (i + 1))
        (towerNewCoordOf L N K embed read log 𝓜 transports W a (i + 1)) := by
  rw [towerNewCoordOf, ite_eq_left hi]

/-- The coordinate on level `i` reads only the backgrounds on levels `i + 1` through `K`. -/
theorem towerNewCoordOf_congr_background
    (W' : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
    (a : LatticeLink (ι → ZMod (towerSize L N K)) ι → E) {i : ℕ} (hi : i ≤ K)
    (hW : ∀ j, i < j → j ≤ K → W j = W' j) :
    towerNewCoordOf L N K embed read log 𝓜 transports W a i =
      towerNewCoordOf L N K embed read log 𝓜 transports W' a i := by
  revert hW
  induction hi using Nat.decreasingInduction with
  | self => intro _; simp only [towerNewCoordOf_self]
  | of_succ i hi ih =>
    intro hW
    rw [towerNewCoordOf_of_lt _ _ _ _ _ _ _ hi,
      towerNewCoordOf_of_lt _ _ _ _ _ _ _ hi,
      ih (fun j hj hK ↦ hW j (by omega) hK), hW (i + 1) (by omega) (by omega)]

end Tower

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- Depth independent composition in scaled coordinates of the existing transported tower.
The one-step factors are `1 + c * ε j`; the radius and normalized bound depend only on
their summable defects. This applies to both real and complex Lie algebra charts. -/
theorem analyticOnNhd_smul_towerNewCoordOf
    (embed : E → A) (read : A → E) (log : A → A)
    (𝓜 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      LatticeLink (ι → ZMod M) ι → Aˣ)
    (transports : (M : ℕ) → (ι → ℤ) → List
      ((LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → (ι → ZMod (L * M)) → Aˣ))
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
    (θ : ℕ → ℝ) (hθ : ∀ j ≤ K, 0 < θ j) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 ≤ ε j) (hs : Summable ε)
    (hstep : ∀ j < K,
      let f := fun a ↦ (θ j)⁻¹ • stepNewCoordOf L (towerSize L N j) embed read log
        (𝓜 (towerSize L N j)) (transports (towerSize L N j)) (W (j + 1)) (θ (j + 1) • a)
      AnalyticOnNhd 𝕜 f (Metric.ball 0 r) ∧
        ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ (1 + c * ε j) * ‖a‖) :
    ∀ i ≤ K, AnalyticOnNhd 𝕜
        (fun a ↦ (θ i)⁻¹ • towerNewCoordOf L N K embed read log 𝓜 transports W (θ K • a) i)
        (Metric.ball 0 (r / Real.exp (c * ∑' j, ε j))) ∧
      ∀ a ∈ Metric.ball 0 (r / Real.exp (c * ∑' j, ε j)),
        ‖towerNewCoordOf L N K embed read log 𝓜 transports W (θ K • a) i‖ ≤
          θ i * Real.exp (c * ∑' j, ε j) * ‖a‖ := by
  let f := fun j a ↦ (θ j)⁻¹ • stepNewCoordOf L (towerSize L N j) embed read log
    (𝓜 (towerSize L N j)) (transports (towerSize L N j)) (W (j + 1)) (θ (j + 1) • a)
  let g := fun j a ↦ (θ j)⁻¹ •
    towerNewCoordOf L N K embed read log 𝓜 transports W (θ K • a) j
  have H := analyticOnNhd_of_sequence_of_summable (𝕜 := 𝕜)
    (E := fun j ↦ LatticeLink (ι → ZMod (towerSize L N j)) ι → E)
    f g (fun _ _ ↦ True) hr le_rfl hc hε hs (by
      intro j hj
      simp only [one_mul]
      exact hstep j hj)
    (⟨?_, fun a _ ↦ ?_⟩) (fun j hj a _ _ ↦ ?_)
  · intro i hi
    refine ⟨?_, fun a ha ↦ ?_⟩
    · simpa only [one_pow, one_mul] using (H i hi).1
    · have h := (H i hi).2 a (by simpa only [one_pow, one_mul] using ha) |>.1
      dsimp only [g] at h
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hθ i hi).le)] at h
      have hh := mul_le_mul_of_nonneg_left h (hθ i hi).le
      simp only [one_pow, one_mul, ← mul_assoc, mul_inv_cancel₀ (hθ i hi).ne'] at hh
      exact hh
  · simp only [g, towerNewCoordOf_self, smul_smul,
      inv_mul_cancel₀ (hθ K le_rfl).ne', one_smul]
    exact analyticOnNhd_id
  · refine ⟨?_, trivial⟩
    simp only [g, towerNewCoordOf_self, smul_smul,
      inv_mul_cancel₀ (hθ K le_rfl).ne', one_smul]
    exact le_rfl
  · refine ⟨?_, trivial⟩
    dsimp only [f, g]
    have hb : θ (j + 1) • (θ (j + 1))⁻¹ •
        towerNewCoordOf L N K embed read log 𝓜 transports W (θ K • a) (j + 1) =
        towerNewCoordOf L N K embed read log 𝓜 transports W (θ K • a) (j + 1) := by
      rw [smul_smul, mul_inv_cancel₀ (hθ (j + 1) (Nat.succ_le_of_lt hj)).ne', one_smul]
    exact (congrArg ((θ j)⁻¹ • ·)
      (towerNewCoordOf_of_lt embed read log 𝓜 transports W _ hj)).trans
        (congrArg (fun b ↦ (θ j)⁻¹ • stepNewCoordOf L (towerSize L N j) embed read log
          (𝓜 (towerSize L N j)) (transports (towerSize L N j)) (W (j + 1)) b) hb.symm)


end Analytic

end LatticeGauge
