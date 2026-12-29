/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.IslandTree
public import GibbsMeasure.Model.LatticeGauge.SectorHessian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The last-annulus link estimate `6 D_h² ε` of CMP 122b, p. 382, is false

T. Bałaban, CMP 122 (1989) 355, p. 382 (local extraction
`balaban1989/sections/1. The Conclusion of the Operation R—Localization, Bounds, and
Exponentiation.md`, line 787): for a bond `b` of the last domain `Ω″^{∼2}_{h+1} ∖ Ω″_{h+1}` and a
field whose plaquettes on that domain satisfy `|V″(∂p′) - 1| < ε`, the field `V₁` in the axial
gauge of the contours of p. 196 of CMP 122 (1989) 175 satisfies
`|V₁(b) - 1| < 6 (100 M R_{j-N+1})² ε` (the first inequality of the display).

**The witness** (Codex rs73 §6): `q = L m` (`m = M R_{h+1}`, odd `L ≥ 37`, odd `m`),
`E = [0, 7q - 1]⁴`, `H = [2q, 5q - 1]⁴`, the contours `annulusWord [3, 2] 0 1 0 (7q - 1) c` of
`E ∖ H` for every threshold `2q - 1 ≤ c ≤ 5q - 1` (for nested boxes these are the source's
contours, Codex rs78 §5), the link from `x = (c, D, T, T)` along the first axis, `D = 7q - 1`,
`2T = D`, and the SU(2) field `diag (e^{iθx₀}, e^{-iθx₀})` on the links along the second axis
(`field`), of curvature `θ` in the first plane. Its loop is the boundary of a `D × D` square, so
`V₁(b) = diag (e^{-iθD²}, e^{iθD²})` (`gaugeTransform_field_link`). At `θ = ε = D⁻²` every plaquette
has `‖V(∂p) - 1‖ < ε` while `‖V₁(b) - 1‖ = 2 sin ½ > 6 (100 m)² ε` since `D ≥ 258 m`
(`exists_norm_gaugeTransform_annulusFrame_sub_one_ge`). Hence the printed sentence fails
(`not_forall_norm_gaugeTransform_annulusFrame_sub_one_lt`).

**Scope.** This negates the printed first inequality of the display at the box geometry above, in
the bond coordinates of the last generating field `V_h` (norm: the C⋆-norm of `Matrix (Fin 2)
(Fin 2) ℂ`). That this box pair is the last annulus of the one-seed quiet history of Codex rs73
§6.1, with `q = L M R_{h+1}` `V_h` bonds per level-`(h+1)` cell (rs73 §5), is NOT formalized here
(Divergences RS44-FILLING). The final factor `48⁻²` of the same page is not refuted (Codex rs76).
The witness is a single box shell; for non-box (e.g. solid-torus) components the printed local
argument has a further gap (Codex rs79; Divergences RS44-FILLING).
-/

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section DiagPhase

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem diagPhase_zero : diagPhase (0 : n → ℝ) = 1 := by
  ext1
  simp [coe_diagPhase]

theorem diagPhase_pow (φ : n → ℝ) (k : ℕ) : diagPhase φ ^ k = diagPhase (k • φ) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, diagPhase_zero]
  | succ k ih => rw [pow_succ, ih, diagPhase_mul, succ_nsmul]

/-- The distance of a diagonal unitary to `1` in the C⋆-norm is the largest distance of its
phases to `1`. -/
theorem norm_coe_diagPhase_sub_one (φ : n → ℝ) :
    ‖(diagPhase φ : Matrix n n ℂ) - 1‖ = ‖fun k ↦ exp ((φ k : ℂ) * I) - 1‖ := by
  rw [coe_diagPhase, ← diagonal_one, diagonal_sub, l2_opNorm_diagonal]

/-- **The SU(2) phase** `diag (e^{iψ}, e^{-iψ})` is at distance `|2 sin (ψ/2)|` from `1`. -/
theorem norm_coe_diagPhase_pm_sub_one (ψ : ℝ) :
    ‖(diagPhase (fun k : Fin 2 ↦ ψ * ![1, -1] k) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ =
      |2 * Real.sin (ψ / 2)| := by
  rw [norm_coe_diagPhase_sub_one]
  have h : ∀ k : Fin 2, ‖exp (((ψ * ![1, -1] k : ℝ) : ℂ) * I) - 1‖ = |2 * Real.sin (ψ / 2)| := by
    intro k
    fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, mul_one]
      rw [mul_comm, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one]
      rw [mul_comm, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, neg_div, Real.sin_neg,
        mul_neg, abs_neg]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k ↦ (h k).le) ?_
  exact (h 0).symm.le.trans (norm_le_pi_norm (fun k ↦ exp (((ψ * ![1, -1] k : ℝ) : ℂ) * I) - 1) 0)

/-- The SU(2) phase has determinant `1`. -/
theorem det_coe_diagPhase_pm (ψ : ℝ) :
    (diagPhase (fun k : Fin 2 ↦ ψ * ![1, -1] k) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [coe_diagPhase, det_diagonal, Fin.prod_univ_two, ← Complex.exp_add]
  simp

end DiagPhase

namespace LargeField.LastAnnulusCounterexample

/-- **The witness field** (Codex rs73 §6.4, in the Landau gauge): `diag (e^{iθx₀}, e^{-iθx₀})` on
the links along the second axis, `1` on the others. Its curvature is `θ` in the first plane
(`plaquetteHolonomy_field`). -/
noncomputable def field (θ : ℝ) (l : LatticeLink (Fin 4 → ℤ) (Fin 4)) :
    unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
  if l.dir = 1 then diagPhase fun k ↦ θ * l.site 0 * ![1, -1] k else 1

/-- The witness field is SU(2)-valued. -/
theorem det_field (θ : ℝ) (l : LatticeLink (Fin 4 → ℤ) (Fin 4)) :
    ((field θ l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  unfold field
  split
  · exact det_coe_diagPhase_pm _
  · simp

/-- Off the second axis the witness field carries `1`. -/
theorem pathHolonomy_field_of_ne (θ : ℝ) {w : List (Fin 4 × Bool)} (hw : ∀ s ∈ w, s.1 ≠ 1)
    (y : Fin 4 → ℤ) : pathHolonomy (Pi.single · 1) (field θ) y w = 1 := by
  induction w generalizing y with
  | nil => rfl
  | cons s w ih =>
    rw [pathHolonomy_cons, ih (fun s' hs' ↦ hw s' (by simp [hs'])), mul_one]
    have hs : s.1 ≠ 1 := hw s (by simp)
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport, field, hs]

/-- Along the second axis the phase of the witness field is constant. -/
theorem pathHolonomy_field_replicate (θ : ℝ) (k : ℕ) (y : Fin 4 → ℤ) :
    pathHolonomy (Pi.single · 1) (field θ) y (List.replicate k (1, true)) =
      (diagPhase fun j ↦ θ * y 0 * ![1, -1] j) ^ k := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, pathHolonomy_cons, ih, pow_succ']
    simp [stepTransport, stepTarget, field]

/-- **The transport of the witness field along `w₁`, `k` steps along the second axis, `w₂`**, when
`w₁`, `w₂` avoid the second axis: the phase at the end of `w₁`, `k` times. -/
theorem pathHolonomy_field_append_replicate (θ : ℝ) (y : Fin 4 → ℤ) {w₁ w₂ : List (Fin 4 × Bool)}
    (h₁ : ∀ s ∈ w₁, s.1 ≠ 1) (h₂ : ∀ s ∈ w₂, s.1 ≠ 1) (k : ℕ) :
    pathHolonomy (Pi.single · 1) (field θ) y (w₁ ++ List.replicate k (1, true) ++ w₂) =
      (diagPhase fun j ↦ θ * pathEnd (Pi.single · 1) y w₁ 0 * ![1, -1] j) ^ k := by
  rw [pathHolonomy_append, pathHolonomy_append, pathHolonomy_field_of_ne θ h₁,
    pathHolonomy_field_of_ne θ h₂, pathHolonomy_field_replicate, one_mul, mul_one]

/-- **The curvature of the witness field**: `θ` on the plaquettes of the first plane, `0` on the
others. -/
theorem plaquetteHolonomy_field (θ : ℝ) (p : LatticePlaquette (Fin 4 → ℤ) (Fin 4)) :
    plaquetteHolonomy (Pi.single · 1) (field θ) p = 1 ∨
      plaquetteHolonomy (Pi.single · 1) (field θ) p = diagPhase fun j ↦ θ * ![1, -1] j := by
  have key : ∀ a : ℝ, ((fun k : Fin 2 ↦ θ * (a + 1) * ![1, -1] k) +
      -fun k ↦ θ * a * ![1, -1] k) = fun j ↦ θ * ![1, -1] j := by
    intro a
    funext j
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  obtain ⟨x, μ, ν, h⟩ := p
  simp only [plaquetteHolonomy, squareHolonomy]
  fin_cases μ <;> fin_cases ν <;> simp at h <;>
    simp [field, diagPhase_inv, diagPhase_mul, diagPhase_zero, key]

/-- Every plaquette of the witness field is within `|2 sin (θ/2)|` of `1`. -/
theorem norm_plaquetteHolonomy_field_sub_one_le (θ : ℝ)
    (p : LatticePlaquette (Fin 4 → ℤ) (Fin 4)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (field θ) p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ |2 * Real.sin (θ / 2)| := by
  rcases plaquetteHolonomy_field θ p with h | h <;> rw [h]
  · simp
  · exact (norm_coe_diagPhase_pm_sub_one θ).le

theorem ne_one_of_mem_replicate {k : ℕ} {μ : Fin 4} {b : Bool} (hμ : μ ≠ 1) :
    ∀ s ∈ List.replicate k (μ, b), s.1 ≠ 1 := by
  intro s hs
  rw [(List.mem_replicate.1 hs).2]
  exact hμ

/-- **The gauge-fixed witness link** (Codex rs73 (6.4)): for `x = (c, D, T, T)`, `0 ≤ c < D`,
`0 ≤ T`, the contour of `x` is axial with its second-axis steps at `x₀ = 0`, and the contour of
`x + e₀` is the detour with its second-axis steps on the far face `x₀ = D`; so the frame gauge of
the witness field carries `diag (e^{-iθD²}, e^{iθD²})` on the link `⟨x, 0⟩`. -/
theorem gaugeTransform_field_link (θ : ℝ) {c D T : ℤ} (hc : 0 ≤ c) (hcD : c < D) (hT : 0 ≤ T) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (pathFrame (Pi.single · 1) 0 (annulusWord [3, 2] 0 1 0 (fun _ ↦ D) c) (field θ))
        (field θ) ⟨![c, D, T, T], 0⟩ =
      diagPhase fun j ↦ -(θ * D * D) * ![1, -1] j := by
  have hD : 0 ≤ D := hc.trans hcD.le
  have hx : annulusWord [3, 2] 0 1 0 (fun _ ↦ D) c ![c, D, T, T] =
      (List.replicate T.natAbs (3, true) ++ List.replicate T.natAbs (2, true)) ++
        List.replicate D.natAbs (1, true) ++ List.replicate c.natAbs (0, true) := by
    unfold annulusWord
    simp [axialWord, hT, hD, hc]
  have hzx : (![c, D, T, T] + Pi.single 0 1 : Fin 4 → ℤ) = ![c + 1, D, T, T] := by
    funext μ
    fin_cases μ <;> simp
  have hz : annulusWord [3, 2] 0 1 0 (fun _ ↦ D) c ![c + 1, D, T, T] =
      (List.replicate T.natAbs (3, true) ++ List.replicate T.natAbs (2, true) ++
        List.replicate D.toNat (0, true)) ++ List.replicate D.toNat (1, true) ++
          List.replicate (D - (c + 1)).toNat (0, false) := by
    unfold annulusWord
    simp [axialWord, hT]
  have hpx : pathHolonomy (Pi.single · 1) (field θ) 0
      (annulusWord [3, 2] 0 1 0 (fun _ ↦ D) c ![c, D, T, T]) = 1 := by
    rw [hx, pathHolonomy_field_append_replicate θ 0
      (List.forall_mem_append.2 ⟨ne_one_of_mem_replicate (by decide),
        ne_one_of_mem_replicate (by decide)⟩) (ne_one_of_mem_replicate (by decide))]
    have h0 : pathEnd (Pi.single · 1) (0 : Fin 4 → ℤ)
        (List.replicate T.natAbs (3, true) ++ List.replicate T.natAbs (2, true)) 0 = 0 := by
      simp [pathEnd_eq_add_sum, List.map_replicate, List.sum_replicate]
    rw [h0, show (diagPhase fun j : Fin 2 ↦ θ * ((0 : ℤ) : ℝ) * ![1, -1] j) = 1 by
      rw [← diagPhase_zero]; congr 1; funext j; simp, one_pow]
  have hpz : pathHolonomy (Pi.single · 1) (field θ) 0
      (annulusWord [3, 2] 0 1 0 (fun _ ↦ D) c ![c + 1, D, T, T]) =
        diagPhase fun j ↦ θ * D * D * ![1, -1] j := by
    rw [hz, pathHolonomy_field_append_replicate θ 0
      (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨ne_one_of_mem_replicate (by decide),
        ne_one_of_mem_replicate (by decide)⟩, ne_one_of_mem_replicate (by decide)⟩)
      (ne_one_of_mem_replicate (by decide))]
    have hDn : ((D.toNat : ℕ) : ℝ) = D := by exact_mod_cast Int.toNat_of_nonneg hD
    have h0 : pathEnd (Pi.single · 1) (0 : Fin 4 → ℤ)
        (List.replicate T.natAbs (3, true) ++ List.replicate T.natAbs (2, true) ++
          List.replicate D.toNat (0, true)) 0 = D := by
      simp [pathEnd_eq_add_sum, List.map_replicate, List.sum_replicate, hD]
    rw [h0, diagPhase_pow]
    congr 1
    funext j
    simp only [Pi.smul_apply, nsmul_eq_mul, hDn]
    ring
  rw [gaugeTransform_apply]
  simp only [pathFrame, LatticeLink.target]
  rw [hzx, hpx, hpz, show field θ ⟨![c, D, T, T], 0⟩ = 1 by simp [field], one_mul, one_mul,
    diagPhase_inv]
  congr 1
  funext j
  simp only [Pi.neg_apply]
  ring

section Witness

/-- **The printed last-annulus estimate fails at the witness** (Codex rs73 §6; negates the first
inequality of CMP 122 (1989) 355, p. 382, display at local line 787 of the extraction, as printed;
the final factor `48⁻²` is not refuted). For odd `L ≥ 37`, odd `m` (`m = M R_{h+1}`), `q = L m`,
`E = [0, 7q - 1]⁴`, `H = [2q, 5q - 1]⁴` and every threshold `2q - 1 ≤ c ≤ 5q - 1` of the contours
`annulusWord [3, 2] 0 1 0 (7q - 1) c`, there are an SU(2) field and `ε > 0` with every plaquette
within `ε` of `1`, and a link of `E ∖ H` (both end points) whose value in the axial gauge of the
contours is at distance `≥ 6 (100 m)² ε` from `1`. Scope: the box geometry in `V_h` bond
coordinates; its realization as the last annulus of the quiet history of rs73 §6.1 is not
formalized (Divergences RS44-FILLING). -/
theorem exists_norm_gaugeTransform_annulusFrame_sub_one_ge {L m : ℕ} (hL : 37 ≤ L)
    (hLo : Odd L) (hmo : Odd m) {c : ℤ} (hc₁ : 2 * (L * m : ℤ) - 1 ≤ c)
    (hc₂ : c ≤ 5 * (L * m : ℤ) - 1) :
    ∃ U : LatticeLink (Fin 4 → ℤ) (Fin 4) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) ∧ ∃ ε : ℝ, 0 < ε ∧
      (∀ p : LatticePlaquette (Fin 4 → ℤ) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < ε) ∧
      ∃ l : LatticeLink (Fin 4 → ℤ) (Fin 4),
        l.site ∈ integerBox 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) \
          integerBox (fun _ ↦ 2 * (L * m : ℤ)) (fun _ ↦ 5 * (L * m : ℤ) - 1) ∧
        l.site + Pi.single l.dir 1 ∈ integerBox 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) \
          integerBox (fun _ ↦ 2 * (L * m : ℤ)) (fun _ ↦ 5 * (L * m : ℤ) - 1) ∧
        6 * (100 * m : ℝ) ^ 2 * ε ≤
          ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (pathFrame (Pi.single · 1) 0
              (annulusWord [3, 2] 0 1 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) c) U) U l :
              unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
  obtain ⟨k, hk⟩ := hLo.mul hmo
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmo.pos
  have hL1 : (37 : ℝ) ≤ L := by exact_mod_cast hL
  have hkq : (L * m : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  set D : ℤ := 7 * (L * m : ℤ) - 1 with hDdef
  have hDr : (D : ℝ) = 7 * L * m - 1 := by rw [hDdef]; push_cast; ring
  have hD258 : 258 * (m : ℝ) ≤ D := by rw [hDr]; nlinarith
  have hDpos : (0 : ℝ) < D := by linarith
  set θ : ℝ := 1 / ((D : ℝ) * D) with hθ
  have hθpos : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    nlinarith
  have hθD : θ * D * D = 1 := by rw [hθ]; field_simp
  refine ⟨field θ, det_field θ, θ, hθpos, fun p ↦ ?_, ⟨![c, D, 7 * k + 3, 7 * k + 3], 0⟩, ?_,
    ?_, ?_⟩
  · refine (norm_plaquetteHolonomy_field_sub_one_le θ p).trans_lt ?_
    have hs : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
    rw [abs_of_pos (by positivity)]
    linarith [Real.sin_lt (by positivity : 0 < θ / 2)]
  · refine ⟨fun μ ↦ ?_, fun h ↦ ?_⟩
    · fin_cases μ <;> simp <;> omega
    · have := (h 1).2
      simp at this
      omega
  · refine ⟨fun μ ↦ ?_, fun h ↦ ?_⟩
    · fin_cases μ <;> simp <;> omega
    · have := (h 1).2
      simp at this
      omega
  · have hT : D = 7 * k + 3 + (7 * k + 3) := by omega
    rw [gaugeTransform_field_link θ (by omega) (by omega) (by omega), hθD,
      norm_coe_diagPhase_pm_sub_one (-1)]
    have hs := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.sin_neg, mul_neg, abs_neg,
      abs_of_pos (by linarith)]
    rw [hθ, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    nlinarith

/-- **CMP 122 (1989) 355, p. 382, first inequality of the display at local line 787, is false**
(negates that printed sentence; the final factor `48⁻²` is not refuted, Codex rs76): it is not true
that for every SU(2) field `U` and every `ε`, if every plaquette of the last annulus `E ∖ H` (all
four corners) is within `ε` of `1`, then every link of `E ∖ H` is within `6 (100 M R_{j-N+1})² ε`
of `1` in the axial gauge of the contours. Here `m = M R_{j-N+1}` is odd, `L ≥ 37` odd, `q = L m`,
`E = [0, 7q - 1]⁴`, `H = [2q, 5q - 1]⁴`, any threshold `2q - 1 ≤ c ≤ 5q - 1` (Codex rs73 §6).
Scope as in `exists_norm_gaugeTransform_annulusFrame_sub_one_ge`. -/
theorem not_forall_norm_gaugeTransform_annulusFrame_sub_one_lt {L m : ℕ} (hL : 37 ≤ L)
    (hLo : Odd L) (hmo : Odd m) {c : ℤ} (hc₁ : 2 * (L * m : ℤ) - 1 ≤ c)
    (hc₂ : c ≤ 5 * (L * m : ℤ) - 1) :
    ¬ ∀ U : LatticeLink (Fin 4 → ℤ) (Fin 4) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) → ∀ ε : ℝ,
      (∀ p : LatticePlaquette (Fin 4 → ℤ) (Fin 4),
        p.site ∈ integerBox 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) \
          integerBox (fun _ ↦ 2 * (L * m : ℤ)) (fun _ ↦ 5 * (L * m : ℤ) - 1) →
        p.site + Pi.single p.dir1 1 ∈ integerBox 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) \
          integerBox (fun _ ↦ 2 * (L * m : ℤ)) (fun _ ↦ 5 * (L * m : ℤ) - 1) →
        p.site + Pi.single p.dir2 1 ∈ integerBox 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) \
          integerBox (fun _ ↦ 2 * (L * m : ℤ)) (fun _ ↦ 5 * (L * m : ℤ) - 1) →
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
          integerBox 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) \
            integerBox (fun _ ↦ 2 * (L * m : ℤ)) (fun _ ↦ 5 * (L * m : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < ε) →
      ∀ l : LatticeLink (Fin 4 → ℤ) (Fin 4),
        l.site ∈ integerBox 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) \
          integerBox (fun _ ↦ 2 * (L * m : ℤ)) (fun _ ↦ 5 * (L * m : ℤ) - 1) →
        l.site + Pi.single l.dir 1 ∈ integerBox 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) \
          integerBox (fun _ ↦ 2 * (L * m : ℤ)) (fun _ ↦ 5 * (L * m : ℤ) - 1) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (pathFrame (Pi.single · 1) 0
              (annulusWord [3, 2] 0 1 0 (fun _ ↦ 7 * (L * m : ℤ) - 1) c) U) U l :
              unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
          6 * (100 * m : ℝ) ^ 2 * ε := by
  intro H
  obtain ⟨U, hU, ε, -, hp, l, hl₁, hl₂, hge⟩ :=
    exists_norm_gaugeTransform_annulusFrame_sub_one_ge hL hLo hmo hc₁ hc₂
  exact (H U hU ε (fun p _ _ _ _ ↦ hp p) l hl₁ hl₂).not_ge hge

end Witness

end LargeField.LastAnnulusCounterexample

end LatticeGauge
