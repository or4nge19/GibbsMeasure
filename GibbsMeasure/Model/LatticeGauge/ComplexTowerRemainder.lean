/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTower
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.RegularPair
public import GibbsMeasure.Mathlib.Analysis.Analytic.LineRemainder

/-!
# CMP 98 Proposition 4 on the curl-aware ball, uniformly in the depth

T. Bałaban, CMP 98 (1985), Proposition 4, (134)–(135): the `k`-step average
`Q_k = iterCoarseLogC A L N k` of the complexified fields is analytic, and its nonlinear part
`C_k(A) = Q_k(A) - Q_k′ A` is bounded by `C₂ |A|²`, with constants independent of `k`. Here on the
**curl-aware ball** (`curlScaling`, research note RS6 (3.1)): on the finest torus `(ℤ/L^k N)^ι` at
spacing `η` the norm `‖Z‖_η = max (sup |Z| / η, sup |curl Z| / η²)` (`torusCurlScaling`), on the
coarsest torus the same norm at spacing `σ = L^k η ≤ 1`.

**Theorem** (`exists_iterCoarseLogC_curlBall`). There are `r > 0`, `C` depending on `d`, `L ≥ 2`
and `A` only such that for every `N`, `k`, `η` with `L^k η ≤ 1` and all `Z₀`, `W` in the
`η`-ball of radius `r`:

* `Q_k` is analytic at `Z₀`;
* `‖Q_k′(Z₀) W‖_σ ≤ C ‖W‖_η` (the linear part is bounded uniformly in `k`);
* `‖Q_k(Z₀ + W) - Q_k(Z₀) - Q_k′(Z₀) W‖_σ ≤ C ‖W‖_η²` ((134)–(135), at every background `Z₀` of
  the ball, which is CMP 98 Proposition 7's uniformity in the background as well).

For the carrier's average (the block average (0.4) of CMP 109) the plain-supremum form of CMP 98
(128)–(131) is not compiled: its linearisation at `1` is the straight-line average minus a coarse
gradient (`map_linearAverageC_eq_torusLineAverage_sub_gradient`), which the plain supremum does not
make small; the curl part of the norm absorbs it (`norm_linearAverageC_le_of_curl`). The print's
(124)–(126) are about its own average (42), whose linear form at `V₀ = 1` is the main term (125).

**Proof.** The ball maps into the hypotheses of Proposition 1 along the tower
(`exists_norm_iterCoarseLogC_le`): links `≤ η r`, curls `≤ η² r`, hence plaquettes
`≤ η² (r + 16 r²)` (`norm_plaquetteHolonomy_expField_sub_one_le_of_curlC`); the tower bound gives
`Q_k` analytic on the ball of radius `5 r` with `‖Q_k‖_σ ≤ M` there
(`exists_iterCoarseLogC_curlBall_bound`; the coarse curls from the coarse plaquettes,
`norm_curlC_le_of_expField`). The estimates are Cauchy's, along the complex line through `Z₀` in
the direction of `W` (`norm_sub_sub_fderiv_line_le`, `norm_fderiv_line_le`), componentwise on
the coarse links and the coarse curls.
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### The curl-aware norm at a constant spacing -/

variable (A) in
/-- **The curl-aware scaling at a constant spacing** `η` on the torus `(ℤ/M)^ι`. -/
noncomputable abbrev torusCurlScaling (M : ℕ) (η : ℝ) (hη : 0 < η) :
    ScaledSupData ℂ (LatticeLink (ι → ZMod M) ι) (LatticePlaquette (ι → ZMod M) ι) A :=
  curlScaling (Pi.single · 1) (fun _ ↦ η) fun _ ↦ hη

omit [Fintype ι] in
/-- **Plaquettes from the curl-aware bounds**: with `‖Z‖ ≤ η r`, `r ≤ 1 / 4`, `η ≤ 1`, a
plaquette whose curl is at most `η² r` is within `η² (r + 16 r²)` of `1`. -/
theorem norm_plaquetteHolonomy_expField_sub_one_le_of_curlC {X : Type*} [AddCommGroup X]
    (e : ι → X) (Z : LatticeLink X ι → A) {η r : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hr : r ≤ 1 / 4) (hZ : ∀ l, ‖Z l‖ ≤ η * r) (p : LatticePlaquette X ι)
    (hp : ‖curlC e Z p‖ ≤ η ^ 2 * r) :
    ‖((plaquetteHolonomy e (expField Z) p : Aˣ) : A) - 1‖ ≤ η ^ 2 * (r + 16 * r ^ 2) := by
  have h := norm_plaquetteHolonomy_expField_sub_one_le_curl e Z p
  rw [← curlC_eq_sub] at h
  set σ := ‖Z ⟨p.site, p.dir1⟩‖ + ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ +
    ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖Z ⟨p.site, p.dir2⟩‖ with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ4 : σ ≤ 4 * (η * r) := by
    linarith [hZ ⟨p.site, p.dir1⟩, hZ ⟨p.site + e p.dir1, p.dir2⟩,
      hZ ⟨p.site + e p.dir2, p.dir1⟩, hZ ⟨p.site, p.dir2⟩]
  have hηr : η * r ≤ 1 / 4 := by nlinarith
  have hσ1 : |σ| ≤ 1 := by rw [abs_of_nonneg hσ0]; linarith
  have hexp : Real.exp σ - 1 - σ ≤ σ ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hσ1)
  have hσ2 : σ ^ 2 ≤ 16 * (η ^ 2 * r ^ 2) := by
    have := pow_le_pow_left₀ hσ0 hσ4 2
    nlinarith
  nlinarith

/-! ### The bound on the ball -/

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **The `k`-step average on the curl-aware ball**: there are `r > 0` and `M` depending on `d`,
`L ≥ 2` and `A` only such that for `L^k η ≤ 1` the `k`-step average is analytic at every `Y` of the
`η`-ball of radius `r`, with coarse links at most `σ M` and coarse curls at most `σ² M`,
`σ = L^k η`. -/
theorem exists_iterCoarseLogC_curlBall_bound (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (N : ℕ) [NeZero N] (k : ℕ) (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N k)) ι → A,
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N k) η hη) Y‖ ≤ r →
      AnalyticAt ℂ (iterCoarseLogC A L N k) Y ∧
      (∀ c, ‖iterCoarseLogC A L N k Y c‖ ≤ (L : ℝ) ^ k * η * M) ∧
      ∀ P, ‖curlC (Pi.single · 1) (iterCoarseLogC A L N k Y) P‖ ≤ ((L : ℝ) ^ k * η) ^ 2 * M := by
  obtain ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb, hT⟩ :=
    exists_norm_iterCoarseLogC_le (ι := ι) A L
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (a₀ / 2) (min (1 / 16) (b₀ * Real.exp (-κb) / 2)) :=
    ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hra : r ≤ a₀ / 2 := hr ▸ min_le_left _ _
  have hr16 : r ≤ 1 / 16 := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ b₀ * Real.exp (-κb) / 2 := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr0, max a₀ (b₀ + 12 * a₀ ^ 2), le_max_of_le_left ha₀.le,
    fun N _ k η hη hN hσ1 Y hY ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1
  have hη1 : η ≤ 1 := by nlinarith
  set σ := (L : ℝ) ^ k * η with hσ
  have hσ0 : 0 < σ := by positivity
  -- the hypotheses of the tower
  obtain ⟨hYl, hYc⟩ := (CurlNorm.norm_le_iff hr0.le).1 hY
  have hl : ∀ l, ‖Y l‖ ≤ η * r := fun l ↦ by
    have := hYl l
    simp only [ScaledSup.toFun_ofFun] at this
    linarith
  have hp (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤
        η ^ 2 * (r + 16 * r ^ 2) := by
    refine norm_plaquetteHolonomy_expField_sub_one_le_of_curlC _ Y hη.le hη1
      (by linarith) hl p ?_
    have := hYc p
    simp only [ScaledSup.toFun_ofFun] at this
    linarith
  have hS0 := towerSpacingSum_nonneg L k hη.le
  have hS : towerSpacingSum L k η ≤ 1 := by
    refine (towerSpacingSum_le hL k hη.le).trans ?_
    rw [div_le_one (by linarith)]
    linarith
  have ha : r + κa * towerSpacingSum L k η ≤ a₀ := by
    have := mul_le_of_le_one_right hκa hS
    linarith
  have hb : (r + 16 * r ^ 2) * Real.exp (κb * towerSpacingSum L k η) ≤ b₀ := by
    have h1 : r + 16 * r ^ 2 ≤ 2 * r := by nlinarith
    have h2 : Real.exp (κb * towerSpacingSum L k η) ≤ Real.exp κb :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hκb hS)
    have h3 : 2 * r * Real.exp κb ≤ b₀ := by
      have := mul_le_mul_of_nonneg_right hrb (Real.exp_pos κb).le
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one] at this
      linarith
    calc (r + 16 * r ^ 2) * Real.exp (κb * towerSpacingSum L k η) ≤ 2 * r * Real.exp κb :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ b₀ := h3
  obtain ⟨han, hc, hP⟩ := hT N k Y η r (r + 16 * r ^ 2) hN hη.le hσ1 hr0.le (by positivity) ha hb
    hl hp
  -- the coarse links and curls
  have hcl (c : LatticeLink (ι → ZMod N) ι) : ‖iterCoarseLogC A L N k Y c‖ ≤ σ * a₀ :=
    (hc c).trans (mul_le_mul_of_nonneg_left ha hσ0.le)
  refine ⟨han, fun c ↦ (hcl c).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hσ0.le),
    fun P ↦ ?_⟩
  have h4 : 4 * (σ * a₀) ≤ 1 := by nlinarith
  have hcurl := norm_curlC_le_of_expField (Pi.single · 1) (iterCoarseLogC A L N k Y) P
    (fun l _ ↦ hcl l) h4
  have hPb : ‖((plaquetteHolonomy (Pi.single · 1) (expField (iterCoarseLogC A L N k Y)) P :
      Aˣ) : A) - 1‖ ≤ σ ^ 2 * b₀ :=
    (hP P).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  calc ‖curlC (Pi.single · 1) (iterCoarseLogC A L N k Y) P‖
      ≤ σ ^ 2 * (b₀ + 12 * a₀ ^ 2) := by nlinarith
    _ ≤ σ ^ 2 * max a₀ (b₀ + 12 * a₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)

/-! ### Proposition 4 -/

variable (A L) in
/-- **CMP 98 Proposition 4 on the curl-aware ball, uniformly in the depth**: see the module
documentation. -/
theorem exists_iterCoarseLogC_curlBall (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (k : ℕ) (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
      ∀ Z₀ W : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη),
      ‖Z₀‖ ≤ r → ‖W‖ ≤ r →
      AnalyticAt ℂ (iterCoarseLogC A L N k) (ScaledSup.toFun Z₀) ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
          (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη))
        (fderiv ℂ (iterCoarseLogC A L N k) (ScaledSup.toFun Z₀) (ScaledSup.toFun W))‖ ≤
        C * ‖W‖ ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
          (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη))
        (iterCoarseLogC A L N k (ScaledSup.toFun Z₀ + ScaledSup.toFun W) -
          iterCoarseLogC A L N k (ScaledSup.toFun Z₀) -
          fderiv ℂ (iterCoarseLogC A L N k) (ScaledSup.toFun Z₀) (ScaledSup.toFun W))‖ ≤
        C * ‖W‖ ^ 2 := by
  obtain ⟨r, hr, M, hM, hB⟩ := exists_iterCoarseLogC_curlBall_bound (ι := ι) A L hL
  set R : ℝ := 4 * (r / 5) with hR
  have hR0 : 0 < R := by positivity
  refine ⟨r / 5, by positivity, max (2 * M / R) (8 * M / R ^ 2),
    le_max_of_le_left (div_nonneg (mul_nonneg zero_le_two hM) hR0.le),
    fun N _ k η hη hN hσ1 Z₀ W hZ₀ hW ↦ ?_⟩
  set F := iterCoarseLogC (ι := ι) A L N k with hF
  set σ := (L : ℝ) ^ k * η with hσ
  have hσ0 : 0 < σ := mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη
  -- the ball
  have hball (Y : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))
      (hY : ‖Y‖ ≤ r) := hB N k η hη hN hσ1 (ScaledSup.toFun Y) (by simpa using hY)
  have han₀ : AnalyticAt ℂ F (ScaledSup.toFun Z₀) :=
    (hball Z₀ (hZ₀.trans (by linarith))).1
  refine ⟨han₀, ?_⟩
  rcases eq_or_ne W 0 with rfl | hW0
  · have h0 : ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod N) ι) (LatticePlaquette (ι → ZMod N) ι)
        A, ScaledSup.ofFun S 0 = 0 := fun _ ↦ rfl
    simp [h0]
  -- the line through `Z₀` in the direction of `W`
  set s : ℝ := ‖W‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hW0
  set u := ((s : ℂ)⁻¹) • W with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
      inv_mul_cancel₀ hs0.ne']
  have hline (t : ℂ) (ht : ‖t‖ < R) :
      ‖Z₀ + t • u‖ ≤ r := by
    calc ‖Z₀ + t • u‖ ≤ ‖Z₀‖ + ‖t‖ * ‖u‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ r / 5 + R * 1 := by rw [hun]; gcongr
      _ = r := by rw [hR]; ring
  have hlin (t : ℂ) : ScaledSup.toFun Z₀ + t • ScaledSup.toFun u =
      ScaledSup.toFun (Z₀ + t • u) := by simp
  have hsu : ((s : ℂ)) • ScaledSup.toFun u = ScaledSup.toFun W := by
    rw [hu, ScaledSup.toFun_smul, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs0.ne'),
      one_smul]
  have hFan (t : ℂ) (ht : ‖t‖ < R) :
      AnalyticAt ℂ F (ScaledSup.toFun Z₀ + t • ScaledSup.toFun u) := by
    rw [hlin]; exact (hball _ (hline t ht)).1
  have hdiff : DifferentiableAt ℂ F (ScaledSup.toFun Z₀) := han₀.differentiableAt
  -- the coarse links
  have hlink (c : LatticeLink (ι → ZMod N) ι) :
      ‖fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun W) c‖ ≤ 2 * M / R * s * σ ∧
      ‖(F (ScaledSup.toFun Z₀ + ScaledSup.toFun W) - F (ScaledSup.toFun Z₀) -
        fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun W)) c‖ ≤ 8 * M / R ^ 2 * s ^ 2 * σ := by
    have hgan (t : ℂ) (ht : ‖t‖ < R) : AnalyticAt ℂ (fun Y ↦ F Y c)
        (ScaledSup.toFun Z₀ + t • ScaledSup.toFun u) := analyticAt_pi_iff.1 (hFan t ht) c
    have hgM (t : ℂ) (ht : ‖t‖ < R) :
        ‖F (ScaledSup.toFun Z₀ + t • ScaledSup.toFun u) c‖ ≤ σ * M := by
      rw [hlin]; exact (hball _ (hline t ht)).2.1 c
    have hd : ∀ v, fderiv ℂ (fun Y ↦ F Y c) (ScaledSup.toFun Z₀) v =
        fderiv ℂ F (ScaledSup.toFun Z₀) v c := fun v ↦ by
      rw [fderiv_apply hdiff c]
      rfl
    have h1 := norm_fderiv_line_le hR0 hgan hgM
    have h2 := norm_sub_sub_fderiv_line_le hR0 hgan hgM (t := (s : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hR]; linarith)
    rw [hsu, hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h2
    rw [hd] at h1
    constructor
    · rw [← hsu, map_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]
      calc s * ‖fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun u) c‖ ≤ s * (2 * (σ * M) / R) :=
            mul_le_mul_of_nonneg_left h1 hs0.le
        _ = 2 * M / R * s * σ := by ring
    · simp only [Pi.sub_apply]
      calc _ ≤ 8 * (σ * M) / R ^ 2 * s ^ 2 := h2
        _ = 8 * M / R ^ 2 * s ^ 2 * σ := by ring
  -- the coarse curls
  have hcurl (P : LatticePlaquette (ι → ZMod N) ι) :
      ‖curlC (Pi.single · 1) (fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun W)) P‖ ≤
        2 * M / R * s * σ ^ 2 ∧
      ‖curlC (Pi.single · 1) (F (ScaledSup.toFun Z₀ + ScaledSup.toFun W) -
        F (ScaledSup.toFun Z₀) - fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun W)) P‖ ≤
        8 * M / R ^ 2 * s ^ 2 * σ ^ 2 := by
    set K := curlCLM (A := A) (fun i : ι ↦ Pi.single i (1 : ZMod N)) with hK
    have hKF : DifferentiableAt ℂ (fun Y ↦ K (F Y)) (ScaledSup.toFun Z₀) :=
      K.differentiableAt.comp _ hdiff
    have hgan (t : ℂ) (ht : ‖t‖ < R) : AnalyticAt ℂ (fun Y ↦ K (F Y) P)
        (ScaledSup.toFun Z₀ + t • ScaledSup.toFun u) :=
      analyticAt_pi_iff.1 ((K.analyticAt _).comp (hFan t ht)) P
    have hgM (t : ℂ) (ht : ‖t‖ < R) :
        ‖K (F (ScaledSup.toFun Z₀ + t • ScaledSup.toFun u)) P‖ ≤ σ ^ 2 * M := by
      rw [hlin, hK, curlCLM_apply]; exact (hball _ (hline t ht)).2.2 P
    have hd : ∀ v, fderiv ℂ (fun Y ↦ K (F Y) P) (ScaledSup.toFun Z₀) v =
        curlC (Pi.single · 1) (fderiv ℂ F (ScaledSup.toFun Z₀) v) P := fun v ↦ by
      rw [fderiv_apply hKF P]
      change fderiv ℂ (fun Y ↦ K (F Y)) (ScaledSup.toFun Z₀) v P = _
      have hc : HasFDerivAt (fun Y ↦ K (F Y)) (K.comp (fderiv ℂ F (ScaledSup.toFun Z₀)))
          (ScaledSup.toFun Z₀) := K.hasFDerivAt.comp (ScaledSup.toFun Z₀) hdiff.hasFDerivAt
      rw [hc.fderiv]
      rfl
    have h1 := norm_fderiv_line_le hR0 hgan hgM
    have h2 := norm_sub_sub_fderiv_line_le hR0 hgan hgM (t := (s : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hR]; linarith)
    rw [hsu, hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h2
    rw [hd] at h1
    constructor
    · have hsmul : curlC (Pi.single · 1) ((s : ℂ) • fderiv ℂ F (ScaledSup.toFun Z₀)
          (ScaledSup.toFun u)) P = (s : ℂ) • curlC (Pi.single · 1)
            (fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun u)) P := by
        rw [← curlLinear_apply, map_smul, Pi.smul_apply, curlLinear_apply]
      rw [← hsu, map_smul, hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      calc s * ‖curlC (Pi.single · 1) (fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun u)) P‖
          ≤ s * (2 * (σ ^ 2 * M) / R) := mul_le_mul_of_nonneg_left h1 hs0.le
        _ = 2 * M / R * s * σ ^ 2 := by ring
    · have hsub : curlC (Pi.single · 1) (F (ScaledSup.toFun Z₀ + ScaledSup.toFun W) -
          F (ScaledSup.toFun Z₀) - fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun W)) P =
          K (F (ScaledSup.toFun Z₀ + ScaledSup.toFun W)) P - K (F (ScaledSup.toFun Z₀)) P -
            curlC (Pi.single · 1) (fderiv ℂ F (ScaledSup.toFun Z₀) (ScaledSup.toFun W)) P := by
        rw [hK, curlCLM_apply, curlCLM_apply, ← curlLinear_apply, map_sub, map_sub]
        rfl
      rw [hsub]
      calc _ ≤ 8 * (σ ^ 2 * M) / R ^ 2 * s ^ 2 := h2
        _ = 8 * M / R ^ 2 * s ^ 2 * σ ^ 2 := by ring
  -- the curl-aware norms
  have hC1 : 2 * M / R ≤ max (2 * M / R) (8 * M / R ^ 2) := le_max_left _ _
  have hC2 : 8 * M / R ^ 2 ≤ max (2 * M / R) (8 * M / R ^ 2) := le_max_right _ _
  constructor
  · refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun c ↦ ?_, fun P ↦ ?_⟩
    · simp only [ScaledSup.toFun_ofFun]
      refine (hlink c).1.trans ?_
      have := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hs0.le hσ0.le)
      nlinarith
    · simp only [ScaledSup.toFun_ofFun]
      refine (hcurl P).1.trans ?_
      have := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hs0.le (sq_nonneg σ))
      nlinarith
  · refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun c ↦ ?_, fun P ↦ ?_⟩
    · simp only [ScaledSup.toFun_ofFun]
      refine (hlink c).2.trans ?_
      have := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (sq_nonneg s) hσ0.le)
      nlinarith
    · simp only [ScaledSup.toFun_ofFun]
      refine (hcurl P).2.trans ?_
      have := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (sq_nonneg s) (sq_nonneg σ))
      nlinarith

end LatticeGauge
