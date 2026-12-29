/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ContourMeanDerivative
public import GibbsMeasure.Model.LatticeGauge.LargeField.SquareKernel
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.ExpPlaquette
public import GibbsMeasure.Mathlib.Analysis.Complex.SchwarzSecondOrder

/-!
# The one-step curvature estimate at the complex branch

YM3/YM3_main.tex @5d883a6, proof of Lemma I-10-97 (L6134–6253), after the comb gauge: for a
self-adjoint bond function `a` with `s_a = sup |a| ≤ r_*/4` (`r_* = averageLogRadius d L`,
I-10-93) and a coarse plaquette `p'` at whose four bonds the complex block average `𝓜(e^{ia})` is
unitary (the source's "the average is real"):

* `averageLog_norm_le_and_norm_sub_fderiv_le` (L6144–6158): `φ(c) = Φ_𝗆(a)(c)` has
  `|φ(c)| ≤ s_a/r_*` and `|φ(c) - Φ_𝗆'(0) a| ≤ 2 s_a² r_*⁻²` (the Schwarz bounds on the ball of
  radius `r_*`, `Complex.norm_le_div_and_norm_sub_fderiv_le_of_mapsTo_ball`);
* `isSelfAdjoint_averageLog_and_coe_eq_exp`: at a unitary average, `φ(c) ∈ 𝔤` and
  `𝓜(e^{ia})(c) = e^{iφ(c)}` (L6141–6143);
* `norm_plaquetteHolonomy_complexBlockAverage_sub_one_le_curl`: the coarse product error and the
  square identity (L6160–6222), with (I-10-100) (`fderiv_averageLog_zero_apply`):
  `|∂𝓜(e^{ia})(p') - 1| ≤ |L^{-d} ∑_{x ∈ B(y₁)} ∑_{p ∈ S_x} a(∂p)| + 40 s_a² r_*⁻²`;
* `norm_curl_le_norm_plaquetteHolonomy_expField_sub_one_add` (L6224–6241): at a fine plaquette,
  `|a(∂p)| ≤ |∂e^{ia}(p) - 1| + 35 s_a²` (`s_a ≤ 1/16`);
* `norm_plaquetteHolonomy_complexBlockAverage_sub_one_le` (L6243–6251):
  `|∂𝓜(e^{ia})(p') - 1| ≤ ∑_p 𝖶(p', p) |∂e^{ia}(p) - 1| + (35 L² + 40 r_*⁻²) s_a²`, the kernel of
  (I-10-95) (`squareKernel`).

The centred scheme `⋆ = 𝗆` only; the corner scheme has no carrier object (row YM3-HIST-GEOMETRY).
-/

@[expose] public section

open NormedSpace Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

/-- **The Schwarz bounds of `Φ_𝗆`** (YM3 L6144–6158): for `sup |a| ≤ s < r_*`,
`|Φ_𝗆(a)(c)| ≤ s/r_*` and `|Φ_𝗆(a)(c) - Φ_𝗆'(0) a| ≤ 2 (s/r_*)²`. -/
theorem averageLog_norm_le_and_norm_sub_fderiv_le (c : LatticeLink (ι → ZMod N) ι)
    {a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} {s : ℝ} (ha : ‖a‖ ≤ s)
    (hs : s < averageLogRadius (Fintype.card ι) L) :
    ‖(-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c : Matrix n n ℂ)‖ ≤
        s / averageLogRadius (Fintype.card ι) L ∧
      ‖(-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c : Matrix n n ℂ) -
        fderiv ℂ (fun b : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
          (-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField b) c : Matrix n n ℂ))
            0 a‖ ≤ 2 * (s / averageLogRadius (Fintype.card ι) L) ^ 2 := by
  have hr := averageLogRadius_pos (Fintype.card ι) L
  have hv : a ∈ Metric.ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
      (averageLogRadius (Fintype.card ι) L) := mem_ball_zero_iff.2 (ha.trans_lt hs)
  obtain ⟨h1, h2⟩ := Complex.norm_le_div_and_norm_sub_fderiv_le_of_mapsTo_ball
    (analyticOnNhd_averageLog (n := n) L c).differentiableOn
    (fun v hv ↦ (averageLog_bounds L (mem_ball_zero_iff.1 hv) c).2.2) (averageLog_zero L c) hv
  have hq : ‖a‖ / averageLogRadius (Fintype.card ι) L ≤
      s / averageLogRadius (Fintype.card ι) L := div_le_div_of_nonneg_right ha hr.le
  refine ⟨h1.trans hq, h2.trans ?_⟩
  have h0 : 0 ≤ ‖a‖ / averageLogRadius (Fintype.card ι) L := by positivity
  gcongr

/-- **At a unitary average, `φ(c) ∈ 𝔤` and `𝓜(e^{ia})(c) = e^{iφ(c)}`** (YM3 L6141–6143), for
`sup |a| ≤ s`, `4 s ≤ r_*`; the inverse is `e^{-iφ(c)}`. -/
theorem isSelfAdjoint_averageLog_and_coe_eq_exp (c : LatticeLink (ι → ZMod N) ι)
    {a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} {s : ℝ} (ha : ‖a‖ ≤ s)
    (hs : 4 * s ≤ averageLogRadius (Fintype.card ι) L)
    (hu : (complexBlockAverage L N (expField a) c : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) :
    IsSelfAdjoint
        ((-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c : Matrix n n ℂ)) ∧
      (complexBlockAverage L N (expField a) c : Matrix n n ℂ) = exp (Complex.I •
        ((-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c : Matrix n n ℂ))) ∧
      ((complexBlockAverage L N (expField a) c)⁻¹ : (Matrix n n ℂ)ˣ) = exp (-(Complex.I •
        ((-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c : Matrix n n ℂ)))) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hr := averageLogRadius_pos (Fintype.card ι) L
  have hs0 : 0 ≤ s := (norm_nonneg a).trans ha
  have hs' : s < averageLogRadius (Fintype.card ι) L := by linarith
  have h1 := (averageLog_bounds L (ha.trans_lt hs') c).2.1
  have hφ : ‖(-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c :
      Matrix n n ℂ)‖ ≤ 1 / 4 := by
    refine (averageLog_norm_le_and_norm_sub_fderiv_le L c ha hs').1.trans ?_
    rw [div_le_iff₀ hr]
    linarith
  have hsa := Unitary.neg_I_smul_seriesLog_eq_argSelfAdjoint
    (u := ⟨_, hu⟩) h1 hφ
  have hexp : (complexBlockAverage L N (expField a) c : Matrix n n ℂ) = exp (Complex.I •
      ((-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c :
        Matrix n n ℂ))) := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, exp_seriesLog h1]
  refine ⟨?_, hexp, ?_⟩
  · change IsSelfAdjoint ((-Complex.I) • seriesLog ℂ
      (((⟨_, hu⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)))
    rw [hsa]
    exact (Unitary.argSelfAdjoint _).2
  · refine Units.inv_eq_of_mul_eq_one_right ?_
    generalize hφ' : (-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c :
      Matrix n n ℂ) = φ at hexp ⊢
    rw [hexp, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]

/-- **The linear terms around `p'`** (YM3 L6183–6222, with (I-10-100)): the signed combination of
the derivatives `Φ_𝗆'(0) a` at the four bonds of `p'` is
`L^{-d} ∑_{x ∈ B(y₁)} ∑_{p ∈ S_x} a(∂p)`. -/
theorem fderiv_averageLog_plaquette_eq_sum_curl (p' : LatticePlaquette (ι → ZMod N) ι)
    (a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :
    fderiv ℂ (fun b : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ (-Complex.I) •
        seriesLog ℂ (complexBlockAverage L N (expField b) ⟨p'.site, p'.dir1⟩ : Matrix n n ℂ)) 0 a +
      fderiv ℂ (fun b : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ (-Complex.I) •
        seriesLog ℂ (complexBlockAverage L N (expField b)
          ⟨p'.site + Pi.single p'.dir1 1, p'.dir2⟩ : Matrix n n ℂ)) 0 a -
      fderiv ℂ (fun b : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ (-Complex.I) •
        seriesLog ℂ (complexBlockAverage L N (expField b)
          ⟨p'.site + Pi.single p'.dir2 1, p'.dir1⟩ : Matrix n n ℂ)) 0 a -
      fderiv ℂ (fun b : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ (-Complex.I) •
        seriesLog ℂ (complexBlockAverage L N (expField b) ⟨p'.site, p'.dir2⟩ : Matrix n n ℂ)) 0 a =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        ∑ i ∈ range L, ∑ j ∈ range L, curl (Pi.single · 1) a
          (squarePlaquette L p' (torusBlockCenter L N p'.site +
            ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j) := by
  simp only [fderiv_averageLog_zero_apply]
  rw [← smul_add, ← smul_sub, ← smul_sub]
  congr 1
  exact sum_linearTerms_plaquette_eq_sum_curl L p' a fun z m ↦
    (#(contourFamily m) : ℂ)⁻¹ • ∑ Γ ∈ contourFamily m, Abelian.pathSum (Pi.single · 1) a z Γ

/-- **The coarse product error and the square identity** (YM3 L6160–6222): if
`𝓜(e^{ia})` is unitary at the four bonds of `p'`, `sup |a| ≤ s` and `4 s ≤ r_*`,
`|∂𝓜(e^{ia})(p') - 1| ≤ |L^{-d} ∑_{x ∈ B(y₁)} ∑_{p ∈ S_x} a(∂p)| + 40 (s/r_*)²`. -/
theorem norm_plaquetteHolonomy_complexBlockAverage_sub_one_le_curl
    (p' : LatticePlaquette (ι → ZMod N) ι)
    {a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} {s : ℝ} (ha : ‖a‖ ≤ s)
    (hs : 4 * s ≤ averageLogRadius (Fintype.card ι) L)
    (hu : ∀ c ∈ p'.links (Pi.single · 1),
      (complexBlockAverage L N (expField a) c : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (complexBlockAverage L N (expField a)) p' :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        ∑ i ∈ range L, ∑ j ∈ range L, curl (Pi.single · 1) a
          (squarePlaquette L p' (torusBlockCenter L N p'.site +
            ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j)‖ +
        40 * (s / averageLogRadius (Fintype.card ι) L) ^ 2 := by
  have hr := averageLogRadius_pos (Fintype.card ι) L
  have hs0 : 0 ≤ s := (norm_nonneg a).trans ha
  have hs' : s < averageLogRadius (Fintype.card ι) L := by linarith
  have ht : 4 * (s / averageLogRadius (Fintype.card ι) L) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hr]
    exact hs
  have hu₁ := hu _ (LatticePlaquette.mem_links.2 (Or.inl rfl))
  have hu₂ := hu _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inl rfl)))
  have hu₃ := hu _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl rfl))))
  have hu₄ := hu _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨sa₁, e₁, -⟩ := isSelfAdjoint_averageLog_and_coe_eq_exp L _ ha hs hu₁
  obtain ⟨sa₂, e₂, -⟩ := isSelfAdjoint_averageLog_and_coe_eq_exp L _ ha hs hu₂
  obtain ⟨sa₃, -, i₃⟩ := isSelfAdjoint_averageLog_and_coe_eq_exp L _ ha hs hu₃
  obtain ⟨sa₄, -, i₄⟩ := isSelfAdjoint_averageLog_and_coe_eq_exp L _ ha hs hu₄
  obtain ⟨b₁, d₁⟩ := averageLog_norm_le_and_norm_sub_fderiv_le L
    (⟨p'.site, p'.dir1⟩ : LatticeLink (ι → ZMod N) ι) ha hs'
  obtain ⟨b₂, d₂⟩ := averageLog_norm_le_and_norm_sub_fderiv_le L
    (⟨p'.site + Pi.single p'.dir1 1, p'.dir2⟩ : LatticeLink (ι → ZMod N) ι) ha hs'
  obtain ⟨b₃, d₃⟩ := averageLog_norm_le_and_norm_sub_fderiv_le L
    (⟨p'.site + Pi.single p'.dir2 1, p'.dir1⟩ : LatticeLink (ι → ZMod N) ι) ha hs'
  obtain ⟨b₄, d₄⟩ := averageLog_norm_le_and_norm_sub_fderiv_le L
    (⟨p'.site, p'.dir2⟩ : LatticeLink (ι → ZMod N) ι) ha hs'
  have hP : ((plaquetteHolonomy (Pi.single · 1) (complexBlockAverage L N (expField a)) p' :
      (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      (complexBlockAverage L N (expField a) ⟨p'.site, p'.dir1⟩ : Matrix n n ℂ) *
        (complexBlockAverage L N (expField a) ⟨p'.site + Pi.single p'.dir1 1, p'.dir2⟩ :
          Matrix n n ℂ) *
        ((complexBlockAverage L N (expField a) ⟨p'.site + Pi.single p'.dir2 1, p'.dir1⟩)⁻¹ :
          (Matrix n n ℂ)ˣ) *
        ((complexBlockAverage L N (expField a) ⟨p'.site, p'.dir2⟩)⁻¹ : (Matrix n n ℂ)ˣ) := by
    simp only [plaquetteHolonomy, squareHolonomy, Units.val_mul]
  rw [hP, e₁, e₂, i₃, i₄, ← fderiv_averageLog_plaquette_eq_sum_curl L p' a]
  exact norm_exp_plaquette_sub_one_le_of_approx sa₁ sa₂ sa₃ sa₄ b₁ b₂ b₃ b₄ ht d₁ d₂ d₃ d₄

omit [Fintype ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- **The fine plaquette estimate** (YM3 L6224–6241): for a self-adjoint bond function `a` with
`|a| ≤ s ≤ 1/16` on the four bonds of `p`, `|a(∂p)| ≤ |∂e^{ia}(p) - 1| + 35 s²`. -/
theorem norm_curl_le_norm_plaquetteHolonomy_expField_sub_one_add
    {a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} (hsa : ∀ l, IsSelfAdjoint (a l))
    {s : ℝ} (ha : ∀ l, ‖a l‖ ≤ s) (hs : s ≤ 1 / 16) (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    ‖curl (Pi.single · 1) a p‖ ≤
      ‖((plaquetteHolonomy (Pi.single · 1) (expField a) p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) -
        1‖ + 35 * s ^ 2 := by
  rw [curl_apply]
  have h := norm_signedSum_le_norm_exp_plaquette_sub_one_add_of_le (hsa _) (hsa _) (hsa _)
    (hsa _) (ha ⟨p.site, p.dir1⟩) (ha ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
    (ha ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (ha ⟨p.site, p.dir2⟩) hs
  convert h using 4
  simp only [plaquetteHolonomy, squareHolonomy, Units.val_mul, coe_expField, coe_expField_inv]

/-- **The one-step curvature estimate at the complex branch** (YM3 L6243–6253): for a
self-adjoint bond function `a` with `sup |a| ≤ s`, `4 s ≤ r_*`, and `𝓜(e^{ia})` unitary at the
four bonds of `p'`,
`|∂𝓜(e^{ia})(p') - 1| ≤ ∑_p 𝖶(p', p) |∂e^{ia}(p) - 1| + (35 L² + 40 r_*⁻²) s²`. -/
theorem norm_plaquetteHolonomy_complexBlockAverage_sub_one_le
    (p' : LatticePlaquette (ι → ZMod N) ι)
    {a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} (hsa : ∀ l, IsSelfAdjoint (a l))
    {s : ℝ} (ha : ‖a‖ ≤ s) (hs : 4 * s ≤ averageLogRadius (Fintype.card ι) L)
    (hu : ∀ c ∈ p'.links (Pi.single · 1),
      (complexBlockAverage L N (expField a) c : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (complexBlockAverage L N (expField a)) p' :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      ∑ p, squareKernel L p' p *
          ‖((plaquetteHolonomy (Pi.single · 1) (expField a) p : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) - 1‖ +
        (35 * (L : ℝ) ^ 2 + 40 * (averageLogRadius (Fintype.card ι) L)⁻¹ ^ 2) * s ^ 2 := by
  have hr := averageLogRadius_pos (Fintype.card ι) L
  have hr16 := averageLogRadius_le (Fintype.card ι) L
  have hs0 : 0 ≤ s := (norm_nonneg a).trans ha
  have hal : ∀ l, ‖a l‖ ≤ s := fun l ↦ (norm_le_pi_norm a l).trans ha
  have hs16 : s ≤ 1 / 16 := by linarith
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have h1 := norm_plaquetteHolonomy_complexBlockAverage_sub_one_le_curl L p' ha hs hu
  set f : LatticePlaquette (ι → ZMod (L * N)) ι → ℝ := fun p ↦
    ‖((plaquetteHolonomy (Pi.single · 1) (expField a) p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖
    with hf
  have hk := sum_squareKernel_mul L p' f
  have h2 : ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∑ i ∈ range L, ∑ j ∈ range L, curl (Pi.single · 1) a
        (squarePlaquette L p' (torusBlockCenter L N p'.site +
          ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j)‖ ≤
      ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        ∑ i ∈ range L, ∑ j ∈ range L, (f (squarePlaquette L p' (torusBlockCenter L N p'.site +
          ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j) + 35 * s ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLd.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hLd.le)
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    exact norm_curl_le_norm_plaquetteHolonomy_expField_sub_one_add L hsa hal hs16 _
  have h3 : ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∑ i ∈ range L, ∑ j ∈ range L, (f (squarePlaquette L p' (torusBlockCenter L N p'.site +
        ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j) + 35 * s ^ 2) =
      ∑ p, squareKernel L p' p * f p + 35 * (L : ℝ) ^ 2 * s ^ 2 := by
    rw [hk]
    simp only [sum_add_distrib, sum_const, card_range, card_blockOffsets, nsmul_eq_mul,
      Nat.cast_pow, mul_add]
    congr 1
    field_simp
  have h4 : 40 * (s / averageLogRadius (Fintype.card ι) L) ^ 2 =
      40 * (averageLogRadius (Fintype.card ι) L)⁻¹ ^ 2 * s ^ 2 := by
    rw [div_eq_mul_inv, mul_pow]
    ring
  linarith

end LatticeGauge.LargeField
