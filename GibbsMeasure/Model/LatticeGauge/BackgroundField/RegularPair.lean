/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryUniform
public import GibbsMeasure.Mathlib.Analysis.Analytic.TaylorRemainder

/-!
# The background pair and the regularity class

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, CMP 109 (1987),
§3: the analyticity (3.36) of the pair `(𝐔(b), 𝐉(𝐔(b)))` in the data `b`, its membership in the
regularity class (Lemma 4) without the tower condition (iv), and the remainder bound (3.54).

**The holomorphic current.** `currentC` continues the current (1.8) (`current`) to
`G^c`-valued configurations, with `(W - W⁻¹) / 2i` (`unitsImPart`) in place of `Im W`. It is the
current on unitary configurations (`currentC_toUnits`), covariant under `G^c`-valued gauge
transformations (`currentC_gaugeTransform`, `pairGaugeTransform_currentC`), at most
`|ξ|⁻³ 2 d ‖π‖ (e^{4 r} - 1)` on `exp (i Z)` with `‖Z‖ ≤ r` (`norm_currentC_expField_le`), and
analytic in `Z` (`analyticAt_currentC_expField`).

**(3.36).** In the coordinates `pairCoord` (`𝐔(l) ∈ A`), the pair
`expPair Z = (exp (i Z), 𝐉(exp (i Z)))` is analytic in `Z` (`analyticAt_expPair`), hence along
every analytic family of fields (`analyticOnNhd_expPair_comp`).

**Lemma 4 without (iv)** (`expField_mem_regularSet`). For `𝔤^c`-valued `Z` with
`‖Z(l)‖ ≤ r < ρ₀`, `ρ₀ = min (1/4, α₀ ξ² / 8, α₁ ξ, α₁ ξ² / 2, γ₀ ξ³ / (16 d ‖π‖ + 1))`
(`regularPairRadius`), and `π` with values in `𝔤^c`, the pair `(exp (i Z), 𝐉)` is in the
regularity set (i)–(iii), with the representative `U = 1`, `A′ = ξ⁻¹ Z`. On a ball of data with
`‖Z(b)‖ ≤ C ‖b‖`: `expField_mem_regularSet_of_mem_ball`, for `‖b‖ < min ε (ρ₀ / (C + 1))`.
For the volume-uniform background fields `Z(b) = E Y(b)`, with `ε`, `C` independent of the
volume: `exists_uniform_backgroundPair` (`U(n)`, `𝔤^c = A`) and
`exists_uniform_specialUnitaryBackgroundPair` (`SU(n)`, `𝔤^c = 𝔰𝔩(n)`, `π` the traceless part,
traceless data).

**(3.54)** (`norm_sub_taylor_expPair_le`, `norm_sub_taylor_le_of_regularSet`). For a term `E`
analytic at, and bounded by `M = E₀ e^{-κ d(X)}` on, the coordinates of the regularity set (the
inductive assumption (1.18), a hypothesis on `E`), the Taylor remainder of order `n` of
`b ↦ E (exp (i Z(b)), 𝐉)` at `0` is at most `M q^n / (1 - q)`, `q = ‖b‖ / ρ`, for
`‖b‖ < ρ < min ε (ρ₀ / (C + 1))` (`norm_sub_sum_iteratedFDeriv_le_of_ball`); `n = 5` is (3.54).

**Scales.** The smallness proved is in the supremum norm of `Z`: of order `ξ²` for (i), (ii) and
the plaquettes in (iii) (`|∂ exp (i Z) - 1| ≤ 8 ‖Z‖`, `|∇^ξ (ξ⁻¹ Z)| ≤ 2 ξ⁻² ‖Z‖`), and of
order `ξ³` for the current (`|𝐉| ≤ 16 d ‖π‖ ξ⁻³ ‖Z‖`). Bałaban's class contains backgrounds with
`‖Z‖` of order `ξ` (fields `ξ⁻¹ Z` of order one, smooth at scale `ξ`), whose plaquettes and
current are small through the curvature of `Z` and its covariant derivatives. The plaquette part
is the estimate (1.141) of CMP 99 (1985), 75 at `U₀ = 1`,
`‖U(∂p) - 1‖ ≤ ‖Z₁ + Z₂ - Z₃ - Z₄‖ + (e^{s} - 1 - s)`
(`norm_plaquetteHolonomy_expField_sub_one_le_curl`): plaquettes of the order of the curl plus
`‖Z‖²`. What is owed is the input, the regularity of the background field at scale `ξ` (curl of
order `ξ²`, and the second-order bound for the current; CMP 102, CMP 102b §F, not on disk). The
representative is `U = 1`: the split `exp (i Z(b)) = exp (i ξ A′) U(Re b)` with `U(Re b)`
unitary, under which `α₁` would control `Im b` only, needs the background field of Hermitian data
to be Hermitian on the volume-uniform ball; that is proved only near `0`, in
neighbourhoods depending on the volume (`IsBackgroundFieldChart.eventually_axialStar`), and the
split is not done.

**Not in this file.** The tower condition (iv) on the domains `Ω_n`, and the inclusion of the
small-field set in the regularity set (CMP 102b §F).
-/

@[expose] public section

open Complex Filter Topology NormedSpace Metric ComplexStarModule

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The holomorphic current -/

section Current

variable {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **The holomorphic imaginary part** `(W - W⁻¹) / 2i` of a unit. On a unitary it is the
imaginary part `(W - W⋆) / 2i` (`unitsImPart_toUnits`). -/
noncomputable def unitsImPart (W : Aˣ) : A :=
  (2 * I)⁻¹ • ((W : A) - ((W⁻¹ : Aˣ) : A))

theorem unitsImPart_toUnits (u : unitary A) :
    unitsImPart (Unitary.toUnits u) = (ℑ (u : A) : A) := by
  have h : (2 * I)⁻¹ = -I * ((2⁻¹ : ℝ) : ℂ) := by
    rw [mul_inv, Complex.inv_I]
    push_cast
    ring
  rw [unitsImPart, imaginaryPart_apply_coe, ← map_inv, Unitary.val_toUnits_apply,
    Unitary.val_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star, h, mul_smul,
    Complex.coe_smul]

theorem unitsImPart_conj (g W : Aˣ) :
    unitsImPart (g * W * g⁻¹) = (g : A) * unitsImPart W * ((g⁻¹ : Aˣ) : A) := by
  simp only [unitsImPart, mul_inv_rev, inv_inv, Units.val_mul, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul, mul_assoc]

theorem norm_unitsImPart_le (W : Aˣ) :
    ‖unitsImPart W‖ ≤ (‖(W : A) - 1‖ + ‖((W⁻¹ : Aˣ) : A) - 1‖) / 2 := by
  have h : (W : A) - ((W⁻¹ : Aˣ) : A) = ((W : A) - 1) - (((W⁻¹ : Aˣ) : A) - 1) := by abel
  rw [unitsImPart, h, norm_smul, norm_inv, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_two, inv_mul_eq_div]
  gcongr
  exact norm_sub_le _ _

variable [Fintype ι]

/-- **The holomorphic current** (T. Bałaban, CMP 109 (1987), (1.8), continued to `G^c`): for a
configuration `𝐔 : link → Aˣ`, at the link `⟨x, μ⟩`, `ξ⁻³ ∑_{ν, ±} π ((W - W⁻¹) / 2i)`, `W = W^±_ν`
the holonomies of the plaquettes through the link read from `x` along it first (`stapleWord`), as
in `current`. It is the current on unitary configurations (`currentC_toUnits`), gauge covariant
under `G^c` (`currentC_gaugeTransform`) and analytic in `Z` on `exp (i Z)`
(`analyticAt_currentC_expField`). -/
noncomputable def currentC (proj : A →L[ℂ] A) (ξ : ℝ) (V : LatticeLink X ι → Aˣ)
    (l : LatticeLink X ι) : A :=
  (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool,
    proj (unitsImPart (pathHolonomy e V l.site (stapleWord l.dir ν b)))

variable {e} (proj : A →L[ℂ] A) (ξ : ℝ)

/-- **On unitary configurations the holomorphic current is the current.** -/
theorem currentC_toUnits (U : LatticeLink X ι → unitary A) :
    currentC e proj ξ (Unitary.toUnits ∘ U) = current e proj ξ U := by
  funext l
  simp only [currentC, current, ← map_pathHolonomy (φ := Unitary.toUnits), unitsImPart_toUnits]

/-- **Gauge covariance of the holomorphic current** under `G^c`: for a projection `proj`
commuting with conjugation by units, `𝐉(𝐔^u) = u 𝐉(𝐔) u⁻¹` at the start of every link. -/
theorem currentC_gaugeTransform
    (hproj : ∀ (g : Aˣ) (a : A), proj ((g : A) * a * ((g⁻¹ : Aˣ) : A)) =
      g * proj a * ((g⁻¹ : Aˣ) : A))
    (u : X → Aˣ) (V : LatticeLink X ι → Aˣ) (l : LatticeLink X ι) :
    currentC e proj ξ (gaugeTransform LatticeLink.site (LatticeLink.target e) u V) l =
      (u l.site : A) * currentC e proj ξ V l * ((u l.site)⁻¹ : Aˣ) := by
  simp only [currentC, pathHolonomy_gaugeTransform, pathEnd_stapleWord, unitsImPart_conj, hproj,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **The graph of the holomorphic current is gauge invariant**: the action (1.10) on pairs maps
`(𝐔, 𝐉(𝐔))` to `(𝐔^u, 𝐉(𝐔^u))`. -/
theorem pairGaugeTransform_currentC
    (hproj : ∀ (g : Aˣ) (a : A), proj ((g : A) * a * ((g⁻¹ : Aˣ) : A)) =
      g * proj a * ((g⁻¹ : Aˣ) : A))
    (u : X → Aˣ) (V : LatticeLink X ι → Aˣ) :
    pairGaugeTransform e u (V, currentC e proj ξ V) =
      (gaugeTransform LatticeLink.site (LatticeLink.target e) u V,
        currentC e proj ξ (gaugeTransform LatticeLink.site (LatticeLink.target e) u V)) :=
  Prod.ext rfl (funext fun l ↦ (currentC_gaugeTransform proj ξ hproj u V l).symm)

/-- **The holomorphic current of `exp (i Z)` is small**: if `‖Z(l)‖ ≤ r` on every link,
`‖𝐉(l)‖ ≤ |ξ|⁻³ 2 d ‖π‖ (e^{4 r} - 1)`, `d = #ι`. -/
theorem norm_currentC_expField_le {Z : LatticeLink X ι → A} {r : ℝ} (hr : ∀ l, ‖Z l‖ ≤ r)
    (l : LatticeLink X ι) :
    ‖currentC e proj ξ (expField Z) l‖ ≤
      (|ξ| ^ 3)⁻¹ * (Fintype.card ι * (2 * (‖proj‖ * (Real.exp (4 * r) - 1)))) := by
  have hW (ν : ι) (b : Bool) : ‖proj (unitsImPart
      (pathHolonomy e (expField Z) l.site (stapleWord l.dir ν b)))‖ ≤
        ‖proj‖ * (Real.exp (4 * r) - 1) := by
    refine (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_unitsImPart_le _).trans ?_
    have h₁ := norm_pathHolonomy_expField_sub_one_le e Z l.site (stapleWord l.dir ν b) hr
    have h₂ := norm_pathHolonomy_expField_sub_one_le e Z
      (pathEnd e l.site (stapleWord l.dir ν b)) (FreeGroup.invRev (stapleWord l.dir ν b)) hr
    rw [pathHolonomy_invRev, FreeGroup.invRev_length] at h₂
    have h4 : ((stapleWord l.dir ν b).length : ℝ) = 4 := by simp [stapleWord]
    rw [h4] at h₁ h₂
    linarith
  rw [currentC, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ν, ‖∑ b : Bool, proj (unitsImPart
        (pathHolonomy e (expField Z) l.site (stapleWord l.dir ν b)))‖
      ≤ ∑ _ν : ι, 2 * (‖proj‖ * (Real.exp (4 * r) - 1)) := by
        refine Finset.sum_le_sum fun ν _ ↦ (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun b _ ↦ hW ν b).trans ?_
        simp
    _ = _ := by simp

end Current

/-! ### Coordinates and analyticity of the pair: (3.36) -/

section Analytic

variable {X : Type*}

/-- The coordinates of a pair `(𝐔, 𝐉)`: the configuration `𝐔 : link → Aˣ` read in `A`, the open
set of units of which carries the analytic structure of `G^c`. -/
def pairCoord (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :
    (LatticeLink X ι → A) × (LatticeLink X ι → A) :=
  (fun l ↦ (P.1 l : A), P.2)

theorem pairCoord_injective : Function.Injective (pairCoord (X := X) (ι := ι) (A := A)) := by
  intro P P' h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (funext fun l ↦ Units.ext (congrFun h₁ l)) h₂

variable [AddCommGroup X] [Fintype ι] (e : ι → X) (proj : A →L[ℂ] A) (ξ : ℝ)

/-- **The pair `(𝐔, 𝐉(𝐔))` of the configuration `𝐔 = exp (i Z)`** and its holomorphic current,
in coordinates (`pairCoord`). -/
noncomputable def expPair (Z : LatticeLink X ι → A) :
    (LatticeLink X ι → A) × (LatticeLink X ι → A) :=
  (fun l ↦ (expField Z l : A), currentC e proj ξ (expField Z))

theorem pairCoord_expField (Z : LatticeLink X ι → A) :
    pairCoord (expField Z, currentC e proj ξ (expField Z)) = expPair e proj ξ Z :=
  rfl

variable [Fintype X]

theorem analyticAt_coe_pathHolonomy_expField_inv (x : X) (w : List (ι × Bool))
    (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun Z ↦ (((pathHolonomy e (expField Z) x w)⁻¹ : Aˣ) : A)) Z₀ := by
  simp only [← pathHolonomy_invRev]
  exact analyticAt_pathHolonomy_expField e _ _ Z₀

/-- **The holomorphic current of `exp (i Z)` is analytic in `Z`.** -/
theorem analyticAt_currentC_expField (l : LatticeLink X ι) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun Z ↦ currentC e proj ξ (expField Z) l) Z₀ := by
  simp only [currentC, unitsImPart]
  refine AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun ν _ ↦
    Finset.analyticAt_fun_sum _ fun b _ ↦ (proj.analyticAt _).comp ?_)
  exact AnalyticAt.fun_const_smul ((analyticAt_pathHolonomy_expField e _ _ Z₀).sub
    (analyticAt_coe_pathHolonomy_expField_inv e _ _ Z₀))

theorem analyticAt_expPair (Z₀ : LatticeLink X ι → A) : AnalyticAt ℂ (expPair e proj ξ) Z₀ := by
  refine AnalyticAt.prod (AnalyticAt.pi fun l ↦ ?_)
    (AnalyticAt.pi fun l ↦ analyticAt_currentC_expField e proj ξ l Z₀)
  simp only [coe_expField]
  exact AnalyticAt.comp (f := fun Z : LatticeLink X ι → A ↦ I • Z l) (exp_analytic (𝕂 := ℂ) _)
    ((I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink X ι ↦ A) l).analyticAt Z₀)

/-- **(3.36): the pair is analytic in the data** (T. Bałaban, CMP 109 (1987), (3.36)): for a
family of fields `Z(b)` analytic on `s`, the pair `(exp (i Z(b)), 𝐉(exp (i Z(b))))` is analytic
on `s` in coordinates. -/
theorem analyticOnNhd_expPair_comp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z : B → LatticeLink X ι → A} {s : Set B} (hZ : AnalyticOnNhd ℂ Z s) :
    AnalyticOnNhd ℂ (fun b ↦ expPair e proj ξ (Z b)) s :=
  fun b hb ↦ (analyticAt_expPair e proj ξ (Z b)).comp (hZ b hb)

end Analytic

/-! ### Membership in the regularity class: Lemma 4 without (iv) -/

section Membership

variable {X : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] (e : ι → X)

omit [Fintype ι] in
/-- **Transports of `exp (i Z)` around a plaquette**: within `8 r` of `1` if `‖Z(l)‖ ≤ r ≤ 1/4`
on every link. -/
theorem norm_plaquetteHolonomy_expField_sub_one_le {Z : LatticeLink X ι → A} {r : ℝ}
    (hr : ∀ l, ‖Z l‖ ≤ r) (hr0 : 0 ≤ r) (hr₄ : r ≤ 1 / 4) (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e (expField Z) p : Aˣ) : A) - 1‖ ≤ 8 * r := by
  have h := norm_pathHolonomy_expField_sub_one_le e Z p.site (plaquetteWord p) hr
  have h4 : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
  rw [h4, ← plaquetteHolonomy_eq_pathHolonomy] at h
  linarith [Real.exp_sub_one_le_two_mul (x := 4 * r) (by positivity) (by linarith)]

omit [Fintype ι] in
/-- **Transports of `exp (i Z)` around a plaquette to first order** (T. Bałaban, CMP 99 (1985),
75, (1.141) at `U₀ = 1`): `‖U(∂p) - 1‖ ≤ ‖Z₁ + Z₂ - Z₃ - Z₄‖ + (e^{s} - 1 - s)`, `Zᵢ` the field on
the four links of `p` (in the order of the plaquette) and `s = ∑ ‖Zᵢ‖`. A field that is smooth
at the scale of the lattice has plaquettes of the order of its curl plus the square of its size,
not of its size. -/
theorem norm_plaquetteHolonomy_expField_sub_one_le_curl (Z : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e (expField Z) p : Aˣ) : A) - 1‖ ≤
      ‖Z ⟨p.site, p.dir1⟩ + Z ⟨p.site + e p.dir1, p.dir2⟩ - Z ⟨p.site + e p.dir2, p.dir1⟩ -
          Z ⟨p.site, p.dir2⟩‖ +
        (Real.exp (‖Z ⟨p.site, p.dir1⟩‖ + ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ +
          ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖Z ⟨p.site, p.dir2⟩‖) - 1 -
          (‖Z ⟨p.site, p.dir1⟩‖ + ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ +
            ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖Z ⟨p.site, p.dir2⟩‖)) := by
  set l := [I • Z ⟨p.site, p.dir1⟩, I • Z ⟨p.site + e p.dir1, p.dir2⟩,
    -(I • Z ⟨p.site + e p.dir2, p.dir1⟩), -(I • Z ⟨p.site, p.dir2⟩)] with hl
  have hprod : ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) = (l.map NormedSpace.exp).prod := by
    simp only [plaquetteHolonomy, squareHolonomy, expField, Units.val_mul, coe_expUnit,
      coe_expUnit_inv, hl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mul_assoc]
  have hsum : l.sum = I • (Z ⟨p.site, p.dir1⟩ + Z ⟨p.site + e p.dir1, p.dir2⟩ -
      Z ⟨p.site + e p.dir2, p.dir1⟩ - Z ⟨p.site, p.dir2⟩) := by
    simp only [hl, List.sum_cons, List.sum_nil, add_zero, smul_add, smul_sub]
    abel
  have hnorm : (l.map (‖·‖)).sum = ‖Z ⟨p.site, p.dir1⟩‖ + ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ +
      ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖Z ⟨p.site, p.dir2⟩‖ := by
    simp only [hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_neg,
      norm_smul, Complex.norm_I, one_mul]
    ring
  have h := NormedSpace.norm_prod_exp_sub_one_sub_sum_le l
  rw [hnorm, ← hprod] at h
  calc ‖((plaquetteHolonomy e (expField Z) p : Aˣ) : A) - 1‖
      = ‖l.sum + (((plaquetteHolonomy e (expField Z) p : Aˣ) : A) - 1 - l.sum)‖ := by
        congr 1
        abel
    _ ≤ ‖l.sum‖ + ‖((plaquetteHolonomy e (expField Z) p : Aˣ) : A) - 1 - l.sum‖ := norm_add_le _ _
    _ ≤ _ := by
        refine add_le_add (le_of_eq ?_) h
        rw [hsum, norm_smul, Complex.norm_I, one_mul]

/-- **The radius of Lemma 4 in the supremum norm**: `min (1/4, α₀ ξ² / 8, α₁ ξ, α₁ ξ² / 2,
γ₀ ξ³ / (16 d ‖π‖ + 1))`, `d` the number of directions and `‖π‖` the norm of the projection. -/
noncomputable def regularPairRadius (d : ℕ) (normProj ξ α₀ α₁ γ₀ : ℝ) : ℝ :=
  min (1 / 4) (min (α₀ * ξ ^ 2 / 8) (min (α₁ * ξ) (min (α₁ * ξ ^ 2 / 2)
    (γ₀ * ξ ^ 3 / (16 * d * normProj + 1)))))

theorem regularPairRadius_pos {d : ℕ} {normProj ξ α₀ α₁ γ₀ : ℝ} (hn : 0 ≤ normProj)
    (hξ : 0 < ξ) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hγ₀ : 0 < γ₀) :
    0 < regularPairRadius d normProj ξ α₀ α₁ γ₀ := by
  unfold regularPairRadius
  have : (0 : ℝ) < 16 * d * normProj + 1 := by positivity
  refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))

variable (proj : A →L[ℂ] A)

/-- **CMP 109, Lemma 4, membership without (iv), in the supremum norm.** A configuration
`𝐔 = exp (i Z)` with `Z` `𝔤^c`-valued and `‖Z(l)‖ ≤ r` on every link, `r` below the radius
`regularPairRadius` (of order `ξ²` for (i)–(ii) and the plaquettes in (iii), and `ξ³` for the
current in (iii)), gives a pair `(𝐔, 𝐉(𝐔))` in the regularity set of conditions (i)–(iii), with
the representative `U = 1`, `A′ = ξ⁻¹ Z`. -/
theorem expField_mem_regularSet {G : Subgroup (unitary A)} {Gc : Subgroup Aˣ}
    {𝔤c : Submodule ℂ A} {Ξ : Set X} {ξ α₀ α₁ γ₀ b r : ℝ} {side : ℕ}
    {Z : LatticeLink X ι → A} (hr : ∀ l, ‖Z l‖ ≤ r) (hr0 : 0 ≤ r) (hZ : ∀ l, Z l ∈ 𝔤c)
    (hproj : ∀ a, proj a ∈ 𝔤c) (hξ : 0 < ξ) (hb : 0 < b)
    (hrad : r < regularPairRadius (Fintype.card ι) ‖proj‖ ξ α₀ α₁ γ₀) :
    (expField Z, currentC e proj ξ (expField Z)) ∈ regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b := by
  unfold regularPairRadius at hrad
  have hr₄ : r ≤ 1 / 4 := (hrad.trans_le (min_le_left _ _)).le
  have h₀ : 8 * r < α₀ * ξ ^ 2 := by
    have := hrad.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h₁ : r < α₁ * ξ :=
    hrad.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₁' : 2 * r < α₁ * ξ ^ 2 := by
    have := hrad.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have hγ : (16 * Fintype.card ι * ‖proj‖ + 1) * r < γ₀ * ξ ^ 3 := by
    have := hrad.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ.ne'
  set A' : LatticeLink X ι → A := fun l ↦ (ξ : ℂ)⁻¹ • Z l with hA'
  have hA'n (l : LatticeLink X ι) : ‖A' l‖ ≤ ξ⁻¹ * r := by
    rw [hA', norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ]
    gcongr
    exact hr l
  refine mem_regularSet_of_isRegularRepresentative ⟨1, A', fun _ ↦ G.one_mem,
    fun l _ ↦ ⟨𝔤c.smul_mem _ (hZ l), ?_⟩, ⟨plaquettesNearOne_one e (by nlinarith),
      hasCubeGauge_one e hb⟩, ⟨fun l _ ↦ ?_, fun l ν _ ↦ ?_⟩, fun p _ ↦ ?_, fun l _ ↦ ⟨?_, ?_⟩⟩
  · ext
    simp only [twistedField, Pi.one_apply, map_one, mul_one, expField, A']
    rw [smul_comm I, smul_smul, mul_inv_cancel₀ hξ', one_smul]
  · refine (hA'n l).trans_lt ?_
    rw [inv_mul_lt_iff₀ hξ, mul_comm]
    exact h₁
  · rw [covariantGrad_one, latticeGrad, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hξ,
      hA', ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ,
      ← mul_assoc, ← mul_inv, ← sq]
    have hd : ‖Z ⟨l.site + e ν, l.dir⟩ - Z l‖ ≤ 2 * r :=
      (norm_sub_le _ _).trans (by linarith [hr ⟨l.site + e ν, l.dir⟩, hr l])
    calc (ξ ^ 2)⁻¹ * ‖Z ⟨l.site + e ν, l.dir⟩ - Z l‖ ≤ (ξ ^ 2)⁻¹ * (2 * r) := by gcongr
      _ < α₁ := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        linarith [mul_comm α₁ (ξ ^ 2)]
  · exact (norm_plaquetteHolonomy_expField_sub_one_le e hr hr0 hr₄ p).trans_lt h₀
  · simp only [currentC]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun ν _ ↦
      Submodule.sum_mem _ fun b _ ↦ hproj _)
  · refine (norm_currentC_expField_le proj ξ hr l).trans_lt ?_
    have he : Real.exp (4 * r) - 1 ≤ 8 * r := by
      linarith [Real.exp_sub_one_le_two_mul (x := 4 * r) (by positivity) (by linarith)]
    rw [abs_of_pos hξ, inv_mul_lt_iff₀ (by positivity)]
    calc (Fintype.card ι : ℝ) * (2 * (‖proj‖ * (Real.exp (4 * r) - 1)))
        ≤ (Fintype.card ι : ℝ) * (2 * (‖proj‖ * (8 * r))) := by gcongr
      _ ≤ (16 * Fintype.card ι * ‖proj‖ + 1) * r := by nlinarith
      _ < ξ ^ 3 * γ₀ := by linarith

end Membership

/-! ### The Taylor remainder along the pair: (3.54) -/

section Taylor

variable {X : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] (e : ι → X) (proj : A →L[ℂ] A)
  (ξ : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- **(3.54): the Taylor remainder of a term along the pair** (T. Bałaban, CMP 109 (1987),
(3.34)–(3.35), (3.54)): for fields `Z(b)` analytic on the ball of radius `R` and a term `E`
analytic at, and bounded by `M` on, the pairs `(exp (i Z(b)), 𝐉)` of that ball (the inductive
bound (1.18), `M = E₀ e^{-κ d(X)}`), the Taylor polynomial of order `n` of
`b ↦ E (exp (i Z(b)), 𝐉)` at `0` approximates it with error at most `M q^n / (1 - q)`,
`q = ‖b‖ / ρ`, for `‖b‖ < ρ < R`; `n = 5` is (3.54). -/
theorem norm_sub_taylor_expPair_le {Z : B → LatticeLink X ι → A} {R M ρ : ℝ}
    (hZ : AnalyticOnNhd ℂ Z (ball 0 R))
    {E : (LatticeLink X ι → A) × (LatticeLink X ι → A) → F}
    (hE : ∀ b ∈ ball (0 : B) R,
      AnalyticAt ℂ E (expPair e proj ξ (Z b)) ∧ ‖E (expPair e proj ξ (Z b))‖ ≤ M)
    (hρR : ρ < R) {b : B} (hb : ‖b‖ < ρ) (n : ℕ) :
    ‖E (expPair e proj ξ (Z b)) - ∑ k ∈ Finset.range n, (k.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ k (fun b ↦ E (expPair e proj ξ (Z b))) 0 (fun _ ↦ b)‖ ≤
      M * (‖b‖ / ρ) ^ n / (1 - ‖b‖ / ρ) :=
  norm_sub_sum_iteratedFDeriv_le_of_ball
    (fun b' hb' ↦ AnalyticAt.comp (g := E) (f := fun b ↦ expPair e proj ξ (Z b)) (hE b' hb').1
      ((analyticAt_expPair e proj ξ (Z b')).comp (hZ b' hb')))
    (fun b' hb' ↦ (hE b' hb').2) hρR hb n

end Taylor

/-! ### Families of fields on a ball -/

section Ball

theorem mul_norm_lt_of_mem_ball_min {B : Type*} [SeminormedAddCommGroup B] {ε C ρ₀ : ℝ}
    (hC : 0 ≤ C) {b : B} (hb : b ∈ ball (0 : B) (min ε (ρ₀ / (C + 1)))) :
    b ∈ ball (0 : B) ε ∧ C * ‖b‖ < ρ₀ := by
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ (by positivity)] at hb
  exact ⟨mem_ball_zero_iff.2 hb.1, by nlinarith [norm_nonneg b]⟩

variable {X : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (proj : A →L[ℂ] A) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {G : Subgroup (unitary A)} {Gc : Subgroup Aˣ} {𝔤c : Submodule ℂ A} {Ξ : Set X}
  {ξ α₀ α₁ γ₀ bc : ℝ} {side : ℕ}

omit [NormedSpace ℂ B] in
/-- **Lemma 4 without (iv), on a ball of data**: for fields `Z(b)`, `𝔤^c`-valued with
`‖Z(b)‖ ≤ C ‖b‖` on the ball of radius `ε`, the pair `(exp (i Z(b)), 𝐉)` is in the regularity set
(i)–(iii) on the ball of radius `min ε (ρ₀ / (C + 1))`, `ρ₀ = regularPairRadius`. -/
theorem expField_mem_regularSet_of_mem_ball {Z : B → LatticeLink X ι → A} {ε C : ℝ}
    (hC : 0 ≤ C) (hZ : ∀ b ∈ ball (0 : B) ε, ‖Z b‖ ≤ C * ‖b‖)
    (h𝔤 : ∀ b ∈ ball (0 : B) ε, ∀ l, Z b l ∈ 𝔤c) (hproj : ∀ a, proj a ∈ 𝔤c) (hξ : 0 < ξ)
    (hbc : 0 < bc) {b : B}
    (hb : b ∈ ball (0 : B) (min ε (regularPairRadius (Fintype.card ι) ‖proj‖ ξ α₀ α₁ γ₀ /
      (C + 1)))) :
    (expField (Z b), currentC e proj ξ (expField (Z b))) ∈
      regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side bc := by
  obtain ⟨hbε, hbr⟩ := mul_norm_lt_of_mem_ball_min hC hb
  exact expField_mem_regularSet e proj (r := C * ‖b‖)
    (fun l ↦ (norm_le_pi_norm (Z b) l).trans (hZ b hbε)) (by positivity) (h𝔤 b hbε) hproj hξ
    hbc hbr

/-- **(3.54) on the regularity class**: for fields `Z(b)` as in
`expField_mem_regularSet_of_mem_ball`, analytic on the ball of radius `ε`, and a term `E`
analytic at, and bounded by `M` on, the coordinates of the regularity set (i)–(iii) (the inductive
bound (1.18), `M = E₀ e^{-κ d(X)}`), the Taylor remainder of order `n` of
`b ↦ E (exp (i Z(b)), 𝐉)` at `0` is at most `M q^n / (1 - q)`, `q = ‖b‖ / ρ`, for
`‖b‖ < ρ < min ε (ρ₀ / (C + 1))`. -/
theorem norm_sub_taylor_le_of_regularSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {Z : B → LatticeLink X ι → A} {ε C M ρ : ℝ} (hC : 0 ≤ C)
    (hZan : AnalyticOnNhd ℂ Z (ball 0 ε)) (hZ : ∀ b ∈ ball (0 : B) ε, ‖Z b‖ ≤ C * ‖b‖)
    (h𝔤 : ∀ b ∈ ball (0 : B) ε, ∀ l, Z b l ∈ 𝔤c) (hproj : ∀ a, proj a ∈ 𝔤c) (hξ : 0 < ξ)
    (hbc : 0 < bc) {E : (LatticeLink X ι → A) × (LatticeLink X ι → A) → F}
    (hE : ∀ P ∈ regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side bc,
      AnalyticAt ℂ E (pairCoord P) ∧ ‖E (pairCoord P)‖ ≤ M)
    (hρ : ρ < min ε (regularPairRadius (Fintype.card ι) ‖proj‖ ξ α₀ α₁ γ₀ / (C + 1))) {b : B}
    (hb : ‖b‖ < ρ) (n : ℕ) :
    ‖E (expPair e proj ξ (Z b)) - ∑ k ∈ Finset.range n, (k.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ k (fun b ↦ E (expPair e proj ξ (Z b))) 0 (fun _ ↦ b)‖ ≤
      M * (‖b‖ / ρ) ^ n / (1 - ‖b‖ / ρ) :=
  norm_sub_taylor_expPair_le e proj ξ
    (hZan.mono (ball_subset_ball (min_le_left _ _)))
    (fun _ hb' ↦ hE _ (expField_mem_regularSet_of_mem_ball e proj hC hZ h𝔤 hproj hξ hbc hb'))
    hρ hb n

end Ball

/-! ### The volume-uniform background field -/

section Uniform

variable [Fintype ι] [LinearOrder ι] [FiniteDimensional ℂ A] {o : List ι}

/-- **CMP 109 (3.36) and Lemma 4 without (iv) for the volume-uniform background field**
(gauge group the unitaries of `A`, `𝔤^c = A`; `A = M_n(ℂ)`, `τ = Tr`: `U(n)`). There are
`ε > 0` and `C ≥ 0`, depending on `d`, `L`, `A` and `τ` only, such that on every torus the
background field `Ψ` of `exists_uniform_backgroundField` has, in field form `Z(b) = E Y(b)`,
`‖Z(b)‖ ≤ C ‖b‖` on the ball of radius `ε`; the pair `(exp (i Z(b)), 𝐉)` is analytic there for
every projection `π` and spacing `ξ`; and for `ξ > 0` it lies in the regularity set (i)–(iii)
for `‖b‖ < min ε (ρ₀ / (C + 1))`, `ρ₀ = regularPairRadius`, of order `ξ²` (and `ξ³` through the
current). The bound (3.54) follows by `norm_sub_taylor_le_of_regularSet`. -/
theorem exists_uniform_backgroundPair (L : ℕ) [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N],
      ∃ Ψ : (LatticeLink (ι → ZMod N) ι → A) →
          (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A),
        AnalyticOnNhd ℂ Ψ (ball 0 ε) ∧
        (∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
          IsBackgroundFieldEq A L N o τ b (Ψ b) ∧ ‖axialEmbed A L N o (Ψ b).1‖ ≤ C * ‖b‖) ∧
        (∀ (proj : A →L[ℂ] A) (ξ : ℝ), AnalyticOnNhd ℂ
          (fun b ↦ expPair (Pi.single · 1) proj ξ (axialEmbed A L N o (Ψ b).1)) (ball 0 ε)) ∧
        ∀ (proj : A →L[ℂ] A) (G : Subgroup (unitary A)) (Gc : Subgroup Aˣ)
          (Ξ : Set (ι → ZMod (L * N))) (ξ α₀ α₁ γ₀ bc : ℝ) (side : ℕ), 0 < ξ → 0 < bc →
          ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A)
            (min ε (regularPairRadius (Fintype.card ι) ‖proj‖ ξ α₀ α₁ γ₀ / (C + 1))),
            (expField (axialEmbed A L N o (Ψ b).1),
              currentC (Pi.single · 1) proj ξ (expField (axialEmbed A L N o (Ψ b).1))) ∈
              regularSet (Pi.single · 1) G Gc ⊤ Ξ ξ α₀ α₁ γ₀ side bc := by
  obtain ⟨ε, _r, C, hε, -, hC, h⟩ := exists_uniform_backgroundField L ho ho' τ hτ hfaith
  refine ⟨ε, C, hε, hC, fun N _ ↦ ?_⟩
  obtain ⟨Ψ, hΨan, hΨ⟩ := h N
  have hZ (b : LatticeLink (ι → ZMod N) ι → A) (hb : b ∈ ball 0 ε) :
      ‖axialEmbed A L N o (Ψ b).1‖ ≤ C * ‖b‖ :=
    (norm_axialEmbed_le _).trans ((norm_fst_le _).trans (hΨ b hb).2.1)
  have hZan : AnalyticOnNhd ℂ (fun b ↦ axialEmbed A L N o (Ψ b).1) (ball 0 ε) := fun b hb ↦
    AnalyticAt.comp (g := axialEmbed A L N o) (f := fun b ↦ (Ψ b).1)
      ((axialEmbed A L N o).analyticAt _)
      (analyticAt_fst.comp (hΨan b hb))
  refine ⟨Ψ, hΨan, fun b hb ↦ ⟨(hΨ b hb).1, hZ b hb⟩,
    fun proj ξ ↦ analyticOnNhd_expPair_comp _ proj ξ hZan,
    fun proj G Gc Ξ ξ α₀ α₁ γ₀ bc side hξ hbc b hb ↦ ?_⟩
  exact expField_mem_regularSet_of_mem_ball _ proj hC hZ (fun _ _ _ ↦ Submodule.mem_top)
    (fun _ ↦ Submodule.mem_top) hξ hbc hb

end Uniform
/-! ### The volume-uniform `SU(n)` background field -/

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {o : List ι}

/-- **CMP 109 (3.36) and Lemma 4 without (iv) for the volume-uniform `SU(n)` background field**
(`𝔤^c = 𝔰𝔩(n)`, the traceless matrices, and `π` the traceless part). There are `ε > 0` and
`C ≥ 0`, depending on `d`, `L` and `n` only, such that on every torus the background field `Ψ`
of `exists_uniform_specialUnitaryBackgroundField` has `‖Z(b)‖ ≤ C ‖b‖`, `Z(b) = E Y(b)`, on the
ball of radius `ε` (solving the `SU(n)` equations for traceless `b`); the pair
`(exp (i Z(b)), 𝐉)` is analytic there; and for `ξ > 0` and traceless `b` with
`‖b‖ < min ε (ρ₀ / (C + 1))`, `ρ₀ = regularPairRadius`, it lies in the regularity set
(i)–(iii) with `𝔤^c = 𝔰𝔩(n)`. -/
theorem exists_uniform_specialUnitaryBackgroundPair (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N],
      ∃ Ψ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
          (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
        AnalyticOnNhd ℂ Ψ (ball 0 ε) ∧
        (∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ε,
          ‖axialEmbed (Matrix n n ℂ) L N o (Ψ b).1‖ ≤ C * ‖b‖ ∧
          (b ∈ tracelessFields n _ → IsSpecialUnitaryBackgroundFieldEq n L N o b (Ψ b))) ∧
        (∀ ξ : ℝ, AnalyticOnNhd ℂ (fun b ↦ expPair (Pi.single · 1) (Matrix.tracelessPartCLM n) ξ
          (axialEmbed (Matrix n n ℂ) L N o (Ψ b).1)) (ball 0 ε)) ∧
        ∀ (G : Subgroup (unitary (Matrix n n ℂ))) (Gc : Subgroup (Matrix n n ℂ)ˣ)
          (Ξ : Set (ι → ZMod (L * N))) (ξ α₀ α₁ γ₀ bc : ℝ) (side : ℕ), 0 < ξ → 0 < bc →
          ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)
            (min ε (regularPairRadius (Fintype.card ι) ‖Matrix.tracelessPartCLM n‖ ξ α₀ α₁ γ₀ /
              (C + 1))), b ∈ tracelessFields n _ →
            (expField (axialEmbed (Matrix n n ℂ) L N o (Ψ b).1),
              currentC (Pi.single · 1) (Matrix.tracelessPartCLM n) ξ
                (expField (axialEmbed (Matrix n n ℂ) L N o (Ψ b).1))) ∈
              regularSet (Pi.single · 1) G Gc (LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ)) Ξ ξ
                α₀ α₁ γ₀ side bc := by
  obtain ⟨ε, _r, C, hε, -, hC, h⟩ := exists_uniform_specialUnitaryBackgroundField (n := n) L ho ho'
  refine ⟨ε, C, hε, hC, fun N _ ↦ ?_⟩
  obtain ⟨Ψ, hΨan, hΨ⟩ := h N
  have hZ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : b ∈ ball 0 ε) :
      ‖axialEmbed (Matrix n n ℂ) L N o (Ψ b).1‖ ≤ C * ‖b‖ :=
    (norm_axialEmbed_le _).trans ((norm_fst_le _).trans (hΨ b hb).1)
  have hZan : AnalyticOnNhd ℂ (fun b ↦ axialEmbed (Matrix n n ℂ) L N o (Ψ b).1) (ball 0 ε) :=
    fun b hb ↦ AnalyticAt.comp (g := axialEmbed (Matrix n n ℂ) L N o) (f := fun b ↦ (Ψ b).1)
      ((axialEmbed (Matrix n n ℂ) L N o).analyticAt _) (analyticAt_fst.comp (hΨan b hb))
  refine ⟨Ψ, hΨan, fun b hb ↦ ⟨hZ b hb, fun hb' ↦ ((hΨ b hb).2.2 hb').2.2.1⟩,
    fun ξ ↦ analyticOnNhd_expPair_comp _ _ ξ hZan,
    fun G Gc Ξ ξ α₀ α₁ γ₀ bc side hξ hbc b hb hbt ↦ ?_⟩
  obtain ⟨hbε, hbr⟩ := mul_norm_lt_of_mem_ball_min hC hb
  have htr := axialEmbed_mem_tracelessFields (L := L) (N := N) (o := o) ((hΨ b hbε).2.2 hbt).1
  exact expField_mem_regularSet _ (Matrix.tracelessPartCLM n) (r := C * ‖b‖)
    (fun l ↦ (norm_le_pi_norm _ l).trans (hZ b hbε)) (by positivity)
    (fun l ↦ LinearMap.mem_ker.2 (by simpa using htr l))
    (fun a ↦ LinearMap.mem_ker.2 (by simpa using Matrix.trace_tracelessPartCLM a)) hξ hbc hbr

end SpecialUnitary

end LatticeGauge
