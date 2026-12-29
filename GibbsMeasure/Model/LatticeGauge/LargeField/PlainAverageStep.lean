/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartComb

/-!
# The block field of a step: the display (II-41-62), parts 1–2

YM3_main.tex @5d883a6, L38770–38772: for `P = (U, A′, 𝐉) ∈ 𝒬_{k+1}(Y; a, a, a)` put
`𝐔 = e^{i η_{k+1} A′} U` and `V = 𝓜^k 𝐔`; L38919–38929: "every
`P ∈ 𝒬_{k+1}(Y; a_P°, a_P°, a_P°)` has the block field `V` used above. In fact, with `V₀ = 𝓜^k U`,
(II-41-62) `V = e^{iq} V₀, |q| ≤ C_Q L⁻¹ sup|A′|, |∂V₀ - 1| ≤ 2 L⁻² a_P°`. Apply (I-27-82) to the
tower over each endpoint double block with `a₀ = η_{k+1} A′`, for which
`L^k sup|a₀| = L⁻¹ sup|A′|`; the real curvature estimate is the tower estimate for `U`."

* `meets_castLink_of_eq`, `plaquettesNearOne_castLink_of_eq`: the clauses of the simple domain on
  the bare torus `towerSize L N K` read on the tower torus `towerSize L N (K - k + k)` through
  `castLink` (the two sides agree for `k ≤ K`);
* `det_coe_complexLevelAverage_eq_one`: the complex iterates of a special field are special on
  their domain (`#n ≤ 3`; the one-step `det_coe_complexBlockAverage_eq_one` along the tower);
* `levelBlockPhase L N K k P b`: the phase `q = (1/i) log[V V₀⁻¹]` of the display (II-41-62) at a
  bond `b` of level `k`, `V = 𝓜^k 𝐔` (`levelBlockField` of `P`) and `V₀ = 𝓜^k U`
  (`levelBlockField` of the real triple `(U, 0, 0)`);
* `levelBlockField_eq_expUnit_mul`: **(II-41-62), parts 1–2**, at the step objects: for
  `P ∈ 𝒬_{k+1}(Ξ; b₀, b₁, c₀)` (`simpleDomain`) with `b₀ ≤ a_plain`, `b₁ ≤ c_plain`
  (eq:potential-background-radius) and a bond `b` of level `k` whose endpoint double-block tower
  lies in the region (the integer box of the pair of blocks `B^k(b₋) ∪ B^k(b₊)` is read in `Ξ`),
  both block fields are defined at `b`, `V(b) = e^{iq(b)} V₀(b)` with `tr q(b) = 0`, and
  `|q(b)| ≤ C_Q L⁻¹ s` for every bound `s` of `|A′|` on the tower (the local supremum); `V₀(b)` is
  in `SU(n)`, and so is `V(b)` when `A′` is Hermitian on the tower (reality of I-27-78).

Part 3 of (II-41-62), `|∂V₀ - 1| ≤ 2 L⁻² a_P°` on the plaquettes of the box of the pair of blocks
of each coarse bond, for `V₀ = 𝓜^k U` (the local form of (I-10-102) at `n = k`, Proposition
I-10-101, L5333–5395, "the real curvature estimate is the tower estimate for `U`"), is the
hypothesis `hcurv` of `exists_gaugeTransform_stepBlockField_eq_expField` here; at `G = SU(2)` it is
PROVED in ComplexTowerCurvature (`norm_plaquetteHolonomy_stepBlockField_sub_one_le`), and the chart
hypothesis without `hΞ`, `hcurv` is `exists_gaugeTransform_stepBlockField_eq_expField_of_covered`
there.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace LatticeGauge.LargeField

/-! ### The tower torus and the bare torus -/

section Cast

variable {ι : Type*} [LinearOrder ι]

/-- A link meeting the preimage of `Ξ` under the cast between two tori of the same side is cast to
a link meeting `Ξ`. -/
theorem meets_castLink_of_eq {a b : ℕ} (h : a = b) {Ξ : Set (ι → ZMod b)}
    {l : LatticeLink (ι → ZMod a) ι} (hl : l.Meets (Pi.single · 1) (castSite ι a b ⁻¹' Ξ)) :
    (castLink a b l).Meets (Pi.single · 1) Ξ := by
  subst h
  simpa [LatticeLink.Meets] using hl

/-- **The plaquette clause read through the cast** between two tori of the same side: if the
plaquettes of `V` lying on `Ξ` are within `r` of `1`, so are those of `V ∘ castLink` lying on the
preimage of `Ξ`. -/
theorem plaquettesNearOne_castLink_of_eq {A : Type*} [CStarAlgebra A] {a b : ℕ} (h : a = b)
    {Ξ : Set (ι → ZMod b)} {r : ℝ} {V : LatticeLink (ι → ZMod b) ι → Aˣ}
    (hV : PlaquettesNearOne (Pi.single · 1) Ξ r V) :
    PlaquettesNearOne (Pi.single · 1) (castSite ι a b ⁻¹' Ξ) r (fun l ↦ V (castLink a b l)) := by
  subst h
  have e : castSite ι a a ⁻¹' Ξ = Ξ := by
    ext x
    simp
  have e' : (fun l ↦ V (castLink a a l)) = V := funext fun l ↦ by rw [castLink_self]
  rw [e, e']
  exact hV

end Cast

/-! ### The determinant along the tower -/

section Det

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The complex iterates of a special field are special** (YM3 L1226–1230 along the tower; at most
three colours): if every link of `U` has determinant `1` and `U` lies in the domain of the `k`-fold
complex average at `c`, then `det 𝓜^k(U)(c) = 1` (`det_coe_complexBlockAverage_eq_one` at each
step; the next field is read only on `𝖣_k(c)`, `complexLevelAverage_congr`). -/
theorem det_coe_complexLevelAverage_eq_one (hn : Fintype.card n < 4) (m : ℕ) :
    ∀ (k : ℕ) {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
      {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
      (∀ l, (U l : Matrix n n ℂ).det = 1) →
      complexLevelAverageDefined (Matrix n n ℂ) L N m k U c →
      (complexLevelAverage L N m k U c : Matrix n n ℂ).det = 1
  | 0, _, c, hU, _ => hU c
  | k + 1, U, c, hU, hd => by
    classical
    obtain ⟨hdom, hdk⟩ := (complexLevelAverageDefined_succ m k U c).1 hd
    obtain ⟨V', hV'⟩ : ∃ V' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι →
        (Matrix n n ℂ)ˣ, V' = fun l ↦ if l ∈ determiningLinks L N m k c then
          complexBlockAverage L (towerSize L N (m + k)) U l else 1 := ⟨_, rfl⟩
    have heq : ∀ l ∈ determiningLinks L N m k c,
        complexBlockAverage L (towerSize L N (m + k)) U l = V' l := fun l hl ↦ by
      rw [hV']
      simp only [hl, ↓reduceIte]
    obtain ⟨h1, h2⟩ := complexLevelAverage_congr (A := Matrix n n ℂ) m k heq
    rw [complexLevelAverage_succ, h1]
    refine det_coe_complexLevelAverage_eq_one hn m k (fun l ↦ ?_) (h2.1 hdk)
    rw [hV']
    by_cases hl : l ∈ determiningLinks L N m k c
    · simp only [hl, ↓reduceIte]
      exact det_coe_complexBlockAverage_eq_one hU (hdom l hl) hn
    · simp only [hl, ↓reduceIte, Units.val_one, Matrix.det_one]

end Det

/-! ### The display (II-41-62) -/

section Display

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable (n) in
/-- **The phase of the block field** (YM3 (II-41-62), L38921–38924): at a bond `b` of level `k`,
`q(b) = (1/i) log[V(b) V₀(b)⁻¹]`, with `V = 𝓜^k 𝐔` the block field of `P` and `V₀ = 𝓜^k U` the
block field of the real triple `(U, 0, 0)` (`levelBlockField`; L38770–38772), the logarithm the
series `seriesLog`. -/
noncomputable def levelBlockPhase (L N K k : ℕ) (P : Triple ι n (BareSite ι L N K))
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) : Matrix n n ℂ :=
  (-Complex.I) • seriesLog ℂ ((levelBlockField n L N K k P b *
    (levelBlockField n L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι L N K)) b)⁻¹ :
      (Matrix n n ℂ)ˣ) : Matrix n n ℂ)

/-- **Witness**: the phase of the vacuum triple vanishes (both block fields are `1`,
`levelBlockField_vacuum`). -/
theorem levelBlockPhase_vacuum (L N K k : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    levelBlockPhase n L N K k ((1, 0, 0) : Triple ι n (BareSite ι L N K)) b = 0 := by
  have h := levelBlockField_vacuum (ι := ι) (n := n) L N K k
  simp only [levelBlockPhase, h, Pi.one_apply, inv_one, mul_one, Units.val_one, seriesLog_one,
    smul_zero]

omit [Fintype ι] [LinearOrder ι] in
/-- **The configuration of the pair of a triple is special** (II-16-9, L37126–37129):
`det (e^{i η A′} U) = e^{i η tr A′} = 1` at every spacing `η` (`A′` traceless, `U ∈ SU(n)`); at
`η = η_{k+1}` this is the bare configuration `bareField` of the step. -/
theorem det_coe_triplePair_fst {X : Type*} [AddCommGroup X] (η : ℝ) (P : Triple ι n X)
    (l : LatticeLink X ι) :
    (((triplePair η P).1 l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  have htr : ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ).trace = 0 := by
    have h := LinearMap.mem_ker.1 (P.2.1 l).2
    simpa using h
  simp only [triplePair, twistedField, Units.val_mul, coe_expUnit, Matrix.det_mul,
    Matrix.det_exp_l2Op, Matrix.trace_smul, htr, smul_zero, Complex.exp_zero, one_mul,
    Unitary.val_toUnits_apply, Matrix.specialUnitaryGroup.coe_toUnitary]
  exact (Matrix.mem_specialUnitaryGroup_iff.1 (P.1 l).2).2

/-- **(II-41-62), parts 1–2, at the step objects** (YM3_main.tex @5d883a6, L38919–38929; three
directions, `#n ≤ 3` (`G = SU(2)`), `L ≥ 2`, `N ≥ 3`): let `P ∈ 𝒬_{k+1}(Ξ; b₀, b₁, c₀)`
(`simpleDomain` in level-`(k+1)` units) with `b₀ ≤ a_plain` and `b₁ ≤ c_plain` (two of the bounds
of eq:potential-background-radius, L38915–38918), and let `b` be a bond of level `k`, `k ≤ K`,
whose endpoint double-block tower lies in the region: every point of the integer box of the pair of
blocks `B^k(b₋) ∪ B^k(b₊)`, read on the bare torus, lies in `Ξ` ("a local supremum in this
assertion is taken on that tower", L38799–38800). Then the bare fields `𝐔 = e^{iη_{k+1}A′}U` and `U`
are in the domains of the `k`-fold complex averages at `b`, and with `V = 𝓜^k 𝐔`, `V₀ = 𝓜^k U`
(`levelBlockField`) and `q = levelBlockPhase`: `V(b) = e^{iq(b)} V₀(b)`, `tr q(b) = 0`, and
`|q(b)| ≤ C_Q L⁻¹ s` for every bound `s` of `|A′|` on the determining links `𝖣_k(b)`, i.e.
`|q(b)| ≤ C_Q L⁻¹ sup_{𝖣_k(b)} |A′|` (in particular `|q(b)| ≤ C_Q L⁻¹ b₁`); moreover
`V₀(b) ∈ SU(n)` and, for `A′` Hermitian on `𝖣_k(b)`, `V(b) ∈ SU(n)` (the reality clause of
I-27-78 and `det_coe_complexLevelAverage_eq_one`). Proof as printed (L38925–38927): Proposition
I-27-78
(`plainAverage_relative_bound`) on the tower over `b` with `a₀ = η_{k+1} A′`, `L^k |a₀| = L⁻¹|A′|`;
the curvature hypothesis `ϖ(U) ≤ a_plain L^{-2k}` from the simple domain's
`|∂U - 1| < b₀ η_{k+1}²`. -/
theorem levelBlockField_eq_expUnit_mul [Nonempty n] (D : ConstructionData ι n) [NeZero D.L]
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4)
    (hL : 2 ≤ D.L) {o Bcg b₀ b₁ c₀ : ℝ} {K k : ℕ} (hk : k ≤ K) {Ξ : Set (BareSite ι D.L N K)}
    (hb₀ : b₀ ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (hb₁ : b₁ ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    {P : Triple ι n (BareSite ι D.L N K)} (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ b₀ b₁ c₀)
    {b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι}
    (hΞ : ∀ x ∈ integerBox (blockBoxLow (D.L ^ k) b.site)
        (blockBoxHigh (D.L ^ k) b.site b.dir (D.L ^ k)),
      castSite ι _ (towerSize D.L N K) (ZMod.torusCast (towerSize D.L N (K - k + k)) x) ∈ Ξ) :
    complexLevelAverageDefined (Matrix n n ℂ) D.L N (K - k) k
        (fun l ↦ bareField n D.L k P (castLink _ _ l)) b ∧
      complexLevelAverageDefined (Matrix n n ℂ) D.L N (K - k) k
        (fun l ↦ bareField n D.L k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K))
          (castLink _ _ l)) b ∧
      levelBlockField n D.L N K k P b =
        expUnit (Complex.I • levelBlockPhase n D.L N K k P b) *
          levelBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) b ∧
      (levelBlockPhase n D.L N K k P b).trace = 0 ∧
      (∀ s : ℝ, (∀ l ∈ determiningLinks D.L N (K - k) k b,
          ‖((P.2.1 (castLink _ _ l) : tracelessSubmodule n) : Matrix n n ℂ)‖ ≤ s) →
        ‖levelBlockPhase n D.L N K k P b‖ ≤
          plainAverageConstant (Fintype.card ι) D.L * s / D.L) ∧
      ‖levelBlockPhase n D.L N K k P b‖ ≤ plainAverageConstant (Fintype.card ι) D.L * b₁ / D.L ∧
      ((levelBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) b :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ ∧
      ((∀ l ∈ determiningLinks D.L N (K - k) k b,
          IsSelfAdjoint ((P.2.1 (castLink _ _ l) : tracelessSubmodule n) : Matrix n n ℂ)) →
        ((levelBlockField n D.L N K k P b : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
          Matrix.specialUnitaryGroup n ℂ) := by
  classical
  have hK : towerSize D.L N (K - k + k) = towerSize D.L N K := by rw [Nat.sub_add_cancel hk]
  have hL0 : (0 : ℝ) < D.L := Nat.cast_pos.2 (NeZero.pos D.L)
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast NeZero.one_le
  obtain ⟨⟨hcurv, -⟩, ⟨htw, -⟩, -, -⟩ := mem_simpleDomain_iff.1 hP
  obtain ⟨η, hη⟩ : ∃ η, η = levelSpacing D.L (k + 1) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := hη ▸ (levelSpacing_pos (NeZero.pos D.L) _).le
  -- the real base and the perturbation on the tower torus
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : LatticeLink (ι → ZMod (towerSize D.L N (K - k + k))) ι →
      Matrix.specialUnitaryGroup n ℂ, U₀ = fun l ↦ P.1 (castLink _ _ l) := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Form ι n (ι → ZMod (towerSize D.L N (K - k + k))),
      a₀ = fun l ↦ (η : ℂ) • P.2.1 (castLink _ _ l) := ⟨_, rfl⟩
  have hU (l : LatticeLink (ι → ZMod (towerSize D.L N (K - k + k))) ι) :
      bareField n D.L k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) (castLink _ _ l) =
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)) := by
    have h0 : (fun l ↦ (((0 : Form ι n (BareSite ι D.L N K)) l : tracelessSubmodule n) :
        Matrix n n ℂ)) = 0 := rfl
    simp only [bareField, triplePair, h0, twistedField_zero, Function.comp_apply, hU₀]
  have hA : (fun l ↦ bareField n D.L k P (castLink _ _ l)) =
      expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * fun l ↦
        bareField n D.L k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) (castLink _ _ l) := by
    funext l
    rw [Pi.mul_apply, hU l]
    simp only [bareField, triplePair, twistedField, expField, ha₀, hU₀, ← hη, Submodule.coe_smul]
    congr 2
    exact smul_comm _ _ _
  -- the curvature on the box of the tower (the simple domain's `|∂U - 1| < b₀ η²`)
  have hcast := plaquettesNearOne_castLink_of_eq hK hcurv
  have hη2 : b₀ * η ^ 2 ≤
      plainAverageCurvatureRadius (Fintype.card ι) D.L / (D.L : ℝ) ^ (2 * k) := by
    have hpow : η ^ 2 ≤ ((D.L : ℝ) ^ (2 * k))⁻¹ := by
      rw [hη, levelSpacing, inv_pow, ← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hb₀ (sq_nonneg η)).trans
      (mul_le_mul_of_nonneg_left hpow (plainAverageCurvatureRadius_pos _ _).le)
  have hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (D.L ^ k) b.site)
        (blockBoxHigh (D.L ^ k) b.site b.dir (D.L ^ k)) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox (blockBoxLow (D.L ^ k) b.site)
        (blockBoxHigh (D.L ^ k) b.site b.dir (D.L ^ k)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize D.L N (K - k + k)) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) D.L / (D.L : ℝ) ^ (2 * k) := by
    intro p hp hp'
    have hon := isOn_torusCast_of_mem_integerBox
      (S := castSite ι _ (towerSize D.L N K) ⁻¹' Ξ) hΞ hp hp'
    have h1 := hcast _ hon
    have e : (fun l ↦ (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
        (castLink (towerSize D.L N (K - k + k)) (towerSize D.L N K) l)) =
        Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l) := by
      rw [hU₀]
      rfl
    rw [e, ← map_plaquetteHolonomy, Unitary.val_toUnits_apply, ← hη] at h1
    exact h1.le.trans hη2
  -- the perturbation on the determining links (the local supremum)
  obtain ⟨l₀, hl₀, hmax⟩ :=
    (Finset.univ.filter (· ∈ determiningLinks D.L N (K - k) k b)).exists_max_image
      (fun l ↦ ‖((P.2.1 (castLink _ (towerSize D.L N K) l) : tracelessSubmodule n) :
        Matrix n n ℂ)‖)
    ⟨_, Finset.mem_filter.2
      ⟨Finset.mem_univ _, levelEmbedN_link_mem_determiningLinks (K - k) k b⟩⟩
  rw [Finset.mem_filter] at hl₀
  have hmeets : ∀ l ∈ determiningLinks D.L N (K - k) k b,
      (castLink _ (towerSize D.L N K) l).Meets (Pi.single · 1) Ξ := by
    intro l hl
    obtain ⟨p, hp, -, hpl⟩ := exists_lift_of_mem_determiningLinks hN hl
    refine meets_castLink_of_eq hK (Or.inl ?_)
    rw [← hpl]
    exact hΞ p hp
  have hA₀ := htw _ (hmeets l₀ hl₀.2)
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = ‖((P.2.1 (castLink _ (towerSize D.L N K) l₀) :
      tracelessSubmodule n) : Matrix n n ℂ)‖ / D.L := ⟨_, rfl⟩
  have hτ : ∀ l ∈ determiningLinks D.L N (K - k) k b, (D.L : ℝ) ^ k * ‖a₀ l‖ ≤ τ := by
    intro l hl
    have hl' := hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)
    have hn : ‖a₀ l‖ = η * ‖((P.2.1 (castLink _ (towerSize D.L N K) l) :
        tracelessSubmodule n) : Matrix n n ℂ)‖ := by
      rw [ha₀]
      change ‖(η : ℂ) • ((P.2.1 (castLink _ (towerSize D.L N K) l) : tracelessSubmodule n) :
        Matrix n n ℂ)‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη0]
    have hLη : (D.L : ℝ) ^ k * η = (D.L : ℝ)⁻¹ := by
      rw [hη, levelSpacing, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    rw [hn, ← mul_assoc, hLη, hτd, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hl' (by positivity)
  have hτc : τ < plainAveragePerturbationRadius (Fintype.card ι) D.L := by
    rw [hτd]
    refine lt_of_le_of_lt ?_ (hA₀.trans_le hb₁)
    exact div_le_self (norm_nonneg _) hL1
  have key := plainAverage_relative_bound hN hd hn hL (K - k) k (U₀ := U₀)
    (U := fun l ↦ bareField n D.L k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K))
      (castLink _ _ l)) hU hϖ hτ hτc
  rw [← hA] at key
  obtain ⟨hdV₀, hdV, hrel, hlog, hunit₀, hunitA⟩ := key
  -- the relative product is near `1` and is the exponential of `i q`
  have hCQ := plainAverageConstant_pos (Fintype.card ι) D.L
  have hCτ : plainAverageConstant (Fintype.card ι) D.L * τ < 1 := by
    have h := plainAveragePerturbationRadius_le_inv (Fintype.card ι) D.L
    calc plainAverageConstant (Fintype.card ι) D.L * τ
        < plainAverageConstant (Fintype.card ι) D.L *
            plainAveragePerturbationRadius (Fintype.card ι) D.L :=
          mul_lt_mul_of_pos_left hτc hCQ
      _ ≤ plainAverageConstant (Fintype.card ι) D.L *
            (plainAverageConstant (Fintype.card ι) D.L)⁻¹ :=
          mul_le_mul_of_nonneg_left h hCQ.le
      _ = 1 := mul_inv_cancel₀ hCQ.ne'
  obtain ⟨R, hR⟩ : ∃ R : (Matrix n n ℂ)ˣ, R = levelBlockField n D.L N K k P b *
      (levelBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) b)⁻¹ :=
    ⟨_, rfl⟩
  have hR1 : ‖(R : Matrix n n ℂ) - 1‖ < 1 := by
    rw [hR]
    exact hrel.trans_lt (by linarith)
  have hq : levelBlockPhase n D.L N K k P b = (-Complex.I) • seriesLog ℂ (R : Matrix n n ℂ) := by
    rw [hR]
    rfl
  have hIq : Complex.I • levelBlockPhase n D.L N K k P b = seriesLog ℂ (R : Matrix n n ℂ) := by
    rw [hq, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hexp : expUnit (Complex.I • levelBlockPhase n D.L N K k P b) = R := by
    refine Units.ext ?_
    rw [coe_expUnit, hIq]
    exact exp_seriesLog hR1
  -- the determinants
  have hdet₁ : ((levelBlockField n D.L N K k P b : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 :=
    det_coe_complexLevelAverage_eq_one hn (K - k) k
      (fun l ↦ det_coe_triplePair_fst _ P (castLink _ (towerSize D.L N K) l)) hdV
  have hdet₀ : ((levelBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) b :
      (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 :=
    det_coe_complexLevelAverage_eq_one hn (K - k) k
      (fun l ↦ det_coe_triplePair_fst _ _ (castLink _ (towerSize D.L N K) l)) hdV₀
  refine ⟨hdV, hdV₀, ?_, ?_, fun s hs ↦ ?_, ?_,
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨hunit₀, hdet₀⟩,
    fun hreal ↦ Matrix.mem_specialUnitaryGroup_iff.2 ⟨?_, hdet₁⟩⟩
  · rw [hexp, hR, inv_mul_cancel_right]
  · have hdetR : (R : Matrix n n ℂ).det = 1 := by
      rw [hR, Units.val_mul, Matrix.det_mul, det_coe_inv_eq_one hdet₀, hdet₁, one_mul]
    rw [hq, Matrix.trace_smul, Matrix.trace_seriesLog_eq_zero_of_det_eq_one hR1 hdetR hn,
      smul_zero]
  · have hl := hs l₀ hl₀.2
    have hτs : τ ≤ s / D.L := by
      rw [hτd]
      exact div_le_div_of_nonneg_right hl hL0.le
    calc ‖levelBlockPhase n D.L N K k P b‖ ≤ plainAverageConstant (Fintype.card ι) D.L * τ :=
          hlog
      _ ≤ plainAverageConstant (Fintype.card ι) D.L * (s / D.L) :=
          mul_le_mul_of_nonneg_left hτs hCQ.le
      _ = plainAverageConstant (Fintype.card ι) D.L * s / D.L := (mul_div_assoc _ _ _).symm
  · have hτb : τ ≤ b₁ / D.L := by
      rw [hτd]
      exact div_le_div_of_nonneg_right hA₀.le hL0.le
    refine hlog.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hτb hCQ.le
  · have hsa : ∀ l ∈ determiningLinks D.L N (K - k) k b, IsSelfAdjoint (a₀ l : Matrix n n ℂ) := by
      intro l hl
      rw [ha₀]
      change IsSelfAdjoint ((η : ℂ) • ((P.2.1 (castLink _ (towerSize D.L N K) l) :
        tracelessSubmodule n) : Matrix n n ℂ))
      exact IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])
        (hreal l hl)
    exact hunitA hsa

/-- **The chart hypothesis at the block field of a step: reduction of (II-41-62) to the tower
curvature estimate** (YM3_main.tex @5d883a6, L38915–38934; three directions, `#n ≤ 3`, `L ≥ 2`,
`N ≥ 3`, `k < K`): for `P ∈ 𝒬_{k+1}(Ξ; a, a, c₀)` with `0 ≤ a ≤ min{a_plain, c_plain}` and
`a ≤ ς_{0,c}/(2 C_Q + 8π)` (eq:potential-background-radius) and a coarse bond `c` of level `k + 1`
whose bonds lie, with their endpoint double-block towers, in the region (`hΞ`), IF the reference
block field `V₀ = 𝓜^k U` (read on the fine torus of the step, `stepBlockField` of `(U, 0, 0)`) has
`|∂V₀ - 1| ≤ 2 L⁻² a` on the plaquettes of the box of the pair of blocks of `c` (`hcurv`: part 3 of
(II-41-62), the local form of (I-10-102) at `n = k`, Proposition I-10-101 — PROVED at
`G = SU(2)` by `ConstructionData.norm_plaquetteHolonomy_stepBlockField_sub_one_le`), then "in
this fixed gauge" (the comb gauge of `V₀`) the block field `V = 𝓜^k 𝐔` of the step satisfies
`V^h = e^{iã}` on `𝖣_c` with `|ã| ≤ 2 (C_Q + 4π) L⁻¹ a ≤ ς_{0,c}`: "This verifies the chart
hypothesis uniformly" (L38933). Parts 1–2 of (II-41-62) are `levelBlockField_eq_expUnit_mul`
(with `V₀ ∈ SU(n)`, the reality of I-27-78), the comb-gauge step
`exists_gaugeTransform_expField_of_combGauge`. At `G = SU(2)` without `hΞ`, `hcurv`:
`ConstructionData.exists_gaugeTransform_stepBlockField_eq_expField_of_covered`. -/
theorem exists_gaugeTransform_stepBlockField_eq_expField [Nonempty n]
    (D : ConstructionData ι n) [NeZero D.L] {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ D.L)
    {o Bcg a c₀ : ℝ} {K k : ℕ} (hk : k < K) {Ξ : Set (BareSite ι D.L N K)} (ha : 0 ≤ a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    {P : Triple ι n (BareSite ι D.L N K)} (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ a a c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (hΞ : ∀ x ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L),
      ∀ μ : ι, x + Pi.single μ 1 ∈ integerBox (blockBoxLow D.L c.site)
          (blockBoxHigh D.L c.site c.dir D.L) →
      ∀ y ∈ integerBox
          (blockBoxLow (D.L ^ k) (castSite ι _ (towerSize D.L N (K - k))
            (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x)))
          (blockBoxHigh (D.L ^ k) (castSite ι _ (towerSize D.L N (K - k))
            (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x)) μ (D.L ^ k)),
        castSite ι _ (towerSize D.L N K) (ZMod.torusCast (towerSize D.L N (K - k + k)) y) ∈ Ξ)
    (hcurv : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (stepBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)))
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 2 * a / (D.L : ℝ) ^ 2) :
    ∃ (h : (ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))) → unitary (Matrix n n ℂ))
      (ã : Form ι n (ι → ZMod (D.L * towerSize D.L N (K - (k + 1))))),
      ‖ã‖ ≤ 2 * (plainAverageConstant (Fintype.card ι) D.L + 4 * Real.pi) * a / D.L ∧
        2 * (plainAverageConstant (Fintype.card ι) D.L + 4 * Real.pi) * a / D.L ≤
          pivotChartRadius (Fintype.card ι) D.L ∧
      ∀ l ∈ doubleBlockLinks D.L (towerSize D.L N (K - (k + 1))) c,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ h) (stepBlockField n D.L N K k P) l =
            expField (fun l ↦ (ã l : Matrix n n ℂ)) l := by
  classical
  have hN' : 3 ≤ towerSize D.L N (K - (k + 1)) := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos D.L) _))
  -- (II-41-62), parts 1–2, at the bonds of the box of the pair of blocks of `c`
  have key := fun (x : ι → ℤ)
    (hx : x ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L)) (μ : ι)
    (hxμ : x + Pi.single μ 1 ∈ integerBox (blockBoxLow D.L c.site)
      (blockBoxHigh D.L c.site c.dir D.L)) ↦
    levelBlockField_eq_expUnit_mul D hN hd hn hL hk.le ha₁ ha₂ hP
      (b := castLink _ (towerSize D.L N (K - k))
        ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩) (hΞ x hx μ hxμ)
  -- the special unitary reference field and the phase on the fine torus of the step
  obtain ⟨V₀, hV₀d⟩ : ∃ V₀ : LatticeLink (ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))) ι →
      Matrix.specialUnitaryGroup n ℂ, V₀ = fun l ↦
        if hl : ((stepBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) l :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ then ⟨_, hl⟩
        else 1 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : Form ι n (ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))), q = fun l ↦
      if hl : levelBlockPhase n D.L N K k P (castLink _ (towerSize D.L N (K - k)) l) ∈
        tracelessSubmodule n then ⟨_, hl⟩ else 0 := ⟨_, rfl⟩
  have hlink : ∀ x ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L),
      ∀ μ : ι, x + Pi.single μ 1 ∈ integerBox (blockBoxLow D.L c.site)
          (blockBoxHigh D.L c.site c.dir D.L) →
      Unitary.toUnits (toUnitaryField V₀
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩) =
        stepBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K))
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩ ∧
      stepBlockField n D.L N K k P ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩ =
        expUnit (Complex.I •
          (q ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩ : Matrix n n ℂ)) *
          Unitary.toUnits (toUnitaryField V₀
            ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩) ∧
      ‖q ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩‖ ≤
        plainAverageConstant (Fintype.card ι) D.L * a / D.L := by
    intro x hx μ hxμ
    obtain ⟨-, -, heq, htr, -, hb, hSU, -⟩ := key x hx μ hxμ
    have hmem : levelBlockPhase n D.L N K k P (castLink _ (towerSize D.L N (K - k))
        ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩) ∈ tracelessSubmodule n :=
      LinearMap.mem_ker.2 (by rw [Matrix.traceLinearMap_apply]; exact htr)
    have hV : Unitary.toUnits (toUnitaryField V₀
        ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩) =
        stepBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K))
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩ := by
      refine Units.ext ?_
      rw [Unitary.val_toUnits_apply, hV₀d]
      simp only [toUnitaryField, stepBlockField, stepField, hSU, ↓reduceDIte]
      rfl
    have hq : (q ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩ : Matrix n n ℂ) =
        levelBlockPhase n D.L N K k P (castLink _ (towerSize D.L N (K - k))
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x, μ⟩) := by
      rw [hqd]
      simp only [hmem, ↓reduceDIte]
    refine ⟨hV, ?_, ?_⟩
    · rw [hV, hq]
      exact heq
    · rw [← Submodule.norm_coe, hq]
      exact hb
  -- the hypotheses of the comb-gauge step
  have hVq : ∀ l ∈ doubleBlockLinks D.L (towerSize D.L N (K - (k + 1))) c,
      stepBlockField n D.L N K k P l =
        expUnit (Complex.I • (q l : Matrix n n ℂ)) * Unitary.toUnits (toUnitaryField V₀ l) ∧
      ‖q l‖ ≤ plainAverageConstant (Fintype.card ι) D.L * a / D.L := by
    intro l hl
    obtain ⟨x, hx, hx', hxl⟩ := exists_lift_of_mem_doubleBlockLinks hN' hl
    obtain ⟨site, dir⟩ := l
    change ZMod.torusCast _ x = site at hxl
    subst hxl
    exact ⟨(hlink x hx dir hx').2.1, (hlink x hx dir hx').2.2⟩
  have hcurv₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField V₀)
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          2 * a / (D.L : ℝ) ^ 2 := by
    intro p hp hp'
    have hmem {y : ι → ℤ} (h1 : p.site ≤ y)
        (h2 : y ≤ p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) :
        y ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) :=
      fun μ ↦ ⟨(hp μ).1.trans (h1 μ), (h2 μ).trans (hp' μ).2⟩
    have hs (μ : ι) : (0 : ι → ℤ) ≤ Pi.single μ 1 := Pi.single_nonneg.2 zero_le_one
    have h1 : p.site + Pi.single p.dir1 1 ∈
        integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) :=
      hmem (le_add_of_nonneg_right (hs _)) (le_add_of_nonneg_right (hs _))
    have h2 : p.site + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) := by
      refine hmem (le_add_of_nonneg_right (hs _)) ?_
      rw [add_right_comm]
      exact le_add_of_nonneg_right (hs _)
    have h21 : p.site + Pi.single p.dir2 1 + Pi.single p.dir1 1 ∈
        integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) := by
      rw [add_right_comm]
      exact hp'
    have hc (y : ι → ℤ) (μ : ι) :
        ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) y + Pi.single μ 1 =
          ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) (y + Pi.single μ 1) := by
      rw [map_add, ZMod.torusCast_single]
    have e := map_plaquetteHolonomy (e := (Pi.single · 1)) Unitary.toUnits (toUnitaryField V₀)
      ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) p.site, p.dir1, p.dir2,
        p.dir1_lt_dir2⟩
    have hhol : ((plaquetteHolonomy (Pi.single · 1) (toUnitaryField V₀)
        ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) p.site, p.dir1, p.dir2,
          p.dir1_lt_dir2⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
        ((plaquetteHolonomy (Pi.single · 1)
          (stepBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)))
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      rw [← Unitary.val_toUnits_apply, e]
      congr 1
      simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply]
      rw [hc, hc, (hlink _ hp _ h1).1, (hlink _ h1 _ hp').1, (hlink _ h2 _ h21).1,
        (hlink _ hp _ h2).1]
    rw [hhol]
    exact hcurv p hp hp'
  have hCQ := (plainAverageConstant_pos (Fintype.card ι) D.L).le
  exact exists_gaugeTransform_expField_of_combGauge hN' hd hn hCQ ha haς
    (fun l hl ↦ (hVq l hl).1) (fun l hl ↦ (hVq l hl).2) hcurv₀

/-- **The coefficient bounds of II-41-50 at the block field of a step, at one coarse bond**
(YM3_main.tex @5d883a6, L38837–38843 with L38929–38934; odd `L`, three directions, `#n ≤ 3`,
`N ≥ 3`, `k < K`): under the hypotheses of `exists_gaugeTransform_stepBlockField_eq_expField` at
the coarse bond `c` (its bonds and towers in the region, and the curvature clause `hcurv` of
(II-41-62), proved at `SU(2)` in ComplexTowerCurvature), `L m_c(V)` is invertible and
`|H_V(c)| ≤ 2 L^{d-1}` for the block field `V = 𝓜^k 𝐔` of the step. Only the double block of `c`
enters: the pivot coefficient is read from the `c`-component of the chart
(`pivotCoefficient_eq_fderiv`). REDUCTION to `hcurv`; at `G = SU(2)` without `hΞ`, `hcurv`:
`ConstructionData.isUnit_pivotCoefficient_stepBlockField_and_norm_pivotInverse_le_of_covered`. -/
theorem isUnit_pivotCoefficient_stepBlockField_and_norm_pivotInverse_le [Nonempty n]
    (D : ConstructionData ι n) [NeZero D.L] {N : ℕ} [NeZero N] (hLo : Odd D.L) (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ D.L)
    {o Bcg a c₀ : ℝ} {K k : ℕ} (hk : k < K) {Ξ : Set (BareSite ι D.L N K)} (ha : 0 ≤ a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    {P : Triple ι n (BareSite ι D.L N K)} (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ a a c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (hΞ : ∀ x ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L),
      ∀ μ : ι, x + Pi.single μ 1 ∈ integerBox (blockBoxLow D.L c.site)
          (blockBoxHigh D.L c.site c.dir D.L) →
      ∀ y ∈ integerBox
          (blockBoxLow (D.L ^ k) (castSite ι _ (towerSize D.L N (K - k))
            (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x)))
          (blockBoxHigh (D.L ^ k) (castSite ι _ (towerSize D.L N (K - k))
            (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x)) μ (D.L ^ k)),
        castSite ι _ (towerSize D.L N K) (ZMod.torusCast (towerSize D.L N (K - k + k)) y) ∈ Ξ)
    (hcurv : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (stepBlockField n D.L N K k ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)))
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 2 * a / (D.L : ℝ) ^ 2) :
    IsUnit ((D.L : ℂ) • pivotCoefficient D.L _ (stepBlockField n D.L N K k P) c) ∧
      ‖pivotInverse D.L _ (stepBlockField n D.L N K k P) c‖ ≤
        2 * ((D.L : ℝ) ^ Fintype.card ι / D.L) := by
  obtain ⟨h, ã, hã, hςr, hVh⟩ :=
    exists_gaugeTransform_stepBlockField_eq_expField D hN hd hn hL hk ha ha₁ ha₂ haς hP hΞ hcurv
  exact isUnit_pivotCoefficient_and_norm_pivotInverse_le_of_gaugeTransform hLo c
    ⟨h, ã, hã.trans hςr, hVh⟩

end Display

end LatticeGauge.LargeField
