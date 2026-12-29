/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.NaturalRegularPair

/-!
# The tops of the normalizer's regional towers on the simple domain

YM3_main.tex @5d883a6, the local maps of the ordered scalar mean `Q′` at the tops of the maximal
towers read by the normalizer (lem:small-system-averages, L19456; proof L19492–19501 and
L19518–19525: "For a top `y ∈ Λ_n`, use the full-frame bond `c_y = ⟨y, y + ξ_n e_1⟩` in this
argument. It need not be a row. … This proves its definedness as well as that of the row maps. At
level zero the assertions are immediate."), on the simple domain `𝒬_{k+1}(X; b₀, b₁, c₀)`:

* `complexLevelAverageDefined_bareField_of_le`: (II-41-62), part 1, at every depth `d ≤ k` of a
  tower over an equal torus: the bare field of `P ∈ 𝒬_{k+1}(Ξ; b₀, b₁, c₀)`, `b₀ ≤ a_plain`,
  `b₁ ≤ c_plain`, is in the domain of the `d`-fold complex average at a link whose two blocks lie
  in `Ξ` (Proposition I-27-78, `plainAverage_relative_bound`);
* `mem_of_towerIndex_eq_of_mem_levelSites`: on the maximal tower over a region `Ξ` with
  `R₁ 𝔐 ≥ L`, the bare sites over a top `y` of level `i < k` and over `y + e_μ` lie in `Ξ`;
* `ConstructionData.finestComplexAverageDefined_tops_of_mem_simpleDomain`: the first clause of
  the domain premise of `normalizerPointed_succ_tripleConj_of_mem_simpleDomain` (the complex
  iterates at the tops, `Q′`) is PROVED on the simple domain, at every direction;
* `ConstructionData.normalizerPointed_succ_tripleConj_of_physicalConstraint`: the conjugation
  reality of the pointed normalizer (II-44-37) on `𝒬_{k+1}(X; b₀, b₁, c₀)`, `b₀, b₁ ≤ a ≤ a_P°`,
  from the physical constraint near `0` of the maximal towers over the regions `S_N(b) ⊆ Y ⊆ X`
  alone; `regionalPhysicalConstraint_vacuum` witnesses that premise.

The physical constraint itself (lem:small-system-averages, L19456, proof L19497–19512, at the
pair of II-44-37's proof, L38493–38499: "The simple-domain bounds and the choice of `α_N` put the
level-`k` pair in `𝒫_{h,*}(Y)` for every nonempty coarse `Y ⊂ X`, if `a_N ≤ a_w`"):

* `exists_expUnit_eq_gauge_twisted`: one link — a gauge `w` with `(w U w⋆)(b) = e^{iξY}` turns
  `e^{iξA′} U` into `e^{ib}`, `b` traceless, `|b| ≤ 2ξ(|A′| + |Y|)` (`seriesLog_exp_mul_bounds`);
* `straightenedIterateDefined_of_gaugeTransform_eq_expUnit`: prop:flat-complex-averaging (ii)
  (`flatComplexAveraging_iterates`) at a field whose gauge transform is `e^{ib}` with
  `L^k |b| < c_av` on the determining links of a row, by locality
  (`straightenedIterate_congr_field`) and gauge covariance (`straightenedIterate_gaugeTransform`);
* the box of a row: `val_sub_towerCorner_lt`, `mem_latticeBox_towerCorner` (the double block of a
  level-`i` link lies in the injective box of side `2L^j - 1` at the corner of its first block),
  `towerIndex_towerCorner_add_single`, `torusSupDist_le_of_mem_latticeBox`,
  `hasCubeGaugeOn_castLink` (the box gauge read on an equal torus), `norm_cast_form`;
* `mem_of_torusSupDist_le_of_mem_levelSites`: the separation of a maximal tower ("Since
  `𝗀 ≥ L²`, separation puts these sites in `Ω_{n-1}`", L19500–19501) at sup distance;
* `ConstructionData.straightenedIterateDefined_bareField_of_le` (one row) and
  `ConstructionData.regionalPhysicalConstraint_of_mem_simpleDomain`: on `𝒬_{k+1}(X; b₀, b₁, c₀)`
  with `𝔬 L M B^{(cg)} b₀, b₁ ≤ a_w`, `a_w ≤ ε₀ = min {1/8, c_av/(2L)}` (L19405–19408),
  `12 𝔐 ≤ 𝔬 L M` (L38422, L37536) and `𝗀 = R₁ 𝔐 ≥ L²`, the physical constraint of the maximal
  tower over every bare region inside `X` (the normalizer's `Y ⊆ X`, a grain region) is defined
  near `0`;
* the Gaussian coefficients (L42403–42416, the first of the conjugation rules of `𝐂, 𝚪`):
  `connectedCoefficient_map_of_subset`, `stepPair_tripleConj`,
  `ConstructionData.grainForm_stepPair_tripleConj_of_mem_simpleDomain` and
  `ConstructionData.connectedForm_stepPair_tripleConj_of_mem_simpleDomain`: on the same simple
  domain the grain forms `g_S` and the connected coefficients `a_S` of every grain region inside
  `X` are conjugation real at the level-`k` pair (the three local-map lemmas above hold for every
  bare region inside `X`);
* `exists_smallSystemRadius` (witness of `a_w`) and
  `ConstructionData.normalizerPointed_succ_tripleConj_of_normalizerRadius`: the conjugation
  reality of the pointed normalizer on `𝒬_{k+1}(X; b₀, b₁, c₀)` with `b₀ ≤ α_N`, `b₁ ≤ a_N ≤ a_w`
  (II-44-10, L38427–38433), without a domain premise.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace LatticeGauge.LargeField

section Depth

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- The transport along `a = b` of a field read through `castLink a T` is the field read through
`castLink b T`. -/
theorem cast_fun_castLink {X : Type*} {a b T : ℕ} (h : a = b)
    (F : LatticeLink (ι → ZMod T) ι → X) :
    cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → X) h)
        (fun l ↦ F (castLink a T l)) = fun l ↦ F (castLink b T l) := by
  subst h
  rfl

/-- **(II-41-62), part 1, at every depth of a tower over an equal torus** (YM3_main.tex
@5d883a6, L38919–38927; at the local maps of the normalizer's regional towers, L19492–19525;
three directions, `#n ≤ 3` (`G = SU(2)`), `L ≥ 2`): let `P ∈ 𝒬_{h+1}(Ξ; b₀, b₁, c₀)` with
`b₀ ≤ a_plain` and `b₁ ≤ c_plain`, and read the bare torus as the level `m + d` of a tower over
`(ℤ/N′)^ι`, `N′ ≥ 3`, `d ≤ h`. At a link `c` of level `m` whose two blocks `B^d(c₋) ∪ B^d(c₊)`
lie in `Ξ`, the bare field `𝐔 = e^{iη_{h+1}A′}U` is in the domain of the `d`-fold complex
average: Proposition I-27-78 (`plainAverage_relative_bound`) on the tower over `c`, with the
curvature `|∂U - 1| < b₀ η_{h+1}² ≤ a_plain L^{-2d}` and `L^d |η_{h+1} A′| ≤ L⁻¹ |A′| < c_plain`.
At `h = d`, `N′ = N`, `m = K - d` this is the first conjunct of `levelBlockField_eq_expUnit_mul`. -/
theorem complexLevelAverageDefined_bareField_of_le [Nonempty n] (D : ConstructionData ι n)
    [NeZero D.L] {N : ℕ} [NeZero N] (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4)
    (hL : 2 ≤ D.L) {o Bcg b₀ b₁ c₀ : ℝ} {K h : ℕ} {Ξ : Set (BareSite ι D.L N K)}
    (hb₀ : b₀ ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (hb₁ : b₁ ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    {P : Triple ι n (BareSite ι D.L N K)} (hP : P ∈ simpleDomain D o Bcg N K (h + 1) Ξ b₀ b₁ c₀)
    {N' m d : ℕ} [NeZero N'] (hN' : 3 ≤ N') (hdh : d ≤ h)
    (hT : towerSize D.L N' (m + d) = towerSize D.L N K)
    {c : LatticeLink (ι → ZMod (towerSize D.L N' m)) ι}
    (hc : ∀ x, towerIndex D.L N' (m + d) m x = c.site ∨
      towerIndex D.L N' (m + d) m x = c.site + Pi.single c.dir 1 →
        castSite ι _ (towerSize D.L N K) x ∈ Ξ) :
    complexLevelAverageDefined (Matrix n n ℂ) D.L N' m d
      (fun l ↦ bareField n D.L h P (castLink _ (towerSize D.L N K) l)) c := by
  classical
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast NeZero.one_le
  obtain ⟨⟨hcurv, -⟩, ⟨htw, -⟩, -, -⟩ := mem_simpleDomain_iff.1 hP
  obtain ⟨η, hη⟩ : ∃ η, η = levelSpacing D.L (h + 1) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := hη ▸ (levelSpacing_pos (NeZero.pos D.L) _).le
  -- the box of the two blocks of `c`
  have hΞ : ∀ x ∈ integerBox (blockBoxLow (D.L ^ d) c.site)
      (blockBoxHigh (D.L ^ d) c.site c.dir (D.L ^ d)),
      castSite ι _ (towerSize D.L N K) (ZMod.torusCast (towerSize D.L N' (m + d)) x) ∈ Ξ :=
    fun x hx ↦ hc _ (towerIndex_torusCast_eq_or_of_mem_box (k := m + d) (i := m)
      (Nat.le_add_right m d) (by rwa [Nat.add_sub_cancel_left]))
  -- the real base and the perturbation on the tower torus
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : LatticeLink (ι → ZMod (towerSize D.L N' (m + d))) ι →
      Matrix.specialUnitaryGroup n ℂ, U₀ = fun l ↦ P.1 (castLink _ _ l) := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Form ι n (ι → ZMod (towerSize D.L N' (m + d))),
      a₀ = fun l ↦ (η : ℂ) • P.2.1 (castLink _ _ l) := ⟨_, rfl⟩
  have hU (l : LatticeLink (ι → ZMod (towerSize D.L N' (m + d))) ι) :
      bareField n D.L h ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) (castLink _ _ l) =
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)) := by
    have h0 : (fun l ↦ (((0 : Form ι n (BareSite ι D.L N K)) l : tracelessSubmodule n) :
        Matrix n n ℂ)) = 0 := rfl
    simp only [bareField, triplePair, h0, twistedField_zero, Function.comp_apply, hU₀]
  have hA : (fun l ↦ bareField n D.L h P (castLink _ _ l)) =
      expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * fun l ↦
        bareField n D.L h ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K)) (castLink _ _ l) := by
    funext l
    rw [Pi.mul_apply, hU l]
    simp only [bareField, triplePair, twistedField, expField, ha₀, hU₀, ← hη, Submodule.coe_smul]
    congr 2
    exact smul_comm _ _ _
  -- the curvature on the box (the simple domain's `|∂U - 1| < b₀ η²`, `d ≤ h`)
  have hcast := plaquettesNearOne_castLink_of_eq hT hcurv
  have hη2 : b₀ * η ^ 2 ≤
      plainAverageCurvatureRadius (Fintype.card ι) D.L / (D.L : ℝ) ^ (2 * d) := by
    have hpow : η ^ 2 ≤ ((D.L : ℝ) ^ (2 * d))⁻¹ := by
      rw [hη, levelSpacing, inv_pow, ← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hb₀ (sq_nonneg η)).trans
      (mul_le_mul_of_nonneg_left hpow (plainAverageCurvatureRadius_pos _ _).le)
  have hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (D.L ^ d) c.site)
        (blockBoxHigh (D.L ^ d) c.site c.dir (D.L ^ d)) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox (blockBoxLow (D.L ^ d) c.site)
        (blockBoxHigh (D.L ^ d) c.site c.dir (D.L ^ d)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize D.L N' (m + d)) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) D.L / (D.L : ℝ) ^ (2 * d) := by
    intro p hp hp'
    have hon := isOn_torusCast_of_mem_integerBox
      (S := castSite ι _ (towerSize D.L N K) ⁻¹' Ξ) hΞ hp hp'
    have h1 := hcast _ hon
    have e : (fun l ↦ (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
        (castLink (towerSize D.L N' (m + d)) (towerSize D.L N K) l)) =
        Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l) := by
      rw [hU₀]
      rfl
    rw [e, ← map_plaquetteHolonomy, Unitary.val_toUnits_apply, ← hη] at h1
    exact h1.le.trans hη2
  -- the perturbation on the determining links (the local supremum)
  obtain ⟨l₀, hl₀, hmax⟩ :=
    (Finset.univ.filter (· ∈ determiningLinks D.L N' m d c)).exists_max_image
      (fun l ↦ ‖((P.2.1 (castLink _ (towerSize D.L N K) l) : tracelessSubmodule n) :
        Matrix n n ℂ)‖)
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, levelEmbedN_link_mem_determiningLinks m d c⟩⟩
  rw [Finset.mem_filter] at hl₀
  have hmeets : ∀ l ∈ determiningLinks D.L N' m d c,
      (castLink _ (towerSize D.L N K) l).Meets (Pi.single · 1) Ξ := by
    intro l hl
    obtain ⟨p, hp, -, hpl⟩ := exists_lift_of_mem_determiningLinks hN' hl
    refine meets_castLink_of_eq hT (Or.inl ?_)
    rw [← hpl]
    exact hΞ p hp
  have hA₀ := htw _ (hmeets l₀ hl₀.2)
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = ‖((P.2.1 (castLink _ (towerSize D.L N K) l₀) :
      tracelessSubmodule n) : Matrix n n ℂ)‖ / D.L := ⟨_, rfl⟩
  have hLη : (D.L : ℝ) ^ d * η ≤ (D.L : ℝ)⁻¹ := by
    have e : (D.L : ℝ) ^ h * η = (D.L : ℝ)⁻¹ := by
      rw [hη, levelSpacing, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    rw [← e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hdh) hη0
  have hτ : ∀ l ∈ determiningLinks D.L N' m d c, (D.L : ℝ) ^ d * ‖a₀ l‖ ≤ τ := by
    intro l hl
    have hl' := hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)
    have hn : ‖a₀ l‖ = η * ‖((P.2.1 (castLink _ (towerSize D.L N K) l) :
        tracelessSubmodule n) : Matrix n n ℂ)‖ := by
      rw [ha₀]
      change ‖(η : ℂ) • ((P.2.1 (castLink _ (towerSize D.L N K) l) : tracelessSubmodule n) :
        Matrix n n ℂ)‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη0]
    rw [hn, ← mul_assoc, hτd, div_eq_inv_mul]
    exact mul_le_mul hLη hl' (norm_nonneg _) (by positivity)
  have hτc : τ < plainAveragePerturbationRadius (Fintype.card ι) D.L := by
    rw [hτd]
    refine lt_of_le_of_lt ?_ (hA₀.trans_le hb₁)
    exact div_le_self (norm_nonneg _) hL1
  have key := plainAverage_relative_bound hN' hd hn hL m d (U₀ := U₀)
    (U := fun l ↦ bareField n D.L h ((P.1, 0, 0) : Triple ι n (BareSite ι D.L N K))
      (castLink _ _ l)) hU hϖ hτ hτc
  rw [← hA] at key
  exact key.2.1

end Depth

/-! ### The iterates at a gauged row -/

section Iterates

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **One link of a gauged bare field** (the row step of lem:small-system-averages, proof
L19502–19510, at a real box gauge of II-16-12, L37155–37157; `#n ≤ 3`): if a unitary gauge carries
the real link `V` to `w₁ V w₂⋆ = e^{iξY}` (determinant `1`) and `ξ (|A′| + |Y|) ≤ 1/8`, the gauged
link `w₁ e^{iξA′} V w₂⋆ = e^{iξ Ad(w₁) A′} e^{iξY}` of the bare field is `e^{ib}` with `b`
traceless and `|b| ≤ 2ξ (|A′| + |Y|)` (`seriesLog_exp_mul_bounds`). -/
theorem exists_expUnit_eq_gauge_twisted (hn : Fintype.card n < 4)
    (w₁ w₂ V : unitary (Matrix n n ℂ))
    (hdet : ((w₁ : Matrix n n ℂ) * V * star (w₂ : Matrix n n ℂ)).det = 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (A' : tracelessSubmodule n) (Y : selfAdjoint (Matrix n n ℂ))
    (hY : w₁ * V * star w₂ = selfAdjoint.expUnitary (ξ • Y))
    (h8 : ξ * (‖A'‖ + ‖Y‖) ≤ 1 / 8) :
    ∃ b : tracelessSubmodule n, ‖b‖ ≤ 2 * (ξ * (‖A'‖ + ‖Y‖)) ∧
      Unitary.toUnits w₁ * (expUnit ((ξ : ℂ) • Complex.I • (A' : Matrix n n ℂ)) *
        Unitary.toUnits V) * (Unitary.toUnits w₂)⁻¹ =
          expUnit (Complex.I • (b : Matrix n n ℂ)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  obtain ⟨Q, hQd⟩ : ∃ Q : Matrix n n ℂ,
      Q = (ξ : ℂ) • ((w₁ : Matrix n n ℂ) * A' * star (w₁ : Matrix n n ℂ)) := ⟨_, rfl⟩
  have hA : (A' : Matrix n n ℂ).trace = 0 := by
    have := LinearMap.mem_ker.1 A'.2
    rwa [Matrix.traceLinearMap_apply] at this
  have hQtr : Q.trace = 0 := by
    rw [hQd, Matrix.trace_smul, Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem w₁.2,
      Matrix.one_mul, hA, smul_zero]
  have hu : NormedSpace.exp (Complex.I • ((ξ • Y : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ)) = (w₁ : Matrix n n ℂ) * V * star (w₂ : Matrix n n ℂ) := by
    have := congrArg (fun z : unitary (Matrix n n ℂ) ↦ (z : Matrix n n ℂ)) hY
    simp only [Submonoid.coe_mul, Unitary.coe_star, selfAdjoint.expUnitary_coe] at this
    exact this.symm
  have hQn : ‖Q‖ = ξ * ‖A'‖ := by
    rw [hQd, norm_smul, Complex.norm_real, Real.norm_of_nonneg hξ, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    rfl
  have hYn : ‖((ξ • Y : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ = ξ * ‖Y‖ := by
    rw [selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg hξ]
    rfl
  obtain ⟨-, htr, hexp, hlog⟩ := seriesLog_exp_mul_bounds hn hQtr (hu ▸ hdet) hu
    (σ := ξ * (‖A'‖ + ‖Y‖)) (by rw [hQn, hYn]; ring_nf; exact le_rfl) h8
  refine ⟨⟨(-Complex.I) • seriesLog ℂ (NormedSpace.exp (Complex.I • Q) *
      ((w₁ : Matrix n n ℂ) * V * star (w₂ : Matrix n n ℂ))), by
    rw [tracelessSubmodule, LinearMap.mem_ker, map_smul, Matrix.traceLinearMap_apply, htr,
      smul_zero]⟩, ?_, ?_⟩
  · rw [← Submodule.norm_coe, Submodule.coe_mk, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hlog
  · refine Units.ext ?_
    have hinv (w : unitary (Matrix n n ℂ)) :
        (((Unitary.toUnits w)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star (w : Matrix n n ℂ) := by
      rw [← map_inv, ← Unitary.star_eq_inv, Unitary.val_toUnits_apply, Unitary.coe_star]
    have hconj := NormedSpace.exp_units_conj (Unitary.toUnits w₁)
      ((ξ : ℂ) • Complex.I • (A' : Matrix n n ℂ))
    rw [hinv, Unitary.val_toUnits_apply] at hconj
    have hIQ : Complex.I • Q = (w₁ : Matrix n n ℂ) *
        ((ξ : ℂ) • Complex.I • (A' : Matrix n n ℂ)) * star (w₁ : Matrix n n ℂ) := by
      rw [hQd]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      exact smul_comm _ _ _
    have h1 : star (w₁ : Matrix n n ℂ) * w₁ = 1 := Unitary.star_mul_self_of_mem w₁.2
    have hII (S : Matrix n n ℂ) : Complex.I • (-Complex.I) • S = S := by
      simp [smul_smul]
    simp only [Units.val_mul, Unitary.val_toUnits_apply, hinv, coe_expUnit, hII, hexp]
    rw [hIQ, hconj]
    calc (w₁ : Matrix n n ℂ) * (NormedSpace.exp ((ξ : ℂ) • Complex.I • (A' : Matrix n n ℂ)) * V) *
          star (w₂ : Matrix n n ℂ)
        = (w₁ : Matrix n n ℂ) * NormedSpace.exp ((ξ : ℂ) • Complex.I • (A' : Matrix n n ℂ)) *
            (star (w₁ : Matrix n n ℂ) * w₁) * V * star (w₂ : Matrix n n ℂ) := by
          rw [h1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

variable [Nonempty n]

/-- **The straightened iterates are defined where a gauge carries the field to small
exponentials** (lem:small-system-averages, proof L19502–19513: "`ξ_n sup_{𝖸_c} |𝐀| ≤ Lε ≤ c_av/2`
… Thus prop:flat-complex-averaging applies with the flat reference `𝟏`. It constructs the actual
iterated averages and the straightened constraint on this block"; `#n ≤ 3`, `L ≥ 2`, `j ≤ k`):
if a unitary gauge `w` of the level-`(m + j)` sites carries `U` to `e^{ib(l)}` with
`L^k |b(l)| < c_av` on the determining links `𝖣_j(c)` of a level-`m` link `c`, and
`L^k ‖a‖_∞ < c_av`, the straightened iterates of `(U, a)` are defined at `c`:
prop:flat-complex-averaging (ii) (`flatComplexAveraging_iterates`) at the base `e^{ib}` (extended
by `0` off `𝖣_j(c)`) and the form `Ad(w) a`, locality on `𝖣_j(c)`
(`straightenedIterate_congr_field`) and gauge covariance with `w⋆`
(`straightenedIterate_gaugeTransform`). -/
theorem straightenedIterateDefined_of_gaugeTransform_eq_expUnit (hn : Fintype.card n < 4)
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) (N : ℕ) [NeZero N] (m j k : ℕ) (hjk : j ≤ k)
    {U : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    {a : Form ι n (ι → ZMod (towerSize L N (m + j)))}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (w : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ))
    (hw : ∀ l ∈ determiningLinks L N m j c, ∃ b : tracelessSubmodule n,
      (L : ℝ) ^ k * ‖b‖ < flatAveragingRadius (Fintype.card ι) L ∧
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ w) U l = expUnit (Complex.I • (b : Matrix n n ℂ)))
    (ha : (L : ℝ) ^ k * ‖a‖ < flatAveragingRadius (Fintype.card ι) L) :
    straightenedIterateDefined L N m j U a c := by
  classical
  choose! B hB hBe using hw
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hc0 : 0 < flatAveragingRadius (Fintype.card ι) L :=
    lt_of_le_of_lt (mul_nonneg hLk.le (norm_nonneg a)) ha
  obtain ⟨A', hA'⟩ : ∃ A' : Form ι n (ι → ZMod (towerSize L N (m + j))), A' = fun l ↦
      if l ∈ determiningLinks L N m j c then ((L : ℝ) ^ k) • B l else 0 := ⟨_, rfl⟩
  obtain ⟨Aw, hAw⟩ : ∃ Aw : Form ι n (ι → ZMod (towerSize L N (m + j))), Aw = fun l ↦
      tracelessConj n (w l.site : Matrix n n ℂ) ((((L : ℝ) ^ k) • a) l) := ⟨_, rfl⟩
  have hA'n : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L := by
    refine (pi_norm_lt_iff hc0).2 fun l ↦ ?_
    by_cases hl : l ∈ determiningLinks L N m j c
    · simp only [hA', hl, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg hLk.le]
      exact hB l hl
    · simp only [hA', hl, ↓reduceIte, norm_zero]
      exact hc0
  have hAwn : ‖Aw‖ < flatAveragingRadius (Fintype.card ι) L := by
    rw [hAw, norm_tracelessConj_form, norm_smul, Real.norm_of_nonneg hLk.le]
    exact ha
  obtain ⟨hdef, -⟩ := flatComplexAveraging_iterates L hn hL N m j k hjk hA'n hAwn
  have hcongr := straightenedIterate_congr_field (L := L) (N := N) m j (c := c)
    (U := expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
    (U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ w) U)
    (a := ((L : ℝ) ^ k)⁻¹ • Aw) (a' := fun l ↦ tracelessConj n (w l.site : Matrix n n ℂ) (a l))
    (fun l hl ↦ ?_) (fun l _ ↦ ?_)
  · have h1 := hcongr.2.1 (hdef c)
    have h2 := (straightenedIterate_gaugeTransform (L := L) (N := N) m j
      (fun x ↦ star (w x)) h1).1
    have e1 : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ fun x ↦ star (w x)) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ w) U) = U := by
      have e : (Unitary.toUnits ∘ fun x ↦ star (w x)) = (Unitary.toUnits ∘ w)⁻¹ :=
        funext fun x ↦ by
          simp only [Function.comp_apply, Pi.inv_apply, Unitary.star_eq_inv, map_inv]
      rw [e, gaugeTransform_inv_gaugeTransform]
    have e2 : (fun l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι ↦
        tracelessConj n ((star (w l.site) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
          (tracelessConj n (w l.site : Matrix n n ℂ) (a l))) = a :=
      funext fun l ↦ by rw [Unitary.coe_star, tracelessConj_star_tracelessConj]
    rw [e1, e2] at h2
    exact h2
  · change expUnit (Complex.I • ((((L : ℝ) ^ k)⁻¹ • A' l : tracelessSubmodule n) :
      Matrix n n ℂ)) = _
    simp only [hA', hl, ↓reduceIte, inv_smul_smul₀ hLk.ne']
    exact (hBe l hl).symm
  · change ((L : ℝ) ^ k)⁻¹ • Aw l = _
    rw [hAw]
    change ((L : ℝ) ^ k)⁻¹ • tracelessConj n (w l.site : Matrix n n ℂ) (((L : ℝ) ^ k) • a l) = _
    rw [LinearMap.map_smul_of_tower, inv_smul_smul₀ hLk.ne']
end Iterates

/-! ### The box of a row -/

section Box

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- A site in the block of `s` lies at coordinate offsets below `L^j` from the corner of the block
(`towerCorner`). -/
theorem val_sub_towerCorner_lt {m j : ℕ} {x : ι → ZMod (towerSize L N (m + j))}
    {s : ι → ZMod (towerSize L N m)} (hx : towerIndex L N (m + j) m x = s) (ν : ι) :
    (x ν - towerCorner L N (m + j) m s ν).val < L ^ j := by
  have hP : 0 < L ^ j := pow_pos (NeZero.pos L) _
  have h1 := congrArg ZMod.val (congrFun hx ν)
  rw [val_towerIndex (Nat.le_add_right m j), Nat.add_sub_cancel_left] at h1
  have h2 := val_towerCorner (L := L) (N := N) (K := m + j) (Nat.le_add_right m j) s ν
  rw [Nat.add_sub_cancel_left, ← h1] at h2
  have hle : (towerCorner L N (m + j) m s ν).val ≤ (x ν).val := by
    rw [h2]
    exact Nat.div_mul_le_self _ _
  rw [ZMod.val_sub hle, h2]
  have e := Nat.div_add_mod' ((x ν).val) (L ^ j)
  have := Nat.mod_lt ((x ν).val) hP
  omega

/-- **The double block of a link lies in a box** (`𝖸_c = B^n(c₋) ∪ B^n(c₊)`, L19493): on the torus
of level `m + j` with `2 L^j ≤ |torus|`, the sites of the blocks of `s` and `s + e_μ` lie in the
injective box of side `2 L^j - 1` at the corner of the block of `s`. -/
theorem mem_latticeBox_towerCorner {m j : ℕ} (hT : 2 * L ^ j ≤ towerSize L N (m + j))
    {s : ι → ZMod (towerSize L N m)} (μ : ι) {x : ι → ZMod (towerSize L N (m + j))}
    (hx : towerIndex L N (m + j) m x = s ∨ towerIndex L N (m + j) m x = s + Pi.single μ 1) :
    x ∈ latticeBox (Pi.single · 1) (towerCorner L N (m + j) m s) (2 * L ^ j - 1) := by
  have hP : 0 < L ^ j := pow_pos (NeZero.pos L) _
  rw [mem_latticeBox_iff_val (by omega)]
  rcases hx with hx | hx
  · intro ν
    have := val_sub_towerCorner_lt hx ν
    omega
  · obtain ⟨x', rfl⟩ : ∃ x', x = x' + Pi.single μ ((L ^ j : ℕ) : ZMod (towerSize L N (m + j))) :=
      ⟨x - Pi.single μ _, (sub_add_cancel _ _).symm⟩
    have e := towerIndex_add_single_pow (L := L) (N := N) (Nat.le_add_right m j) x' μ
    rw [Nat.add_sub_cancel_left, hx] at e
    have hx' : towerIndex L N (m + j) m x' = s := (add_right_cancel e).symm
    have hPv : ((L ^ j : ℕ) : ZMod (towerSize L N (m + j))).val = L ^ j :=
      ZMod.val_natCast_of_lt (by omega)
    intro ν
    have h1 := val_sub_towerCorner_lt hx' ν
    rw [Pi.add_apply, add_sub_right_comm]
    by_cases hν : ν = μ
    · subst hν
      rw [Pi.single_eq_same, ZMod.val_add_of_lt (by rw [hPv]; omega), hPv]
      omega
    · rw [Pi.single_eq_of_ne hν, add_zero]
      omega

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The sites of a box are near its corner**: the sites of the box of side `S` at `x₀` lie
within sup-norm torus distance `S` of `x₀` and of `x₀ + p e_μ`, `p ≤ S`. -/
theorem torusSupDist_le_of_mem_latticeBox [DecidableEq ι] {T S : ℕ} [NeZero T]
    {x₀ x : ι → ZMod T} (hx : x ∈ latticeBox (Pi.single · 1) x₀ S) {μ : ι} {p : ℕ}
    (hp : p ≤ S) {y : ι → ZMod T} (hy : y = x₀ ∨ y = x₀ + Pi.single μ (p : ZMod T)) :
    ZMod.torusSupDist y x ≤ S := by
  obtain ⟨t, ht, rfl⟩ := hx
  have hsum : ∀ ν, (∑ i, t i • (Pi.single i 1 : ι → ZMod T)) ν = (t ν : ZMod T) := fun ν ↦ by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ZMod.torusSupDist_le_iff]
  intro ν
  rcases hy with rfl | rfl
  · refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := -(t ν : ℤ)) ?_).trans ?_
    · rw [Pi.add_apply, hsum]
      push_cast
      ring
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact ht ν
  · by_cases hν : ν = μ
    · subst hν
      refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := (p : ℤ) - t ν) ?_).trans ?_
      · rw [Pi.add_apply, Pi.add_apply, hsum, Pi.single_eq_same]
        push_cast
        ring
      · have := ht ν
        omega
    · refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := -(t ν : ℤ)) ?_).trans ?_
      · rw [Pi.add_apply, Pi.add_apply, hsum, Pi.single_eq_of_ne hν]
        push_cast
        ring
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
        exact ht ν

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The box gauge read on an equal torus**: the cube gauge condition at the YM3 box policy
(II-16-12, L37155–37157) on `(ℤ/b)^ι` gives it on `(ℤ/a)^ι`, `a = b`, for the field read through
`castLink` and the region read through `castSite`. -/
theorem hasCubeGaugeOn_castLink [DecidableEq ι] {A : Type*} [CStarAlgebra A] {a b : ℕ}
    (h : a = b) {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))}
    {Ξ : Set (ι → ZMod b)} {ξ : ℝ} {side : ℕ} {bd : ℝ}
    {U : LatticeLink (ι → ZMod b) ι → unitary A}
    (hU : HasCubeGaugeOn (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1)) G hG Ξ ξ side
      bd U) :
    HasCubeGaugeOn (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1)) G hG
      (castSite ι a b ⁻¹' Ξ) ξ side bd (fun l ↦ U (castLink a b l)) := by
  subst h
  have e1 : castSite ι a a = id := funext (castSite_self a)
  have e2 : (fun l ↦ U (castLink a a l)) = U := funext fun l ↦ by rw [castLink_self]
  rw [e1, Set.preimage_id, e2]
  exact hU

omit [Fintype ι] in
/-- The corner of the block of `s`, shifted by a block side along `μ`, lies in the block of
`s + e_μ` (`towerIndex_add_single_pow`). -/
theorem towerIndex_towerCorner_add_single {m j : ℕ} (s : ι → ZMod (towerSize L N m)) (μ : ι) :
    towerIndex L N (m + j) m (towerCorner L N (m + j) m s +
      Pi.single μ ((L ^ j : ℕ) : ZMod (towerSize L N (m + j)))) = s + Pi.single μ 1 := by
  have e := towerIndex_add_single_pow (L := L) (N := N) (Nat.le_add_right m j)
    (towerCorner L N (m + j) m s) μ
  rwa [Nat.add_sub_cancel_left, towerIndex_towerCorner (Nat.le_add_right m j)] at e

omit [NeZero L] [NeZero N] in
/-- The transport of a form along `a = b` keeps its sup norm. -/
theorem norm_cast_form {n : Type*} [Fintype n] [DecidableEq n] {a b : ℕ} [NeZero a] [NeZero b]
    (h : a = b) (f : Form ι n (ι → ZMod a)) :
    ‖cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) h) f‖ = ‖f‖ := by
  subst h
  rfl
end Box

/-! ### The tops of a maximal tower -/

section Tops

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **Separation at sup distance** (lem:small-system-averages, proof L19495–19497: "Every site of
`𝖸_c` is within sup distance `3ξ_n/2` of `y₀`. Since `𝗀 ≥ L²`, separation puts these sites in
`Ω_{n-1}`"; the maximal tower, L37666–37670): on the depth-`k` maximal tower over `Ξ`, if `x′` lies
over a top `y` of level `i < k` (`levelSites`, YM3's `Λ_{k-i}`), every bare site `x` with
`d(x′, x) L ≤ R₁ 𝔐 L^{k-i}` lies in `Ξ`: the admission of the stage `k - i` puts it in
`Ω_{k-i-1} ⊆ Ω₀ = Ξ`. -/
theorem mem_of_torusSupDist_le_of_mem_levelSites {k 𝔐 R₁ : ℕ}
    (Ξ : Finset (ι → ZMod (towerSize L N k))) {i : ℕ} (hi : i < k)
    {y : ι → ZMod (towerSize L N i)}
    (hy : y ∈ levelSites L N k (maximalTower L 𝔐 R₁ N k Ξ) i)
    {x' x : ι → ZMod (towerSize L N k)} (hx' : towerIndex L N k i x' = y)
    (hd : ZMod.torusSupDist x' x * L ≤ R₁ * 𝔐 * L ^ (k - i)) : x ∈ Ξ := by
  classical
  obtain ⟨t, rfl, htk⟩ : ∃ t, i = k - (t + 1) ∧ t + 1 ≤ k := ⟨k - i - 1, by omega, by omega⟩
  have hkt : k - (k - (t + 1)) = t + 1 := by omega
  obtain ⟨x₀, hx₀, hx₀y⟩ := Finset.mem_image.1 hy
  obtain ⟨-, hlay⟩ := Finset.mem_filter.1 hx₀
  have hx₀t : x₀ ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 Ξ (t + 1) := by
    have hm : x₀ ∈ maximalTower L 𝔐 R₁ N k Ξ (t + 1) :=
      Multiscale.mem_of_le_layer (fun j _ _ ↦ maximalTower_succ_subset L 𝔐 R₁ N k Ξ j)
        (by omega) (hlay ▸ (show t + 1 ≤ k - (k - (t + 1)) by omega))
    simpa only [maximalTower, truncatedDomains, htk, ↓reduceIte] using hm
  have hsub (s : ℕ) : ruleTower TowerRule.one L 𝔐 R₁ 0 0 Ξ s ⊆ Ξ := by
    induction s with
    | zero => exact subset_rfl
    | succ s ih => exact (ruleTower_succ_subset TowerRule.one L 𝔐 R₁ 0 0 _ s).trans ih
  have hcube : ∀ ν, (x' ν).val / (TowerRule.one.cubeSide 𝔐 0 * L ^ (0 + t + 1)) =
      (x₀ ν).val / (TowerRule.one.cubeSide 𝔐 0 * L ^ (0 + t + 1)) := by
    intro ν
    have e := congrArg ZMod.val (congrFun (hx'.trans hx₀y.symm) ν)
    rw [val_towerIndex (by omega), val_towerIndex (by omega), hkt] at e
    refine div_eq_div_of_dvd ?_ e
    rw [zero_add]
    exact dvd_mul_left _ _
  refine hsub t ?_
  by_contra hnot
  have hadm := ((mem_ruleTower_succ.1 hx₀t).2 x' hcube).2 _ hnot
  simp only [TowerRule.Admits, zero_add] at hadm
  rw [hkt, pow_succ'] at hd
  have hd' : ZMod.torusSupDist x' x ≤ R₁ * 𝔐 * L ^ t := by
    refine Nat.le_of_mul_le_mul_right ?_ (NeZero.pos L)
    calc ZMod.torusSupDist x' x * L ≤ R₁ * 𝔐 * (L * L ^ t) := hd
      _ = R₁ * 𝔐 * L ^ t * L := by ring
  omega


/-- **The bare sites over a top and over its neighbour lie in the region** (lem:small-system-
averages, proof, L19492–19501: "Every site of `𝖸_c` is within sup distance `3ξ_n/2` of `y₀`.
Since `𝗀 ≥ L²`, separation puts these sites in `Ω_{n-1}`"; the maximal tower, L37666–37670): on
the depth-`k` maximal tower over a region `Ξ` of bare sites with `R₁ 𝔐 ≥ L`, a top `y` of level
`i < k` (YM3's `Λ_{k-i}`, `levelSites`) and a direction `μ`, every bare site over `y` or over
`y + e_μ` lies in `Ξ`. A site `x₀` of layer `k - i = t + 1` over `y` lies in the stage `t + 1`;
the bare sites over `y` lie in its `𝔐`-cube, hence in `Ω_t`; a site over `y + e_μ` is within
`L^{t+1} ≤ R₁ 𝔐 L^t` of a site over `y` (`exists_towerIndex_eq_torusSupDist_le`), hence in `Ω_t`
by the admission of the stage `t + 1`; and `Ω_t ⊆ Ω₀ = Ξ`. -/
theorem mem_of_towerIndex_eq_of_mem_levelSites {k 𝔐 R₁ : ℕ} (hR : L ≤ R₁ * 𝔐)
    (Ξ : Finset (ι → ZMod (towerSize L N k))) {i : ℕ} (hi : i < k)
    {y : ι → ZMod (towerSize L N i)}
    (hy : y ∈ levelSites L N k (maximalTower L 𝔐 R₁ N k Ξ) i) (μ : ι)
    {x : ι → ZMod (towerSize L N k)}
    (hx : towerIndex L N k i x = y ∨ towerIndex L N k i x = y + Pi.single μ 1) : x ∈ Ξ := by
  obtain ⟨t, rfl, htk⟩ : ∃ t, i = k - (t + 1) ∧ t + 1 ≤ k := ⟨k - i - 1, by omega, by omega⟩
  have hkt : k - (k - (t + 1)) = t + 1 := by omega
  rcases hx with hx | hx
  · refine mem_of_torusSupDist_le_of_mem_levelSites Ξ hi hy hx ?_
    rw [ZMod.torusSupDist_self, zero_mul]
    exact Nat.zero_le _
  · obtain ⟨x₁, hx₁, hd⟩ := exists_towerIndex_eq_torusSupDist_le (L := L) (N := N) (K := k)
      (k := t) (by omega) (θ := y) (Or.inr (Or.inl rfl)) hx
    refine mem_of_torusSupDist_le_of_mem_levelSites Ξ hi hy hx₁ ?_
    rw [hkt]
    calc ZMod.torusSupDist x₁ x * L ≤ L ^ (t + 1) * L := Nat.mul_le_mul_right _ hd
      _ ≤ L ^ (t + 1) * (R₁ * 𝔐) := Nat.mul_le_mul_left _ hR
      _ = R₁ * 𝔐 * L ^ (t + 1) := by ring

end Tops

/-- **Witness of the small-system radius** `a_w ≤ ε₀ = min {1/8, c_av/(2L)}` (L19405–19408): a
positive radius below `1/8` and `c_av/(2L)` exists (`flatAveragingRadius_pos`). -/
theorem exists_smallSystemRadius {d : ℕ} (hd : 0 < d) (L : ℕ) [NeZero L] :
    ∃ aw : ℝ, 0 < aw ∧ aw ≤ 1 / 8 ∧ aw ≤ flatAveragingRadius d L / (2 * L) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have := flatAveragingRadius_pos hd L
  exact ⟨min (1 / 8) (flatAveragingRadius d L / (2 * L)), lt_min (by norm_num) (by positivity),
    min_le_left _ _, min_le_right _ _⟩


/-! ### The Gaussian coefficients under conjugation -/

/-- **Connected coefficients commute with additive maps** (the inclusion–exclusion
`a_S = ∑_{T ⊆ S} (-1)^{#S - #T} g_T`, L37702–37705; "The connected coefficient sum uses the same
subsets and signs", L42408–42409): if `g′_T = φ (g_T)` for every `T ⊆ S`, then `a′_S = φ a_S`. -/
theorem connectedCoefficient_map_of_subset {C E E' : Type*} [DecidableEq C] [AddCommGroup E]
    [AddCommGroup E']
    {g : Finset C → E} {g' : Finset C → E'} (φ : E →+ E') {S : Finset C}
    (h : ∀ T ⊆ S, g' T = φ (g T)) :
    connectedCoefficient g' S = φ (connectedCoefficient g S) := by
  classical
  unfold connectedCoefficient normalizerDifference
  rw [map_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [map_zsmul, h T (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1)]

/-- **The level-`k` pair of the conjugate triple is the conjugate pair** (II-38-12,
L37526–37531): `p_k(P^𝔠) = 𝔠(p_k(P))` (`triplePair_tripleConj`,
`pairAtPreviousLevel_configPairConj`). -/
theorem stepPair_tripleConj {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] (D : ConstructionData ι n) (k : ℕ) {X : Type*} [AddCommGroup X]
    (P : Triple ι n X) : stepPair D k (tripleConj P) = configPairConj (stepPair D k P) := by
  rw [stepPair, stepPair, triplePair_tripleConj, pairAtPreviousLevel_configPairConj]

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) [NeZero D.L]
  {N K : ℕ} [NeZero N]

open Classical in
/-- **The complex iterates at the tops of the maximal towers read by the normalizer are defined
on the simple domain** (lem:small-system-averages, L19456, proof L19518–19525; the domain premise
`Q′` of `normalizerPointed_succ_tripleConj_of_mem_simpleDomain`; `d = 3`, `G = SU(2)`, `L ≥ 2`,
`N ≥ 3`, `k < K`, `R₁ 𝔐 ≥ L`): for `P ∈ 𝒬_{k+1}(X; b₀, b₁, c₀)` with `b₀ ≤ a_plain`,
`b₁ ≤ c_plain`, a bare region `Ξ` inside `X` (the normalizer's `Y ⊆ X` or a grain region), a top
`y` of the maximal tower over `Ξ` (`TopIndex`) and every direction `μ`, the complex iterate of the
bare field from the bare level is defined at the full-frame link `⟨y, y + e_μ⟩`: a top of the bare
level reads no average ("At level zero the assertions are immediate"); at a level `i < k` the two
blocks lie in `Ξ`
(`mem_of_towerIndex_eq_of_mem_levelSites`) and `complexLevelAverageDefined_bareField_of_le`
applies at depth `k - i`. -/
theorem finestComplexAverageDefined_tops_of_mem_simpleDomain (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) (hN : 3 ≤ N) {o Bcg b₀ b₁ c₀ : ℝ} {k : ℕ} (hk : k < K)
    (hb₀ : b₀ ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (hb₁ : b₁ ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hR : D.L ≤ D.L ^ D.r₁' * D.𝔐) {X : Region ι D.L N K D.M (k + 1)}
    {Ξ : Finset (BareSite ι D.L N K)}
    (hΞ : ∀ x ∈ Ξ, x ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    (y : TopIndex ι D.L (towerSize D.L N (K - k)) k
      (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k
        (regionalSites D.L N K k Ξ))) (μ : ι) :
    finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k y.1
      (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) ⟨y.2.1, μ⟩ := by
  have hle : (y.1 : ℕ) ≤ k := Nat.le_of_lt_succ y.1.2
  rw [finestComplexAverageDefined, dite_eq_left hle,
    cast_fun_castLink (towerSize_eq_add_sub D.L (towerSize D.L N (K - k)) k hle)]
  rcases eq_or_lt_of_le hle with he | hlt
  · -- a top of the bare level reads no average
    have h0 : ∀ (d : ℕ), d = 0 →
        ∀ W : LatticeLink (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (y.1 + d))) ι →
          (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) D.L (towerSize D.L N (K - k)) y.1 d
          W ⟨y.2.1, μ⟩ := by
      rintro d rfl W
      trivial
    exact h0 _ (by omega) _
  · have hk' : towerSize D.L (towerSize D.L N (K - k)) k = towerSize D.L N K :=
      towerSize_towerSize_sub hk.le
    have hT : towerSize D.L (towerSize D.L N (K - k)) (y.1 + (k - y.1)) = towerSize D.L N K := by
      rw [Nat.add_sub_cancel' hle]
      exact hk'
    have hN' : 3 ≤ towerSize D.L N (K - k) := by
      rw [towerSize_eq]
      exact hN.trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos D.L) _))
    refine complexLevelAverageDefined_bareField_of_le D hd (by simp) hL hb₀ hb₁ hP hN'
      (Nat.sub_le _ _) hT fun x hx ↦ ?_
    have hx' := mem_of_towerIndex_eq_of_mem_levelSites hR _ hlt y.2.2 μ
      (x := castSite ι _ (towerSize D.L (towerSize D.L N (K - k)) k) x)
      (by rw [← towerIndex_castSite_eq hle]; exact hx)
    obtain ⟨x'', hx'', he⟩ := Finset.mem_image.1 hx'
    have e := congrArg (castSite ι _ (towerSize D.L N K)) he
    rw [castSite_castSite hk'.symm, castSite_trans (congrArg _ (Nat.add_sub_cancel' hle))] at e
    rw [← e]
    exact hΞ _ hx''

open Classical in
/-- **The pointed normalizer is conjugation real on the simple domain where the physical
constraints of its regional towers are defined near `0`** (II-44-21, II-44-37, L38453–38457,
L38529–38531, L38573–38579; `d = 3`, odd `L ≥ 2`, `G = SU(2)`, `N ≥ 3`, `k < K`, `R₁ 𝔐 ≥ L`):
`normalizerPointed_succ_tripleConj_of_mem_simpleDomain` with its first domain premise, the
complex iterates at the tops of the maximal towers over the regions `S_N(b) ⊆ Y ⊆ X` (`Q′`),
PROVED on `𝒬_{k+1}(X; b₀, b₁, c₀)`, `b₀, b₁ ≤ a ≤ a_P°`
(`finestComplexAverageDefined_tops_of_mem_simpleDomain`). The remaining premise `hphys` is the
existence of the physical constraint `Q` near `0` on those towers (L19276–19291,
lem:small-system-averages L19456, at the pair in `𝒫_{h,*}(Y)`, II-44-37's proof L38493–38499);
witness `regionalPhysicalConstraint_vacuum`. -/
theorem normalizerPointed_succ_tripleConj_of_physicalConstraint {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {o Bcg a b₀ b₁ c₀ : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K) (ha : 0 < a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    (hR : D.L ≤ D.L ^ D.r₁' * D.𝔐)
    (hphys : ∀ b ∉ levelPivotLinks D.L N K k, ∀ Y ⊆ X,
      normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y →
      ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) 0)) →
            tracelessSubmodule (Fin 2)),
        physicalConstraintDefined D.L (towerSize D.L N (K - k)) k
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))))
          (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) A) :
    normalizerPointed D N K γ Ca δa β (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) (tripleConj P)) =
      conj (normalizerPointed D N K γ Ca δa β (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) P)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hd]; norm_num)
  exact D.normalizerPointed_succ_tripleConj_of_mem_simpleDomain hLo hd hL hN γ Ca δa β ho hB hk ha
    ha₁ ha₂ hac haς hb₀ hb₁ X z g hP hR fun b hb Y hYX hNb ↦
      ⟨fun y ↦ ⟨Classical.arbitrary ι, D.finestComplexAverageDefined_tops_of_mem_simpleDomain hd
        hL hN hk (hb₀.trans ha₁) (hb₁.trans ha₂) hR
        (Ξ := Finset.univ.filter
          (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))
        (fun _ hx ↦ cubeSites_mono _ _ (Finset.coe_subset.2 hYX) (Finset.mem_filter.1 hx).2) hP
        y _⟩, hphys b hb Y hYX hNb⟩

open Classical in
/-- **Witness of the premise `hphys`** of
`normalizerPointed_succ_tripleConj_of_physicalConstraint`: at the vacuum triple `(1, 0, 0)` the
physical constraint is defined near `0` on every regional tower (`regionalLocalMaps_vacuum`). -/
theorem regionalPhysicalConstraint_vacuum [Nonempty ι] (hL : 2 ≤ D.L) {k : ℕ}
    (X : Region ι D.L N K D.M (k + 1)) {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P = (1, 0, 0)) :
    ∀ b ∉ levelPivotLinks D.L N K k, ∀ Y ⊆ X,
      normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y →
      ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) 0)) →
            tracelessSubmodule (Fin 2)),
        physicalConstraintDefined D.L (towerSize D.L N (K - k)) k
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))))
          (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) A :=
  fun b hb Y hYX hNb ↦ (D.regionalLocalMaps_vacuum hL X hP b hb Y hYX hNb).2

omit [NeZero N] in
/-- **The straightened iterates of a row of the bare field are defined** (lem:small-system-averages,
proof L19491–19513, the row step at the box gauge of II-16-12 as in II-44-37's proof
L38493–38499; `G = SU(2)`, `L ≥ 2`): let `P ∈ 𝒬_{k+1}(Ξ; b₀, b₁, c₀)` with
`𝔬 L M B^{(cg)} b₀ ≤ a_w`, `b₁ ≤ a_w`, `a_w ≤ min {1/8, c_av/(2L)}`, and read the bare torus as
the level `i + j` of a tower over `(ℤ/N′)^ι`, `j ≤ k`. If the injective box of side `2L^j - 1` at
the corner of the first block of a level-`i` link `c` lies in `Ξ` and its side is at most
`⌊𝔬 L M L^{k+1}⌋`, then for every form `a` with `L^k ‖a‖_∞ < c_av` the straightened iterates of
`(𝐔, a)`, `𝐔 = e^{iη_{k+1}A′} U`, are defined at `c`: the box gauge `U^w = e^{iη_{k+1}Y}`,
`|Y| < 𝔬 L M B^{(cg)} b₀`, gives `𝐔^w = e^{ib}` on the determining links with
`L^k |b| ≤ 2 (|A′| + |Y|)/L ≤ 4 a_w/L < c_av` (`exists_expUnit_eq_gauge_twisted`), and
`straightenedIterateDefined_of_gaugeTransform_eq_expUnit` applies. -/
theorem straightenedIterateDefined_bareField_of_le (hL : 2 ≤ D.L) {o Bcg b₀ b₁ c₀ aw : ℝ}
    {k : ℕ} {Ξ : Set (BareSite ι D.L N K)} {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ b₀ b₁ c₀)
    (hY : o * D.L * D.M * Bcg * b₀ ≤ aw) (hb₁ : b₁ ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    {N' i j : ℕ} [NeZero N'] (hjk : j ≤ k)
    (hT : towerSize D.L N' (i + j) = towerSize D.L N K)
    (hT2 : 2 * D.L ^ j ≤ towerSize D.L N' (i + j))
    (hside : 2 * D.L ^ j - 1 ≤ ⌊o * D.L * D.M * (D.L : ℝ) ^ (k + 1)⌋₊)
    {c : LatticeLink (ι → ZMod (towerSize D.L N' i)) ι}
    (hbox : ∀ x ∈ latticeBox (Pi.single · 1) (towerCorner D.L N' (i + j) i c.site)
      (2 * D.L ^ j - 1), castSite ι _ (towerSize D.L N K) x ∈ Ξ)
    {a : Form ι (Fin 2) (ι → ZMod (towerSize D.L N' (i + j)))}
    (ha : (D.L : ℝ) ^ k * ‖a‖ < flatAveragingRadius (Fintype.card ι) D.L) :
    straightenedIterateDefined D.L N' i j
      (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) a c := by
  classical
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast NeZero.pos D.L
  have hL2 : (2 : ℝ) ≤ D.L := by exact_mod_cast hL
  obtain ⟨⟨-, hgauge⟩, ⟨htw, -⟩, -, -⟩ := mem_simpleDomain_iff.1 hP
  obtain ⟨u, Yf, hu, hYf, -⟩ := hasCubeGaugeOn_castLink hT hgauge
    (towerCorner D.L N' (i + j) i c.site) (2 * D.L ^ j - 1) hside hbox
  refine straightenedIterateDefined_of_gaugeTransform_eq_expUnit (by simp) hL N' i j k hjk u
    (fun l hl ↦ ?_) ha
  have hP1 : 0 < D.L ^ j := pow_pos (NeZero.pos D.L) _
  have hbl : injectiveBoxInnerLinks (Pi.single · 1) (towerCorner D.L N' (i + j) i c.site)
      (2 * D.L ^ j - 1) l :=
    ⟨isInjectiveBox_of_lt (by omega) _, mem_latticeBox_towerCorner hT2 c.dir hl.1,
      mem_latticeBox_towerCorner hT2 c.dir hl.2⟩
  obtain ⟨hgt, hYn, -⟩ := hYf l hbl
  have hA := htw (castLink _ (towerSize D.L N K) l) (Or.inl (hbox _ hbl.2.1))
  have hdetu (x : ι → ZMod (towerSize D.L N' (i + j))) :
      (u x : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    obtain ⟨v, hv⟩ := hu x
    rw [← hv]
    exact (Matrix.mem_specialUnitaryGroup_iff.1 v.2).2
  have hdet : ((u l.site : Matrix (Fin 2) (Fin 2) ℂ) *
      (Matrix.specialUnitaryGroup.toUnitary (P.1 (castLink _ (towerSize D.L N K) l)) :
        Matrix (Fin 2) (Fin 2) ℂ) *
      star (u (l.target (Pi.single · 1)) : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hdetu, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose, hdetu, star_one, one_mul, mul_one]
    exact (Matrix.mem_specialUnitaryGroup_iff.1 (P.1 (castLink _ (towerSize D.L N K) l)).2).2
  have hη0 : 0 ≤ levelSpacing D.L (k + 1) := (levelSpacing_pos (NeZero.pos D.L) _).le
  have hYn' : ‖Yf l‖ ≤ aw := (le_of_lt hYn).trans hY
  have hAn : ‖P.2.1 (castLink _ (towerSize D.L N K) l)‖ ≤ aw := (le_of_lt hA).trans hb₁
  have hηL : levelSpacing D.L (k + 1) * (D.L : ℝ) ^ k = (D.L : ℝ)⁻¹ := by
    rw [levelSpacing, pow_succ, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
  have hη2 : levelSpacing D.L (k + 1) ≤ 1 / 2 := by
    have h1 : (D.L : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hL0 (by norm_num)]; linarith
    have h2 : levelSpacing D.L (k + 1) ≤ (D.L : ℝ)⁻¹ := by
      rw [← hηL]
      exact le_mul_of_one_le_right hη0 (one_le_pow₀ (by linarith))
    linarith
  have hs : levelSpacing D.L (k + 1) *
      (‖P.2.1 (castLink _ (towerSize D.L N K) l)‖ + ‖Yf l‖) ≤ 1 / 8 := by
    have : ‖P.2.1 (castLink _ (towerSize D.L N K) l)‖ + ‖Yf l‖ ≤ 1 / 4 := by linarith
    nlinarith [norm_nonneg (P.2.1 (castLink _ (towerSize D.L N K) l)), norm_nonneg (Yf l)]
  obtain ⟨b, hb, hbe⟩ := exists_expUnit_eq_gauge_twisted (by simp) (u l.site)
    (u (l.target (Pi.single · 1)))
    (Matrix.specialUnitaryGroup.toUnitary (P.1 (castLink _ (towerSize D.L N K) l))) hdet hη0
    (P.2.1 (castLink _ (towerSize D.L N K) l)) (Yf l) (by rw [← hgt, gaugeTransform_apply]; rfl)
    hs
  refine ⟨b, ?_, ?_⟩
  · have hc0 : 0 < flatAveragingRadius (Fintype.card ι) D.L :=
      lt_of_le_of_lt (by positivity) ha
    have haw0 : 0 ≤ aw := (norm_nonneg _).trans hYn'
    calc (D.L : ℝ) ^ k * ‖b‖
        ≤ (D.L : ℝ) ^ k * (2 * (levelSpacing D.L (k + 1) *
          (‖P.2.1 (castLink _ (towerSize D.L N K) l)‖ + ‖Yf l‖))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * (‖P.2.1 (castLink _ (towerSize D.L N K) l)‖ + ‖Yf l‖) / D.L := by
          rw [mul_left_comm, ← mul_assoc ((D.L : ℝ) ^ k), mul_comm ((D.L : ℝ) ^ k), hηL]
          ring
      _ ≤ 2 * (2 * aw) / D.L := by gcongr; linarith
      _ < flatAveragingRadius (Fintype.card ι) D.L := by
          rw [div_lt_iff₀ hL0]
          rw [le_div_iff₀ (by positivity)] at hawc
          have h1 : 2 * (2 * aw) ≤ aw * (2 * D.L) := by nlinarith
          have h2 : flatAveragingRadius (Fintype.card ι) D.L <
              flatAveragingRadius (Fintype.card ι) D.L * D.L := by nlinarith
          linarith
  · simp only [gaugeTransform_apply, Function.comp_apply, bareField, triplePair, twistedField]
    exact hbe

open Classical in
/-- **The physical constraint of the normalizer's regional towers is defined near `0` on the
simple domain** (II-44-37's proof, L38493–38499: "The simple-domain bounds and the choice of `α_N`
put the level-`k` pair in `𝒫_{h,*}(Y)` for every nonempty coarse `Y ⊂ X`, if `a_N ≤ a_w`. Indeed
the two real-gauge boxes in that definition fit in the boxes of the simple domain";
lem:small-system-averages, L19456, proof L19491–19513, "the proposition below establishes their
existence under its smallness hypothesis", L19289–19291; `d = 3`, `G = SU(2)`, `L ≥ 2`, `N ≥ 3`,
`k < K`): for `P ∈ 𝒬_{k+1}(X; b₀, b₁, c₀)` with `𝔬 L M B^{(cg)} b₀ ≤ a_w`, `b₁ ≤ a_w`,
`a_w ≤ ε₀ = min {1/8, c_av/(2L)}` (L19405–19408), `12 𝔐 ≤ 𝔬 L M` (L37536–37538, L38422–38423)
and `𝗀 = R₁ 𝔐 ≥ L²` (L19496), for every bare region `Ξ` inside `X` (the normalizer's `Y ⊆ X`,
L38493–38499, or a grain region of the Gaussian structure, L37666–37698) every row of the maximal
tower over `Ξ` has defined straightened iterates for `‖A‖_ext < c_av`. A row of level `i < k` has
an end point in `Λ_{k-i}`; its double block lies in the box of side `2L^{k-i} - 1`
(`mem_latticeBox_towerCorner`), whose sites are within `2L^{k-i} - 1 ≤ R₁ 𝔐 L^{k-i-1}` of a site
over that end point, hence in `Ω₀ = Ξ ⊆ X` (`mem_of_torusSupDist_le_of_mem_levelSites`); the side is
at most `2L^k ≤ 𝔬 L M L^{k+1}`, and `straightenedIterateDefined_bareField_of_le` applies. Rows of
the bare level read no average. -/
theorem regionalPhysicalConstraint_of_mem_simpleDomain (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) (hN : 3 ≤ N) {o Bcg b₀ b₁ c₀ aw : ℝ} {k : ℕ} (hk : k < K)
    (h12 : 12 * (D.𝔐 : ℝ) ≤ o * D.L * D.M) (hY : o * D.L * D.M * Bcg * b₀ ≤ aw)
    (hb₁ : b₁ ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    (hR : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐) {X : Region ι D.L N K D.M (k + 1)}
    {Ξ : Finset (BareSite ι D.L N K)}
    (hΞ : ∀ x ∈ Ξ, x ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀) :
    ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
      (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k
        (regionalSites D.L N K k Ξ) 0)) → tracelessSubmodule (Fin 2)),
      physicalConstraintDefined D.L (towerSize D.L N (K - k)) k
        (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k
          (regionalSites D.L N K k Ξ))
        (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) A := by
  classical
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast NeZero.pos D.L
  have hcav : 0 < flatAveragingRadius (Fintype.card ι) D.L :=
    flatAveragingRadius_pos (by rw [hd]; norm_num) D.L
  have hcont : Continuous fun A : ↥(innerBonds (Pi.single · 1)
      (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k
        (regionalSites D.L N K k Ξ) 0)) → tracelessSubmodule (Fin 2) ↦
      ‖innerExtend (Fin 2) (Pi.single · 1) (maximalTower D.L D.𝔐 (D.L ^ D.r₁')
        (towerSize D.L N (K - k)) k (regionalSites D.L N K k Ξ) 0) A‖ :=
    (LinearMap.continuous_of_finiteDimensional _).norm
  filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const
    (by rw [map_zero, norm_zero]; exact hcav)] with A hA
  intro c
  have hle : (c.1 : ℕ) ≤ k := Nat.le_of_lt_succ c.1.2
  rw [cast_fun_castLink (towerSize_eq_add_sub D.L (towerSize D.L N (K - k)) k hle)]
  rcases Nat.lt_or_ge (c.1 : ℕ) k with hlt | hge
  · have hk' : towerSize D.L (towerSize D.L N (K - k)) k = towerSize D.L N K :=
      towerSize_towerSize_sub hk.le
    have hT : towerSize D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)) = towerSize D.L N K :=
      (towerSize_eq_add_sub D.L (towerSize D.L N (K - k)) k hle).symm.trans hk'
    have hN' : 3 ≤ towerSize D.L N (K - k) := by
      rw [towerSize_eq]
      exact hN.trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos D.L) _))
    have hP1 : 0 < D.L ^ (k - c.1) := pow_pos (NeZero.pos D.L) _
    have hT2 :
        2 * D.L ^ (k - c.1) ≤ towerSize D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)) := by
      refine le_of_le_of_eq ?_
        (towerSize_eq (L := D.L) (N := towerSize D.L N (K - k)) ((c.1 : ℕ) + (k - c.1))).symm
      rw [pow_add]
      calc 2 * D.L ^ (k - c.1) ≤ D.L ^ (c.1 : ℕ) * D.L ^ (k - c.1) * 3 := by
            have : 1 ≤ D.L ^ (c.1 : ℕ) := Nat.one_le_pow _ _ (NeZero.pos D.L)
            nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ hN'
    have h𝔐 : (1 : ℝ) ≤ D.𝔐 := by
      rw [ConstructionData.𝔐_eq]
      exact_mod_cast Nat.one_le_pow _ _ (NeZero.pos D.L)
    have hside : 2 * D.L ^ (k - c.1) - 1 ≤ ⌊o * D.L * D.M * (D.L : ℝ) ^ (k + 1)⌋₊ := by
      refine Nat.le_floor ?_
      have h1 : ((2 * D.L ^ (k - c.1) - 1 : ℕ) : ℝ) ≤ 2 * (D.L : ℝ) ^ (k + 1) := by
        have : 2 * D.L ^ (k - c.1) - 1 ≤ 2 * D.L ^ (k + 1) := by
          have := Nat.pow_le_pow_right (NeZero.pos D.L) (show k - c.1 ≤ k + 1 by omega)
          omega
        exact_mod_cast this
      have h2 : 2 * (D.L : ℝ) ^ (k + 1) ≤ o * D.L * D.M * (D.L : ℝ) ^ (k + 1) := by
        have : (2 : ℝ) ≤ o * D.L * D.M := by linarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    have hbox : ∀ x ∈ latticeBox (Pi.single · 1)
        (towerCorner D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)) c.1 c.2.1.site)
        (2 * D.L ^ (k - c.1) - 1), castSite ι _ (towerSize D.L N K) x ∈
          LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X := by
      intro x hx
      obtain ⟨hlev, -, -⟩ := mem_retainedBonds.1 (mem_reducedRows.1 c.2.2).1
      obtain ⟨ref, href, hd'⟩ : ∃ ref : ι → ZMod (towerSize D.L (towerSize D.L N (K - k))
          (c.1 + (k - c.1))),
          towerIndex D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)) c.1 ref ∈
            levelSites D.L (towerSize D.L N (K - k)) k
              (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k
                (regionalSites D.L N K k Ξ)) c.1 ∧
          ZMod.torusSupDist ref x ≤ 2 * D.L ^ (k - c.1) - 1 := by
        rcases hlev with h | h
        · exact ⟨_, by rw [towerIndex_towerCorner (Nat.le_add_right _ _)]; exact h,
            torusSupDist_le_of_mem_latticeBox hx (μ := c.2.1.dir) (p := 0) (Nat.zero_le _)
              (Or.inl rfl)⟩
        · exact ⟨_, by rw [towerIndex_towerCorner_add_single]; exact h,
            torusSupDist_le_of_mem_latticeBox hx (μ := c.2.1.dir) (by omega) (Or.inr rfl)⟩
      have hx' := mem_of_torusSupDist_le_of_mem_levelSites _ hlt
        (x' := castSite ι _ (towerSize D.L (towerSize D.L N (K - k)) k) ref)
        (x := castSite ι _ (towerSize D.L (towerSize D.L N (K - k)) k) x)
        (by rw [← towerIndex_castSite_eq hle]; exact href) rfl (by
          rw [torusSupDist_castSite_of_eq (congrArg _ (Nat.add_sub_cancel' hle))]
          calc ZMod.torusSupDist ref x * D.L ≤ (2 * D.L ^ (k - c.1)) * D.L :=
                Nat.mul_le_mul_right _ (hd'.trans (Nat.sub_le _ _))
            _ = 2 * D.L * D.L ^ (k - c.1) := by ring
            _ ≤ D.L ^ 2 * D.L ^ (k - c.1) := Nat.mul_le_mul_right _ (by nlinarith)
            _ ≤ D.L ^ D.r₁' * D.𝔐 * D.L ^ (k - c.1) := Nat.mul_le_mul_right _ hR)
      obtain ⟨x'', hx'', he⟩ := Finset.mem_image.1 hx'
      have e := congrArg (castSite ι _ (towerSize D.L N K)) he
      rw [castSite_castSite hk'.symm, castSite_trans (congrArg _ (Nat.add_sub_cancel' hle))] at e
      rw [← e]
      exact hΞ _ hx''
    refine straightenedIterateDefined_bareField_of_le D hL hP hY hb₁ haw hawc (Nat.sub_le k c.1)
      hT hT2 hside hbox ?_
    rw [norm_cast_form (towerSize_eq_add_sub D.L (towerSize D.L N (K - k)) k hle), norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (levelSpacing_pos (NeZero.pos D.L) _).le,
      levelSpacing, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact hA
  · have h0 : ∀ (j : ℕ), j = 0 →
        ∀ (U : LatticeLink (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (c.1 + j)))
          ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (a : Form ι (Fin 2)
            (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (c.1 + j)))),
        straightenedIterateDefined D.L (towerSize D.L N (K - k)) c.1 j U a c.2.1 := by
      rintro j rfl U a
      trivial
    exact h0 _ (by omega) _ _

open Classical in
/-- **The pointed normalizer is conjugation real on the normalizer's simple domain** (II-44-37,
L38453–38457, L38529–38531, L38573–38579, on `𝒬^N(X) = 𝒬_t(X; α_N, a_N, a_N)`, II-44-10,
L38427–38433; `d = 3`, odd `L ≥ 2`, `G = SU(2)`, `N ≥ 3`, `k < K`):
`normalizerPointed_succ_tripleConj_of_physicalConstraint` with its premise PROVED
(`regionalPhysicalConstraint_of_mem_simpleDomain`) for `P ∈ 𝒬_{k+1}(X; b₀, b₁, c₀)` at the
construction's `𝔬, B^{(cg)}`, `0 ≤ b₀ ≤ α_N = a_N / max {1, 𝔬 L M B^{(cg)}}`, `b₁ ≤ a_N`,
`b₀, b₁ ≤ a ≤ a_P°`, `a_N ≤ a_w ≤ min {1/8, c_av/(2L)}` ("if `a_N ≤ a_w`", L38495; `a_w` chosen at
L37521, L37953–37955; `ε₀`, L19405–19408), `12 𝔐 ≤ 𝔬 L M` (L38422) and `R₁ 𝔐 ≥ L²`. -/
theorem normalizerPointed_succ_tripleConj_of_normalizerRadius {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {a b₀ b₁ c₀ aw : ℝ} (ho : 0 ≤ D.boxRatio) (hB : 0 ≤ D.cubeGaugeBound) {k : ℕ} (hk : k < K)
    (ha : 0 < a) (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (hb₀0 : 0 ≤ b₀) (hb₀N : b₀ ≤ D.normalizerCurvatureRadius)
    (hb₁N : b₁ ≤ D.normalizerRadius) (hNw : D.normalizerRadius ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    (h12 : 12 * (D.𝔐 : ℝ) ≤ D.boxRatio * D.L * D.M) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D D.boxRatio D.cubeGaugeBound N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    (hR : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐) :
    normalizerPointed D N K γ Ca δa β (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) (tripleConj P)) =
      conj (normalizerPointed D N K γ Ca δa β (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) P)) := by
  have hm : 0 ≤ D.boxRatio * D.L * D.M * D.cubeGaugeBound := by positivity
  have hmax : 0 < max 1 (D.boxRatio * D.L * D.M * D.cubeGaugeBound) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hN0 : 0 ≤ D.normalizerRadius := by
    have h := hb₀0.trans hb₀N
    rw [normalizerCurvatureRadius, le_div_iff₀ hmax, zero_mul] at h
    exact h
  have hY : D.boxRatio * D.L * D.M * D.cubeGaugeBound * b₀ ≤ aw := by
    refine le_trans ?_ hNw
    calc D.boxRatio * D.L * D.M * D.cubeGaugeBound * b₀
        ≤ D.boxRatio * D.L * D.M * D.cubeGaugeBound * D.normalizerCurvatureRadius :=
          mul_le_mul_of_nonneg_left hb₀N hm
      _ ≤ max 1 (D.boxRatio * D.L * D.M * D.cubeGaugeBound) * D.normalizerCurvatureRadius :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (div_nonneg hN0 hmax.le)
      _ = D.normalizerRadius := by
          rw [normalizerCurvatureRadius, mul_div_cancel₀ _ hmax.ne']
  have hR' : D.L ≤ D.L ^ D.r₁' * D.𝔐 :=
    (Nat.le_self_pow (by norm_num) D.L).trans hR
  exact D.normalizerPointed_succ_tripleConj_of_physicalConstraint hLo hd hL hN γ Ca δa β ho hB hk
    ha ha₁ ha₂ hac haς hb₀ hb₁ X z g hP hR' fun _ _ Y hYX _ ↦
      D.regionalPhysicalConstraint_of_mem_simpleDomain hd hL hN hk h12 hY (hb₁N.trans hNw) haw
        hawc hR (Ξ := Finset.univ.filter
          (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))
        (fun _ hx ↦ cubeSites_mono _ _ (Finset.coe_subset.2 hYX) (Finset.mem_filter.1 hx).2) hP


open Classical in
/-- **The grain forms are conjugation real on the simple domain** (L42403–42416: "Its covariance
follows through the construction … Complex conjugation is the identical calculation with the
antilinear map `A ↦ A^*` and conjugated parameters"; the regional forms `g_Y` of the grain regions,
L37666–37698, at the level-`k` pair `p_k(P)` of II-38-12; `d = 3`, odd `L ≥ 2`, `G = SU(2)`,
`N ≥ 3`, `k < K`): for `P ∈ 𝒬_{k+1}(X; b₀, b₁, c₀)`, `b₀, b₁ ≤ a ≤ a_P°`,
`𝔬 L M B^{(cg)} b₀, b₁ ≤ a_w ≤ min {1/8, c_av/(2L)}`, `12 𝔐 ≤ 𝔬 L M`, `R₁ 𝔐 ≥ L²` and a grain
region `S` whose sites lie in `X`, `g_S(p_k(P^𝔠)) = conj g_S(p_k(P))` entrywise:
`regionalFormMatrix_configPairConj_of_det` with its three local-map premises PROVED on the simple
domain for the maximal tower over `S` (`finestComplexAverageDefined_tops_of_mem_simpleDomain`,
`regionalPhysicalConstraint_of_mem_simpleDomain`, `regionalRead_domain`). -/
theorem grainForm_stepPair_tripleConj_of_mem_simpleDomain {κ : Type*}
    (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {o Bcg a b₀ b₁ c₀ aw : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K)
    (ha : 0 < a) (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (h12 : 12 * (D.𝔐 : ℝ) ≤ o * D.L * D.M)
    (hY : o * D.L * D.M * Bcg * b₀ ≤ aw) (hb₁w : b₁ ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    (hR : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐) {X : Region ι D.L N K D.M (k + 1)}
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)] {S : Region ι D.L N K D.w k}
    (hS : ∀ x ∈ regionSites D.L N K D.w k S,
      x ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) :
    grainForm D N K k β (stepPair D k (tripleConj P)) S =
      (grainForm D N K k β (stepPair D k P) S).map (starRingEnd ℂ) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hd]; norm_num)
  have hR' : D.L ≤ D.L ^ D.r₁' * D.𝔐 := (Nat.le_self_pow (by norm_num) D.L).trans hR
  have hconj := regionalFormMatrix_configPairConj_of_det (L := D.L) (N := N) (K := K) β k D.𝔐
    (D.L ^ D.r₁') (regionSites D.L N K D.w k S) (Q := stepPair D k P)
    (det_coe_triplePair_fst _ P)
    (fun y ↦ ⟨Classical.arbitrary ι, D.finestComplexAverageDefined_tops_of_mem_simpleDomain hd
      hL hN hk (hb₀.trans ha₁) (hb₁.trans ha₂) hR' hS hP y _⟩)
    (D.regionalPhysicalConstraint_of_mem_simpleDomain hd hL hN hk h12 hY hb₁w haw hawc hR hS hP)
    (fun c hc ↦ D.regionalRead_domain hLo hd hL hN ho hB hk ha ha₁ ha₂ hac haς hb₀ hb₁ hR' hS hP
      hc)
  rw [stepPair_tripleConj]
  funext i j
  simp only [grainForm, Matrix.map_apply]
  split_ifs with h
  · rw [hconj, Matrix.map_apply]
  · simp

open Classical in
/-- **The connected coefficients are conjugation real on the simple domain** (L42408–42413:
"The connected coefficient sum uses the same subsets and signs … both coefficient families … have
the required conjugation rule"; `a_S`, L37702–37705): under the hypotheses of
`grainForm_stepPair_tripleConj_of_mem_simpleDomain`, for a grain region `S` whose sites lie in
`X`, `a_S(p_k(P^𝔠)) = conj a_S(p_k(P))` entrywise (every `T ⊆ S` has its sites in `X`). -/
theorem connectedForm_stepPair_tripleConj_of_mem_simpleDomain {κ : Type*}
    (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {o Bcg a b₀ b₁ c₀ aw : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K)
    (ha : 0 < a) (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (h12 : 12 * (D.𝔐 : ℝ) ≤ o * D.L * D.M)
    (hY : o * D.L * D.M * Bcg * b₀ ≤ aw) (hb₁w : b₁ ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    (hR : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐) {X : Region ι D.L N K D.M (k + 1)}
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)] {S : Region ι D.L N K D.w k}
    (hS : ∀ x ∈ regionSites D.L N K D.w k S,
      x ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) :
    connectedForm D N K k β (stepPair D k (tripleConj P)) S =
      (connectedForm D N K k β (stepPair D k P) S).map (starRingEnd ℂ) :=
  connectedCoefficient_map_of_subset (AddMonoidHom.mapMatrix (starRingEnd ℂ).toAddMonoidHom)
    fun T hT ↦ D.grainForm_stepPair_tripleConj_of_mem_simpleDomain hLo hd hL hN β ho hB hk ha
      ha₁ ha₂ hac haς hb₀ hb₁ h12 hY hb₁w haw hawc hR hP fun x hx ↦ hS x (by
        rw [regionSites, Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, cubeSites_mono _ _ (Finset.coe_subset.2 hT) hx.2⟩)


end ConstructionData

end LatticeGauge.LargeField
