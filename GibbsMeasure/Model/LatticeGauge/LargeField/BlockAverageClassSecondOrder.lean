/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassBound
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto
public import GibbsMeasure.Mathlib.Analysis.Analytic.SecondOrderAt
public import GibbsMeasure.Mathlib.Analysis.Analytic.LagrangeMultiplier

/-!
# The one-step expansion of a member of `IsBlockAverage` to second order, uniformly in the torus

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, proof of
Proposition 1, (47): the coarse link of the average of a small field `exp (i Z)` is
`1 + i Q Z + O(|Z|²)`, `Q` the linear part. For every member `𝓐` of `IsBlockAverage` (a variable)
the constant of `O(|Z|²)` is uniform over all tori of side at least `M₀`; no quantitative field of
the class is used.

* `pathGens_add_map`: the generators along the image of a path under an affine map are those of the
  pulled-back field (the generator twin of `pathHolonomy_add_map`).
* `linearAverageC_eq_of_pullback`, `linearAverageC_apply_congr_of_doubleBlockLinks`: the linear
  part `linearAverageC` (the linearisation of CMP 109 (0.4)) has the two fields `pattern` and
  `congr` of the class itself, on every torus.
* `apply_eq_of_box_of_congr_of_pattern`: **the finite pattern of any rule with `congr` and
  `pattern`** (the proof of `IsBlockAverage.apply_eq_of_box` for a family of maps with values in
  any type); `linearAverageC_eq_of_box`: its instance at `linearAverageC`.
* `IsBlockAverage.exists_uniform_secondOrder`: **the uniform second-order one-step expansion**:
  there are `C ≥ 0`, `r > 0` such that on every torus of side at least `M₀`, if `U = exp (i Z)` on
  the double block of `c` with `Z` traceless Hermitian, `‖Z‖ ≤ ϖ < r` there, then
  `𝓐 U c = exp (i g)` with `‖g - Q Z c‖ ≤ C ϖ²`. The constants come from the germ of `analytic` on
  ONE torus `M₁ = max M₀ 3` (`AnalyticAt.exists_norm_sub_sub_fderiv_le_sq`; the derivative at `0` is
  `Q` by the line clause, `fderiv_apply_eq_of_hasDerivAt_real_line`), carried to every torus by the
  finite pattern of `𝓐` and of `Q`.
* `IsBlockAverage.exists_uniform_secondOrder_specialUnitaryField` (witness): the premises hold for
  every small traceless Hermitian field `Z` and `U = exp (i Z)`.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-! ### Generators along an affine image of a path -/

section Affine

variable {ι X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [CStarAlgebra A]

/-- **The generators along the image of a path under an affine map** `x ↦ y + φ x`, `φ` additive
with `φ (e μ) = e' μ`, are the generators of the pulled-back field along the path. -/
theorem pathGens_add_map {e : ι → X} {e' : ι → Y} (φ : X →+ Y) (hφ : ∀ μ, φ (e μ) = e' μ)
    (y : Y) (h : LatticeLink Y ι → A) (x : X) (w : List (ι × Bool)) :
    pathGens e' h (y + φ x) w = pathGens e (fun l ↦ h ⟨y + φ l.site, l.dir⟩) x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathGens_cons, pathGens_cons]
    have ht : stepTarget e' (y + φ x) s = y + φ (stepTarget e x s) := by
      unfold stepTarget
      split_ifs <;> simp [map_add, map_sub, hφ, add_assoc, add_sub_assoc]
    have hs : stepGen e' h (y + φ x) s = stepGen e (fun l ↦ h ⟨y + φ l.site, l.dir⟩) x s := by
      unfold stepGen
      split_ifs <;> simp [map_sub, hφ, add_sub_assoc]
    rw [ht, hs, ih]

end Affine

/-! ### The linear part has the fields `congr` and `pattern` -/

section Linear

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L : ℕ}

omit [Fintype ι] in
/-- The generators from a block centre are those of the pull-back of the field to `ℤ^ι`. -/
theorem pathGens_torusBlockCenter_eq_pullback {M : ℕ}
    (h : LatticeLink (ι → ZMod (L * M)) ι → A) (z : ι → ZMod M) (w : List (ι × Bool)) :
    pathGens (Pi.single · 1) h (torusBlockCenter L M z) w =
      pathGens (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
        (fun l ↦ h ⟨torusBlockCenter L M z + ZMod.torusCast (L * M) l.site, l.dir⟩) 0 w := by
  have e := pathGens_add_map (A := A) (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ))
    (e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (L * M))) (ZMod.torusCast (L * M))
    (fun μ ↦ ZMod.torusCast_single (L * M) μ) (torusBlockCenter L M z) h 0 w
  rwa [map_zero, add_zero] at e

/-- **The field `pattern` of the linear part**: two fields with the same pull-back to `ℤ^ι` from
the block centres of `c` and `c'` (same direction) have the same linearised average
`linearAverageC` on `c` and `c'`, on tori of any sides. -/
theorem linearAverageC_eq_of_pullback {M M' : ℕ} (h : LatticeLink (ι → ZMod (L * M)) ι → A)
    (h' : LatticeLink (ι → ZMod (L * M')) ι → A) (c : LatticeLink (ι → ZMod M) ι)
    (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (hpull : ∀ l : LatticeLink (ι → ℤ) ι,
      h ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
        h' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) :
    linearAverageC L M h c = linearAverageC L M' h' c' := by
  have key : ∀ w, pathGens (Pi.single · 1) h (torusBlockCenter L M c.site) w =
      pathGens (Pi.single · 1) h' (torusBlockCenter L M' c'.site) w := fun w ↦ by
    rw [pathGens_torusBlockCenter_eq_pullback, pathGens_torusBlockCenter_eq_pullback]
    exact congrArg (fun V ↦ pathGens (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) V 0 w) (funext hpull)
  simp only [linearAverageC, key, hdir]

/-- **The field `congr` of the linear part**: the linearised average on `c` reads only the links
of the double block of `c` (`linearAverageC_apply_congr`,
`torusBlockIndex_mem_of_mem_blockAverageReadLinks`). -/
theorem linearAverageC_apply_congr_of_doubleBlockLinks [NeZero L] {M : ℕ} [NeZero M]
    {h h' : LatticeLink (ι → ZMod (L * M)) ι → A} {c : LatticeLink (ι → ZMod M) ι}
    (hh : ∀ l ∈ doubleBlockLinks L M c, h l = h' l) :
    linearAverageC L M h c = linearAverageC L M h' c :=
  linearAverageC_apply_congr fun l hl ↦ hh l (by
    have := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
    simpa [LargeField.doubleBlockLinks] using this)

end Linear

/-! ### The finite pattern of a rule with `congr` and `pattern` -/

section Pattern

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- **A rule with `pattern` is unchanged by periodic extension** (`apply_eq_apply_comp_castHom` for
a family of maps with values in any type). -/
theorem apply_eq_apply_comp_castHom_of_pattern {X Y : Type*}
    (F : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → X) → LatticeLink (ι → ZMod M) ι → Y)
    {M₀ : ℕ}
    (hpattern : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], M₀ ≤ M → M₀ ≤ M' →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → X) (U' : LatticeLink (ι → ZMod (L * M')) ι → X)
        (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι), c.dir = c'.dir →
      (∀ l : LatticeLink (ι → ℤ) ι,
        U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
          U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) →
      F M U c = F M' U' c')
    {P K : ℕ} [NeZero P] [NeZero K] (hP : M₀ ≤ P) (hK : M₀ ≤ K) (hPK : P ∣ K)
    (V : LatticeLink (ι → ZMod (L * P)) ι → X) (c : LatticeLink (ι → ZMod P) ι) :
    F P V c = F K (fun l ↦ V ⟨fun ν ↦ ZMod.castHom (Nat.mul_dvd_mul_left L hPK) (ZMod (L * P))
      (l.site ν), l.dir⟩) ⟨fun ν ↦ ((c.site ν).val : ZMod K), c.dir⟩ :=
  hpattern P K hP hK V _ c _ rfl fun l ↦ congrArg V (LatticeLink.ext
    (castHom_torusBlockCenter_add_torusCast hPK (NeZero.ne K) c.site l.site).symm rfl)

/-- **The finite pattern of a rule with `congr` and `pattern`** (the proof of
`IsBlockAverage.apply_eq_of_box`, for any family `F` of maps with values in any type): on tori of
side at least `M₀`, two fields that agree, read from the centres of the blocks of `c` and `c'`
(same direction), on the links of the box `[-⌊L/2⌋, L - ⌊L/2⌋ - 1]^ι` extended by `L` along the
direction, have the same value of `F` on `c` and `c'`. -/
theorem apply_eq_of_box_of_congr_of_pattern {X Y : Type*}
    (F : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → X) → LatticeLink (ι → ZMod M) ι → Y)
    {M₀ : ℕ}
    (hcongr : ∀ (M : ℕ) [NeZero M] (U U' : LatticeLink (ι → ZMod (L * M)) ι → X)
      (c : LatticeLink (ι → ZMod M) ι),
      (∀ l ∈ doubleBlockLinks L M c, U l = U' l) → F M U c = F M U' c)
    (hpattern : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], M₀ ≤ M → M₀ ≤ M' →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → X) (U' : LatticeLink (ι → ZMod (L * M')) ι → X)
        (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι), c.dir = c'.dir →
      (∀ l : LatticeLink (ι → ℤ) ι,
        U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
          U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) →
      F M U c = F M' U' c')
    {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M₀ ≤ M) (hM' : M₀ ≤ M')
    (U : LatticeLink (ι → ZMod (L * M)) ι → X) (U' : LatticeLink (ι → ZMod (L * M')) ι → X)
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (h : ∀ (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ =
        U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') v, ν⟩) :
    F M U c = F M' U' c' := by
  have hMp := NeZero.pos M
  have hM'p := NeZero.pos M'
  have hMK : M ∣ 3 * M * M' := ⟨3 * M', by ring⟩
  have hM'K : M' ∣ 3 * M * M' := ⟨3 * M, by ring⟩
  have hK0 : 3 * M * M' ≠ 0 := by positivity
  have : NeZero (3 * M * M') := ⟨hK0⟩
  have hK3 : 3 ≤ 3 * M * M' := by nlinarith
  have hKM : M₀ ≤ 3 * M * M' := hM.trans (Nat.le_of_dvd (by omega) hMK)
  rw [apply_eq_apply_comp_castHom_of_pattern F hpattern hM hKM hMK U c,
    apply_eq_apply_comp_castHom_of_pattern F hpattern hM' hKM hM'K U' c']
  set c₁ : LatticeLink (ι → ZMod (3 * M * M')) ι := ⟨fun ν ↦ ((c.site ν).val : ZMod _), c.dir⟩
    with hc₁
  set c₂ : LatticeLink (ι → ZMod (3 * M * M')) ι := ⟨fun ν ↦ ((c'.site ν).val : ZMod _), c'.dir⟩
    with hc₂
  set t := torusBlockCenter L (3 * M * M') c₂.site - torusBlockCenter L (3 * M * M') c₁.site
    with ht
  set U₂ := fun l : LatticeLink (ι → ZMod (L * (3 * M * M'))) ι ↦
    U' ⟨fun ν ↦ ZMod.castHom (Nat.mul_dvd_mul_left L hM'K) (ZMod (L * M')) (l.site ν), l.dir⟩
    with hU₂
  have e₃ : F (3 * M * M') (fun l ↦ U₂ ⟨l.site + t, l.dir⟩) c₁ = F (3 * M * M') U₂ c₂ :=
    hpattern _ _ hKM hKM _ _ c₁ c₂ hdir fun l ↦ congrArg U₂ (LatticeLink.ext (by
      simp only [ht]
      abel) rfl)
  rw [← e₃]
  refine hcongr _ _ _ c₁ fun l hl ↦ ?_
  obtain ⟨m, hm, hm', hml⟩ := exists_lift_of_mem_doubleBlockLinks hK3 hl
  have hv := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hm
  have hv' := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hm'
  rw [add_sub_right_comm] at hv'
  have hsite : l.site = torusBlockCenter L (3 * M * M') c₁.site +
      ZMod.torusCast (L * (3 * M * M')) (m - blockCentreLift L c₁.site) := by
    rw [map_sub, torusCast_blockCentreLift, ← hml]
    abel
  have key := h (m - blockCentreLift L c₁.site) l.dir hv hv'
  have e₁ := castHom_torusBlockCenter_add_torusCast (L := L) hMK hK0 c.site
    (m - blockCentreLift L c₁.site)
  have e₂ := castHom_torusBlockCenter_add_torusCast (L := L) hM'K hK0 c'.site
    (m - blockCentreLift L c₁.site)
  have hsite' : l.site + t = torusBlockCenter L (3 * M * M') c₂.site +
      ZMod.torusCast (L * (3 * M * M')) (m - blockCentreLift L c₁.site) := by
    rw [hsite, ht]
    abel
  change U ⟨fun ν ↦ _, l.dir⟩ = U' ⟨fun ν ↦ _, l.dir⟩
  rw [hsite']
  conv_lhs => rw [hsite]
  rw [e₁, e₂]
  exact key

variable {A : Type*} [CStarAlgebra A]

/-- **The finite pattern of the linear part**: on tori of any sides, two fields that agree, read
from the centres of the blocks of `c` and `c'` (same direction), on the links of the box of the
pair of blocks, have the same linearised average `linearAverageC` on `c` and `c'`. -/
theorem linearAverageC_eq_of_box {M M' : ℕ} [NeZero M] [NeZero M']
    (h : LatticeLink (ι → ZMod (L * M)) ι → A) (h' : LatticeLink (ι → ZMod (L * M')) ι → A)
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (hbox : ∀ (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      h ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ =
        h' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') v, ν⟩) :
    linearAverageC L M h c = linearAverageC L M' h' c' :=
  apply_eq_of_box_of_congr_of_pattern (fun M h c ↦ linearAverageC L M h c) (M₀ := 0)
    (fun _ _ _ _ _ hh ↦ linearAverageC_apply_congr_of_doubleBlockLinks hh)
    (fun _ _ _ _ _ _ U U' c c' hdir hp ↦ linearAverageC_eq_of_pullback U U' c c' hdir hp)
    (Nat.zero_le M) (Nat.zero_le M') h h' c c' hdir hbox

end Pattern

/-! ### The uniform second-order one-step expansion -/

section SecondOrder

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **The uniform second-order one-step expansion of a member** (CMP 98 (47) for a variable
average, uniformly in the torus): there are `C ≥ 0` and `r > 0` such that on every torus of side
at least `M₀`, if the field `U` is `exp (i Z)` on the double block of the coarse link `c`, with
`Z` traceless Hermitian and `‖Z‖ ≤ ϖ < r` there, then the average on `c` is `exp (i g)` with
`‖g - Q Z c‖ ≤ C ϖ²`, `Q = linearAverageC`. The constants come from the germ of `analytic` on ONE
torus `M₁ = max M₀ 3` (second-order Taylor bound at `0`, the derivative there being `Q` by the line
clause); `Z` is carried to that torus on the double block of `⟨0, c.dir⟩` (zero elsewhere), and the
average and `Q` are both carried back by their finite patterns (`apply_eq_of_box`,
`linearAverageC_eq_of_box`). No quantitative field is used. -/
theorem IsBlockAverage.exists_uniform_secondOrder
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (c : LatticeLink (ι → ZMod M) ι)
        (ϖ : ℝ), 0 ≤ ϖ → ϖ < r →
        (∀ l ∈ doubleBlockLinks L M c, star (Z l) = Z l ∧ (Z l).trace = 0 ∧ ‖Z l‖ ≤ ϖ ∧
          ((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = exp (Complex.I • Z l)) →
        ∃ g : Matrix n n ℂ, ((𝓐 M U c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
          exp (Complex.I • g) ∧ ‖g - linearAverageC L M Z c‖ ≤ C * ϖ ^ 2 := by
  classical
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = max M₀ 3 := ⟨_, rfl⟩
  have h3 : 3 ≤ M₁ := hM₁ ▸ le_max_right _ _
  have h0₁ : M₀ ≤ M₁ := hM₁ ▸ le_max_left _ _
  have : NeZero M₁ := ⟨by omega⟩
  obtain ⟨G, hG0, hGa, hGlin, hGsu⟩ := h𝓐.analytic M₁ h0₁
  obtain ⟨C, r₀, hC, hr₀, hCb⟩ := hGa.exists_norm_sub_sub_fderiv_le_sq
  obtain ⟨r₁, hr₁, hrb⟩ := Metric.eventually_nhds_iff.1 hGsu
  have hD : ∀ h : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M₁)) ι)),
      fderiv ℂ G 0 h =
        linearAverageC L M₁ (h : LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ) :=
    fun h ↦ fderiv_apply_eq_of_hasDerivAt_real_line hGa.differentiableAt (by simpa using hGlin h)
  refine ⟨C, min r₀ r₁, hC, lt_min hr₀ hr₁, fun M _ hM U Z c ϖ hϖ hϖr hZ ↦ ?_⟩
  set c₁ : LatticeLink (ι → ZMod M₁) ι := ⟨0, c.dir⟩ with hc₁
  have hbox : ∀ (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      (⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ :
        LatticeLink (ι → ZMod (L * M)) ι) ∈ doubleBlockLinks L M c :=
    fun v ν hv hv' ↦ mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M) c.site c.dir hv hv'
  -- the field `Z`, read from the centre of `c`, on the double block of `c₁`; zero elsewhere
  let Z₁ : LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ := fun l ↦
    if hl : l ∈ doubleBlockLinks L M₁ c₁ then
      Z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M)
        ((exists_lift_of_mem_doubleBlockLinks h3 hl).choose - blockCentreLift L c₁.site), l.dir⟩
    else 0
  have hZl : ∀ l, star (Z₁ l) = Z₁ l ∧ (Z₁ l).trace = 0 ∧ ‖Z₁ l‖ ≤ ϖ := fun l ↦ by
    by_cases hl : l ∈ doubleBlockLinks L M₁ c₁
    · have hs := (exists_lift_of_mem_doubleBlockLinks h3 hl).choose_spec
      have hv := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hs.1
      have hv' := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hs.2.1
      rw [add_sub_right_comm] at hv'
      obtain ⟨h₁, h₂, h₃, -⟩ := hZ _ (hbox _ l.dir hv hv')
      simp only [Z₁, hl, ↓reduceDIte]
      exact ⟨h₁, h₂, h₃⟩
    · simp only [Z₁, hl, ↓reduceDIte, star_zero, Matrix.trace_zero, norm_zero]
      exact ⟨trivial, trivial, hϖ⟩
  have hZ₁s : fieldStar Z₁ = Z₁ := funext fun l ↦ (hZl l).1
  have hZ₁t : Z₁ ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M₁)) ι) := fun l ↦ (hZl l).2.1
  have hZ₁n : ‖Z₁‖ ≤ ϖ := (pi_norm_le_iff_of_nonneg hϖ).2 fun l ↦ (hZl l).2.2
  set Zt : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M₁)) ι)) := ⟨Z₁, hZ₁t⟩ with hZt
  have hZtn : ‖Zt‖ = ‖Z₁‖ := rfl
  -- `Z₁` and `Z` agree on the box of the pair, read from the two centres
  have hZv : ∀ (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      Z₁ ⟨torusBlockCenter L M₁ c₁.site + ZMod.torusCast (L * M₁) v, ν⟩ =
        Z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ := by
    intro v ν hv hv'
    have hl : (⟨torusBlockCenter L M₁ c₁.site + ZMod.torusCast (L * M₁) v, ν⟩ :
        LatticeLink (ι → ZMod (L * M₁)) ι) ∈ doubleBlockLinks L M₁ c₁ :=
      mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M₁) c₁.site c₁.dir hv hv'
    have hs := (exists_lift_of_mem_doubleBlockLinks h3 hl).choose_spec
    have hmem : blockCentreLift L c₁.site + v ∈
        integerBox (blockBoxLow L c₁.site) (blockBoxHigh L c₁.site c₁.dir L) := fun ν' ↦ by
      have := hv ν'
      simp only [blockBoxLow, blockBoxHigh, Pi.add_apply]
      constructor <;> linarith [this.1, this.2]
    have heq := eq_of_torusCast_eq_of_mem_integerBox h3 c₁.site c₁.dir hs.1 hmem (by
      rw [hs.2.2, map_add, torusCast_blockCentreLift])
    change (if hl : _ ∈ doubleBlockLinks L M₁ c₁ then
      Z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M)
        ((exists_lift_of_mem_doubleBlockLinks h3 hl).choose - blockCentreLift L c₁.site), ν⟩
      else 0) = _
    rw [dite_eq_left hl, heq, add_sub_cancel_left]
  -- the averages agree, and so do the linear parts
  have hpat : 𝓐 M U c = 𝓐 M₁ (specialUnitaryField Z₁ hZ₁s hZ₁t) c₁ := by
    refine h𝓐.apply_eq_of_box hM h0₁ U _ c c₁ rfl fun v ν hv hv' ↦ ?_
    obtain ⟨-, -, -, hU⟩ := hZ _ (hbox v ν hv hv')
    refine Subtype.ext ?_
    rw [hU, coe_specialUnitaryField, hZv v ν hv hv']
  have hQ : linearAverageC L M Z c = linearAverageC L M₁ Z₁ c₁ :=
    linearAverageC_eq_of_box Z Z₁ c c₁ rfl fun v ν hv hv' ↦ (hZv v ν hv hv').symm
  have hD' : fderiv ℂ G 0 Zt = linearAverageC L M₁ Z₁ := hD Zt
  have hZr₀ : ‖Zt‖ < r₀ := by
    rw [hZtn]
    exact hZ₁n.trans_lt (hϖr.trans_le (min_le_left _ _))
  have hZr₁ : dist Zt 0 < r₁ := by
    rw [dist_zero_right, hZtn]
    exact hZ₁n.trans_lt (hϖr.trans_le (min_le_right _ _))
  refine ⟨G Zt c₁, by rw [hpat]; exact hrb hZr₁ hZ₁s c₁, ?_⟩
  rw [hQ, ← hD']
  calc ‖G Zt c₁ - fderiv ℂ G 0 Zt c₁‖ = ‖(G Zt - G 0 - fderiv ℂ G 0 Zt) c₁‖ := by
        rw [hG0, sub_zero, Pi.sub_apply]
    _ ≤ ‖G Zt - G 0 - fderiv ℂ G 0 Zt‖ := norm_le_pi_norm _ c₁
    _ ≤ C * ‖Zt‖ ^ 2 := hCb Zt hZr₀
    _ ≤ C * ϖ ^ 2 := by
        rw [hZtn]
        gcongr

/-- **Witness of the premises**: for every member, the expansion of
`IsBlockAverage.exists_uniform_secondOrder` holds at every traceless Hermitian field `Z` with
`‖Z‖ ≤ ϖ < r` on every link and `U = exp (i Z)`. -/
theorem IsBlockAverage.exists_uniform_secondOrder_specialUnitaryField
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
        (ht : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))
        (c : LatticeLink (ι → ZMod M) ι) (ϖ : ℝ), 0 ≤ ϖ → ϖ < r → (∀ l, ‖Z l‖ ≤ ϖ) →
        ∃ g : Matrix n n ℂ,
          ((𝓐 M (specialUnitaryField Z hZ ht) c : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) = exp (Complex.I • g) ∧ ‖g - linearAverageC L M Z c‖ ≤ C * ϖ ^ 2 := by
  obtain ⟨C, r, hC, hr, h⟩ := h𝓐.exists_uniform_secondOrder
  refine ⟨C, r, hC, hr, fun M _ hM Z hZ ht c ϖ hϖ hϖr hn ↦
    h M hM _ Z c ϖ hϖ hϖr fun l _ ↦ ⟨?_, ht l, hn l, coe_specialUnitaryField Z hZ ht l⟩⟩
  have := congrFun hZ l
  rwa [fieldStar_apply] at this

end SecondOrder

end LatticeGauge
