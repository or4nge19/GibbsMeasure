/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartComb
public import GibbsMeasure.Model.LatticeGauge.LargeField.InterfaceExtension

/-!
# Volume-uniform one-step constants of the members of `IsBlockAverage`

Do the five structural fields of `LatticeGauge.IsBlockAverage` give one-step constants uniform in
the torus, without a quantitative field? Yes:

* `IsBlockAverage.apply_eq_of_box` (**the finite pattern**): on tori of side at least `M₀`, the
  average on a coarse link depends only on the field on the links of the box of the pair of blocks
  of the link, read from the block centre. From `pattern` (on the common multiple `3 M M'` of the
  two sides, through the periodic extensions `comp_castHom`) and `congr` (on that torus, where the
  double block lifts to the box, `exists_lift_of_mem_doubleBlockLinks`).
* `IsBlockAverage.exists_uniform_bound` (**the uniform one-step bound**): there are `C ≥ 0` and
  `r > 0` such that on every torus of side at least `M₀`, a field `exp (i a)` on the box of a
  coarse link, `a` traceless Hermitian with `‖a‖ ≤ ϖ < r`, has average `exp (i g)` there with
  `‖g‖ ≤ C ϖ`; the constants come from the germ of `analytic` on ONE torus.

These are volume-uniform one-step constants. They are NOT the depth risk: CMP 98 Proposition 1
(51) for a member, with the printed leading constant `L²`, is not proved in this file; it is
TRANSFERRED to every member in `BlockAverageClassCurvature`
(`IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le`), by a comb gauge on the four blocks
and identity (48) for `linearAverageC` with the second-order estimate.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-! ### Periodic extension to a multiple of the side -/

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- **The reduction of a block centre of the larger torus**: for `P ∣ K`, the reduction
`ℤ/LK → ℤ/LP` sends the centre of the block `z↑` (`z` read in `ℤ/K` through its value) plus the
image of `v ∈ ℤ^ι` to the centre of the block `z` plus the image of `v`. -/
theorem castHom_torusBlockCenter_add_torusCast {P K : ℕ} [NeZero P] (hPK : P ∣ K) (hK : K ≠ 0)
    (z : ι → ZMod P) (v : ι → ℤ) :
    (fun ν ↦ ZMod.castHom (Nat.mul_dvd_mul_left L hPK) (ZMod (L * P))
      ((torusBlockCenter L K (fun ν ↦ ((z ν).val : ZMod K)) + ZMod.torusCast (L * K) v) ν)) =
      torusBlockCenter L P z + ZMod.torusCast (L * P) v := by
  funext ν
  have hz : (z ν).val < K := lt_of_lt_of_le (z ν).val_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hK) hPK)
  simp only [Pi.add_apply, map_add, ZMod.torusCast_apply, map_intCast, torusBlockCenter,
    map_natCast, ZMod.val_cast_of_lt hz]

/-- **A member is unchanged by periodic extension**: for `P ∣ K` with `M₀ ≤ P`, `M₀ ≤ K`, the
average of `V` on `c` is the average on `c↑` of the extension `V ∘ (reduction ℤ/LK → ℤ/LP)`
(`pattern`, the pull-backs being equal by `castHom_torusBlockCenter_add_torusCast`). -/
theorem IsBlockAverage.apply_eq_apply_comp_castHom
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {P K : ℕ} [NeZero P] [NeZero K] (hP : M₀ ≤ P) (hK : M₀ ≤ K)
    (hPK : P ∣ K) (V : LatticeLink (ι → ZMod (L * P)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod P) ι) :
    𝓐 P V c = 𝓐 K (fun l ↦ V ⟨fun ν ↦ ZMod.castHom (Nat.mul_dvd_mul_left L hPK) (ZMod (L * P))
      (l.site ν), l.dir⟩) ⟨fun ν ↦ ((c.site ν).val : ZMod K), c.dir⟩ :=
  h𝓐.pattern P K hP hK V _ c _ rfl fun l ↦ congrArg V (LatticeLink.ext
    (castHom_torusBlockCenter_add_torusCast hPK (NeZero.ne K) c.site l.site).symm rfl)

/-! ### The finite pattern -/

omit [Fintype ι] [NeZero L] in
/-- The offset of a lift in the box of the pair of blocks of `c`, from the lift of the centre, lies
in the box `[-⌊L/2⌋, L - ⌊L/2⌋ - 1]^ι` extended by `L` along `c.dir`. -/
theorem sub_blockCentreLift_mem_integerBox {M : ℕ} [NeZero M] (z : ι → ZMod M) (μ : ι)
    {m : ι → ℤ} (hm : m ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ L)) :
    m - blockCentreLift L z ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun ν ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) ν) := fun ν ↦ by
  have h := hm ν
  simp only [blockBoxLow, blockBoxHigh] at h
  simp only [Pi.sub_apply]
  constructor <;> linarith [h.1, h.2]

/-- **The finite pattern of a member** (the class lemma behind every uniform constant): on tori of
side at least `M₀`, if two fields agree, read from the centres of the blocks of `c` and `c'`
(same direction), on the links of the box `[-⌊L/2⌋, L - ⌊L/2⌋ - 1]^ι` extended by `L` along the
direction, their averages on `c` and `c'` agree. Proof: both averages are averages on the torus
of side `K = 3 M M'` of the periodic extensions (`apply_eq_apply_comp_castHom`); there a
translation (`pattern`) moves `c'↑` to `c↑`, and the double block of `c↑` lifts to the box
(`exists_lift_of_mem_doubleBlockLinks`, `K ≥ 3`), where the two fields agree (`congr`). -/
theorem IsBlockAverage.apply_eq_of_box
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M₀ ≤ M)
    (hM' : M₀ ≤ M') (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (h : ∀ (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ =
        U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') v, ν⟩) :
    𝓐 M U c = 𝓐 M' U' c' := by
  have hMp := NeZero.pos M
  have hM'p := NeZero.pos M'
  have hMK : M ∣ 3 * M * M' := ⟨3 * M', by ring⟩
  have hM'K : M' ∣ 3 * M * M' := ⟨3 * M, by ring⟩
  have hK0 : 3 * M * M' ≠ 0 := by positivity
  have : NeZero (3 * M * M') := ⟨hK0⟩
  have hK3 : 3 ≤ 3 * M * M' := by nlinarith
  have hKM : M₀ ≤ 3 * M * M' := hM.trans (Nat.le_of_dvd (by omega) hMK)
  rw [h𝓐.apply_eq_apply_comp_castHom hM hKM hMK U c,
    h𝓐.apply_eq_apply_comp_castHom hM' hKM hM'K U' c']
  set c₁ : LatticeLink (ι → ZMod (3 * M * M')) ι := ⟨fun ν ↦ ((c.site ν).val : ZMod _), c.dir⟩
    with hc₁
  set c₂ : LatticeLink (ι → ZMod (3 * M * M')) ι := ⟨fun ν ↦ ((c'.site ν).val : ZMod _), c'.dir⟩
    with hc₂
  set t := torusBlockCenter L (3 * M * M') c₂.site - torusBlockCenter L (3 * M * M') c₁.site
    with ht
  set U₂ := fun l : LatticeLink (ι → ZMod (L * (3 * M * M'))) ι ↦
    U' ⟨fun ν ↦ ZMod.castHom (Nat.mul_dvd_mul_left L hM'K) (ZMod (L * M')) (l.site ν), l.dir⟩
    with hU₂
  -- translation on the torus of side `3 M M'`
  have e₃ : 𝓐 (3 * M * M') (fun l ↦ U₂ ⟨l.site + t, l.dir⟩) c₁ = 𝓐 (3 * M * M') U₂ c₂ :=
    h𝓐.pattern _ _ hKM hKM _ _ c₁ c₂ hdir fun l ↦ congrArg U₂ (LatticeLink.ext (by
      simp only [ht]
      abel) rfl)
  rw [← e₃]
  refine h𝓐.congr _ _ _ c₁ fun l hl ↦ ?_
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

/-! ### The uniform one-step bound -/

/-- **The links of the box of the pair lie in the double block**: for `v` and `v + e_ν` in the box
`[-⌊L/2⌋, L - ⌊L/2⌋ - 1]^ι` extended by `L` along `μ`, the link from `centre(z) + v` along `ν` has
both end points in the blocks of `z` and `z + e_μ`
(`torusBlockIndex_torusBlockCenter_add_eq_ite`). -/
theorem mem_doubleBlockLinks_torusBlockCenter_add {M : ℕ} [NeZero M] (z : ι → ZMod M) (μ : ι)
    {v : ι → ℤ} {ν : ι}
    (hv : v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) ν'))
    (hv' : v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) ν')) :
    (⟨torusBlockCenter L M z + ZMod.torusCast (L * M) v, ν⟩ : LatticeLink (ι → ZMod (L * M)) ι) ∈
      doubleBlockLinks L M ⟨z, μ⟩ := by
  have hidx : ∀ w : ι → ℤ, w ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) ν') →
      torusBlockIndex L M (torusBlockCenter L M z + ZMod.torusCast (L * M) w) = z ∨
        torusBlockIndex L M (torusBlockCenter L M z + ZMod.torusCast (L * M) w) =
          z + Pi.single μ 1 := by
    intro w hw
    have h := torusBlockIndex_torusBlockCenter_add_eq_ite (L := L) (M := M) z μ (v := w)
      (fun ν' hν' ↦ by
        have := hw ν'
        simp only [Pi.single_eq_of_ne hν', add_zero] at this
        exact ⟨this.1, by linarith [this.2]⟩)
      (by
        have := hw μ
        simp only [Pi.single_eq_same] at this
        exact ⟨this.1, by linarith [this.2]⟩)
    have e : torusBlockCenter L M z + ZMod.torusCast (L * M) w =
        torusBlockCenter L M z + fun ν ↦ (w ν : ZMod (L * M)) := rfl
    rw [e, h]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [mem_doubleBlockLinks]
  refine ⟨hidx v hv, ?_⟩
  have e : torusBlockCenter L M z + ZMod.torusCast (L * M) v + Pi.single ν 1 =
      torusBlockCenter L M z + ZMod.torusCast (L * M) (v + Pi.single ν 1) := by
    rw [map_add, ZMod.torusCast_single, add_assoc]
  simp only
  rw [e]
  exact hidx _ hv'

omit [Fintype ι] in
/-- **The reduction is injective on the box of a pair of blocks** of a torus of at least three
blocks per direction (the box is narrower than the torus). -/
theorem eq_of_torusCast_eq_of_mem_integerBox {M : ℕ} [NeZero M] (hM : 3 ≤ M) (z : ι → ZMod M)
    (μ : ι) {m m' : ι → ℤ} (hm : m ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ L))
    (hm' : m' ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ L))
    (h : ZMod.torusCast (L * M) m = ZMod.torusCast (L * M) m') : m = m' := by
  funext ν
  have h1 := congrFun h ν
  simp only [ZMod.torusCast_apply] at h1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have hb := hm ν
  have hb' := hm' ν
  simp only [blockBoxLow, blockBoxHigh] at hb hb'
  have hs : |(Pi.single μ (L : ℤ) : ι → ℤ) ν| ≤ L := by
    by_cases hν : ν = μ
    · subst hν
      simp
    · simp [Pi.single_eq_of_ne hν]
  have hs0 : 0 ≤ (Pi.single μ (L : ℤ) : ι → ℤ) ν := by
    by_cases hν : ν = μ
    · subst hν
      simp
    · simp [Pi.single_eq_of_ne hν]
  have hL := NeZero.pos L
  have hLM : (3 * L : ℤ) ≤ ((L * M : ℕ) : ℤ) := by
    push_cast
    nlinarith
  have hlt : |m' ν - m ν| < ((L * M : ℕ) : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [abs_le.1 hs]
  have := Int.eq_zero_of_abs_lt_dvd h1 hlt
  linarith

/-- **The uniform one-step bound of a member** (volume-uniform one-step constants): there
are `C ≥ 0` and `r > 0` such that on every torus of side at least `M₀`, if a field is `exp (i a)` on
the links of the box of the pair of blocks of `c` (read from the centre), with `a` traceless
Hermitian and `‖a‖ ≤ ϖ < r` there, then the average on `c` is `exp (i g)` with `‖g‖ ≤ C ϖ`. The
constants come from ONE torus, `M₁ = max M₀ 3`: there `analytic` gives `G` with the clause
`𝓐(exp i Z) = exp (i G Z)` on a ball and `‖G Z‖ ≤ C ‖Z‖` near `0` (`HasFDerivAt.isBigO_sub`);
the field `a` is carried to that torus on the double block of `⟨0, c.dir⟩` (zero elsewhere), and the
two averages agree by the finite pattern (`apply_eq_of_box`). No quantitative field is used. -/
theorem IsBlockAverage.exists_uniform_bound
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (c : LatticeLink (ι → ZMod M) ι) (a : (ι → ℤ) → ι → Matrix n n ℂ) (ϖ : ℝ), 0 ≤ ϖ →
        ϖ < r →
        (∀ (v : ι → ℤ) (ν : ι),
          v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
            (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
          v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
            (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
          star (a v ν) = a v ν ∧ (a v ν).trace = 0 ∧ ‖a v ν‖ ≤ ϖ ∧
            ((U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = exp (Complex.I • a v ν)) →
        ∃ g : Matrix n n ℂ, ((𝓐 M U c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
          exp (Complex.I • g) ∧ ‖g‖ ≤ C * ϖ := by
  classical
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = max M₀ 3 := ⟨_, rfl⟩
  have h3 : 3 ≤ M₁ := hM₁ ▸ le_max_right _ _
  have h0₁ : M₀ ≤ M₁ := hM₁ ▸ le_max_left _ _
  have : NeZero M₁ := ⟨by omega⟩
  obtain ⟨G, hG0, hGa, -, hGsu⟩ := h𝓐.analytic M₁ h0₁
  obtain ⟨C, hC, hCb⟩ := hGa.differentiableAt.hasFDerivAt.isBigO_sub.exists_pos
  have hev := hCb.bound.and hGsu
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨C, r, hC.le, hr, fun M _ hM U c a ϖ hϖ hϖr ha ↦ ?_⟩
  set c₁ : LatticeLink (ι → ZMod M₁) ι := ⟨0, c.dir⟩ with hc₁
  -- the field `a` on the double block of `c₁`, zero elsewhere
  let Z : LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ := fun l ↦
    if hl : l ∈ doubleBlockLinks L M₁ c₁ then
      a ((exists_lift_of_mem_doubleBlockLinks h3 hl).choose - blockCentreLift L c₁.site) l.dir
    else 0
  have hZl : ∀ l, star (Z l) = Z l ∧ (Z l).trace = 0 ∧ ‖Z l‖ ≤ ϖ := fun l ↦ by
    by_cases hl : l ∈ doubleBlockLinks L M₁ c₁
    · have hs := (exists_lift_of_mem_doubleBlockLinks h3 hl).choose_spec
      have hv := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hs.1
      have hv' := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hs.2.1
      rw [add_sub_right_comm] at hv'
      obtain ⟨h₁, h₂, h₃, -⟩ := ha _ l.dir hv hv'
      simp only [Z, hl, ↓reduceDIte]
      exact ⟨h₁, h₂, h₃⟩
    · simp only [Z, hl, ↓reduceDIte, star_zero, Matrix.trace_zero, norm_zero]
      exact ⟨trivial, trivial, hϖ⟩
  have hZ : fieldStar Z = Z := funext fun l ↦ (hZl l).1
  have ht : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M₁)) ι) := fun l ↦ (hZl l).2.1
  have hZn : ‖Z‖ ≤ ϖ := (pi_norm_le_iff_of_nonneg hϖ).2 fun l ↦ (hZl l).2.2
  set Zt : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M₁)) ι)) := ⟨Z, ht⟩ with hZt
  have hZtn : ‖Zt‖ = ‖Z‖ := rfl
  have hZr : dist Zt 0 < r := by
    rw [dist_zero_right, hZtn]
    exact hZn.trans_lt hϖr
  obtain ⟨hGb, hSU⟩ := hrb hZr
  -- the two averages agree by the finite pattern
  have hZv : ∀ (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      Z ⟨torusBlockCenter L M₁ c₁.site + ZMod.torusCast (L * M₁) v, ν⟩ = a v ν := by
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
      a ((exists_lift_of_mem_doubleBlockLinks h3 hl).choose - blockCentreLift L c₁.site) ν
      else 0) = a v ν
    rw [dite_eq_left hl, heq, add_sub_cancel_left]
  -- the two averages agree by the finite pattern
  have hpat : 𝓐 M U c = 𝓐 M₁ (specialUnitaryField Z hZ ht) c₁ := by
    refine h𝓐.apply_eq_of_box hM h0₁ U _ c c₁ rfl fun v ν hv hv' ↦ ?_
    obtain ⟨-, -, -, hU⟩ := ha v ν hv hv'
    refine Subtype.ext ?_
    rw [hU, coe_specialUnitaryField, hZv v ν hv hv']
  refine ⟨G Zt c₁, by rw [hpat]; exact hSU hZ c₁, ?_⟩
  calc ‖G Zt c₁‖ ≤ ‖G Zt‖ := norm_le_pi_norm (G Zt) c₁
    _ = ‖G Zt - G 0‖ := by rw [hG0, sub_zero]
    _ ≤ C * ‖Zt - 0‖ := hGb
    _ ≤ C * ϖ := by
        rw [sub_zero, hZtn]
        exact mul_le_mul_of_nonneg_left hZn hC.le

end LatticeGauge
