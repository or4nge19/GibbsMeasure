/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGauge
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogNearOne

/-!
# The coarse data of the Landau chart

T. Bałaban, CMP 99 (1985), 75, §B, (1.30)–(1.31), with the logarithmic average of CMP 98 (1985),
17, (105): the configuration `B` on the sets `Λ_j` to which the Landau representative of an axial
configuration averages (CMP 99a Theorem 2, (1.37): `Q_j(U₀, ηA) = B` on `Λ_j`).

On the tower of tori with finest level `K` (Bałaban's `Λ_j` is `levelSites` on level `i = K - j`),
the data are two families of unitary fields on the levels: the backgrounds `W₀ i` (Bałaban's
`Ū₀^j`) and the fields `W i` (the data `V` on `Λ_j`, or `(U′U₀)‾^j` in Theorem 2). The relative
variables are `V′ = W W₀⁻¹`.

* `relativeLogAverage F L e W₀ W y` (CMP 98 (105)): the average, over the offsets of a block and
  the contours `F` from `y`, of the logarithms of the relative contour variables
  `W(Γ) W₀(Γ)⁻¹ = (R̄_{0,y} V′)(Γ)` (`relativePathHolonomy`,
  `relativeLogAverage_eq_relativePathHolonomy`). It vanishes at `W = W₀`
  (`relativeLogAverage_self`) and on the averaged relative axial gauge
  (`exists_relativeLogAverage_eq_zero`, the correction theorem of `ChartGauge`).
* `coarseDataGauge F Ω W₀ W i`: the correction of (1.31) on level `i`. At a site `y` of level
  `i < K` whose block lies in `Λ_{j-1}` (the centre of the block in `levelSites (i + 1)`), it is
  `exp` of the (105) average of the fields of level `i + 1` from the centre; elsewhere it is `1`.
  By CMP 98 (84), (97), (99) this is the level-`j` average `(R₀u)‾^j(y)` of the gauge
  transformation of (1.29) (`1` on `Λ_j`, `(R̄^{j-1}_{0,y} V′)‾` on `Λ_{j-1}`).
* `chartCoarseData F Ω W₀ W i b = -i log (g(b₋)⁻¹ W_b g(b₊) (W₀)_b⁻¹)`, `g = coarseDataGauge`: the
  relative variable of the gauge transform of `W` by `g⁻¹`, CMP 98 (89). It is (1.31):
  - on the bonds with both end points in `Λ_j`, `B_b = (1/i) log V′_b`, for a domain sequence
    (`chartCoarseData_of_mem_levelSites`; `coarseDataGauge_of_mem_levelSites`);
  - on the bonds from `Λ_{j-1}` into `Λ_j`,
    `B_b = (1/i) log (exp [-∑_{x ∈ B(b₋)} L^{-d} log (R̄^{j-1}_{0,b₋} V′)(Γ_{b₋,x})] V′_b)`
    (`chartCoarseData_of_boundary_site`);
  - on the bonds from `Λ_j` into `Λ_{j-1}`, `B_b = (1/i) log (V′_b R(Ū₀_b) exp [∑ ⋯])`
    (`chartCoarseData_of_boundary_target`).

  Witness: `W = W₀` gives `B = 0` (`chartCoarseData_self`). Near `1` the exponential inverts the
  logarithm: `exp (i B_b)` is the corrected relative variable (`exists_exp_chartCoarseData`).
* **(1.37), `|B| < 2 d L α₁`** (`exists_norm_chartCoarseData_le`): for contours of length at most
  `ℓ` and `κ > 2 ℓ + 1` (`κ = 2 d L` for the axial words of a block, `ℓ = d ⌊L/2⌋`), there is
  `α₀ > 0` with `‖B_b‖ ≤ κ α` whenever `0 ≤ α ≤ α₀`, the relative bond variable is within `α` and
  so are the relative variables on the links of the contours of the corrections. Steps: transports
  of fields within `η` are within `|w| η` (`norm_coe_pathHolonomy_sub_le`); the (105) average is at
  most `(1 + ε) ℓ α` (`norm_relativeLogAverage_le`); the corrections are within `e^β - 1` of `1`
  (`norm_coe_coarseDataGauge_sub_one_le`); `‖B_b‖ ≤ (1 + ε) ((1 + α) e^{2β} - 1)`
  (`norm_chartCoarseData_le_of_le`); the constant `1 + ε` of the logarithm is
  `NormedSpace.exists_ball_norm_localLog_le_one_add`.

## Reading

(1.31) prints the boundary case `b₋ ∈ Λ_{j-1}`, `b₊ ∈ Λ_j` only ("e.g."). The derivation from
(1.30) and CMP 98 (87), (97), (99) puts the correction `g` at the end point in `Λ_{j-1}`. Since
`(Ū₁^{u,j})_b = u(b₋) (Ū₁^j)_b R̄_{0,b} u⁻¹(b₊)`, at `b₊` it enters through the background
transport of the bond, `R(Ū₀_b) g(b₊)`. This is the gauge transform of CMP 98 (89),
`g(c₋)⁻¹ Ũ′_c R(V̄₀ c) g(c₊)`, with `g` nontrivial only at the end points in `Λ_{j-1}`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### The logarithmic average of CMP 98 (105) -/

section LogAverage

variable {X : Type*} [AddCommGroup X] (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ)
  (e : ι → X)

/-- **The logarithmic average of the relative contour variables** (T. Bałaban, CMP 98 (1985),
(105); CMP 99 (1985), 75, (1.31)): at `y`, the average over the offsets of a block and the
contours `F` from `y` of the logarithms of the relative contour variables `W(Γ) W₀(Γ)⁻¹`. -/
noncomputable def relativeLogAverage (W₀ W : LatticeLink X ι → unitary A) (y : X) : A :=
  contourAverage F L fun _ Γ ↦
    localLog ℂ A ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A)

/-- **The summands are Bałaban's `log (R̄_{0,y} V′)(Γ)`**: the relative contour variable is the
transport of `V′ = W W₀⁻¹` relative to `W₀` (`relativePathHolonomy`, CMP 99a (1.19)). -/
theorem relativeLogAverage_eq_relativePathHolonomy (W₀ W : LatticeLink X ι → unitary A) (y : X) :
    relativeLogAverage F L e W₀ W y = contourAverage F L fun _ Γ ↦
      localLog ℂ A ((relativePathHolonomy e W₀ (W * W₀⁻¹) y Γ : unitary A) : A) := by
  simp only [relativeLogAverage, relativePathHolonomy_eq, inv_mul_cancel_right]

/-- **Witness**: the average vanishes when the field is the background. -/
@[simp]
theorem relativeLogAverage_self (W : LatticeLink X ι → unitary A) (y : X) :
    relativeLogAverage F L e W W y = 0 := by
  simp [relativeLogAverage, (localLog_spec ℂ A).2.1, contourAverage]

variable (A) in
/-- **The average vanishes on the averaged relative axial gauge** (CMP 98 (89) against CMP 99a
(1.20), `exists_contourAverage_localLog_relative_eq_zero`): for the contour families of CMP 109
(0.11), if `1` is the exponential barycenter within `r ≤ r₀` of the relative contour variables at
every offset of the block, the (105) average is `0`. -/
theorem exists_relativeLogAverage_eq_zero : ∃ r₀ > 0, ∀ {r : ℝ}, r ≤ r₀ →
    ∀ {X : Type*} [AddCommGroup X] (e : ι → X) (W₀ W : LatticeLink X ι → unitary A) (y : X),
      (∀ q ∈ blockOffsets (ι := ι) L, NormedSpace.IsExpBarycenter r
        (fun Γ : contourFamily q ↦
          ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A)) 1) →
      relativeLogAverage contourFamily L e W₀ W y = 0 :=
  exists_contourAverage_localLog_relative_eq_zero A L

omit [Fintype ι] [LinearOrder ι] in
/-- **Transports of close fields are close**: if `W` and `W₀` are within `η` on every link of a
path, their transports along it are within `|w| η`. -/
theorem norm_coe_pathHolonomy_sub_le {W₀ W : LatticeLink X ι → unitary A} {η : ℝ} {x : X}
    {w : List (ι × Bool)} (h : ∀ l ∈ pathLinks e x w, ‖((W l : unitary A) : A) - W₀ l‖ ≤ η) :
    ‖((pathHolonomy e W x w : unitary A) : A) - pathHolonomy e W₀ x w‖ ≤ w.length * η := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at h
    have h1 : ‖((stepTransport e W x s : unitary A) : A) - stepTransport e W₀ x s‖ ≤ η := by
      obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTransport, stepLink, Bool.false_eq_true, ite_false] at h ⊢
        rw [CStarRing.norm_coe_unitary_inv_sub_inv]
        exact h.1
      · simpa [stepTransport, stepLink] using h.1
    rw [pathHolonomy_cons, pathHolonomy_cons, Submonoid.coe_mul, Submonoid.coe_mul,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (((stepTransport e W₀ x s : unitary A) : A) * pathHolonomy e W (stepTarget e x s) w)
      _).trans ?_
    rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact add_le_add h1 (ih h.2)

/-- **The (105) average of close fields is small**: if the contours have length at most `ℓ`, the
fields are within `α` on their links, and `‖log a‖ ≤ (1 + ε) ‖a - 1‖` for `‖a - 1‖ < δ` with
`ℓ α < δ`, then the average is at most `(1 + ε) ℓ α`. -/
theorem norm_relativeLogAverage_le [NeZero L] (hF : IsContourChoice F) {ℓ : ℕ}
    (hℓ : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ ℓ) {δ ε α : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < δ → ‖localLog ℂ A a‖ ≤ (1 + ε) * ‖a - 1‖) (hε : -1 ≤ ε)
    (hα : 0 ≤ α) (hδ : ℓ * α < δ) {W₀ W : LatticeLink X ι → unitary A} {y : X}
    (hW : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, ∀ l ∈ pathLinks e y Γ,
      ‖((W l : unitary A) : A) - W₀ l‖ ≤ α) :
    ‖relativeLogAverage F L e W₀ W y‖ ≤ (1 + ε) * (ℓ * α) := by
  refine norm_contourAverage_le hF fun n hn Γ hΓ ↦ ?_
  have h1 : ‖((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A) - 1‖ ≤
      ℓ * α := by
    rw [← CStarRing.norm_coe_unitary_sub]
    refine (norm_coe_pathHolonomy_sub_le e (hW n hn Γ hΓ)).trans ?_
    gcongr
    exact_mod_cast hℓ n hn Γ hΓ
  exact (hlog _ (h1.trans_lt hδ)).trans (mul_le_mul_of_nonneg_left h1 (by linarith))

end LogAverage

/-! ### The coarse data (1.31) -/

namespace LargeField

section CoarseData

variable (F : (ι → ℤ) → Finset (List (ι × Bool))) {L N K : ℕ}

open scoped Classical in
variable (L N K) in
/-- **The correction of (1.31)** on level `i` (CMP 99a (1.31), CMP 98 (105)): at a site `y` of
level `i < K` whose block lies in `Λ_{j-1}`, `j = K - i` (the centre of the block in
`levelSites (i + 1)`), the exponential of the (105) average of the fields of level `i + 1` from
the centre; `1` elsewhere. -/
noncomputable def coarseDataGauge (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) (i : ℕ)
    (y : ι → ZMod (towerSize L N i)) : Aˣ :=
  if i < K ∧ torusBlockCenter L (towerSize L N i) y ∈ levelSites L N K Ω (i + 1) then
    expUnit (relativeLogAverage F L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
      (torusBlockCenter L (towerSize L N i) y))
  else 1

variable (L N K) in
/-- **The coarse data** `B` of CMP 99a (1.31) on level `i` (Bałaban's `Λ_j`, `j = K - i`):
`B_b = (1/i) log (g(b₋)⁻¹ W_b g(b₊) (W₀)_b⁻¹)`, `g = coarseDataGauge`, the relative variable of
the gauge transform of `W` by the correction (CMP 98 (89)). -/
noncomputable def chartCoarseData (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) (i : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) : A :=
  -I • localLog ℂ A (((coarseDataGauge F L N K Ω W₀ W i b.site)⁻¹ * Unitary.toUnits (W i b) *
    coarseDataGauge F L N K Ω W₀ W i (b.target (Pi.single · 1)) *
      (Unitary.toUnits (W₀ i b))⁻¹ : Aˣ) : A)

variable {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- **Witness**: the correction is trivial when the fields are the backgrounds. -/
@[simp]
theorem coarseDataGauge_self (i : ℕ) (y : ι → ZMod (towerSize L N i)) :
    coarseDataGauge F L N K Ω W W i y = 1 := by
  unfold coarseDataGauge
  split_ifs
  · exact (congrArg expUnit (relativeLogAverage_self _ _ _ _ _)).trans expUnit_zero
  · rfl

/-- **Witness**: the coarse data of the backgrounds vanish. -/
@[simp]
theorem chartCoarseData_self (i : ℕ) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    chartCoarseData F L N K Ω W W i b = 0 := by
  simp [chartCoarseData, (localLog_spec ℂ A).2.1]

/-- **The correction away from `Λ_{j-1}` is trivial.** -/
theorem coarseDataGauge_of_not {i : ℕ} {y : ι → ZMod (towerSize L N i)}
    (hy : ¬ (i < K ∧ torusBlockCenter L (towerSize L N i) y ∈ levelSites L N K Ω (i + 1))) :
    coarseDataGauge F L N K Ω W₀ W i y = 1 := by
  rw [coarseDataGauge, ite_eq_right hy]

/-- **The correction on `Λ_{j-1}`** is the exponential of the (105) average. -/
theorem coarseDataGauge_of_lt {i : ℕ} (hi : i < K) {y : ι → ZMod (towerSize L N i)}
    (hy : torusBlockCenter L (towerSize L N i) y ∈ levelSites L N K Ω (i + 1)) :
    coarseDataGauge F L N K Ω W₀ W i y =
      expUnit (relativeLogAverage F L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
        (torusBlockCenter L (towerSize L N i) y)) := by
  rw [coarseDataGauge, ite_eq_left ⟨hi, hy⟩]

/-- **The correction is trivial on `Λ_j`** (for a domain sequence): a site of `Λ_j` is not the
centre of a block of `Λ_{j-1}`, since the blocks of the `Λ` are disjoint
(`eq_of_towerIndex_mem_levelSites`). -/
theorem coarseDataGauge_of_mem_levelSites [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} {y : ι → ZMod (towerSize L N i)}
    (hy : y ∈ levelSites L N K Ω i) : coarseDataGauge F L N K Ω W₀ W i y = 1 := by
  refine coarseDataGauge_of_not F ?_
  rintro ⟨hi, hc⟩
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hc
  have hix : towerIndex L N K i x = y := by
    rw [← torusBlockIndex_towerIndex_succ hi x]
    rw [hx, torusBlockIndex_torusBlockCenter]
  have h₁ : towerIndex L N K i x ∈ levelSites L N K Ω i := hix ▸ hy
  have h₂ : towerIndex L N K (i + 1) x ∈ levelSites L N K Ω (i + 1) := hx ▸ hc
  have := eq_of_towerIndex_mem_levelSites hΩ hi.le hi h₁ h₂
  omega

/-- **(1.31) on the bonds of `Λ_j`**: for a domain sequence, on a bond with both end points in
`Λ_j`, `B_b = (1/i) log V′_b`, `V′ = W W₀⁻¹`. -/
theorem chartCoarseData_of_mem_levelSites [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hs : b.site ∈ levelSites L N K Ω i)
    (ht : b.target (Pi.single · 1) ∈ levelSites L N K Ω i) :
    chartCoarseData F L N K Ω W₀ W i b =
      -I • localLog ℂ A ((W i b * (W₀ i b)⁻¹ : unitary A) : A) := by
  rw [chartCoarseData, coarseDataGauge_of_mem_levelSites F hΩ hs,
    coarseDataGauge_of_mem_levelSites F hΩ ht, inv_one, one_mul, mul_one, ← map_inv, ← map_mul,
    Unitary.val_toUnits_apply]

/-- **(1.31) on the bonds from `Λ_{j-1}` into `Λ_j`**, as printed:
`B_b = (1/i) log (exp [-∑_{x ∈ B(b₋)} L^{-d} log (R̄^{j-1}_{0,b₋} V′)(Γ_{b₋,x})] V′_b)`. -/
theorem chartCoarseData_of_boundary_site {i : ℕ} (hi : i < K)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hs : torusBlockCenter L (towerSize L N i) b.site ∈ levelSites L N K Ω (i + 1))
    (ht : ¬ (i < K ∧ torusBlockCenter L (towerSize L N i) (b.target (Pi.single · 1)) ∈
      levelSites L N K Ω (i + 1))) :
    chartCoarseData F L N K Ω W₀ W i b = -I • localLog ℂ A
      (NormedSpace.exp (-relativeLogAverage F L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
        (torusBlockCenter L (towerSize L N i) b.site)) *
          ((W i b * (W₀ i b)⁻¹ : unitary A) : A)) := by
  set a := relativeLogAverage F L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
    (torusBlockCenter L (towerSize L N i) b.site)
  have h : ((expUnit a)⁻¹ * Unitary.toUnits (W i b) * 1 * (Unitary.toUnits (W₀ i b))⁻¹ : Aˣ) =
      (expUnit a)⁻¹ * Unitary.toUnits (W i b * (W₀ i b)⁻¹) := by
    rw [map_mul, map_inv]
    group
  rw [chartCoarseData, coarseDataGauge_of_lt F hi hs, coarseDataGauge_of_not F ht, h,
    Units.val_mul, coe_expUnit_inv, Unitary.val_toUnits_apply]

/-- **(1.31) on the bonds from `Λ_j` into `Λ_{j-1}`**: the correction at `b₊` enters through the
background transport of the bond, `B_b = (1/i) log (V′_b R(Ū₀_b) exp [∑ ⋯])`. -/
theorem chartCoarseData_of_boundary_target {i : ℕ} (hi : i < K)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hs : ¬ (i < K ∧ torusBlockCenter L (towerSize L N i) b.site ∈ levelSites L N K Ω (i + 1)))
    (ht : torusBlockCenter L (towerSize L N i) (b.target (Pi.single · 1)) ∈
      levelSites L N K Ω (i + 1)) :
    chartCoarseData F L N K Ω W₀ W i b = -I • localLog ℂ A
      (((W i b * (W₀ i b)⁻¹ : unitary A) : A) * ((W₀ i b : unitary A) : A) *
        NormedSpace.exp (relativeLogAverage F L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
          (torusBlockCenter L (towerSize L N i) (b.target (Pi.single · 1)))) *
        (((W₀ i b)⁻¹ : unitary A) : A)) := by
  set a := relativeLogAverage F L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
    (torusBlockCenter L (towerSize L N i) (b.target (Pi.single · 1)))
  have h : (1⁻¹ * Unitary.toUnits (W i b) * expUnit a * (Unitary.toUnits (W₀ i b))⁻¹ : Aˣ) =
      Unitary.toUnits (W i b * (W₀ i b)⁻¹) * Unitary.toUnits (W₀ i b) * expUnit a *
        Unitary.toUnits (W₀ i b)⁻¹ := by
    simp only [map_mul, map_inv]
    group
  rw [chartCoarseData, coarseDataGauge_of_not F hs, coarseDataGauge_of_lt F hi ht, h,
    Units.val_mul, Units.val_mul, Units.val_mul, coe_expUnit, Unitary.val_toUnits_apply,
    Unitary.val_toUnits_apply, Unitary.val_toUnits_apply]

variable (A) in
/-- **The coarse data are the logarithm of the corrected relative variable** (CMP 99a (1.31),
`(Ū₁^j)_b = exp (i B_b)`): there is `ρ > 0` such that whenever `g(b₋)⁻¹ W_b g(b₊) (W₀)_b⁻¹` is
within `ρ` of `1`, its logarithm inverts the exponential and is at most `2 / ρ` times its
distance to `1`. -/
theorem exists_exp_chartCoarseData : ∃ ρ > 0, ∀ {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) (i : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
    ‖(((coarseDataGauge F L N K Ω W₀ W i b.site)⁻¹ * Unitary.toUnits (W i b) *
      coarseDataGauge F L N K Ω W₀ W i (b.target (Pi.single · 1)) *
        (Unitary.toUnits (W₀ i b))⁻¹ : Aˣ) : A) - 1‖ < ρ →
      NormedSpace.exp (I • chartCoarseData F L N K Ω W₀ W i b) =
        (((coarseDataGauge F L N K Ω W₀ W i b.site)⁻¹ * Unitary.toUnits (W i b) *
          coarseDataGauge F L N K Ω W₀ W i (b.target (Pi.single · 1)) *
            (Unitary.toUnits (W₀ i b))⁻¹ : Aˣ) : A) ∧
      ‖chartCoarseData F L N K Ω W₀ W i b‖ ≤ 2 / ρ *
        ‖(((coarseDataGauge F L N K Ω W₀ W i b.site)⁻¹ * Unitary.toUnits (W i b) *
          coarseDataGauge F L N K Ω W₀ W i (b.target (Pi.single · 1)) *
            (Unitary.toUnits (W₀ i b))⁻¹ : Aˣ) : A) - 1‖ := by
  obtain ⟨ρ, hρ, -, h⟩ := exists_ball_localLog A
  refine ⟨ρ, hρ, fun F Ω W₀ W i b hb ↦ ?_⟩
  obtain ⟨hexp, hle⟩ := h _ hb
  refine ⟨?_, ?_⟩
  · rw [chartCoarseData, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, hexp]
  · rw [chartCoarseData, norm_smul, norm_neg, norm_I, one_mul]
    exact hle

/-- **The correction is close to `1`** when its (105) average is at most `β`: `g` and `g⁻¹` are
within `e^β - 1` of `1`. -/
theorem norm_coe_coarseDataGauge_sub_one_le {β : ℝ} (hβ : 0 ≤ β) {i : ℕ}
    {y : ι → ZMod (towerSize L N i)}
    (h : i < K → torusBlockCenter L (towerSize L N i) y ∈ levelSites L N K Ω (i + 1) →
      ‖relativeLogAverage F L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
        (torusBlockCenter L (towerSize L N i) y)‖ ≤ β) :
    ‖(coarseDataGauge F L N K Ω W₀ W i y : A) - 1‖ ≤ Real.exp β - 1 ∧
      ‖(((coarseDataGauge F L N K Ω W₀ W i y)⁻¹ : Aˣ) : A) - 1‖ ≤ Real.exp β - 1 := by
  by_cases hy : i < K ∧ torusBlockCenter L (towerSize L N i) y ∈ levelSites L N K Ω (i + 1)
  · have hX := h hy.1 hy.2
    rw [coarseDataGauge_of_lt F hy.1 hy.2, coe_expUnit, coe_expUnit_inv]
    refine ⟨(NormedSpace.norm_exp_sub_one_le _).trans ?_,
      (NormedSpace.norm_exp_sub_one_le _).trans ?_⟩
    · gcongr
    · rw [norm_neg]
      gcongr
  · rw [coarseDataGauge_of_not F hy]
    have : 0 ≤ Real.exp β - 1 := by linarith [Real.add_one_le_exp β]
    refine ⟨?_, ?_⟩ <;> simp only [Units.val_one, inv_one, sub_self, norm_zero] <;> exact this

/-- **The coarse data are small** (CMP 99a (1.37) before its constant): if the relative bond
variable is within `α`, the (105) averages of the corrections at the end points are at most `β`,
and `‖log a‖ ≤ (1 + ε) ‖a - 1‖` for `‖a - 1‖ < δ` with `(1 + α) e^{2β} - 1 < δ`, then
`‖B_b‖ ≤ (1 + ε) ((1 + α) e^{2β} - 1)`. -/
theorem norm_chartCoarseData_le_of_le {α β δ ε : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε : -1 ≤ ε)
    (hlog : ∀ a : A, ‖a - 1‖ < δ → ‖localLog ℂ A a‖ ≤ (1 + ε) * ‖a - 1‖)
    (hδ : (1 + α) * Real.exp (2 * β) - 1 < δ) {i : ℕ}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : ‖((W i b : unitary A) : A) - W₀ i b‖ ≤ α)
    (hg : ∀ y ∈ ({b.site, b.target (Pi.single · 1)} : Set (ι → ZMod (towerSize L N i))),
      i < K → torusBlockCenter L (towerSize L N i) y ∈ levelSites L N K Ω (i + 1) →
        ‖relativeLogAverage F L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
          (torusBlockCenter L (towerSize L N i) y)‖ ≤ β) :
    ‖chartCoarseData F L N K Ω W₀ W i b‖ ≤ (1 + ε) * ((1 + α) * Real.exp (2 * β) - 1) := by
  obtain ⟨-, hp⟩ := norm_coe_coarseDataGauge_sub_one_le F (W₀ := W₀) (W := W) hβ
    (hg b.site (by simp))
  obtain ⟨hr, -⟩ := norm_coe_coarseDataGauge_sub_one_le F (W₀ := W₀) (W := W) hβ
    (hg (b.target (Pi.single · 1)) (by simp))
  set p : A := (((coarseDataGauge F L N K Ω W₀ W i b.site)⁻¹ : Aˣ) : A)
  set r : A := (coarseDataGauge F L N K Ω W₀ W i (b.target (Pi.single · 1)) : A)
  set w : A := ((W i b : unitary A) : A)
  set w₀ : A := ((W₀ i b : unitary A) : A)
  set s : A := (((W₀ i b)⁻¹ : unitary A) : A)
  have hws : w₀ * s = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  have ha : (((coarseDataGauge F L N K Ω W₀ W i b.site)⁻¹ * Unitary.toUnits (W i b) *
      coarseDataGauge F L N K Ω W₀ W i (b.target (Pi.single · 1)) *
        (Unitary.toUnits (W₀ i b))⁻¹ : Aˣ) : A) = p * (w * r * s) := by
    rw [← map_inv]
    simp only [Units.val_mul, Unitary.val_toUnits_apply, p, r, w, s, mul_assoc]
  have hq : ‖w * r * s - 1‖ ≤ (1 + α) * Real.exp β - 1 := by
    have e : w * r * s - 1 = (w - w₀) * s + (w - w₀) * (r - 1) * s + w₀ * ((r - 1) * s) := by
      have e₁ : w * r * s - 1 = w * r * s - w₀ * s := by rw [hws]
      rw [e₁]
      noncomm_ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]
    have h1 := norm_mul_le (w - w₀) (r - 1)
    have h2 : ‖w - w₀‖ * ‖r - 1‖ ≤ α * (Real.exp β - 1) :=
      mul_le_mul hb hr (norm_nonneg _) hα
    nlinarith
  have hp1 : 1 + ‖p - 1‖ ≤ Real.exp β := by linarith
  have hq1 : 1 + ‖w * r * s - 1‖ ≤ (1 + α) * Real.exp β := by linarith
  have h2β : Real.exp (2 * β) = Real.exp β * Real.exp β := by rw [two_mul, Real.exp_add]
  have hpq : ‖p * (w * r * s) - 1‖ ≤ (1 + α) * Real.exp (2 * β) - 1 := by
    refine (norm_mul_sub_one_le p (w * r * s)).trans ?_
    rw [h2β]
    nlinarith [norm_nonneg (p - 1), norm_nonneg (w * r * s - 1), Real.exp_pos β]
  rw [chartCoarseData, ha, norm_smul, norm_neg, norm_I, one_mul]
  exact (hlog _ (hpq.trans_lt hδ)).trans (mul_le_mul_of_nonneg_left hpq (by linarith))

/-- **The outer end point of a retained crossing bond lies in a block of `Λ_{j-1}`** (CMP 99a
(1.31), for separation `ϱ ≥ L`): if `b` is a retained bond of level `i < K` and its end point `y`
is not in `Λ_j` (`levelSites … i`), every site of level `i + 1` in the block of `y`, in particular
its centre, lies in `Λ_{j-1}` (`levelSites … (i + 1)`). -/
theorem mem_levelSites_succ_of_mem_retainedBonds [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ) {i : Fin (K + 1)} (hiK : (i : ℕ) < K)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ retainedBonds L N K Ω i)
    {y : ι → ZMod (towerSize L N i)}
    (hy : y ∈ ({b.site, b.target (Pi.single · 1)} : Set (ι → ZMod (towerSize L N i))))
    (hyΛ : y ∉ levelSites L N K Ω i) {z : ι → ZMod (towerSize L N (i + 1))}
    (hz : torusBlockIndex L (towerSize L N i) z = y) : z ∈ levelSites L N K Ω (i + 1) := by
  obtain ⟨x, hx⟩ := exists_towerIndex_eq (k := K) (L := L) (N := N) (by omega : (i : ℕ) + 1 ≤ K) z
  have hxi : towerIndex L N K i x = y := by
    rw [← torusBlockIndex_towerIndex_succ (by omega) x, hx, hz]
  obtain ⟨hcross, hs₁, hs₂⟩ := mem_retainedBonds.1 hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  obtain ⟨s, hs, hzs⟩ : ∃ s ∈ levelSites L N K Ω i, towerIndex L N K i x = s + Pi.single b.dir 1 ∨
      towerIndex L N K i x + Pi.single b.dir 1 = s := by
    rcases hy with rfl | rfl
    · exact ⟨b.target (Pi.single · 1), hcross.resolve_left hyΛ, Or.inr (by rw [hxi]; rfl)⟩
    · exact ⟨b.site, hcross.resolve_right hyΛ, Or.inl (by rw [hxi]; rfl)⟩
  have hmem := mem_pred_of_towerIndex_eq_add_single hΩ hϱ hiK hs b.dir hzs
  have hx0 : x ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le _) (by omega) hmem
  have h1 : K - i - 1 ≤ Multiscale.layer K Ω x := (hΩ.mem_iff_le_layer (by omega) hx0).1 hmem
  have h2 : Multiscale.layer K Ω x ≠ K - i := fun h ↦ hyΛ <| by
    rw [← hxi]
    exact (mem_levelSites_towerIndex_iff hΩ (by omega) x).2 ⟨hx0, h⟩
  have h3 : ¬ K - i < Multiscale.layer K Ω x := fun h ↦ by
    have hin := (mem_levelInnerSites_towerIndex_iff hΩ (by omega) x).2 ⟨hx0, h⟩
    rw [hxi] at hin
    rcases hy with rfl | rfl
    exacts [hs₁ hin, hs₂ hin]
  rw [← hx]
  exact (mem_levelSites_towerIndex_iff hΩ (by omega) x).2 ⟨hx0, by omega⟩

/-- **A site of level `i + 1` in a block of `Λ_j` is not in `Λ_{j-1}`**, for a domain sequence. -/
theorem notMem_levelSites_succ_of_torusBlockIndex_mem [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hiK : i < K)
    {z : ι → ZMod (towerSize L N (i + 1))}
    (hz : torusBlockIndex L (towerSize L N i) z ∈ levelSites L N K Ω i) :
    z ∉ levelSites L N K Ω (i + 1) := fun hz' ↦ by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (k := K) (L := L) (N := N) (by omega : i + 1 ≤ K) z
  rw [torusBlockIndex_towerIndex_succ (by omega) x,
    mem_levelSites_towerIndex_iff hΩ (by omega)] at hz
  rw [mem_levelSites_towerIndex_iff hΩ (by omega)] at hz'
  omega

/-- **CMP 99a (1.35) gives the contour hypothesis of (1.37)** on a domain sequence with separation
`ϱ ≥ L`: let `b` be a retained bond of level `i < K` and `W` be within `α` of `W₀` on the retained
bonds of level `i + 1`. For an end point `y` of `b` whose block centre lies in `Λ_{j-1}`, every
link of the axial contour of an offset of the block from that centre is a retained bond of level
`i + 1` (both its ends lie in the block of `y`, `torusBlockIndex_of_mem_pathLinks_axialWord`,
hence in `Λ_{j-1}`, `mem_levelSites_succ_of_mem_retainedBonds`), so it is within `α`. -/
theorem norm_sub_le_of_mem_pathLinks_axialWord [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ) {i : ℕ} (hiK : i < K)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω ⟨i, by omega⟩) {o : List ι} (ho : o.Nodup)
    {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A} {α : ℝ}
    (hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ retainedBonds L N K Ω ⟨i + 1, by omega⟩ →
        ‖((W (i + 1) l : unitary A) : A) - W₀ (i + 1) l‖ ≤ α)
    {y : ι → ZMod (towerSize L N i)}
    (hy : y ∈ ({b.site, b.target (Pi.single · 1)} : Set (ι → ZMod (towerSize L N i))))
    (hc : torusBlockCenter L (towerSize L N i) y ∈ levelSites L N K Ω (i + 1))
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) {l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N i) y)
      (axialWord o n)) :
    ‖((W (i + 1) l : unitary A) : A) - W₀ (i + 1) l‖ ≤ α := by
  have hyΛ : y ∉ levelSites L N K Ω i := fun h ↦
    notMem_levelSites_succ_of_torusBlockIndex_mem hΩ hiK
      (by rwa [torusBlockIndex_torusBlockCenter]) hc
  obtain ⟨h₁, h₂⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho y (mem_blockOffsets.1 hn) hl
  have hs₁ : l.site ∈ levelSites L N K Ω (i + 1) :=
    mem_levelSites_succ_of_mem_retainedBonds (i := ⟨i, by omega⟩) hΩ hϱ hiK hb hy hyΛ h₁
  have hs₂ : l.site + Pi.single l.dir 1 ∈ levelSites L N K Ω (i + 1) :=
    mem_levelSites_succ_of_mem_retainedBonds (i := ⟨i, by omega⟩) hΩ hϱ hiK hb hy hyΛ h₂
  exact hW l (mem_retainedBonds.2 ⟨Or.inl hs₁,
    notMem_levelInnerSites_of_mem_levelSites hΩ (by omega) hs₁,
    notMem_levelInnerSites_of_mem_levelSites hΩ (by omega) hs₂⟩)

end CoarseData

open Filter Topology in
variable (A) in
/-- **CMP 99a (1.37), `|B| < 2 d L α₁`**: for contours of length at most `ℓ` and every
`κ > 2 ℓ + 1` there is `α₀ > 0`, depending only on `A`, `ℓ` and `κ`, such that for
`0 ≤ α ≤ α₀`: if the relative bond variable is within `α` (`|V′_b - 1| < α`, (1.35)) and so are
the relative variables on the contours of the corrections at the end points of `b` whose blocks
lie in `Λ_{j-1}`, then `‖B_b‖ ≤ κ α`. The axial words from the centre to the offsets of a block
(`blockOffsets`, `|n_μ| ≤ ⌊L/2⌋`) have length at most `d ⌊L/2⌋`, so `2 ℓ + 1 ≤ d L + 1 < 2 d L`
for `d L ≥ 2`: `κ = 2 d L` is admissible. -/
theorem exists_norm_chartCoarseData_le {ℓ : ℕ} {κ : ℝ} (hκ : 2 * ℓ + 1 < κ) :
    ∃ α₀ > 0, ∀ {L N K : ℕ} [NeZero L] (F : (ι → ℤ) → Finset (List (ι × Bool))),
      IsContourChoice F → (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ ℓ) →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) (i : ℕ)
        (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) {α : ℝ}, 0 ≤ α → α ≤ α₀ →
      ‖((W i b : unitary A) : A) - W₀ i b‖ ≤ α →
      (∀ y ∈ ({b.site, b.target (Pi.single · 1)} : Set (ι → ZMod (towerSize L N i))),
        i < K → torusBlockCenter L (towerSize L N i) y ∈ levelSites L N K Ω (i + 1) →
        ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N i) y) Γ,
            ‖((W (i + 1) l : unitary A) : A) - W₀ (i + 1) l‖ ≤ α) →
      ‖chartCoarseData F L N K Ω W₀ W i b‖ ≤ κ * α := by
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 + ε) * (1 + 2 * (1 + ε) * ℓ) < κ := by
    have hc : Continuous fun ε : ℝ ↦ (1 + ε) * (1 + 2 * (1 + ε) * ℓ) := by fun_prop
    have h0 : (1 + (0 : ℝ)) * (1 + 2 * (1 + 0) * ℓ) < κ := by linarith
    exact ((hc.tendsto 0).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hεκ, hε0⟩ := (hε.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  obtain ⟨δ, hδ, hlogδ⟩ := NormedSpace.exists_ball_norm_localLog_le_one_add ℂ A hε0
  have hlog : ∀ a : A, ‖a - 1‖ < δ → ‖localLog ℂ A a‖ ≤ (1 + ε) * ‖a - 1‖ :=
    fun a ha ↦ (hlogδ a ha).2
  have hφ : HasDerivAt (fun α : ℝ ↦ (1 + ε) * ((1 + α) * Real.exp (2 * ((1 + ε) * (ℓ * α))) - 1))
      ((1 + ε) * (1 + 2 * (1 + ε) * ℓ)) 0 := by
    have h1 : HasDerivAt (fun α : ℝ ↦ 1 + α) 1 0 := (hasDerivAt_id 0).const_add 1
    have h2 : HasDerivAt (fun α : ℝ ↦ 2 * ((1 + ε) * (ℓ * α))) (2 * ((1 + ε) * (ℓ * 1))) 0 :=
      (((hasDerivAt_id 0).const_mul (ℓ : ℝ)).const_mul (1 + ε)).const_mul 2
    have h3 := ((h1.mul h2.exp).sub_const 1).const_mul (1 + ε)
    convert h3 using 1
    simp only [mul_zero, Real.exp_zero, add_zero, mul_one, one_mul]
    ring
  have hev1 := (hasDerivAt_iff_isLittleO.1 hφ).def (sub_pos.2 hεκ)
  have hev2 : ∀ᶠ α in 𝓝 (0 : ℝ), (1 + α) * Real.exp (2 * ((1 + ε) * (ℓ * α))) - 1 < δ := by
    have hc : Continuous fun α : ℝ ↦ (1 + α) * Real.exp (2 * ((1 + ε) * (ℓ * α))) - 1 := by
      fun_prop
    have h0 : (1 + (0 : ℝ)) * Real.exp (2 * ((1 + ε) * (ℓ * 0))) - 1 < δ := by simpa using hδ
    exact (hc.tendsto 0).eventually (gt_mem_nhds h0)
  have hev3 : ∀ᶠ α in 𝓝 (0 : ℝ), (ℓ : ℝ) * α < δ := by
    have hc : Continuous fun α : ℝ ↦ (ℓ : ℝ) * α := by fun_prop
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨α₁, hα₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hev1.and hev2).and hev3)
  refine ⟨α₁ / 2, by positivity, ?_⟩
  intro L N K _ F hF hℓ Ω W₀ W i b α hα hαα hb hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hball α (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hα]
    linarith)
  have hβ : 0 ≤ (1 + ε) * (ℓ * α) := by positivity
  refine (norm_chartCoarseData_le_of_le F hα hβ (by linarith) hlog h2 hb
    fun y hy hi hc ↦ norm_relativeLogAverage_le F L (Pi.single · 1) hF hℓ hlog (by linarith)
      hα h3 (hg y hy hi hc)).trans ?_
  simp only [sub_zero, mul_zero, Real.exp_zero, add_zero, mul_one, sub_self, smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg hα] at h1
  linarith [le_abs_self ((1 + ε) * ((1 + α) * Real.exp (2 * ((1 + ε) * (ℓ * α))) - 1) -
    α * ((1 + ε) * (1 + 2 * (1 + ε) * ℓ)))]

variable (A) in
/-- **CMP 99a (1.35) ⇒ (1.37) on a domain sequence** (CMP 99 (1985) 75, §B): for the axial
contours of an ordering `o` of the directions and `κ > 2 d L + 1`, there is `α₀ > 0` such that, on
every domain sequence with separation `ϱ ≥ L`, if `W` is within `α ≤ α₀` of `W₀` on a retained
bond `b` of level `i` and on the retained bonds of level `i + 1`, the coarse datum of `b`
satisfies `‖B_b‖ ≤ κ α`. -/
theorem exists_norm_chartCoarseData_le_of_retainedBonds {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (L : ℕ) [NeZero L] {κ : ℝ}
    (hκ : 2 * ((Fintype.card ι * L : ℕ) : ℝ) + 1 < κ) :
    ∃ α₀ > 0, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K M ϱ Ω → (L : ℝ) ≤ ϱ →
      ∀ (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) {i : ℕ}
        (hiK : i < K + 1) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι},
        b ∈ retainedBonds L N K Ω ⟨i, hiK⟩ →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ α₀ → ‖((W i b : unitary A) : A) - W₀ i b‖ ≤ α →
      (∀ hi : i < K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
        l ∈ retainedBonds L N K Ω ⟨i + 1, by omega⟩ →
          ‖((W (i + 1) l : unitary A) : A) - W₀ (i + 1) l‖ ≤ α) →
      ‖chartCoarseData (fun n ↦ {axialWord o n}) L N K Ω W₀ W i b‖ ≤ κ * α := by
  obtain ⟨α₀, hα₀, h⟩ := exists_norm_chartCoarseData_le (ι := ι) A hκ
  refine ⟨α₀, hα₀, fun {N K M} _ {ϱ Ω} hΩ hϱ W₀ W i hiK b hb α hα hαα hbα hW ↦ ?_⟩
  refine h (fun n ↦ {axialWord o n}) (isContourChoice_axialWord ho ho') (fun n hn Γ hΓ ↦ ?_) Ω
    W₀ W i b hα hαα hbα fun y hy hi hc n hn Γ hΓ l hl ↦ ?_
  · rw [Finset.mem_singleton] at hΓ
    subst hΓ
    refine length_axialWord_le ho fun ν ↦ ?_
    have := (mem_blockOffsets.1 hn) ν
    omega
  · rw [Finset.mem_singleton] at hΓ
    subst hΓ
    exact norm_sub_le_of_mem_pathLinks_axialWord hΩ hϱ hi hb ho (hW hi) hy hc hn hl

end LargeField

end LatticeGauge
