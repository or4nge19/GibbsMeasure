/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusTransfer

/-!
# Mirror-periodic sources on the Wilson torus

[Y] §6.2 feeds the Wilson torus a complex source `W : ℝ^{d+1} → ℂ` read at the plaquette barycentres
`x(p)` of the lattice of spacing `ε` (sites at `ε (x + ½)`): the plaquette weight is
`e^{(W(x(p)) - β)(n - Re tr ρ(U_p))}` (`LatticeGauge.sourceWeight`, [Y] (3.2) with
`a_p = n - Re tr ρ(U_p)` and `x₀ = β`). In the direction `μ`, with cells of side `L = ε (r + 1)`,

* (M1) `W ∘ θ_{μ,a} = conj W` for the reflections `θ_{μ,a} : x_μ ↦ 2 a L - x_μ`, `a ∈ ℤ`;
* (M2) `W(x(p)) = 0` for the plaquettes `p` with a bond crossing a hyperplane `{x_μ ∈ Lℤ}`;
* `W` is periodic with the period `ε 𝔫_μ` of the torus.

Read through the time split of the torus in the direction `μ`, these give the hypotheses of the
mirrored transfer representation (`integral_prod_plaquette_eq_tsum_inner_pow`): periodicity of the
layers with period `2 (r + 1)` (θ_{μ,1} θ_{μ,0} is the translation by `2L`), equal weights on the
two faces of a period ((M2): both source-free), and the mirror relations across the face between
the two slabs ((M1) for `a = 1`). Hence (`integral_prod_rectTorus_eq_tsum_inner_pow`) the partition
function of the torus is `Tr (Y K⁰ Y† K⁰)^N`, and (`re_integral_prod_rectTorus_le_pow`) it is a
nonnegative real with `Z_{𝔫^{(μ,k)}} ≤ Z_𝔫^k` ([Y] Lemma 6.4 (3)–(4)).

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.1 (3.1)–(3.2), §6.2 Definition 6.3, Lemma 6.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace LatticeGauge

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ)

/-- **The sourced Wilson weight of a plaquette**: `e^{(w - β)(n - Re tr ρ(g))}`. -/
def sourceWeight (w : ℂ) (g : G) : ℂ :=
  Complex.exp ((w - β) * ((Fintype.card n' : ℂ) - (RCLike.re (trace (ρ g : Matrix n' n' ℂ)) : ℂ)))

theorem sourceWeight_inv (w : ℂ) (g : G) : sourceWeight ρ β w g⁻¹ = sourceWeight ρ β w g := by
  have := bondWeight_inv ρ 1 g
  simp only [bondWeight, one_mul, Real.exp_eq_exp] at this
  simp only [sourceWeight, this]

theorem sourceWeight_conj (w : ℂ) (c g : G) :
    sourceWeight ρ β w (c * g * c⁻¹) = sourceWeight ρ β w g := by
  have := bondWeight_conj ρ 1 c⁻¹ g
  simp only [bondWeight, one_mul, Real.exp_eq_exp, inv_inv] at this
  simp only [sourceWeight, this]

theorem conj_sourceWeight (w : ℂ) (g : G) :
    conj (sourceWeight ρ β w g) = sourceWeight ρ β (conj w) g := by
  simp only [sourceWeight, ← Complex.exp_conj, map_mul, map_sub, Complex.conj_ofReal,
    map_natCast]

/-- The source-free weight is a positive multiple of the bond weight. -/
theorem sourceWeight_zero (g : G) :
    sourceWeight ρ β 0 g = (Real.exp (-β * Fintype.card n') * bondWeight ρ β g : ℝ) := by
  rw [sourceWeight, bondWeight, ← Real.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem norm_sourceWeight_le (w : ℂ) (g : G) :
    ‖sourceWeight ρ β w g‖ ≤ Real.exp (‖w - β‖ * (2 * Fintype.card n')) := by
  rw [sourceWeight, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
  rw [show ((Fintype.card n' : ℂ) - (RCLike.re (trace (ρ g : Matrix n' n' ℂ)) : ℂ)) =
    ((Fintype.card n' - RCLike.re (trace (ρ g : Matrix n' n' ℂ)) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem measurable_sourceWeight [MeasurableSpace G]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (w : ℂ) :
    Measurable (sourceWeight ρ β w) := by
  have hre : Measurable fun g : G ↦ RCLike.re (trace (ρ g : Matrix n' n' ℂ)) := by
    refine RCLike.measurable_re.comp ?_
    simp only [trace, diag_apply]
    exact Finset.measurable_sum _ fun i _ ↦ hρ i i
  refine Complex.measurable_exp.comp (measurable_const.mul ?_)
  exact measurable_const.sub (Complex.measurable_ofReal.comp hre)

/-! ### Barycentres on the rectangular torus -/

variable {d : ℕ}

/-- **The barycentre of a plaquette** of the torus of spacing `ε` (sites at `ε (x + ½)`). -/
def rectBarycentre {𝔫 : Fin (d + 1) → ℕ} (ε : ℝ) (p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)))
    (ν : Fin (d + 1)) : ℝ :=
  ε * ((p.site ν).val + 1 / 2 + ((if ν = p.dir1 then 1 / 2 else 0) +
    (if ν = p.dir2 then 1 / 2 else 0)))

/-- The barycentre does not depend on the order of the two directions. -/
theorem rectBarycentre_ofNe {𝔫 : Fin (d + 1) → ℕ} (ε : ℝ) (x : RectTorus 𝔫) {α β : Fin (d + 1)}
    (h : α ≠ β) (ν : Fin (d + 1)) :
    rectBarycentre ε (LatticePlaquette.ofNe x h) ν =
      ε * ((x ν).val + 1 / 2 + ((if ν = α then 1 / 2 else 0) + (if ν = β then 1 / 2 else 0))) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [LatticePlaquette.ofNe_eq_of_lt _ h' rfl rfl rfl]
    rfl
  · rw [LatticePlaquette.ofNe_eq_of_gt _ h' rfl rfl rfl]
    simp only [rectBarycentre]
    ring

/-! ### The barycentres through the time split -/

section Split

variable (𝔫 : Fin (d + 1) → ℕ) (μ : Fin (d + 1)) {n : ℕ} (m : Fin d → ℕ)
  (h₀ : 𝔫 μ = n + 2) (hm : ∀ j, 𝔫 (μ.succAbove j) = m j)

@[simp] theorem timeSplitDirs_symm_zero : (timeSplitDirs μ).symm 0 = μ := by
  rw [Equiv.symm_apply_eq, timeSplitDirs_self]

@[simp] theorem timeSplitDirs_symm_succ (j : Fin d) :
    (timeSplitDirs μ).symm j.succ = μ.succAbove j := by
  rw [Equiv.symm_apply_eq, timeSplitDirs_succAbove]

theorem val_timeSplitSites_symm_self (t : Fin (n + 2)) (y : ∀ j : Fin d, ZMod (m j)) :
    ((timeSplitSites 𝔫 μ m h₀ hm).symm (t, y) μ).val = t.val := by
  simp only [timeSplitSites, Equiv.coe_fn_symm_mk, Fin.insertNth_apply_same,
    ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val]
  rfl

theorem val_timeSplitSites_symm_succAbove (t : Fin (n + 2)) (y : ∀ j : Fin d, ZMod (m j))
    (j : Fin d) : ((timeSplitSites 𝔫 μ m h₀ hm).symm (t, y) (μ.succAbove j)).val = (y j).val := by
  simp only [timeSplitSites, Equiv.coe_fn_symm_mk, Fin.insertNth_apply_succAbove,
    ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val]

variable (ε : ℝ)

theorem timeSplit_toEquiv : (timeSplit 𝔫 μ m h₀ hm).toEquiv = timeSplitSites 𝔫 μ m h₀ hm :=
  rfl

theorem timeSplit_dirs : (timeSplit 𝔫 μ m h₀ hm).dirs = timeSplitDirs μ :=
  rfl

/-- The barycentre of a transported plaquette, coordinatewise. -/
theorem rectBarycentre_plaquetteEquiv_symm (q : LatticePlaquette (Fin (n + 2) ×
    ∀ j : Fin d, ZMod (m j)) (Fin (d + 1))) (ν : Fin (d + 1)) :
    rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm q) ν =
      ε * (((timeSplitSites 𝔫 μ m h₀ hm).symm q.site ν).val + 1 / 2 +
        ((if ν = (timeSplitDirs μ).symm q.dir1 then 1 / 2 else 0) +
          (if ν = (timeSplitDirs μ).symm q.dir2 then 1 / 2 else 0))) := by
  rw [CubicalCochain.LatticeIsometry.plaquetteEquiv_symm_apply, rectBarycentre_ofNe]
  rfl

/-- **The barycentres of the spatial plaquettes of a layer**: only the time coordinate
`ε (t + ½)` depends on the layer. -/
theorem rectBarycentre_spatial (t : Fin (n + 2)) (q : LatticePlaquette (∀ j : Fin d, ZMod (m j))
    (Fin d)) :
    rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm (spatialPlaquette t q)) =
      Function.update (rectBarycentre ε
        ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm (spatialPlaquette 0 q)))
        μ (ε * (t.val + 1 / 2)) := by
  funext ν
  rcases Fin.eq_self_or_eq_succAbove μ ν with rfl | ⟨j, rfl⟩
  · rw [Function.update_self, rectBarycentre_plaquetteEquiv_symm]
    simp only [spatialPlaquette, timeSplitDirs_symm_succ, val_timeSplitSites_symm_self,
      (Fin.succAbove_ne ν _).symm, ↓reduceIte, add_zero]
  · rw [Function.update_of_ne (Fin.succAbove_ne μ j), rectBarycentre_plaquetteEquiv_symm,
      rectBarycentre_plaquetteEquiv_symm]
    simp only [spatialPlaquette, val_timeSplitSites_symm_succAbove]
    rfl

/-- **The barycentres of the time-like plaquettes between two layers**: only the time coordinate
`ε (t + 1)` depends on the layer. -/
theorem rectBarycentre_time (t : Fin (n + 2)) (b : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d)) :
    rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm (timePlaquette t b)) =
      Function.update (rectBarycentre ε
        ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm (timePlaquette 0 b)))
        μ (ε * (t.val + 1)) := by
  funext ν
  rcases Fin.eq_self_or_eq_succAbove μ ν with rfl | ⟨j, rfl⟩
  · rw [Function.update_self, rectBarycentre_plaquetteEquiv_symm]
    simp only [timePlaquette, timeSplitDirs_symm_zero, timeSplitDirs_symm_succ,
      val_timeSplitSites_symm_self, (Fin.succAbove_ne ν _).symm, ↓reduceIte, add_zero]
    ring
  · rw [Function.update_of_ne (Fin.succAbove_ne μ j), rectBarycentre_plaquetteEquiv_symm,
      rectBarycentre_plaquetteEquiv_symm]
    simp only [timePlaquette, val_timeSplitSites_symm_succAbove]
    rfl

/-- The time-like plaquettes contain the time direction. -/
theorem dir_timePlaquette (t : Fin (n + 2)) (b : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d)) :
    ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm (timePlaquette t b)).dir1 = μ ∨
      ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm (timePlaquette t b)).dir2 = μ := by
  rw [CubicalCochain.LatticeIsometry.plaquetteEquiv_symm_apply]
  have h0 : (timeSplit 𝔫 μ m h₀ hm).dirs.symm (timePlaquette t b).dir1 = μ := by
    simp [timeSplit, timePlaquette]
  rcases lt_or_gt_of_ne ((timeSplit 𝔫 μ m h₀ hm).dirs.symm.injective.ne
    (timePlaquette t b).dir1_lt_dir2.ne) with h | h
  · rw [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
    exact .inl h0
  · rw [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl]
    exact .inr h0

end Split

/-! ### Sources satisfying (M1) -/

/-- **(M1) gives the period `2L`**: from `W ∘ θ_{μ,a} = conj W`, `θ_{μ,a+1} θ_{μ,a}` being the
translation by `2L`, `W` is invariant under the translations by `2Lj` in the direction `μ`. -/
theorem update_add_two_mul_eq {W : (Fin (d + 1) → ℝ) → ℂ} {μ : Fin (d + 1)} {L : ℝ}
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * L - x μ)) = conj (W x))
    (x : Fin (d + 1) → ℝ) (j : ℤ) :
    W (Function.update x μ (x μ + 2 * L * j)) = W x := by
  have hstep : ∀ y, W (Function.update y μ (y μ + 2 * L)) = W y := fun y ↦ by
    have h1 := hM1 1 (Function.update y μ (- y μ))
    have h0 := hM1 0 y
    simp only [Function.update_self, Function.update_idem, Int.cast_one, Int.cast_zero, mul_zero,
      zero_mul, zero_sub] at h1 h0
    rw [show 2 * 1 * L - -y μ = y μ + 2 * L by ring] at h1
    rw [h1, h0, Complex.conj_conj]
  have hnat : ∀ (j : ℕ) y, W (Function.update y μ (y μ + 2 * L * j)) = W y := by
    intro j
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      have := hstep (Function.update y μ (y μ + 2 * L * j))
      simp only [Function.update_self, Function.update_idem] at this
      push_cast
      rw [show y μ + 2 * L * (j + 1) = y μ + 2 * L * j + 2 * L by ring, this, ih]
  rcases Int.eq_nat_or_neg j with ⟨j, rfl | rfl⟩
  · exact_mod_cast hnat j x
  · have := hnat j (Function.update x μ (x μ + 2 * L * (-(j : ℤ))))
    simp only [Function.update_self, Function.update_idem] at this
    push_cast at this ⊢
    rw [show x μ + 2 * L * -(j : ℝ) + 2 * L * j = x μ by ring, Function.update_eq_self] at this
    exact this.symm

/-- Residues modulo the period `2 (r + 1)` give the same values of `W` in the direction `μ`. -/
theorem update_mul_eq_of_mod_eq {W : (Fin (d + 1) → ℝ) → ℂ} {μ : Fin (d + 1)} {ε : ℝ} {r : ℕ}
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (x : Fin (d + 1) → ℝ) {a b : ℕ} (hab : a % (2 * (r + 1)) = b % (2 * (r + 1))) (c : ℝ) :
    W (Function.update x μ (ε * (a + c))) = W (Function.update x μ (ε * (b + c))) := by
  have h := update_add_two_mul_eq hM1 (Function.update x μ (ε * (b + c)))
    ((a / (2 * (r + 1)) : ℕ) - (b / (2 * (r + 1)) : ℕ))
  simp only [Function.update_self, Function.update_idem] at h
  rw [← h]
  congr 2
  have ha := Nat.div_add_mod a (2 * (r + 1))
  have hb := Nat.div_add_mod b (2 * (r + 1))
  have ha' : (a : ℝ) = 2 * (r + 1) * (a / (2 * (r + 1)) : ℕ) + (a % (2 * (r + 1)) : ℕ) := by
    exact_mod_cast ha.symm
  have hb' : (b : ℝ) = 2 * (r + 1) * (b / (2 * (r + 1)) : ℕ) + (b % (2 * (r + 1)) : ℕ) := by
    exact_mod_cast hb.symm
  rw [hab] at ha'
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  linear_combination ε * ha' - ε * hb'

/-! ### The mirrored transfer representation on the Wilson torus -/

section Torus

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)] (μ : Fin (d + 1)) {n : ℕ} (m : Fin d → ℕ)
  [∀ j, NeZero (m j)] (h₀ : 𝔫 μ = n + 2) (hm : ∀ j, 𝔫 (μ.succAbove j) = m j)
  (ε : ℝ) (W : (Fin (d + 1) → ℝ) → ℂ)

/-- **The sourced Wilson weights of the torus**: `e^{(W(x(p)) - β)(n - Re tr ρ(U_p))}`. -/
def torusWeight (p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) (g : G) : ℂ :=
  sourceWeight ρ β (W (rectBarycentre ε p)) g

/-- The weights of the layered lattice of the time split. -/
def torusLayerWeight
    (q : LatticePlaquette (Fin (n + 2) × ∀ j : Fin d, ZMod (m j)) (Fin (d + 1))) (g : G) : ℂ :=
  torusWeight ρ β 𝔫 ε W ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm q) g

omit [MeasurableMul₂ G] [MeasurableInv G] [∀ ν, NeZero (𝔫 ν)] [∀ j, NeZero (m j)] in
include hρ in
theorem measurable_torusLayerWeight (q) :
    Measurable (torusLayerWeight ρ β 𝔫 μ m h₀ hm ε W q) :=
  measurable_sourceWeight ρ β hρ _

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [∀ j, NeZero (m j)] in
theorem norm_torusLayerWeight_le (q) (g : G) :
    ‖torusLayerWeight ρ β 𝔫 μ m h₀ hm ε W q g‖ ≤ ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
      Real.exp (‖W (rectBarycentre ε p) - β‖ * (2 * Fintype.card n')) :=
  (norm_sourceWeight_le ρ β _ g).trans (Finset.single_le_sum
    (f := fun p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)) ↦
      Real.exp (‖W (rectBarycentre ε p) - β‖ * (2 * Fintype.card n')))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ _))

variable (ν : Measure G) [IsProbabilityMeasure ν]

/-- The layer operators `M_t` of the sourced Wilson torus. -/
def torusLayerOp (t : Fin (n + 2)) :=
  layerWeightOp (crossUnit m) ν (measurable_torusLayerWeight ρ β hρ 𝔫 μ m h₀ hm ε W)
    (norm_torusLayerWeight_le ρ β 𝔫 μ m h₀ hm ε W) t

/-- The transfer operators `K_t` of the sourced Wilson torus. -/
def torusTransferOp (t : Fin (n + 2)) :=
  layerTransferOp (crossUnit m) ν (measurable_torusLayerWeight ρ β hρ 𝔫 μ m h₀ hm ε W)
    (norm_torusLayerWeight_le ρ β 𝔫 μ m h₀ hm ε W) t

open Fin.NatCast in
/-- **The slab operator** `Y = M₀ K₀ M₁ ⋯ K_{r-1} M_r` of the sourced Wilson torus. -/
def torusSlabOp (r : ℕ) :=
  (List.ofFn fun s : Fin r ↦ torusLayerOp ρ β hρ 𝔫 μ m h₀ hm ε W ν ((s : ℕ) : Fin (n + 2)) *
    torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν ((s : ℕ) : Fin (n + 2))).prod *
    torusLayerOp ρ β hρ 𝔫 μ m h₀ hm ε W ν ((r : ℕ) : Fin (n + 2))

open Fin.NatCast in
/-- **[Y] (6.4) with the mirror structure on the Wilson torus** ([Y] Lemma 6.4 (3)): for a
source `W` with (M1) and (M2) in the direction `μ`, cells of side `ε (r + 1)` and
`𝔫 μ = n + 2 = N · 2 (r + 1)`, the partition function of the torus is
`Tr (Y K⁰ Y† K⁰)^N`, `Y` the slab operator and `K⁰ = K_r` the transfer operator across a face. -/
theorem integral_prod_rectTorus_eq_tsum_inner_pow [ν.IsInvInvariant] {r N : ℕ}
    (hn : n + 2 = N * (2 * (r + 1)))
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (hM2 : ∀ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)), (p.dir1 = μ ∨ p.dir2 = μ) →
      (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) → W (rectBarycentre ε p) = 0)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ
      (Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ ν))) :
    ∫ U, ∏ p, torusWeight ρ β 𝔫 ε W p (plaquetteHolonomy (rectUnit 𝔫) U p)
        ∂(Measure.pi fun _ ↦ ν) =
      ∑' j, ⟪b j, ((torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r *
        torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν (r : Fin (n + 2)) *
        ContinuousLinearMap.adjoint (torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r) *
        torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν (r : Fin (n + 2))) ^ N) (b j)⟫_ℂ := by
  have hP : 2 * (r + 1) ∣ n + 2 := ⟨N, by rw [hn]; ring⟩
  have hlt : ∀ x, x < 2 * (r + 1) → x < n + 2 := fun x hx ↦
    lt_of_lt_of_le hx (Nat.le_of_dvd (by omega) hP)
  have hval : ∀ x, x < 2 * (r + 1) → ((x : ℕ) : Fin (n + 2)).val = x := fun x hx ↦ by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (hlt x hx)]
  set f := torusLayerWeight ρ β 𝔫 μ m h₀ hm ε W with hfdef
  -- the weights through the barycentres
  have hsp_eq : ∀ (t : Fin (n + 2)) q, f (spatialPlaquette t q) = sourceWeight ρ β
      (W (Function.update (rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm
        (spatialPlaquette 0 q))) μ (ε * (t.val + 1 / 2)))) := fun t q ↦ by
    funext g
    simp only [hfdef, torusLayerWeight, torusWeight]
    rw [rectBarycentre_spatial 𝔫 μ m h₀ hm ε t q]
  have htm_eq : ∀ (t : Fin (n + 2)) b, f (timePlaquette t b) = sourceWeight ρ β
      (W (Function.update (rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm
        (timePlaquette 0 b))) μ (ε * (t.val + 1)))) := fun t b ↦ by
    funext g
    simp only [hfdef, torusLayerWeight, torusWeight]
    rw [rectBarycentre_time 𝔫 μ m h₀ hm ε t b]
  have hmod : ∀ t : ℕ, ((t + 2 * (r + 1) : ℕ) : Fin (n + 2)).val % (2 * (r + 1)) =
      ((t : ℕ) : Fin (n + 2)).val % (2 * (r + 1)) := fun t ↦ by
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_mod_of_dvd _ hP, Nat.mod_mod_of_dvd _ hP,
      Nat.add_mod_right]
  -- the hypotheses of the mirrored representation
  have hper : ∀ t : ℕ, (∀ q, f (spatialPlaquette ((t + 2 * (r + 1) : ℕ) : Fin (n + 2)) q) =
        f (spatialPlaquette (t : Fin (n + 2)) q)) ∧
      ∀ b, f (timePlaquette ((t + 2 * (r + 1) : ℕ) : Fin (n + 2)) b) =
        f (timePlaquette (t : Fin (n + 2)) b) := fun t ↦
    ⟨fun q ↦ by rw [hsp_eq, hsp_eq, update_mul_eq_of_mod_eq hM1 _ (hmod t)],
      fun b ↦ by rw [htm_eq, htm_eq, update_mul_eq_of_mod_eq hM1 _ (hmod t)]⟩
  have hzero : ∀ (t : ℕ) (a : ℤ), t < 2 * (r + 1) → ((t : ℝ) + 1 = a * (r + 1)) → ∀ b,
      f (timePlaquette (t : Fin (n + 2)) b) = sourceWeight ρ β 0 := fun t a ht hta b ↦ by
    funext g
    simp only [hfdef, torusLayerWeight, torusWeight]
    rw [hM2 _ (dir_timePlaquette 𝔫 μ m h₀ hm _ b) ⟨a, ?_⟩]
    rw [rectBarycentre_time, Function.update_self, hval t ht, hta]
    ring
  have hface : ∀ b, f (timePlaquette ((r + 1 + r : ℕ) : Fin (n + 2)) b) =
      f (timePlaquette ((r : ℕ) : Fin (n + 2)) b) := fun b ↦ by
    rw [hzero (r + 1 + r) 2 (by omega) (by push_cast; ring) b,
      hzero r 1 (by omega) (by push_cast; ring) b]
  have hsp : ∀ s ≤ r, ∀ q g, f (spatialPlaquette ((r + 1 + s : ℕ) : Fin (n + 2)) q) g =
      conj (f (spatialPlaquette ((r - s : ℕ) : Fin (n + 2)) q) g) := fun s hs q g ↦ by
    rw [hsp_eq, hsp_eq, conj_sourceWeight, hval _ (by omega), hval _ (by omega)]
    have h := hM1 1 (Function.update (rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm
      (spatialPlaquette 0 q))) μ (ε * (((r - s : ℕ) : ℝ) + 1 / 2)))
    simp only [Function.update_self, Function.update_idem] at h
    rw [← h]
    congr 3
    push_cast [hs]
    ring
  have htm : ∀ s < r, ∀ b g, f (timePlaquette ((r + 1 + s : ℕ) : Fin (n + 2)) b) g =
      conj (f (timePlaquette ((r - 1 - s : ℕ) : Fin (n + 2)) b) g) := fun s hs b g ↦ by
    rw [htm_eq, htm_eq, conj_sourceWeight, hval _ (by omega), hval _ (by omega)]
    have h := hM1 1 (Function.update (rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm
      (timePlaquette 0 b))) μ (ε * (((r - 1 - s : ℕ) : ℝ) + 1)))
    simp only [Function.update_self, Function.update_idem] at h
    rw [← h]
    congr 3
    have h1 : ((r - 1 - s : ℕ) : ℝ) = r - 1 - s := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + s ≤ r)]
      push_cast
      ring
    rw [h1]
    push_cast
    ring
  have hinv : ∀ p g, torusWeight ρ β 𝔫 ε W p g⁻¹ = torusWeight ρ β 𝔫 ε W p g := fun p g ↦
    sourceWeight_inv ρ β _ g
  rw [integral_prod_plaquette_rectTorus_eq_layer 𝔫 μ m h₀ hm ν hinv]
  have h := integral_prod_plaquette_eq_tsum_inner_pow (crossUnit m) ν hn
    (measurable_torusLayerWeight ρ β hρ 𝔫 μ m h₀ hm ε W)
    (norm_torusLayerWeight_le ρ β 𝔫 μ m h₀ hm ε W) hper hface hsp htm
    (fun t b c g ↦ sourceWeight_conj ρ β _ c g) (fun t b g ↦ sourceWeight_inv ρ β _ g)
    (torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν) (torusLayerOp ρ β hρ 𝔫 μ m h₀ hm ε W ν)
    (hasL2Kernel_layerTransferOp _ _ _ _) (coeFn_layerWeightOp _ _ _ _) b
  simp only [zero_add] at h
  exact h

end Torus

/-! ### The face operator of the torus is `T T†` -/

/-- A scalar multiple of an operator with a kernel has the scaled kernel. -/
theorem _root_.MeasureTheory.HasL2Kernel.smul {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ₁ : Measure X} {μ₂ : Measure Y} {K : Lp ℂ 2 μ₁ →L[ℂ] Lp ℂ 2 μ₂}
    {k : Y × X → ℂ} (hK : HasL2Kernel K k) (a : ℂ) :
    HasL2Kernel (a • K) fun p ↦ a * k p := by
  intro g
  change ((a • K g : Lp ℂ 2 μ₂) : Y → ℂ) =ᵐ[μ₂] _
  filter_upwards [hK g, Lp.coeFn_smul a (K g)] with y hy hs
  rw [hs, Pi.smul_apply, hy, smul_eq_mul, ← integral_const_mul]
  simp only [mul_assoc]

section Face

variable {S : Type*} [AddCommGroup S] [Fintype S] {k n : ℕ} (es : Fin k → S)
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (ν : Measure G)
  [IsProbabilityMeasure ν]

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure ν] in
/-- **Across a face the transfer kernel is a multiple of the face kernel** when the time-like
plaquettes carry a multiple of the Wilson bond weight. -/
theorem layerKernel_eq_mul_faceKernel
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} {t : Fin (n + 2)} {c : ℝ}
    (hf : ∀ b g, f (timePlaquette t b) g = ((c * bondWeight ρ β g : ℝ) : ℂ))
    (q : (LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) :
    layerKernel es ν f t q = (c : ℂ) ^ Fintype.card (LatticeLink S (Fin k)) *
      (faceKernel ρ ν β (fun b : LatticeLink S (Fin k) ↦ b.site)
        (fun b ↦ b.site + es b.dir) q : ℂ) := by
  rw [faceKernel, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [layerTimeWeight, faceWeight, hf, Complex.ofReal_prod, Complex.ofReal_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [← bondWeight_inv]
  congr 2
  group

variable [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

/-- **The transfer operator across a face is `T T†` with `T` Hilbert–Schmidt** ([Y] Lemma 6.4
(2)) when the time-like plaquettes carry a nonnegative multiple of the Wilson bond weight. -/
theorem exists_eq_comp_adjoint_of_face (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    (hβ : 0 ≤ β) {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ}
    {t : Fin (n + 2)} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ b g, f (timePlaquette t b) g = ((c * bondWeight ρ β g : ℝ) : ℂ))
    {K : Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν)}
    (hK : HasL2Kernel K (layerKernel es ν f t)) :
    ∃ T : Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦
        stdGaussianPi ((n' × n') ⊕ (n' × n'))) →L[ℂ]
        Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν),
      (∀ {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦
        stdGaussianPi ((n' × n') ⊕ (n' × n'))))), ∑' i, ‖T (c i)‖ₑ ^ 2 ≠ ∞) ∧
      K = T ∘L ContinuousLinearMap.adjoint T := by
  set sF : LatticeLink S (Fin k) → S := fun b ↦ b.site
  set tF : LatticeLink S (Fin k) → S := fun b ↦ b.site + es b.dir
  have hB := memLp_faceFeature ρ ν hρ hβ sF tF
  have hB' : MemLp (fun p ↦ (faceFeature ρ ν β sF tF (p.2, p.1) : ℂ)) 2
      ((Measure.pi fun _ : LatticeLink S (Fin k) ↦ stdGaussianPi ((n' × n') ⊕ (n' × n'))).prod
        (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν)) :=
    hB.comp_measurePreserving Measure.measurePreserving_swap
  have hk0 : MemLp (fun p ↦ (faceKernel ρ ν β sF tF p : ℂ)) 2
      ((Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν).prod
        (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν)) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp
      (stronglyMeasurable_faceKernel ρ ν hρ β sF tF).measurable).aestronglyMeasurable _
      (ae_of_all _ fun p ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (faceKernel_nonneg ρ ν β sF tF p)]
        exact faceKernel_le ρ ν β sF tF p)
  obtain ⟨-, hKT, hHS⟩ := faceTransfer_eq_comp_adjoint ρ ν hρ hβ sF tF
    (hasL2Kernel_integralOperator _ hk0) (hasL2Kernel_integralOperator _ hB)
    (hasL2Kernel_integralOperator _ hB')
  set T₀ := integralOperator (fun p ↦ (faceFeature ρ ν β sF tF p : ℂ)) hB
  set a : ℝ := Real.sqrt (c ^ Fintype.card (LatticeLink S (Fin k)))
  have ha : (a : ℂ) * conj (a : ℂ) = (c : ℂ) ^ Fintype.card (LatticeLink S (Fin k)) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (pow_nonneg hc _)]
    push_cast
    ring
  refine ⟨(a : ℂ) • T₀, fun c' ↦ ?_, ?_⟩
  · simp only [_root_.smul_apply, enorm_smul, mul_pow]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) (hHS c')
  · have hK' : HasL2Kernel ((c : ℂ) ^ Fintype.card (LatticeLink S (Fin k)) •
        integralOperator (fun p ↦ (faceKernel ρ ν β sF tF p : ℂ)) hk0) (layerKernel es ν f t) := by
      have h := (hasL2Kernel_integralOperator _ hk0).smul
        ((c : ℂ) ^ Fintype.card (LatticeLink S (Fin k)))
      have he : (fun p ↦ (c : ℂ) ^ Fintype.card (LatticeLink S (Fin k)) *
          (faceKernel ρ ν β sF tF p : ℂ)) = layerKernel es ν f t :=
        funext fun q ↦ (layerKernel_eq_mul_faceKernel ρ β es ν hf q).symm
      rwa [he] at h
    rw [hK.unique hK', hKT, map_smulₛₗ, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul, ← ha]

end Face

end LatticeGauge
