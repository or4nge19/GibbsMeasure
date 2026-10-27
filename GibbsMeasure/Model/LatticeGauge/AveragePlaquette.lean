/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimate
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Tower
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion

/-!
# The plaquettes of the block averages (CMP 98 Propositions 1 and 2)

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, §B,
Propositions 1–2 (pp. 23–25), for the carrier's double-contour average (0.4) of CMP 109
(`torusBlockAverageMap`; CMP 98 (42) uses one contour per site, and Bałaban notes that the
propositions extend to such variants).

## Main results

* `norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`: **Proposition 1** ((51)):
  if the plaquettes within `(2 d + 3) L + 1` of the centre of the block `z` are within `δ` of `1`
  and `42 κ L² δ ≤ 1`, the coarse plaquette `(z; μ ν)` is within `L² δ + C₀ (L² δ)²` of `1`,
  `C₀ = 432 κ²`, `κ = π (d + 1) (2 d + 3)`: leading constant `1`, `C₀` depending only on `d`.
  The cruder global bound `(4 + 2 π (d + 1)²) L² δ` of `CoarsePlaquette.lean` needs no
  smallness.
* `norm_plaquetteHolonomy_towerBlockAverageMap_sub_one_le_iterate`: Proposition 1 along the
  tower, with the bound `Φᵏ(a)`, `Φ(x) = L² x + C₀ (L² x)²`;
  `iterate_sq_add_le`: Bałaban's induction (53), `Φʲ(a) ≤ aⱼ + 2 C₀ aⱼ²`, `aⱼ = L^{2j} a`.
* `norm_plaquetteHolonomy_towerBlockAverageMap_sub_one_le_of_sq`: **Proposition 2** ((54)): if the
  plaquettes of the field on the lattice of spacing `η = L⁻ᵏ` are within `α₀ η²` of `1` ((52)),
  `L ≥ 2` and `C₀ α₀ ≤ 1/3`, the plaquettes of the `k`-fold average are within
  `α₀ + 2 C₀ α₀² < 2 α₀` of `1`, uniformly in `k`.

## The steps of Bałaban's proof

* **The axial gauge from a site** (`baseAxial`, offsets `Abelian.torusOffset`, Bałaban's
  `V₀ = V^{v₀}`): its link `⟨x, μ⟩` is within `|x - y| δ` of `1` (`norm_baseAxial_sub_one_le`,
  the bound before (46)), since the axial words to `x` and `x + e_μ` differ by moving one step past
  the segments of the later directions (`norm_pathHolonomy_cons_sub_append_le_of_near`, reading
  only the plaquettes within `|w| + 1` of the start).
* **One averaging step near `1`** (`norm_torusBlockAverageMap_sub_one_sub_le`, the estimates
  before (47)): for a field `exp (i Z)` with `‖Z‖ ≤ s` on the links read by the coarse link `c`,
  the coarse link is `1 + i (Q Z)(c)` up to `42 (ℓ s)²`, `ℓ = 2 d L + 2 L`,
  `Q = linearAverageC`, and `‖Q Z (c)‖ ≤ 2 ℓ s` (`norm_linearAverageC_le`).
* **The identity (48)** (`curlC_linearAverageC`): the curl of `Q Z` on a coarse plaquette is the
  block average of the curls of `Z` over the `L × L` squares; with (49)
  (`norm_curlC_le_of_eq_exp`) this gives `‖curl (Q Z)‖ ≤ L² (δ + 12 s²)`
  (`norm_curlC_linearAverageC_le`). A plaquette of four links `1 + aᵢ` is `1 + a₁ + a₂ - a₃ - a₄`
  to second order (`norm_mul_mul_inv_mul_inv_sub_le`, `norm_mul_mul_inv_mul_inv_sub_le_of_le`).

Bałaban's `Δ(p')` (four blocks) is here the ball of radius `(2 d + 3) L + 1` about the centre of
the block, since the double-contour average reads the links within `2 d L + 2 L` of the centre of
its initial block. CMP 99a uses Proposition 2 in the proof of its Theorem 2 (the reformulation
of (1.35), before (1.65)) and in its §F (before (1.128)), in the form
`|∂Ū^j - 1| < α₀ L^{2j} η² + 2 C (α₀ L^{2j} η²)² < 2 α₀ L^{2j} η²` for every `j ≤ k`: every level
is the iterate bound (`norm_plaquetteHolonomy_towerBlockAverageMap_sub_one_le_iterate` with
`iterate_sq_add_le`). Bałaban's locality remark after (54) (it suffices to assume (52) on the
blocks of the four corners) is the local form of Proposition 1 here; its iteration along the
tower is not stated.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι : Type*}

/-! ### Exchanging steps near a site of the torus -/

section TorusSwap

variable [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {M : ℕ} [NeZero M]

omit [CStarAlgebra A] in
/-- A path of length `k` ends within `k` of its start. -/
theorem torusDist_pathEnd_le (x : ι → ZMod M) (w : List (ι × Bool)) :
    torusDist (pathEnd (Pi.single · 1) x w) x ≤ w.length := by
  induction w generalizing x with
  | nil => simp [torusDist_self]
  | cons s w ih =>
    rw [pathEnd_cons, List.length_cons]
    push_cast
    have h₁ := ih (stepTarget (Pi.single · 1) x s)
    have h₂ := Abelian.torusDist_stepTarget_le x s
    linarith [torusDist_triangle (pathEnd (Pi.single · 1) (stepTarget (Pi.single · 1) x s) w)
      (stepTarget (Pi.single · 1) x s) x]

omit [CStarAlgebra A] in
theorem torusDist_sub_single_le (x : ι → ZMod M) (κ : ι) :
    torusDist (x - Pi.single κ 1) x ≤ 1 := by
  have h := torusDist_add_single_le (x - Pi.single κ 1) κ
  rwa [sub_add_cancel] at h

/-- **Moving one step past a word, near a site of the torus**: if the plaquettes within
`|w| + 1` of `x` are within `δ` of `1`, moving the step `a` past the word `w` from `x` changes
the transport by at most `|w| δ`. -/
theorem norm_pathHolonomy_cons_sub_append_le_of_near
    {U : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ) (a : ι × Bool)
    (w : List (ι × Bool)) (x : ι → ZMod M)
    (hU : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site x ≤ w.length + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy (Pi.single · 1) U x (a :: w) : unitary A) : A) -
      pathHolonomy (Pi.single · 1) U x (w ++ [a])‖ ≤ w.length * δ := by
  refine norm_pathHolonomy_cons_sub_append_le_of_forall_take a w x fun k hk ↦ ?_
  set z := pathEnd (Pi.single · (1 : ZMod M)) x (w.take k)
  have hz : torusDist z x ≤ k := by
    refine (torusDist_pathEnd_le x (w.take k)).trans ?_
    rw [List.length_take]
    exact_mod_cast min_le_left _ _
  have hk' : (k : ℝ) + 2 ≤ w.length + 1 := by
    have : k + 2 ≤ w.length + 1 := by omega
    exact_mod_cast this
  refine norm_pathHolonomy_pair_sub_le_of_near hδ z a w[k] fun p hp ↦ hU p ?_
  have h₁ := torusDist_sub_single_le z a.1
  have h₂ := torusDist_sub_single_le z (w[k]).1
  have h₃ := torusDist_sub_single_le (z - Pi.single a.1 1) (w[k]).1
  have t₁ := torusDist_triangle (z - Pi.single a.1 1) z x
  have t₂ := torusDist_triangle (z - Pi.single (w[k]).1 1) z x
  have t₃ := torusDist_triangle (z - Pi.single a.1 1 - Pi.single (w[k]).1 1)
    (z - Pi.single a.1 1) x
  beta_reduce at hp
  rcases hp with hp | hp | hp | hp <;> rw [hp] <;> linarith

end TorusSwap

/-! ### The axial gauge from a site -/

section BaseAxial

variable [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {M : ℕ} [NeZero M]

/-- The frame of the axial gauge from `y`: the transport of `U` from `y` to `x` along the axial
word (directions in the order of `Finset.univ.toList`) of the offset `Abelian.torusOffset y x`. -/
noncomputable def baseFrame {G : Type*} [Group G] (U : LatticeLink (ι → ZMod M) ι → G)
    (y x : ι → ZMod M) : G :=
  pathHolonomy (Pi.single · 1) U y
    (axialWord (Finset.univ : Finset ι).toList (Abelian.torusOffset y x))

/-- **The axial gauge from the site `y`** (T. Bałaban, CMP 98 (1985), 17, the gauge `V₀ = V^{v₀}`
of the proof of Proposition 1): the gauge transform of `U` by the frames `baseFrame`, after which
the transport along every axial word from `y` is `1` (`pathHolonomy_baseAxial`). -/
noncomputable def baseAxial {G : Type*} [Group G] (U : LatticeLink (ι → ZMod M) ι → G)
    (y : ι → ZMod M) : LatticeLink (ι → ZMod M) ι → G :=
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (baseFrame U y) U

omit [Fintype ι] [LinearOrder ι] [NeZero M] in
theorem Abelian.torusOffset_self (y : ι → ZMod M) : Abelian.torusOffset y y = 0 := by
  funext κ
  simp [Abelian.torusOffset, ZMod.valMinAbs_zero]

omit [NeZero M] in
theorem pathHolonomy_baseAxial {G : Type*} [Group G] (U : LatticeLink (ι → ZMod M) ι → G)
    (y x : ι → ZMod M) :
    pathHolonomy (Pi.single · 1) (baseAxial U y) y
      (axialWord (Finset.univ : Finset ι).toList (Abelian.torusOffset y x)) = 1 := by
  rw [baseAxial, pathHolonomy_gaugeTransform, Abelian.pathEnd_axialWord_torusOffset, baseFrame,
    baseFrame, Abelian.torusOffset_self, axialWord_zero, pathHolonomy_nil, one_mul, mul_inv_cancel]

/-- **The links of the axial gauge from `y` are near `1`** (CMP 98 (1985), 17, proof of
Proposition 1, before (46): `|V₀(x, x + e_μ) - 1| < (|x₁ - y₁| + ⋯ + |x_{μ-1} - y_{μ-1}|) α₀`):
if the plaquettes within `|x - y| + 1` of `y` are within `δ` of `1` and the coordinate `μ` of `x`
does not reach the seam of the torus, the link `⟨x, μ⟩` of `baseAxial U y` is within `|x - y| δ`
of `1`, `|·|` the `ℓ¹` distance `torusDist`. The axial words to `x` and to `x + e_μ` differ by
moving one step past the segments of the directions after `μ`, one plaquette per step. -/
theorem norm_baseAxial_sub_one_le {U : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ}
    (hδ : 0 ≤ δ) (y x : ι → ZMod M) (μ : ι)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ torusDist x y + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hwrap : 2 * ((x μ - y μ).valMinAbs + 1) ≤ M) :
    ‖((baseAxial U y ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ torusDist x y * δ := by
  set o := (Finset.univ : Finset ι).toList with ho_def
  have ho : o.Nodup := Finset.nodup_toList _
  obtain ⟨o₁, o₂, ho₁₂⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ μ))
  have hμ' : μ ∉ o₁ ++ o₂ := by
    have h := ho
    rw [ho_def, ho₁₂, List.nodup_middle, List.nodup_cons] at h
    exact h.1
  set n := Abelian.torusOffset y x with hn
  have hsplit (m : ι → ℤ) : axialWord o m = axialWord o₁ m ++
      (List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ)) ++ axialWord o₂ m) := by
    rw [ho_def, ho₁₂, axialWord_append]
    simp only [axialWord, List.flatMap_cons]
  have hc₁ : axialWord o₁ (n + Pi.single μ 1) = axialWord o₁ n :=
    axialWord_congr fun κ hκ ↦ by
      have : κ ≠ μ := fun h ↦ hμ' (List.mem_append_left _ (h ▸ hκ))
      simp [Pi.single_eq_of_ne this]
  have hc₂ : axialWord o₂ (n + Pi.single μ 1) = axialWord o₂ n :=
    axialWord_congr fun κ hκ ↦ by
      have : κ ≠ μ := fun h ↦ hμ' (List.mem_append_right _ (h ▸ hκ))
      simp [Pi.single_eq_of_ne this]
  set V := baseAxial U y
  have hpV : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ torusDist x y + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ :=
    fun p hp' ↦ (norm_plaquetteHolonomy_gaugeTransform_sub_one _ U p).trans_le (hp p hp')
  have hn' : Abelian.torusOffset y (x + Pi.single μ 1) = n + Pi.single μ 1 :=
    Abelian.torusOffset_add_single y x μ hwrap
  have h₀ : pathHolonomy (Pi.single · 1) V y (axialWord o n) = 1 := pathHolonomy_baseAxial U y x
  have h₁ : pathHolonomy (Pi.single · 1) V y (axialWord o (n + Pi.single μ 1)) = 1 := by
    have h := pathHolonomy_baseAxial U y (x + Pi.single μ 1)
    rwa [hn'] at h
  have hend : pathEnd (Pi.single · 1) y (axialWord o n) = x :=
    Abelian.pathEnd_axialWord_torusOffset y x
  have hend' : pathEnd (Pi.single · 1) y (axialWord o (n + Pi.single μ 1)) =
      x + Pi.single μ 1 := by
    have h := Abelian.pathEnd_axialWord_torusOffset y (x + Pi.single μ 1)
    rwa [hn'] at h
  have hlen : ((axialWord o n).length : ℝ) = torusDist x y :=
    Abelian.length_axialWord_torusOffset y x
  set A₁ := axialWord o₁ n
  set A₂ := axialWord o₂ n
  have hA₂ : (A₂.length : ℝ) ≤ torusDist x y := by
    rw [← hlen, hsplit n]
    simp only [List.length_append]
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ A₁.length),
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ (List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ))).length)]
  -- moving a step past `A₂` from the end of a prefix `P`
  have hmove (P : List (ι × Bool)) (a : ι × Bool)
      (hP : (P.length : ℝ) + A₂.length ≤ torusDist x y) :
      ‖((pathHolonomy (Pi.single · 1) V y (P ++ a :: A₂) : unitary A) : A) -
        pathHolonomy (Pi.single · 1) V y (P ++ A₂ ++ [a])‖ ≤ A₂.length * δ := by
    rw [List.append_assoc, pathHolonomy_append, pathHolonomy_append]
    have h := CStarRing.norm_coe_unitary_mul_mul_sub (pathHolonomy (Pi.single · 1) V y P) 1
      (pathHolonomy (Pi.single · 1) V (pathEnd (Pi.single · 1) y P) (a :: A₂))
      (pathHolonomy (Pi.single · 1) V (pathEnd (Pi.single · 1) y P) (A₂ ++ [a]))
    simp only [mul_one] at h
    rw [h]
    refine norm_pathHolonomy_cons_sub_append_le_of_near hδ a A₂ _ fun p hp' ↦ hpV p ?_
    have := torusDist_pathEnd_le y P
    linarith [torusDist_triangle p.site (pathEnd (Pi.single · 1) y P) y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA₂ hδ)
  rcases le_or_gt 0 (n μ) with hnμ | hnμ
  · set P := A₁ ++ List.replicate (n μ).natAbs (μ, true)
    have hd : decide (0 ≤ n μ) = true := by simpa using hnμ
    have e₀ : axialWord o n = P ++ A₂ := by
      rw [hsplit n, hd, List.append_assoc]
    have e₁ : axialWord o (n + Pi.single μ 1) = P ++ (μ, true) :: A₂ := by
      have hd' : decide (0 ≤ (n + Pi.single μ 1 : ι → ℤ) μ) = true := by simp; omega
      have ha : ((n + Pi.single μ 1 : ι → ℤ) μ).natAbs = (n μ).natAbs + 1 := by simp; omega
      rw [hsplit, hc₁, hc₂, hd', ha, List.replicate_succ']
      simp [P]
    have hP : (P.length : ℝ) + A₂.length ≤ torusDist x y := by
      rw [← hlen, e₀]
      simp only [List.length_append, Nat.cast_add, le_refl]
    have h := hmove P (μ, true) hP
    rw [← e₁, h₁, ← e₀, pathHolonomy_append, h₀, one_mul, hend, pathHolonomy_singleton] at h
    simpa [stepTransport, norm_sub_rev] using h
  · set P := A₁ ++ List.replicate ((n μ).natAbs - 1) (μ, false)
    have hd : decide (0 ≤ n μ) = false := by simpa using hnμ
    have e₀ : axialWord o n = P ++ (μ, false) :: A₂ := by
      have hrep : List.replicate (n μ).natAbs (μ, false) =
          List.replicate ((n μ).natAbs - 1) (μ, false) ++ [(μ, false)] := by
        rw [← List.replicate_succ']
        congr 1
        omega
      rw [hsplit n, hd, hrep]
      simp [P, A₁, A₂]
    have e₁ : axialWord o (n + Pi.single μ 1) = P ++ A₂ := by
      have hr : List.replicate ((n + Pi.single μ 1 : ι → ℤ) μ).natAbs
          (μ, decide (0 ≤ (n + Pi.single μ 1 : ι → ℤ) μ)) =
          List.replicate ((n μ).natAbs - 1) (μ, false) := by
        simp only [Pi.add_apply, Pi.single_eq_same]
        rcases eq_or_lt_of_le (show n μ + 1 ≤ 0 by omega) with h | h
        · rw [h, show (n μ).natAbs - 1 = 0 by omega]
          rfl
        · have hd' : decide (0 ≤ n μ + 1) = false := by simp; omega
          rw [hd', show (n μ + 1).natAbs = (n μ).natAbs - 1 by omega]
      rw [hsplit, hc₁, hc₂, hr]
      simp [P]
    have hP : (P.length : ℝ) + A₂.length ≤ torusDist x y := by
      rw [← hlen, e₀]
      simp only [List.length_append, List.length_cons]
      push_cast
      linarith
    have h := hmove P (μ, false) hP
    rw [← e₀, h₀, ← e₁, pathHolonomy_append, h₁, one_mul, hend', pathHolonomy_singleton] at h
    simp only [stepTransport, Bool.false_eq_true, ite_false, add_sub_cancel_right,
      OneMemClass.coe_one] at h
    rw [norm_sub_rev, CStarRing.norm_coe_unitary_inv_sub_one] at h
    exact h

/-- **The links of the axial gauge from `y` within `R` of `y` are within `R δ` of `1`** if the
plaquettes within `R + 1` of `y` are within `δ` of `1` and the torus has side
`M ≥ 2 (R + 1)` (`norm_baseAxial_sub_one_le`). -/
theorem norm_baseAxial_sub_one_le_of_le {U : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ}
    (hδ : 0 ≤ δ) (y : ι → ZMod M) {R : ℕ} (hRM : 2 * (R + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ R + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (l : LatticeLink (ι → ZMod M) ι) (hl : torusDist l.site y ≤ R) :
    ‖((baseAxial U y l : unitary A) : A) - 1‖ ≤ R * δ := by
  have h1 := Abelian.natAbs_valMinAbs_le_torusDist l.site y l.dir
  have h2 : (l.site l.dir - y l.dir).valMinAbs.natAbs ≤ R := by exact_mod_cast h1.trans hl
  have hwrap : 2 * ((l.site l.dir - y l.dir).valMinAbs + 1) ≤ M := by
    have h3 := Int.le_natAbs (a := (l.site l.dir - y l.dir).valMinAbs)
    have h4 : ((l.site l.dir - y l.dir).valMinAbs.natAbs : ℤ) ≤ R := by exact_mod_cast h2
    have h5 : ((2 * (R + 1) : ℕ) : ℤ) ≤ M := by exact_mod_cast hRM
    push_cast at h5
    linarith
  have h := norm_baseAxial_sub_one_le hδ y l.site l.dir (fun p hp' ↦ hp p (by linarith)) hwrap
  exact h.trans (mul_le_mul_of_nonneg_right hl hδ)

end BaseAxial

/-! ### Transports of fields near `1` -/

section Near

variable {X : Type*} [AddCommGroup X] (e : ι → X) {A : Type*} [CStarAlgebra A]

/-- **The transport of a unitary field equal to `exp (i Z)` along a path** is the product of the
exponentials of the step generators (`pathGens`). -/
theorem coe_pathHolonomy_eq_prod_exp (V : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A)
    (x : X) (w : List (ι × Bool))
    (h : ∀ l ∈ pathLinks e x w, (V l : A) = NormedSpace.exp (I • Z l)) :
    ((pathHolonomy e V x w : unitary A) : A) = ((pathGens e Z x w).map NormedSpace.exp).prod := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, Submonoid.coe_mul, pathGens_cons, List.map_cons, List.prod_cons,
      ih _ fun l hl ↦ h l (List.mem_cons_of_mem _ hl)]
    congr 1
    have hs := h _ List.mem_cons_self
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepLink, Bool.false_eq_true, ↓reduceIte] at hs
      simp only [stepTransport, stepGen, Bool.false_eq_true, ↓reduceIte]
      set u := V ⟨x - e μ, μ⟩
      have h₁ : ((u : A) * ((u⁻¹ : unitary A) : A)) = 1 := by
        rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
      calc ((u⁻¹ : unitary A) : A) =
            NormedSpace.exp (-(I • Z ⟨x - e μ, μ⟩)) * ((u : A) * ((u⁻¹ : unitary A) : A)) := by
            rw [hs, ← mul_assoc, exp_neg_mul_exp_cstar, one_mul]
        _ = NormedSpace.exp (-(I • Z ⟨x - e μ, μ⟩)) := by rw [h₁, mul_one]
    · simp only [stepLink, ↓reduceIte] at hs
      simp only [stepTransport, stepGen, ↓reduceIte]
      exact hs

theorem sum_norm_pathGens_le (Z : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) {s : ℝ}
    (h : ∀ l ∈ pathLinks e x w, ‖Z l‖ ≤ s) :
    ((pathGens e Z x w).map (‖·‖)).sum ≤ w.length * s := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [pathGens_cons, List.map_cons, List.sum_cons, List.length_cons]
    have h₁ : ‖stepGen e Z x a‖ ≤ s := by
      have ha := h _ List.mem_cons_self
      obtain ⟨μ, _ | _⟩ := a <;>
        simpa [stepGen, stepLink, norm_smul, Complex.norm_I] using ha
    have h₂ := ih _ fun l hl ↦ h l (List.mem_cons_of_mem _ hl)
    push_cast
    linarith

/-- **The argument of a product of exponentials, to first order**: for a unitary
`u = exp g₁ ⋯ exp gₘ` with `σ = ∑ ‖gₖ‖ ≤ 1/π`, `‖i arg u - ∑ gₖ‖ ≤ ¾ (π σ)² + ¾ σ²`
(CMP 98 (1985), 17, (21)–(31), the step `|(1/i) log V(Γ) - A(Γ)| < O(1) (|A|(Γ))²`). -/
theorem norm_I_smul_argSelfAdjoint_sub_sum_le (u : unitary A) (G : List A)
    (hu : (u : A) = (G.map NormedSpace.exp).prod) {σ : ℝ} (hσ : (G.map (‖·‖)).sum ≤ σ)
    (hσ1 : Real.pi * σ ≤ 1) :
    ‖I • (Unitary.argSelfAdjoint u : A) - G.sum‖ ≤ 3 / 4 * (Real.pi * σ) ^ 2 + 3 / 4 * σ ^ 2 := by
  have hs0 : 0 ≤ (G.map (‖·‖)).sum := List.sum_nonneg (by simp)
  have hσ0 : 0 ≤ σ := hs0.trans hσ
  have hσ1' : σ ≤ 1 := by nlinarith [Real.two_le_pi]
  have hq := NormedSpace.norm_prod_exp_sub_one_sub_sum_le G
  have hqs := real_exp_sub_one_sub_le hs0 (hσ.trans hσ1')
  have hsq : (G.map (‖·‖)).sum ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hs0 hσ 2
  have hu1 : ‖(u : A) - 1‖ ≤ 2 * σ := by
    rw [hu]
    have := norm_prod_exp_sub_one_le G
    linarith [real_exp_sub_one_le hs0 (hσ.trans hσ1')]
  have hu2 : ‖(u : A) - 1‖ < 2 := by nlinarith [Real.two_le_pi]
  set x := Unitary.argSelfAdjoint u
  have hx : ‖x‖ ≤ Real.pi * σ := by
    have := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one u
    nlinarith [Real.pi_pos]
  have hx0 : 0 ≤ ‖(x : A)‖ := norm_nonneg _
  have hexp : (u : A) = NormedSpace.exp (I • (x : A)) := by
    have h := congrArg Subtype.val (expUnitary_argSelfAdjoint hu2)
    rw [selfAdjoint.expUnitary_coe] at h
    exact h.symm
  have hqx := NormedSpace.norm_exp_sub_one_sub_le (I • (x : A))
  rw [norm_smul, Complex.norm_I, one_mul] at hqx
  have hqx' := real_exp_sub_one_sub_le hx0 (hx.trans hσ1)
  have hxsq : ‖(x : A)‖ ^ 2 ≤ (Real.pi * σ) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have e₁ : I • (x : A) - G.sum = ((u : A) - 1 - G.sum) -
      (NormedSpace.exp (I • (x : A)) - 1 - I • (x : A)) := by
    rw [← hexp]
    abel
  rw [e₁]
  refine (norm_sub_le _ _).trans ?_
  rw [← hu] at hq
  nlinarith

end Near

/-! ### One averaging step near `1` -/

section Step

variable [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N]

/-- **One averaging step of a field near `1`, to first order** (CMP 98 (1985), 17, proof of
Proposition 1, before (47)): if the unitary field `V` is `exp (i Z)` with `‖Z‖ ≤ s` on the links
within `ℓ = 2 d L + 2 L` of the centre of the initial block of the coarse link `c` (all the links
read by the double-contour average (0.4) on `c`), and `π ℓ s ≤ 1`, then the coarse link is
`1 + i Q Z` up to `42 (ℓ s)²`, `Q = linearAverageC` the linearised average. -/
theorem norm_torusBlockAverageMap_sub_one_sub_le (V : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (c : LatticeLink (ι → ZMod N) ι) {s : ℝ}
    (hV : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, torusDist l.site (torusBlockCenter L N c.site) ≤
      2 * Fintype.card ι * L + 2 * L → (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s)
    (hs : Real.pi * ((2 * Fintype.card ι * L + 2 * L) * s) ≤ 1) :
    ‖((torusBlockAverageMap L N V c : unitary A) : A) - 1 - I • linearAverageC L N Z c‖ ≤
      42 * ((2 * Fintype.card ι * L + 2 * L) * s) ^ 2 := by
  set y := torusBlockCenter L N c.site
  set ℓ : ℝ := 2 * Fintype.card ι * L + 2 * L with hℓ
  set t := ℓ * s with ht
  have hL0 : 0 < L := NeZero.pos L
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hs0 : 0 ≤ s := by
    obtain ⟨-, h⟩ := hV ⟨y, c.dir⟩ (by rw [torusDist_self]; positivity)
    exact (norm_nonneg _).trans h
  have ht0 : 0 ≤ t := mul_nonneg hℓ0 hs0
  have ht1 : t ≤ 1 := by nlinarith [Real.two_le_pi]
  -- every path of length at most `ℓ` from `y` reads `V = exp (i Z)`
  have hpath (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ ℓ) :
      ((pathHolonomy (Pi.single · 1) V y w : unitary A) : A) =
        ((pathGens (Pi.single · 1) Z y w).map NormedSpace.exp).prod ∧
        ((pathGens (Pi.single · 1) Z y w).map (‖·‖)).sum ≤ t := by
    have hl : ∀ l ∈ pathLinks (Pi.single · (1 : ZMod (L * N))) y w,
        torusDist l.site y ≤ ℓ := fun l hl ↦ (torusDist_le_of_mem_pathLinks hl).trans hw
    refine ⟨coe_pathHolonomy_eq_prod_exp _ V Z y w fun l hl' ↦ (hV l (hl l hl')).1, ?_⟩
    refine (sum_norm_pathGens_le _ Z y w fun l hl' ↦ (hV l (hl l hl')).2).trans ?_
    exact mul_le_mul_of_nonneg_right hw hs0
  have hloop (τ) (hτ : τ ∈ loopIndex (ι := ι) L) :
      ((blockLoopWord L c.dir τ.2.1 τ.2.2).length : ℝ) ≤ ℓ := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 hτ
    have h := Abelian.length_blockLoopWord_le hn hΓ hΓ' c.dir
    rw [hℓ]
    exact_mod_cast h
  have hstr : ((List.replicate L (c.dir, true)).length : ℝ) ≤ ℓ := by
    rw [List.length_replicate]
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
    linarith
  have hπ4 : Real.pi ≤ 4 := Real.pi_le_four
  have hπt : Real.pi * t ≤ 1 := hs
  -- the loops: `i arg (loop) = ∑ generators` to second order
  set loop := fun τ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool) ↦
    pathHolonomy (Pi.single · 1) V y (blockLoopWord L c.dir τ.2.1 τ.2.2)
  set G := fun τ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool) ↦
    pathGens (Pi.single · 1) Z y (blockLoopWord L c.dir τ.2.1 τ.2.2)
  have harg (τ) (hτ : τ ∈ loopIndex (ι := ι) L) :
      ‖I • (Unitary.argSelfAdjoint (loop τ) : A) - (G τ).sum‖ ≤
        3 / 4 * (Real.pi * t) ^ 2 + 3 / 4 * t ^ 2 :=
    norm_I_smul_argSelfAdjoint_sub_sum_le _ _ (hpath _ (hloop τ hτ)).1 (hpath _ (hloop τ hτ)).2
      hπt
  have hargn (τ) (hτ : τ ∈ loopIndex (ι := ι) L) :
      ‖(Unitary.argSelfAdjoint (loop τ) : A)‖ ≤ Real.pi * t := by
    have h1 : ((loop τ : unitary A) : A) = ((G τ).map NormedSpace.exp).prod :=
      (hpath _ (hloop τ hτ)).1
    have h2 : ((G τ).map (‖·‖)).sum ≤ t := (hpath _ (hloop τ hτ)).2
    have hs0' : 0 ≤ ((G τ).map (‖·‖)).sum := List.sum_nonneg (by simp)
    have hu1 : ‖((loop τ : unitary A) : A) - 1‖ ≤ 2 * t := by
      rw [h1]
      have := norm_prod_exp_sub_one_le (G τ)
      have := real_exp_sub_one_le hs0' (h2.trans ht1)
      linarith
    have := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (loop τ)
    have hπ0 := Real.pi_pos
    change ‖Unitary.argSelfAdjoint (loop τ)‖ ≤ _
    nlinarith
  -- the generator `Y` of the average
  set Y : selfAdjoint A := ∑ τ ∈ loopIndex (ι := ι) L,
    loopWeight L τ • Unitary.argSelfAdjoint (loop τ)
  have hw0 (τ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : 0 ≤ loopWeight L τ :=
    (loopWeight_pos hL0 τ).le
  have hLw : ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ = 1 := sum_loopWeight hL0
  have hYc : (Y : A) = ∑ τ ∈ loopIndex (ι := ι) L,
      loopWeight L τ • (Unitary.argSelfAdjoint (loop τ) : A) := by
    simp only [Y, AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul]
  have hYlin : ‖I • (Y : A) - ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ • (G τ).sum‖ ≤
      3 / 4 * (Real.pi * t) ^ 2 + 3 / 4 * t ^ 2 := by
    rw [hYc, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ τ ∈ loopIndex (ι := ι) L,
          ‖I • (loopWeight L τ • (Unitary.argSelfAdjoint (loop τ) : A)) -
            loopWeight L τ • (G τ).sum‖
        = ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ *
            ‖I • (Unitary.argSelfAdjoint (loop τ) : A) - (G τ).sum‖ := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [smul_comm, ← smul_sub, norm_smul, Real.norm_of_nonneg (hw0 τ)]
      _ ≤ ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ *
            (3 / 4 * (Real.pi * t) ^ 2 + 3 / 4 * t ^ 2) :=
          Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left (harg τ hτ) (hw0 τ)
      _ = _ := by rw [← Finset.sum_mul, hLw, one_mul]
  have hYn : ‖(Y : A)‖ ≤ Real.pi * t := by
    rw [hYc]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ τ ∈ loopIndex (ι := ι) L, ‖loopWeight L τ • (Unitary.argSelfAdjoint (loop τ) : A)‖
        ≤ ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ * (Real.pi * t) := by
          refine Finset.sum_le_sum fun τ hτ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw0 τ)]
          exact mul_le_mul_of_nonneg_left (hargn τ hτ) (hw0 τ)
      _ = Real.pi * t := by rw [← Finset.sum_mul, hLw, one_mul]
  -- the straight path
  set Gs := pathGens (Pi.single · 1) Z y (List.replicate L (c.dir, true))
  have hS : ((pathHolonomy (Pi.single · 1) V y (List.replicate L (c.dir, true)) : unitary A) :
      A) = (Gs.map NormedSpace.exp).prod := (hpath _ hstr).1
  have hSs : (Gs.map (‖·‖)).sum ≤ t := (hpath _ hstr).2
  have hSs0 : 0 ≤ (Gs.map (‖·‖)).sum := List.sum_nonneg (by simp)
  have hS1 : ‖((pathHolonomy (Pi.single · 1) V y (List.replicate L (c.dir, true)) : unitary A) :
      A) - 1 - Gs.sum‖ ≤ 3 / 4 * t ^ 2 := by
    rw [hS]
    refine (NormedSpace.norm_prod_exp_sub_one_sub_sum_le Gs).trans ?_
    have := real_exp_sub_one_sub_le hSs0 (hSs.trans ht1)
    have := pow_le_pow_left₀ hSs0 hSs 2
    linarith
  have hS2 : ‖((pathHolonomy (Pi.single · 1) V y (List.replicate L (c.dir, true)) : unitary A) :
      A) - 1‖ ≤ 2 * t := by
    rw [hS]
    have := norm_prod_exp_sub_one_le Gs
    have := real_exp_sub_one_le hSs0 (hSs.trans ht1)
    linarith
  -- the exponential of the generator
  have hYn0 : 0 ≤ ‖(Y : A)‖ := norm_nonneg _
  have hE1 : ‖NormedSpace.exp (I • (Y : A)) - 1 - I • (Y : A)‖ ≤ 3 / 4 * (Real.pi * t) ^ 2 := by
    refine (NormedSpace.norm_exp_sub_one_sub_le _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have := real_exp_sub_one_sub_le hYn0 (hYn.trans hπt)
    have := pow_le_pow_left₀ hYn0 hYn 2
    linarith
  have hE2 : ‖NormedSpace.exp (I • (Y : A)) - 1‖ ≤ 2 * (Real.pi * t) := by
    refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have := real_exp_sub_one_le hYn0 (hYn.trans hπt)
    linarith
  -- the coarse link
  have hU : ((torusBlockAverageMap L N V c : unitary A) : A) =
      NormedSpace.exp (I • (Y : A)) *
        ((pathHolonomy (Pi.single · 1) V y (List.replicate L (c.dir, true)) : unitary A) : A) := by
    change ((blockAverage (Pi.single · 1) L V y c.dir : unitary A) : A) = _
    rw [blockAverage_eq_expUnitary_sum, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
  have hlin : I • linearAverageC L N Z c =
      ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ • (G τ).sum + Gs.sum := by
    simp only [linearAverageC, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, G, Gs, y]
    congr 1
  set S := ((pathHolonomy (Pi.single · 1) V y (List.replicate L (c.dir, true)) : unitary A) : A)
  set E := NormedSpace.exp (I • (Y : A))
  have e₁ : E * S - 1 - (∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ • (G τ).sum + Gs.sum) =
      (E - 1 - I • (Y : A)) + (I • (Y : A) -
        ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ • (G τ).sum) + (S - 1 - Gs.sum) +
          (E - 1) * (S - 1) := by noncomm_ring
  rw [hU, hlin, e₁]
  have h₄ : ‖(E - 1) * (S - 1)‖ ≤ (2 * (Real.pi * t)) * (2 * t) :=
    (norm_mul_le _ _).trans (mul_le_mul hE2 hS2 (norm_nonneg _) (by positivity))
  have := norm_add₄_le (a := E - 1 - I • (Y : A))
    (b := I • (Y : A) - ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ • (G τ).sum)
    (c := S - 1 - Gs.sum) (d := (E - 1) * (S - 1))
  have hπ0 := Real.pi_pos
  have hfin : 3 / 4 * (Real.pi * t) ^ 2 + (3 / 4 * (Real.pi * t) ^ 2 + 3 / 4 * t ^ 2) +
      3 / 4 * t ^ 2 + (2 * (Real.pi * t)) * (2 * t) ≤ 42 * t ^ 2 := by
    have : Real.pi ^ 2 ≤ 16 := by nlinarith
    nlinarith [sq_nonneg t]
  linarith

/-- **The curl of the linearised average is the block average of the curls over the `L × L`
squares** (CMP 98 (1985), 17, (48), for the double-contour average (0.4)): on the coarse
plaquette `(z; μ ν)`, `∑_{n} L^{-d} ∑_{s, t < L} curl Z(y + n + s e_μ + t e_ν)`, `y` the centre
of the block `z`; the contour terms cancel between the four coarse links. -/
theorem curlC_linearAverageC (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (z : ι → ZMod N)
    {μ ν : ι} (h : μ < ν) :
    curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, h⟩ =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s ∈ Finset.range L,
        ∑ t ∈ Finset.range L, curlC (Pi.single · 1) Z
          ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
            t • Pi.single ν 1, μ, ν, h⟩ := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
  have hg : (fun l ↦ g (linearAverageC L N Z l)) =
      Abelian.torusBlockAverage L N (fun l ↦ g (Z l)) := funext (map_linearAverageC g Z)
  rw [map_curlC, hg, Abelian.curl_torusBlockAverage, Abelian.curl_torusLineAverage]
  simp only [map_sum, map_smul, map_curlC, smul_eq_mul]

end Step

/-! ### Plaquettes of fields near `1` -/

section Plaquette

variable [LinearOrder ι] {A : Type*} [CStarAlgebra A] {X : Type*} [AddCommGroup X] (e : ι → X)

/-- The curl at a plaquette is `h(l₁) + h(l₂) - h(l₃) - h(l₄)` around its boundary. -/
theorem curlC_eq_sub (h : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    curlC e h p = h ⟨p.site, p.dir1⟩ + h ⟨p.site + e p.dir1, p.dir2⟩ -
      h ⟨p.site + e p.dir2, p.dir1⟩ - h ⟨p.site, p.dir2⟩ := by
  have h₁ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
  have h₂ : p.site + e p.dir2 - e p.dir2 = p.site := by abel
  simp only [curlC, plaquetteWord, pathGens_cons, pathGens_nil, stepGen, stepTarget, ite_true,
    Bool.false_eq_true, ite_false, h₁, h₂, List.sum_cons, List.sum_nil, add_zero]
  simp only [smul_add, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  abel

/-- **The curl of `Z` is the plaquette of `exp (i Z)` to first order** (CMP 98 (1985), 17, (49)):
`‖curl Z(p)‖ ≤ ‖V(∂p) - 1‖ + ¾ (4 s)²` if `V = exp (i Z)` with `‖Z‖ ≤ s ≤ 1/4` on the links of
`p`. -/
theorem norm_curlC_le_of_eq_exp (V : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) {s : ℝ}
    (hV : ∀ l ∈ pathLinks e p.site (plaquetteWord p),
      (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s) (hs : 4 * s ≤ 1) :
    ‖curlC e Z p‖ ≤ ‖((plaquetteHolonomy e V p : unitary A) : A) - 1‖ + 3 / 4 * (4 * s) ^ 2 := by
  have hP : ((plaquetteHolonomy e V p : unitary A) : A) =
      ((pathGens e Z p.site (plaquetteWord p)).map NormedSpace.exp).prod := by
    rw [plaquetteHolonomy_eq_pathHolonomy]
    exact coe_pathHolonomy_eq_prod_exp e V Z _ _ fun l hl ↦ (hV l hl).1
  have hσ := sum_norm_pathGens_le e Z p.site (plaquetteWord p) fun l hl ↦ (hV l hl).2
  have hlen : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
  rw [hlen] at hσ
  set G := pathGens e Z p.site (plaquetteWord p)
  have hσ0 : 0 ≤ (G.map (‖·‖)).sum := List.sum_nonneg (by simp)
  have hq := NormedSpace.norm_prod_exp_sub_one_sub_sum_le G
  have hq' := real_exp_sub_one_sub_le hσ0 (hσ.trans hs)
  have hsq := pow_le_pow_left₀ hσ0 hσ 2
  have hcurl : ‖curlC e Z p‖ = ‖G.sum‖ := by
    rw [curlC, norm_neg, norm_smul, Complex.norm_I, one_mul]
  rw [hcurl, ← hP] at *
  have e₁ : G.sum = ((plaquetteHolonomy e V p : unitary A) : A) - 1 -
      (((plaquetteHolonomy e V p : unitary A) : A) - 1 - G.sum) := by abel
  rw [e₁]
  refine (norm_sub_le _ _).trans ?_
  linarith

end Plaquette

/-! ### The plaquette of four links near `1` -/

section Square

variable {A : Type*} [CStarAlgebra A]

/-- **The product of four unitaries near `1` to first order**: if `‖uᵢ - 1 - aᵢ‖ ≤ E` and
`‖uᵢ - 1‖ ≤ r`, then `‖u₁ u₂ u₃⁻¹ u₄⁻¹ - 1 - (a₁ + a₂ - a₃ - a₄)‖ ≤ 4 E + 8 r² + 4 r³ + r⁴`. -/
theorem norm_mul_mul_inv_mul_inv_sub_le (u₁ u₂ u₃ u₄ : unitary A) (a₁ a₂ a₃ a₄ : A) {E r : ℝ}
    (h₁ : ‖(u₁ : A) - 1 - a₁‖ ≤ E) (h₂ : ‖(u₂ : A) - 1 - a₂‖ ≤ E)
    (h₃ : ‖(u₃ : A) - 1 - a₃‖ ≤ E) (h₄ : ‖(u₄ : A) - 1 - a₄‖ ≤ E)
    (r₁ : ‖(u₁ : A) - 1‖ ≤ r) (r₂ : ‖(u₂ : A) - 1‖ ≤ r) (r₃ : ‖(u₃ : A) - 1‖ ≤ r)
    (r₄ : ‖(u₄ : A) - 1‖ ≤ r) :
    ‖((u₁ * u₂ * u₃⁻¹ * u₄⁻¹ : unitary A) : A) - 1 - (a₁ + a₂ - a₃ - a₄)‖ ≤
      4 * E + 8 * r ^ 2 + 4 * r ^ 3 + r ^ 4 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans r₁
  set x₁ := (u₁ : A) - 1
  set x₂ := (u₂ : A) - 1
  set y₃ := ((u₃⁻¹ : unitary A) : A) - 1
  set y₄ := ((u₄⁻¹ : unitary A) : A) - 1
  have hinv (u : unitary A) : ((u⁻¹ : unitary A) : A) - 1 + ((u : A) - 1) =
      -((((u⁻¹ : unitary A) : A) - 1) * ((u : A) - 1)) := by
    have h : ((u⁻¹ : unitary A) : A) * (u : A) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    have e : ((((u⁻¹ : unitary A) : A) - 1) * ((u : A) - 1)) =
        ((u⁻¹ : unitary A) : A) * (u : A) - ((u⁻¹ : unitary A) : A) - (u : A) + 1 := by
      noncomm_ring
    rw [e, h]
    abel
  have hy (u : unitary A) (hu : ‖(u : A) - 1‖ ≤ r) :
      ‖((u⁻¹ : unitary A) : A) - 1‖ ≤ r ∧
        ‖((u⁻¹ : unitary A) : A) - 1 + ((u : A) - 1)‖ ≤ r ^ 2 := by
    have hn : ‖((u⁻¹ : unitary A) : A) - 1‖ = ‖(u : A) - 1‖ :=
      CStarRing.norm_coe_unitary_inv_sub_one u
    refine ⟨hn ▸ hu, ?_⟩
    rw [hinv, norm_neg]
    refine (norm_mul_le _ _).trans ?_
    rw [hn, sq]
    exact mul_le_mul hu hu (norm_nonneg _) hr
  obtain ⟨ry₃, hy₃⟩ := hy u₃ r₃
  obtain ⟨ry₄, hy₄⟩ := hy u₄ r₄
  have e : ((u₁ * u₂ * u₃⁻¹ * u₄⁻¹ : unitary A) : A) - 1 - (a₁ + a₂ - a₃ - a₄) =
      (x₁ - a₁) + (x₂ - a₂) + ((y₃ + ((u₃ : A) - 1)) - ((u₃ : A) - 1 - a₃)) +
        ((y₄ + ((u₄ : A) - 1)) - ((u₄ : A) - 1 - a₄)) +
        (x₁ * x₂ + x₁ * y₃ + x₁ * y₄ + x₂ * y₃ + x₂ * y₄ + y₃ * y₄ +
          (x₁ * x₂ * y₃ + x₁ * x₂ * y₄ + x₁ * y₃ * y₄ + x₂ * y₃ * y₄) + x₁ * x₂ * y₃ * y₄) := by
    simp only [x₁, x₂, y₃, y₄, Submonoid.coe_mul]
    noncomm_ring
  rw [e]
  have k2 {a b : A} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a * b‖ ≤ r ^ 2 :=
    (norm_mul_le _ _).trans (by rw [sq]; exact mul_le_mul ha hb (norm_nonneg _) hr)
  have k3 {a b c : A} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) : ‖a * b * c‖ ≤ r ^ 3 :=
    (norm_mul_le _ _).trans (by
      rw [pow_succ]
      exact mul_le_mul (k2 ha hb) hc (norm_nonneg _) (by positivity))
  have k4 {a b c d : A} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (hd : ‖d‖ ≤ r) :
      ‖a * b * c * d‖ ≤ r ^ 4 :=
    (norm_mul_le _ _).trans (by
      rw [pow_succ]
      exact mul_le_mul (k3 ha hb hc) hd (norm_nonneg _) (by positivity))
  have t₁ := norm_sub_le (y₃ + ((u₃ : A) - 1)) ((u₃ : A) - 1 - a₃)
  have t₂ := norm_sub_le (y₄ + ((u₄ : A) - 1)) ((u₄ : A) - 1 - a₄)
  have s2 := norm_add₃_le (a := x₁ * x₂ + x₁ * y₃ + x₁ * y₄ + x₂ * y₃ + x₂ * y₄ + y₃ * y₄)
    (b := x₁ * x₂ * y₃ + x₁ * x₂ * y₄ + x₁ * y₃ * y₄ + x₂ * y₃ * y₄) (c := x₁ * x₂ * y₃ * y₄)
  have s6 : ‖x₁ * x₂ + x₁ * y₃ + x₁ * y₄ + x₂ * y₃ + x₂ * y₄ + y₃ * y₄‖ ≤ 6 * r ^ 2 := by
    have n1 := norm_add_le (x₁ * x₂ + x₁ * y₃ + x₁ * y₄ + x₂ * y₃ + x₂ * y₄) (y₃ * y₄)
    have n2 := norm_add_le (x₁ * x₂ + x₁ * y₃ + x₁ * y₄ + x₂ * y₃) (x₂ * y₄)
    have n3 := norm_add_le (x₁ * x₂ + x₁ * y₃ + x₁ * y₄) (x₂ * y₃)
    have n4 := norm_add_le (x₁ * x₂ + x₁ * y₃) (x₁ * y₄)
    have n5 := norm_add_le (x₁ * x₂) (x₁ * y₃)
    linarith [k2 r₁ r₂, k2 r₁ ry₃, k2 r₁ ry₄, k2 r₂ ry₃, k2 r₂ ry₄, k2 ry₃ ry₄]
  have s4 : ‖x₁ * x₂ * y₃ + x₁ * x₂ * y₄ + x₁ * y₃ * y₄ + x₂ * y₃ * y₄‖ ≤ 4 * r ^ 3 := by
    have n1 := norm_add_le (x₁ * x₂ * y₃ + x₁ * x₂ * y₄ + x₁ * y₃ * y₄) (x₂ * y₃ * y₄)
    have n2 := norm_add_le (x₁ * x₂ * y₃ + x₁ * x₂ * y₄) (x₁ * y₃ * y₄)
    have n3 := norm_add_le (x₁ * x₂ * y₃) (x₁ * x₂ * y₄)
    linarith [k3 r₁ r₂ ry₃, k3 r₁ r₂ ry₄, k3 r₁ ry₃ ry₄, k3 r₂ ry₃ ry₄]
  have s1 := k4 r₁ r₂ ry₃ ry₄
  have f₁ := norm_add₄_le (a := x₁ - a₁) (b := x₂ - a₂)
    (c := (y₃ + ((u₃ : A) - 1)) - ((u₃ : A) - 1 - a₃))
    (d := (y₄ + ((u₄ : A) - 1)) - ((u₄ : A) - 1 - a₄))
  have f₂ := norm_add_le ((x₁ - a₁) + (x₂ - a₂) +
    ((y₃ + ((u₃ : A) - 1)) - ((u₃ : A) - 1 - a₃)) +
    ((y₄ + ((u₄ : A) - 1)) - ((u₄ : A) - 1 - a₄)))
    (x₁ * x₂ + x₁ * y₃ + x₁ * y₄ + x₂ * y₃ + x₂ * y₄ + y₃ * y₄ +
      (x₁ * x₂ * y₃ + x₁ * x₂ * y₄ + x₁ * y₃ * y₄ + x₂ * y₃ * y₄) + x₁ * x₂ * y₃ * y₄)
  linarith

/-- `norm_mul_mul_inv_mul_inv_sub_le` for links `1 + aᵢ` up to `42 t²` with `‖aᵢ‖ ≤ 2 t` and
`42 t ≤ 1`: the plaquette is `1 + a₁ + a₂ - a₃ - a₄` up to `429 t²`. -/
theorem norm_mul_mul_inv_mul_inv_sub_le_of_le (u₁ u₂ u₃ u₄ : unitary A) (a₁ a₂ a₃ a₄ : A)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 42 * t ≤ 1)
    (h₁ : ‖(u₁ : A) - 1 - a₁‖ ≤ 42 * t ^ 2) (h₂ : ‖(u₂ : A) - 1 - a₂‖ ≤ 42 * t ^ 2)
    (h₃ : ‖(u₃ : A) - 1 - a₃‖ ≤ 42 * t ^ 2) (h₄ : ‖(u₄ : A) - 1 - a₄‖ ≤ 42 * t ^ 2)
    (k₁ : ‖a₁‖ ≤ 2 * t) (k₂ : ‖a₂‖ ≤ 2 * t) (k₃ : ‖a₃‖ ≤ 2 * t) (k₄ : ‖a₄‖ ≤ 2 * t) :
    ‖((u₁ * u₂ * u₃⁻¹ * u₄⁻¹ : unitary A) : A) - 1 - (a₁ + a₂ - a₃ - a₄)‖ ≤ 429 * t ^ 2 := by
  have hr (u : unitary A) (a : A) (h : ‖(u : A) - 1 - a‖ ≤ 42 * t ^ 2) (k : ‖a‖ ≤ 2 * t) :
      ‖(u : A) - 1‖ ≤ 2 * t + 42 * t ^ 2 := by
    have e : (u : A) - 1 = ((u : A) - 1 - a) + a := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  have h := norm_mul_mul_inv_mul_inv_sub_le u₁ u₂ u₃ u₄ a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄
    (hr _ _ h₁ k₁) (hr _ _ h₂ k₂) (hr _ _ h₃ k₃) (hr _ _ h₄ k₄)
  refine h.trans ?_
  have hE : 42 * t ^ 2 ≤ t := by
    have := mul_le_mul_of_nonneg_left ht ht0
    linarith
  set r := 2 * t + 42 * t ^ 2 with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr3 : r ≤ 3 * t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have e2 : r ^ 2 ≤ 9 * t ^ 2 :=
    (pow_le_pow_left₀ hr0 hr3 2).trans_eq (by ring)
  have e3 : r ^ 3 ≤ 27 * t ^ 2 := by
    have h3 : r ^ 3 ≤ 27 * t ^ 3 := (pow_le_pow_left₀ hr0 hr3 3).trans_eq (by ring)
    have h3' : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    linarith
  have e4 : r ^ 4 ≤ 81 * t ^ 2 := by
    have h4 : r ^ 4 ≤ 81 * t ^ 4 := (pow_le_pow_left₀ hr0 hr3 4).trans_eq (by ring)
    have h4' : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    linarith
  linarith

end Square

/-! ### The arithmetic of Proposition 2 -/

section Iterate

/-- The iterates of `Φ(x) = L² x + C (L² x)²` from `a ≥ 0` are non-negative. -/
theorem iterate_sq_add_nonneg {L C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (j : ℕ) :
    0 ≤ (fun x ↦ L ^ 2 * x + C * (L ^ 2 * x) ^ 2)^[j] a := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    positivity

/-- **Bałaban's induction (53)** (T. Bałaban, CMP 98 (1985), 17, p. 25): the iterates of the
plaquette bound `Φ(x) = L² x + C (L² x)²` of Proposition 1 from `a ≥ 0` satisfy
`Φʲ(a) ≤ aⱼ + 2 C aⱼ²`, `aⱼ = L^{2j} a`, as long as `aⱼ ≤ α₀`, `C α₀ ≤ 1/3` and `L ≥ 2`
(Bałaban's form `aⱼ + C aⱼ² [1 + L⁻²(1 + C α₀)² + ⋯]`, the bracket at most `2`). -/
theorem iterate_sq_add_le {L C α₀ a : ℝ} (hL : 2 ≤ L) (hC : 0 ≤ C) (hCα : C * α₀ ≤ 1 / 3)
    (ha : 0 ≤ a) : ∀ j : ℕ, L ^ (2 * j) * a ≤ α₀ →
      (fun x ↦ L ^ 2 * x + C * (L ^ 2 * x) ^ 2)^[j] a ≤
        L ^ (2 * j) * a + 2 * C * (L ^ (2 * j) * a) ^ 2
  | 0, _ => by
    simp only [Function.iterate_zero, id_eq, mul_zero, pow_zero, one_mul]
    nlinarith
  | j + 1, hj => by
    have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
    have hb0 : 0 ≤ L ^ (2 * j) * a := by positivity
    have hB : L ^ (2 * (j + 1)) * a = L ^ 2 * (L ^ (2 * j) * a) := by ring
    rw [hB] at hj ⊢
    set b := L ^ (2 * j) * a with hb
    have hbB : 4 * b ≤ L ^ 2 * b := by nlinarith
    have hj' : b ≤ α₀ := by nlinarith
    have ih := iterate_sq_add_le hL hC hCα ha j hj'
    have hδ0 := iterate_sq_add_nonneg (L := L) hC ha j
    rw [Function.iterate_succ_apply']
    set δ := (fun x ↦ L ^ 2 * x + C * (L ^ 2 * x) ^ 2)^[j] a
    set B := L ^ 2 * b with hBdef
    have hB0 : 0 ≤ B := by positivity
    have hCb : C * b ≤ 1 / 12 := by nlinarith
    -- `L² δ ≤ B (1 + 2 C b)`
    have h1 : L ^ 2 * δ ≤ B * (1 + 2 * C * b) := by
      have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ L ^ 2)
      nlinarith
    have hX0 : 0 ≤ L ^ 2 * δ := by positivity
    have h2 : (L ^ 2 * δ) ^ 2 ≤ (B * (1 + 2 * C * b)) ^ 2 := pow_le_pow_left₀ hX0 h1 2
    have h3 : (1 + 2 * C * b) ^ 2 ≤ 49 / 36 := by
      have : 0 ≤ C * b := mul_nonneg hC (by positivity)
      nlinarith
    have h4 : C * (L ^ 2 * δ) ^ 2 ≤ C * B ^ 2 * (49 / 36) := by
      have := mul_le_mul_of_nonneg_left h2 hC
      have h5 : C * (B * (1 + 2 * C * b)) ^ 2 = C * B ^ 2 * (1 + 2 * C * b) ^ 2 := by ring
      have h6 : 0 ≤ C * B ^ 2 := by positivity
      nlinarith
    have h7 : 2 * C * b * B ≤ C * B ^ 2 / 2 := by
      have : 0 ≤ C * B := by positivity
      nlinarith
    show L ^ 2 * δ + C * (L ^ 2 * δ) ^ 2 ≤ B + 2 * C * B ^ 2
    nlinarith

end Iterate

/-! ### Proposition 1 -/

section Proposition1

variable [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The linearised average is bounded by the field near the block**: if `‖Z‖ ≤ s` on the links
within `ℓ = 2 d L + 2 L` of the centre of the initial block of `c`, `‖Q Z (c)‖ ≤ 2 ℓ s`. -/
theorem norm_linearAverageC_le (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) {s : ℝ} (hs : 0 ≤ s)
    (hZ : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, torusDist l.site (torusBlockCenter L N c.site) ≤
      2 * Fintype.card ι * L + 2 * L → ‖Z l‖ ≤ s) :
    ‖linearAverageC L N Z c‖ ≤ 2 * ((2 * Fintype.card ι * L + 2 * L) * s) := by
  set y := torusBlockCenter L N c.site
  have hL0 : 0 < L := NeZero.pos L
  have hpath (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L) :
      ‖(pathGens (Pi.single · 1) Z y w).sum‖ ≤ (2 * Fintype.card ι * L + 2 * L) * s := by
    refine (List.le_sum_of_subadditive (‖·‖) norm_zero.le norm_add_le _).trans ?_
    refine (sum_norm_pathGens_le _ Z y w fun l hl ↦ hZ l ?_).trans ?_
    · exact (torusDist_le_of_mem_pathLinks hl).trans hw
    · exact mul_le_mul_of_nonneg_right hw hs
  have hloop (τ) (hτ : τ ∈ loopIndex (ι := ι) L) :
      ((blockLoopWord L c.dir τ.2.1 τ.2.2).length : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 hτ
    exact_mod_cast Abelian.length_blockLoopWord_le hn hΓ hΓ' c.dir
  have hstr : ((List.replicate L (c.dir, true)).length : ℝ) ≤
      2 * Fintype.card ι * L + 2 * L := by
    rw [List.length_replicate]
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
    linarith
  have hw0 (τ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : 0 ≤ loopWeight L τ :=
    (loopWeight_pos hL0 τ).le
  have hLw : ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ = 1 := sum_loopWeight hL0
  have hsum : ‖∑ τ ∈ loopIndex (ι := ι) L, (loopWeight L τ : ℂ) •
      (pathGens (Pi.single · 1) Z y (blockLoopWord L c.dir τ.2.1 τ.2.2)).sum‖ ≤
        (2 * Fintype.card ι * L + 2 * L) * s := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ τ ∈ loopIndex (ι := ι) L,
          loopWeight L τ * ((2 * Fintype.card ι * L + 2 * L) * s) := by
          refine Finset.sum_le_sum fun τ hτ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 τ)]
          exact mul_le_mul_of_nonneg_left (hpath _ (hloop τ hτ)) (hw0 τ)
      _ = (2 * Fintype.card ι * L + 2 * L) * s := by rw [← Finset.sum_mul, hLw, one_mul]
  have := hpath _ hstr
  simp only [linearAverageC, norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  linarith

omit [NeZero L] [NeZero N] in
/-- The site `y + n + s e_μ + t e_ν` of a fine plaquette of identity (48) is within
`d L + s + t` of `y`. -/
theorem torusDist_blockOffset_add_le {M : ℕ} [NeZero M] (y : ι → ZMod M) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) (s t : ℕ) (μ ν : ι) :
    torusDist (y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1) y ≤
      Fintype.card ι * L + s + t := by
  have h₁ := Abelian.torusDist_add_nsmul_single_le
    (y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1) t ν
  have h₂ := Abelian.torusDist_add_nsmul_single_le (y + ∑ κ, n κ • Pi.single κ 1) s μ
  have h₃ : torusDist (y + ∑ κ, n κ • Pi.single κ (1 : ZMod M)) y ≤ Fintype.card ι * L := by
    rw [sum_zsmul_single_one]
    refine (Abelian.torusDist_add_intCast_le y n).trans ?_
    have : ∀ κ, ((n κ).natAbs : ℝ) ≤ L := fun κ ↦ by
      have := mem_blockOffsets.1 hn κ
      have : (n κ).natAbs ≤ L := by omega
      exact_mod_cast this
    calc ∑ κ, ((n κ).natAbs : ℝ) ≤ ∑ _κ : ι, (L : ℝ) := Finset.sum_le_sum fun κ _ ↦ this κ
      _ = _ := by simp
  linarith [torusDist_triangle (y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
      t • Pi.single ν 1) (y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1) y,
    torusDist_triangle (y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1)
      (y + ∑ κ, n κ • Pi.single κ 1) y]

/-- **Bałaban's (48)–(50) at a coarse plaquette** (T. Bałaban, CMP 98 (1985), 17): if `V` is
`exp (i Z)` with `‖Z‖ ≤ s ≤ 1/4` on the links within `d L + 2 L + 2` of the centre `y` of the
block `z`, and the plaquettes of `V` within `d L + 2 L` of `y` are within `δ` of `1`, the curl of
the linearised average `Q Z` on the coarse plaquette `(z; μ ν)` is at most `L² (δ + 12 s²)`:
it is the block average of the curls of `Z` over the `L × L` squares (`curlC_linearAverageC`),
each within `δ + 12 s²` (`norm_curlC_le_of_eq_exp`). -/
theorem norm_curlC_linearAverageC_le (V : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν)
    {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 4 * s ≤ 1)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N z) ≤ Fintype.card ι * L + 2 * L →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (hZ : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site (torusBlockCenter L N z) ≤ Fintype.card ι * L + 2 * L + 2 →
        (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s) :
    ‖curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩‖ ≤
      L ^ 2 * (δ + 12 * s ^ 2) := by
  set y := torusBlockCenter L N z with hy
  have hfine : ∀ n ∈ blockOffsets (ι := ι) L, ∀ s' ∈ Finset.range L, ∀ t' ∈ Finset.range L,
      ‖curlC (Pi.single · 1) Z ⟨y + ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 +
        t' • Pi.single ν 1, μ, ν, hμν⟩‖ ≤ δ + 12 * s ^ 2 := by
    intro n hn s' hs' t' ht'
    have hsite := torusDist_blockOffset_add_le y hn s' t' μ ν
    have hs'L : (s' : ℝ) + 1 ≤ L := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hs')
    have ht'L : (t' : ℝ) + 1 ≤ L := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 ht')
    set p : LatticePlaquette (ι → ZMod (L * N)) ι := ⟨y + ∑ κ, n κ • Pi.single κ 1 +
      s' • Pi.single μ 1 + t' • Pi.single ν 1, μ, ν, hμν⟩ with hpdef
    have hpsite : torusDist p.site y ≤ Fintype.card ι * L + 2 * L - 2 := by
      change torusDist (y + ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 +
        t' • Pi.single ν 1) y ≤ _
      linarith
    have h := norm_curlC_le_of_eq_exp (Pi.single · 1) V Z p (s := s) (fun l hl ↦ hZ l (by
      have h4 := torusDist_le_of_mem_pathLinks hl
      have hl4 : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
      rw [hl4] at h4
      linarith [torusDist_triangle l.site p.site y])) hs
    have hpl := hp p (by linarith)
    linarith
  have hK : 0 ≤ δ + 12 * s ^ 2 := by positivity
  rw [curlC_linearAverageC Z z hμν]
  refine (norm_sum_le _ _).trans ?_
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    positivity
  have hrow (n : ι → ℤ) (hn : n ∈ blockOffsets (ι := ι) L) :
      ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s' ∈ Finset.range L, ∑ t' ∈ Finset.range L,
        curlC (Pi.single · 1) Z ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 +
          s' • Pi.single μ 1 + t' • Pi.single ν 1, μ, ν, hμν⟩‖ ≤
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L * (L * (δ + 12 * s ^ 2))) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    have hin (s' : ℕ) (hs' : s' ∈ Finset.range L) :
        ‖∑ t' ∈ Finset.range L, curlC (Pi.single · 1) Z ⟨torusBlockCenter L N z +
          ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 + t' • Pi.single ν 1, μ, ν, hμν⟩‖ ≤
          L * (δ + 12 * s ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun t' ht' ↦ hfine n hn s' hs' t' ht').trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine (Finset.sum_le_sum hin).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum hrow).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_blockOffsets, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
    mul_inv_cancel₀ hLd.ne', one_mul]
  ring

/-- **CMP 98 Proposition 1** (T. Bałaban, CMP 98 (1985), 17, (51), p. 25, for the double-contour
average (0.4) of CMP 109): if the plaquettes within `(2 d + 3) L + 1` of the centre `y` of the
block `z` are within `δ` of `1`, the coarse plaquette `(z; μ ν)` of the average is within
`L² δ + C₀ (L² δ)²` of `1`, with `C₀ = 432 κ²`, `κ = π (d + 1) (2 d + 3)` depending only on `d`,
provided `42 κ L² δ ≤ 1` (Bałaban's `α₀ ≤ c₂'`) and the torus has side
`L N ≥ 2 ((2 d + 3) L + 1)`. Bałaban's proof: the axial gauge from `y`
(`norm_baseAxial_sub_one_le_of_le`), one averaging step to first order
(`norm_torusBlockAverageMap_sub_one_sub_le`, (47)), and (48)–(50)
(`norm_curlC_linearAverageC_le`). -/
theorem norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν)
    {δ : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N z) ≤ (2 * Fintype.card ι + 3) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ) ≤ 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U) ⟨z, μ, ν, hμν⟩ :
        unitary A) : A) - 1‖ ≤
      L ^ 2 * δ + 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        (L ^ 2 * δ) ^ 2 := by
  set y := torusBlockCenter L N z with hy
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hd2 : (2 : ℝ) ≤ Fintype.card ι := by
    have h := Finset.card_le_univ ({μ, ν} : Finset ι)
    rw [Finset.card_pair hμν.ne] at h
    exact_mod_cast h
  have hdL : (2 : ℝ) ≤ Fintype.card ι * L := by nlinarith
  have hπ4 := Real.pi_le_four
  have hπ2 : 2 ≤ Real.pi := Real.two_le_pi
  have hδ0 : 0 ≤ δ :=
    (norm_nonneg _).trans (hp ⟨y, μ, ν, hμν⟩ (by rw [torusDist_self]; positivity))
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.pi / 2 * ((2 * Fintype.card ι + 3) * L * δ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ,
      t = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) * (L ^ 2 * δ) := ⟨_, rfl⟩
  have hR0 : 0 ≤ (2 * Fintype.card ι + 3) * L * δ := by positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht42 : 42 * t ≤ 1 := by
    have : 42 * t =
        42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ) := by
      rw [ht]; ring
    linarith
  have hts : (2 * (Fintype.card ι : ℝ) * L + 2 * L) * s = t := by rw [ht, hs]; ring
  have hst : s ≤ t := by
    rw [← hts]
    have h1 : (1 : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L := by linarith
    have := mul_le_mul_of_nonneg_right h1 hs0
    linarith
  have hRs : (2 * Fintype.card ι + 3) * L * δ ≤ s := by
    rw [hs]
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Real.pi / 2 by linarith) hR0
    linarith
  have hπt : Real.pi * t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hπ4 ht0
    linarith
  -- the axial gauge from `y` and its generator
  set V := baseAxial U y with hVdef
  have hV : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site y ≤ (2 * Fintype.card ι + 3) * L →
      ‖((V l : unitary A) : A) - 1‖ ≤ (2 * Fintype.card ι + 3) * L * δ := fun l hl ↦ by
    have h := norm_baseAxial_sub_one_le_of_le (U := U) hδ0 y
      (R := (2 * Fintype.card ι + 3) * L) hN
      (fun p hp' ↦ hp p (by push_cast at hp'; exact hp')) l (by push_cast; exact hl)
    push_cast at h
    exact h
  set Z : LatticeLink (ι → ZMod (L * N)) ι → A :=
    fun l ↦ (Unitary.argSelfAdjoint (V l) : A) with hZdef
  have hZ : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site y ≤ (2 * Fintype.card ι + 3) * L →
      (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s := by
    intro l hl
    have h1 := hV l hl
    have h2 : ‖((V l : unitary A) : A) - 1‖ < 2 := by linarith
    refine ⟨?_, ?_⟩
    · have h := congrArg Subtype.val (expUnitary_argSelfAdjoint h2)
      rw [selfAdjoint.expUnitary_coe] at h
      exact h.symm
    · have h3 := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (V l)
      change ‖Unitary.argSelfAdjoint (V l)‖ ≤ s
      rw [hs]
      exact h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  -- the coarse links to first order
  have hlink : ∀ c : LatticeLink (ι → ZMod N) ι,
      torusDist (torusBlockCenter L N c.site) y ≤ L →
      ‖((torusBlockAverageMap L N V c : unitary A) : A) - 1 - I • linearAverageC L N Z c‖ ≤
        42 * t ^ 2 ∧ ‖I • linearAverageC L N Z c‖ ≤ 2 * t := by
    intro c hc
    have hnear : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
        torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L →
        torusDist l.site y ≤ (2 * Fintype.card ι + 3) * L := fun l hl ↦ by
      linarith [torusDist_triangle l.site (torusBlockCenter L N c.site) y]
    refine ⟨?_, ?_⟩
    · have h := norm_torusBlockAverageMap_sub_one_sub_le V Z c (s := s)
        (fun l hl ↦ hZ l (hnear l hl)) (by rw [hts]; exact hπt)
      rwa [hts] at h
    · rw [norm_smul, Complex.norm_I, one_mul]
      have h := norm_linearAverageC_le Z c hs0 (fun l hl ↦ (hZ l (hnear l hl)).2)
      rwa [hts] at h
  have hc₁ : torusDist (torusBlockCenter L N z) y ≤ L := by
    rw [← hy, torusDist_self]; positivity
  have hc₂ (κ : ι) : torusDist (torusBlockCenter L N (z + Pi.single κ 1)) y ≤ L := by
    rw [torusBlockCenter_add_single]
    exact Abelian.torusDist_add_nsmul_single_le y L κ
  obtain ⟨h₁, a₁⟩ := hlink ⟨z, μ⟩ hc₁
  obtain ⟨h₂, a₂⟩ := hlink ⟨z + Pi.single μ 1, ν⟩ (hc₂ μ)
  obtain ⟨h₃, a₃⟩ := hlink ⟨z + Pi.single ν 1, μ⟩ (hc₂ ν)
  obtain ⟨h₄, a₄⟩ := hlink ⟨z, ν⟩ hc₁
  have hsq := norm_mul_mul_inv_mul_inv_sub_le_of_le _ _ _ _ _ _ _ _ ht0 ht42 h₁ h₂ h₃ h₄
    a₁ a₂ a₃ a₄
  -- the curl of the linearised average
  have hcurlQ := norm_curlC_linearAverageC_le V Z z hμν hδ0 (by linarith)
    (fun p hp' ↦ (norm_plaquetteHolonomy_gaugeTransform_sub_one _ U p).trans_le
      (hp p (by linarith))) (fun l hl ↦ hZ l (by linarith))
  have hcurl : I • linearAverageC L N Z ⟨z, μ⟩ +
      I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
      I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩ =
      I • curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩ := by
    rw [curlC_eq_sub]
    simp only [smul_sub, smul_add]
  have hS : ‖I • linearAverageC L N Z ⟨z, μ⟩ +
      I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
      I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩‖ ≤
      L ^ 2 * (δ + 12 * s ^ 2) := by
    rw [hcurl, norm_smul, Complex.norm_I, one_mul]
    exact hcurlQ
  -- gauge invariance of the coarse plaquette
  have hgauge : ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U)
      ⟨z, μ, ν, hμν⟩ : unitary A) : A) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N V) ⟨z, μ, ν, hμν⟩ :
        unitary A) : A) - 1‖ := by
    have e : torusBlockAverageMap L N V = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (baseFrame U y ∘ torusBlockCenter L N)
        (torusBlockAverageMap L N U) :=
      torusBlockAverageMap_gaugeTransform _ U
    rw [e, norm_plaquetteHolonomy_gaugeTransform_sub_one]
  rw [hgauge]
  refine (norm_le_insert' _ (I • linearAverageC L N Z ⟨z, μ⟩ +
      I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
      I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩)).trans ?_
  have hsq' : ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N V) ⟨z, μ, ν, hμν⟩ :
      unitary A) : A) - 1 - (I • linearAverageC L N Z ⟨z, μ⟩ +
      I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
      I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩)‖ ≤
      429 * t ^ 2 := hsq
  -- the arithmetic
  have hLs : 2 * (Fintype.card ι + 1) * (L * s) = t := by rw [ht, hs]; ring
  have hLs2 : 12 * ((L : ℝ) ^ 2 * s ^ 2) ≤ 3 * t ^ 2 := by
    have h1 : t ^ 2 = 4 * (Fintype.card ι + 1) ^ 2 * (L * s) ^ 2 := by rw [← hLs]; ring
    have h2 : (1 : ℝ) ≤ (Fintype.card ι + 1) ^ 2 := by nlinarith
    have h3 : (L * s) ^ 2 ≤ (Fintype.card ι + 1) ^ 2 * (L * s) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) h2
    have h4 : (L : ℝ) ^ 2 * s ^ 2 = (L * s) ^ 2 := by ring
    linarith
  have htX : t ^ 2 = (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      (L ^ 2 * δ) ^ 2 := by rw [ht]; ring
  have hS' : (L : ℝ) ^ 2 * (δ + 12 * s ^ 2) = L ^ 2 * δ + 12 * ((L : ℝ) ^ 2 * s ^ 2) := by ring
  linarith

/-- **Proposition 1 along the tower**: if every plaquette of `U` is within `a` of `1` and the
smallness condition of Proposition 1 holds at every step, every plaquette of the `k`-fold average
is within `Φᵏ(a)` of `1`, `Φ(x) = L² x + C₀ (L² x)²`, `C₀ = 432 κ²`,
`κ = π (d + 1) (2 d + 3)` (T. Bałaban, CMP 98 (1985), 17, the iteration of (51) before (53)). -/
theorem norm_plaquetteHolonomy_towerBlockAverageMap_sub_one_le_iterate
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) {a : ℝ}
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ a)
    (hsmall : ∀ i < k,
      42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 *
        (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (Real.pi * (Fintype.card ι + 1) *
          (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2)^[i] a) ≤ 1)
    (p : LatticePlaquette (ι → ZMod N) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (towerBlockAverageMap L N k U) p : unitary A) : A) -
      1‖ ≤ (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (Real.pi * (Fintype.card ι + 1) *
          (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2)^[k] a := by
  induction k generalizing a with
  | zero => exact hU p
  | succ k ih =>
    have hNk : N ≤ towerSize L N k := by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) k)
    have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N k :=
      hN.trans (Nat.mul_le_mul_left L hNk)
    have h1 : ∀ p' : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L (towerSize L N k) U) p' :
          unitary A) : A) - 1‖ ≤ (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (Real.pi *
            (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2) a := by
      rintro ⟨z, μ, ν, hμν⟩
      exact norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near U z hμν
        (fun p _ ↦ hU p) hN' (by simpa using hsmall 0 (Nat.succ_pos k))
    have h2 := ih (torusBlockAverageMap L (towerSize L N k) U) h1 (fun i hi ↦ by
      have := hsmall (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    rw [Function.iterate_succ_apply]
    exact h2

/-- **CMP 98 Proposition 2** (T. Bałaban, CMP 98 (1985), 17, (54), p. 25, for the
double-contour average (0.4) of CMP 109): if every plaquette of `U` on the lattice of spacing
`η = L⁻ᵏ` is within `α₀ η²` of `1` ((52)), `L ≥ 2` and `C₀ α₀ ≤ 1/3` (Bałaban's
`α₀ ≤ c₂ = min {1/(3 C₀), c₂'/2}`; here `C₀ α₀ ≤ 1/3` implies Proposition 1's smallness at every
step), every plaquette of the `k`-fold average is within `α₀ + 2 C₀ α₀²` of `1`, uniformly in
`k`; `C₀ = 432 κ²`, `κ = π (d + 1) (2 d + 3)`. -/
theorem norm_plaquetteHolonomy_towerBlockAverageMap_sub_one_le_of_sq
    (hL : 2 ≤ L) (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      α₀ / (L : ℝ) ^ (2 * k))
    (p : LatticePlaquette (ι → ZMod N) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (towerBlockAverageMap L N k U) p : unitary A) : A) -
      1‖ ≤ α₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
        α₀ ^ 2 := by
  set κ := Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκ
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ Real.pi * (Fintype.card ι + 1) := by nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk : (0 : ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  set a := α₀ / (L : ℝ) ^ (2 * k) with ha
  have ha0 : 0 ≤ a := by positivity
  have hC0 : (0 : ℝ) ≤ 432 * κ ^ 2 := by positivity
  have hak : (L : ℝ) ^ (2 * k) * a = α₀ := by rw [ha]; field_simp
  have key (j : ℕ) (hj : j ≤ k) : (L : ℝ) ^ (2 * j) * a ≤ α₀ := by
    rw [← hak]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) ha0
  have hmain := norm_plaquetteHolonomy_towerBlockAverageMap_sub_one_le_iterate hN k U hU
    (fun i hi ↦ ?_) p
  · refine hmain.trans ?_
    have := iterate_sq_add_le hL' hC0 hC ha0 k (key k le_rfl)
    rwa [hak] at this
  · -- the smallness at step `i < k`: `L² Φⁱ(a) ≤ 2 α₀` and `84 κ α₀ ≤ 1`
    have hi' := iterate_sq_add_le hL' hC0 hC ha0 i (key i hi.le)
    have hδ0 := iterate_sq_add_nonneg (L := (L : ℝ)) hC0 ha0 i
    set δ := (fun x ↦ (L : ℝ) ^ 2 * x + 432 * κ ^ 2 * (L ^ 2 * x) ^ 2)^[i] a
    set b := (L : ℝ) ^ (2 * i) * a
    have hb0 : 0 ≤ b := by positivity
    have hB : (L : ℝ) ^ 2 * b ≤ α₀ := by
      have := key (i + 1) hi
      have e : (L : ℝ) ^ (2 * (i + 1)) * a = L ^ 2 * b := by ring
      rwa [e] at this
    have hbα : b ≤ α₀ := key i hi.le
    have hCb : 432 * κ ^ 2 * b ≤ 1 / 3 := by nlinarith
    have h1 : (L : ℝ) ^ 2 * δ ≤ 2 * α₀ := by
      have h := mul_le_mul_of_nonneg_left hi' (by positivity : (0 : ℝ) ≤ L ^ 2)
      have e : (L : ℝ) ^ 2 * (b + 2 * (432 * κ ^ 2) * b ^ 2) =
          L ^ 2 * b * (1 + 2 * (432 * κ ^ 2 * b)) := by ring
      rw [e] at h
      have h2 : (L : ℝ) ^ 2 * b * (1 + 2 * (432 * κ ^ 2 * b)) ≤ α₀ * (1 + 2 * (1 / 3)) := by
        have : 0 ≤ (L : ℝ) ^ 2 * b := by positivity
        have : 0 ≤ 432 * κ ^ 2 * b := by positivity
        nlinarith
      linarith
    have h3 : 84 * κ * α₀ ≤ 1 := by
      have : κ * α₀ ≤ κ * (κ * α₀) := by
        have : 0 ≤ κ * α₀ := by positivity
        nlinarith
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 42 * κ)
    linarith

end Proposition1

end LatticeGauge
