/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimate
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Tower
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion

/-!
# The plaquettes of the block averages (CMP 98 Propositions 1 and 2)

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, §B,
Propositions 1–2 (pp. 23–25), for the carrier's double-contour average (0.4) of CMP 109
(`torusBlockAverageMap`; CMP 98 (42) uses one contour per site, and Bałaban notes that the
propositions extend to such variants).

**The axial gauge from a site** (`baseAxial`, `torusOffset`): gauge transforming by the
transports along the axial words from `y` (Bałaban's `V₀ = V^{v₀}`), every link within offset
`R` of `y` is within `(d R + 1)² δ` of `1` if every plaquette is within `δ` of `1`
(`norm_baseAxial_sub_one_le`).

**One averaging step near `1`** (`norm_torusBlockAverageMap_sub_one_sub_le`, the estimates of the
proof of Proposition 1 before (47)): if the field is `exp (i Z)` with `‖Z‖ ≤ s` on the links read
by a coarse link `c`, the coarse link is `1 + i (Q Z)(c)` up to `42 (ℓ s)²`,
`ℓ = 2 d L + 2 L`, `Q = linearAverageC` the linearised average. Ingredients: products of
exponentials to first order, the argument of a product of exponentials
(`norm_I_smul_argSelfAdjoint_sub_sum_le`), and transports of fields equal to `exp (i Z)`
(`coe_pathHolonomy_eq_prod_exp`).

**Bałaban's identity (48)** (`curlC_linearAverageC`): the curl of `Q Z` on a coarse plaquette is
the block average of the curls of `Z` over the `L × L` squares, so `‖curl (Q Z)‖ ≤ L² max ‖curl Z‖`;
and `‖curl Z(p)‖ ≤ ‖V(∂p) - 1‖ + ¾ (4 s)²` for `V = exp (i Z)` ((49),
`norm_curlC_le_of_eq_exp`). The coarse plaquette of four links `1 + aᵢ` is `1 + a₁ + a₂ - a₃ - a₄`
to second order (`norm_mul_mul_inv_mul_inv_sub_le`).
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι : Type*}

/-! ### Offsets on the torus -/

section Offset

variable [Fintype ι] {M : ℕ} [NeZero M]

/-- The signed offset of `x` from `y` on the torus `(ℤ/M)^ι`, coordinatewise in `(-M/2, M/2]`. -/
def torusOffset (y x : ι → ZMod M) : ι → ℤ :=
  fun κ ↦ (x κ - y κ).valMinAbs

omit [Fintype ι] [NeZero M] in
@[simp]
theorem torusOffset_self (y : ι → ZMod M) : torusOffset y y = 0 := by
  funext κ
  simp [torusOffset, ZMod.valMinAbs_zero]

omit [Fintype ι] [NeZero M] in
theorem add_torusOffset (y x : ι → ZMod M) :
    y + (fun κ ↦ (torusOffset y x κ : ZMod M)) = x := by
  funext κ
  simp [torusOffset, ZMod.coe_valMinAbs]

omit [Fintype ι] in
theorem torusOffset_add_single [DecidableEq ι] {y x : ι → ZMod M} {μ : ι}
    (h : 2 * (torusOffset y x μ + 1) ≤ M) :
    torusOffset y (x + Pi.single μ 1) = torusOffset y x + Pi.single μ 1 := by
  funext κ
  by_cases hκ : κ = μ
  · subst hκ
    simp only [torusOffset, Pi.add_apply, Pi.single_eq_same] at h ⊢
    rw [ZMod.valMinAbs_spec]
    refine ⟨by push_cast; ring, ?_⟩
    have := (x κ - y κ).valMinAbs_mem_Ioc
    constructor <;> linarith [this.1, this.2]
  · simp [torusOffset, Pi.single_eq_of_ne hκ]

omit [Fintype ι] in
theorem torusOffset_sub_single [DecidableEq ι] {y x : ι → ZMod M} {μ : ι}
    (h : -(M : ℤ) < 2 * (torusOffset y x μ - 1)) :
    torusOffset y (x - Pi.single μ 1) = torusOffset y x - Pi.single μ 1 := by
  funext κ
  by_cases hκ : κ = μ
  · subst hκ
    simp only [torusOffset, Pi.sub_apply, Pi.single_eq_same] at h ⊢
    rw [ZMod.valMinAbs_spec]
    refine ⟨by push_cast; ring, ?_⟩
    have := (x κ - y κ).valMinAbs_mem_Ioc
    constructor <;> linarith [this.1, this.2]
  · simp [torusOffset, Pi.single_eq_of_ne hκ]

omit [NeZero M] in
/-- The coordinates of the offset are at most the torus distance. -/
theorem natAbs_torusOffset_le_torusDist (y x : ι → ZMod M) (κ : ι) :
    ((torusOffset y x κ).natAbs : ℝ) ≤ torusDist x y := by
  unfold torusDist torusOffset
  exact Finset.single_le_sum (f := fun ν ↦ ((x ν - y ν).valMinAbs.natAbs : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_univ κ)

end Offset

/-! ### The axial gauge from a site -/

section BaseAxial

variable [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {M : ℕ} [NeZero M]

/-- The frame of the axial gauge from `y`: the transport of `U` from `y` to `x` along the axial
word of the offset of `x` (`torusOffset`). -/
noncomputable def baseFrame (o : List ι) (U : LatticeLink (ι → ZMod M) ι → unitary A)
    (y x : ι → ZMod M) : unitary A :=
  pathHolonomy (Pi.single · 1) U y (axialWord o (torusOffset y x))

/-- **The axial gauge from the site `y`** (T. Bałaban, CMP 98 (1985), 17, the gauge `V₀ = V^{v₀}`
of the proof of Proposition 1): the gauge transform of `U` by the frames `baseFrame`, after which
the transport along every axial word from `y` is `1` (`pathHolonomy_baseAxial`). -/
noncomputable def baseAxial (o : List ι) (U : LatticeLink (ι → ZMod M) ι → unitary A)
    (y : ι → ZMod M) : LatticeLink (ι → ZMod M) ι → unitary A :=
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (baseFrame o U y) U

omit [NeZero M] [Fintype ι] in
theorem pathEnd_axialWord_torusOffset [Finite ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (y x : ι → ZMod M) :
    pathEnd (Pi.single · 1) y (axialWord o (torusOffset y x)) = x := by
  have := Fintype.ofFinite ι
  rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
  exact add_torusOffset y x

omit [NeZero M] [Fintype ι] in
theorem pathHolonomy_baseAxial [Finite ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U : LatticeLink (ι → ZMod M) ι → unitary A) (y x : ι → ZMod M) :
    pathHolonomy (Pi.single · 1) (baseAxial o U y) y (axialWord o (torusOffset y x)) = 1 := by
  rw [baseAxial, pathHolonomy_gaugeTransform, pathEnd_axialWord_torusOffset ho ho', baseFrame,
    baseFrame, torusOffset_self, axialWord_zero, pathHolonomy_nil, one_mul, mul_inv_cancel]

/-- **The links of the axial gauge from `y` are near `1`** (CMP 98 (1985), 17, proof of
Proposition 1: `|V₀(b) - 1| < |b₋ - y| α₀`, here with the quadratic Stokes bound): if every
plaquette holonomy is within `δ` of `1` and the offset of `x` is at most `R` in every coordinate,
without wrapping around the torus along `μ`, then the link `⟨x, μ⟩` of `baseAxial` is within
`(d R + 1)² δ` of `1`. -/
theorem norm_baseAxial_sub_one_le {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ}
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) (y x : ι → ZMod M) (μ : ι) {R : ℕ}
    (hR : ∀ κ, (torusOffset y x κ).natAbs ≤ R) (hwrap : 2 * (torusOffset y x μ + 1) ≤ M) :
    ‖((baseAxial o U y ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤
      ((Fintype.card ι * R + 1 : ℕ) : ℝ) ^ 2 * δ := by
  set n := torusOffset y x with hn
  set V := baseAxial o U y
  have hpV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ :=
    fun p ↦ (norm_plaquetteHolonomy_gaugeTransform_sub_one _ U p).trans_le (hp p)
  have hn' : torusOffset y (x + Pi.single μ 1) = n + Pi.single μ 1 :=
    torusOffset_add_single hwrap
  have h₀ : pathHolonomy (Pi.single · 1) V y (axialWord o n) = 1 :=
    pathHolonomy_baseAxial ho ho' U y x
  have h₁ : pathHolonomy (Pi.single · 1) V y (axialWord o (n + Pi.single μ 1)) = 1 := by
    have h := pathHolonomy_baseAxial ho ho' U y (x + Pi.single μ 1)
    rwa [hn'] at h
  have hend : pathEnd (Pi.single · 1) y (axialWord o n) = x :=
    pathEnd_axialWord_torusOffset ho ho' y x
  have hW : axialWord (o.erase μ) (n + Pi.single μ 1) = axialWord (o.erase μ) n :=
    axialWord_erase_congr ho fun ν hν ↦ by simp [hν]
  have hlen : (axialWord o n).length ≤ Fintype.card ι * R := length_axialWord_le ho ho' hR
  have hK : (((axialWord o n).length + 1 : ℕ) : ℝ) ^ 2 * δ ≤
      ((Fintype.card ι * R + 1 : ℕ) : ℝ) ^ 2 * δ := by
    gcongr
  have hpm := axialWord_perm_replicate_append ho (ho' μ) n
  have hpm' := axialWord_perm_replicate_append ho (ho' μ) (n + Pi.single μ 1)
  rw [hW] at hpm'
  have hμ : (n + Pi.single μ 1 : ι → ℤ) μ = n μ + 1 := by simp
  rw [hμ] at hpm'
  rcases le_or_gt 0 (n μ) with hnμ | hnμ
  · have hperm : (axialWord o n ++ [(μ, true)]).Perm (axialWord o (n + Pi.single μ 1)) := by
      refine (hpm.append_right _).trans (List.Perm.trans ?_ hpm'.symm)
      have hd : decide (0 ≤ n μ + 1) = true := by simp; omega
      have hd' : decide (0 ≤ n μ) = true := by simpa using hnμ
      have ha : (n μ + 1).natAbs = (n μ).natAbs + 1 := by omega
      rw [hd, hd', ha, List.replicate_succ', List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have h := norm_pathHolonomy_sub_le_of_perm hpV hδ hperm y
    rw [pathHolonomy_append, h₀, one_mul, hend, pathHolonomy_singleton, h₁] at h
    simp only [stepTransport, ite_true, List.length_append, List.length_singleton] at h
    exact h.trans hK
  · have hperm : (axialWord o (n + Pi.single μ 1) ++ [(μ, false)]).Perm (axialWord o n) := by
      refine (hpm'.append_right _).trans (List.Perm.trans ?_ hpm.symm)
      have hr : List.replicate (n μ + 1).natAbs (μ, decide (0 ≤ n μ + 1)) =
          List.replicate ((n μ).natAbs - 1) (μ, false) := by
        rcases eq_or_lt_of_le (show n μ + 1 ≤ 0 by omega) with h | h
        · rw [h, show (n μ).natAbs - 1 = 0 by omega]
          rfl
        · have hd : decide (0 ≤ n μ + 1) = false := by simp; omega
          rw [hd, show (n μ + 1).natAbs = (n μ).natAbs - 1 by omega]
      have hd' : decide (0 ≤ n μ) = false := by simp; omega
      have ha : (n μ).natAbs = (n μ).natAbs - 1 + 1 := by omega
      rw [hr, hd', ha, List.replicate_succ', List.append_assoc, List.append_assoc,
        Nat.add_sub_cancel]
      exact List.Perm.append_left _ List.perm_append_comm
    have hend' : pathEnd (Pi.single · 1) y (axialWord o (n + Pi.single μ 1)) =
        x + Pi.single μ 1 := by
      have h := pathEnd_axialWord_torusOffset ho ho' y (x + Pi.single μ 1)
      rwa [hn'] at h
    have h := norm_pathHolonomy_sub_le_of_perm hpV hδ hperm y
    rw [pathHolonomy_append, h₁, one_mul, hend', pathHolonomy_singleton, h₀] at h
    simp only [stepTransport, Bool.false_eq_true, ite_false, add_sub_cancel_right,
      List.length_append, List.length_singleton] at h
    rw [OneMemClass.coe_one, CStarRing.norm_coe_unitary_inv_sub_one] at h
    refine h.trans (le_trans ?_ hK)
    have hl : (axialWord o (n + Pi.single μ 1)).length + 1 = (axialWord o n).length :=
      by rw [← List.length_singleton (a := (μ, false)), ← List.length_append, hperm.length_eq]
    rw [hl]
    gcongr
    · exact_mod_cast Nat.le_succ _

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

end Square

end LatticeGauge
