/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerLocal

/-!
# The average of gauge transformations at a background

T. Bałaban, CMP 98 (1985), Section F, (78): at a background `V`, the average of a (complexified)
gauge transformation `v` on the block of a coarse site `z` with centre `y` is

  `ṽ(z) = v(y) exp (∑_{n, Γ} w_{n, Γ} log (v(y)⁻¹ V(Γ) v(y + n) V(Γ)⁻¹))`,

the weights `w_{n, Γ} = L^{-d} |F_n|⁻¹` over the offsets `n` of the block and a choice of contours
`F_n` from the centre to `y + n` (`gaugeTransformAverage`, `gaugeTransformAverageLog`, with the
relative transports `relTransport` and the weights `contourAverage`). A choice of contours
(`IsContourChoice`) is a nonempty subfamily of the axial words `contourFamily n`: Bałaban's single
contour `Γ_{y, x}` (`isContourChoice_axialWord`), or the whole family, as in the carrier's
double-contour average of fields (`isContourChoice_contourFamily`).

The bounds read the gauge transformation through the **relative transports**
`W(w) V(w)⁻¹`, `W = V^{v⁻¹}` the gauge transform of the background by `v⁻¹`
(`gaugeTransform … (v ·)⁻¹ V`): along a word `w` from `y`,
`W(w) V(w)⁻¹ = v(y)⁻¹ V(w) v(end) V(w)⁻¹` (`pathHolonomy_gaugeInv_mul_inv`). If the background is
contractive in both directions (unitary) and every link of the word has
`‖W(l) V(l)⁻¹ - 1‖, ‖V(l) W(l)⁻¹ - 1‖ ≤ g` (the gauge gradient of `v`, CMP 98 (177)), then
`‖W(w) V(w)⁻¹ - 1‖ ≤ (1 + g)^{|w|} - 1` (`norm_pathHolonomy_mul_inv_sub_one_le`,
`norm_relTransport_sub_one_le`).

**One step, the values** (`norm_gaugeTransformAverage_sub_one_le`, CMP 98 (200) for `v₁ = 1`):
with `log` bounded by `C ‖a - 1‖` on the ball of radius `ρ`, the gauge gradient at most `g` on the
links within `d L` of the centre, `(1 + g)^{d L} - 1 < ρ` and `‖v(y) - 1‖, ‖v(y)⁻¹ - 1‖ ≤ s`,

  `‖ṽ(z) - 1‖, ‖ṽ(z)⁻¹ - 1‖ ≤ s + (1 + s) (e^{C ((1 + g)^{d L} - 1)} - 1)`.
-/

@[expose] public section

open Complex Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Relative transports -/

section Relative

variable {X : Type*} [AddGroup X] {e : ι → X} {V W : LatticeLink X ι → Aˣ} {g : ℝ}

/-- **The relative transport is near `1`**: if the background is contractive in both directions and
`W` is within `g` of it on the links of the word, in both orders, then
`‖W(w) V(w)⁻¹ - 1‖ ≤ (1 + g)^{|w|} - 1`. -/
theorem norm_pathHolonomy_mul_inv_sub_one_le
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1) (hg : 0 ≤ g)
    (x : X) (w : List (ι × Bool))
    (hW : ∀ l ∈ pathLinks e x w, ‖((W l * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ g ∧
      ‖((V l * (W l)⁻¹ : Aˣ) : A) - 1‖ ≤ g) :
    ‖((pathHolonomy e W x w * (pathHolonomy e V x w)⁻¹ : Aˣ) : A) - 1‖ ≤
      (1 + g) ^ w.length - 1 := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at hW
    obtain ⟨hs, hw⟩ := hW
    set c := stepTransport e V x s with hc
    set a := stepTransport e W x s * c⁻¹ with ha
    set b := pathHolonomy e W (stepTarget e x s) w * (pathHolonomy e V (stepTarget e x s) w)⁻¹
      with hb
    have hβ := ih (stepTarget e x s) hw
    set β : ℝ := (1 + g) ^ w.length - 1 with hβdef
    have hβ0 : 0 ≤ β := by
      rw [hβdef, sub_nonneg]
      exact one_le_pow₀ (by linarith)
    -- the step and its transport
    have hcn : ‖((c : Aˣ) : A)‖ ≤ 1 ∧ ‖(((c)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
      rw [hc, stepTransport]
      split_ifs
      · exact hV _
      · rw [inv_inv]
        exact (hV _).symm
    have han : ‖((a : Aˣ) : A) - 1‖ ≤ g := by
      rw [ha, hc, stepTransport, stepTransport]
      split_ifs with h
      · simpa [stepLink, h] using hs.1
      · set Vl := V ⟨x - e s.1, s.1⟩ with hVl
        set Wl := W ⟨x - e s.1, s.1⟩ with hWl
        have heq : (((Wl⁻¹ * Vl⁻¹⁻¹ : Aˣ) : A) - 1) =
            ((Vl⁻¹ : Aˣ) : A) * (((Vl * Wl⁻¹ : Aˣ) : A) - 1) * (Vl : A) := by
          simp only [inv_inv, Units.val_mul, mul_sub, sub_mul, mul_one, ← mul_assoc,
            Units.inv_mul, one_mul]
        rw [heq]
        have h₂ : ‖((Vl * Wl⁻¹ : Aˣ) : A) - 1‖ ≤ g := by
          simpa [stepLink, h, hVl, hWl] using hs.2
        calc _ ≤ ‖((Vl⁻¹ : Aˣ) : A)‖ * ‖((Vl * Wl⁻¹ : Aˣ) : A) - 1‖ * ‖((Vl : Aˣ) : A)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))
          _ ≤ 1 * g * 1 := by
              gcongr
              · exact (hV _).2
              · exact (hV _).1
          _ = g := by ring
    -- the conjugated rest
    have hcb : ‖((c * b * c⁻¹ : Aˣ) : A) - 1‖ ≤ β := by
      have e : ((c * b * c⁻¹ : Aˣ) : A) - 1 = (c : A) * ((b : A) - 1) * ((c⁻¹ : Aˣ) : A) := by
        rw [mul_sub, sub_mul, mul_one, Units.val_mul, Units.val_mul, Units.mul_inv]
      rw [e]
      calc _ ≤ ‖(c : A)‖ * ‖(b : A) - 1‖ * ‖((c⁻¹ : Aˣ) : A)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
        _ ≤ 1 * β * 1 := by
            gcongr
            · exact hcn.1
            · exact hcn.2
        _ = β := by ring
    have hcb' : ‖((c * b * c⁻¹ : Aˣ) : A)‖ ≤ 1 + β := by
      have := norm_sub_norm_le ((c * b * c⁻¹ : Aˣ) : A) 1
      have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le_one
      linarith
    -- assembly
    have hprod : pathHolonomy e W x (s :: w) * (pathHolonomy e V x (s :: w))⁻¹ =
        a * (c * b * c⁻¹) := by
      rw [pathHolonomy_cons, pathHolonomy_cons, ha, hb, hc]
      group
    rw [hprod]
    have e : ((a * (c * b * c⁻¹) : Aˣ) : A) - 1 =
        ((a : A) - 1) * ((c * b * c⁻¹ : Aˣ) : A) + (((c * b * c⁻¹ : Aˣ) : A) - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    rw [e, List.length_cons, pow_succ]
    calc _ ≤ ‖(a : A) - 1‖ * ‖((c * b * c⁻¹ : Aˣ) : A)‖ + ‖((c * b * c⁻¹ : Aˣ) : A) - 1‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
      _ ≤ g * (1 + β) + β :=
          add_le_add (mul_le_mul han hcb' (norm_nonneg _) hg) hcb
      _ = (1 + g) ^ w.length * (1 + g) - 1 := by rw [hβdef]; ring

end Relative

section RelativeGauge

variable {X : Type*} [AddCommGroup X]

variable (e : ι → X) in
/-- **The relative transport** of a gauge transformation `v` at the background `V` along a word
`w` from `x`: `v(x)⁻¹ V(w) v(end) V(w)⁻¹`. -/
noncomputable def relTransport (V : LatticeLink X ι → Aˣ) (v : X → Aˣ) (x : X)
    (w : List (ι × Bool)) : Aˣ :=
  (v x)⁻¹ * pathHolonomy e V x w * v (pathEnd e x w) * (pathHolonomy e V x w)⁻¹

/-- **The relative transport of a gauge transform**: for `W = V^{v⁻¹}`,
`W(w) V(w)⁻¹ = v(x)⁻¹ V(w) v(end) V(w)⁻¹`. -/
theorem pathHolonomy_gaugeInv_mul_inv {e : ι → X} (V : LatticeLink X ι → Aˣ)
    (v : X → Aˣ) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) (fun y ↦ (v y)⁻¹) V)
        x w * (pathHolonomy e V x w)⁻¹ = relTransport e V v x w := by
  rw [pathHolonomy_gaugeTransform, inv_inv, relTransport]

/-- **Relative transports compose**: along `w₁ ++ w₂`,
`R(w₁ ++ w₂) = R(w₁) V(w₁) R(w₂) V(w₁)⁻¹`. -/
theorem relTransport_append {e : ι → X} (V : LatticeLink X ι → Aˣ) (v : X → Aˣ) (x : X)
    (w₁ w₂ : List (ι × Bool)) :
    relTransport e V v x (w₁ ++ w₂) = relTransport e V v x w₁ * pathHolonomy e V x w₁ *
      relTransport e V v (pathEnd e x w₁) w₂ * (pathHolonomy e V x w₁)⁻¹ := by
  simp only [relTransport, pathHolonomy_append, pathEnd_append]
  group

/-- **The relative transports along two words with the same end** differ by a commutator:
`R(π₁) R(π₂)⁻¹ = v(x)⁻¹ V(π₁) (v(e) H v(e)⁻¹ H⁻¹) V(π₁)⁻¹ v(x)`, `H = V(π₁)⁻¹ V(π₂)`. -/
theorem relTransport_mul_inv_of_pathEnd_eq {e : ι → X} (V : LatticeLink X ι → Aˣ)
    (v : X → Aˣ) (x : X) {π₁ π₂ : List (ι × Bool)} (h : pathEnd e x π₁ = pathEnd e x π₂) :
    relTransport e V v x π₁ * (relTransport e V v x π₂)⁻¹ =
      (v x)⁻¹ * pathHolonomy e V x π₁ *
        (v (pathEnd e x π₁) * ((pathHolonomy e V x π₁)⁻¹ * pathHolonomy e V x π₂) *
          (v (pathEnd e x π₁))⁻¹ * ((pathHolonomy e V x π₁)⁻¹ * pathHolonomy e V x π₂)⁻¹) *
        (pathHolonomy e V x π₁)⁻¹ * v x := by
  simp only [relTransport, ← h]
  group

/-- **The relative transport is near `1`** if the gauge gradient of `v` is at most `g` on the links
of the word (`norm_pathHolonomy_mul_inv_sub_one_le`, `pathHolonomy_gaugeInv_mul_inv`). -/
theorem norm_relTransport_sub_one_le {e : ι → X} {V : LatticeLink X ι → Aˣ} {g : ℝ}
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1) (hg : 0 ≤ g)
    (v : X → Aˣ) (x : X) (w : List (ι × Bool))
    (hW : ∀ l ∈ pathLinks e x w,
      ‖(((v l.site)⁻¹ * V l * v (l.target e) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ g ∧
      ‖((V l * (v (l.target e))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ g) :
    ‖((relTransport e V v x w : Aˣ) : A) - 1‖ ≤ (1 + g) ^ w.length - 1 := by
  rw [← pathHolonomy_gaugeInv_mul_inv]
  refine norm_pathHolonomy_mul_inv_sub_one_le hV hg x w fun l hl ↦ ?_
  obtain ⟨h₁, h₂⟩ := hW l hl
  constructor
  · simpa [gaugeTransform, mul_assoc] using h₁
  · simpa [gaugeTransform, mul_assoc, mul_inv_rev] using h₂

end RelativeGauge

/-! ### The average over a block and the contour families -/

section ContourAverage

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L : ℕ}

/-- **A choice of contours**: for every offset a nonempty subfamily of the contour family; the whole
family (`isContourChoice_contourFamily`), as for the double-contour average of fields, or one axial
word (`isContourChoice_axialWord`), as for the contours `Γ_{y, x}` of CMP 98 (52)–(53). -/
def IsContourChoice (F : (ι → ℤ) → Finset (List (ι × Bool))) : Prop :=
  ∀ n, (F n).Nonempty ∧ F n ⊆ contourFamily n

theorem isContourChoice_contourFamily : IsContourChoice (ι := ι) contourFamily :=
  fun n ↦ ⟨Finset.card_pos.1 (Abelian.card_contourFamily_pos n), subset_rfl⟩

theorem isContourChoice_axialWord {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    IsContourChoice fun n ↦ {axialWord o n} :=
  fun _ ↦ ⟨singleton_nonempty _, singleton_subset_iff.2 (mem_contourFamily.2 ⟨o, ho, ho', rfl⟩)⟩

variable (F L) in
/-- **The average over the offsets of a block and the chosen contours** (the weights of
CMP 98 (78)): `∑_n L^{-d} ∑_{Γ ∈ F_n} |F_n|⁻¹ f(n, Γ)`. -/
noncomputable def contourAverage (f : (ι → ℤ) → List (ι × Bool) → A) : A :=
  ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ Γ ∈ F n, ((#(F n) : ℝ))⁻¹ • f n Γ

theorem contourAverage_sub (f f' : (ι → ℤ) → List (ι × Bool) → A) :
    contourAverage F L (fun n Γ ↦ f n Γ - f' n Γ) =
      contourAverage F L f - contourAverage F L f' := by
  simp only [contourAverage, smul_sub, sum_sub_distrib]

theorem contourAverage_add (f f' : (ι → ℤ) → List (ι × Bool) → A) :
    contourAverage F L (fun n Γ ↦ f n Γ + f' n Γ) =
      contourAverage F L f + contourAverage F L f' := by
  simp only [contourAverage, smul_add, sum_add_distrib]

theorem mul_contourAverage_mul (b c : A) (f : (ι → ℤ) → List (ι × Bool) → A) :
    b * contourAverage F L f * c = contourAverage F L fun n Γ ↦ b * f n Γ * c := by
  simp only [contourAverage, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **The weights sum to one.** -/
theorem contourAverage_const [NeZero L] (hF : IsContourChoice F) (a : A) :
    contourAverage F L (fun _ _ ↦ a) = a := by
  have hin (n : ι → ℤ) : ∑ _Γ ∈ F n, ((#(F n) : ℝ))⁻¹ • a = a := by
    have hc : (#(F n) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 (hF n).1).ne'
    rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul]
  simp only [contourAverage, hin]
  rw [sum_const, card_blockOffsets, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))), one_smul]

/-- **An average is bounded by a bound of its terms.** -/
theorem norm_contourAverage_le [NeZero L] (hF : IsContourChoice F)
    {f : (ι → ℤ) → List (ι × Bool) → A} {B : ℝ}
    (h : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, ‖f n Γ‖ ≤ B) :
    ‖contourAverage F L f‖ ≤ B := by
  rw [contourAverage]
  refine (norm_sum_le _ _).trans ?_
  have hLd : (0 : ℝ) < ((L : ℝ) ^ Fintype.card ι)⁻¹ :=
    inv_pos.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
  have hw : ∑ n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by
    rw [sum_const, card_blockOffsets, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
  calc _ ≤ ∑ n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ * B := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLd]
        refine mul_le_mul_of_nonneg_left ?_ hLd.le
        have hc : (0 : ℝ) < #(F n) := by
          exact_mod_cast Finset.card_pos.2 (hF n).1
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _Γ ∈ F n, ((#(F n) : ℝ))⁻¹ * B := by
              refine sum_le_sum fun Γ hΓ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
              exact mul_le_mul_of_nonneg_left (h n hn Γ hΓ) (inv_pos.2 hc).le
          _ = B := by
              rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ = B := by rw [← sum_mul, hw, one_mul]

end ContourAverage

/-! ### The average of a gauge transformation -/

section Average

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}
  [NeZero L] [NeZero N]

variable (F L N) in
/-- **The averaged logarithm of a gauge transformation** (CMP 98 (78)): the average over the
offsets of the block of `z` and the chosen contours of the logarithms of the relative transports
`v(y)⁻¹ V(Γ) v(y + n) V(Γ)⁻¹`, `y` the centre of the block. -/
noncomputable def gaugeTransformAverageLog (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
    (v : (ι → ZMod (L * N)) → Aˣ) (z : ι → ZMod N) : A :=
  contourAverage F L fun _ Γ ↦
    localLog ℂ A ((relTransport (Pi.single · 1) V v (torusBlockCenter L N z) Γ : Aˣ) : A)

variable (F L N) in
/-- **The average of a gauge transformation** at the background `V` (CMP 98 (78)):
`ṽ(z) = v(y) exp (gaugeTransformAverageLog V v z)`, `y` the centre of the block of `z`. -/
noncomputable def gaugeTransformAverage (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
    (v : (ι → ZMod (L * N)) → Aˣ) (z : ι → ZMod N) : Aˣ :=
  v (torusBlockCenter L N z) * expUnit (gaugeTransformAverageLog F L N V v z)

omit [NeZero L] [NeZero N] in
theorem coe_gaugeTransformAverage (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
    (v : (ι → ZMod (L * N)) → Aˣ) (z : ι → ZMod N) :
    (gaugeTransformAverage F L N V v z : A) =
      (v (torusBlockCenter L N z) : A) * exp (gaugeTransformAverageLog F L N V v z) := by
  rw [gaugeTransformAverage, Units.val_mul, coe_expUnit]

/-- **One step of the averages of gauge transformations, the values** (CMP 98 (200) for
`v₁ = 1`): see the module documentation. -/
theorem norm_gaugeTransformAverage_sub_one_le (hF : IsContourChoice F) {ρ C : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < ρ → ‖localLog ℂ A a‖ ≤ C * ‖a - 1‖) (hC : 0 ≤ C)
    (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (v : (ι → ZMod (L * N)) → Aˣ)
    (z : ι → ZMod N) {g s : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ s)
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site (torusBlockCenter L N z) ≤ Fintype.card ι * L →
      ‖(((v l.site)⁻¹ * V l * v (l.target (Pi.single · 1)) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ g ∧
      ‖((V l * (v (l.target (Pi.single · 1)))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ g)
    (hρ : (1 + g) ^ (Fintype.card ι * L) - 1 < ρ)
    (hv : ‖((v (torusBlockCenter L N z) : Aˣ) : A) - 1‖ ≤ s ∧
      ‖(((v (torusBlockCenter L N z))⁻¹ : Aˣ) : A) - 1‖ ≤ s) :
    ‖((gaugeTransformAverage F L N V v z : Aˣ) : A) - 1‖ ≤
        s + (1 + s) * (Real.exp (C * ((1 + g) ^ (Fintype.card ι * L) - 1)) - 1) ∧
      ‖(((gaugeTransformAverage F L N V v z)⁻¹ : Aˣ) : A) - 1‖ ≤
        s + (1 + s) * (Real.exp (C * ((1 + g) ^ (Fintype.card ι * L) - 1)) - 1) := by
  set y := torusBlockCenter L N z with hy
  set δ : ℝ := (1 + g) ^ (Fintype.card ι * L) - 1 with hδ
  have hδ0 : 0 ≤ δ := by
    rw [hδ, sub_nonneg]
    exact one_le_pow₀ (by linarith)
  -- one relative transport
  have hfac (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool))
      (hΓF : Γ ∈ F n) :
      ‖((relTransport (Pi.single · 1) V v y Γ : Aˣ) : A) - 1‖ ≤ δ := by
    have hΓ := (hF n).2 hΓF
    refine (norm_relTransport_sub_one_le hV hg v y Γ fun l hl ↦ hW l ?_).trans ?_
    · have hlen : (Γ.length : ℝ) ≤ Fintype.card ι * L := by
        exact_mod_cast length_le_of_mem_contourFamily hn hΓ
      exact (torusDist_le_of_mem_pathLinks hl).trans hlen
    · rw [hδ]
      gcongr
      · linarith
      · exact length_le_of_mem_contourFamily hn hΓ
  -- the averaged logarithm
  have hm : ‖gaugeTransformAverageLog F L N V v z‖ ≤ C * δ :=
    norm_contourAverage_le hF fun n hn Γ hΓ ↦ by
      have h := hfac n hn Γ hΓ
      exact (hlog _ (h.trans_lt hρ)).trans (mul_le_mul_of_nonneg_left h hC)
  -- the values
  set m := gaugeTransformAverageLog F L N V v z with hmdef
  have he := NormedSpace.norm_exp_sub_one_le m
  have he' : Real.exp ‖m‖ - 1 ≤ Real.exp (C * δ) - 1 := by
    gcongr
  have hen := NormedSpace.norm_exp_sub_one_le (-m)
  rw [norm_neg] at hen
  have hnorm {a : A} (ha : ‖a - 1‖ ≤ s) : ‖a‖ ≤ 1 + s := by
    have := norm_sub_norm_le a 1
    have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le_one
    linarith
  have hE0 : 0 ≤ Real.exp (C * δ) - 1 := by
    rw [sub_nonneg]
    exact Real.one_le_exp (mul_nonneg hC hδ0)
  constructor
  · rw [coe_gaugeTransformAverage]
    have e : ((v y : Aˣ) : A) * exp m - 1 =
        (((v y : Aˣ) : A) - 1) + ((v y : Aˣ) : A) * (exp m - 1) := by
      noncomm_ring
    rw [e]
    calc _ ≤ ‖((v y : Aˣ) : A) - 1‖ + ‖((v y : Aˣ) : A)‖ * ‖exp m - 1‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ s + (1 + s) * (Real.exp (C * δ) - 1) :=
          add_le_add hv.1 (mul_le_mul (hnorm hv.1) (he.trans he') (norm_nonneg _) (by linarith))
  · rw [gaugeTransformAverage, mul_inv_rev, Units.val_mul, coe_expUnit_inv]
    have e : exp (-m) * (((v y)⁻¹ : Aˣ) : A) - 1 =
        ((((v y)⁻¹ : Aˣ) : A) - 1) + (exp (-m) - 1) * (((v y)⁻¹ : Aˣ) : A) := by
      noncomm_ring
    rw [e]
    calc _ ≤ ‖(((v y)⁻¹ : Aˣ) : A) - 1‖ + ‖exp (-m) - 1‖ * ‖(((v y)⁻¹ : Aˣ) : A)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ s + (Real.exp (C * δ) - 1) * (1 + s) :=
          add_le_add hv.2 (mul_le_mul (hen.trans he') (hnorm hv.2) (norm_nonneg _) hE0)
      _ = s + (1 + s) * (Real.exp (C * δ) - 1) := by ring

end Average

end LatticeGauge
