/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductLinear
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelLinear
public import GibbsMeasure.Model.LatticeGauge.ComplexAveragePlaquette

/-!
# The generator of a regular gauge function: CMP 98 (207), (209)–(211) read from (176)–(177)

T. Bałaban, CMP 98 (1985), §F, p. 50 of the print (read as an image). The print writes a gauge
function with the bounds (176)–(177) as `v′ = e^{iλ}` with `|λ| < α₄`, `|D λ| < α₄` (207) and
reads the first average through `λ` ((209)–(211)). Here the passage is made in the direction the
induction (212)–(214) needs: from the bounds (176)–(177) of `v′` to its generator
`λ = −i log v′`.

* `norm_gaugeAverageLinear_apply_le`, `norm_finestGaugeAverageLinear_apply_le`: at unitary
  backgrounds the linear average `q` of (211), and its compositions along the levels (212), do
  not increase the supremum of a generator (a convex combination of unitary conjugates).
* `exists_norm_conj_localLog_sub_localLog_le`: near `1` the logarithm inverts the exponential and
  is bounded by the distance to `1`, and `‖u (−i log q) u⋆ − (−i log p)‖ ≤ C g` when
  `‖p⁻¹ u q u⁻¹ − 1‖ ≤ g`, `u` unitary: the covariant difference of the generator is bounded by
  the gauge gradient (the converse of (207)).
* `expGaugeC_neg_I_smul_localLog`: `e^{iλ} = v′` for `λ = −i log v′`.
* `exists_norm_localLog_gaugeTransformAverage_mul_inv_sub_gaugeAverageLinear_localLog_le`:
  (209)–(211) for `v′` with the bounds (176)–(177), at a unitary gauge `u₁` that need not be `1`.

**Weaker than the print, said first.** One step; the background is small through its plaquettes
(`η² b`), not through (52); `u₁` is unitary-valued (in the print `G`-valued); the constants are
existential.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### The linear averages do not increase the supremum -/

section Contraction

variable {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ} [NeZero L] [NeZero N]

/-- **The linear average does not increase the supremum** (CMP 98 (211), p. 50 of the print):
at a unitary background `V`, if `‖ω(x)‖ ≤ B` at every site then `‖(q(V) ω)(z)‖ ≤ B` at every
coarse site: `(q(V) ω)(z)` is a convex combination of the conjugates of the values of `ω` by the
transports of `V`, which are unitary. -/
theorem norm_gaugeAverageLinear_apply_le (hF : IsContourChoice F)
    {V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ} (hV : ∀ l, ((V l : Aˣ) : A) ∈ unitary A)
    {ω : (ι → ZMod (L * N)) → A} {B : ℝ} (hω : ∀ x, ‖ω x‖ ≤ B) (z : ι → ZMod N) :
    ‖gaugeAverageLinear F L N V ω z‖ ≤ B := by
  obtain ⟨U, rfl⟩ : ∃ U : LatticeLink (ι → ZMod (L * N)) ι → unitary A,
      V = Unitary.toUnits ∘ U := ⟨fun l ↦ ⟨(V l : A), hV l⟩, funext fun l ↦ Units.ext rfl⟩
  rw [gaugeAverageLinear_apply]
  refine norm_contourAverage_le hF fun n _ Γ _ ↦ ?_
  have hP := map_pathHolonomy (e := (Pi.single · 1)) U (Unitary.toUnits : unitary A →* Aˣ)
    (torusBlockCenter L N z) Γ
  rw [← hP]
  have h₁ : ‖((Unitary.toUnits (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) Γ) :
      Aˣ) : A)‖ ≤ 1 :=
    norm_coe_unitary_le_one (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) Γ)
  have h₂ : ‖(((Unitary.toUnits (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
      Γ))⁻¹ : Aˣ) : A)‖ ≤ 1 :=
    norm_coe_unitary_le_one (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) Γ)⁻¹
  have h₃ := hω (pathEnd (Pi.single · 1) (torusBlockCenter L N z) Γ)
  have hB : 0 ≤ B := (norm_nonneg _).trans h₃
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul ((norm_mul_le _ _).trans
    ((mul_le_mul h₁ h₃ (norm_nonneg _) zero_le_one).trans_eq (one_mul B))) h₂ (norm_nonneg _)
    hB).trans_eq (mul_one B)

/-- **The linear averages along the levels do not increase the supremum** (CMP 98 (212), p. 50
of the print): at backgrounds `V j` that are unitary on the levels `j ≤ K`, if `‖ω(x)‖ ≤ B` on
the finest level `K` then `‖(Q′_{K-i}(V) ω)(z)‖ ≤ B` on every level `i ≤ K`. -/
theorem norm_finestGaugeAverageLinear_apply_le (hF : IsContourChoice F) {K : ℕ}
    {V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ}
    (hV : ∀ j, j ≤ K → ∀ l, ((V j l : Aˣ) : A) ∈ unitary A) {i : ℕ} (hi : i ≤ K)
    {ω : (ι → ZMod (towerSize L N K)) → A} {B : ℝ} (hω : ∀ x, ‖ω x‖ ≤ B) :
    ∀ z : ι → ZMod (towerSize L N i), ‖finestGaugeAverageLinear F L N K V i ω z‖ ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m, i + m = K := ⟨K - i, by omega⟩
  clear hi
  induction m generalizing i with
  | zero =>
    obtain rfl : i = K := by omega
    intro z
    rw [finestGaugeAverageLinear_self]
    exact hω z
  | succ m ih =>
    intro z
    have h := norm_gaugeAverageLinear_apply_le (N := towerSize L N i) hF (hV (i + 1) (by omega))
      (ih (i := i + 1) (by omega)) z
    rw [finestGaugeAverageLinear_succ V (by omega : i + 1 ≤ K)]
    exact h

end Contraction

/-! ### The generator of a gauge function near `1` -/

section Generator

variable (A) in
/-- **The generator of a gauge function near `1`** (the converse of CMP 98 (207), p. 50 of the
print): there are `ρ > 0` and `C ≥ 0`, depending on the algebra only, such that for
`‖a − 1‖ ≤ ρ` the logarithm inverts the exponential at `a` with `‖log a‖ ≤ C ‖a − 1‖`, and for
a unitary `u` and units `p`, `q` within `ρ` of `1` with `‖p⁻¹ u q u⁻¹ − 1‖ ≤ g` (the gauge
gradient on a link with transport `u`), the generators `−i log` satisfy
`‖u (−i log q) u⋆ − (−i log p)‖ ≤ C g`: the covariant difference of the generator is bounded by
the gauge gradient. The proof conjugates the logarithm by the unitary (`exists_localLog_conj`)
and uses its Lipschitz bound near `1` (`norm_localLog_sub_localLog_le`). -/
theorem exists_norm_conj_localLog_sub_localLog_le :
    ∃ ρ > 0, ∃ C ≥ 0,
      (∀ a : A, ‖a - 1‖ ≤ ρ →
        NormedSpace.exp (localLog ℂ A a) = a ∧ ‖localLog ℂ A a‖ ≤ C * ‖a - 1‖) ∧
      ∀ (u : unitary A) (p q : Aˣ) (g : ℝ), ‖(p : A) - 1‖ ≤ ρ → ‖(q : A) - 1‖ ≤ ρ →
        ‖((p⁻¹ * Unitary.toUnits u * q * (Unitary.toUnits u)⁻¹ : Aˣ) : A) - 1‖ ≤ g →
        ‖(u : A) * -(I • localLog ℂ A (q : A)) * star (u : A) -
          -(I • localLog ℂ A (p : A))‖ ≤ C * g := by
  obtain ⟨ρ₀, hρ₀, han, hb⟩ := exists_ball_localLog A
  obtain ⟨ρc, hρc, _Cc, -, hc⟩ := exists_localLog_conj A
  have hρ₀' : 0 < ρ₀ := hρ₀
  have hρc' : 0 < ρc := hρc
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min (ρ₀ / 2) (ρc / 2)) 1 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hρ₁ : ρ ≤ ρ₀ / 2 := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂ : ρ ≤ ρc / 2 := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρ₃ : ρ ≤ 1 := by rw [hρdef]; exact min_le_right _ _
  refine ⟨ρ, hρ0, 8 / ρ₀, by positivity, fun a ha ↦ ?_, fun u p q g hp hq hg ↦ ?_⟩
  · have ha' : ‖a - 1‖ < ρ₀ := by linarith
    obtain ⟨h1, h2⟩ := hb a ha'
    refine ⟨h1, h2.trans ?_⟩
    have hk : 0 ≤ 2 / ρ₀ * ‖a - 1‖ := by positivity
    linear_combination 3 * hk
  · -- the logarithm of the conjugate
    have hq' : ‖(q : A) - 1‖ < ρc := by linarith
    have hlt : ‖((Unitary.toUnits u : Aˣ) : A)‖ * ‖(((Unitary.toUnits u)⁻¹ : Aˣ) : A)‖ *
        ‖(q : A) - 1‖ < ρc := by
      have h1 : ‖((Unitary.toUnits u : Aˣ) : A)‖ ≤ 1 := norm_coe_unitary_le_one u
      have h2 : ‖(((Unitary.toUnits u)⁻¹ : Aˣ) : A)‖ ≤ 1 := norm_coe_unitary_le_one u⁻¹
      have h3 : ‖((Unitary.toUnits u : Aˣ) : A)‖ * ‖(((Unitary.toUnits u)⁻¹ : Aˣ) : A)‖ ≤ 1 :=
        (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans_lt hq'
    have hconj := (hc (q : A) hq').2.2 (Unitary.toUnits u) hlt
    rw [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv,
      Unitary.coe_star] at hconj
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Unitary.val_toUnits_apply,
      Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star] at hg
    -- the conjugate is near `1`
    have hW1 : (u : A) * (q : A) * star (u : A) - 1 = (u : A) * ((q : A) - 1) * star (u : A) := by
      rw [mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem u.prop]
    have hu1 : ‖(u : A)‖ ≤ 1 := norm_coe_unitary_le_one u
    have hu2 : ‖star (u : A)‖ ≤ 1 := by rw [norm_star]; exact hu1
    have hWn : ‖(u : A) * (q : A) * star (u : A) - 1‖ ≤ ρ₀ / 2 := by
      rw [hW1]
      have h1 : ‖(u : A) * ((q : A) - 1)‖ ≤ ‖(q : A) - 1‖ :=
        (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu1)
      have h2 : ‖(u : A) * ((q : A) - 1) * star (u : A)‖ ≤ ‖(q : A) - 1‖ :=
        (norm_mul_le _ _).trans
          ((mul_le_mul h1 hu2 (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
      linarith
    have hpn : ‖(p : A) - 1‖ ≤ ρ₀ / 2 := hp.trans hρ₁
    have hlip := norm_localLog_sub_localLog_le hρ₀' han (fun a ha ↦ (hb a ha).2) hWn hpn
    rw [hconj] at hlip
    -- the distance of the conjugate to `p`
    have he : (u : A) * (q : A) * star (u : A) - (p : A) =
        (p : A) * (((p⁻¹ : Aˣ) : A) * (u : A) * (q : A) * star (u : A) - 1) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    have hpn1 : ‖(p : A)‖ ≤ 2 := by
      have h1 : ‖(p : A)‖ ≤ ‖(p : A) - 1‖ + ‖(1 : A)‖ := by
        calc ‖(p : A)‖ = ‖((p : A) - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖(p : A) - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
      have h2 := norm_one_le_one (A := A)
      linarith
    have hdist : ‖(u : A) * (q : A) * star (u : A) - (p : A)‖ ≤ 2 * g := by
      rw [he]
      exact (norm_mul_le _ _).trans (mul_le_mul hpn1 hg (norm_nonneg _) zero_le_two)
    have e1 : (u : A) * -(I • localLog ℂ A (q : A)) * star (u : A) -
        -(I • localLog ℂ A (p : A)) =
        -(I • ((u : A) * localLog ℂ A (q : A) * star (u : A) - localLog ℂ A (p : A))) := by
      rw [smul_sub, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
      abel
    rw [e1, norm_neg, norm_I_smul]
    refine hlip.trans ?_
    have h4 : 4 / ρ₀ * ‖(u : A) * (q : A) * star (u : A) - (p : A)‖ ≤ 4 / ρ₀ * (2 * g) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    exact h4.trans_eq (by ring)

/-- **The exponential of the generator** (CMP 98 (207)): if the logarithm inverts the
exponential on the closed ball of radius `ρ` about `1` and the values of `v` lie in it, then
`v = e^{iλ}` for `λ = −i log v`. -/
theorem expGaugeC_neg_I_smul_localLog {X : Type*} {ρ : ℝ}
    (hexp : ∀ a : A, ‖a - 1‖ ≤ ρ → NormedSpace.exp (localLog ℂ A a) = a) {v : X → Aˣ}
    (hv : ∀ x, ‖(v x : A) - 1‖ ≤ ρ) :
    expGaugeC (fun x ↦ -(I • localLog ℂ A (v x : A))) = v := by
  funext x
  refine Units.ext ?_
  have h : ((expGaugeC (fun x ↦ -(I • localLog ℂ A (v x : A))) x : Aˣ) : A) =
      NormedSpace.exp (I • -(I • localLog ℂ A (v x : A))) := coe_expUnit _
  rw [h, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  exact hexp _ (hv x)

end Generator

/-! ### One step of the average of a product, read from the gauge function -/

section Step

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- WEAKER THAN THE PRINT, said first: one step (the composition (212)–(214) along the tower is
not here); the background is small through its plaquettes (`η² b`), not through (52); `u₁ = v₁`
is unitary-valued (in the print `G`-valued) with its relative transports from the block centres
within `α L η` of `1` (the finest level of (167)); `C` existential; the generator is read from
the gauge function, `λ = −i log v′`, where the print starts from `λ` ((207)).

**CMP 98 (209)–(211) for a gauge function with the bounds (176)–(177)** (p. 50 of the print,
read as an image): for `L ≥ 2` there are `a₃, b₃, α₃ > 0` and `C ≥ 0`, depending on `d`, `L` and
the algebra only, such that for every choice of contours, every volume with
`2 ((2 d + 3) L + 1) ≤ L N` and every spacing `η > 0` with `L η ≤ 1`: if the plaquettes of the
unitary field `U` are within `η² b` of `1` (`b ≤ b₃`), `v′` has gauge gradient at most `η a` and
values within `s` of `1` (`a, s ≤ a₃`), and `v₁` is unitary with relative transports from the
block centres within `α L η` of `1` (`α ≤ α₃`), then at every coarse site `z` the first average
`ṽ′ = (R₀v′v₁)‾ ((R₀v₁)‾)⁻¹` (CMP 98 (178)) has
`‖−i log ṽ′(z) − (q(U) λ)(z)‖ ≤ C (L η) (a + s) (a + s + α η)`, `λ = −i log v′` and
`q = gaugeAverageLinear` the linear average of (211). BINDERS: `a₃`, `b₃`, `α₃`, `C` before the
contours, the volume, the fields, `η`, `a`, `s`, `b`, `α`. -/
theorem exists_norm_localLog_gaugeTransformAverage_mul_inv_sub_gaugeAverageLinear_localLog_le
    (hL : 2 ≤ L) :
    ∃ a₃ > 0, ∃ b₃ > 0, ∃ α₃ > 0, ∃ C ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (v' v₁ : (ι → ZMod (L * N)) → Aˣ) (η a s b α : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 < η → L * η ≤ 1 → 0 ≤ a →
        a ≤ a₃ → 0 ≤ s → s ≤ a₃ → 0 ≤ b → b ≤ b₃ → 0 ≤ α → α ≤ α₃ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) v' (η * a) → GaugeValueLE v' s →
        (∀ x, ((v₁ x : Aˣ) : A) ∈ unitary A) →
        (∀ z : ι → ZMod N, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v₁ (torusBlockCenter L N z) Γ :
            Aˣ) : A) - 1‖ ≤ α * (L * η)) →
        ∀ z, ‖-(I • localLog ℂ A ((gaugeTransformAverage F L N (Unitary.toUnits ∘ U)
              (fun x ↦ v' x * v₁ x) z *
            (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹ : Aˣ) : A)) -
            gaugeAverageLinear F L N (Unitary.toUnits ∘ U)
              (fun x ↦ -(I • localLog ℂ A (v' x : A))) z‖ ≤
          C * (L * η) * (a + s) * (a + s + α * η) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, α₁, hα₁, C₁, hC₁, H1⟩ :=
    exists_norm_localLog_gaugeTransformAverage_mul_inv_sub_gaugeAverageLinear_le (ι := ι) A L hL
  obtain ⟨ρ, hρ, Cc, hCc, hval, hdiff⟩ := exists_norm_conj_localLog_sub_localLog_le A
  have ha₁' : 0 < a₁ := ha₁
  have hρ' : 0 < ρ := hρ
  have hCc' : 0 ≤ Cc := hCc
  have hC₁' : 0 ≤ C₁ := hC₁
  have hden : 0 < 2 * Cc + 1 := by linarith
  obtain ⟨a₃, ha₃⟩ : ∃ a₃ : ℝ, a₃ = min ρ (a₁ / (2 * Cc + 1)) := ⟨_, rfl⟩
  have ha₃0 : 0 < a₃ := by rw [ha₃]; exact lt_min hρ' (div_pos ha₁' hden)
  have ha₃ρ : a₃ ≤ ρ := by rw [ha₃]; exact min_le_left _ _
  have ha₃a : a₃ * (2 * Cc + 1) ≤ a₁ := by
    rw [ha₃]
    exact (le_div_iff₀ hden).1 (min_le_right _ _)
  refine ⟨a₃, ha₃0, b₁, hb₁, α₁, hα₁, C₁ * Cc * (Cc + 1), by positivity, ?_⟩
  intro F hF N _ U v' v₁ η a s b α hN hη hLη ha0 ha hs0 hs hb0 hb hα0 hα hp hW hv hv₁ htr₁ z
  have hsρ : s ≤ ρ := hs.trans ha₃ρ
  -- the generator `λ = −i log v′`: `e^{iλ} = v′`, `‖λ‖ ≤ C_c (a + s)`, `‖D λ‖ ≤ C_c (a + s) η`
  have hexp : expGaugeC (fun x ↦ -(I • localLog ℂ A (v' x : A))) = v' :=
    expGaugeC_neg_I_smul_localLog (fun c hc ↦ (hval c hc).1) fun x ↦ (hv x).1.trans hsρ
  have hâ0 : 0 ≤ Cc * (a + s) := by positivity
  have hâ : Cc * (a + s) ≤ a₁ := by
    have h1 : Cc * (a + s) ≤ Cc * (2 * a₃) := mul_le_mul_of_nonneg_left (by linarith) hCc'
    linarith [ha₃0.le]
  have hψ (x : ι → ZMod (L * N)) : ‖-(I • localLog ℂ A (v' x : A))‖ ≤ Cc * (a + s) := by
    rw [norm_neg, norm_I_smul]
    have h1 := (hval _ ((hv x).1.trans hsρ)).2
    have h2 : Cc * ‖(v' x : A) - 1‖ ≤ Cc * s := mul_le_mul_of_nonneg_left (hv x).1 hCc'
    have h3 : Cc * s ≤ Cc * (a + s) := mul_le_mul_of_nonneg_left (by linarith) hCc'
    exact h1.trans (h2.trans h3)
  have hDψ (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖covariantDiffC (Pi.single · 1) U (fun x ↦ -(I • localLog ℂ A (v' x : A))) l‖ ≤
        Cc * (a + s) * η := by
    have h1 := hdiff (U l) (v' l.site) (v' (l.target (Pi.single · 1))) (η * a)
      ((hv _).1.trans hsρ) ((hv _).1.trans hsρ) (hW l).1
    have h2 : Cc * (η * a) ≤ Cc * (a + s) * η := by
      have := mul_nonneg hCc' (mul_nonneg hη.le hs0)
      linear_combination this
    rw [covariantDiffC_apply]
    exact h1.trans h2
  -- the one step at the generator
  have h := H1 F hF N U v₁ (fun x ↦ -(I • localLog ℂ A (v' x : A))) η (Cc * (a + s)) b α hN hη
    hLη hâ0 hâ hb0 hb hα0 hα hp hψ hDψ hv₁ htr₁ z
  rw [hexp] at h
  refine h.trans ?_
  have hq : Cc * (a + s) + α * η ≤ (Cc + 1) * (a + s + α * η) := by
    have := mul_nonneg hCc' (mul_nonneg hα0 hη.le)
    linarith
  have hfin := mul_le_mul_of_nonneg_left hq
    (by positivity : 0 ≤ C₁ * (L * η) * (Cc * (a + s)))
  exact hfin.trans_eq (by ring)

end Step

end LatticeGauge
