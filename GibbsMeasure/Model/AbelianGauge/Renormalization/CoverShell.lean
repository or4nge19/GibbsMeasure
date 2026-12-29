/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OddCover

/-!
# The support-shell comparison of a finite cover

On the cover `p : (ℤ/JN)³ → (ℤ/N)³` (`OddCover.siteProj`), the fibres are the orbits of the
deck translations `x ↦ x + N w`, `w ∈ (ℤ/J)³` (`OddCover.deckShift`,
`OddCover.sum_filter_siteProj_eq`). This file proves the exponential image sum of [CV1,
eq:rgcov-exponential-image-sum] from the supports of the indices, as in the manuscript's proof,
and with it the projection estimate of [CV1, Proposition 4.2] with no image-sum hypothesis.

## Main results

* `OddCover.exists_deckCentre`, `OddCover.le_torusSupDist_add_deckShift` (**the shell lower
  bound**): for sets `A, B` of the cover of sup-norm diameter at most `L`, there is a deck centre
  `q` with `N |w - q| ≤ d(A, B + N w) + d₁ + 2L` for every deck class `w`, `d₁` the distance of
  the projections; and `d₁ ≤ d(A, B + N w)` (`setTorusSupDist_image_le_torusSupDist`). With
  `2 d₁ ≤ N` (the projected torus has side `N`) this is the manuscript's
  `d(A, B + N w) ≥ d₁ + (N - 2L)(|w - q| - 1)` for `|w - q| ≥ 2`.
* `OddCover.sum_ite_le_sixtyFour`: at most `27` deck classes lie within distance `1` of the
  centre (`ZMod.card_filter_torusSupDist_le_one_le`), and the others contribute at most
  `(2 / (1 - e⁻¹))³ ≤ 37`.
* `OddCover.sum_exp_neg_setTorusSupDist_deckShift_le` (**[CV1,
  eq:rgcov-exponential-image-sum]**): `∑_w e^{-γ d(A, B + N w)} ≤ 64 e^{-γ d₁}` for `γ ≥ 0`,
  `γ (N - 2L) ≥ 6`.
* `SiteSupport`: the site support of the native index types of a torus — photon sites, links
  (`{x, x + e_μ}`, diameter `1`), chamber indices `((x, g), α)` (`{x}`) and unit-lattice spinor
  indices `(z, α)` (`{z}`) — and `indexDist`, the
  sup-norm distance of the supports. `IsPrimitiveKernel O C γ`: `‖O(t, t')‖ ≤ C e^{-γ d(t, t')}`
  on the native matrices; a parameter family is primitive when each of its members is.
* `OddCover.torusFreeTreeLength_image_siteProj_le`, `OddCover.size_image_siteProj_le`
  ([CV1, eq:rgcov-projected-polymer-length], `d_M(pX') ≤ d_M(X')`) and
  `OddCover.sum_exp_neg_size_image_siteProj_le` (**[CV1, eq:rgcov-polymer-image-sum]**:
  `∑_{pX' = X, X' ∋ □} e^{-(κ_w + κ₀) d_M(X')} ≤ K₀ e^{-κ_w d_M(X)}`).
* `IsPrimitiveKernel.photonProjection`, `IsPrimitiveKernel.fermionProjection`
  (**[CV1, Proposition 4.2], the kernel estimate**): the signed image kernels of primitive kernels
  on `(ℤ/JN)³` are primitive on `(ℤ/N)³` with constant `64 C`, for `γ (N - 2) ≥ 6` (links) and
  `γ N ≥ 6` (chamber indices).

## References

* [CV1] *Cover agreement and common tuning* (`QED3/Submanuscripts/Cover agreement and common
  tuning (CV1)/CVM1.tex`), §4.2, lines 1128–1163.

## Searches

`OddCover.lean` has the signed image kernels `photonProjection`, `fermionProjection`, the
periodization estimate `PrimitiveSystem.project_isPrimitive` (with the image sum as a hypothesis)
and the `ℓ¹` deck sums `deckImageSum_le_sixtyFour`; the codex-cvm1 draft (`ports/GibbsMeasure-
codex-cvm1`, uncommitted) packaged the deck geometry as a hypothesis `IsSupportShellComparison`.
No support of an index, no deck translation and no proof of the image sum in the carrier
(searched `support`, `deck`, `shell`, `torusDist` in `Model/AbelianGauge/Renormalization/` and
`Model/ChamberDirac/`). No family of [MB1, (37)] or [FB1, (57)] on one torus index set has an
entrywise exponential bound in the carrier yet: the weakened photon kernel
`weakenedLineMinimizer` maps coarse to fine links (`exists_norm_weakenedLineMinimizer_le`), the
decay of the blocked chamber inverse is not proved (`ChamberDirac/BlockedInverse.lean`), and the
polymer propagators have weighted row norms (`ChamberDirac/BlockedPolymer.lean`).
-/

@[expose] public section

open Finset ZMod

namespace AbelianGauge

namespace OddCover

variable {ι : Type*} (J N : ℕ)

/-! ### Deck translations -/

/-- The deck translation `x ↦ x + N w` of the cover `(ℤ/JN)^ι → (ℤ/N)^ι`, `w ∈ (ℤ/J)^ι`. -/
def deckShift (w : ι → ZMod J) : ι → ZMod (J * N) :=
  fun μ ↦ ((N * (w μ).val : ℕ) : ZMod (J * N))

theorem siteProj_add (x y : ι → ZMod (J * N)) :
    siteProj J N (x + y) = siteProj J N x + siteProj J N y := by
  funext μ
  simp [siteProj]

variable [NeZero J] [NeZero N]

omit [NeZero N] in
@[simp]
theorem siteProj_deckShift (w : ι → ZMod J) : siteProj J N (deckShift J N w) = 0 := by
  funext μ
  simp [siteProj, deckShift]

omit [NeZero N] in
@[simp]
theorem siteProj_add_deckShift (x : ι → ZMod (J * N)) (w : ι → ZMod J) :
    siteProj J N (x + deckShift J N w) = siteProj J N x := by
  rw [siteProj_add, siteProj_deckShift, add_zero]

theorem deckShift_injective : Function.Injective (deckShift (ι := ι) J N) := by
  intro w w' h
  funext μ
  have h' := congrFun h μ
  simp only [deckShift] at h'
  have hw := (w μ).val_lt
  have hw' := (w' μ).val_lt
  have hJN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by nlinarith),
    Nat.mod_eq_of_lt (by nlinarith)] at h'
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hJN h')

/-- Two sites with the same projection differ by a deck translation. -/
theorem exists_eq_add_deckShift {x y : ι → ZMod (J * N)}
    (h : siteProj J N x = siteProj J N y) : ∃ w, x = y + deckShift J N w := by
  have hc : ∀ μ, ∃ k : ℕ, k < J ∧ (x μ - y μ).val = N * k := fun μ ↦ by
    have hμ := congrFun h μ
    simp only [siteProj] at hμ
    have h0 : ((x μ - y μ).val : ZMod N) = 0 := by
      have h1 : castHom (Dvd.intro_left J rfl : N ∣ J * N) (ZMod N) (x μ - y μ) = 0 := by
        rw [map_sub, hμ, sub_self]
      rwa [← ZMod.natCast_zmod_val (x μ - y μ), map_natCast] at h1
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
    refine ⟨k, ?_, hk⟩
    have hlt := (x μ - y μ).val_lt
    rw [hk, mul_comm J N] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  choose k hk hk' using hc
  refine ⟨fun μ ↦ (k μ : ZMod J), funext fun μ ↦ ?_⟩
  simp only [Pi.add_apply, deckShift, ZMod.val_natCast_of_lt (hk μ)]
  rw [← hk' μ, ZMod.natCast_zmod_val]
  ring

/-! ### The deck lower bound -/

omit [NeZero N] in
/-- **The deck lower bound in one coordinate.** If `a₀ - b₀ - N q ≡ u` on `ℤ/JN`, then for every
`a, b` and deck coordinate `w`, `N |w - q| ≤ |a - b - N w| + |u| + |a - a₀| + |b - b₀|`
(periodic absolute values on `ℤ/J` and `ℤ/JN`). -/
theorem mul_natAbs_valMinAbs_sub_le (a a₀ b b₀ : ZMod (J * N)) (q w : ZMod J) (u : ℤ)
    (hq : a₀ - b₀ - ((N * q.val : ℕ) : ZMod (J * N)) = (u : ZMod (J * N))) :
    N * (w - q).valMinAbs.natAbs ≤
      (a - b - ((N * w.val : ℕ) : ZMod (J * N))).valMinAbs.natAbs + u.natAbs +
        (a - a₀).valMinAbs.natAbs + (b - b₀).valMinAbs.natAbs := by
  set k := (a - b - ((N * w.val : ℕ) : ZMod (J * N))).valMinAbs
  set α := (a - a₀).valMinAbs
  set β := (b - b₀).valMinAbs
  have hk : (k : ZMod (J * N)) = a - b - ((N * w.val : ℕ) : ZMod (J * N)) := coe_valMinAbs _
  have hα : (α : ZMod (J * N)) = a - a₀ := coe_valMinAbs _
  have hβ : (β : ZMod (J * N)) = b - b₀ := coe_valMinAbs _
  have h0 : ((k - u - α + β - N * ((q.val : ℤ) - w.val) : ℤ) : ZMod (J * N)) = 0 := by
    push_cast
    rw [hk, hα, hβ, ← hq]
    push_cast
    ring
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  set n : ℤ := (w.val : ℤ) - q.val - J * t
  have hn : ((n : ℤ) : ZMod J) = w - q := by
    simp only [n]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, sub_zero]
  have hle : (w - q).valMinAbs.natAbs ≤ n.natAbs := natAbs_valMinAbs_le_natAbs_of_intCast_eq hn
  have hkey : (N : ℤ) * n = u + α - β - k := by
    simp only [n]
    push_cast at ht
    linear_combination ht
  have hm : ((N : ℤ) * n).natAbs ≤ k.natAbs + u.natAbs + α.natAbs + β.natAbs := by
    rw [hkey]
    omega
  calc N * (w - q).valMinAbs.natAbs ≤ N * n.natAbs := Nat.mul_le_mul_left _ hle
    _ = ((N : ℤ) * n).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ _ := hm

/-! ### The support-shell comparison of two sets -/

variable [Fintype ι] [DecidableEq ι]

omit [NeZero N] [DecidableEq ι] in
/-- **The centre of the deck sum**: two nonempty sets of the cover have points `a₀, b₀` realizing
the distance `d₁` of their projections, a deck coordinate `q` and integer offsets `u` with
`a₀ - b₀ - N q ≡ u`, `|u_μ| ≤ d₁`. -/
theorem exists_deckCentre {A B : Finset (ι → ZMod (J * N))} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ B, ∃ q : ι → ZMod J, ∃ u : ι → ℤ,
      setTorusSupDist (A.image (siteProj J N)) (B.image (siteProj J N)) =
        torusSupDist (siteProj J N a₀) (siteProj J N b₀) ∧
      (∀ μ, (u μ).natAbs ≤ torusSupDist (siteProj J N a₀) (siteProj J N b₀)) ∧
      ∀ μ, a₀ μ - b₀ μ - ((N * (q μ).val : ℕ) : ZMod (J * N)) = (u μ : ZMod (J * N)) := by
  obtain ⟨a', ha', b', hb', hd⟩ := exists_eq_setTorusSupDist (hA.image (siteProj J N))
    (hB.image (siteProj J N))
  obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 ha'
  obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hb'
  set u : ι → ℤ := fun μ ↦ (siteProj J N a₀ μ - siteProj J N b₀ μ).valMinAbs
  set r : ι → ℤ := fun μ ↦ (a₀ μ - b₀ μ).valMinAbs
  have hdvd : ∀ μ, (N : ℤ) ∣ r μ - u μ := fun μ ↦ by
    have h : ((u μ : ℤ) : ZMod N) = ((r μ : ℤ) : ZMod N) := by
      simp only [u, r, coe_valMinAbs]
      rw [← map_intCast (castHom (Dvd.intro_left J rfl : N ∣ J * N) (ZMod N)), coe_valMinAbs,
        map_sub]
      rfl
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  choose d hd' using hdvd
  refine ⟨a₀, ha₀, b₀, hb₀, fun μ ↦ (d μ : ZMod J), u, hd,
    fun μ ↦ natAbs_valMinAbs_le_torusSupDist _ _ μ, fun μ ↦ ?_⟩
  have hval : (((d μ : ZMod J)).val : ℤ) = d μ % J := ZMod.val_intCast _
  have hcast : ((N * ((d μ : ZMod J)).val : ℕ) : ZMod (J * N)) =
      ((r μ - u μ : ℤ) : ZMod (J * N)) := by
    have : ((N * ((d μ : ZMod J)).val : ℕ) : ℤ) = r μ - u μ - (J * N : ℕ) * (d μ / J) := by
      push_cast
      rw [hval, Int.emod_def, hd' μ]
      ring
    have hJN : ((J : ZMod (J * N)) * N) = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
    rw [← Int.cast_natCast, this]
    push_cast
    rw [hJN, zero_mul, sub_zero]
  rw [hcast]
  have hr : ((r μ : ℤ) : ZMod (J * N)) = a₀ μ - b₀ μ := coe_valMinAbs _
  rw [Int.cast_sub, hr]
  ring

omit [NeZero N] [DecidableEq ι] in
/-- **The deck lower bound**: if `A, B` have diameter at most `L`, for every point of `A`, every
point of `B` and every deck translation `w`, `N |w - q| ≤ |a - (b + N w)| + d₁ + 2L`, and the
projection gives `d₁ ≤ |a - (b + N w)|`. -/
theorem le_torusSupDist_add_deckShift {A B : Finset (ι → ZMod (J * N))} {L : ℕ}
    (hAL : ∀ a ∈ A, ∀ a' ∈ A, torusSupDist a a' ≤ L)
    (hBL : ∀ b ∈ B, ∀ b' ∈ B, torusSupDist b b' ≤ L)
    {a₀ b₀ : ι → ZMod (J * N)} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) {q : ι → ZMod J} {u : ι → ℤ}
    {d : ℕ} (hu : ∀ μ, (u μ).natAbs ≤ d)
    (hq : ∀ μ, a₀ μ - b₀ μ - ((N * (q μ).val : ℕ) : ZMod (J * N)) = (u μ : ZMod (J * N)))
    {a b : ι → ZMod (J * N)} (ha : a ∈ A) (hb : b ∈ B) (w : ι → ZMod J) :
    N * torusSupDist w q ≤ torusSupDist a (b + deckShift J N w) + d + 2 * L := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [torusSupDist]
  obtain ⟨μ, hμ⟩ := exists_eq_torusSupDist w q
  have h := mul_natAbs_valMinAbs_sub_le J N (a μ) (a₀ μ) (b μ) (b₀ μ) (q μ) (w μ) (u μ) (hq μ)
  have h1 : (a μ - b μ - ((N * (w μ).val : ℕ) : ZMod (J * N))).valMinAbs.natAbs ≤
      torusSupDist a (b + deckShift J N w) := by
    have := natAbs_valMinAbs_le_torusSupDist a (b + deckShift J N w) μ
    simpa [deckShift, sub_add_eq_sub_sub] using this
  have h2 := (natAbs_valMinAbs_le_torusSupDist a a₀ μ).trans (hAL a ha a₀ ha₀)
  have h3 := (natAbs_valMinAbs_le_torusSupDist b b₀ μ).trans (hBL b hb b₀ hb₀)
  rw [← hμ]
  have := hu μ
  omega

omit [DecidableEq ι] in
/-- The projection does not increase distances: `d₁ ≤ |a - (b + N w)|`. -/
theorem setTorusSupDist_image_le_torusSupDist {A B : Finset (ι → ZMod (J * N))}
    {a b : ι → ZMod (J * N)} (ha : a ∈ A) (hb : b ∈ B) (w : ι → ZMod J) :
    setTorusSupDist (A.image (siteProj J N)) (B.image (siteProj J N)) ≤
      torusSupDist a (b + deckShift J N w) := by
  refine (setTorusSupDist_le (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)).trans ?_
  rw [← siteProj_add_deckShift J N b w]
  exact torusSupDist_castHom_le _ _ _

/-! ### The exponential image sum -/

omit [DecidableEq ι] in
/-- The `ℓ¹` torus distance is at most `#ι` times the sup-norm distance. -/
theorem torusDist_le_card_mul_torusSupDist {M : ℕ} (x y : ι → ZMod M) :
    LatticeGauge.torusDist x y ≤ Fintype.card ι * torusSupDist x y := by
  rw [LatticeGauge.torusDist]
  calc ∑ ν, ((x ν - y ν).valMinAbs.natAbs : ℝ) ≤ ∑ _ν : ι, (torusSupDist x y : ℝ) :=
        Finset.sum_le_sum fun ν _ ↦ by exact_mod_cast natAbs_valMinAbs_le_torusSupDist x y ν
    _ = Fintype.card ι * torusSupDist x y := by simp

/-- `(2 / (1 - e⁻¹))³ ≤ 37`. -/
theorem two_div_one_sub_exp_neg_one_pow_three_le : (2 / (1 - Real.exp (-1))) ^ 3 ≤ 37 := by
  have he : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have hpos : 0 < 1 - Real.exp (-1) := by linarith
  have h1 : 2 / (1 - Real.exp (-1)) ≤ 16 / 5 := by
    rw [div_le_iff₀ hpos]
    linarith
  calc (2 / (1 - Real.exp (-1))) ^ 3 ≤ (16 / 5) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
    _ ≤ 37 := by norm_num

/-- **The deck shell sum** ([CV1, eq:rgcov-exponential-image-sum], the counting): the at most `27`
deck classes within distance `1` of the centre contribute at most `1` each, and every farther
class `j ≥ 2` contributes `e^{-ℓ¹}`; the total is at most `27 + 37 = 64`. -/
theorem sum_ite_le_sixtyFour (q : Fin 3 → ZMod J) :
    ∑ w : Fin 3 → ZMod J, (if torusSupDist w q ≤ 1 then (1 : ℝ)
      else Real.exp (-(1 * LatticeGauge.torusDist q w))) ≤ 64 := by
  have h27 : ((#{w | torusSupDist q w ≤ 1} : ℕ) : ℝ) ≤ 27 := by
    have := card_filter_torusSupDist_le_one_le q
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  calc ∑ w : Fin 3 → ZMod J, (if torusSupDist w q ≤ 1 then (1 : ℝ)
        else Real.exp (-(1 * LatticeGauge.torusDist q w)))
      ≤ ∑ w : Fin 3 → ZMod J, ((if torusSupDist q w ≤ 1 then (1 : ℝ) else 0) +
          Real.exp (-(1 * LatticeGauge.torusDist q w))) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [torusSupDist_comm]
        split_ifs
        · linarith [Real.exp_pos (-(1 * LatticeGauge.torusDist q w))]
        · linarith
    _ = ((#{w | torusSupDist q w ≤ 1} : ℕ) : ℝ) +
          ∑ w, Real.exp (-(1 * LatticeGauge.torusDist q w)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_one]
    _ ≤ 27 + (2 / (1 - Real.exp (-1))) ^ Fintype.card (Fin 3) :=
        add_le_add h27 (LatticeGauge.sum_exp_neg_mul_torusDist_le q one_pos)
    _ ≤ 27 + 37 := by
        rw [Fintype.card_fin]
        linarith [two_div_one_sub_exp_neg_one_pow_three_le]
    _ = 64 := by norm_num

/-- **The exponential image sum of the support-shell comparison** ([CV1,
eq:rgcov-exponential-image-sum]): for nonempty sets `A, B` of the cover `(ℤ/JN)³` of sup-norm
diameter at most `L`, with `γ ≥ 0` and `γ (N - 2L) ≥ 6`, the deck translates of `B` satisfy
`∑_w e^{-γ d(A, B + N w)} ≤ 64 e^{-γ d₁}`, `d₁` the distance of the projections on `(ℤ/N)³`. -/
theorem sum_exp_neg_setTorusSupDist_deckShift_le {A B : Finset (Fin 3 → ZMod (J * N))}
    (hA : A.Nonempty) (hB : B.Nonempty) {L : ℕ}
    (hAL : ∀ a ∈ A, ∀ a' ∈ A, torusSupDist a a' ≤ L)
    (hBL : ∀ b ∈ B, ∀ b' ∈ B, torusSupDist b b' ≤ L) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : 6 ≤ γ * ((N : ℝ) - 2 * L)) :
    ∑ w : Fin 3 → ZMod J,
        Real.exp (-γ * setTorusSupDist A (B.image (· + deckShift J N w))) ≤
      64 * Real.exp (-γ * setTorusSupDist (A.image (siteProj J N)) (B.image (siteProj J N))) := by
  obtain ⟨a₀, ha₀, b₀, hb₀, q, u, hd, hu, hq⟩ := exists_deckCentre J N hA hB
  set d₁ := setTorusSupDist (A.image (siteProj J N)) (B.image (siteProj J N))
  have hd₁ : 2 * d₁ ≤ N := by
    have := torusSupDist_le_div_two (siteProj J N a₀) (siteProj J N b₀)
    rw [← hd] at this
    omega
  have hu' : ∀ μ, (u μ).natAbs ≤ d₁ := fun μ ↦ hd ▸ hu μ
  have hNL : (2 * L : ℝ) < N := by
    by_contra h
    push Not at h
    nlinarith
  -- the pointwise bound
  have hpt : ∀ w : Fin 3 → ZMod J,
      Real.exp (-γ * setTorusSupDist A (B.image (· + deckShift J N w))) ≤
        Real.exp (-γ * d₁) * (if torusSupDist w q ≤ 1 then (1 : ℝ)
          else Real.exp (-(1 * LatticeGauge.torusDist q w))) := fun w ↦ by
    set D := setTorusSupDist A (B.image (· + deckShift J N w))
    have hBw : (B.image (· + deckShift J N w)).Nonempty := hB.image _
    have hlow : d₁ ≤ D := le_setTorusSupDist (fun a ha b' hb' ↦ by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
      exact setTorusSupDist_image_le_torusSupDist J N ha hb w) hA hBw
    have hdeck : N * torusSupDist w q ≤ D + d₁ + 2 * L := by
      obtain ⟨a, ha, b', hb', hD⟩ := exists_eq_setTorusSupDist hA hBw
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
      simp only [D, hD]
      exact le_torusSupDist_add_deckShift J N hAL hBL ha₀ hb₀ hu' hq ha hb w
    split_ifs with hj
    · rw [mul_one]
      have hlowR : (d₁ : ℝ) ≤ D := by exact_mod_cast hlow
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      set j := torusSupDist w q
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
      have hdeckR : (N : ℝ) * j ≤ D + d₁ + 2 * L := by exact_mod_cast hdeck
      have hd₁R : 2 * (d₁ : ℝ) ≤ N := by exact_mod_cast hd₁
      have hl1 : LatticeGauge.torusDist q w ≤ 3 * j := by
        have := torusDist_le_card_mul_torusSupDist q w
        rw [Fintype.card_fin, torusSupDist_comm] at this
        exact_mod_cast this
      have hshell : (6 : ℝ) * (j - 1) ≤ γ * ((N - 2 * L) * (j - 1)) := by
        have : 0 ≤ (j : ℝ) - 1 := by linarith
        nlinarith
      have hD : γ * (d₁ + (N - 2 * L) * (j - 1)) ≤ γ * D := by
        apply mul_le_mul_of_nonneg_left _ hγ
        nlinarith
      nlinarith
  calc ∑ w : Fin 3 → ZMod J,
        Real.exp (-γ * setTorusSupDist A (B.image (· + deckShift J N w)))
      ≤ ∑ w : Fin 3 → ZMod J, Real.exp (-γ * d₁) * (if torusSupDist w q ≤ 1 then (1 : ℝ)
          else Real.exp (-(1 * LatticeGauge.torusDist q w))) := Finset.sum_le_sum fun w _ ↦ hpt w
    _ = Real.exp (-γ * d₁) * ∑ w : Fin 3 → ZMod J, (if torusSupDist w q ≤ 1 then (1 : ℝ)
          else Real.exp (-(1 * LatticeGauge.torusDist q w))) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-γ * d₁) * 64 :=
        mul_le_mul_of_nonneg_left (sum_ite_le_sixtyFour J q) (Real.exp_pos _).le
    _ = 64 * Real.exp (-γ * d₁) := by ring

/-! ### Fibres of the cover -/

/-- **The fibre of the cover is the deck orbit**: summing over the sites above `siteProj y₀` is
summing over the deck translates `y₀ + N w`. -/
theorem sum_filter_siteProj_eq {M : Type*} [AddCommMonoid M] (y₀ : ι → ZMod (J * N))
    (f : (ι → ZMod (J * N)) → M) :
    ∑ y with siteProj J N y = siteProj J N y₀, f y = ∑ w, f (y₀ + deckShift J N w) := by
  symm
  refine Finset.sum_bij (fun w _ ↦ y₀ + deckShift J N w) (fun w _ ↦ ?_) (fun w _ w' _ h ↦ ?_)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · simp
  · exact deckShift_injective J N (add_left_cancel h)
  · obtain ⟨w, hw⟩ := exists_eq_add_deckShift J N (mem_filter.1 hy).2
    exact ⟨w, mem_univ _, hw.symm⟩

end OddCover

/-! ### Site supports of the native indices -/

/-- **The site support of a native index**: the photon sites (of a torus `(ℤ/n)^ι` or of the
covering lattice `ℤ^ι`) it meets. The primitive kernels of [CV1, §4.2] decay in the distance of
the supports of their row and column indices, and the common lifts of [CV1, Proposition 5.1] are
the indices supported in a comparison neighbourhood. -/
class SiteSupport (I : Type*) (X : outParam Type*) where
  /-- The photon sites of the index. -/
  siteSupport : I → Finset X

export SiteSupport (siteSupport)

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- A photon site is its own support. -/
instance : SiteSupport (ι → R) (ι → R) := ⟨fun x ↦ {x}⟩

/-- A link meets its two endpoints. -/
instance [AddMonoidWithOne R] : SiteSupport (LatticeGauge.LatticeLink (ι → R) ι) (ι → R) :=
  ⟨fun l ↦ {l.site, l.site + Pi.single l.dir 1}⟩

/-- A chamber index `((x, g), α)` sits at its photon site `x`. -/
instance {s : Type*} : SiteSupport (((ι → R) × SignedPerm ι) × s) (ι → R) :=
  ⟨fun a ↦ {a.1.1}⟩

/-- A unit-lattice spinor index `(z, α)` sits at its unit site `z`. -/
instance {s : Type*} : SiteSupport ((ι → R) × s) (ι → R) :=
  ⟨fun a ↦ {a.1}⟩

theorem siteSupport_link [AddMonoidWithOne R] (l : LatticeGauge.LatticeLink (ι → R) ι) :
    siteSupport l = {l.site, l.site + Pi.single l.dir 1} :=
  rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
theorem siteSupport_chamber {s : Type*} (a : ((ι → R) × SignedPerm ι) × s) :
    siteSupport a = {a.1.1} :=
  rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
theorem siteSupport_spinor {s : Type*} (a : (ι → R) × s) : siteSupport a = {a.1} :=
  rfl

variable {n : ℕ}

/-- The distance `d(t, t')` of two indices: the sup-norm distance of their site supports. -/
def indexDist {I K : Type*} [SiteSupport I (ι → ZMod n)] [SiteSupport K (ι → ZMod n)] (i : I)
    (k : K) : ℕ :=
  setTorusSupDist (siteSupport i) (siteSupport k)

/-- **A primitive kernel along support maps** ([CV1, §4.2], Bałaban's localization of coarse
objects on the fine lattice): rows and columns of possibly different index types, each mapped to a
set of sites of one torus, with `‖O(t, t')‖ ≤ C e^{-γ d(supp t, supp t')}`. `IsPrimitiveKernel` is
the case of the native supports (`isPrimitiveKernelOn_siteSupport_iff`); a coarse index is placed on
the fine torus by an explicit support map (e.g. the centre of its block). -/
def IsPrimitiveKernelOn {I K 𝕜 : Type*} [Norm 𝕜] (suppI : I → Finset (ι → ZMod n))
    (suppK : K → Finset (ι → ZMod n)) (O : Matrix I K 𝕜) (C γ : ℝ) : Prop :=
  ∀ i k, ‖O i k‖ ≤ C * Real.exp (-γ * setTorusSupDist (suppI i) (suppK k))

/-- **A primitive kernel** ([CV1, §4.2]): `‖O(t, t')‖ ≤ C e^{-γ d(t, t')}` for the distance of the
site supports of the native row and column indices, the native-support case of
`IsPrimitiveKernelOn`. A parameter family `O(s, A)` is primitive when every `O(s, A)` is, with
common constants. -/
abbrev IsPrimitiveKernel {I K 𝕜 : Type*} [SiteSupport I (ι → ZMod n)]
    [SiteSupport K (ι → ZMod n)] [Norm 𝕜] (O : Matrix I K 𝕜) (C γ : ℝ) : Prop :=
  IsPrimitiveKernelOn siteSupport siteSupport O C γ

omit [DecidableEq ι] in
/-- The native supports give back `IsPrimitiveKernel`. -/
@[simp]
theorem isPrimitiveKernelOn_siteSupport_iff {I K 𝕜 : Type*} [SiteSupport I (ι → ZMod n)]
    [SiteSupport K (ι → ZMod n)] [Norm 𝕜] {O : Matrix I K 𝕜} {C γ : ℝ} :
    IsPrimitiveKernelOn siteSupport siteSupport O C γ ↔ IsPrimitiveKernel O C γ :=
  Iff.rfl

theorem torusSupDist_add_single_le [NeZero n] (x : ι → ZMod n) (μ : ι) :
    torusSupDist x (x + Pi.single μ 1) ≤ 1 := by
  rw [torusSupDist_le_iff]
  intro ν
  by_cases h : ν = μ
  · subst h
    simp only [Pi.add_apply, Pi.single_eq_same, sub_add_cancel_left]
    exact natAbs_valMinAbs_le_natAbs_of_intCast_eq (a := (-1 : ZMod n)) (k := -1) (by simp)
  · simp [Pi.single_eq_of_ne h]

/-- The support of a link has sup-norm diameter at most `1`. -/
theorem torusSupDist_le_one_of_mem_siteSupport_link [NeZero n]
    (l : LatticeGauge.LatticeLink (ι → ZMod n) ι) {x y : ι → ZMod n}
    (hx : x ∈ siteSupport l) (hy : y ∈ siteSupport l) : torusSupDist x y ≤ 1 := by
  rw [siteSupport_link, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · exact torusSupDist_add_single_le _ _
  · rw [torusSupDist_comm]; exact torusSupDist_add_single_le _ _
  · simp

namespace OddCover

variable (J N : ℕ) [NeZero J] [NeZero N]

omit [NeZero J] [NeZero N] in
theorem siteSupport_linkProj (l : LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι) :
    siteSupport (linkProj J N l) = (siteSupport l).image (siteProj J N) := by
  rw [siteSupport_link, siteSupport_link, image_insert, image_singleton, siteProj_add]
  congr 3
  funext μ
  by_cases h : μ = l.dir <;> simp [siteProj, linkProj, Pi.single_apply, h]

omit [DecidableEq ι] [NeZero J] [NeZero N] in
theorem siteSupport_chamberProj {s : Type*} (a : ((ι → ZMod (J * N)) × SignedPerm ι) × s) :
    siteSupport (chamberProj J N a) = (siteSupport a).image (siteProj J N) := by
  rw [siteSupport_chamber, siteSupport_chamber, image_singleton]
  rfl

omit [NeZero J] [NeZero N] in
theorem siteSupport_link_add_deckShift (y : ι → ZMod (J * N)) (μ : ι) (w : ι → ZMod J) :
    siteSupport (⟨y + deckShift J N w, μ⟩ : LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι) =
      (siteSupport (⟨y, μ⟩ : LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι)).image
        (· + deckShift J N w) := by
  rw [siteSupport_link, siteSupport_link, image_insert, image_singleton,
    add_right_comm y (deckShift J N w)]

/-! ### The projected primitive systems -/

/-- The links above a link of the small torus are the deck translates of its lift. -/
theorem sum_filter_linkProj_eq {M : Type*} [AddCommMonoid M]
    (j : LatticeGauge.LatticeLink (ι → ZMod N) ι)
    (f : LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι → M) :
    ∑ t with linkProj J N t = j, f t =
      ∑ w, f ⟨(linkLift J N j).site + deckShift J N w, j.dir⟩ := by
  symm
  refine Finset.sum_bij (fun w _ ↦ ⟨(linkLift J N j).site + deckShift J N w, j.dir⟩)
    (fun w _ ↦ ?_) (fun w _ w' _ h ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and]
    have := linkProj_linkLift J N j
    simp only [linkProj, linkLift] at this ⊢
    rw [siteProj_add_deckShift]
    exact this
  · have h' := congrArg LatticeGauge.LatticeLink.site h
    exact deckShift_injective J N (add_left_cancel h')
  · have ht' := (mem_filter.1 ht).2
    have hsite : siteProj J N t.site = siteProj J N (linkLift J N j).site := by
      have h1 := congrArg LatticeGauge.LatticeLink.site ht'
      have h2 := congrArg LatticeGauge.LatticeLink.site (linkProj_linkLift J N j)
      exact h1.trans h2.symm
    obtain ⟨w, hw⟩ := exists_eq_add_deckShift J N hsite
    refine ⟨w, mem_univ _, ?_⟩
    have hdir : t.dir = j.dir := congrArg LatticeGauge.LatticeLink.dir ht'
    cases t
    simp only at hw hdir
    rw [hw, hdir]

/-- The chamber indices above a chamber index are the deck translates of its lift. -/
theorem sum_filter_chamberProj_eq {s : Type*} [Fintype s] [DecidableEq s] {M : Type*}
    [AddCommMonoid M] (a : ((ι → ZMod N) × SignedPerm ι) × s)
    (f : ((ι → ZMod (J * N)) × SignedPerm ι) × s → M) :
    ∑ t with chamberProj J N t = a, f t =
      ∑ w, f (((chamberLift J N a).1.1 + deckShift J N w, a.1.2), a.2) := by
  symm
  refine Finset.sum_bij (fun w _ ↦ (((chamberLift J N a).1.1 + deckShift J N w, a.1.2), a.2))
    (fun w _ ↦ ?_) (fun w _ w' _ h ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and]
    have := chamberProj_chamberLift J N a
    simp only [chamberProj, chamberLift] at this ⊢
    rw [siteProj_add_deckShift]
    exact this
  · have h' := congrArg (fun t ↦ t.1.1) h
    exact deckShift_injective J N (add_left_cancel h')
  · have ht' := (mem_filter.1 ht).2
    have hsite : siteProj J N t.1.1 = siteProj J N (chamberLift J N a).1.1 := by
      have h1 := congrArg (fun t ↦ t.1.1) ht'
      have h2 := congrArg (fun t ↦ t.1.1) (chamberProj_chamberLift J N a)
      exact h1.trans h2.symm
    obtain ⟨w, hw⟩ := exists_eq_add_deckShift J N hsite
    refine ⟨w, mem_univ _, ?_⟩
    have hrest : (t.1.2, t.2) = (a.1.2, a.2) := by
      have := congrArg (fun t ↦ (t.1.2, t.2)) ht'
      simpa [chamberProj] using this
    obtain ⟨⟨y, g⟩, α⟩ := t
    simp only [Prod.mk.injEq] at hw hrest
    rw [hw, hrest.1, hrest.2]

/-- **The support-shell image sum for links** ([CV1, eq:rgcov-exponential-image-sum]): link
supports have diameter `1`, so for `γ ≥ 0` and `γ (N - 2) ≥ 6`,
`∑_{p t = j} e^{-γ d(lift i, t)} ≤ 64 e^{-γ d(i, j)}`. -/
theorem sum_exp_neg_indexDist_linkProj_le {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : 6 ≤ γ * ((N : ℝ) - 2))
    (i j : LatticeGauge.LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    ∑ t with linkProj J N t = j, Real.exp (-γ * indexDist (linkLift J N i) t) ≤
      64 * Real.exp (-γ * indexDist i j) := by
  rw [sum_filter_linkProj_eq]
  have h := sum_exp_neg_setTorusSupDist_deckShift_le J N (A := siteSupport (linkLift J N i))
    (B := siteSupport (linkLift J N j)) (by simp [siteSupport_link]) (by simp [siteSupport_link])
    (L := 1) (fun a ha a' ha' ↦ torusSupDist_le_one_of_mem_siteSupport_link _ ha ha')
    (fun a ha a' ha' ↦ torusSupDist_le_one_of_mem_siteSupport_link _ ha ha') hγ
    (by simpa using hgap)
  rw [← siteSupport_linkProj, ← siteSupport_linkProj, linkProj_linkLift, linkProj_linkLift] at h
  convert h using 3 with w
  · simp only [indexDist]
    rw [← siteSupport_link_add_deckShift]
    rfl
  · rfl

/-- **The chamber image sum**: chamber supports are single sites, so for `γ ≥ 0` and
`γ N ≥ 6`, `∑_{p t = a} e^{-γ d(lift b, t)} ≤ 64 e^{-γ d(b, a)}`. -/
theorem sum_exp_neg_indexDist_chamberProj_le {s : Type*} [Fintype s] [DecidableEq s] {γ : ℝ}
    (hγ : 0 ≤ γ) (hgap : 6 ≤ γ * N) (b a : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) :
    ∑ t with chamberProj J N t = a, Real.exp (-γ * indexDist (chamberLift J N b) t) ≤
      64 * Real.exp (-γ * indexDist b a) := by
  rw [sum_filter_chamberProj_eq]
  have h := sum_exp_neg_setTorusSupDist_deckShift_le J N (A := siteSupport (chamberLift J N b))
    (B := siteSupport (chamberLift J N a)) (by simp [siteSupport_chamber])
    (by simp [siteSupport_chamber]) (L := 0)
    (fun x hx y hy ↦ by
      rw [siteSupport_chamber, mem_singleton] at hx hy
      rw [hx, hy, torusSupDist_self])
    (fun x hx y hy ↦ by
      rw [siteSupport_chamber, mem_singleton] at hx hy
      rw [hx, hy, torusSupDist_self]) hγ (by simpa using hgap)
  rw [← siteSupport_chamberProj, ← siteSupport_chamberProj, chamberProj_chamberLift,
    chamberProj_chamberLift] at h
  convert h using 3 with w
  · simp only [indexDist, siteSupport_chamber, image_singleton]
  · rfl


/-! ### Unit spinors -/

/-- **The unit-spinor index projection**: the site projection, keeping the spin component. -/
def spinorProj {s : Type*} (a : (ι → ZMod (J * N)) × s) : (ι → ZMod N) × s :=
  (siteProj J N a.1, a.2)

/-- The canonical lift of a unit-spinor index. -/
def spinorLift {s : Type*} (a : (ι → ZMod N) × s) : (ι → ZMod (J * N)) × s :=
  (LatticeGauge.minimalLift J N a.1, a.2)

omit [Fintype ι] [DecidableEq ι] [NeZero J] [NeZero N] in
@[simp]
theorem spinorProj_spinorLift {s : Type*} (a : (ι → ZMod N) × s) :
    spinorProj J N (spinorLift J N a) = a :=
  Prod.ext (funext fun μ ↦ LatticeGauge.castHom_minimalLift a.1 μ) rfl

/-- **The unit-spinor operator on the smaller torus** from the signed image kernel ([CV1,
eq:rgcov-signed-image-kernel]): spinor fields carry the antiperiodic character
`χ(w) = (-1)^{w₁ + w₂ + w₃}`, as chamber spinors do (`fermionProjection`). -/
def spinorProjection {s : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix ((ι → ZMod (J * N)) × s) ((ι → ZMod (J * N)) × s) ℂ) :
    Matrix ((ι → ZMod N) × s) ((ι → ZMod N) × s) ℂ :=
  Matrix.periodize (spinorLift J N) (spinorProj J N) (fun a ↦ fermionSign J N a.1) A

omit [DecidableEq ι] [NeZero J] [NeZero N] in
theorem siteSupport_spinorProj {s : Type*} (a : (ι → ZMod (J * N)) × s) :
    siteSupport (spinorProj J N a) = (siteSupport a).image (siteProj J N) := by
  rw [siteSupport_spinor, siteSupport_spinor, image_singleton]
  rfl

/-- The unit-spinor indices above a unit-spinor index are the deck translates of its lift. -/
theorem sum_filter_spinorProj_eq {s : Type*} [Fintype s] [DecidableEq s] {M : Type*}
    [AddCommMonoid M] (a : (ι → ZMod N) × s) (f : (ι → ZMod (J * N)) × s → M) :
    ∑ t with spinorProj J N t = a, f t =
      ∑ w, f ((spinorLift J N a).1 + deckShift J N w, a.2) := by
  symm
  refine Finset.sum_bij (fun w _ ↦ ((spinorLift J N a).1 + deckShift J N w, a.2))
    (fun w _ ↦ ?_) (fun w _ w' _ h ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and]
    have := spinorProj_spinorLift J N a
    simp only [spinorProj, spinorLift] at this ⊢
    rw [siteProj_add_deckShift]
    exact this
  · have h' := congrArg (fun t ↦ t.1) h
    exact deckShift_injective J N (add_left_cancel h')
  · have ht' := (mem_filter.1 ht).2
    have hsite : siteProj J N t.1 = siteProj J N (spinorLift J N a).1 := by
      have h1 := congrArg (fun t ↦ t.1) ht'
      have h2 := congrArg (fun t ↦ t.1) (spinorProj_spinorLift J N a)
      exact h1.trans h2.symm
    obtain ⟨w, hw⟩ := exists_eq_add_deckShift J N hsite
    refine ⟨w, mem_univ _, ?_⟩
    have hrest : t.2 = a.2 := by
      have := congrArg (fun t ↦ t.2) ht'
      simpa [spinorProj] using this
    obtain ⟨y, α⟩ := t
    simp only [Prod.mk.injEq] at hw hrest ⊢
    exact ⟨hw.symm, hrest.symm⟩

/-- **The unit-spinor image sum**: unit-spinor supports are single sites, so for `γ ≥ 0` and
`γ N ≥ 6`, `∑_{p t = a} e^{-γ d(lift b, t)} ≤ 64 e^{-γ d(b, a)}`. -/
theorem sum_exp_neg_indexDist_spinorProj_le {s : Type*} [Fintype s] [DecidableEq s] {γ : ℝ}
    (hγ : 0 ≤ γ) (hgap : 6 ≤ γ * N) (b a : (Fin 3 → ZMod N) × s) :
    ∑ t with spinorProj J N t = a, Real.exp (-γ * indexDist (spinorLift J N b) t) ≤
      64 * Real.exp (-γ * indexDist b a) := by
  rw [sum_filter_spinorProj_eq]
  have h := sum_exp_neg_setTorusSupDist_deckShift_le J N (A := siteSupport (spinorLift J N b))
    (B := siteSupport (spinorLift J N a)) (by simp [siteSupport_spinor])
    (by simp [siteSupport_spinor]) (L := 0)
    (fun x hx y hy ↦ by
      rw [siteSupport_spinor, mem_singleton] at hx hy
      rw [hx, hy, torusSupDist_self])
    (fun x hx y hy ↦ by
      rw [siteSupport_spinor, mem_singleton] at hx hy
      rw [hx, hy, torusSupDist_self]) hγ (by simpa using hgap)
  rw [← siteSupport_spinorProj, ← siteSupport_spinorProj, spinorProj_spinorLift,
    spinorProj_spinorLift] at h
  convert h using 3 with w
  · simp only [indexDist, siteSupport_spinor, image_singleton]
  · rfl

end OddCover

variable (J N : ℕ) [NeZero J] [NeZero N]

open OddCover

/-- **The photon projection of a primitive kernel is primitive with constant `64 C`**
([CV1, Proposition 4.2], the exponential image sum proved from the support shells): no image-sum
hypothesis. -/
theorem IsPrimitiveKernel.photonProjection
    {A : Matrix (LatticeGauge.LatticeLink (Fin 3 → ZMod (J * N)) (Fin 3))
      (LatticeGauge.LatticeLink (Fin 3 → ZMod (J * N)) (Fin 3)) ℂ} {C γ : ℝ}
    (hA : IsPrimitiveKernel A C γ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hgap : 6 ≤ γ * ((N : ℝ) - 2)) :
    IsPrimitiveKernel (OddCover.photonProjection J N A) (64 * C) γ := fun i j ↦
  PrimitiveSystem.project_isPrimitive (linkLift J N) (linkProj J N) (fun _ ↦ 1) A
    (fun i t ↦ (indexDist (linkLift J N i) t : ℝ)) (fun i j ↦ (indexDist i j : ℝ)) C γ
    (by simp) (fun i t ↦ hA _ _) (sum_exp_neg_indexDist_linkProj_le J N hγ hgap) hC i j

/-- **The fermion projection of a primitive kernel is primitive with constant `64 C`**
([CV1, Proposition 4.2]): the antiperiodic sign has norm one. -/
theorem IsPrimitiveKernel.fermionProjection {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s) ℂ} {C γ : ℝ}
    (hA : IsPrimitiveKernel A C γ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hgap : 6 ≤ γ * N) :
    IsPrimitiveKernel (OddCover.fermionProjection J N A) (64 * C) γ := fun b a ↦
  PrimitiveSystem.project_isPrimitive (chamberLift J N) (chamberProj J N)
    (fun t ↦ fermionSign J N t.1.1) A
    (fun b t ↦ (indexDist (chamberLift J N b) t : ℝ)) (fun b a ↦ (indexDist b a : ℝ)) C γ
    (fun t ↦ by simp) (fun b t ↦ hA _ _) (sum_exp_neg_indexDist_chamberProj_le J N hγ hgap) hC b a

/-- **The unit-spinor projection of a primitive kernel is primitive with constant `64 C`**
([CV1, Proposition 4.2]): the antiperiodic sign has norm one. -/
theorem IsPrimitiveKernel.spinorProjection {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix ((Fin 3 → ZMod (J * N)) × s) ((Fin 3 → ZMod (J * N)) × s) ℂ} {C γ : ℝ}
    (hA : IsPrimitiveKernel A C γ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hgap : 6 ≤ γ * N) :
    IsPrimitiveKernel (OddCover.spinorProjection J N A) (64 * C) γ := fun b a ↦
  PrimitiveSystem.project_isPrimitive (spinorLift J N) (spinorProj J N)
    (fun t ↦ fermionSign J N t.1) A
    (fun b t ↦ (indexDist (spinorLift J N b) t : ℝ)) (fun b a ↦ (indexDist b a : ℝ)) C γ
    (fun t ↦ by simp) (fun b t ↦ hA _ _) (sum_exp_neg_indexDist_spinorProj_le J N hγ hgap) hC b a

/-! ### The polymer image sum -/

namespace OddCover

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J N : ℕ) [NeZero J] [NeZero N]

omit [DecidableEq ι] [NeZero J] [NeZero N] in
/-- **Projection does not increase the size of a polymer** ([CV1,
eq:rgcov-projected-polymer-length], `d_M(pX') ≤ d_M(X')`): every lift of `X'` to `ℤ^ι` is a lift
of its projection. -/
theorem torusFreeTreeLength_image_siteProj_le (X : Finset (ι → ZMod (J * N))) :
    EuclideanSpace.torusFreeTreeLength N (X.image (siteProj J N)) ≤
      EuclideanSpace.torusFreeTreeLength (J * N) X := by
  refine EuclideanSpace.le_torusFreeTreeLength fun Z hZ ↦
    EuclideanSpace.torusFreeTreeLength_le_treeLength ?_
  rw [← hZ, image_image]
  congr 1
  funext n μ
  simp [siteProj]

omit [NeZero J] [NeZero N] in
/-- `d_M(pX') ≤ d_M(X')` for the real polymer sizes, `X'` wall-connected. -/
theorem size_image_siteProj_le {X : Finset (Fin 3 → ZMod (J * N))}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * N))).induce
      (X : Set (Fin 3 → ZMod (J * N)))).Connected) :
    Polymer.size N (X.image (siteProj J N)) ≤ Polymer.size (J * N) X :=
  ENNReal.toReal_mono (EuclideanSpace.torusFreeTreeLength_ne_top hX)
    (torusFreeTreeLength_image_siteProj_le J N X)

omit [NeZero J] [NeZero N] in
/-- **The polymer image sum** ([CV1, eq:rgcov-polymer-image-sum]): the wall-connected polymers
`X' ∋ □` of the cover whose projection is `X` satisfy
`∑ e^{-(κ_w + κ₀) d_M(X')} ≤ K₀ e^{-κ_w d_M(X)}` for `κ₀ ≥ 54 log 72`, `κ_w ≥ 0`: the factor of
rate `κ_w` is at most the one of `X`, and the polymers through `□` sum to at most `K₀`. -/
theorem sum_exp_neg_size_image_siteProj_le (q : Fin 3 → ZMod (J * N))
    (𝒮 : Finset (Finset (Fin 3 → ZMod (J * N))))
    (h𝒮 : ∀ X ∈ 𝒮, q ∈ X ∧ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * N))).induce
      (X : Set (Fin 3 → ZMod (J * N)))).Connected)
    (X : Finset (Fin 3 → ZMod N)) {κw κ₀ : ℝ} (hκw : 0 ≤ κw) (hκ₀ : Polymer.decay₀ ≤ κ₀) :
    ∑ X' ∈ 𝒮 with X'.image (siteProj J N) = X,
        Real.exp (-(κw + κ₀) * Polymer.size (J * N) X') ≤
      Polymer.count₀ * Real.exp (-κw * Polymer.size N X) := by
  calc ∑ X' ∈ 𝒮 with X'.image (siteProj J N) = X,
        Real.exp (-(κw + κ₀) * Polymer.size (J * N) X')
      ≤ ∑ X' ∈ 𝒮 with X'.image (siteProj J N) = X,
          Real.exp (-κw * Polymer.size N X) * Real.exp (-κ₀ * Polymer.size (J * N) X') := by
        refine sum_le_sum fun X' hX' ↦ ?_
        obtain ⟨hX'𝒮, hX'X⟩ := mem_filter.1 hX'
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h := size_image_siteProj_le J N (h𝒮 X' hX'𝒮).2
        rw [hX'X] at h
        nlinarith
    _ ≤ ∑ X' ∈ 𝒮, Real.exp (-κw * Polymer.size N X) *
          Real.exp (-κ₀ * Polymer.size (J * N) X') :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = Real.exp (-κw * Polymer.size N X) *
          ∑ X' ∈ 𝒮, Real.exp (-κ₀ * Polymer.size (J * N) X') := by rw [mul_sum]
    _ ≤ Real.exp (-κw * Polymer.size N X) * Polymer.count₀ :=
        mul_le_mul_of_nonneg_left (Polymer.sum_exp_neg_mul_size_le q 𝒮 h𝒮 hκ₀) (by positivity)
    _ = Polymer.count₀ * Real.exp (-κw * Polymer.size N X) := by ring

/-- **The projected polymer family** ([CV1, Proposition 4.2], the bound on `M_k(X, A)`): for a
fermion polymer family `A(X')` on the cover, primitive with constant `C e^{-(κ_w + κ₀) d_M(X')}`,
whose row at the lift of `b` vanishes unless `X'` contains the cube `q b`, the projected family
`∑_{pX' = X} A(X')` (signed image kernels) has
`|·(b, a)| ≤ 64 K₀ C e^{-γ d(b, a)} e^{-κ_w d_M(X)}`. -/
theorem norm_sum_fermionProjection_le {M' : ℕ} [NeZero M'] {s : Type*} [Fintype s]
    [DecidableEq s]
    (A : Finset (Fin 3 → ZMod (J * M')) →
      Matrix (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s) ℂ)
    (𝒮 : Finset (Finset (Fin 3 → ZMod (J * M'))))
    (h𝒮 : ∀ X ∈ 𝒮, ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
      (X : Set (Fin 3 → ZMod (J * M')))).Connected)
    {C γ κw κ₀ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hgap : 6 ≤ γ * N) (hκw : 0 ≤ κw)
    (hκ₀ : Polymer.decay₀ ≤ κ₀)
    (hA : ∀ X ∈ 𝒮,
      IsPrimitiveKernel (A X) (C * Real.exp (-(κw + κ₀) * Polymer.size (J * M') X)) γ)
    (q : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s → Fin 3 → ZMod (J * M'))
    (hsupp : ∀ X ∈ 𝒮, ∀ b t, A X (chamberLift J N b) t ≠ 0 → q b ∈ X)
    (X : Finset (Fin 3 → ZMod M')) (b a : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) :
    ‖∑ X' ∈ 𝒮 with X'.image (siteProj J M') = X, fermionProjection J N (A X') b a‖ ≤
      64 * Polymer.count₀ * C * Real.exp (-γ * indexDist b a) *
        Real.exp (-κw * Polymer.size M' X) := by
  set 𝒯 := 𝒮.filter fun X' ↦ q b ∈ X'
  have hzero : ∀ X' ∈ 𝒮, q b ∉ X' → fermionProjection J N (A X') b a = 0 := fun X' hX' hq ↦ by
    rw [fermionProjection, Matrix.periodize_apply]
    refine sum_eq_zero fun t _ ↦ ?_
    by_contra h
    exact hq (hsupp X' hX' b t (right_ne_zero_of_mul h))
  have hsplit : ∑ X' ∈ 𝒮 with X'.image (siteProj J M') = X, fermionProjection J N (A X') b a =
      ∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X, fermionProjection J N (A X') b a := by
    rw [filter_filter]
    refine (sum_subset (fun X' hX' ↦ ?_) fun X' hX' hX'' ↦ ?_).symm
    · rw [mem_filter] at hX' ⊢
      exact ⟨hX'.1, hX'.2.2⟩
    · rw [mem_filter] at hX' hX''
      exact hzero X' hX'.1 fun hq ↦ hX'' ⟨hX'.1, hq, hX'.2⟩
  rw [hsplit]
  calc ‖∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X, fermionProjection J N (A X') b a‖
      ≤ ∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X, ‖fermionProjection J N (A X') b a‖ :=
        norm_sum_le _ _
    _ ≤ ∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X,
          64 * C * Real.exp (-γ * indexDist b a) *
            Real.exp (-(κw + κ₀) * Polymer.size (J * M') X') := by
        refine sum_le_sum fun X' hX' ↦ ?_
        have hX'𝒮 : X' ∈ 𝒮 := (mem_filter.1 (mem_filter.1 hX').1).1
        have h := IsPrimitiveKernel.fermionProjection J N (hA X' hX'𝒮) (by positivity) hγ hgap b a
        calc _ ≤ 64 * (C * Real.exp (-(κw + κ₀) * Polymer.size (J * M') X')) *
              Real.exp (-γ * indexDist b a) := h
          _ = _ := by ring
    _ = 64 * C * Real.exp (-γ * indexDist b a) * ∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X,
          Real.exp (-(κw + κ₀) * Polymer.size (J * M') X') := by rw [mul_sum]
    _ ≤ 64 * C * Real.exp (-γ * indexDist b a) *
          (Polymer.count₀ * Real.exp (-κw * Polymer.size M' X)) :=
        mul_le_mul_of_nonneg_left (OddCover.sum_exp_neg_size_image_siteProj_le J M' (q b) 𝒯
          (fun X' hX' ↦ ⟨(mem_filter.1 hX').2, h𝒮 X' (mem_filter.1 hX').1⟩) X hκw hκ₀)
          (by positivity)
    _ = _ := by ring


/-- **The projected unit-spinor polymer family** ([CV1, Proposition 4.2], the bound on
`M_k(X, A)` on unit blocks): as `norm_sum_fermionProjection_le`, for a polymer family of
unit-spinor kernels `A(X')` on the cover, primitive with constant `C e^{-(κ_w + κ₀) d_M(X')}`,
whose row at the lift of `b` vanishes unless `X'` contains the cube `q b`:
`|∑_{pX' = X} A(X')(b, a)| ≤ 64 K₀ C e^{-γ d(b, a)} e^{-κ_w d_M(X)}`. -/
theorem norm_sum_spinorProjection_le {M' : ℕ} [NeZero M'] {s : Type*} [Fintype s]
    [DecidableEq s]
    (A : Finset (Fin 3 → ZMod (J * M')) →
      Matrix ((Fin 3 → ZMod (J * N)) × s) ((Fin 3 → ZMod (J * N)) × s) ℂ)
    (𝒮 : Finset (Finset (Fin 3 → ZMod (J * M'))))
    (h𝒮 : ∀ X ∈ 𝒮, ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
      (X : Set (Fin 3 → ZMod (J * M')))).Connected)
    {C γ κw κ₀ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hgap : 6 ≤ γ * N) (hκw : 0 ≤ κw)
    (hκ₀ : Polymer.decay₀ ≤ κ₀)
    (hA : ∀ X ∈ 𝒮,
      IsPrimitiveKernel (A X) (C * Real.exp (-(κw + κ₀) * Polymer.size (J * M') X)) γ)
    (q : (Fin 3 → ZMod N) × s → Fin 3 → ZMod (J * M'))
    (hsupp : ∀ X ∈ 𝒮, ∀ b t, A X (spinorLift J N b) t ≠ 0 → q b ∈ X)
    (X : Finset (Fin 3 → ZMod M')) (b a : (Fin 3 → ZMod N) × s) :
    ‖∑ X' ∈ 𝒮 with X'.image (siteProj J M') = X, spinorProjection J N (A X') b a‖ ≤
      64 * Polymer.count₀ * C * Real.exp (-γ * indexDist b a) *
        Real.exp (-κw * Polymer.size M' X) := by
  set 𝒯 := 𝒮.filter fun X' ↦ q b ∈ X'
  have hzero : ∀ X' ∈ 𝒮, q b ∉ X' → spinorProjection J N (A X') b a = 0 := fun X' hX' hq ↦ by
    rw [spinorProjection, Matrix.periodize_apply]
    refine sum_eq_zero fun t _ ↦ ?_
    by_contra h
    exact hq (hsupp X' hX' b t (right_ne_zero_of_mul h))
  have hsplit : ∑ X' ∈ 𝒮 with X'.image (siteProj J M') = X, spinorProjection J N (A X') b a =
      ∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X, spinorProjection J N (A X') b a := by
    rw [filter_filter]
    refine (sum_subset (fun X' hX' ↦ ?_) fun X' hX' hX'' ↦ ?_).symm
    · rw [mem_filter] at hX' ⊢
      exact ⟨hX'.1, hX'.2.2⟩
    · rw [mem_filter] at hX' hX''
      exact hzero X' hX'.1 fun hq ↦ hX'' ⟨hX'.1, hq, hX'.2⟩
  rw [hsplit]
  calc ‖∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X, spinorProjection J N (A X') b a‖
      ≤ ∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X, ‖spinorProjection J N (A X') b a‖ :=
        norm_sum_le _ _
    _ ≤ ∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X,
          64 * C * Real.exp (-γ * indexDist b a) *
            Real.exp (-(κw + κ₀) * Polymer.size (J * M') X') := by
        refine sum_le_sum fun X' hX' ↦ ?_
        have hX'𝒮 : X' ∈ 𝒮 := (mem_filter.1 (mem_filter.1 hX').1).1
        have h := IsPrimitiveKernel.spinorProjection J N (hA X' hX'𝒮) (by positivity) hγ hgap b a
        calc _ ≤ 64 * (C * Real.exp (-(κw + κ₀) * Polymer.size (J * M') X')) *
              Real.exp (-γ * indexDist b a) := h
          _ = _ := by ring
    _ = 64 * C * Real.exp (-γ * indexDist b a) * ∑ X' ∈ 𝒯 with X'.image (siteProj J M') = X,
          Real.exp (-(κw + κ₀) * Polymer.size (J * M') X') := by rw [mul_sum]
    _ ≤ 64 * C * Real.exp (-γ * indexDist b a) *
          (Polymer.count₀ * Real.exp (-κw * Polymer.size M' X)) :=
        mul_le_mul_of_nonneg_left (OddCover.sum_exp_neg_size_image_siteProj_le J M' (q b) 𝒯
          (fun X' hX' ↦ ⟨(mem_filter.1 hX').2, h𝒮 X' (mem_filter.1 hX').1⟩) X hκw hκ₀)
          (by positivity)
    _ = _ := by ring

end OddCover

end AbelianGauge
