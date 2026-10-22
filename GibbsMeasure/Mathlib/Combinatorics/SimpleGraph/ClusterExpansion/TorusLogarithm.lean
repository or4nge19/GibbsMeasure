/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Logarithm
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The logarithm of a factorizing integral on the three-dimensional torus of cubes

The cubes of the torus `ℝ³ / Nℤ³` are indexed by `(ℤ/N)³`, adjacent when they share a wall
(`addCayley (range fun i => Pi.single i 1)`, of degree at most `6`), and a set `X` of cubes has the
linear size `d(X) = (torusTreeLength N X).toReal`. The hypotheses of
`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six` on this size are theorems:

* the volume bound `#X ≤ 27 (d(X) + 1) ≤ c_X (d(X) + 1)` for wall-connected `X`
  (`EuclideanSpace.card_le_three_pow_mul_toReal_torusTreeLength_add_one`), for `27 ≤ c_X`;
* the count `∑_{X ∋ x wall-connected} e^{-κ₀ d(X)} ≤ e^{κ₃} / (36 (e - 1)) ≤ K₀`,
  `κ₃ = 27 (2 log 6 + 1)`, for `κ₀ ≥ κ₃` (`SimpleGraph.sum_exp_neg_mul_le_of_card_le` with `Δ = 6`,
  `c = 27`): `EuclideanSpace.sum_exp_neg_mul_toReal_torusTreeLength_le`;
* the union estimate with constant `3 ≥ √6` (`EuclideanSpace.torusTreeLength_biUnion_add_le`):
  `EuclideanSpace.toReal_torusTreeLength_biUnion_add_le_of_sqrt_le`.

`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_torus` is the logarithm of the factorizing
integral on the torus, with `Λ` the wall-connected sets of cubes, under the smallness conditions
only; `SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_torus_of_eq` takes the constants
`c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀} / 36`, which satisfy the conditions above.

## References

* NLM1, Proposition 6.1 `prop:rgnl-cluster-logarithm`, with the polymer constants of RNM1
  Appendix B (`c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36`). The linear size here is the length
  of networks inside the polymer (`torusTreeLength`); the manuscripts' `d_M` admits free networks.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- A wall-connected set of torus cubes has finite tree length. -/
theorem torusTreeLength_ne_top {X : Finset (ι → ZMod N)}
    (hX : ((addCayley (Set.range fun i : ι => Pi.single i (1 : ZMod N))).induce
      (X : Set (ι → ZMod N))).Connected) :
    torusTreeLength N X ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card)
    (le_self_add.trans (torusTreeLength_add_one_le_card hX))

/-- **Composition of linear sizes on the torus, in real numbers** (CMP 116 (2.27)): for
wall-connected sets `Y ∈ D` with wall-connected union and `a ≥ √(d + 3)`,
`d(⋃ D) + a ≤ ∑_{Y ∈ D} (d(Y) + a)`. -/
theorem toReal_torusTreeLength_biUnion_add_le_of_sqrt_le {D : Finset (Finset (ι → ZMod N))}
    (hD₀ : ∀ Y ∈ D, ((addCayley (Set.range fun i : ι => Pi.single i (1 : ZMod N))).induce
      (Y : Set (ι → ZMod N))).Connected)
    (hD : ((addCayley (Set.range fun i : ι => Pi.single i (1 : ZMod N))).induce
      (D.biUnion id : Set (ι → ZMod N))).Connected) {a : ℝ} (ha : √(Fintype.card ι + 3) ≤ a) :
    (torusTreeLength N (D.biUnion id)).toReal + a ≤
      ∑ Y ∈ D, ((torusTreeLength N Y).toReal + a) := by
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg _).trans ha
  have h := torusTreeLength_biUnion_add_le (N := N) (fun Y hY => (hD₀ Y hY).nonempty.elim
    fun y => ⟨y, y.2⟩) hD (ENNReal.ofReal_le_ofReal ha)
  have hfin : ∀ Y ∈ D, torusTreeLength N Y + ENNReal.ofReal a ≠ ⊤ := fun Y hY =>
    ENNReal.add_ne_top.2 ⟨torusTreeLength_ne_top (hD₀ Y hY), ENNReal.ofReal_ne_top⟩
  have h' := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) h
  rw [ENNReal.toReal_add (torusTreeLength_ne_top hD) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha0, ENNReal.toReal_sum hfin] at h'
  refine h'.trans (le_of_eq (sum_congr rfl fun Y hY => ?_))
  rw [ENNReal.toReal_add (torusTreeLength_ne_top (hD₀ Y hY)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha0]

/-- **The domain count on the three-dimensional torus at the polymer constants**: a finite family
of wall-connected sets of cubes of `(ℤ/N)³` containing `x` has
`∑ e^{-κ₀ d(X)} ≤ e^{27 (2 log 6 + 1)} / (36 (e - 1))` for `κ₀ ≥ 27 (2 log 6 + 1)`. -/
theorem sum_exp_neg_mul_toReal_torusTreeLength_le [NeZero N] (x : Fin 3 → ZMod N)
    (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ S ∈ 𝒮, x ∈ S ∧ ((addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).induce
      (S : Set (Fin 3 → ZMod N))).Connected) {κ₀ : ℝ}
    (hκ₀ : 27 * (2 * Real.log 6 + 1) ≤ κ₀) :
    ∑ S ∈ 𝒮, Real.exp (-κ₀ * (torusTreeLength N S).toReal) ≤
      Real.exp (27 * (2 * Real.log 6 + 1)) / (36 * (Real.exp 1 - 1)) := by
  classical
  have h := sum_exp_neg_mul_le_of_card_le (G := addCayley (Set.range fun i : Fin 3 =>
    Pi.single i (1 : ZMod N))) (Δ := 6) (by norm_num)
    (fun v => (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])) x 𝒮 h𝒮
    (fun S => (torusTreeLength N S).toReal) (c := 27) (fun _ _ => ENNReal.toReal_nonneg)
    (fun S hS => (card_le_three_pow_mul_toReal_torusTreeLength_add_one (h𝒮 S hS).2).trans_eq
      (by rw [Fintype.card_fin]; norm_num))
    (by simpa using hκ₀)
  refine h.trans (le_of_eq ?_)
  norm_num

end EuclideanSpace

namespace SimpleGraph

open EuclideanSpace

variable {T : Type*} {N : ℕ}

/-- **The logarithm of a factorizing integral on the three-dimensional torus of cubes.** Let the
terms `t : T` have distinct wall-connected supports `sup t` of cubes of `(ℤ/N)³`, `V t ∈ S (sup t)`
with `‖V t‖ ≤ H e^{-(κ - 2κ₀ - 2) d(sup t)}`, `d = toReal ∘ torusTreeLength N`, and let `ℐ` be
norm nonincreasing and factorizing over non-touching block sets. Let `Λ` be the wall-connected
sets of cubes. For constants `27 ≤ c_X ≤ κ₀`, `κ₀ ≥ 27 (2 log 6 + 1)`,
`e^{27 (2 log 6 + 1)} / (36 (e - 1)) ≤ K₀`, `κ ≥ 5κ₀ + 4` and the smallness conditions of
`map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six`: `ℐ (exp ∑_t V t) = exp ∑_X 𝐄(X)`,
the series of norms defining each `𝐄(X)` converges, and
`‖𝐄(X)‖ ≤ 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) d X}` for nonempty `X`. -/
theorem map_exp_sum_eq_exp_sum_localClusterSum_torus [NeZero N] [Fintype T]
    {sup : T → Finset (Fin 3 → ZMod N)}
    {𝔹 𝔸 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹] [CompleteSpace 𝔹]
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖)
    {S : Finset (Fin 3 → ZMod N) → Subalgebra ℂ 𝔹} (hS : Monotone S)
    (hSc : ∀ Y, IsClosed (S Y : Set 𝔹))
    (hℐ : ∀ Γ : Finset (Finset (Fin 3 → ZMod N)),
      (addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).overlapGraph.IsIndepSet
        (Γ : Set (Finset (Fin 3 → ZMod N))) →
      ∀ g : Finset (Fin 3 → ZMod N) → 𝔹, (∀ Y ∈ Γ, g Y ∈ S Y) →
        ℐ (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, ℐ (g Y))
    (hsupc : ∀ t, ((addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).induce
      (sup t : Set (Fin 3 → ZMod N))).Connected) (hsupi : Function.Injective sup)
    {V : T → 𝔹} (hV : ∀ t, V t ∈ S (sup t)) {κ κ₀ K₀ c_X H_cl : ℝ} (hH : 0 ≤ H_cl)
    (hVb : ∀ t, ‖V t‖ ≤ H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusTreeLength N (sup t)).toReal))
    (hcX : 27 ≤ c_X) (hcXκ₀ : c_X ≤ κ₀) (hκ₀ : 27 * (2 * Real.log 6 + 1) ≤ κ₀)
    (hK₀ : Real.exp (27 * (2 * Real.log 6 + 1)) / (36 * (Real.exp 1 - 1)) ≤ K₀)
    (ha₃ : 0 ≤ κ - 5 * κ₀ - 4)
    (hsmall₁ : H_cl ≤ 1) (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
      Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2) {Λ : Finset (Finset (Fin 3 → ZMod N))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).induce
      (Y : Set (Fin 3 → ZMod N))).Connected) :
    ℐ (NormedSpace.exp (∑ t, V t)) = NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
      localClusterSum (addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).overlapGraph
        id (fun Y => ℐ (mayerActivity (addCayley (Set.range fun i : Fin 3 =>
          Pi.single i (1 : ZMod N))) sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X) ∧
    (∀ X, Summable fun n =>
      ‖localClusterTerm
        (addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).overlapGraph id
        (fun Y => ℐ (mayerActivity (addCayley (Set.range fun i : Fin 3 =>
          Pi.single i (1 : ZMod N))) sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X n‖) ∧
    ∀ X : Finset (Fin 3 → ZMod N), X.Nonempty →
      ‖localClusterSum
        (addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).overlapGraph id
        (fun Y => ℐ (mayerActivity (addCayley (Set.range fun i : Fin 3 =>
          Pi.single i (1 : ZMod N))) sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X‖ ≤
        14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
          Real.exp (-(κ - 5 * κ₀ - 4) * (torusTreeLength N X).toReal) := by
  classical
  set H := addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N)) with hH_def
  have hΔ : ∀ v, H.degree v ≤ 6 := fun v =>
    (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])
  have hne : ∀ t, (sup t).Nonempty := fun t => (hsupc t).nonempty.elim fun y => ⟨y, y.2⟩
  have hmemΛ : ∀ {Y}, Y ∈ Λ ↔ (H.induce (Y : Set (Fin 3 → ZMod N))).Connected := hΛ _
  have h3 : √((Fintype.card (Fin 3) : ℝ) + 3) ≤ 3 := by
    rw [Fintype.card_fin, Real.sqrt_le_left (by norm_num)]; norm_num
  have hK₀0 : 0 ≤ K₀ := le_trans (div_nonneg (Real.exp_pos _).le
    (mul_nonneg (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]))) hK₀
  have hcount' : ∀ x (𝒮 : Finset (Finset (Fin 3 → ZMod N))),
      (∀ S ∈ 𝒮, x ∈ S ∧ (H.induce (S : Set (Fin 3 → ZMod N))).Connected) →
      ∑ S ∈ 𝒮, Real.exp (-κ₀ * (torusTreeLength N S).toReal) ≤ K₀ := fun x 𝒮 h𝒮 =>
    (sum_exp_neg_mul_toReal_torusTreeLength_le x 𝒮 h𝒮 hκ₀).trans hK₀
  refine map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six (H := H) (sup := sup)
    (d := fun Y => (torusTreeLength N Y).toReal) ℐ hℐ₁ hS hSc hℐ hΔ hne
    (fun _ => ENNReal.toReal_nonneg) ?_ ?_ ?_ (fun Y hY => (hmemΛ.1 hY)) ?_ ?_ ?_ hV hH hVb hK₀0
    (by linarith) hcXκ₀ ha₃ hsmall₁ hsmall₂ hsmall₃
  · -- the count of the terms
    intro b
    have himg : ∑ t with b ∈ sup t, Real.exp (-κ₀ * (torusTreeLength N (sup t)).toReal) =
        ∑ S ∈ ((univ : Finset T).filter fun t => b ∈ sup t).image sup,
          Real.exp (-κ₀ * (torusTreeLength N S).toReal) :=
      (sum_image (f := fun S => Real.exp (-κ₀ * (torusTreeLength N S).toReal))
        fun t _ s _ h => hsupi h).symm
    rw [himg]
    refine hcount' b _ fun S hS => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hS
    exact ⟨(mem_filter.1 ht).2, hsupc t⟩
  · -- the union estimate of the terms
    intro C hC
    have hu := connected_induce_biUnion_of_connected_induce hsupc hC
    have hD : C.biUnion sup = (C.image sup).biUnion id := by
      ext b; simp
    have h := toReal_torusTreeLength_biUnion_add_le_of_sqrt_le (N := N) (D := C.image sup)
      (fun Y hY => by obtain ⟨t, -, rfl⟩ := mem_image.1 hY; exact hsupc t) (hD ▸ hu) h3
    rw [← hD, sum_image fun t _ s _ h => hsupi h, sum_add_distrib, sum_const, nsmul_eq_mul] at h
    have hC0 : (1 : ℝ) ≤ #C := by
      obtain ⟨⟨t, ht⟩⟩ := hC.nonempty
      exact_mod_cast card_pos.2 ⟨t, ht⟩
    linarith
  · -- `Λ` contains the unions of the connected families
    intro C hC
    exact hmemΛ.2 (connected_induce_biUnion_of_connected_induce hsupc hC)
  · -- the volume bound
    intro Y hY
    refine (card_le_three_pow_mul_toReal_torusTreeLength_add_one (hmemΛ.1 hY)).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by linarith [show (3 : ℝ) ^ 3 = 27 by norm_num])
      (by positivity)
  · -- the count of `Λ`
    intro v
    exact hcount' v _ fun S hS => ⟨(mem_filter.1 hS).2, hmemΛ.1 (mem_filter.1 hS).1⟩
  · -- the composition inequality
    intro D hDΛ hD
    exact toReal_torusTreeLength_biUnion_add_le_of_sqrt_le (fun Y hY => hmemΛ.1 (hDΛ hY)) hD h3

/-- The polymer constants `c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀} / 36` satisfy the conditions
of `map_exp_sum_eq_exp_sum_localClusterSum_torus`. -/
theorem polymerConstants_le :
    (27 : ℝ) ≤ 54 ∧ (54 : ℝ) ≤ 54 * Real.log 72 ∧ 27 * (2 * Real.log 6 + 1) ≤ 54 * Real.log 72 ∧
      Real.exp (27 * (2 * Real.log 6 + 1)) / (36 * (Real.exp 1 - 1)) ≤
        Real.exp (54 * Real.log 72) / 36 := by
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hl12 : 1 ≤ Real.log 12 := (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith)
  have hl72 : Real.log 72 = Real.log 6 + Real.log 12 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hκ : 27 * (2 * Real.log 6 + 1) ≤ 54 * Real.log 72 := by rw [hl72]; linarith
  refine ⟨by norm_num, by rw [hl72]; linarith, hκ, ?_⟩
  calc Real.exp (27 * (2 * Real.log 6 + 1)) / (36 * (Real.exp 1 - 1))
      ≤ Real.exp (27 * (2 * Real.log 6 + 1)) / 36 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith)
    _ ≤ Real.exp (54 * Real.log 72) / 36 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.2 hκ) (by norm_num)

/-- **The logarithm of a factorizing integral on the three-dimensional torus, at the polymer
constants** `c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀} / 36` (RNM1 Appendix B; NLM1
Proposition 6.1): under the hypotheses of `map_exp_sum_eq_exp_sum_localClusterSum_torus` other than
the conditions on the constants, `ℐ (exp ∑_t V t) = exp ∑_X 𝐄(X)`, the series of norms defining
each `𝐄(X)` converges, and `‖𝐄(X)‖ ≤ 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) d X}`. -/
theorem map_exp_sum_eq_exp_sum_localClusterSum_torus_of_eq [NeZero N] [Fintype T]
    {sup : T → Finset (Fin 3 → ZMod N)}
    {𝔹 𝔸 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹] [CompleteSpace 𝔹]
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖)
    {S : Finset (Fin 3 → ZMod N) → Subalgebra ℂ 𝔹} (hS : Monotone S)
    (hSc : ∀ Y, IsClosed (S Y : Set 𝔹))
    (hℐ : ∀ Γ : Finset (Finset (Fin 3 → ZMod N)),
      (addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).overlapGraph.IsIndepSet
        (Γ : Set (Finset (Fin 3 → ZMod N))) →
      ∀ g : Finset (Fin 3 → ZMod N) → 𝔹, (∀ Y ∈ Γ, g Y ∈ S Y) →
        ℐ (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, ℐ (g Y))
    (hsupc : ∀ t, ((addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).induce
      (sup t : Set (Fin 3 → ZMod N))).Connected) (hsupi : Function.Injective sup)
    {V : T → 𝔹} (hV : ∀ t, V t ∈ S (sup t)) {κ κ₀ K₀ c_X H_cl : ℝ} (hcX : c_X = 54)
    (hκ₀ : κ₀ = 54 * Real.log 72) (hK₀ : K₀ = Real.exp κ₀ / 36) (hH : 0 ≤ H_cl)
    (hVb : ∀ t, ‖V t‖ ≤ H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusTreeLength N (sup t)).toReal))
    (ha₃ : 0 ≤ κ - 5 * κ₀ - 4)
    (hsmall₁ : H_cl ≤ 1) (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
      Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2) {Λ : Finset (Finset (Fin 3 → ZMod N))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).induce
      (Y : Set (Fin 3 → ZMod N))).Connected) :
    ℐ (NormedSpace.exp (∑ t, V t)) = NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
      localClusterSum (addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).overlapGraph
        id (fun Y => ℐ (mayerActivity (addCayley (Set.range fun i : Fin 3 =>
          Pi.single i (1 : ZMod N))) sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X) ∧
    (∀ X, Summable fun n =>
      ‖localClusterTerm
        (addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).overlapGraph id
        (fun Y => ℐ (mayerActivity (addCayley (Set.range fun i : Fin 3 =>
          Pi.single i (1 : ZMod N))) sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X n‖) ∧
    ∀ X : Finset (Fin 3 → ZMod N), X.Nonempty →
      ‖localClusterSum
        (addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))).overlapGraph id
        (fun Y => ℐ (mayerActivity (addCayley (Set.range fun i : Fin 3 =>
          Pi.single i (1 : ZMod N))) sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X‖ ≤
        14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
          Real.exp (-(κ - 5 * κ₀ - 4) * (torusTreeLength N X).toReal) := by
  obtain ⟨h1, h2, h3, h4⟩ := polymerConstants_le
  subst hcX hκ₀ hK₀
  exact map_exp_sum_eq_exp_sum_localClusterSum_torus ℐ hℐ₁ hS hSc hℐ hsupc hsupi hV hH hVb h1 h2
    h3 h4 ha₃ hsmall₁ hsmall₂ hsmall₃ hΛ

end SimpleGraph
