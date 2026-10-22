/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube.MixedDerivative
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube.GridCells

/-!
# Local terms of the domains that meet a face

On the torus, at the scales `i ∈ I` (cubes `(ℤ/Nᵢ)⁴` of side `sᵢ = M / Lⁱ`), let the local terms
`e i X` of wall-connected domains `X` be bounded by `C e^{-(1 - δ) κ d(X)}`, and let `e i X` vanish
unless a point of one of the sets `B η`, `η ∈ H` (the supports of the pieces of a weight), lies
within `2 sᵢ + ε` of the cubes of `X`. If every domain of the family has a cube within `2 sᵢ + ε`
of a set `S` (the face hyperplanes of the cells), each `B η` lies in a torus ball of radius `R`
and at distance `≥ D` from `S`, then the local terms of the family sum to at most
`|H| C K₀ ∑ᵢ (2 (R + 2) Lⁱ / M + 6)⁴ e^{-(κ/4) [D Lⁱ/(4M) - 4]₊}`, a constant that depends neither
on the torus nor on the positions (`sum_norm_le_card_mul_tsum_cubeCount_torus`).

This is [Y] Lemma 3.13 (iii) (and Proposition 6.2 (ii), (6.19)) for local terms satisfying [Y]'s
(d1) and (d3) as hypotheses on the data: a domain `X ∈ 𝒳_∂` has a hull `X⁺` meeting a face
hyperplane (Lemma 3.13 (i)), hence a cube within `2 sᵢ` of it; and by (d1) a term with nonzero
weight has a plaquette of `X⁺` with barycentre in a support. With `D = R + 2` the series is [Y]'s
`C_face(R)` up to the form of the exponent. That Bałaban's sourced vacuum energies satisfy (d1) and
(d3) is [Y] Theorem 3.1 (d), not proved here.
-/

@[expose] public section

noncomputable section

open Finset Metric Set Function SimpleGraph

namespace EuclideanSpace

/-- **The local terms of the domains near a set `S`** ([Y] Lemma 3.13 (iii), (6.19)): the sum, over
the scales and the domains with a cube near `S`, of local terms that vanish unless the domain comes
near one of the supports `B η` (`η ∈ H`), each at distance `≥ D` from `S` in a torus ball of radius
`R`, is at most `|H|` times [Y]'s series. -/
theorem sum_norm_le_card_mul_tsum_cubeCount_torus {F : Type*} [NormedAddCommGroup F]
    {I : Finset ℕ} {L M ε : ℝ} (hL : 2 ≤ L) (hM : 0 < M) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hεs : ∀ i ∈ I, ε ≤ M / L ^ i) {N : ℕ → ℕ}
    {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (N i)))}
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin 4 => Pi.single k (1 : ZMod (N i)))).induce
        (X : Set (Fin 4 → ZMod (N i)))).Connected)
    {e : ∀ i, Finset (Fin 4 → ZMod (N i)) → F} {C κ δ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hκδ : 5 ^ 4 * (2 * Real.log 8 + 1) ≤ (3 / 4 - δ) * κ)
    (hbd : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ‖e i X‖ ≤ C * Real.exp (-((1 - δ) * κ) * (torusTreeLength (N i) X).toReal))
    {η : Type*} {H : Finset η} {B : η → Set (EuclideanSpace ℝ (Fin 4))}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {x : η → EuclideanSpace ℝ (Fin 4)} {R D : ℝ}
    (hR : 0 ≤ R) (hD : 0 < D)
    (hBper : ∀ i ∈ I, ∀ h ∈ H, ∀ p ∈ B h, ∀ t : Fin 4 → ℤ, (∀ k, (t k : ZMod (N i)) = 0) →
      (M / L ^ i) • WithLp.toLp 2 (fun k => (t k : ℝ)) + p ∈ B h)
    (hSper : ∀ i ∈ I, ∀ p ∈ S, ∀ t : Fin 4 → ℤ, (∀ k, (t k : ZMod (N i)) = 0) →
      (M / L ^ i) • WithLp.toLp 2 (fun k => (t k : ℝ)) + p ∈ S)
    (hB : ∀ i ∈ I, ∀ h ∈ H, ∀ p ∈ B h, ∃ t : Fin 4 → ℤ, (∀ k, (t k : ZMod (N i)) = 0) ∧
      dist p ((M / L ^ i) • WithLp.toLp 2 (fun k => (t k : ℝ)) + x h) ≤ R)
    (hsep : ∀ h ∈ H, ∀ p ∈ B h, ∀ q ∈ S, D ≤ dist p q)
    (hface : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∃ m : Fin 4 → ℤ, (fun k => (m k : ZMod (N i))) ∈ X ∧
      ∃ w ∈ unitCube m, ∃ q ∈ S, dist ((M / L ^ i) • w) q ≤ 2 * (M / L ^ i) + ε)
    (hloc : ∀ i ∈ I, ∀ X ∈ 𝒴 i, (∀ h ∈ H, ∀ m : Fin 4 → ℤ, (fun k => (m k : ZMod (N i))) ∈ X →
        ∀ w ∈ unitCube m, ∀ p ∈ B h, 2 * (M / L ^ i) + ε < dist ((M / L ^ i) • w) p) →
      e i X = 0) :
    ∑ i ∈ I, ∑ X ∈ 𝒴 i, ‖e i X‖ ≤
      H.card * (C * (Real.exp (5 ^ 4 * (2 * Real.log 8 + 1)) / (64 * (Real.exp 1 - 1)))) *
        ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) := by
  classical
  have hL0 : 0 < L := by linarith
  set s : ℕ → ℝ := fun i => M / L ^ i with hs
  set ρ : ℕ → ℝ := fun i => 2 * (M / L ^ i) + ε with hρ
  set K₀ : ℝ := Real.exp (5 ^ 4 * (2 * Real.log 8 + 1)) / (64 * (Real.exp 1 - 1)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀, ← domainCount_four]; exact domainCount_nonneg (by norm_num)
  set near : ∀ i, η → Finset (Fin 4 → ZMod (N i)) → Prop := fun i h X =>
    ∃ m : Fin 4 → ℤ, (fun k => (m k : ZMod (N i))) ∈ X ∧
      ∃ w ∈ unitCube m, ∃ p ∈ B h, dist ((M / L ^ i) • w) p ≤ 2 * (M / L ^ i) + ε with hnear
  set term : ℕ → ℝ := fun i => (2 * (R + ρ i) / s i + 2) ^ 4 *
    Real.exp (-(κ / 4) * max 0 ((D - 2 * ρ i) / s i - 2 * √((4 : ℕ) : ℝ))) with hterm
  -- at one scale: assign each nonzero term to a support it comes near
  have hscale : ∀ i ∈ I, ∑ X ∈ 𝒴 i, ‖e i X‖ ≤ H.card * (C * K₀ * term i) := by
    intro i hi
    have hX : ∀ X ∈ 𝒴 i, ‖e i X‖ ≤ ∑ h ∈ H, if near i h X then
        C * Real.exp (-((1 - δ) * κ) * (torusTreeLength (N i) X).toReal) else 0 := by
      intro X hXm
      by_cases hn : ∃ h ∈ H, near i h X
      · obtain ⟨h, hH, hh⟩ := hn
        refine (hbd i hi X hXm).trans ?_
        rw [← Finset.sum_erase_add _ _ hH, ite_eq_left hh]
        refine le_add_of_nonneg_left (Finset.sum_nonneg fun h' _ => ?_)
        split_ifs
        · exact mul_nonneg hC (Real.exp_pos _).le
        · exact le_rfl
      · have h0 : e i X = 0 := hloc i hi X hXm fun h hH m hm w hw p hp =>
          lt_of_not_ge fun hle => hn ⟨h, hH, m, hm, w, hw, p, hp, hle⟩
        rw [h0, norm_zero]
        exact Finset.sum_nonneg fun h _ => by
          split_ifs
          · exact mul_nonneg hC (Real.exp_pos _).le
          · exact le_rfl
    refine (Finset.sum_le_sum hX).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (C * K₀ * term i) fun h hH => ?_).trans_eq
      (by rw [nsmul_eq_mul])
    rw [← Finset.sum_filter]
    have hsum := sum_exp_neg_mul_torusTreeLength_le_of_separated_smul (d := 4) (by norm_num)
      (𝒴 := (𝒴 i).filter (near i h)) (fun X hX => h𝒴 i hi X (Finset.mem_filter.1 hX).1)
      (A := B h) (B := S) (x := x h) (s := s i) (r := R) (ρ := ρ i) (D := D)
      (κ₁ := (3 / 4 - δ) * κ) (κ₂ := κ / 4) (by positivity) hR (by positivity)
      (by norm_num; norm_num at hκδ; linarith) (by positivity) (hBper i hi h hH) (hSper i hi)
      (hB i hi h hH) (hsep h hH) (fun X hX => (Finset.mem_filter.1 hX).2)
      (fun X hX => hface i hi X (Finset.mem_filter.1 hX).1)
    rw [domainCount_four] at hsum
    rw [← Finset.mul_sum]
    calc C * ∑ X ∈ (𝒴 i).filter (near i h),
          Real.exp (-((1 - δ) * κ) * (torusTreeLength (N i) X).toReal)
        = C * ∑ X ∈ (𝒴 i).filter (near i h),
          Real.exp (-((3 / 4 - δ) * κ + κ / 4) * (torusTreeLength (N i) X).toReal) := by
          congr 1
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [show -((3 / 4 - δ) * κ + κ / 4) = -((1 - δ) * κ) by ring]
      _ ≤ C * (term i * K₀) := mul_le_mul_of_nonneg_left hsum hC
      _ = C * K₀ * term i := by ring
  calc ∑ i ∈ I, ∑ X ∈ 𝒴 i, ‖e i X‖ ≤ ∑ i ∈ I, H.card * (C * K₀ * term i) :=
        Finset.sum_le_sum hscale
    _ = H.card * (C * K₀) * ∑ i ∈ I, term i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ H.card * (C * K₀) * ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) :=
        mul_le_mul_of_nonneg_left (sum_cubeCount_mul_exp_neg_le_tsum hL hM hε hε₁ hεs hR hD hκ)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC hK₀0))

/-- **The face sum for the domains whose hull lies in no cell** ([Y] Lemma 3.13 (i) and (iii)):
`EuclideanSpace.sum_norm_le_card_mul_tsum_cubeCount_torus` with `S` the hyperplanes of the cells
of side `a` (`2Nc` cells per period, `(M / Lⁱ) Nᵢ = 2 Nc a`) and the domains `X` of `𝒴 i` those
whose hull `X⁺` lies in no open cell; their cube within `2 M / Lⁱ` of a hyperplane is
`EuclideanSpace.exists_dist_le_of_forall_not_subset`. -/
theorem sum_norm_le_card_mul_tsum_cubeCount_torus_of_gridCells {F : Type*}
    [NormedAddCommGroup F] {I : Finset ℕ} {L M ε : ℝ} (hL : 2 ≤ L) (hM : 0 < M) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (hεs : ∀ i ∈ I, ε ≤ M / L ^ i) {N : ℕ → ℕ} [∀ i, NeZero (N i)]
    {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (N i)))}
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin 4 => Pi.single k (1 : ZMod (N i)))).induce
        (X : Set (Fin 4 → ZMod (N i)))).Connected)
    {e : ∀ i, Finset (Fin 4 → ZMod (N i)) → F} {C κ δ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hκδ : 5 ^ 4 * (2 * Real.log 8 + 1) ≤ (3 / 4 - δ) * κ)
    (hbd : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ‖e i X‖ ≤ C * Real.exp (-((1 - δ) * κ) * (torusTreeLength (N i) X).toReal))
    {η : Type*} {H : Finset η} {B : η → Set (EuclideanSpace ℝ (Fin 4))}
    {a : ℝ} (ha : 0 < a) {Nc : ℕ} (hper : ∀ i ∈ I, M / L ^ i * N i = 2 * Nc * a)
    {x : η → EuclideanSpace ℝ (Fin 4)} {R D : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hBper : ∀ i ∈ I, ∀ h ∈ H, ∀ p ∈ B h, ∀ t : Fin 4 → ℤ, (∀ k, (t k : ZMod (N i)) = 0) →
      (M / L ^ i) • WithLp.toLp 2 (fun k => (t k : ℝ)) + p ∈ B h)
    (hB : ∀ i ∈ I, ∀ h ∈ H, ∀ p ∈ B h, ∃ t : Fin 4 → ℤ, (∀ k, (t k : ZMod (N i)) = 0) ∧
      dist p ((M / L ^ i) • WithLp.toLp 2 (fun k => (t k : ℝ)) + x h) ≤ R)
    (hsep : ∀ h ∈ H, ∀ p ∈ B h, ∀ q ∈ gridPlanes a, D ≤ dist p q)
    (hface : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ c : Fin 4 → ZMod (2 * Nc),
      ¬ cubeHull (M / L ^ i) X ⊆ gridOpenCell a c)
    (hloc : ∀ i ∈ I, ∀ X ∈ 𝒴 i, (∀ h ∈ H, ∀ m : Fin 4 → ℤ, (fun k => (m k : ZMod (N i))) ∈ X →
        ∀ w ∈ unitCube m, ∀ p ∈ B h, 2 * (M / L ^ i) + ε < dist ((M / L ^ i) • w) p) →
      e i X = 0) :
    ∑ i ∈ I, ∑ X ∈ 𝒴 i, ‖e i X‖ ≤
      H.card * (C * (Real.exp (5 ^ 4 * (2 * Real.log 8 + 1)) / (64 * (Real.exp 1 - 1)))) *
        ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) := by
  have hL0 : 0 < L := by linarith
  have hs : ∀ i, 0 < M / L ^ i := fun i ↦ div_pos hM (pow_pos hL0 i)
  have hsqrt : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine sum_norm_le_card_mul_tsum_cubeCount_torus hL hM hε hε₁ hεs h𝒴 hC hκ hκδ hbd hR hD hBper
    (fun i hi p hp t ht ↦ ?_) hB hsep (fun i hi X hX ↦ ?_) hloc
  · -- the hyperplanes are periodic
    obtain ⟨μ, k, hk⟩ := hp
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t μ) (N i)).1 (ht μ)
    refine ⟨μ, k + 2 * Nc * q, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hk, hq]
    push_cast
    have := hper i hi
    linear_combination (q : ℝ) * this
  · obtain ⟨m, hm, w, hw, q, hq, hdist⟩ :=
      exists_dist_le_of_forall_not_subset (hs i) ha (hper i hi) (h𝒴 i hi X hX) (hface i hi X hX)
    refine ⟨m, hm, w, hw, q, hq, hdist.trans ?_⟩
    rw [hsqrt]
    linarith

end EuclideanSpace

end
