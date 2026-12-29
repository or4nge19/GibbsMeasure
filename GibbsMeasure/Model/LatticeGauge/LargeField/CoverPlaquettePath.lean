/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryPath
public import GibbsMeasure.Model.LatticeGauge.PlaquettePath
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimum

/-!
# Small paths through a tower of double-contour averages

The path radii grow by a fixed factor per level. This suffices to detect
an obstruction at each prescribed depth, by taking the colour size large
after choosing the depth.
-/

@[expose] public section

open Matrix Matrix.specialUnitaryGroup NormedSpace
open scoped Matrix.Norms.L2Operator Real

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]
local notation "SU" => specialUnitaryGroup n ℂ
local notation "𝔸" => Matrix n n ℂ
local notation "C" => (4 * (π * (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) + (L : ℝ) ^ 2)

/-- Right translation preserves the radius of the exponential path. -/
theorem joinedIn_expTracelessPart_mul (Y : selfAdjoint 𝔸) (p : SU) {r : ℝ}
    (hb : ‖tracelessPart n Y‖ ≤ r) :
    JoinedIn {g : SU | ‖(toUnitary g : 𝔸) - toUnitary p‖ ≤ r} (expTracelessPart Y * p) p := by
  have : IsTopologicalGroup SU := by as_aux_lemma => infer_instance
  have he := (joinedIn_expTracelessPart Y).mul (JoinedIn.refl (Set.mem_singleton p))
  rw [one_mul] at he
  refine he.mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hy' : y = p := hy
  subst y
  change ‖(toUnitary (x * p) : 𝔸) - toUnitary p‖ ≤ r
  rw [map_mul, Submonoid.coe_mul, ← sub_one_mul, CStarRing.norm_mul_coe_unitary,
    coe_toUnitary]
  exact le_trans hx hb

/-- At the identity the representation ball is the usual matrix ball. -/
theorem joinedIn_one_toUnitary_iff {g : SU} {r : ℝ} :
    JoinedIn {x : SU | ‖(toUnitary x : 𝔸) - toUnitary (1 : SU)‖ ≤ r} g 1 ↔
      JoinedIn {x : SU | ‖(x : 𝔸) - 1‖ ≤ r} g 1 := by
  simp only [coe_toUnitary, OneMemClass.coe_one]

omit [NeZero N] in
/-- The averaged link joins the straight transport with a radius controlled
by just the fine plaquette bound. -/
theorem joinedIn_torusSpecialUnitaryBlockAverageMap
    {U : LatticeLink (ι → ZMod (L * N)) ι → SU} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : SU) : 𝔸) - 1‖ ≤ δ)
    (c : LatticeLink (ι → ZMod N) ι) :
    let p := pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true))
    JoinedIn (Set.ofPred fun g : SU ↦ ‖(toUnitary g : 𝔸) - toUnitary p‖ ≤
      π * (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)
      (torusSpecialUnitaryBlockAverageMap L N U c) p := by
  intro p
  let Y := torusSpecialUnitaryBlockGenerator L N U c
  have hp (q) : ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ toUnitary (U l))
      q : unitary 𝔸) : 𝔸) - 1‖ ≤ δ := by
    rw [LargeField.coe_plaquetteHolonomy_toUnitary]
    exact h q
  let a := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  have hg : ‖(Y : 𝔸)‖ ≤ π / 2 * (a * δ) := by
    unfold Y
    rw [coe_torusSpecialUnitaryBlockGenerator]
    exact norm_blockAverageGenerator_le hδ hp (NeZero.pos L) (torusBlockCenter L N c.site) c.dir
  have hb : ‖tracelessPart n Y‖ ≤ π * a * δ := by
    refine (norm_tracelessPart_le_two_mul Y).trans ?_
    exact (mul_le_mul_of_nonneg_left hg zero_le_two).trans_eq (by ring)
  exact joinedIn_expTracelessPart_mul Y p hb

/-- The path radius after one averaging step is bounded independently of
the colour size. The correction at a link uses a traceless exponential. -/
theorem joinedIn_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap
    {U : LatticeLink (ι → ZMod (L * N)) ι → SU} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p, JoinedIn {g : SU | ‖(g : 𝔸) - 1‖ ≤ δ}
      (plaquetteHolonomy (Pi.single · 1) U p) 1) (q : LatticePlaquette (ι → ZMod N) ι) :
    JoinedIn {g : SU | ‖(g : 𝔸) - 1‖ ≤ C * δ}
      (plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N U) q) 1 := by
  let a := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  have hp (p) : ‖((plaquetteHolonomy (Pi.single · 1) U p : SU) : 𝔸) - 1‖ ≤ δ :=
    (h p).mem.1
  rw [← joinedIn_one_toUnitary_iff,
    show C * δ = 4 * (π * a * δ) + (L : ℝ) ^ 2 * δ by unfold a; ring]
  have : IsTopologicalGroup SU := by as_aux_lemma => infer_instance
  have H := joinedIn_plaquetteHolonomy_of_joinedIn_pathHolonomy (G := SU) (A := 𝔸)
    (ρ := toUnitary) (U := U) (V := torusSpecialUnitaryBlockAverageMap L N U)
    (r := π * a * δ) (δ := δ)
  refine H ?_ ?_ q
  · intro p
    exact joinedIn_one_toUnitary_iff.mpr (h p)
  · intro c
    exact joinedIn_torusSpecialUnitaryBlockAverageMap hδ hp c

namespace LargeField

/-- A fine curvature below the SU logarithm threshold cannot produce a coarse
plaquette of nonzero logarithmic trace while the propagated paths stay in the
logarithm ball. No bound on the number of plaquettes occurs. -/
theorem trace_seriesLog_plaquetteHolonomy_finestAverage_eq_zero [Nonempty n]
    {K : ℕ} {U : LevelField ι n L N K} {δ : ℝ} (hδ : 0 ≤ δ)
    (hn : δ < 2 / Fintype.card n)
    (h : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : SU) : 𝔸) - 1‖ ≤ δ)
    {i : ℕ} (hi : i ≤ K) (hs : C ^ (K - i) * δ < 1)
    (q : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) :
    (seriesLog ℂ ((plaquetteHolonomy (Pi.single · 1) (finestAverage L N i U) q : SU) :
      𝔸)).trace = 0 := by
  have H (j : ℕ) (hj : j ≤ K) :
      ∀ p, JoinedIn {g : SU | ‖(g : 𝔸) - 1‖ ≤ C ^ (K - j) * δ}
        (plaquetteHolonomy (Pi.single · 1) (finestAverage L N j U) p) 1 := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [finestAverage_self, Nat.sub_self, pow_zero, one_mul]
      intro p
      let g := plaquetteHolonomy (Pi.single · 1) U p
      have ht := trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt (u := toUnitary g)
        g.2 ((h p).trans_lt hn)
      exact (joinedIn_one_of_trace_argSelfAdjoint_eq_zero ht).mono
        fun _ hx ↦ le_trans hx (h p)
    | of_succ j hj ih =>
      rw [finestAverage_succ hj U, show K - j = K - (j + 1) + 1 by omega, pow_succ',
        mul_assoc]
      exact joinedIn_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap (by positivity) ih
  have he := trace_seriesLog_eq_of_joinedIn ((H i hi q).mono fun _ hx ↦ lt_of_le_of_lt hx hs)
  simpa only [OneMemClass.coe_one, seriesLog_one, trace_zero] using he

end LargeField
end LatticeGauge
