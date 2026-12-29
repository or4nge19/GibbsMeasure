/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTerminalInputDecay
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionCoarseKernelRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseSeamInsertion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegLocality

/-!
# The row chain of the first coarse derivative at the marked connections of the stop

QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-coarse-first, first line
(l.17471–17474), for the coarse kernel `K(t) = D_*(𝒜 + 𝒞(t)) - D_*(𝒜)` of
eq:interacting-tree-interaction (l.18499–18506) at the stop's chamber data, along a mark `t_c` of
the marked field `𝒞(t) = ∑_c t_c ĉ_c` (l.17155–17158), on the barred rows of the coarse quadratic
term: the premises `hK` and `hrow₁` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at the coarse kernel of the stop,
with the inputs `|S_*|, |H_*| ≤ C E` of
`exists_terminalInput_expWeight_sum_mark_of_mem_polydisc` (`C = 3𝒮`, `E = e^{-(γ^F/2) d}`) and
the local insertion along the mark on the set `P_c` of the unit blocks of the ends of the links
of the support of `ĉ_c` (l.17347–17349).

* `AbelianGauge.insertion_bounds_of_mem_polydisc`: the size of `𝒞(t)` and the smallness
  `L^k |q| |𝒞(t)|_∞ ≤ 1/4`, `146 L^k |q| |𝒞(t)|_∞ 𝒮 ≤ 1/2` on `𝔻(t_x^+)` (l.18190).
* `AbelianGauge.bondChargeC_ne_zero_mem_of_support`: the photon charges of a direction vanish
  unless both blocks of the bond lie in `P_c`.
* `AbelianGauge.norm_nestedPhaseMap_le_of_support`: the phase direction is at most
  `(3/2) L^k |ĉ_c|_∞` and vanishes off the blocks of `P_c` (the locality of the nested contour
  sums).
* `AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_and_sum_norm_le_of_decay`: the
  derivative of the barred rows of the physical coarse operator along a chamber curve and its row
  chain, a REDUCTION on `|S_*|, |H_*| ≤ C E` at the point.
* `AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base`: the
  same at the stop's marked connections at a real base, a REDUCTION on the base bound.
* `AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le`: the same at the
  seam with the inputs discharged.
* `AbelianGauge.barredRows_rowSupport_and_card_fiber_le_four`: the rows of the barred kernel lie
  on the barred generators, four at a site.
* `AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_witness`: the hypotheses
  together at a nonzero probe field.

## References

* QED3.tex 31a47c5: l.17155–17158, l.17347–17349, l.17409–17413, l.17466–17478, l.17592–17598,
  l.17686–17699, l.17919–17935, l.18190, l.18499–18506.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

universe u

namespace AbelianGauge

/-- **The size of the marked field and the insertion smallness on the polydisc** (QED3.tex
31a47c5 l.17919–17935 with the stop clause l.17251–17255 and the printed condition l.18190): under
the stop clause `L^k |𝒞(t)|_∞ ≤ C_β |t|_∞ / e` and `2 g_1 C_K' e_*^{2ε} ≤ 1/2`, for `t` in
`𝔻(t_x^+)`: `|𝒞(t)|_∞ ≤ M_t = |t|_∞ C_β / (e L^k)`, `L^k |q| M_t ≤ 1/4` and
`146 L^k |q| M_t 𝒮 ≤ 1/2`. -/
theorem insertion_bounds_of_mem_polydisc (L k : ℕ) [NeZero L] (hL : 1 < L) {T : ℕ} {σ : Type*}
    [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) {μm q e es h Cβ ε 𝒮 : ℝ}
    (hμm0 : 0 < μm) (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (h𝒮 : 1 ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    {t : σ → ℂ} (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) :
    (∀ l, ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e) / (L : ℝ) ^ k) ∧
      (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) ≤ 1 / 4 ∧
      146 * ((L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) * 𝒮 ≤ 1 / 2 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hr : 0 < es ^ (3 * ε) / (√h * Cβ) :=
    div_pos (Real.rpow_pos_of_pos hes0 _) (mul_pos hs hCβ)
  have htn : ‖t‖ < es ^ (3 * ε) / (√h * Cβ) :=
    (pi_norm_lt_iff hr).2 fun c ↦ mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht c)
  have ht' : ((‖t‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)]
    exact htn
  have hy := abs_mul_norm_mul_div_le_rpow_of_mem_ball hes0 hh hCβ hesh hqe ht'
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)] at hy
  have h32 : es ^ (3 * ε) ≤ es ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)
  have hb0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hg1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm := by
    have h1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ := (one_le_inv₀ hb0).2 (by linarith [inv_pos.2 hL0])
    have h2 : 0 < 4 / μm := div_pos (by norm_num) hμm0
    linarith
  have hy0 : 0 ≤ |q| * ‖t‖ * (Cβ / e) := by positivity
  obtain ⟨h𝔦, hsmall⟩ :=
    le_one_div_four_and_mul_le_of_insertion_condition hg1 h𝒮 hy0 (hy.trans h32) hcond
  have hyM : (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) = |q| * ‖t‖ * (Cβ / e) :=
    calc (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) =
          |q| * ‖t‖ * (Cβ / e) * ((L : ℝ) ^ k / (L : ℝ) ^ k) := by ring
      _ = |q| * ‖t‖ * (Cβ / e) := by rw [div_self hLk.ne', mul_one]
  refine ⟨fun l ↦ ?_, hyM.trans_le h𝔦, by rw [hyM]; exact hsmall⟩
  rw [le_div_iff₀ hLk, mul_comm _ ((L : ℝ) ^ k)]
  have h1 := hĉ t l
  rw [Nat.cast_pow] at h1
  exact h1

/-- **The photon charges of a direction live on the blocks of its support** (QED3.tex 31a47c5
l.17347–17349, `P_B` contains the unit blocks of the ends of the links of `supp B`): on the torus
`(ℤ/(L^k N'))³` with the unit blocks of side `L^k`, if the blocks of both ends of every link of
the support of a real direction `v` lie in `P`, then the photon charge of `c = i q v` at the bond
of a chamber site `x` vanishes unless the blocks of `x` and of its photon neighbour lie in `P`. -/
theorem bondChargeC_ne_zero_mem_of_support (L k N' : ℕ) (q : ℝ)
    (v : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {P : Finset (Fin 3 → ZMod N')}
    (hP : ∀ l, v l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P)
    (x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3))
    (hx : bondChargeC (ZMod.torusCast (L ^ k * N'))
      (fun b ↦ Complex.I * q * (v (LatticeLink.equivCubicalCell.symm b) : ℂ)) x (Fin.last 3) ≠ 0) :
    torusBlockIndex (L ^ k) N' (siteCast rfl x.1) ∈ P ∧
      torusBlockIndex (L ^ k) N'
        (siteCast rfl (chamberNeighbor (ZMod.torusCast (L ^ k * N')) x (Fin.last 3)).1) ∈ P := by
  rw [chamberNeighbor_last_fst, ZMod.torusCast_single]
  rw [bondChargeC] at hx
  split_ifs at hx with h1 h2
  · rw [LatticeLink.equivCubicalCell_symm_linkEquiv] at hx
    have hv : v ⟨x.1, x.2.right 0⟩ ≠ 0 := fun h0 ↦ hx (by rw [h0, Complex.ofReal_zero, mul_zero])
    rw [h2, Units.val_one, one_smul]
    exact hP _ hv
  · rw [LatticeLink.equivCubicalCell_symm_linkEquiv] at hx
    have hv : v ⟨x.1 - ZMod.torusCast (L ^ k * N') (Pi.single (x.2.right 0) 1), x.2.right 0⟩ ≠
        0 := fun h0 ↦ hx (by rw [h0, Complex.ofReal_zero, mul_zero, neg_zero])
    rw [ZMod.torusCast_single] at hv
    have h := hP _ hv
    simp only [sub_add_cancel] at h
    rw [(Int.units_eq_one_or _).resolve_left h2, Units.val_neg, Units.val_one, neg_smul,
      one_smul, ← sub_eq_add_neg]
    exact ⟨h.2, h.1⟩
  · exact absurd rfl h1

/-- **The phase direction of a direction is local** (QED3.tex 31a47c5 l.17337 and l.17347–17349,
"the averaging phase of a unit site uses only bonds inside its block"; the locality of the nested
contour sums, `norm_complexExtend_nestedContourSumₗ_le_of_block`): for odd `L`, a real direction
`v` with `|v| ≤ M_v` whose support has the blocks of its base sites in `P`, the nested phase
`τ_k v` at a chamber site `x` has `‖τ_k v (x)‖ ≤ (3/2) L^k M_v` if the block of `x` lies in `P`
and vanishes otherwise. -/
theorem norm_nestedPhaseMap_le_of_support {L : ℕ} [NeZero L] (hLo : Odd L) (k N' : ℕ)
    [NeZero N'] (v : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {Mv : ℝ}
    (hv : ∀ l, |v l| ≤ Mv) {P : Finset (Fin 3 → ZMod N')}
    (hP : ∀ l, v l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P)
    (x : Fin 3 → ZMod (L ^ k * N')) :
    ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (v (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1)‖ ≤
      3 / 2 * ((L : ℝ) ^ k * Mv) *
        (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ P then 1 else 0) := by
  have hv' : ∀ l, ‖((v l : ℝ) : ℂ)‖ ≤ Mv := fun l ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hv l
  have hM0 : 0 ≤ Mv := (abs_nonneg _).trans (hv ⟨0, 0⟩)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  by_cases hx : torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ P
  · rw [ite_eq_left hx, mul_one, nestedPhaseMap_apply]
    refine (norm_complexExtend_nestedContourSumₗ_le_of_block (ZMod.torusCast (L ^ k * N'))
      hLo k (ZMod.torusLift x)
      (A := latticeLinkField fun b ↦ (v (LatticeLink.equivCubicalCell.symm b) : ℂ)) hM0
      fun z ν _ ↦ hv' _).trans ?_
    rw [Fintype.card_fin]
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1
    push_cast
    nlinarith
  · rw [ite_eq_right hx, mul_zero, nestedPhaseMap_apply]
    refine (norm_complexExtend_nestedContourSumₗ_le_of_block (ZMod.torusCast (L ^ k * N'))
      hLo k (ZMod.torusLift x)
      (A := latticeLinkField fun b ↦ (v (LatticeLink.equivCubicalCell.symm b) : ℂ)) le_rfl
      fun z ν hz ↦ ?_).trans (le_of_eq (by ring))
    have h0 : v ⟨ZMod.torusCast (L ^ k * N') z, ν⟩ = 0 := by
      by_contra hne
      have h1 : torusBlockIndex (L ^ k) N' (siteCast rfl (ZMod.torusCast (L ^ k * N') z)) ∈ P :=
        hP _ hne
      have h2 := torusBlockIndex_siteCast_torusCast_of_blockIndex_eq (N := N') rfl hz
      rw [h2] at h1
      exact hx h1
    change ‖((v (LatticeLink.equivCubicalCell.symm
      (CubicalCell.linkEquiv (ZMod.torusCast (L ^ k * N') z, ν))) : ℝ) : ℂ)‖ ≤ 0
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv, h0, Complex.ofReal_zero, norm_zero]

/-- **The row chain of the first coarse derivative along a chamber curve: a REDUCTION on the decay
of the propagator and of the field map at the point** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-coarse-first, first line, l.17471–17474, proof
l.17592–17598, at `E = e^{-γ d}`; the local insertion l.17466). PREMISES, named first: at the point
`u = t` of the curve `u ↦ (z e^{u c}, ψ e^{u d})` the physical blocked operator `F` is invertible
and `|F⁻¹|, |H| ≤ C E` (eq:interacting-terminal-input l.17409–17413 at that point, `H =
meanFieldC`). At chamber data with balanced weights, mesh `η > 0`, `0 ≤ b ≤ 1`, a distance `d` on
the blocks with `d(y, y) = 0`, the triangle inequality, at most six neighbours, `d ≤ 1` across a
neighbour, `0 ≤ γ ≤ 1`, `C ≥ 1`, and the local data of
`blockMajorant_terminalFineMapsDeriv_coarseCurve_le` on a set `P` of blocks (the photon charges of
`c` and the phase direction `d` live on the blocks of `P`, `|c| ≤ η ε`, `|d| ≤ (3/2) ε`): the
barred rows of `D_k(u) - D₀`, `D_k = coarseOperatorC`, have at `t` the derivative `K̂₁` (the barred
rows of a matrix `K₁`), and a row of `K̂₁` summed over a coarse block `y'` is at most
`226 C² ε ∑_{z ∈ P} E(y, z) E(z, y')`, `y` the block of the row. -/
theorem exists_hasDerivAt_barredRows_coarseOperatorC_and_sum_norm_le_of_decay {n : ℕ}
    {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s]
    [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
    {η b : ℝ} (μ : ℝ) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) {dY : B → B → ℝ} (hd0 : ∀ y, dY y y = 0)
    (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B} {ε θ h 𝔦 γF CF : ℝ} (hε : 0 ≤ ε)
    (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β x.1 ∈ P ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η * ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ} (d : X → ℂ) (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if β x ∈ P then 1 else 0)) (t : ℂ)
    (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ x, ‖((ψ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ x, ‖((((ψ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hγ : 0 ≤ γF) (hγ1 : γF ≤ 1) (hC : 1 ≤ CF)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l))
      (ψ * U t)).det)
    (hS : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t))⁻¹ y y' ≤
        CF * Real.exp (-(γF * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      Prod.fst (meanFieldC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t))
        y y' ≤ CF * Real.exp (-(γF * dY y y')))
    (D₀ : Matrix (B × s) (B × s) ℂ) :
    ∃ K₁ : Matrix (B × s) (B × s) ℂ,
      (∀ j j' : (B × s) ×ₗ Fin 2, HasDerivAt (fun u ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        (coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (u * c l)) (ψ * U u) - D₀)
          (ofLex j).1 (ofLex j').1 else 0)
        (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0) t) ∧
      ∀ (j : (B × s) ×ₗ Fin 2) (y' : B),
        ∑ j' ∈ univ.filter (fun j' : (B × s) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
          ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
        226 * CF ^ 2 * ε * ∑ z' ∈ P,
          Real.exp (-(γF * dY (ofLex j).1.1 z')) * Real.exp (-(γF * dY z' y')) := by
  have hupd : ∀ u : ℂ, Function.update (fun _ : Unit ↦ t) () u () = u := fun u ↦
    Function.update_self _ _ _
  have h32 := ChamberDirac.exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ v : X × SignedPerm (Fin (n + 1)), ‖((ψ * U t) v.1 : ℂ)‖ ≤ 3 / 2 :=
    fun v ↦ (hψ v.1).trans h32
  have hψ32' : ∀ v : X × SignedPerm (Fin (n + 1)), ‖((((ψ * U t) v.1)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 :=
    fun v ↦ (hψ' v.1).trans h32
  have hdP : ∀ v : X × SignedPerm (Fin (n + 1)),
      ‖d v.1‖ ≤ 3 / 2 * ε * (if β v.1 ∈ P then 1 else 0) := fun v ↦ hd v.1
  have e := blockedOperatorC_eq_terminalFineMaps p γ w ρ β η b μ hw hη.ne'
    (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t)
  have hFt : IsUnit (terminalFineMaps (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ
      (ρ / 2 * ∑ i, w i + η * μ) (fun l ↦ z l * Complex.exp (t * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U t) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U t) v.1)) b).det := by
    rw [e] at hF
    exact hF
  have hFB := blockMajorant_terminalFineMapsDeriv_coarseCurve_le p γ w ρ β hη hb0 hb1 hnbr hε hθ
    hh hθh h𝔦 hcP hcε hhop hz (ψ * U t) hψ hψ' d hd
  have hQt : ∀ y z', blockMajorant Prod.fst (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U t) v.1)) y z' ≤ 3 / 2 * (if y = z' then 1 else 0) := fun y z' ↦
    blockMajorant_blockAverageUnits_le (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ * U t) v.1) (by norm_num) hψ32 y z'
  have hQ₁ : ∀ y z', blockMajorant Prod.fst (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U t) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) y z' ≤
      9 / 4 * ε * (if y = z' ∧ y ∈ P then 1 else 0) := fun y z' ↦ by
    have h' := blockMajorant_blockAverageUnits_mul_diagonal_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U t) v.1) (fun v ↦ d v.1)
      (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hdP y z' (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if y = z' ∧ y ∈ P then 1 else 0) := h'
      _ = _ := by ring
  have hQ'₁ : ∀ z' y, blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      Prod.fst (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U t) v.1))) z' y ≤
      9 / 4 * ε * (if z' = y ∧ y ∈ P then 1 else 0) := fun z' y ↦ by
    rw [blockMajorant_neg]
    have h' := blockMajorant_diagonal_mul_blockLiftUnits_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U t) v.1) (fun v ↦ d v.1)
      (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hdP z' y (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if z' = y ∧ z' ∈ P then 1 else 0) := h'
      _ = _ := by
          by_cases hzy : z' = y
          · subst hzy
            ring
          · simp [hzy]
  have hR : HasDerivAt (fun u ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
      (fun l ↦ z l * Complex.exp (Function.update (fun _ : Unit ↦ t) () u () * c l)))
      (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (t * c l)) c) t := by
    simp only [hupd]
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_chamberDiracC_mul_exp p γ w ρ _ z c t).const_smul ((η : ℂ)⁻¹)
  have hA : HasDerivAt (fun u ↦ blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ * U (Function.update (fun _ : Unit ↦ t) () u ())) v.1))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U t) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) t := by
    simp only [hupd]
    exact hasDerivAt_blockAverageUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ d v.1)
      (u := fun r v ↦ U r v.1) (fun r v ↦ hU r v.1) t
  have hA' : HasDerivAt (fun u ↦ blockLiftUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ * U (Function.update (fun _ : Unit ↦ t) () u ())) v.1))
      (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U t) v.1))) t := by
    simp only [hupd]
    exact hasDerivAt_blockLiftUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ d v.1)
      (u := fun r v ↦ U r v.1) (fun r v ↦ hU r v.1) t
  have hS' : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (terminalPropagatorMaps (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ
        (ρ / 2 * ∑ i, w i + η * μ) (fun l ↦ z l * Complex.exp (t * c l)))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U t) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U t) v.1)) b) y y' ≤ CF * Real.exp (-(γF * dY y y')) := fun y y' ↦ by
    have h1 := hS y y'
    rw [e] at h1
    exact h1
  have hH' : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      Prod.fst (terminalFieldMaps (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ
        (ρ / 2 * ∑ i, w i + η * μ) (fun l ↦ z l * Complex.exp (t * c l)))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U t) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U t) v.1)) b) y y' ≤ CF * Real.exp (-(γF * dY y y')) := fun y y' ↦ by
    rw [smul_chamberDiracC_eq_add p γ w ρ hw hη.ne' μ]
    exact hH y y'
  have hfun : ∀ u : ℂ, coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (u * c l))
      (ψ * U u) = terminalCoarseMaps (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ
        (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (Function.update (fun _ : Unit ↦ t) () u () * c l)))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U (Function.update (fun _ : Unit ↦ t) () u ())) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U (Function.update (fun _ : Unit ↦ t) () u ())) v.1)) b := fun u ↦ by
    rw [hupd]
    exact coarseOperatorC_eq_terminalCoarseMaps p γ w ρ β η b μ hw hη.ne' _ _
  refine ⟨terminalCoarseMapsDeriv b (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ
      (ρ / 2 * ∑ i, w i + η * μ) (fun l ↦ z l * Complex.exp (t * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U t) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U t) v.1))
      (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (t * c l)) c)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U t) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
      (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U t) v.1))), fun j j' ↦ ?_, fun j y' ↦ ?_⟩
  · have hd' := hasDerivAt_barredRows_terminalCoarseMaps_sub_apply
      (fun t' : Unit → ℂ ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (t' () * c l)))
      (fun t' : Unit → ℂ ↦ blockAverageUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U (t' ())) v.1))
      (fun t' : Unit → ℂ ↦ blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U (t' ())) v.1))
      _ _ _ D₀ (t := fun _ ↦ t) () hR hA hA' hFt j j'
    refine hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [hfun u]
  · exact sum_norm_barredRows_terminalCoarseMapsDeriv_le
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) Prod.fst
      (fun t' : Unit → ℂ ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (t' () * c l)))
      (fun t' : Unit → ℂ ↦ blockAverageUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U (t' ())) v.1))
      (fun t' : Unit → ℂ ↦ blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U (t' ())) v.1))
      _ _ _ dY (t := fun _ ↦ t) () hR hA hA' hFt hd0 hdYtri hγ hγ1 hnbr6 hnbrd hε hC hb0 hb1
      hS' hH' hFB hQt hQ₁ hQ'₁ j y'

/-- **The coarse kernel of the stop along a mark at a real base: its derivative and the row
chain of eq:interacting-coarse-first, a REDUCTION on the base** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-coarse-first first line, l.17471–17474, proof
l.17592–17598, at `K(t) = D_*(A₀ + 𝒞(t)) - D₀` with a real base `A₀` of `𝒲`, l.17416–17422,
eq:interacting-tree-interaction l.18499–18506, along the mark `t_c` of `𝒞(t) = ∑_c t_c ĉ_c`,
l.17155–17158, at every `t` of `𝔻(t_x^+)`, l.17919–17935; `P_c` as in l.17347–17349). PREMISE,
named first: `‖F_k(A₀)⁻¹‖_a ≤ 𝒮` in the weight `e^{a d}` of the periodic sup distance `d` of the
unit blocks, `0 ≤ a ≤ 1`, `𝒮 ≥ 1` (eq:interacting-terminal-input l.17409–17413 at the base, the
premise of `terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base`; at the seam
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`, at the photon base
`exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le`). WEAKER THAN THE PRINT, said first:
the decay `E = e^{-a d}` with the constant `226 (3𝒮)²` in place of `e^{-γ^F d}` with `226 (C^F)²`;
`ε_c = L^k |q| M_c` for `|ĉ_c| ≤ M_c`; the set `P_c` with the print's defining property a
hypothesis on the copy. Under the stop clause and `2 g_1 · 1328 𝒮² e_*^{2ε} ≤ 1/2`, for every `t`
of the polydisc, mark `c`, bound `M_c`, set `P_c` and matrix `D₀`: the barred rows of
`D_*(A₀ + 𝒞(t)) - D₀` along `t_c` have at `t` the derivative of the barred rows of a matrix `K₁`
(`hK`), and a row of it summed over a coarse block `y'` is at most
`226 (3𝒮)² ε_c ∑_{z ∈ P_c} E(y, z) E(z, y')` (`hrow₁`). Proof: the terminal input at the base
(`terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base`) and the row chain along the curve
(`exists_hasDerivAt_barredRows_coarseOperatorC_and_sum_norm_le_of_decay`). -/
theorem exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (A₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hA₀ : ∀ l, (A₀ l).im = 0) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {e es h Cβ ε a 𝒮 : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q A₀)
        (chamberSitePhase L k q A₀))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (t : σ → ℂ)
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)))
    (c : σ) (Mc : ℝ) (hMc : ∀ l, |ĉ c l| ≤ Mc) (P : Finset (Fin 3 → ZMod N'))
    (hP : ∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P)
    (D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ) :
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀))
              (chamberSitePhase L k q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                A₀)) - D₀)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t c)) ∧
        ∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * 𝒮) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(a * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
              Real.exp (-(a * (ZMod.torusSupDist z y' : ℝ))) := by
  obtain ⟨hFt, -, hSt, hHt⟩ :=
    terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base hρ hρ1 L hLo hL k hk N' hμm0 hμm q
      A₀ hA₀ ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 h𝒮 hS hcond t ht
  obtain ⟨hMt, h𝔦t, -⟩ :=
    insertion_bounds_of_mem_polydisc L k hL ĉ hμm0 hes0 hes1 hh hCβ hesh hε hqe hĉ h𝒮 hcond ht
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc ⟨0, 0⟩)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hsum : ∀ w : ℂ, ∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) =
      w • (fun l ↦ (ĉ c l : ℂ)) + ∑ c', Function.update t c 0 c' • (fun l ↦ (ĉ c' l : ℂ)) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c), Function.update_self,
      Function.update_self, zero_smul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun c' hc' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc'),
      Function.update_of_ne (Finset.ne_of_mem_erase hc')]
  obtain ⟨A0, hA0⟩ : ∃ A0 : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      A0 = ∑ c', Function.update t c 0 c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀ := ⟨_, rfl⟩
  have hsplit : ∀ w : ℂ, ∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
      A₀ = w • (fun l ↦ (ĉ c l : ℂ)) + A0 :=
    fun w ↦ by rw [hsum w, hA0, add_assoc]
  have hsplit_t : ∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀ = t c • (fun l ↦ (ĉ c l : ℂ)) + A0 := by
    rw [← hsplit (t c), Function.update_eq_self]
  have him : ∀ l, |q * ((∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀) l).im| ≤
        |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by
    intro l
    have hA0' : (A₀ l).im = 0 := hA₀ l
    rw [Pi.add_apply, Complex.add_im, hA0', add_zero, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hMt l)) (abs_nonneg _)
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hqM : |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) ≤ 1 / 4 :=
    calc |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) ≤
          (L : ℝ) ^ k * (|q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) :=
          le_mul_of_one_le_left (by positivity) hLk1
      _ = (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by ring
      _ ≤ 1 / 4 := h𝔦t
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by positivity
  have hzt : linkPhaseC q (∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀) = fun l ↦ linkPhaseC q A0 l *
        Complex.exp (t c * (Complex.I * q * (ĉ c (LatticeLink.equivCubicalCell.symm l) : ℂ))) := by
    rw [hsplit_t]
    exact linkPhaseC_smul_add q _ A0 (t c)
  have hψt : chamberSitePhase L k q (∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) +
      A₀) = chamberSitePhase L k q A0 * fun x ↦
        Units.mk0 (Complex.exp (t c * (Complex.I * q *
          nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
            (fun b ↦ (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
          (Complex.exp_ne_zero _) := by
    rw [hsplit_t]
    exact chamberSitePhase_smul_add L k q _ A0 (t c)
  have hψb : ∀ x, ‖(chamberSitePhase L k q (∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) / 2) ∧
      ‖(((chamberSitePhase L k q (∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) / 2) := by
    intro x
    have hP' := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k
      ZMod.torusLift hLo h𝔦0
      (fun b ↦ (∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀)
        (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him _).trans (le_of_eq ?_)
        rw [eq_div_iff hLk.ne']
        ring) (x, 1)
    refine ⟨hP'.1.trans_eq ?_, hP'.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  rw [hψt] at hψb
  have hzb : ∀ x, ‖bondPhaseC (ZMod.torusCast (L ^ k * N')) (linkPhaseC q (∑ c', t c' •
      (fun l ↦ (ĉ c' l : ℂ)) + A₀)) x
        (Fin.last 3)‖ ≤ Real.exp (1 / 4) := by
    intro x
    unfold bondPhaseC
    split_ifs
    · exact (norm_exp_I_mul_le_and_inv_le ((him _).trans hqM)).1
    · exact (norm_exp_I_mul_le_and_inv_le ((him _).trans hqM)).2
    · rw [norm_one]
      exact Real.one_le_exp (by norm_num)
  rw [hzt] at hzb
  rw [hzt, hψt] at hFt hSt hHt
  have hcb : ∀ b, ‖Complex.I * q * (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)‖ ≤
      |q| * Mc := fun b ↦ by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact mul_le_mul_of_nonneg_left (hMc _) (abs_nonneg _)
  have hηε : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mc) = |q| * Mc := by
    push_cast
    field_simp
  have hcε : ∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N'))
      (fun b ↦ Complex.I * q * (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mc) := fun x ↦ by
    rw [hηε]
    unfold bondChargeC
    split_ifs with h1 h2
    · exact hcb _
    · rw [norm_neg]
      exact hcb _
    · exact absurd rfl h1
  have hdP : ∀ x : Fin 3 → ZMod (L ^ k * N'), ‖Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1)‖ ≤
      3 / 2 * ((L : ℝ) ^ k * |q| * Mc) *
        (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ P then 1 else 0) := fun x ↦ by
    have hJ := norm_nestedPhaseMap_le_of_support hLo k N' (ĉ c) hMc (fun l hl ↦ (hP l hl).1) x
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc _ ≤ |q| * (3 / 2 * ((L : ℝ) ^ k * Mc) *
          (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ P then 1 else 0)) :=
          mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
      _ = _ := by ring
  have hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤
        3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hθh : Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 8 := by
    have h43 := exp_one_div_four_le
    nlinarith [mul_nonneg (sub_nonneg.2 h43) (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1))]
  obtain ⟨K₁, hK, hrow⟩ := exists_hasDerivAt_barredRows_coarseOperatorC_and_sum_norm_le_of_decay
    (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) (η := ((L ^ k : ℕ) : ℝ)⁻¹)
    (b := blockPenaltyCoeff L k) μ sum_smul_bondDirection_standard hη (hbm0.le.trans hbm) hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le (dY := fun y y' ↦ (ZMod.torusSupDist y y' : ℝ))
    (fun y ↦ by rw [ZMod.torusSupDist_self, Nat.cast_zero])
    (fun x y z ↦ by exact_mod_cast ZMod.torusSupDist_triangle x y z)
    (fun z z' hzz ↦ by exact_mod_cast torusSupDist_le_one_of_faceNeighbour hzz)
    (z := linkPhaseC q A0)
    (c := fun b ↦ Complex.I * q * (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (P := P)
    (ε := (L : ℝ) ^ k * |q| * Mc) (θ := Real.exp (1 / 4)) (h := 3 * (ρ + 1))
    (𝔦 := (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) (γF := a)
    (CF := 3 * 𝒮) (by positivity) (Real.exp_pos _).le (by positivity) hθh
    h𝔦t (fun x hx ↦ bondChargeC_ne_zero_mem_of_support L k N' q (ĉ c) hP x hx) hcε hhop
    (chamberSitePhase L k q A0)
    (U := fun r x ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
      (Complex.exp_ne_zero _))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))
    (fun _ _ ↦ rfl) hdP (t c) (fun x _ ↦ hzb x) (fun x ↦ (hψb x).1) (fun x ↦ (hψb x).2)
    ha ha1 (by linarith) hFt
    (fun y y' ↦ (hSt y y').trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
    hHt D₀
  refine ⟨K₁, fun j j' ↦ (hK j j').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_), hrow⟩
  simp only [hsplit w, linkPhaseC_smul_add, chamberSitePhase_smul_add]

/-- **The coarse kernel of the stop along a mark: its derivative and the row chain of
eq:interacting-coarse-first, the inputs discharged** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-coarse-first first line, l.17471–17474, proof
l.17592–17598, at `K(t) = D_*(A_χ + 𝒞(t)) - D₀`, eq:interacting-tree-interaction l.18499–18506,
along the mark `t_c` of `𝒞(t) = ∑_c t_c ĉ_c`, l.17155–17158, at every `t` of `𝔻(t_x^+)`,
l.17919–17935; `P_c` as in l.17347–17349). WEAKER THAN THE PRINT, said first: as
`exists_terminalInput_expWeight_sum_mark_of_mem_polydisc` (the base is the seam; existential
`C^F`, `γ^F`), the decay `E = e^{-(γ^F/2) d}` with the constant `226 (3𝒮)²` in place of
`E = e^{-γ^F d}` with `226 (C^F)²`; `ε_c = L^k |q| M_c` for `|ĉ_c| ≤ M_c`; the set `P_c` with the
print's defining property (the blocks of both ends of the links of the support of `ĉ_c`) is a
hypothesis on the copy. For `0 < ρ ≤ 1` there are `C^F ≥ 1`, `0 < γ^F ≤ 1` with
`1 ≤ 𝒮 = C^F (24/γ^F)³` such that, under the hypotheses of that theorem, for every `t` of the
polydisc, mark `c`, bound `M_c`, set `P_c` and matrix `D₀`: the barred rows of
`D_*(A_χ + 𝒞(t)) - D₀` along `t_c` have at `t` the derivative of the barred rows of a matrix `K₁`
(the premise `hK`), and a row of it summed over a coarse block `y'` is at most
`226 (3𝒮)² ε_c ∑_{z ∈ P_c} E(y, z) E(z, y')` (the premise `hrow₁` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `C₁ = 226 (3𝒮)²`,
`γ = γ^F/2`, `Q_c = P_c`). The instance at the seam of
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base`. -/
theorem exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ μm : ℝ), 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ), 0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ (c : σ) (Mc : ℝ), (∀ l, |ĉ c l| ≤ Mc) → ∀ P : Finset (Fin 3 → ZMod N'),
      (∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
        torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P) →
      ∀ D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
              (chamberSitePhase L k q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)) - D₀)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t c)) ∧
        ∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
              Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ))) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hLo hL k hk N' _ _ μ μm hμm0 hμm hμ1 q hq σ _ _
    ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond t ht c Mc hMc P hP D₀ ↦ ?_⟩
  have hS := (hT L hL k hk N' μ (hμm0.trans_le hμm).le hμ1 q hq).2
  exact exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base
    hρ.le hρ1 L hLo hL k hk N' hμm0 hμm q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)
    (fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im]) ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ
    (by linarith) (by linarith) h𝒮 (by simpa only [siteCast_rfl] using hS) hcond t ht c Mc hMc P
    hP D₀

/-- **The rows of the coarse kernel at the stop lie on the barred generators, four at a site**
(QED3.tex 31a47c5 l.18501–18504, the coarse quadratic term `-⟨Ψ̄, K(t) Ψ⟩` has its rows at the
barred generators; l.17303–17304, four spinor components per unit site): for every coarse matrix
`M` of the stop (unit sites `(ℤ/N')³`, components `Fin 2 ⊕ Fin 2`), the kernel `K̂` on the barred
rows (`K̂ j j' = M(k, k')` at `j = (k, 1)`, `j' = (k', 0)`, zero elsewhere) vanishes off the
barred generators `J_r`, and `J_r` has at most four generators at a site: the premises `hJr₁`,
`hJr₂`, `hfib₁`, `hfib₂` of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at
the barred kernels of the first and the mixed derivative. -/
theorem barredRows_rowSupport_and_card_fiber_le_four (N' : ℕ) [NeZero N']
    (M : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ) :
    (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
      (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then M (ofLex j).1 (ofLex j').1 else 0) ≠ 0 →
        j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).2 = 1)) ∧
    ∀ y : Fin 3 → ZMod N', (((univ.filter
      (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).2 = 1)).filter
        fun j ↦ (ofLex j).1.1 = y).card : ℝ) ≤ 4 := by
  refine ⟨fun j j' h ↦ mem_barred_of_barredRows_ne_zero M j j' h, fun y ↦ ?_⟩
  have h1 := card_filter_barred_le
    (Prod.fst : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → Fin 3 → ZMod N') y
  have e : (univ.filter fun k : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) ↦ k.1 = y) =
      ({y} : Finset (Fin 3 → ZMod N')) ×ˢ (univ : Finset (Fin 2 ⊕ Fin 2)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
  have h2 : (univ.filter fun k : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) ↦ k.1 = y).card = 4 := by
    rw [e, card_product, card_singleton, card_univ, Fintype.card_sum, Fintype.card_fin]
  exact_mod_cast h1.trans h2.le

/-- **Witness at a nonzero probe field** for
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le`: at `ρ = 1`, `L = 3`, `k = 1`,
every side `N'`, `μ = μ₋ = 1`, one mark with the copy `ĉ = 1` on every link, `e = h = 1`,
`C_β = 3`, `ε = 1/2`, `q = e_*` of `sum_mark_polydisc_hypotheses_witness`, `M_c = 1`, `P_c` all
the unit blocks and `D₀ = 0`, every hypothesis holds; so at every `t` of a polydisc of positive
radius (the field `𝒞(t) = t ĉ` is nonzero for `t ≠ 0`) the kernel has its derivative along the mark
and the row chain. -/
theorem exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_witness (N' : ℕ) [NeZero N']
    [NeZero (3 ^ 1 * N')] :
    ∃ 𝒮 ≥ (1 : ℝ), ∃ γF > (0 : ℝ), ∃ q : ℝ, q ≠ 0 ∧ ∃ r > (0 : ℝ), ∀ t : Fin 1 → ℂ, ‖t‖ < r →
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x))
              ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
              (linkPhaseC q (∑ c', Function.update t 0 w c' •
                  (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
                chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))
              (chamberSitePhase 3 1 q (∑ c', Function.update t 0 w c' •
                  (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
                chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q)) - 0)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t 0)) ∧
        ∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * 𝒮) ^ 2 * ((3 : ℝ) ^ 1 * |q| * 1) *
            ∑ z ∈ (univ : Finset (Fin 3 → ZMod N')),
              Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ))) := by
  obtain ⟨CF, -, γF, hγF, -, h𝒮, H⟩ :=
    exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le.{0} (ρ := 1) one_pos le_rfl
  obtain ⟨es, hes0, hes1, hesh, hqe, hcond, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 N' (by norm_num) (μm := 1) one_pos h𝒮
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  refine ⟨responseScaleConst CF γF, h𝒮, γF, hγF, es, hes0.ne',
    es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), by positivity, fun t ht ↦ ?_⟩
  have htm : t ∈ Set.univ.pi fun _ : Fin 1 ↦
      Metric.ball (0 : ℂ) (es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ))) :=
    Set.mem_univ_pi.2 fun c ↦ mem_ball_zero_iff.2 ((norm_le_pi_norm t c).trans_lt ht)
  exact H 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl N' 1 1 one_pos le_rfl le_rfl es hes0.ne'
    (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh
    (by norm_num) hqe hĉ hcond t htm 0 1 (fun _ ↦ by norm_num) univ
    (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) 0

end AbelianGauge

/-- info:
'AbelianGauge.insertion_bounds_of_mem_polydisc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.insertion_bounds_of_mem_polydisc

/-- info:
'AbelianGauge.bondChargeC_ne_zero_mem_of_support'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.bondChargeC_ne_zero_mem_of_support

/-- info:
'AbelianGauge.norm_nestedPhaseMap_le_of_support'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_nestedPhaseMap_le_of_support

/-- info:
'AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_and_sum_norm_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_and_sum_norm_le_of_decay

/-- info:
'AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le

/-- info:
'AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_witness

/-- info:
'AbelianGauge.barredRows_rowSupport_and_card_fiber_le_four'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.barredRows_rowSupport_and_card_fiber_le_four

/-- info:
'AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base
