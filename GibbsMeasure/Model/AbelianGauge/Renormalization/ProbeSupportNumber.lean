/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCopySeparation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellGain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSupportBox
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelFamily

/-!
# The support number `|P_c^+| ≤ p_β` and the probe gain at the flow's frame

QED3.tex 31a47c5 l.17271–17274 ("Let `P_c` be the unit-block centers whose blocks contain an
endpoint of a supporting bond of `ĉ_c`, and let `P_c^+` be their `(M+1)`-neighborhood") and
eq:interacting-support-number l.17283–17293 (`|P_c^+| ≤ p_β := (D_β^buf/a_* + 2M + 4)³`).

* `LatticeGauge.card_le_of_forall_torusSupDist_cubeIndex_le`: the closed `R`-neighbourhood of
  the blocks of a forward box of `w` sites has at most `(⌊w/s⌋ + 2 + 2R)^{|ι|}` points.
* `card_supportNeighbourhood_referenceCellForm_le`: `|P_c^+| ≤ p_β` at the unit blocks of the
  stop torus, for the copy of every cell.
* `exists_probeGain_flowFrame_witness`: the probe gain at one cell copy APPLIED at the flow's
  bare mass and antiperiodic character, at a nonzero copy and a nonzero mark.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace LatticeGauge

/-- **The closed `R`-neighbourhood of the blocks of a forward box** (the count of
eq:interacting-support-number, QED3.tex 31a47c5 l.17287–17293, in the carrier's cornered
blocks): on `(ℤ/n)^ι`, `n = s N`, every set `Y` of points of `(ℤ/N)^ι` each at sup distance at
most `R` from the block `⌊x/s⌋` of a site `x ∈ S`, where `(x_μ - z_μ).val ≤ w` for every `x ∈ S`
and every `μ`, has at most `(⌊w/s⌋ + 2 + 2R)^{|ι|}` points. -/
theorem card_le_of_forall_torusSupDist_cubeIndex_le {ι : Type*} [Fintype ι]
    {s N n : ℕ} [NeZero s] [NeZero N] (hn : s * N = n) (z : ι → ZMod n) {w : ℕ}
    (S : Finset (ι → ZMod n)) (hS : ∀ x ∈ S, ∀ μ, (x μ - z μ).val ≤ w) (R : ℕ)
    (Y : Finset (ι → ZMod N))
    (hY : ∀ y ∈ Y, ∃ x ∈ S, ZMod.torusSupDist y (cubeIndex s N x) ≤ R) :
    Y.card ≤ (w / s + 2 + 2 * R) ^ Fintype.card ι := by
  classical
  have hsub : Y ⊆ (Fintype.piFinset fun _ : ι ↦ range (w / s + 2 + 2 * R)).image
        (fun k μ ↦ cubeIndex s N z μ - (R : ZMod N) + (k μ : ZMod N)) := by
    intro y hy
    obtain ⟨x, hx, hyb⟩ := hY y hy
    have hd := ZMod.torusSupDist_le_iff.1 hyb
    choose k hk hkx using fun μ ↦ exists_lt_cubeIndex_eq_add_of_val_sub_le hn z x μ (hS x hx μ)
    refine mem_image.2 ⟨fun μ ↦ ((k μ : ℤ) + R + (y μ - cubeIndex s N x μ).valMinAbs).toNat,
      Fintype.mem_piFinset.2 fun μ ↦ mem_range.2 ?_, funext fun μ ↦ ?_⟩
    · have h1 := hd μ
      have h2 := hk μ
      omega
    · have h1 := hd μ
      have h0 : 0 ≤ (k μ : ℤ) + R + (y μ - cubeIndex s N x μ).valMinAbs := by omega
      have e : ((((k μ : ℤ) + R + (y μ - cubeIndex s N x μ).valMinAbs).toNat : ℕ) : ZMod N) =
          (((k μ : ℤ) + R + (y μ - cubeIndex s N x μ).valMinAbs : ℤ) : ZMod N) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      dsimp only
      rw [e]
      push_cast
      rw [hkx μ]
      ring
  calc Y.card
      ≤ ((Fintype.piFinset fun _ : ι ↦ range (w / s + 2 + 2 * R)).image
          (fun k μ ↦ cubeIndex s N z μ - (R : ZMod N) + (k μ : ZMod N))).card := card_le_card hsub
    _ ≤ (Fintype.piFinset fun _ : ι ↦ range (w / s + 2 + 2 * R)).card := card_image_le
    _ = (w / s + 2 + 2 * R) ^ Fintype.card ι := by
      simp only [Fintype.card_piFinset, prod_const, card_range, card_univ]

end LatticeGauge

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section SupportNumber

/-- **The support number at the unit blocks, the count in `ℕ`** (QED3.tex 31a47c5
l.17287–17293): the points of `P_c^+` number at most `(⌊w/L^k⌋ + 2 + 2(M + 1))³` for the forward
box of `w = ⌊2(r + 3η/2)/η⌋ + 1` sites of the copy in the cell `c`. -/
theorem card_supportNeighbourhood_referenceCellForm_le_pow (L m T K k : ℕ) [NeZero L] {η r e : ℝ}
    (hη : 0 < η) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) (v : ProbeSpace)
    (c : Fin 3 → ℕ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) :
    ((univ : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))).filter fun y ↦
        ∃ b ∈ ((univ : Finset
            (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
          ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))),
        ZMod.torusSupDist y b ≤ L ^ m + 1).card ≤
      ((⌊2 * (r + 3 * η / 2) / η⌋₊ + 1) / L ^ k + 2 + 2 * (L ^ m + 1)) ^ 3 := by
  have hbox := forall_val_sub_le_of_mul_periodizedSource_referenceCellForm
    (n := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) hη hβz p v c
    (e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹)
  have hS : ∀ x ∈ ((univ : Finset
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
        ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0), ∀ ν,
      (x ν - (fun i ↦ ((⌈(wallCentre p (η / 2) c (z + v) i - (r + 3 * η / 2)) / η⌉ : ℤ) :
        ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))) ν).val ≤
        ⌊2 * (r + 3 * η / 2) / η⌋₊ + 1 := by
    intro x hx ν
    obtain ⟨μ, hμ⟩ := (mem_filter.1 hx).2
    exact hbox x μ (by simpa only [hĉ] using hμ) ν
  refine (card_le_of_forall_torusSupDist_cubeIndex_le
    (n := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (s := L ^ k)
    (N := L * (L ^ m * chamberFlowSide L m T K k)) (w := ⌊2 * (r + 3 * η / 2) / η⌋₊ + 1) rfl _ _
    hS (L ^ m + 1) _ fun y hy ↦ ?_).trans_eq (by rw [Fintype.card_fin])
  simp only [mem_filter, mem_univ, true_and] at hy
  obtain ⟨b, hb, hyb⟩ := hy
  simp only [mem_image] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  exact ⟨x, hx, hyb⟩

/-- **eq:interacting-support-number at the unit blocks** (QED3.tex 31a47c5 l.17271–17274,
l.17283–17293: `|P_c^+| ≤ p_β := (D_β^buf/a_* + 2M + 4)³`), a THEOREM, for the copy of every cell.
The carrier's blocks are cornered (`P_c` is the set of labels `⌊x/L^k⌋` of the unit blocks that
contain an endpoint `x` of a supporting bond; the print's centres are the labels up to the cube
convention), and `D_β^buf` is read as `2r + 4` for a probe supported in the ball of radius `r`
(l.15869–15870, l.16140–16142; `η ≤ 1`). For the stop probe `ĉ = e⁻¹ L^{-k/2} â_c` of the copy in
the cell `c` (`â_c` the periodized source of `referenceCellForm p η v β c`) on the stop torus,
`P_c^+ = {y : d(y, P_c) ≤ M + 1}` (the closed `(M+1)`-neighbourhood in the periodic sup distance of
the unit blocks, `M = L^m`) has at most `((2r + 4)/(η L^k) + 2M + 4)³` points, `a_* = η L^k`. This
is the count that the uses at unit sites take (l.18227, l.18633–18639); the count of the cubes of
the stop polymers is `card_probeCubes_referenceCellForm_le`. No hypothesis on the placement. -/
theorem card_supportNeighbourhood_referenceCellForm_le (L m T K k : ℕ) [NeZero L] {η r e : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) (v : ProbeSpace)
    (c : Fin 3 → ℕ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) :
    (((univ : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))).filter fun y ↦
        ∃ b ∈ ((univ : Finset
            (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
          ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))),
        ZMod.torusSupDist y b ≤ L ^ m + 1).card : ℝ) ≤
      ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 := by
  have hw : ((⌊2 * (r + 3 * η / 2) / η⌋₊ + 1 : ℕ) : ℝ) * η ≤ 2 * r + 4 :=
    (cast_floor_add_one_mul_le hη hr).trans (by linarith)
  have hdiv : (((⌊2 * (r + 3 * η / 2) / η⌋₊ + 1) / L ^ k : ℕ) : ℝ) ≤
      (2 * r + 4) / (η * (L : ℝ) ^ k) := by
    have h1 := cast_div_pow_mul_le_of_mul_le (L := L) (M := 1) (k := k) (NeZero.pos L) one_pos hη
      rfl hw
    simp only [mul_one, Nat.cast_one, one_mul] at h1
    exact Nat.cast_div_le.trans h1
  have hN := card_supportNeighbourhood_referenceCellForm_le_pow L m T K k hη hβz p v c ĉ hĉ
  generalize (⌊2 * (r + 3 * η / 2) / η⌋₊ + 1) / L ^ k = W at hN hdiv
  refine (Nat.cast_le.2 hN).trans ?_
  clear hN
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  linarith

/-- **The probe gain at one cell copy, APPLIED at the flow's frame** (witness of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm`; QED3.tex
31a47c5 l.18204–18206): for odd `L ≥ 5` and every stop level `k`, that statement is applied at
the masses `m_j = depthMass L 1 K = L^{-K}` at every level (the flow's positive bare mass `m̄ η`
at `m̄ = 1`, `h = 1`; l.13340–13341, l.13415–13416), the antiperiodic character `α_χ = π/e_j` in
every direction (`e_j α_χ = π`, l.948–949, l.6428–6431), `K = k + 1`, the rate `κ = 2(κ₀ + 1)`,
the frame of `exists_probeGain_stop_markedField_witness` (the smooth bump `β`, an admitted
placement `v`, `η ≤ 1`, the scales `a_*`, `e_* = e √a_*`, `C_β = 2 √h (1 + h + 3h²) B`) at the
copy `ĉ` of the cell `0` (NONZERO), `D = 2r + 4η`, and a nonzero mark `t` with
`|t| √h C_β < e_*^{3ε}`; the conclusion is the bound of the theorem itself at that datum,
`‖∑_X 𝔓_k(X, t ĉ)‖ ≤ C_fr e_*^{-2ε}|t|² + B_wr`. NOT shown: the size of either side (no lower
bound); the level-sum conjunct of the theorem (not restated); a reflected (odd) cell; another
source; that the datum's `η` is `L^{-K}` (the frame's `η` is existential here); that the print's
frame implies the existential constants `a` and `ē₀` of the theorem. -/
theorem exists_probeGain_flowFrame_witness {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {L : ℕ} [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) (k : ℕ) :
    ∃ (CF CPph γw : ℝ) (m T K : ℕ) (mj ej : ℕ → ℝ)
      (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      K = k + 1 ∧ (∀ j, mj j = depthMass L 1 K) ∧ depthMass L 1 K = ((L : ℝ) ^ K)⁻¹ ∧
      (∀ j < k, 0 < ej j ∧ ∀ I, αχ j I = Real.pi / ej j) ∧
      ∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ) (p : ℕ)
        (v : ProbeSpace), 0 < η ∧ η ≤ 1 ∧ 0 ≤ r ∧ (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
        L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p ∧
        (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
          ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) ∧
      ∃ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (as es h Cβ e : ℝ) (t : ℂ), ĉ ≠ 0 ∧ t ≠ 0 ∧
        (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l)) ∧
        η * ((L ^ k : ℕ) : ℝ) = as ∧ es = e * √as ∧ Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B ∧
        ‖t‖ * (√h * Cβ) < es ^ (3 * ε) ∧
        ‖∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
            accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
                else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
                (ej j) (αχ j))
              k X (fun l ↦ t * (ĉ l : ℂ))‖ ≤
          2592 * determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) * count₀ * Cβ ^ 2 *
            (((L ^ m : ℕ) : ℝ) ^ 2 * (2 * r + 4 * η) ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
              8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
          16 * Real.exp 6 * determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) *
            ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
            ((2 * r + 4 * η) / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
            Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) := by
  obtain ⟨a, _, H⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm hρ hρ1 L
      hL hL5 hε hε2 hαh0 hαh1
  have hd0 : (0 : ℝ) ≤ decay₀ := by
    change (0 : ℝ) ≤ 54 * Real.log 72
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have h5 : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  have hκ : 2 * (decay₀ + 1) ≤ (L : ℝ) * (2 * (decay₀ + 1) - decay₀ - 1) := by
    have e1 : 2 * (decay₀ + 1) - decay₀ - 1 = decay₀ + 1 := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨ē₀, hē₀, H⟩ := H _ hκ
  obtain ⟨CF, γw, hγw, hCF, m, T, K, hK, hLM, hoddM, h4, hthr, hkK, hmT, hlev, hside, g, z, η, r,
    B, _, hη, hr, hB, hg, hgz, hB₁, hB₂, hη1, p, v, hp, hadm, F, _, _, _, h0F, _, _, hcopy, _, as,
    es, h, Cβ, _, e, t, _, ht0, hh, he, _, has, hash, hes, hes1, hCβ, _, ht, _, ej, _, aj, hdata,
    haj, _⟩ := exists_probeGain_stop_markedField_witness hL hL5 k a (2 * (decay₀ + 1)) ē₀ ε hē₀
  have hL1 : 1 < L := by omega
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v g 0) (LatticeLink.equivCubicalCell l) :=
    ⟨_, fun _ ↦ rfl⟩
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hĉ0 : ĉ ≠ 0 := by
    obtain ⟨l0, hl0⟩ := hcopy 0 h0F
    intro h0
    have h1 := congrFun h0 l0
    rw [Pi.zero_apply, hĉ] at h1
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hl0 h1
  have hdata' : ∀ j < k, 0 ≤ depthMass L 1 K ∧ depthMass L 1 K ≤ 1 / ((L ^ j : ℕ) : ℝ) ∧
      0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
        Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1 := by
    intro j hj
    have hej := (hdata j hj).2.2.1
    have hej0 : (ej j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hej.ne'
    refine ⟨(depthMass_pos hL1 one_pos K).le, depthMass_le_one_div_pow_of_le hL1 one_pos
      (by omega), hej, (hdata j hj).2.2.2.1, fun _ ↦ ?_⟩
    have e1 : Complex.I * (ej j : ℂ) * ((Real.pi / ej j : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      rw [mul_assoc, mul_comm (ej j : ℂ), Complex.ofReal_div, div_mul_cancel₀ _ hej0, mul_comm]
    rw [e1, Complex.exp_pi_mul_I]
    norm_num
  obtain ⟨A, hA, hAk⟩ := exists_levelFamily_eq_rpow_mul L m T K k hlev
    (fun l ↦ t * (ĉ l : ℂ))
  have hAk' : A k = fun l ↦ t * (ĉ l : ℂ) := by
    funext l
    rw [hAk k rfl l]
    simp only [linkCongr_siteCast_rfl, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one,
      one_mul]
  have hb := (H CF 0 γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmT hlev (fun _ ↦ depthMass L 1 K)
    ej (fun j _ ↦ Real.pi / ej j) hdata' _ rfl g z η r B hη hr hB hg hgz hB₁ hB₂ hsep p v 0 ĉ aj
    as es h Cβ (2 * r + 4 * η) e hh he hĉ has hash hes hes1 hCβ le_rfl haj hside t ht A hA
    hAk').1
  rw [hAk'] at hb
  have hmass : depthMass L 1 K = ((L : ℝ) ^ K)⁻¹ := by
    unfold depthMass
    rw [inv_one, Int.log_one_right, zero_sub, zpow_neg, zpow_natCast, one_mul]
  exact ⟨CF, 0, γw, m, T, K, fun _ ↦ depthMass L 1 K, ej, fun j _ ↦ Real.pi / ej j, hK,
    fun _ ↦ rfl, hmass, fun j hj ↦ ⟨(hdata j hj).2.2.1, fun _ ↦ rfl⟩, g, z, η, r, B, p, v, hη,
    hη1, hr, hgz, hp, hadm, ĉ, as, es, h, Cβ, e, t, hĉ0, ht0, hĉ, has, hes, hCβ, ht, hb⟩

end SupportNumber

end AbelianGauge
