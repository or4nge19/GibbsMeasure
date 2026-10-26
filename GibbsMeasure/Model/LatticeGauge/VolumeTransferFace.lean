/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.VolumeTransfer
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube.FaceSum

/-!
# The face bound of the volume transfer, from Bałaban's locality and decay

[Y] Proposition 6.2 (ii) bounds the local terms of the domains that meet a face hyperplane by
`|I| C_face(R)`, `|I|` the number of source balls, from the locality (d1) and the decay (d3) of
Bałaban's local terms and the length of such domains. In four dimensions this file derives it on
the Wilson torus for Bałaban's domains (wall-connected sets of cubes of side `M / Lⁱ` on the scale
tori, hulls `cubeHull`) from
`EuclideanSpace.sum_norm_le_card_mul_tsum_cubeCount_torus_of_gridCells`, for the source `w_z` (one
ball) and for its mirror periodisation `W_z` (one ball per cell), and assembles [Y] Theorem 6.13
with Bałaban's outputs (owed theorems) as its only hypotheses
(`norm_iteratedFDeriv_log_torusPartition_sub_le_of_balaban`).

* `exists_dist_le_of_mem_plaquetteSquare`: a point of a plaquette square is within `ε` of a
  periodic lift of the barycentre;
* `exists_dist_le_of_mem_cubeHull`: a point of the hull is within `√d s` of a cube of the domain;
* `gridCellMap_mirrorFold`: a point of the fundamental domain is the cell copy of its fold;
* `sum_norm_face_le`: the face sum for a weight supported, at the barycentres, in periodic
  balls away from the faces.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.1 Propositions 6.1, 6.2, §6.4 Theorem 6.13.
* T. Bałaban, Commun. Math. Phys. 109 (1987), p. 257 (the domains `𝐃_j`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Set Metric EuclideanSpace SimpleGraph
open scoped ComplexConjugate

namespace LatticeGauge

variable {d : ℕ}

/-! ### Geometry of the plaquettes, the hulls and the copies -/

/-- **A point of a plaquette square is within `ε` of a periodic lift of the barycentre.** -/
theorem exists_dist_le_of_mem_plaquetteSquare {N ℓ : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1))}
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : y ∈ plaquetteSquare ε p) :
    ∃ k : Fin (d + 1) → ℤ, dist y (WithLp.toLp 2 fun μ ↦
      rectBarycentre (𝔫 := fun _ ↦ 2 * (N * ℓ)) ε p μ + 2 * N * ℓ * ε * k μ) ≤ ε := by
  obtain ⟨s, hs, t, ht, k, hk⟩ := hy
  refine ⟨k, ?_⟩
  have hne := p.dir1_lt_dir2.ne
  have hcoord : ∀ μ, y μ - (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * ℓ)) ε p μ +
      2 * N * ℓ * ε * k μ) = ε * ((if μ = p.dir1 then s - 1 / 2 else 0) +
        (if μ = p.dir2 then t - 1 / 2 else 0)) := fun μ ↦ by
    rw [hk μ, rectBarycentre_cubic]
    split_ifs <;> ring
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  · simp only [Real.dist_eq, sq_abs, hcoord]
    have hs' : (s - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
    have ht' : (t - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    have hpt : ∀ μ, (ε * ((if μ = p.dir1 then s - 1 / 2 else 0) +
        (if μ = p.dir2 then t - 1 / 2 else 0))) ^ 2 ≤
        (if μ = p.dir1 then ε ^ 2 / 4 else 0) + (if μ = p.dir2 then ε ^ 2 / 4 else 0) := by
      intro μ
      by_cases h₁ : μ = p.dir1
      · have h₂ : μ ≠ p.dir2 := h₁ ▸ hne
        rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_left h₁, ite_eq_right h₂]
        nlinarith [sq_nonneg ε]
      · by_cases h₂ : μ = p.dir2
        · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₁, ite_eq_left h₂]
          nlinarith [sq_nonneg ε]
        · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₁, ite_eq_right h₂]
          simp
    calc ∑ μ, (ε * ((if μ = p.dir1 then s - 1 / 2 else 0) +
          (if μ = p.dir2 then t - 1 / 2 else 0))) ^ 2
        ≤ ∑ μ, ((if μ = p.dir1 then ε ^ 2 / 4 else 0) + (if μ = p.dir2 then ε ^ 2 / 4 else 0)) :=
          Finset.sum_le_sum fun μ _ ↦ hpt μ
      _ = ε ^ 2 / 4 + ε ^ 2 / 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp
      _ ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]

/-- **A point of the hull is within `√d s` of a cube of the domain.** -/
theorem exists_dist_le_of_mem_cubeHull {M : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {X : Finset (Fin (d + 1) → ZMod M)} {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ cubeHull s X) :
    ∃ m : Fin (d + 1) → ℤ, (fun k ↦ (m k : ZMod M)) ∈ X ∧ ∃ u ∈ unitCube m,
      dist (s • u) y ≤ s * √(d + 1) := by
  obtain ⟨m, m', hm, ⟨u, hum, hum'⟩, w, hw, rfl⟩ := hy
  refine ⟨m, hm, u, hum, ?_⟩
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hs]
  have := dist_le_sqrt_card_of_mem_unitCube hum' hw
  rw [Fintype.card_fin] at this
  push_cast at this
  exact mul_le_mul_of_nonneg_left this hs

/-- The hull of a nonempty domain is nonempty. -/
theorem cubeHull_nonempty {M : ℕ} [NeZero M] (s : ℝ) {X : Finset (Fin (d + 1) → ZMod M)}
    (hX : X.Nonempty) : (cubeHull s X).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  set m : Fin (d + 1) → ℤ := fun k ↦ ((x k).val : ℤ)
  have hm : (fun k ↦ (m k : ZMod M)) = x := funext fun k ↦ by
    simp only [m, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨_, m, m, hm ▸ hx, ⟨_, toLp_mem_unitCube m, toLp_mem_unitCube m⟩, _,
    toLp_mem_unitCube m, rfl⟩

/-- **A point of the fundamental domain is the cell copy of its fold**: for `0 ≤ x_μ < 2Na`, with
`c_μ = ⌊x_μ / a⌋` the cell of `x`, `ω_c (fold x) = x`, `ω_c = gridCellMap a 0 c`. -/
theorem gridCellMap_mirrorFold {N : ℕ} [NeZero N] {a : ℝ} (ha : 0 < a) {x : Fin (d + 1) → ℝ}
    (hx : ∀ μ, 0 ≤ x μ ∧ x μ < 2 * N * a) :
    gridCellMap a 0 (fun μ ↦ ((⌊x μ / a⌋ : ℤ) : ZMod (2 * N)))
      (WithLp.toLp 2 fun μ ↦ mirrorFold a (x μ)) = WithLp.toLp 2 x := by
  ext μ
  simp only [gridCellMap_apply, Pi.zero_apply]
  set k := ⌊x μ / a⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg (hx μ).1 ha.le)
  have hk1 : k < 2 * N := by
    rw [hk, Int.floor_lt, div_lt_iff₀ ha]
    push_cast
    exact (hx μ).2
  have hkn : ((k : ZMod (2 * N)) - 0).val = k.toNat := by
    rw [sub_zero, ← Int.toNat_of_nonneg hk0, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega),
      Int.toNat_natCast]
  have hkr : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
  have hpar : Even k.toNat ↔ Even k := by
    conv_rhs => rw [← Int.toNat_of_nonneg hk0]
    exact Int.even_coe_nat _ |>.symm
  unfold gridCellCoord mirrorFold
  rw [hkn, ← hk, ZMod.val_zero]
  by_cases he : Even k
  · rw [ite_eq_left (hpar.2 he), ite_eq_left he, hkr]
    ring
  · rw [ite_eq_right (fun h ↦ he (hpar.1 h)), ite_eq_right he]
    have : (((k : ZMod (2 * N))).val : ℝ) = k := by
      rw [show ((k : ZMod (2 * N))).val = k.toNat by rw [← hkn, sub_zero]]
      exact hkr
    rw [this]
    push_cast
    ring

/-! ### The face sum on the Wilson torus -/

/-- **The face constant** `C_face` of [Y] Proposition 6.2 (ii) for local terms bounded by
`C e^{-(1-δ) κ d_j}` and sources in balls of radius `R` at distance `D` from the faces. -/
def faceConstant (L M C κ R D : ℝ) : ℝ :=
  C * (Real.exp (5 ^ 4 * (2 * Real.log 8 + 1)) / (64 * (Real.exp 1 - 1))) *
    ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
      Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4))

/-! ### Bałaban's domains of all levels as one family -/

section Levels

variable {Ns : ℕ → ℕ}

/-- **Bałaban's domains of the levels `i ∈ I`**: the pairs `(i, X)`, `X ∈ 𝒴 i` a set of cubes of
side `M / Lⁱ` on the scale torus `(ℤ/Nᵢ)⁴`. -/
abbrev LevelDomain (I : Finset ℕ) (𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (Ns i)))) : Type :=
  (i : I) × {X // X ∈ 𝒴 i}

variable {I : Finset ℕ} {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (Ns i)))}

/-- The hull `X⁺ = cubeHull (M / Lⁱ) X` of a domain of level `i`. -/
abbrev levelHull (L M : ℝ) (x : LevelDomain I 𝒴) : Set (EuclideanSpace ℝ (Fin 4)) :=
  cubeHull (M / L ^ x.1.1) x.2.1

/-- Bałaban's linear size `d(X)` of a domain of level `i`, on its scale torus. -/
abbrev levelLength (x : LevelDomain I 𝒴) : ℝ :=
  (torusTreeLength (Ns x.1.1) x.2.1).toReal

/-- The local terms `e i X` of the domains of all levels as one family. -/
abbrev levelTerm {W : Type*} (e : ∀ i, Finset (Fin 4 → ZMod (Ns i)) → W → ℂ)
    (x : LevelDomain I 𝒴) : W → ℂ :=
  e x.1.1 x.2.1

end Levels

section Face

variable {N r : ℕ} [NeZero N] {ε : ℝ} {I : Finset ℕ} {L M : ℝ} {Ns : ℕ → ℕ} [∀ i, NeZero (Ns i)]
  {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (Ns i)))}
  {e : ∀ i, Finset (Fin 4 → ZMod (Ns i)) →
    (LatticePlaquette (Fin 4 → ZMod (2 * (N * (r + 1)))) (Fin 4) → ℂ) → ℂ}

open Classical in
/-- **[Y] Proposition 6.2 (ii) for a weight in periodic balls** (four dimensions): for Bałaban's
domains on the scale tori, with local terms local on `plaq(X⁺)` (d1), vanishing at zero weight and
bounded by `C e^{-(1-δ) κ d(X)}` (d3), and a weight whose barycentres with nonzero value lie in
periodic sets `B h`, `h ∈ H`, within `R` of the lifts of a centre and at distance `≥ D` from the
faces, the local terms of the domains whose hull lies in no open cell sum to at most
`|H| C_face`. -/
theorem sum_norm_face_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (hL : 2 ≤ L) (hM : 0 < M)
    (hεs : ∀ i ∈ I, ε ≤ M / L ^ i)
    (hper : ∀ i ∈ I, M / L ^ i * Ns i = 2 * N * (ε * (r + 1)))
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin 4 => Pi.single k (1 : ZMod (Ns i)))).induce
        (X : Set (Fin 4 → ZMod (Ns i)))).Connected)
    (hY2 : IsBalabanLocal ε (levelHull (I := I) (𝒴 := 𝒴) L M)
      (levelTerm (I := I) (𝒴 := 𝒴) e))
    {v : LatticePlaquette (Fin 4 → ZMod (2 * (N * (r + 1)))) (Fin 4) → ℂ}
    {C κ δ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hκδ : 5 ^ 4 * (2 * Real.log 8 + 1) ≤ (3 / 4 - δ) * κ)
    (hbd : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ‖e i X v‖ ≤ C * Real.exp (-((1 - δ) * κ) * (torusTreeLength (Ns i) X).toReal))
    {η : Type*} {H : Finset η} {B : η → Set (EuclideanSpace ℝ (Fin 4))}
    {x : η → EuclideanSpace ℝ (Fin 4)} {R D : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hBP : ∀ h ∈ H, ∀ p ∈ B h, ∀ m : Fin 4 → ℤ,
      p + WithLp.toLp 2 (fun μ ↦ 2 * N * (ε * (r + 1)) * m μ) ∈ B h)
    (hB : ∀ h ∈ H, ∀ p ∈ B h, ∃ m : Fin 4 → ℤ,
      dist p (WithLp.toLp 2 (fun μ ↦ 2 * N * (ε * (r + 1)) * m μ) + x h) ≤ R)
    (hsep : ∀ h ∈ H, ∀ p ∈ B h, ∀ q ∈ gridPlanes (ε * (r + 1)), D ≤ dist p q)
    (hv : ∀ q, v q ≠ 0 → ∃ h ∈ H,
      WithLp.toLp 2 (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q) ∈ B h) :
    ∑ i ∈ I, ∑ X ∈ (𝒴 i).filter (fun X ↦ ∀ c : Fin 4 → ZMod (2 * N),
        ¬ cubeHull (M / L ^ i) X ⊆ gridOpenCell (ε * (r + 1)) c), ‖e i X v‖ ≤
      H.card * faceConstant L M C κ R D := by
  have hL0 : 0 < L := by linarith
  have hs : ∀ i, 0 < M / L ^ i := fun i ↦ div_pos hM (pow_pos hL0 i)
  have ha : 0 < ε * (r + 1) := mul_pos hε (by positivity)
  have hsqrt : √((3 : ℕ) + 1 : ℝ) = 2 := by
    rw [show ((3 : ℕ) : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- periods of the scale tori are periods of the torus
  have hlift : ∀ i ∈ I, ∀ t : Fin 4 → ℤ, (∀ k, (t k : ZMod (Ns i)) = 0) →
      ∃ m : Fin 4 → ℤ, (M / L ^ i) • WithLp.toLp 2 (fun k ↦ (t k : ℝ)) =
        WithLp.toLp 2 (fun μ ↦ 2 * N * (ε * (r + 1)) * m μ) := fun i hi t ht ↦ by
    choose m hm using fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (t k) (Ns i)).1 (ht k)
    refine ⟨m, ?_⟩
    ext μ
    simp only [PiLp.smul_apply, smul_eq_mul, hm μ]
    push_cast
    rw [← hper i hi]
    ring
  have h := sum_norm_le_card_mul_tsum_cubeCount_torus_of_gridCells (F := ℂ) (I := I) hL hM hε.le
    hε₁ hεs (N := Ns) (𝒴 := fun i ↦ (𝒴 i).filter (fun X ↦ ∀ c : Fin 4 → ZMod (2 * N),
      ¬ cubeHull (M / L ^ i) X ⊆ gridOpenCell (ε * (r + 1)) c))
    (fun i hi X hX ↦ h𝒴 i hi X (Finset.mem_filter.1 hX).1) (e := fun i X ↦ e i X v) hC hκ hκδ
    (fun i hi X hX ↦ hbd i hi X (Finset.mem_filter.1 hX).1) (H := H) (B := B) ha (Nc := N)
    hper (x := x) hR hD
    (fun i hi h hH p hp t ht ↦ by
      obtain ⟨m, hm⟩ := hlift i hi t ht
      rw [hm, add_comm]
      exact hBP h hH p hp m)
    (fun i hi h hH p hp ↦ by
      obtain ⟨m, hm⟩ := hB h hH p hp
      refine ⟨fun k ↦ Ns i * m k, fun k ↦ by push_cast; simp, ?_⟩
      convert hm using 3
      ext μ
      simp only [PiLp.smul_apply, smul_eq_mul]
      push_cast
      rw [← hper i hi]
      ring)
    hsep (fun i hi X hX ↦ (Finset.mem_filter.1 hX).2)
    (fun i hi X hX hfar ↦ by
      have h0 : ∀ q ∈ plaquettesMeeting (N := N) (ℓ := r + 1) ε (cubeHull (M / L ^ i) X),
          v q = 0 := by
        rintro q ⟨y, hyq, hyX⟩
        by_contra hq
        obtain ⟨h, hH, hqB⟩ := hv q hq
        obtain ⟨k, hk⟩ := exists_dist_le_of_mem_plaquetteSquare hε.le hyq
        obtain ⟨m, hm, u, hu, hdist⟩ := exists_dist_le_of_mem_cubeHull (hs i).le hyX
        rw [hsqrt] at hdist
        have hp := hBP h hH _ hqB k
        have hpt : WithLp.toLp 2 (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q) +
            WithLp.toLp 2 (fun μ ↦ 2 * N * (ε * (r + 1)) * k μ) = WithLp.toLp 2 (fun μ ↦
              rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q μ +
                2 * N * ((r + 1 : ℕ) : ℝ) * ε * k μ) := by
          ext μ
          simp only [PiLp.add_apply]
          push_cast
          ring
        rw [hpt] at hp
        have hfar' := hfar h hH m hm u hu _ hp
        have := dist_triangle ((M / L ^ i) • u) y (WithLp.toLp 2 (fun μ ↦
          rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q μ +
            2 * N * ((r + 1 : ℕ) : ℝ) * ε * k μ))
        linarith
      have hX' := (Finset.mem_filter.1 hX).1
      obtain ⟨hYL, hY0⟩ := hY2
      rw [show e i X v = e i X 0 from hYL ⟨⟨i, hi⟩, ⟨X, hX'⟩⟩ v 0
        fun q hq ↦ by rw [h0 q hq, Pi.zero_apply]]
      exact hY0 ⟨⟨i, hi⟩, ⟨X, hX'⟩⟩)
  refine h.trans (le_of_eq ?_)
  rw [faceConstant, mul_assoc]

end Face

/-! ### The balls of the source and of its mirror periodisation -/

section Balls

variable {N : ℕ} {a : ℝ} {w : (Fin 4 → ℝ) → ℂ}

/-- The periodic copy in the cell `c` of the support of a source of the cell `0`. -/
def copySupport (a : ℝ) (w : (Fin 4 → ℝ) → ℂ) (c : Fin 4 → ZMod (2 * N)) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | ∃ y, w y ≠ 0 ∧ ∃ m : Fin 4 → ℤ,
    p = gridCellMap a 0 c (WithLp.toLp 2 y) + WithLp.toLp 2 (fun μ ↦ 2 * N * a * m μ)}

/-- The periodic support of a source. -/
def periodicSupport (N : ℕ) (a : ℝ) (w : (Fin 4 → ℝ) → ℂ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | ∃ y, w y ≠ 0 ∧ ∃ m : Fin 4 → ℤ,
    p = WithLp.toLp 2 y + WithLp.toLp 2 (fun μ ↦ 2 * N * a * m μ)}

theorem add_period_add_period (y : EuclideanSpace ℝ (Fin 4)) (m m' : Fin 4 → ℤ) :
    y + WithLp.toLp 2 (fun μ ↦ 2 * N * a * m μ) +
        WithLp.toLp 2 (fun μ ↦ 2 * N * a * m' μ) =
      y + WithLp.toLp 2 (fun μ ↦ 2 * N * a * (m + m') μ) := by
  ext μ
  simp only [PiLp.add_apply, Pi.add_apply]
  push_cast
  ring

/-- The coordinates of a cell copy are reflections or translations by multiples of `a`. -/
theorem exists_gridCellCoord_eq (c : ZMod (2 * N)) (t : ℝ) :
    ∃ k : ℤ, gridCellCoord a 0 c t = t + a * k ∨ gridCellCoord a 0 c t = a * k - t := by
  unfold gridCellCoord
  split_ifs
  · exact ⟨(c - 0).val, .inl (by push_cast; ring)⟩
  · exact ⟨(0 : ZMod (2 * N)).val + c.val + 1, .inr (by push_cast; ring)⟩

theorem le_dist_of_forall_le_abs {D : ℝ} {p q : EuclideanSpace ℝ (Fin 4)} (μ : Fin 4)
    (h : D ≤ |p μ - q μ|) : D ≤ dist p q := by
  refine h.trans ?_
  rw [← Real.dist_eq]
  exact PiLp.dist_apply_le p q μ

/-- **The copies are at distance `≥ D` from the faces** if the source is. -/
theorem le_dist_of_mem_copySupport {D : ℝ}
    (hw : ∀ y, w y ≠ 0 → ∀ μ (k : ℤ), D ≤ |y μ - a * k|) {c : Fin 4 → ZMod (2 * N)}
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ copySupport a w c) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ gridPlanes a) : D ≤ dist p q := by
  obtain ⟨y, hy, m, rfl⟩ := hp
  obtain ⟨μ, k, hk⟩ := hq
  refine le_dist_of_forall_le_abs μ ?_
  simp only [PiLp.add_apply, gridCellMap_apply, Pi.zero_apply, hk]
  obtain ⟨j, hj | hj⟩ := exists_gridCellCoord_eq (a := a) (c μ) (y μ)
  · rw [hj]
    have := hw y hy μ (k - j - 2 * N * m μ)
    convert this using 2
    push_cast
    ring
  · rw [hj]
    have := hw y hy μ (j + 2 * N * m μ - k)
    rw [← abs_neg]
    convert this using 2
    push_cast
    ring

theorem le_dist_of_mem_periodicSupport {D : ℝ}
    (hw : ∀ y, w y ≠ 0 → ∀ μ (k : ℤ), D ≤ |y μ - a * k|) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ periodicSupport N a w) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ gridPlanes a) : D ≤ dist p q := by
  obtain ⟨y, hy, m, rfl⟩ := hp
  obtain ⟨μ, k, hk⟩ := hq
  refine le_dist_of_forall_le_abs μ ?_
  simp only [PiLp.add_apply, hk]
  have := hw y hy μ (k - 2 * N * m μ)
  convert this using 2
  push_cast
  ring

variable [NeZero N]

/-- The barycentres lie in the fundamental domain `[0, 2N(r+1)ε]^4`. -/
theorem rectBarycentre_mem_Icc {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (q : LatticePlaquette (Fin 4 → ZMod (2 * (N * (r + 1)))) (Fin 4)) (μ : Fin 4) :
    0 ≤ rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q μ ∧
      rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q μ ≤ 2 * N * (ε * (r + 1)) := by
  rw [rectBarycentre_cubic]
  have hδ : ((if μ = q.dir1 then (1 / 2 : ℝ) else 0) + (if μ = q.dir2 then 1 / 2 else 0)) ≤
      1 / 2 := by
    have hne := q.dir1_lt_dir2.ne
    by_cases h₁ : μ = q.dir1
    · rw [ite_eq_left h₁, ite_eq_right (h₁ ▸ hne)]; norm_num
    · rw [ite_eq_right h₁]; split_ifs <;> norm_num
  have hδ0 : (0 : ℝ) ≤ ((if μ = q.dir1 then (1 / 2 : ℝ) else 0) +
      (if μ = q.dir2 then 1 / 2 else 0)) := by positivity
  have hv : ((q.site μ).val : ℝ) + 1 ≤ 2 * N * (r + 1) := by
    have := ZMod.val_lt (q.site μ)
    have : (q.site μ).val + 1 ≤ 2 * (N * (r + 1)) := this
    exact_mod_cast (show ((q.site μ).val + 1 : ℕ) ≤ 2 * N * (r + 1) by linarith)
  constructor
  · positivity
  · nlinarith

/-- **A barycentre where the mirror periodisation does not vanish lies in a cell copy of the
support.** -/
theorem exists_mem_copySupport {r : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ y, w y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1))
    {q : LatticePlaquette (Fin 4 → ZMod (2 * (N * (r + 1)))) (Fin 4)}
    (hq : mirrorPeriodise (ε * (r + 1)) w (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q)
      ≠ 0) :
    ∃ c, WithLp.toLp 2 (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q) ∈
      copySupport (N := N) (ε * (r + 1)) w c := by
  have ha : 0 < ε * (r + 1) := mul_pos hε (by positivity)
  set x := rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε q
  have hx : ∀ μ, 0 ≤ x μ ∧ x μ < 2 * N * (ε * (r + 1)) := fun μ ↦ by
    obtain ⟨h₀, h₁⟩ := rectBarycentre_mem_Icc (N := N) hε.le q μ
    refine ⟨h₀, lt_of_le_of_ne h₁ fun h ↦ hq ?_⟩
    exact mirrorPeriodise_eq_zero_of_mul ha hw (μ := μ) (k := 2 * N) (by rw [h]; push_cast; ring)
  have hy : w (fun μ ↦ mirrorFold (ε * (r + 1)) (x μ)) ≠ 0 := by
    intro h
    apply hq
    unfold mirrorPeriodise
    split_ifs <;> simp [h]
  refine ⟨fun μ ↦ ((⌊x μ / (ε * (r + 1))⌋ : ℤ) : ZMod (2 * N)), _, hy, 0, ?_⟩
  rw [gridCellMap_mirrorFold ha hx]
  ext μ
  simp

end Balls

/-! ### [Y] Theorem 6.13 with Bałaban's outputs -/

/-- Sums over the domains of all levels. -/
theorem sum_sigma_filter_eq {I : Finset ℕ} {Ns : ℕ → ℕ}
    {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (Ns i)))} {β : Type*} [AddCommMonoid β]
    (Q : ∀ i, Finset (Fin 4 → ZMod (Ns i)) → Prop) [∀ i, DecidablePred (Q i)]
    (g : ∀ i, Finset (Fin 4 → ZMod (Ns i)) → β) :
    ∑ x ∈ (Finset.univ : Finset ((i : I) × {X // X ∈ 𝒴 i})).filter (fun x ↦ Q x.1.1 x.2.1),
        g x.1.1 x.2.1 = ∑ i ∈ I, ∑ X ∈ (𝒴 i).filter (Q i), g i X := by
  rw [Finset.sum_filter, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  exact Finset.sum_coe_sort (𝒴 i) (fun X ↦ if Q i X then g i X else 0)

theorem sum_sigma_eq {I : Finset ℕ} {Ns : ℕ → ℕ}
    {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (Ns i)))} {β : Type*} [AddCommMonoid β]
    (g : ∀ i, Finset (Fin 4 → ZMod (Ns i)) → β) :
    ∑ x : (i : I) × {X // X ∈ 𝒴 i}, g x.1.1 x.2.1 = ∑ i ∈ I, ∑ X ∈ 𝒴 i, g i X := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, ← Finset.sum_coe_sort I]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort (𝒴 i) (g i)

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ)
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace.CountablyGenerated G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

open Classical in
include hρ in
/-- **[Y] Theorem 6.13 on the four-dimensional Wilson torus, with Bałaban's outputs as its only
hypotheses** (volume transfer). On `T_{m'} = (ℤ/2N(r+1))⁴` and `T_m = (ℤ/2qN(r+1))⁴` of spacing
`ε ≤ 1`, with the cells of `r + 1` sites (side `a = ε (r + 1)`), let `w_z = ∑ᵢ zᵢ Fᵢ` be a source of
real functions supported in the open cell `0`, in the ball of radius `R` about `x₀`, at distance
`≥ D` from the faces (the source after the placement of Step 0, [Y] Lemma 6.11; [Y] takes
`D = R + 2`). Bałaban's localisation domains of the levels `i ∈ I` (`i = K - j`) on `T_{m'}` are
wall-connected sets `X ∈ 𝒴ᵢ` of the cubes of side `M / Lⁱ` of the scale tori `(ℤ/Nᵢ)⁴`
(`(M / Lⁱ) Nᵢ = 2N a`; CMP 109 p. 257, `EuclideanSpace.addCayley_adj_iff_inter_eq_facet`), with
hulls `X⁺ = cubeHull` and local terms `e i X` such that

* `hY2 : IsBalabanLocal` (register Y-2; (L), [Y] Theorem 3.1 (d1)): `e i X v` depends on `v`
  only on `plaq(X⁺)`, and `e i X 0 = 0`;
* `hY3 : IsBalabanAnalytic` (Y-3; (A), [Y] Theorem 3.1 (d2)): `z ↦ e i X (w_z)` at the placed
  weight (`placedWeight`) and at its cell copies (`cellSourceCopy`) are holomorphic on the source
  polydisc `B = {∑ᵢ aᵢ ‖zᵢ‖ < 1/𝔯}` (`sourcePolydisc`);
* `hY4 : IsBalabanDecay` (Y-4; (B), [Y] Theorem 3.1 (d3)): `|e i X (v)| ≤ C_e e^{-(1-δ) κ d(X)}`
  at the mirror-periodised weight `W_z` and the placed weight (`placedWeight`), `z ∈ B`, `d`
  Bałaban's linear size on the torus (`levelLength`), with `5⁴ (2 log 8 + 1) ≤ (3/4 - δ) κ`
  (Bałaban's `κ ≥ 2 κ(d)`, [Y] (g1));
* `hY5 : IsBalabanStable` (Y-5; (S)): `|e^{-E_{m'} - ℰ_{m'}(W_z)} Z_{m'}(W_z)| ≤ e^{E^♯ |T_{m'}|}`
  on `B`, `ℰ_{m'} = ∑_i ∑_X e i X`;
* `hY6 : IsBalabanFreeLower` (Y-6; (F)): `e^{-E_{m''}} Z_{m''}(0) ≥ e^{-C_low |T_{m''}|}` on both
  tori;
* `hY7 : IsVacuumIncrementBound` (Y-7; [Y] Lemma 6.8, (6.9)):
  `E_{m'}/|T_{m'}| - E_m/|T_m| ≤ δ̄`, `δ̄ ≥ 0`.

These are Bałaban's outputs, owed theorems: [Y] Proposition 6.1 and Lemma 6.8 at the sources used
here, discharged where clause (0) fixes `e` and the vacuum constants; they are not taken as
asserted.

Then the mixed logarithmic derivatives of the generating functions of the two tori differ by at
most `2 log 2 · (2 (Q + 1) 𝔯 n)ⁿ ∏ᵢ aᵢ`, `Q = e^{(E^♯ + C_low + δ̄) a⁴ + 2 C_face}`, `C_face` the
face constant of Proposition 6.2 (ii) (`faceConstant`), independent of `N`, `q`, `ε` and the
position of the ball: for `n = 2`, `aᵢ = ‖Fᵢ‖♯ / ϱ`, this is (6.12). -/
theorem norm_iteratedFDeriv_log_torusPartition_sub_le_of_balaban (hβ : 0 ≤ β) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) {r N q : ℕ} [NeZero N] [NeZero q] {n : ℕ} (hn : n ≠ 0)
    {F : Fin n → (Fin 4 → ℝ) → ℝ}
    (hF : ∀ i y, F i y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1))
    {x₀ : EuclideanSpace ℝ (Fin 4)} {R D : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hFR : ∀ i y, F i y ≠ 0 → dist (WithLp.toLp 2 y) x₀ ≤ R)
    (hFD : ∀ i y, F i y ≠ 0 → ∀ μ (k : ℤ), D ≤ |y μ - ε * (r + 1) * k|)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {𝔯 : ℝ} (h𝔯 : 0 < 𝔯)
    {I : Finset ℕ} {L M : ℝ} (hL : 2 ≤ L) (hM : 0 < M) (hεs : ∀ i ∈ I, ε ≤ M / L ^ i)
    {Ns : ℕ → ℕ} [∀ i, NeZero (Ns i)]
    (hper : ∀ i ∈ I, M / L ^ i * Ns i = 2 * N * (ε * (r + 1)))
    {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (Ns i)))}
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin 4 => Pi.single k (1 : ZMod (Ns i)))).induce
        (X : Set (Fin 4 → ZMod (Ns i)))).Connected)
    {e : ∀ i, Finset (Fin 4 → ZMod (Ns i)) →
      (LatticePlaquette (Fin 4 → ZMod (2 * (N * (r + 1)))) (Fin 4) → ℂ) → ℂ}
    (hY2 : IsBalabanLocal ε (levelHull (I := I) (𝒴 := 𝒴) L M)
      (levelTerm (I := I) (𝒴 := 𝒴) e))
    (hY3 : (∀ c, IsBalabanAnalytic (levelTerm (I := I) (𝒴 := 𝒴) e) (cellSourceCopy ε r F c)
        (sourcePolydisc a 𝔯)) ∧
      IsBalabanAnalytic (levelTerm (I := I) (𝒴 := 𝒴) e) (placedWeight ε N r F)
        (sourcePolydisc a 𝔯))
    {Ce κ δ₀ : ℝ} (hCe : 0 ≤ Ce) (hκ : 0 < κ)
    (hκδ : 5 ^ 4 * (2 * Real.log 8 + 1) ≤ (3 / 4 - δ₀) * κ)
    (hY4 : IsBalabanDecay (levelTerm (I := I) (𝒴 := 𝒴) e) levelLength Ce κ δ₀
        (fun z p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
          (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p)) (sourcePolydisc a 𝔯) ∧
      IsBalabanDecay (levelTerm (I := I) (𝒴 := 𝒴) e) levelLength Ce κ δ₀
        (placedWeight ε N r F) (sourcePolydisc a 𝔯))
    {E₁ E₂ Eₛ Cl δ : ℝ} (hδ : 0 ≤ δ)
    (hY5 : IsBalabanStable ρ β ν ε (levelTerm (I := I) (𝒴 := 𝒴) e) F (sourcePolydisc a 𝔯) E₂ Eₛ)
    (hY6 : IsBalabanFreeLower ρ β 3 ν ε (q * N) r E₁ Cl ∧ IsBalabanFreeLower ρ β 3 ν ε N r E₂ Cl)
    (hY7 : IsVacuumIncrementBound 3 ε N q r E₁ E₂ δ) :
    ‖iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf F z) ν
          (fun _ : Fin 4 ↦ 2 * (q * N * (r + 1))))) 0 (fun l ↦ Pi.single l 1) -
        iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf F z) ν
          (fun _ : Fin 4 ↦ 2 * (N * (r + 1))))) 0 (fun l ↦ Pi.single l 1)‖ ≤
      2 * (Real.log 2 * (2 * (Real.exp ((Eₛ + Cl + δ) * (ε * (r + 1)) ^ 4 +
        2 * faceConstant L M Ce κ R D) + 1) * 𝔯 * n) ^ n * ∏ i, a i) := by
  have hεa : 0 < ε * (r + 1) := mul_pos hε (by positivity)
  have hw : ∀ z y, sourceOf F z y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1) := fun z y hy ↦
    sourceOf_support (S := {y | ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1)}) hF z hy
  have hwR : ∀ z y, sourceOf F z y ≠ 0 → dist (WithLp.toLp 2 y) x₀ ≤ R := fun z y hy ↦
    sourceOf_support (S := {y | dist (WithLp.toLp 2 y) x₀ ≤ R}) hFR z hy
  have hwD : ∀ z y, sourceOf F z y ≠ 0 → ∀ μ (k : ℤ), D ≤ |y μ - ε * (r + 1) * k| :=
    fun z y hy ↦ sourceOf_support (S := {y | ∀ μ (k : ℤ), D ≤ |y μ - ε * (r + 1) * k|}) hFD z hy
  -- the face sums, from (L), (B) and the geometry
  have hface : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 →
      ∑ i ∈ I, ∑ X ∈ (𝒴 i).filter (fun X ↦ ∀ c : Fin 4 → ZMod (2 * N),
          ¬ cubeHull (M / L ^ i) X ⊆ gridOpenCell (ε * (r + 1)) c),
        ‖e i X (fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
          (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p))‖ ≤
        (((2 * N) ^ 4 : ℕ) : ℝ) * faceConstant L M Ce κ R D := fun z hz ↦ by
    have h := sum_norm_face_le (N := N) (r := r) (e := e) hε hε₁ hL hM hεs hper h𝒴 hY2
      hCe hκ hκδ (v := fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
        (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p))
      (fun i hi X hX ↦ hY4.1 z hz ⟨⟨i, hi⟩, ⟨X, hX⟩⟩) (H := Finset.univ)
      (B := copySupport (N := N) (ε * (r + 1)) (sourceOf F z))
      (x := fun c ↦ gridCellMap (ε * (r + 1)) 0 c x₀) hR hD
      (fun c _ p hp m ↦ by
        obtain ⟨y, hy, m', rfl⟩ := hp
        exact ⟨y, hy, m' + m, add_period_add_period _ m' m⟩)
      (fun c _ p hp ↦ by
        obtain ⟨y, hy, m', rfl⟩ := hp
        refine ⟨m', ?_⟩
        rw [add_comm (WithLp.toLp 2 _), dist_add_left, dist_gridCellMap]
        exact hwR z y hy)
      (fun c _ p hp q hq ↦ le_dist_of_mem_copySupport
        (fun y hy μ k ↦ hwD z y hy μ k) hp hq)
      (fun q hq ↦ by
        obtain ⟨c, hc⟩ := exists_mem_copySupport hε (hw z) hq
        exact ⟨c, Finset.mem_univ c, hc⟩)
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      Fintype.card_fin] at h
    push_cast at h ⊢
    exact h
  have hface₀ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 →
      ∑ i ∈ I, ∑ X ∈ (𝒴 i).filter (fun X ↦ ∀ c : Fin 4 → ZMod (2 * N),
          ¬ cubeHull (M / L ^ i) X ⊆ gridOpenCell (ε * (r + 1)) c),
        ‖e i X (fun p ↦ sourceOf F z
          (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p))‖ ≤
        faceConstant L M Ce κ R D := fun z hz ↦ by
    have h := sum_norm_face_le (N := N) (r := r) (e := e) hε hε₁ hL hM hεs hper h𝒴 hY2
      hCe hκ hκδ (v := placedWeight ε N r F z)
      (fun i hi X hX ↦ hY4.2 z hz ⟨⟨i, hi⟩, ⟨X, hX⟩⟩) (H := ({()} : Finset Unit))
      (B := fun _ ↦ periodicSupport N (ε * (r + 1)) (sourceOf F z)) (x := fun _ ↦ x₀) hR hD
      (fun _ _ p hp m ↦ by
        obtain ⟨y, hy, m', rfl⟩ := hp
        exact ⟨y, hy, m' + m, add_period_add_period _ m' m⟩)
      (fun _ _ p hp ↦ by
        obtain ⟨y, hy, m', rfl⟩ := hp
        refine ⟨m', ?_⟩
        rw [add_comm (WithLp.toLp 2 _), dist_add_left]
        exact hwR z y hy)
      (fun _ _ p hp q hq ↦ le_dist_of_mem_periodicSupport
        (fun y hy μ k ↦ hwD z y hy μ k) hp hq)
      (fun q hq ↦ ⟨(), Finset.mem_singleton_self _, _, hq, 0, by ext μ; simp⟩)
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at h
    exact h
  -- the domains of all levels as one family
  have hXne : ∀ x : (i : I) × {X // X ∈ 𝒴 i}, (cubeHull (M / L ^ x.1.1) x.2.1).Nonempty :=
    fun x ↦ by
      obtain ⟨⟨y, hy⟩⟩ := (h𝒴 x.1.1 x.1.2 x.2.1 x.2.2).nonempty
      exact cubeHull_nonempty _ ⟨y, hy⟩
  have h := norm_iteratedFDeriv_log_torusPartition_sub_le ρ β hρ ν (d := 3) hβ hε hn hF ha h𝔯
    (𝔇 := LevelDomain I 𝒴) (levelHull L M) hXne (levelTerm e) hY2 hY3 hδ hY5 hY6 hY7
    (fun z hz ↦ by
      rw [sum_sigma_filter_eq (𝒴 := 𝒴) (fun i X ↦ ∀ c : Fin 4 → ZMod (2 * N),
        ¬ cubeHull (M / L ^ i) X ⊆ gridOpenCell (ε * (r + 1)) c) (fun i X ↦
          ‖e i X (fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
            (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p))‖)]
      exact hface z hz)
    (fun z hz ↦ by
      rw [sum_sigma_filter_eq (𝒴 := 𝒴) (fun i X ↦ ∀ c : Fin 4 → ZMod (2 * N),
        ¬ cubeHull (M / L ^ i) X ⊆ gridOpenCell (ε * (r + 1)) c) (fun i X ↦
          ‖e i X (fun p ↦ sourceOf F z
            (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p))‖)]
      exact hface₀ z hz)
  exact h

end LatticeGauge
