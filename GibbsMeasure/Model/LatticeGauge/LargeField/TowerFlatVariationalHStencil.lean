/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCovariantHolder
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHQuarter

/-!
# The scales of the stencil of a link or a plaquette

On separated domains the sites within distance `2` of a link or a plaquette have a scale `ℓ(y)`
at least `L⁻¹` times the scale `L^j` of the layer `j` of the link or the plaquette (the larger
layer of its end points or corners; `linkLayer`, `plaquetteLayer`): `ℓ(y)⁻¹ ≤ L L^{-j}`.
This is the one-layer loss of CMP 102b F.md:155–171 when the bounds (164)–(167), read at the
sites of the stencil, are compared with the thresholds of the space (2) at the layer of the
link or the plaquette.

* `inv_layerScale_le_mul_levelSpacing_linkLayer`: the stencil of a link;
* `inv_layerScale_le_mul_levelSpacing_plaquetteLayer`: the stencil of a plaquette.
-/

@[expose] public section

universe u

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The scales of the stencil of a link**: for nested domains separated by `ϱ ≥ 8 L`, every
site `y` within distance `2` of the site of a link `l` has `ℓ(y)⁻¹ ≤ L L^{-j(l)}`, `j(l)` the
layer of `l` (the larger layer of its end points, `linkLayer`); both end points are within
distance `4` of `y` (`Multiscale.layerScale_le_mul_layerScale_of_torusDist_le`). -/
theorem inv_layerScale_le_mul_levelSpacing_linkLayer (hgeom : Multiscale.IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ : 8 * (L : ℝ) ≤ ϱ) (l : LatticeLink (ι → ZMod n) ι) {y : ι → ZMod n}
    (hy : torusDist l.site y ≤ 2) :
    (Multiscale.layerScale L k Ω y)⁻¹ ≤
      L * levelSpacing L (linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) k Ω l) := by
  have hL0 : 0 < L := hgeom.one_le
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL0.ne'
  have hy0 := Multiscale.layerScale_pos (k := k) (Ω := Ω) hL0 y
  have key (z : ι → ZMod n) (hz : torusDist z y ≤ 4) :
      Multiscale.layerScale L k Ω z ≤ L * Multiscale.layerScale L k Ω y := by
    have h1 := Multiscale.one_le_layerScale (k := k) (Ω := Ω) hgeom.one_le z
    exact Multiscale.layerScale_le_mul_layerScale_of_torusDist_le hgeom hsep (ρ₀ := 4)
      (by norm_num) (by linarith) (by linarith)
  have hinv (z : ι → ZMod n)
      (hz : Multiscale.layerScale L k Ω z ≤ L * Multiscale.layerScale L k Ω y) :
      (Multiscale.layerScale L k Ω y)⁻¹ ≤ L * (Multiscale.layerScale L k Ω z)⁻¹ := by
    have hz0 := Multiscale.layerScale_pos (k := k) (Ω := Ω) hL0 z
    calc (Multiscale.layerScale L k Ω y)⁻¹ = L * (L * Multiscale.layerScale L k Ω y)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
      _ ≤ L * (Multiscale.layerScale L k Ω z)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hz0 hz) (Nat.cast_nonneg L)
  have h1 : torusDist l.site y ≤ 4 := hy.trans (by norm_num)
  have h2 : torusDist (l.site + Pi.single l.dir 1) y ≤ 4 := by
    have h := torusDist_triangle (l.site + Pi.single l.dir 1) l.site y
    have h' := torusDist_add_single_le l.site l.dir
    rw [torusDist_comm] at h'
    linarith
  change (Multiscale.layerScale L k Ω y)⁻¹ ≤ L * ((L : ℝ) ^ max (Multiscale.layer k Ω l.site)
    (Multiscale.layer k Ω (l.site + Pi.single l.dir 1)))⁻¹
  rcases max_choice (Multiscale.layer k Ω l.site)
    (Multiscale.layer k Ω (l.site + Pi.single l.dir 1)) with h | h <;> rw [h]
  · exact hinv l.site (key _ h1)
  · exact hinv _ (key _ h2)

/-- **The scales of the stencil of a plaquette**: for nested domains separated by `ϱ ≥ 8 L`,
every site `y` within distance `2` of the site of a plaquette `p` has `ℓ(y)⁻¹ ≤ L L^{-j(p)}`,
`j(p)` the layer of `p` (the largest layer of its corners, `plaquetteLayer`); every corner is
within distance `4` of `y`. -/
theorem inv_layerScale_le_mul_levelSpacing_plaquetteLayer
    (hgeom : Multiscale.IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ : 8 * (L : ℝ) ≤ ϱ) (p : LatticePlaquette (ι → ZMod n) ι) {y : ι → ZMod n}
    (hy : torusDist p.site y ≤ 2) :
    (Multiscale.layerScale L k Ω y)⁻¹ ≤
      L * levelSpacing L (plaquetteLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) k Ω p) := by
  have hL0 : 0 < L := hgeom.one_le
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL0.ne'
  have hy0 := Multiscale.layerScale_pos (k := k) (Ω := Ω) hL0 y
  have key (z : ι → ZMod n) (hz : torusDist z y ≤ 4) :
      Multiscale.layerScale L k Ω z ≤ L * Multiscale.layerScale L k Ω y := by
    have h1 := Multiscale.one_le_layerScale (k := k) (Ω := Ω) hgeom.one_le z
    exact Multiscale.layerScale_le_mul_layerScale_of_torusDist_le hgeom hsep (ρ₀ := 4)
      (by norm_num) (by linarith) (by linarith)
  have hinv (z : ι → ZMod n) (hz : torusDist z y ≤ 4) :
      (Multiscale.layerScale L k Ω y)⁻¹ ≤ L * (Multiscale.layerScale L k Ω z)⁻¹ := by
    have hz0 := Multiscale.layerScale_pos (k := k) (Ω := Ω) hL0 z
    calc (Multiscale.layerScale L k Ω y)⁻¹ = L * (L * Multiscale.layerScale L k Ω y)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
      _ ≤ L * (Multiscale.layerScale L k Ω z)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hz0 (key z hz)) (Nat.cast_nonneg L)
  have hstep (a : ι → ZMod n) (μ : ι) (h : torusDist a y ≤ 3) :
      torusDist (a + Pi.single μ 1) y ≤ 4 := by
    have h' := torusDist_add_single_le a μ
    rw [torusDist_comm] at h'
    linarith [torusDist_triangle (a + Pi.single μ 1) a y]
  have h0 : torusDist p.site y ≤ 3 := hy.trans (by norm_num)
  have h1 : torusDist (p.site + Pi.single p.dir1 1) y ≤ 3 := by
    have h' := torusDist_add_single_le p.site p.dir1
    rw [torusDist_comm] at h'
    linarith [torusDist_triangle (p.site + Pi.single p.dir1 1) p.site y]
  change (Multiscale.layerScale L k Ω y)⁻¹ ≤ L * ((L : ℝ) ^ max
    (max (Multiscale.layer k Ω p.site) (Multiscale.layer k Ω (p.site + Pi.single p.dir1 1)))
    (max (Multiscale.layer k Ω (p.site + Pi.single p.dir2 1))
      (Multiscale.layer k Ω (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1))))⁻¹
  rcases max_choice (max (Multiscale.layer k Ω p.site)
      (Multiscale.layer k Ω (p.site + Pi.single p.dir1 1)))
    (max (Multiscale.layer k Ω (p.site + Pi.single p.dir2 1))
      (Multiscale.layer k Ω (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1))) with h | h <;>
    rw [h]
  · rcases max_choice (Multiscale.layer k Ω p.site)
      (Multiscale.layer k Ω (p.site + Pi.single p.dir1 1)) with h' | h' <;> rw [h']
    · exact hinv _ (h0.trans (by norm_num))
    · exact hinv _ (h1.trans (by norm_num))
  · rcases max_choice (Multiscale.layer k Ω (p.site + Pi.single p.dir2 1))
      (Multiscale.layer k Ω (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)) with h' | h' <;>
      rw [h']
    · exact hinv _ (hstep _ _ h0)
    · exact hinv _ (hstep _ _ h1)

/-- **From the observation scale to the spacing of the observed layer**: if `L³ v ≤ ¼ m ℓ^{-p}`
with `p ≤ 3`, `L ≥ 1`, `m ≥ 0`, `ℓ > 0` and `ℓ⁻¹ ≤ L σ`, then `v ≤ m / 4 σ^p` (the one-layer
loss `L^p ≤ L³` of the stencil is paid by the factor `L³`). -/
theorem le_div_four_mul_pow_of_pow_three_mul_le {Lr m v ℓ σ : ℝ} {p : ℕ} (hp : p ≤ 3)
    (hL : 1 ≤ Lr) (hm : 0 ≤ m) (hℓ : 0 < ℓ) (hσ : ℓ⁻¹ ≤ Lr * σ)
    (h : Lr ^ 3 * v ≤ 1 / 4 * 1 * m * (ℓ ^ p)⁻¹) : v ≤ m / 4 * σ ^ p := by
  have hL0 : 0 < Lr := zero_lt_one.trans_le hL
  have hσ0 : 0 ≤ σ := by
    have h1 : 0 < Lr * σ := (inv_pos.2 hℓ).trans_le hσ
    exact (pos_of_mul_pos_right h1 hL0.le).le
  have h1 : (ℓ ^ p)⁻¹ ≤ Lr ^ 3 * σ ^ p := by
    rw [← inv_pow]
    calc ℓ⁻¹ ^ p ≤ (Lr * σ) ^ p := pow_le_pow_left₀ (inv_pos.2 hℓ).le hσ p
      _ = Lr ^ p * σ ^ p := mul_pow Lr σ p
      _ ≤ Lr ^ 3 * σ ^ p :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hp) (pow_nonneg hσ0 p)
  have h2 : Lr ^ 3 * v ≤ Lr ^ 3 * (m / 4 * σ ^ p) := by
    calc Lr ^ 3 * v ≤ 1 / 4 * 1 * m * (ℓ ^ p)⁻¹ := h
      _ ≤ 1 / 4 * 1 * m * (Lr ^ 3 * σ ^ p) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hm)
      _ = Lr ^ 3 * (m / 4 * σ ^ p) := by ring
  exact le_of_mul_le_mul_left h2 (pow_pos hL0 3)

variable (ι L) in
/-- **CMP 102b (164) on the stencil of an observation, at the spacing of the observed layer**
(F.md:117–171; the `Y_H` half of the premise of
`mem_domainRegularSet_max_of_decomposedRepresentatives`, M_Δ = 1): with the constants of
`exists_le_quarter_mul_max_towerFlatVariationalH`, on a domain sequence, for a centre `c` and a
spacing `σ` with `ℓ(y)⁻¹ ≤ L σ` on the sites within distance `2` of `c`
(`inv_layerScale_le_mul_levelSpacing_linkLayer`, `…_plaquetteLayer`), if the data obey (160) and
(155) as seen from every such site and `B₃ = 4 L³ B₀ K₁ S` with (163), then `H w` has value at most
`max {B₃ ε₁, ½ ε₀} / 4 · σ` and first differences at most `… σ²` at every link based within
distance `2` of `c`, and curl-curl at most `… σ³` at every link based at `c`. -/
theorem exists_stencil_le_quarter_towerFlatVariationalH [NeZero L] [Nonempty ι] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ S : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ 0 ≤ S ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (A' : Type u) [CStarAlgebra A'] [FiniteDimensional ℂ A']
      (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A') (c : ι → ZMod (towerSize L N K))
      (σ : ℝ), (∀ y, torusDist c y ≤ 2 → (Multiscale.layerScale L K Ω y)⁻¹ ≤ L * σ) →
    ∀ (D : (ι → ZMod (towerSize L N K)) → (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ),
      (∀ y s, D y s = Multiscale.layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω y)
          (if Multiscale.layer K Ω (retainedLevelBond hΩ s.1 s.2).1.1.2 =
              (retainedLevelBond hΩ s.1 s.2).1.1.1 then (retainedLevelBond hΩ s.1 s.2).1.1.2
            else (retainedLevelBond hΩ s.1 s.2).1.1.2 +
              (L ^ ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ)) •
                (Pi.single (retainedLevelBond hΩ s.1 s.2).1.2 1 :
                  ι → ZMod (towerSize L N K)))) →
    ∀ (inner : (ι → ZMod (towerSize L N K)) →
        (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → Prop)
      (K₁ ρ ε₀ ε₁ B₃ : ℝ), 0 ≤ K₁ → 0 ≤ ε₀ → 0 ≤ ε₁ →
      (∀ y, torusDist c y ≤ 2 → ∀ s, inner y s → ‖w s.1 s.2‖ ≤ K₁ * (D y s + 1) * ε₁) →
      (∀ y, torusDist c y ≤ 2 → ∀ s, ¬ inner y s →
        ‖w s.1 s.2‖ ≤ K₁ * (D y s + 1) * ε₀ ∧ ρ ≤ D y s) →
      B₃ = 4 * ((L : ℝ) ^ 3 * B₀ * K₁) * S → B₃ * Real.exp (-(δ₀ / 2 * ρ)) ≤ 1 / 2 →
      (∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist c l'.site ≤ 2 →
        ‖ScaledSup.toFun (towerFlatVariationalH A' L K N Ω o w) l'‖ ≤
          max (B₃ * ε₁) (ε₀ / 2) / 4 * σ) ∧
      (∀ (ν : ι) (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι), torusDist c l'.site ≤ 2 →
        ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A')
          (ScaledSup.toFun (towerFlatVariationalH A' L K N Ω o w)) ν l'‖ ≤
          max (B₃ * ε₁) (ε₀ / 2) / 4 * σ ^ 2) ∧
      ∀ ν : ι, ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A') 1
          (ScaledSup.toFun (towerFlatVariationalH A' L K N Ω o w)) ⟨c, ν⟩‖ ≤
        max (B₃ * ε₁) (ε₀ / 2) / 4 * σ ^ 3 := by
  obtain ⟨B₀, δ₀, ϱ₀, S, hB₀, hδ₀, hS, H⟩ :=
    exists_le_quarter_mul_max_towerFlatVariationalH ι L hL
  refine ⟨B₀, δ₀, ϱ₀, S, hB₀, hδ₀, hS, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' A' _ _ w c σ hσ D hD
    inner K₁ ρ ε₀ ε₁ B₃ hK₁ hε₀ hε₁ hin hout hB₃ h163 ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hm : 0 ≤ max (B₃ * ε₁) (ε₀ / 2) := le_max_of_le_right (by positivity)
  have obs (y : ι → ZMod (towerSize L N K)) (hy : torusDist c y ≤ 2) (ν μ : ι) :=
    H ϱ hϱ N K Mc Ω hΩ o ho ho' A' w y (D y) (hD y) (inner y) ((L : ℝ) ^ 3) K₁ ρ 1 ε₀ ε₁ B₃
      (by positivity) hK₁ zero_le_one hε₀ hε₁
      (fun s hs ↦ by rw [mul_one]; exact hin y hy s hs)
      (fun s hs ↦ by rw [mul_one]; exact hout y hy s hs) hB₃ h163 ν μ
  have hℓ (y : ι → ZMod (towerSize L N K)) :=
    Multiscale.layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) y
  refine ⟨fun l' hl' ↦ ?_, fun ν l' hl' ↦ ?_, fun ν ↦ ?_⟩
  · have h := le_div_four_mul_pow_of_pow_three_mul_le (p := 1)
      (v := ‖ScaledSup.toFun (towerFlatVariationalH A' L K N Ω o w) l'‖) (by norm_num) hL1 hm
      (hℓ l'.site) (hσ _ hl') (by rw [pow_one]; exact (obs l'.site hl' l'.dir l'.dir).1)
    rwa [pow_one] at h
  · exact le_div_four_mul_pow_of_pow_three_mul_le (by norm_num) hL1 hm (hℓ l'.site) (hσ _ hl')
      (obs l'.site hl' l'.dir ν).2.1
  · have hc : torusDist c c ≤ 2 := by rw [torusDist_self]; norm_num
    exact le_div_four_mul_pow_of_pow_three_mul_le (by norm_num) hL1 hm (hℓ c) (hσ _ hc)
      (obs c hc ν ν).2.2

variable (ι L) in
/-- **Witness of `exists_le_quarter_mul_max_towerFlatVariationalH`**: every premise holds jointly
on the whole-torus tower (`Ω_j = T` for all `j`, a domain sequence at every separation) for the
constant datum `w ≡ 1 ∈ ℂ` on the retained rows, all rows inner, `Λ = K₁ = M_Δ = ε₁ = 1`,
`ε₀ = 0` and the collar `ρ = 2 (2 B₃ + 1) / δ₀`; hence `‖(H w)(x, ν)‖ ≤ B₃ / 4 · ℓ(x)⁻¹` at every
site of every tower. Exercises: (i) PREMISE SATISFIABILITY only, jointly and at a datum equal to
`1` on every row; nothing is claimed about the size of `H w`. -/
theorem exists_le_quarter_mul_max_towerFlatVariationalH_univ [NeZero L] [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ B₃ : ℝ, 0 ≤ B₃ ∧ ∀ (N K : ℕ) [NeZero N] (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖ScaledSup.toFun (towerFlatVariationalH ℂ L K N
          (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K))))
          ((Finset.univ : Finset ι).sort (· ≤ ·)) (fun _ _ ↦ (1 : ℂ))) ⟨x, ν⟩‖ ≤
        B₃ / 4 * (Multiscale.layerScale L K (fun _ ↦ Finset.univ) x)⁻¹ := by
  obtain ⟨B₀, δ₀, ϱ₀, S, hB₀, hδ₀, hS, H⟩ :=
    exists_le_quarter_mul_max_towerFlatVariationalH ι L hL
  have hb : 0 ≤ 4 * (1 * B₀ * 1) * S := by positivity
  have key (b : ℝ) (hb : 0 ≤ b) :
      b * Real.exp (-(δ₀ / 2 * (2 * (2 * b + 1) / δ₀))) ≤ 1 / 2 := by
    have hx : δ₀ / 2 * (2 * (2 * b + 1) / δ₀) = (2 * b + 1) * (δ₀ / δ₀) := by ring
    rw [hx, div_self hδ₀.ne', mul_one]
    have he : Real.exp (-(2 * b + 1)) ≤ (2 * b + 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * b + 1)])
    calc b * Real.exp (-(2 * b + 1)) ≤ b * (2 * b + 2)⁻¹ := mul_le_mul_of_nonneg_left he hb
      _ ≤ 1 / 2 := by
          rw [mul_inv_le_iff₀ (by linarith)]
          linarith
  refine ⟨4 * (1 * B₀ * 1) * S, hb, fun N K _ x ν ↦ ?_⟩
  have hΩ : IsDomainSequence L N K 1 ϱ₀
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ Finset.mem_univ y,
      fun _ _ x hx ↦ absurd (Finset.mem_univ x) hx⟩
  have h := (H ϱ₀ le_rfl N K 1 (fun _ ↦ Finset.univ) hΩ ((Finset.univ : Finset ι).sort (· ≤ ·))
    (Finset.sort_nodup _ _) (fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)) ℂ
    (fun _ _ ↦ (1 : ℂ)) x _ (fun s ↦ rfl) (fun _ ↦ True) 1 1
    (2 * (2 * (4 * (1 * B₀ * 1) * S) + 1) / δ₀) 1 0 1 (4 * (1 * B₀ * 1) * S) zero_le_one
    zero_le_one zero_le_one le_rfl zero_le_one
    (fun s _ ↦ by
      simp only [norm_one, one_mul, mul_one]
      exact le_add_of_nonneg_left (Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _))
    (fun s hs ↦ absurd trivial hs) rfl (key _ hb) ν ν).1
  have hmax : max (4 * (1 * B₀ * 1) * S * 1) (0 / 2) = 4 * (1 * B₀ * 1) * S := by
    rw [mul_one, zero_div, max_eq_left hb]
  rw [hmax] at h
  calc _ = 1 * ‖ScaledSup.toFun (towerFlatVariationalH ℂ L K N
          (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K))))
          ((Finset.univ : Finset ι).sort (· ≤ ·)) (fun _ _ ↦ (1 : ℂ))) ⟨x, ν⟩‖ :=
        (one_mul _).symm
    _ ≤ _ := h
    _ = _ := by ring

variable (ι L) in
/-- **Joint witness of `exists_stencil_le_quarter_towerFlatVariationalH`** at the spacing read by
`mem_domainRegularSet_max_of_decomposedRepresentatives`: on the whole-torus tower (`Ω_j = T`, a
domain sequence at every separation), at every link `l`, the centre `c = l.site` and the spacing
`σ = L^{-j(l)} = L^{-K}` of its layer satisfy `hσ`, and with the datum `w ≡ 1 ∈ ℂ` on the rows,
every row inner, `K₁ = ε₀ = ε₁ = 1` and the collar `ρ = 2 (2 B₃ + 1) / δ₀`, all premises hold
together. Exercises: (i) PREMISE SATISFIABILITY only, jointly, at a datum equal to `1` on every
row; nothing is claimed about the size of `H w`. -/
theorem exists_stencil_le_quarter_towerFlatVariationalH_univ [NeZero L] [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ B₃ : ℝ, 0 ≤ B₃ ∧ ∀ (N K : ℕ) [NeZero N] (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      (∀ y, torusDist l.site y ≤ 2 →
        (Multiscale.layerScale L K (fun _ ↦ Finset.univ) y)⁻¹ ≤ L * levelSpacing L
          (linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K
            (fun _ ↦ Finset.univ) l)) ∧
      (∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist l.site l'.site ≤ 2 →
        ‖ScaledSup.toFun (towerFlatVariationalH ℂ L K N (fun _ ↦ Finset.univ)
          ((Finset.univ : Finset ι).sort (· ≤ ·)) (fun _ _ ↦ (1 : ℂ))) l'‖ ≤
          max (B₃ * 1) (1 / 2) / 4 * levelSpacing L
            (linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K
              (fun _ ↦ Finset.univ) l)) ∧
      (∀ (ν : ι) (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        torusDist l.site l'.site ≤ 2 →
        ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary ℂ)
          (ScaledSup.toFun (towerFlatVariationalH ℂ L K N (fun _ ↦ Finset.univ)
            ((Finset.univ : Finset ι).sort (· ≤ ·)) (fun _ _ ↦ (1 : ℂ)))) ν l'‖ ≤
          max (B₃ * 1) (1 / 2) / 4 * levelSpacing L
            (linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K
              (fun _ ↦ Finset.univ) l) ^ 2) ∧
      ∀ ν : ι, ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary ℂ) 1
          (ScaledSup.toFun (towerFlatVariationalH ℂ L K N (fun _ ↦ Finset.univ)
            ((Finset.univ : Finset ι).sort (· ≤ ·)) (fun _ _ ↦ (1 : ℂ)))) ⟨l.site, ν⟩‖ ≤
        max (B₃ * 1) (1 / 2) / 4 * levelSpacing L
          (linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K
            (fun _ ↦ Finset.univ) l) ^ 3 := by
  obtain ⟨B₀, δ₀, ϱ₀, S, hB₀, hδ₀, hS, H⟩ :=
    exists_stencil_le_quarter_towerFlatVariationalH ι L hL
  have hb : 0 ≤ 4 * ((L : ℝ) ^ 3 * B₀ * 1) * S := by positivity
  have key (b : ℝ) (hb : 0 ≤ b) :
      b * Real.exp (-(δ₀ / 2 * (2 * (2 * b + 1) / δ₀))) ≤ 1 / 2 := by
    have hx : δ₀ / 2 * (2 * (2 * b + 1) / δ₀) = (2 * b + 1) * (δ₀ / δ₀) := by ring
    rw [hx, div_self hδ₀.ne', mul_one]
    have he : Real.exp (-(2 * b + 1)) ≤ (2 * b + 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * b + 1)])
    calc b * Real.exp (-(2 * b + 1)) ≤ b * (2 * b + 2)⁻¹ := mul_le_mul_of_nonneg_left he hb
      _ ≤ 1 / 2 := by
          rw [mul_inv_le_iff₀ (by linarith)]
          linarith
  refine ⟨4 * ((L : ℝ) ^ 3 * B₀ * 1) * S, hb, fun N K _ l ↦ ?_⟩
  have hΩ : IsDomainSequence L N K 1 ϱ₀
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ Finset.mem_univ y,
      fun _ _ x hx ↦ absurd (Finset.mem_univ x) hx⟩
  have hσ (y : ι → ZMod (towerSize L N K)) (_ : torusDist l.site y ≤ 2) :
      (Multiscale.layerScale L K (fun _ ↦ Finset.univ) y)⁻¹ ≤ L * levelSpacing L
        (linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K
          (fun _ ↦ Finset.univ) l) := by
    rw [linkLayer_univ, Multiscale.layerScale, layer_univ_eq, levelSpacing]
    have h0 : (0 : ℝ) ≤ ((L : ℝ) ^ K)⁻¹ := by positivity
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    calc ((L : ℝ) ^ K)⁻¹ = 1 * ((L : ℝ) ^ K)⁻¹ := (one_mul _).symm
      _ ≤ L * ((L : ℝ) ^ K)⁻¹ := mul_le_mul_of_nonneg_right h1 h0
  exact ⟨hσ, H ϱ₀ le_rfl N K 1 (fun _ ↦ Finset.univ) hΩ
    ((Finset.univ : Finset ι).sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)) ℂ (fun _ _ ↦ (1 : ℂ)) l.site _ hσ _
    (fun _ _ ↦ rfl) (fun _ _ ↦ True) 1 (2 * (2 * (4 * ((L : ℝ) ^ 3 * B₀ * 1) * S) + 1) / δ₀)
    1 1 (4 * ((L : ℝ) ^ 3 * B₀ * 1) * S) zero_le_one zero_le_one zero_le_one
    (fun _ _ s _ ↦ by
      simp only [norm_one, one_mul, mul_one]
      exact le_add_of_nonneg_left (Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _))
    (fun _ _ s hs ↦ absurd trivial hs) rfl (key _ hb)⟩

end LatticeGauge
