/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerDomainNear
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerMap
public import GibbsMeasure.Model.LatticeGauge.LargeField.ScalarTransportNear
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystemGauge
public import GibbsMeasure.Model.LatticeGauge.CornerBox

/-!
# The ordered scalar transports of a block are axial transports up to one frame

On a block of side `ℓ = L^j` whose internal plaquettes are within `ε ℓ⁻²` of `1`, the ordered
scalar transports `T_U(z, x)` of T. Bałaban, CMP 99 (1985), 389, (3.19), at the averaged contour
variables of CMP 109 (1987), 249, (0.10)–(0.12), are the axial transports from the corner of the
block up to one special unitary frame `w`, within `C ε`
(`eventuallyChosenAt_exists_norm_scalarTransport_sub_mul_le_of_block`): fold the field onto the
block, put the fold in the axial gauge of the block (`exists_cornerBoxAxialGauge`), bound the
levels of its extended tower on the block by the class theorem `TowerNearIdentity`
(`eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended`), identify that tower
with the plain complex one
(`eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base`), sum the
factors (`norm_scalarTransport_cast_sub_one_le_of_eqOn_block`) and undo the gauge
(`scalarTransport_cast_gaugeTransform`). This is the field `near` of the mean-contour frame.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

section Gauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The ordered scalar transport of a gauge-transformed finest field**, read at the level `i`
of the finest level `K` written `i + (K - i)` (`scalarTransport_gaugeTransform` through the cast):
on the domain of the complex iterate, `T_{U^g}(y, x) = g(y) T_U(y, x) g(x)⋆`, `y` the iterated
block centre. -/
theorem scalarTransport_cast_gaugeTransform {K i : ℕ} (hi : i ≤ K)
    (g : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (x : ι → ZMod (towerSize L N K))
    (hx : towerIndex L N K i x = c.site)
    (hdef : complexLevelAverageDefined (Matrix n n ℂ) L N i (K - i)
      (cast (levelFieldUnits_cast_eq L N hi) U) c) :
    scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ g) U))
        (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) =
      (g (castSite ι (towerSize L N (i + (K - i))) (towerSize L N K)
          (levelEmbedN L N (i + (K - i)) i c.site)) : Matrix n n ℂ) *
        scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) U)
          (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) *
        star (g x : Matrix n n ℂ) := by
  have he : towerSize L N (i + (K - i)) = towerSize L N K := by rw [Nat.add_sub_cancel' hi]
  have hx' : c.site = towerIndex L N (i + (K - i)) i
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) := by
    have h3 := towerIndex_castSite_add_sub (L := L) (N := N) hi
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x)
    rw [castSite_castSite he.symm] at h3
    exact hx.symm.trans h3
  rw [cast_gaugeTransform he.symm, scalarTransport_gaugeTransform i (K - i) _ hx' hdef,
    cast_siteFun_apply he.symm, cast_siteFun_apply he.symm, castSite_castSite he.symm]

end Gauge

/-- **A product conjugated by unitaries, read against the conjugating pair**: if
`T' = u T v⋆` with `u, v` unitary, then `‖T - u⋆ v‖ = ‖T' - 1‖`. -/
theorem norm_sub_star_mul_eq_of_eq_mul_mul_star {E : Type*} [NormedRing E] [StarRing E]
    [CStarRing E] (u v : unitary E) {T T' : E} (h : T' = (u : E) * T * star (v : E)) :
    ‖T - star (u : E) * v‖ = ‖T' - 1‖ := by
  have hu := Unitary.star_mul_self_of_mem u.2
  have hv := Unitary.star_mul_self_of_mem v.2
  have e : T - star (u : E) * v = ((star u : unitary E) : E) * (T' - 1) * (v : E) := by
    rw [h, Unitary.coe_star]
    calc T - star (u : E) * v =
          (star (u : E) * u) * T * (star (v : E) * v) - star (u : E) * v := by
          rw [hu, hv, one_mul, mul_one]
      _ = star (u : E) * ((u : E) * T * star (v : E) - 1) * v := by noncomm_ring
  rw [e, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- **Undoing a conjugation by unitaries**: if `T' = u T v⋆` with `u, v` unitary, then
`T = u⋆ T' v`. -/
theorem eq_star_mul_mul_of_eq_mul_mul_star {E : Type*} [Monoid E] [StarMul E]
    (u v : unitary E) {T T' : E} (h : T' = (u : E) * T * star (v : E)) :
    T = star (u : E) * T' * v := by
  rw [h, show star (u : E) * ((u : E) * T * star (v : E)) * v =
      (star (u : E) * u) * T * (star (v : E) * v) by simp only [mul_assoc],
    Unitary.star_mul_self_of_mem u.2, Unitary.star_mul_self_of_mem v.2, one_mul, mul_one]

section Block

variable {n L N K : ℕ} [NeZero L] [NeZero N]

/-- **The box coordinates of a link of a block**: if both end points of `l` lie in the block of
level `K - j` with corner `c`, every coordinate of `l.site - c` is below `L^j` and the one along
`l` below `L^j - 1` (on a torus of side at least `2 L^j`). -/
theorem val_sub_lt_and_val_sub_dir_lt_of_towerIndex_eq {ι : Type*} [LinearOrder ι] {j : ℕ}
    (hjK : j ≤ K) (hM : 2 ≤ towerSize L N (K - j)) {c : ι → ZMod (towerSize L N K)}
    (hc : towerCorner L N K (K - j) (towerIndex L N K (K - j) c) = c)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (h1 : towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c)
    (h2 : towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c) :
    (∀ κ, (l.site κ - c κ).val < L ^ j) ∧ (l.site l.dir - c l.dir).val < L ^ j - 1 := by
  have hb2 := val_sub_towerCorner_lt_sub_one_of_towerIndex_eq (Nat.sub_le K j) hM l h1 h2
  rw [hc, Nat.sub_sub_self hjK] at hb2
  refine ⟨fun κ ↦ ?_, hb2⟩
  have hb1 := val_sub_towerCorner_lt_of_towerIndex_eq (Nat.sub_le K j) h1 κ
  rwa [hc, Nat.sub_sub_self hjK] at hb1

/-- **The fold of a field onto the box of a block** (`stepPullback` along `rectFold`): if the
plaquettes of the box of side `L^j` at the corner `c` of a block of level `K - j` are within `δ` of
`1` (`N ≥ 2`), the fold of `U` onto the box has every plaquette within `δ` of `1`, agrees with `U`
on the links of the block, and has the axial transports of `U` from `c` to the sites of the box. -/
theorem exists_fold_block (hN : 2 ≤ N) {o : List (Fin 4)} (ho : o.Nodup)
    (U : LevelField (Fin 4) (Fin n) L N K) {j : ℕ} (hjK : j ≤ K)
    {c : Fin 4 → ZMod (towerSize L N K)}
    (hc : towerCorner L N K (K - j) (towerIndex L N K (K - j) c) = c) {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      p.InCornerBox c (L ^ j) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ) :
    ∃ V : LevelField (Fin 4) (Fin n) L N K,
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ) ∧
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
        towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
        V l = U l) ∧
      ∀ x : Fin 4 → ZMod (towerSize L N K), (∀ κ, (x κ - c κ).val < L ^ j) →
        pathHolonomy (Pi.single · 1) V c (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) =
          pathHolonomy (Pi.single · 1) U c (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) := by
  have hL0 : 0 < L := NeZero.pos L
  have hT2 : towerSize L N K = L ^ j * towerSize L N (K - j) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjK]
  have hM2 : 2 ≤ towerSize L N (K - j) := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos hL0 _))
  have hs2 : 2 * L ^ j ≤ towerSize L N K := by
    rw [hT2, mul_comm 2]
    exact Nat.mul_le_mul_left _ hM2
  have hs0 : 0 < L ^ j := pow_pos hL0 j
  have hq : ∀ ν : Fin 4, 2 * (fun _ : Fin 4 ↦ L ^ j - 1) ν < towerSize L N K := fun ν ↦ by
    dsimp only
    omega
  have hconj (g P : Matrix.specialUnitaryGroup (Fin n) ℂ) :
      ‖((g⁻¹ * P * g : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ =
        ‖(P : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one
      (Matrix.specialUnitaryGroup.toUnitary g) (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, ← map_mul, ← map_mul, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hinv (P : Matrix.specialUnitaryGroup (Fin n) ℂ) :
      ‖((P⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ =
        ‖(P : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_sub_one (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hbox : ∀ (i' : Fin 4 → ℕ) (μ ν : Fin 4) (hμν : μ < ν), (∀ κ, i' κ ≤ L ^ j - 1) →
      i' μ < L ^ j - 1 → i' ν < L ^ j - 1 →
      (⟨c + fun κ ↦ (i' κ : ZMod (towerSize L N K)), μ, ν, hμν⟩ :
        LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4)).InCornerBox c (L ^ j) := by
    intro i' μ ν hμν hi' hμ hν
    refine ⟨fun κ ↦ ⟨i' κ, by have := hi' κ; omega⟩, rfl, ?_, ?_⟩
    · change i' μ + 1 < L ^ j
      omega
    · change i' ν + 1 < L ^ j
      omega
  have hVU : ∀ (i' : Fin 4 → ℕ) (μ : Fin 4), (∀ κ, i' κ ≤ L ^ j - 1) → i' μ < L ^ j - 1 →
      stepPullback (Pi.single · 1) (rectFold c fun _ ↦ L ^ j - 1)
        (rectFoldSign c fun _ ↦ L ^ j - 1) U
          ⟨c + fun κ ↦ (i' κ : ZMod (towerSize L N K)), μ⟩ =
        U ⟨c + fun κ ↦ (i' κ : ZMod (towerSize L N K)), μ⟩ := fun i' μ hi' hμ ↦
    (stepPullback_of_eq_one U (rectFoldSign_add_natCast hq hi' hμ)).trans
      (congrArg (fun x ↦ U ⟨x, μ⟩) (rectFold_add_natCast hq hi'))
  refine ⟨stepPullback (Pi.single · 1) (rectFold c fun _ ↦ L ^ j - 1)
    (rectFoldSign c fun _ ↦ L ^ j - 1) U, fun p ↦ ?_, fun l h1 h2 ↦ ?_, fun x hx ↦ ?_⟩
  · rcases plaquetteHolonomy_foldRect (a := c) hq U p with
      hp | ⟨i', g, hi', h1, h2, hp | hp⟩
    · rw [hp, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      exact hδ
    · rw [hp, hconj]
      exact hU _ (hbox i' _ _ _ hi' h1 h2)
    · rw [hp, hconj, hinv]
      exact hU _ (hbox i' _ _ _ hi' h1 h2)
  · obtain ⟨hb1, hb2⟩ := val_sub_lt_and_val_sub_dir_lt_of_towerIndex_eq hjK hM2 hc l h1 h2
    have hl : l = ⟨c + fun κ ↦ (((l.site κ - c κ).val : ℕ) : ZMod (towerSize L N K)), l.dir⟩ :=
      LatticeLink.ext (funext fun κ ↦ by simp) rfl
    rw [hl]
    exact hVU (fun κ ↦ (l.site κ - c κ).val) l.dir (fun κ ↦ Nat.le_sub_one_of_lt (hb1 κ)) hb2
  · refine pathHolonomy_congr fun l hl ↦ ?_
    have hl' : l ∈ pathLinks (Pi.single · 1)
        (c + ∑ κ, (0 : Fin 4 → ℤ) κ • (Pi.single κ 1 : Fin 4 → ZMod (towerSize L N K)))
        (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) := by
      rw [show c + ∑ κ, (0 : Fin 4 → ℤ) κ • (Pi.single κ 1 : Fin 4 → ZMod (towerSize L N K)) = c
        by simp]
      exact hl
    obtain ⟨q, hq', hqd, hsite⟩ := exists_eq_of_mem_pathLinks_axialWord ho (p := 0)
      (fun κ ↦ by simp) (fun _ _ ↦ rfl) hl'
    have hq0 : ∀ κ, 0 ≤ q κ ∧ q κ ≤ (((x κ - c κ).val : ℕ) : ℤ) := fun κ ↦ by
      have h1 := hq' κ
      simp only [Int.natCast_nonneg, min_eq_left, max_eq_right] at h1
      exact h1
    have hqd' : q l.dir + 1 ≤ (((x l.dir - c l.dir).val : ℕ) : ℤ) := by
      simpa only [Int.natCast_nonneg, max_eq_right] using hqd
    have hsite' : l.site = c + fun κ ↦ (((q κ).toNat : ℕ) : ZMod (towerSize L N K)) := by
      rw [hsite]
      funext ν
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
        smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [zsmul_one, ← Int.cast_natCast, Int.toNat_of_nonneg (hq0 ν).1]
    have hl₀ : l = ⟨c + fun κ ↦ (((q κ).toNat : ℕ) : ZMod (towerSize L N K)), l.dir⟩ :=
      LatticeLink.ext hsite' rfl
    rw [hl₀]
    refine hVU (fun κ ↦ (q κ).toNat) l.dir (fun κ ↦ ?_) ?_
    · have h1 := hq0 κ
      have h2 := hx κ
      omega
    · have h1 := hq0 l.dir
      have h2 := hx l.dir
      omega

/-- **The axial gauge of the box of a block** (`exists_cornerBoxAxialGauge` in `SU(n)`): if every
plaquette of `V` is within `δ` of `1` (`N ≥ 2`), there is a special unitary gauge `u` with
`u c = 1` such that the axial transport of `V` from `c` to every site `x` of the box is `u x`,
every plaquette of the transformed field is within `δ` of `1`, and every link of the block of the
transformed field is within `d L^j δ` of `1`. -/
theorem exists_axialGauge_block (hN : 2 ≤ N) {o : List (Fin 4)} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (V : LevelField (Fin 4) (Fin n) L N K) {j : ℕ} (hjK : j ≤ K)
    {c : Fin 4 → ZMod (towerSize L N K)}
    (hc : towerCorner L N K (K - j) (towerIndex L N K (K - j) c) = c) {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ) :
    ∃ u : (Fin 4 → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup (Fin n) ℂ, u c = 1 ∧
      (∀ x : Fin 4 → ZMod (towerSize L N K), (∀ κ, (x κ - c κ).val < L ^ j) →
        pathHolonomy (Pi.single · 1) V c (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) =
          u x) ∧
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) p :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ) ∧
      ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
        towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
        ‖((Matrix.specialUnitaryGroup.toUnitary
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V l) :
            unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
          Fintype.card (Fin 4) * (L : ℝ) ^ j * δ := by
  have hL0 : 0 < L := NeZero.pos L
  have hT2 : towerSize L N K = L ^ j * towerSize L N (K - j) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjK]
  have hM2 : 2 ≤ towerSize L N (K - j) := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos hL0 _))
  have hsK : L ^ j ≤ towerSize L N K := by
    rw [hT2]
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨u, hu1, hu⟩ := exists_cornerBoxAxialGauge (G := Matrix.specialUnitaryGroup (Fin n) ℂ)
    ho ho' hsK c V
  have hconj (g P : Matrix.specialUnitaryGroup (Fin n) ℂ) :
      ‖((g⁻¹ * P * g : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ =
        ‖(P : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one
      (Matrix.specialUnitaryGroup.toUnitary g) (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, ← map_mul, ← map_mul, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hV' : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) p :
          Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ := by
    intro p
    rw [plaquetteHolonomy_gaugeTransform]
    have e := hconj (u p.site)⁻¹ (plaquetteHolonomy (Pi.single · 1) V p)
    rw [inv_inv] at e
    rw [e]
    exact hV p
  refine ⟨u, hu1, fun x hx ↦ ?_, hV', fun l h1 h2 ↦ ?_⟩
  · have hxs : cornerBoxSite c (fun κ ↦ (⟨(x κ - c κ).val, hx κ⟩ : Fin (L ^ j))) = x := by
      funext κ
      simp [cornerBoxSite]
    have e := (hu fun κ ↦ ⟨(x κ - c κ).val, hx κ⟩).symm.trans
      (cornerBoxTransport_gaugeTransform ho ho' u V c fun κ ↦ ⟨(x κ - c κ).val, hx κ⟩)
    rw [hu1, one_mul, hxs] at e
    exact mul_inv_eq_one.1 e.symm
  obtain ⟨hb1, hb2⟩ := val_sub_lt_and_val_sub_dir_lt_of_towerIndex_eq hjK hM2 hc l h1 h2
  have hT1 : ∀ i' : Fin 4 → Fin (L ^ j),
      cornerBoxTransport o (Matrix.specialUnitaryGroup.toUnitary ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) c i' = 1 := by
    intro i'
    have e := congrArg Matrix.specialUnitaryGroup.toUnitary (hu i')
    rw [map_one] at e
    unfold cornerBoxTransport at e ⊢
    rw [← map_pathHolonomy]
    exact e
  have hP : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      p.InCornerBox c (L ^ j) →
      ‖((plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) p :
          unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ := by
    intro p _
    have he : plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) p =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) p) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
        map_pathHolonomy]
    rw [he, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact hV' p
  have h := norm_sub_one_le_of_cornerBoxTransport_eq_one (A := Matrix (Fin n) (Fin n) ℂ) ho ho'
    hP hδ hT1 (fun κ ↦ ⟨(l.site κ - c κ).val, hb1 κ⟩) (μ := l.dir)
    (by change (l.site l.dir - c l.dir).val + 1 < L ^ j; omega)
  have hcs : cornerBoxSite c (fun κ ↦ (⟨(l.site κ - c κ).val, hb1 κ⟩ : Fin (L ^ j))) =
      l.site := by
    funext κ
    simp [cornerBoxSite]
  rw [hcs] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end Block

/-- **The level bounds of a block sum to the scale of the block**: for `L ≥ 2`, `j ≤ K`,
`a = ε L^{-2j}` and `δ_t = L^{K-t} d L^j a + c₁ L^{2(K-t)} a` on the levels `K - j < t ≤ K`,
every `δ_t` and the sum of the `δ_t` are at most `(d + c₁) ε`. -/
theorem levelBound_le_and_sum_le {L : ℕ} (hL : 2 ≤ L) {K j : ℕ} (hjK : j ≤ K) {d c₁ ε : ℝ}
    (hd : 0 ≤ d) (hc₁ : 0 ≤ c₁) (hε : 0 ≤ ε) :
    (∀ t, K - j < t → t ≤ K →
      0 ≤ (L : ℝ) ^ (K - t) * (d * (L : ℝ) ^ j * (ε / (L : ℝ) ^ (2 * j))) +
        c₁ * ((L : ℝ) ^ (2 * (K - t)) * (ε / (L : ℝ) ^ (2 * j))) ∧
      (L : ℝ) ^ (K - t) * (d * (L : ℝ) ^ j * (ε / (L : ℝ) ^ (2 * j))) +
        c₁ * ((L : ℝ) ^ (2 * (K - t)) * (ε / (L : ℝ) ^ (2 * j))) ≤ (d + c₁) * ε) ∧
    ∑ t ∈ Ioc (K - j) K, ((L : ℝ) ^ (K - t) * (d * (L : ℝ) ^ j * (ε / (L : ℝ) ^ (2 * j))) +
        c₁ * ((L : ℝ) ^ (2 * (K - t)) * (ε / (L : ℝ) ^ (2 * j)))) ≤ (d + c₁) * ε := by
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  have ha0 : 0 ≤ ε / (L : ℝ) ^ (2 * j) := div_nonneg hε (by positivity)
  have hLa : (L : ℝ) ^ (2 * j) * (ε / (L : ℝ) ^ (2 * j)) = ε := mul_div_cancel₀ ε (by positivity)
  have hLL : (L : ℝ) ^ (2 * j) = (L : ℝ) ^ j * (L : ℝ) ^ j := by rw [two_mul, pow_add]
  have hX0 : 0 ≤ d * (L : ℝ) ^ j * (ε / (L : ℝ) ^ (2 * j)) := mul_nonneg (by positivity) ha0
  have hend : (L : ℝ) ^ j * (d * (L : ℝ) ^ j * (ε / (L : ℝ) ^ (2 * j))) +
      c₁ * ((L : ℝ) ^ (2 * j) * (ε / (L : ℝ) ^ (2 * j))) = (d + c₁) * ε := by
    calc _ = (d + c₁) * ((L : ℝ) ^ (2 * j) * (ε / (L : ℝ) ^ (2 * j))) := by
          rw [hLL]
          ring
      _ = (d + c₁) * ε := by rw [hLa]
  refine ⟨fun t ht htK ↦ ⟨add_nonneg (mul_nonneg (by positivity) hX0)
    (mul_nonneg hc₁ (mul_nonneg (by positivity) ha0)), ?_⟩, ?_⟩
  · have hp1 : (L : ℝ) ^ (K - t) ≤ (L : ℝ) ^ j := pow_le_pow_right₀ hL1 (by omega)
    have hp2 : (L : ℝ) ^ (2 * (K - t)) ≤ (L : ℝ) ^ (2 * j) := pow_le_pow_right₀ hL1 (by omega)
    rw [← hend]
    exact add_le_add (mul_le_mul_of_nonneg_right hp1 hX0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp2 ha0) hc₁)
  have hgeo : ∀ m : ℕ, 2 ≤ m → ∑ t ∈ Ioc (K - j) K, m ^ (K - t) < m ^ j := by
    intro m hm
    have e : ∑ t ∈ Ioc (K - j) K, m ^ (K - t) = ∑ s ∈ range j, m ^ s := by
      refine Finset.sum_nbij' (fun t ↦ K - t) (fun s ↦ K - s) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro t ht
        simp only [mem_Ioc, mem_range] at ht ⊢
        omega
      · intro s hs
        simp only [mem_Ioc, mem_range] at hs ⊢
        omega
      · intro t ht
        simp only [mem_Ioc] at ht
        omega
      · intro s hs
        simp only [mem_range] at hs
        omega
    rw [e]
    exact Nat.geomSum_lt hm fun k hk ↦ mem_range.1 hk
  have hsum1 : ∑ t ∈ Ioc (K - j) K, (L : ℝ) ^ (K - t) ≤ (L : ℝ) ^ j := by
    exact_mod_cast (hgeo L hL).le
  have hsum2 : ∑ t ∈ Ioc (K - j) K, (L : ℝ) ^ (2 * (K - t)) ≤ (L : ℝ) ^ (2 * j) := by
    have h2 := (hgeo (L ^ 2) (by nlinarith)).le
    simp only [← pow_mul] at h2
    exact_mod_cast h2
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← hend]
  exact add_le_add (mul_le_mul_of_nonneg_right hsum1 hX0)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum2 ha0) hc₁)

/-- **The ordered scalar transports of a block are axial transports up to one frame** (the field
`near` of the mean-contour frame on one block): far enough along the order of choice, for `L ≥ 2`
there are `C ≥ 0` and `ε₁ > 0` such that on every torus with `N ≥ 2`, for every axial order `o`,
special unitary field `U`, block of side `L^j` with corner `c` (`j ≤ K`) and `0 ≤ ε ≤ ε₁`: if the
plaquettes of the box of the block are within `ε L^{-2j}` of `1`, there is `w ∈ SU(n)` with
`T_U(z, x)` unitary and `‖T_U(z, x) - w U(Γ_{c,x})‖ ≤ C ε` at every site `x` of the block,
`Γ_{c,x}` the axial contour from `c` in the order `o`. -/
theorem eventuallyChosenAt_exists_norm_scalarTransport_sub_mul_le_of_block (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ C ε₁ : ℝ, 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (j : ℕ), j ≤ K →
      ∀ c : Fin 4 → ZMod (towerSize L N K),
        towerCorner L N K (K - j) (towerIndex L N K (K - j) c) = c →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        p.InCornerBox c (L ^ j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ ε / (L : ℝ) ^ (2 * j)) →
      ∃ w : Matrix.specialUnitaryGroup (Fin n) ℂ, ∀ x : Fin 4 → ZMod (towerSize L N K),
        towerIndex L N K (K - j) x = towerIndex L N K (K - j) c →
        scalarTransport L N (K - j) (K - (K - j))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
            (castSite (Fin 4) (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) x) ∈
          unitary (Matrix (Fin n) (Fin n) ℂ) ∧
        ‖scalarTransport L N (K - j) (K - (K - j))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
            (castSite (Fin 4) (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) x) -
          (w : Matrix (Fin n) (Fin n) ℂ) *
            ((pathHolonomy (Pi.single · 1) U c
              (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ≤ C * ε := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine ((((eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended n).and
    (eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base n)).and
      (eventuallyChosenAt_complexLevelAverageDefined_of_base n)).and Hpos).mono
        fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨c₀, c₁, hc₀, hc₁, hT⟩ := @h.1.1.1 hinst hL
  have hεv : 0 < εᵥ := h.2
  have hd0 : (0 : ℝ) ≤ Fintype.card (Fin 4) := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (Fintype.card (Fin 4) * L : ℝ) := by positivity
  obtain ⟨DB, hDB⟩ : ∃ DB : ℝ, DB = (Fintype.card (Fin 4) * L : ℝ) * (Fintype.card (Fin 4) + c₁) :=
    ⟨_, rfl⟩
  have hDB0 : 0 ≤ DB := by rw [hDB]; exact mul_nonneg hD0 (add_nonneg hd0 hc₁)
  refine ⟨66 * DB, min εᵥ (1 / ((c₀ + 1) * (DB + 1) * 160)), by positivity,
    lt_min hεv (by positivity), ?_⟩
  intro N K _ hN o ho ho' U j hjK c hc ε hε0 hε hU
  -- the regime
  have hε1 : ε ≤ εᵥ := hε.trans (min_le_left _ _)
  have hε2 : ε * ((c₀ + 1) * (DB + 1) * 160) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hε.trans (min_le_right _ _))
  have hcε : c₀ * ε ≤ 1 := by
    have hP1 : c₀ ≤ (c₀ + 1) * (DB + 1) * 160 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ c₀ + 1 by linarith) hDB0]
    calc c₀ * ε ≤ ((c₀ + 1) * (DB + 1) * 160) * ε := mul_le_mul_of_nonneg_right hP1 hε0
      _ = ε * ((c₀ + 1) * (DB + 1) * 160) := mul_comm _ _
      _ ≤ 1 := hε2
  have hDBε : DB * ε ≤ 1 / 160 := by
    have hP2 : 160 * DB ≤ (c₀ + 1) * (DB + 1) * 160 := by nlinarith [mul_nonneg hc₀ hDB0]
    have : 160 * DB * ε ≤ 1 := by
      calc 160 * DB * ε ≤ ((c₀ + 1) * (DB + 1) * 160) * ε := mul_le_mul_of_nonneg_right hP2 hε0
        _ = ε * ((c₀ + 1) * (DB + 1) * 160) := mul_comm _ _
        _ ≤ 1 := hε2
    linarith
  have hL0 : 0 < L := NeZero.pos L
  have ha0 : 0 ≤ ε / (L : ℝ) ^ (2 * j) := div_nonneg hε0 (by positivity)
  have hLa : (L : ℝ) ^ (2 * j) * (ε / (L : ℝ) ^ (2 * j)) = ε := mul_div_cancel₀ ε (by positivity)
  -- the fold onto the box, its axial gauge, and the levels of the extended tower on the block
  obtain ⟨V, hV, hVU, hpath⟩ := exists_fold_block hN ho U hjK hc ha0 hU
  obtain ⟨u, -, hVx, hV', hfine⟩ := exists_axialGauge_block hN ho ho' V hjK hc ha0 hV
  have hlev := hT N K (by have := Nat.mul_le_mul hL hN; omega)
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) c j hjK
    (ε / (L : ℝ) ^ (2 * j)) ha0 (by rw [hLa]; exact hcε)
    (fun p _ ↦ by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact hV' p) hfine
  have hbase : ∀ W : LevelField (Fin 4) (Fin n) L N K,
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ ε / (L : ℝ) ^ (2 * j)) →
      ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ / (L : ℝ) ^ (2 * (K - (K - j))) := by
    intro W hW p
    rw [Nat.sub_sub_self hjK]
    exact (hW p).trans (div_le_div_of_nonneg_right hε1 (by positivity))
  have hid := @h.1.1.2 hinst hL N K (K - j) _ hN
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) (hbase _ hV')
  -- the level bounds and their sum
  obtain ⟨hδle, hsum⟩ := levelBound_le_and_sum_le hL hjK hd0 hc₁ hε0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, δ = fun t ↦ (L : ℝ) ^ (K - t) *
      (Fintype.card (Fin 4) * (L : ℝ) ^ j * (ε / (L : ℝ) ^ (2 * j))) +
        c₁ * ((L : ℝ) ^ (2 * (K - t)) * (ε / (L : ℝ) ^ (2 * j))) := ⟨_, rfl⟩
  have hδ160 : ∀ t, K - j < t → t ≤ K →
      0 ≤ δ t ∧ (Fintype.card (Fin 4) * L : ℝ) * δ t ≤ 1 / 160 := by
    intro t ht htK
    obtain ⟨h0, h1⟩ := hδle t ht htK
    rw [hδdef]
    refine ⟨h0, ?_⟩
    calc (Fintype.card (Fin 4) * L : ℝ) * _ ≤
          (Fintype.card (Fin 4) * L : ℝ) * ((Fintype.card (Fin 4) + c₁) * ε) :=
          mul_le_mul_of_nonneg_left h1 hD0
      _ = DB * ε := by rw [hDB]; ring
      _ ≤ 1 / 160 := hDBε
  have hfca : ∀ t, K - j < t → t ≤ K →
      ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N t)) (Fin 4),
      towerIndex L N t (K - j) l.site = towerIndex L N K (K - j) c →
      towerIndex L N t (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
      ‖(finestComplexAverage L N K t (Unitary.toUnits ∘
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) l :
            Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ t ∧
        ‖(↑(finestComplexAverage L N K t (Unitary.toUnits ∘
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) l)⁻¹ :
            Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ t := by
    intro t ht htK l h1 h2
    have hb := (hlev t ht htK l h1 h2).trans_eq (congrFun hδdef t).symm
    have e := congrFun (hid t ht.le htK) l
    simp only [Function.comp_apply] at e
    rw [← e]
    refine ⟨hb, ?_⟩
    rw [← map_inv]
    exact (CStarRing.norm_coe_unitary_inv_sub_one _).trans_le hb
  -- the exponential bound
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (Fintype.card (Fin 4) * L : ℝ) * ∑ t ∈ Ioc (K - j) K, δ t :=
    ⟨_, rfl⟩
  have hXle : X ≤ DB * ε := by
    rw [hX, hδdef]
    calc (Fintype.card (Fin 4) * L : ℝ) * _ ≤
          (Fintype.card (Fin 4) * L : ℝ) * ((Fintype.card (Fin 4) + c₁) * ε) :=
          mul_le_mul_of_nonneg_left hsum hD0
      _ = DB * ε := by rw [hDB]; ring
  have hXnn : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg hD0 (Finset.sum_nonneg fun t ht ↦ (hδ160 t (mem_Ioc.1 ht).1
      (mem_Ioc.1 ht).2).1)
  have hexp : Real.exp (33 * X) - 1 ≤ 66 * DB * ε := by
    have h2 := Real.abs_exp_sub_one_le (x := 33 * X)
      (by rw [abs_of_nonneg (show (0 : ℝ) ≤ 33 * X by linarith)]; linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ Real.exp (33 * X) - 1 by
        linarith [Real.add_one_le_exp (33 * X)]),
      abs_of_nonneg (show (0 : ℝ) ≤ 33 * X by linarith)] at h2
    linarith
  -- the frame
  have hdefV := @h.1.2 hinst hL N K (K - j) _ hN V (hbase _ hV) (K - j) (Nat.sub_le K j) le_rfl
    (⟨towerIndex L N K (K - j) c, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j))) (Fin 4))
  refine ⟨(u (castSite (Fin 4) (towerSize L N (K - j + (K - (K - j)))) (towerSize L N K)
    (levelEmbedN L N (K - j + (K - (K - j))) (K - j) (towerIndex L N K (K - j) c))))⁻¹,
    fun x hx ↦ ?_⟩
  have hxb : ∀ κ, (x κ - c κ).val < L ^ j := fun κ ↦ by
    have h1 := val_sub_towerCorner_lt_of_towerIndex_eq (Nat.sub_le K j) hx κ
    rwa [hc, Nat.sub_sub_self hjK] at h1
  have hTUV := scalarTransport_cast_eq_of_eqOn_block L N (Nat.sub_le K j)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V)
    (towerIndex L N K (K - j) c) (fun l h1 h2 ↦ congrArg (fun g ↦
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g)) (hVU l h1 h2).symm) x hx
  have hVV' : (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary ∘ u))
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V) :=
    map_gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary) u V
  have hcov := scalarTransport_cast_gaugeTransform (Nat.sub_le K j)
    (Matrix.specialUnitaryGroup.toUnitary ∘ u)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V)
    ⟨towerIndex L N K (K - j) c, 0⟩ x hx hdefV
  rw [← hVV'] at hcov
  have hnear := norm_scalarTransport_cast_sub_one_le_of_eqOn_block L N (Nat.sub_le K j)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
    (towerIndex L N K (K - j) c) (fun _ _ _ ↦ rfl) δ hδ160 hfca x hx
  rw [← hX] at hnear
  have hTV'u := scalarTransport_cast_mem_unitary_of_eqOn_block L N (Nat.sub_le K j)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
    (towerIndex L N K (K - j) c) (fun _ _ _ ↦ rfl) (fun t ht htK l ↦ by
      have e := congrFun (hid t ht.le htK) l
      simp only [Function.comp_apply] at e
      rw [← e]
      exact (Matrix.specialUnitaryGroup.toUnitary _).2) x hx
  refine ⟨?_, ?_⟩
  · rw [hTUV, eq_star_mul_mul_of_eq_mul_mul_star _ _ hcov]
    exact mul_mem (mul_mem (Unitary.star_mem (SetLike.coe_mem _)) hTV'u) (SetLike.coe_mem _)
  rw [hTUV, ← hpath x hxb, hVx x hxb]
  have hw : (((u (castSite (Fin 4) (towerSize L N (K - j + (K - (K - j)))) (towerSize L N K)
      (levelEmbedN L N (K - j + (K - (K - j))) (K - j) (towerIndex L N K (K - j) c))))⁻¹ :
        Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      star ((Matrix.specialUnitaryGroup.toUnitary (u (castSite (Fin 4)
        (towerSize L N (K - j + (K - (K - j)))) (towerSize L N K)
        (levelEmbedN L N (K - j + (K - (K - j))) (K - j) (towerIndex L N K (K - j) c)))) :
          unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Matrix.specialUnitaryGroup.coe_toUnitary, map_inv, ← Unitary.star_eq_inv,
      Unitary.coe_star]
  rw [hw, ← Matrix.specialUnitaryGroup.coe_toUnitary (u x)]
  refine (le_of_eq (norm_sub_star_mul_eq_of_eq_mul_mul_star _ _ hcov)).trans ?_
  exact hnear.trans hexp


end LatticeGauge

/-- info:
'LatticeGauge.scalarTransport_cast_gaugeTransform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.scalarTransport_cast_gaugeTransform

/-- info:
'LatticeGauge.norm_sub_star_mul_eq_of_eq_mul_mul_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sub_star_mul_eq_of_eq_mul_mul_star

/-- info:
'LatticeGauge.eq_star_mul_mul_of_eq_mul_mul_star' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_star_mul_mul_of_eq_mul_mul_star

/-- info:
'LatticeGauge.val_sub_lt_and_val_sub_dir_lt_of_towerIndex_eq' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.val_sub_lt_and_val_sub_dir_lt_of_towerIndex_eq

/-- info:
'LatticeGauge.exists_fold_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fold_block

/-- info:
'LatticeGauge.exists_axialGauge_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_axialGauge_block

/-- info:
'LatticeGauge.levelBound_le_and_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelBound_le_and_sum_le

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_norm_scalarTransport_sub_mul_le_of_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_exists_norm_scalarTransport_sub_mul_le_of_block
