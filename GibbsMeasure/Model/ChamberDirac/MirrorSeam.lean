/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Mirror
public import GibbsMeasure.Model.ChamberDirac.Gauge

/-!
# The reflected seam of a mirror

The seam of height data (`MirrorHeight.seam`, `-1` on the photon links crossing the level `h` of
the heights `φ` mod `2h`) is carried by the reflection `θ x = x - φ(x) m` to the links crossing
the level `-h ≡ h` from the other side: the half-open crossing condition `lo ≤ h < hi` of the
lifted heights of the endpoints becomes `lo < h ≤ hi`. The two differ exactly on the links with
one endpoint at height `h`, so the reflected seam is the seam times the link field of the gauge
`-1` on the photon sites at height `h` (`reflectLinkField_seam`).

## Main results

* `MirrorHeight.reflectLinkField_seam`: `θ* seam = seam · d g`, `g = -1` at height `h`.
-/

@[expose] public section

open CubicalCochain CubicalCell

namespace AffineSignedPerm

/-- **The reflected seam in integer coordinates**: a link at height `a < 2h` with step
`D ∈ {0, ± c}` (`c ∈ {1, 2}`, `c ≤ h`) ends at height `a' = a + D mod 2h`; its reflection starts
at height `-a` with step `-D`, or at height `-a'` with step `D`. The reflection crosses the level
`± h` (half-open, as in `MirrorHeight.seam`) iff the link does, up to a sign `-1` for each end of
the link at height `h`. -/
theorem reflectLinkField_seam_arith {h a a' b : ℕ} {c D D' : ℤ} (hc : c = 1 ∨ c = 2)
    (hch : c ≤ h) (ha : a < 2 * h) (hD : D = 0 ∨ D = c ∨ D = -c)
    (ha' : (a' : ℤ) = if a + D < 0 then a + D + 2 * h
      else if 2 * (h : ℤ) ≤ a + D then a + D - 2 * h else a + D)
    (hb : (b = (if a = 0 then 0 else 2 * h - a) ∧ D' = -D) ∨
      (b = (if a' = 0 then 0 else 2 * h - a') ∧ D' = D)) :
    (if ((b : ℤ) ≤ h ∧ (h : ℤ) < b + D') ∨ ((b : ℤ) + D' ≤ h ∧ (h : ℤ) < b) ∨
        ((b : ℤ) + D' ≤ -(h : ℤ) ∧ -(h : ℤ) < b) then -1 else 1 : ℤ) =
      (if ((a : ℤ) ≤ h ∧ (h : ℤ) < a + D) ∨ ((a : ℤ) + D ≤ h ∧ (h : ℤ) < a) ∨
          ((a : ℤ) + D ≤ -(h : ℤ) ∧ -(h : ℤ) < a) then -1 else 1) *
        ((if a = h then -1 else 1) * (if a' = h then -1 else 1)) := by
  rcases hD with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;> split_ifs at ha' hb <;> split_ifs <;> omega

namespace MirrorHeight

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {p : (Fin (n + 1) → ℤ) →+ X}
  (H : MirrorHeight p)

/-- **The gauge of the far level**: `-1` on the photon sites at height `h`. -/
noncomputable def levelGauge (x : X) : Circle :=
  if (H.height x).val = H.period then -1 else 1

/-- The level gauge is `± 1`, so it is its own inverse. -/
theorem levelGauge_inv (x : X) : (H.levelGauge x)⁻¹ = H.levelGauge x := by
  rw [levelGauge]
  split_ifs <;> simp

/-- The level gauge as an integer `± 1`. -/
theorem coe_levelGauge (x : X) :
    (H.levelGauge x : ℂ) = ((if (H.height x).val = H.period then -1 else 1 : ℤ) : ℂ) := by
  rw [levelGauge]
  split_ifs <;> simp

/-- **The reflection reverses the coordinates of the normal**: `s_ν m_{σ ν} = -m_ν` for the
linear part `e_ν ↦ s_ν e_{σ ν}` of the reflection, since it maps `m` to `-m`. -/
theorem sign_mul_normal_dirs (ν : Fin (n + 1)) :
    ((H.photon.toLatticeReflection.sign ν : ℤˣ) : ℤ) *
      H.normal (H.photon.toLatticeReflection.dirs ν) = -H.normal ν := by
  set θ := H.photon.toLatticeReflection
  have hRm : θ.signedPerm • H.normal = -H.normal := by
    rw [H.signedPerm_eq, SignedPerm.reflection_smul (R := ℤ)]
    simp only [Int.cast_id]
    rw [H.two_div_mul_dotProduct_self, two_smul]
    abel
  have h := congrFun hRm (θ.dirs ν)
  rw [SignedPerm.smul_apply, LatticeReflection.signedPerm_left,
    LatticeReflection.signedPerm_right, Equiv.Perm.inv_def, θ.dirs_symm_apply, θ.dirs_dirs,
    θ.sign_dirs, Pi.neg_apply, Units.smul_def, smul_eq_mul] at h
  rcases Int.units_eq_one_or (θ.sign ν) with hs | hs <;> rw [hs] at h ⊢ <;>
    simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at h ⊢ <;> linarith

/-- The height along the link `x → x + e ν` moves by `(2 / ‖m‖²) m ν`. -/
theorem height_add_single (x : X) (ν : Fin (n + 1)) :
    H.height (x + p (Pi.single ν 1)) =
      H.height x + ((2 / (H.normal ⬝ᵥ H.normal) * H.normal ν : ℤ) : ZMod _) := by
  rw [H.height_add, dotProduct_single, mul_one]

/-- The value of a reversed height: `0` at height `0`, `2h - φ(x)` otherwise. -/
theorem val_neg_height (x : X) : (-H.height x).val =
    if (H.height x).val = 0 then 0 else 2 * H.period - (H.height x).val := by
  have := H.neZero_two_mul_period
  rw [ZMod.neg_val]
  exact if_congr (ZMod.val_eq_zero _).symm rfl rfl

/-- **The height of the end of the link** `x → x + e ν`, in integer coordinates. -/
theorem val_height_add_single (x : X) (ν : Fin (n + 1)) :
    ((H.height (x + p (Pi.single ν 1))).val : ℤ) =
      if ((H.height x).val : ℤ) + 2 / (H.normal ⬝ᵥ H.normal) * H.normal ν < 0 then
        (H.height x).val + 2 / (H.normal ⬝ᵥ H.normal) * H.normal ν + 2 * H.period
      else if 2 * (H.period : ℤ) ≤
          (H.height x).val + 2 / (H.normal ⬝ᵥ H.normal) * H.normal ν then
        (H.height x).val + 2 / (H.normal ⬝ᵥ H.normal) * H.normal ν - 2 * H.period
      else (H.height x).val + 2 / (H.normal ⬝ᵥ H.normal) * H.normal ν := by
  have := H.neZero_two_mul_period
  have hb := H.two_div_mul_bounds (coord_eq_of_dotProduct_self_dvd H.normal_dvd ν)
  have hle := H.two_div_le
  have hpos := H.period_pos
  rw [H.height_add_single, intCast_val_add_intCast _ (by push_cast; omega)
    (by push_cast; omega)]
  push_cast
  rfl

/-- **The reflected seam is the seam up to a gauge transformation**:
`θ* seam = seam · d g`, with `g = -1` on the photon sites at height `h`. -/
theorem reflectLinkField_seam :
    reflectLinkField H.photon.toLatticeReflection H.seam =
      H.seam * gaugeLinkField p H.levelGauge := by
  have := H.neZero_two_mul_period
  funext b
  obtain ⟨⟨k, ν⟩, rfl⟩ := linkEquiv.surjective b
  set θ := H.photon.toLatticeReflection
  rw [reflectLinkField_linkEquiv, H.seam_zpow, Pi.mul_apply, gaugeLinkField_linkEquiv,
    H.levelGauge_inv]
  refine Circle.coe_injective ?_
  rw [Circle.coe_mul, Circle.coe_mul, H.seam_linkEquiv, H.seam_linkEquiv, H.coe_levelGauge,
    H.coe_levelGauge, ← Int.cast_mul, ← Int.cast_mul, Int.cast_inj]
  have hsm := H.sign_mul_normal_dirs ν
  -- the reflected link starts at `θ k` (height `-φ k`) or at `θ (k + e ν)` (height `-φ(k + e ν)`)
  have hb : ((H.height (θ.toFun k - if θ.sign ν = -1 then p (Pi.single (θ.dirs ν) 1)
        else 0)).val = (if (H.height k).val = 0 then 0 else 2 * H.period - (H.height k).val) ∧
        2 / (H.normal ⬝ᵥ H.normal) * H.normal (θ.dirs ν) =
          -(2 / (H.normal ⬝ᵥ H.normal) * H.normal ν)) ∨
      ((H.height (θ.toFun k - if θ.sign ν = -1 then p (Pi.single (θ.dirs ν) 1)
        else 0)).val = (if (H.height (k + p (Pi.single ν 1))).val = 0 then 0
          else 2 * H.period - (H.height (k + p (Pi.single ν 1))).val) ∧
        2 / (H.normal ⬝ᵥ H.normal) * H.normal (θ.dirs ν) =
          2 / (H.normal ⬝ᵥ H.normal) * H.normal ν) := by
    rcases Int.units_eq_one_or (θ.sign ν) with hs | hs
    · refine .inl ⟨?_, ?_⟩
      · rw [ite_eq_right (by rw [hs]; decide), sub_zero, H.height_toFun, H.val_neg_height]
      · rw [hs, Units.val_one, one_mul] at hsm
        rw [hsm, mul_neg]
    · refine .inr ⟨?_, ?_⟩
      · have hstep := θ.map_add_step k ν
        rw [hs, Units.val_neg, Units.val_one, neg_one_smul, ← sub_eq_add_neg] at hstep
        rw [ite_eq_left hs, ← hstep, H.height_toFun, H.val_neg_height]
      · rw [hs, Units.val_neg, Units.val_one, neg_one_mul, neg_inj] at hsm
        rw [hsm]
  have hD : 2 / (H.normal ⬝ᵥ H.normal) * H.normal ν = 0 ∨
      2 / (H.normal ⬝ᵥ H.normal) * H.normal ν = 2 / (H.normal ⬝ᵥ H.normal) ∨
      2 / (H.normal ⬝ᵥ H.normal) * H.normal ν = -(2 / (H.normal ⬝ᵥ H.normal)) := by
    rcases coord_eq_of_dotProduct_self_dvd H.normal_dvd ν with h | h | h <;> simp [h]
  exact reflectLinkField_seam_arith H.two_div_eq_one_or_two H.two_div_le (H.height k).val_lt hD
    (H.val_height_add_single k ν) hb

end MirrorHeight

end AffineSignedPerm
