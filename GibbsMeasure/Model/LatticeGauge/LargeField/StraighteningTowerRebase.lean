/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerRebase
public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanContourFrame
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionalFormGauge

/-!
# Rebasing the straightened averages and the scalar transports

The tower over `(ℤ/L^a N)^ι` is the tower over `(ℤ/N)^ι` from the level `a` (`towerSize_add`),
read through `castLink` / `castSite`. This file carries the straightened iterates, the ordered
scalar transports and the mean-contour frame across that identification:

* `straightenedIterate_towerSize_castLink`, `straightenedIterate_congr_castLink`;
* `scalarTransport_towerSize_castSite`, `scalarTransport_congr_castLink`;
* `meanContourFrame_towerSize_castSite` (layers `j ≤ k`);
* `fderiv_comp_castLink_apply_single`: a derivative at `0` of a function of a field read through
  `castLink`, in the direction of a single link.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

/-- **The one-step straightened average reads through the cast** along `s = s'`: on the cast link,
the average at `s` is the average at `s'` of the field and the form read through `castLink`. -/
theorem straighteningStep_castLink {s s' : ℕ} (h : s = s')
    (W : LatticeLink (ι → ZMod (L * s)) ι → (Matrix n n ℂ)ˣ) (x : Form ι n (ι → ZMod (L * s)))
    (l : LatticeLink (ι → ZMod s') ι) :
    straighteningStep L s W x (castLink s' s l) =
      straighteningStep L s' (fun l' ↦ W (castLink (L * s') (L * s) l'))
        (fun l' ↦ x (castLink (L * s') (L * s) l')) l := by
  subst h
  simp only [castLink_self]

/-- **The straightened iterates over `(ℤ/L^a N)^ι` are those over `(ℤ/N)^ι` at the levels shifted
by `a`**: of the field and the form read through `castLink`, on the cast link. -/
theorem straightenedIterate_towerSize_castLink (N a m : ℕ) :
    ∀ (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) (m + k))) ι →
        (Matrix n n ℂ)ˣ)
      (x : Form ι n (ι → ZMod (towerSize L (towerSize L N a) (m + k))))
      (c : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) m)) ι),
      straightenedIterate L (towerSize L N a) m k U x c =
        straightenedIterate L N (a + m) k
          (fun l ↦ U (castLink (towerSize L N (a + m + k)) (towerSize L (towerSize L N a) (m + k))
            l))
          (fun l ↦ x (castLink (towerSize L N (a + m + k)) (towerSize L (towerSize L N a) (m + k))
            l))
          (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c)
  | 0, U, x, c => by
    change x c = x (castLink (towerSize L N (a + m)) (towerSize L (towerSize L N a) m)
      (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c))
    rw [castLink_castLink (towerSize_add L N a m).symm]
  | k + 1, U, x, c => by
    have hs : towerSize L (towerSize L N a) (m + k) = towerSize L N (a + m + k) := by
      rw [Nat.add_assoc, towerSize_add L N a (m + k)]
    refine (straightenedIterate_towerSize_castLink N a m k
      (complexBlockAverage L (towerSize L (towerSize L N a) (m + k)) U)
      (straighteningStep L (towerSize L (towerSize L N a) (m + k)) U x) c).trans ?_
    have hU := funext fun l ↦ rule_apply_castLink hs (fun M ↦ complexBlockAverage L M) U l
    have hx := funext fun l ↦ straighteningStep_castLink (L := L) hs U x l
    exact congrArg₂ (fun X Y ↦ straightenedIterate L N (a + m) k X Y
      (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c)) hU hx

/-- **The straightened iterate reads through the cast along equal level expressions**: for
`m = m'` and `k = k'`, the iterate of `(U, x)` at the link `c` is the iterate of the field and the
form read through `castLink`, at the cast link. -/
theorem straightenedIterate_congr_castLink {N m m' k k' : ℕ} (hm : m = m') (hk : k = k')
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (x : Form ι n (ι → ZMod (towerSize L N (m + k))))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    straightenedIterate L N m k U x c =
      straightenedIterate L N m' k'
        (fun l ↦ U (castLink (towerSize L N (m' + k')) (towerSize L N (m + k)) l))
        (fun l ↦ x (castLink (towerSize L N (m' + k')) (towerSize L N (m + k)) l))
        (castLink (towerSize L N m) (towerSize L N m') c) := by
  subst hm hk
  simp only [castLink_self]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- The block of a site read through the cast along `s = s'` is the cast of its block. -/
theorem castSite_torusBlockIndex {s s' : ℕ} (h : s = s') (x : ι → ZMod (L * s)) :
    castSite ι s s' (torusBlockIndex L s x) =
      torusBlockIndex L s' (castSite ι (L * s) (L * s') x) := by
  subst h
  simp only [castSite_self]

omit [Fintype n] [DecidableEq n] in
/-- **The contour factor of the scalar transport reads through the cast** along `s = s'`: the
averaged contour variable from the centre of the block of `x` to `x` is that of the field read
through `castLink`, at the cast site. -/
theorem complexContourMean_torusBlock_castSite {A : Type*} [CStarAlgebra A] {s s' : ℕ}
    (h : s = s') (U : LatticeLink (ι → ZMod (L * s)) ι → Aˣ) (x : ι → ZMod (L * s)) :
    complexContourMean (Pi.single · 1) U (torusBlockCenter L s (torusBlockIndex L s x))
        (torusBlockOffset L s x) =
      complexContourMean (Pi.single · 1) (fun l ↦ U (castLink (L * s') (L * s) l))
        (torusBlockCenter L s' (torusBlockIndex L s' (castSite ι (L * s) (L * s') x)))
        (torusBlockOffset L s' (castSite ι (L * s) (L * s') x)) := by
  subst h
  simp only [castLink_self, castSite_self]

/-- **The scalar transports over `(ℤ/L^a N)^ι` are those over `(ℤ/N)^ι` at the levels shifted by
`a`**: of the field read through `castLink`, at the cast site. -/
theorem scalarTransport_towerSize_castSite (N a m : ℕ) :
    ∀ (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) (m + k))) ι →
        (Matrix n n ℂ)ˣ) (x : ι → ZMod (towerSize L (towerSize L N a) (m + k))),
      scalarTransport L (towerSize L N a) m k U x =
        scalarTransport L N (a + m) k
          (fun l ↦ U (castLink (towerSize L N (a + m + k)) (towerSize L (towerSize L N a) (m + k))
            l))
          (castSite ι (towerSize L (towerSize L N a) (m + k)) (towerSize L N (a + m + k)) x)
  | 0, _, _ => rfl
  | k + 1, U, x => by
    have hs : towerSize L (towerSize L N a) (m + k) = towerSize L N (a + m + k) := by
      rw [Nat.add_assoc, towerSize_add L N a (m + k)]
    have h1 := scalarTransport_towerSize_castSite N a m k
      (complexBlockAverage L (towerSize L (towerSize L N a) (m + k)) U)
      (torusBlockIndex L (towerSize L (towerSize L N a) (m + k)) x)
    have hU := funext fun l ↦ rule_apply_castLink hs (fun M ↦ complexBlockAverage L M) U l
    have h2 := congrArg₂ (fun X y ↦ scalarTransport L N (a + m) k X y) hU
      (castSite_torusBlockIndex hs x)
    exact congrArg₂ (· * ·) (h1.trans h2) (complexContourMean_torusBlock_castSite hs U x)

/-- **The scalar transport reads through the cast along equal level expressions**: for `m = m'`
and `k = k'`, the transport of `U` at `x` is the transport of the field read through `castLink`,
at the cast site. -/
theorem scalarTransport_congr_castLink {N m m' k k' : ℕ} (hm : m = m') (hk : k = k')
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (x : ι → ZMod (towerSize L N (m + k))) :
    scalarTransport L N m k U x =
      scalarTransport L N m' k'
        (fun l ↦ U (castLink (towerSize L N (m' + k')) (towerSize L N (m + k)) l))
        (castSite ι (towerSize L N (m + k)) (towerSize L N (m' + k')) x) := by
  subst hm hk
  simp only [castLink_self, castSite_self]

omit [Fintype ι] [LinearOrder ι] in
/-- **The cast field of a tower over `(ℤ/L^a N)^ι` read on the shifted levels**: the field of level
`a + k` over `(ℤ/N)^ι`, read on the level `k` of the tower over `(ℤ/L^a N)^ι` and cast to the level
`k - j + (k - (k - j))`, read back on the shifted level and cast along `towerSize_add`, is the field
cast to the level `a + k - j + (a + k - (a + k - j))`. -/
theorem cast_levelFieldUnits_towerSize_castLink (N a k j : ℕ)
    (W : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → (Matrix n n ℂ)ˣ)
    (l : LatticeLink (ι → ZMod (towerSize L N (a + k - j + (a + k - (a + k - j))))) ι) :
    cast (levelFieldUnits_cast_eq L (towerSize L N a) (Nat.sub_le k j))
        (fun l' ↦ W (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l'))
        (castLink (towerSize L N (a + (k - j) + (k - (k - j))))
          (towerSize L (towerSize L N a) (k - j + (k - (k - j))))
          (castLink (towerSize L N (a + k - j + (a + k - (a + k - j))))
            (towerSize L N (a + (k - j) + (k - (k - j)))) l)) =
      cast (levelFieldUnits_cast_eq L N (Nat.sub_le (a + k) j)) W l := by
  have hC : towerSize L N (a + k - j + (a + k - (a + k - j))) = towerSize L N (a + k) :=
    congrArg (towerSize L N) (by omega)
  have hA : towerSize L N (a + (k - j) + (k - (k - j))) = towerSize L N (a + k) :=
    congrArg (towerSize L N) (by omega)
  have hP : towerSize L (towerSize L N a) k = towerSize L N (a + k) := (towerSize_add L N a k).symm
  have hB : towerSize L (towerSize L N a) (k - j + (k - (k - j))) =
      towerSize L (towerSize L N a) k :=
    congrArg (towerSize L (towerSize L N a)) (Nat.add_sub_cancel' (Nat.sub_le k j))
  rw [cast_levelFieldUnits_apply (Nat.add_sub_cancel' (Nat.sub_le k j)).symm,
    cast_levelFieldUnits_apply (by omega : a + k = a + k - j + (a + k - (a + k - j)))]
  rw [castLink_trans (hC.trans hA.symm), castLink_trans (hC.trans (hB.trans hP).symm),
    castLink_trans (hC.trans hP.symm)]

/-- **The mean-contour frame over `(ℤ/L^a N)^ι` is the one over `(ℤ/N)^ι`**: for `a + k = K` and a
layer `j ≤ k`, the frame at `x` of the field of level `K` read through `castLink` is the frame of
the field at the cast site. -/
theorem meanContourFrame_towerSize_castSite {κ : Type*} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) (N a k K : ℕ) (hK : a + k = K)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) {j : ℕ} (hj : j ≤ k)
    (x : ι → ZMod (towerSize L (towerSize L N a) k)) :
    meanContourFrame L (towerSize L N a) β hβ hcβ
        (fun l ↦ W (castLink (towerSize L (towerSize L N a) k) (towerSize L N K) l)) j x =
      meanContourFrame L N β hβ hcβ W j
        (castSite ι (towerSize L (towerSize L N a) k) (towerSize L N K) x) := by
  subst hK
  have hA : towerSize L N (a + (k - j) + (k - (k - j))) = towerSize L N (a + k) :=
    congrArg (towerSize L N) (by omega)
  have hP : towerSize L (towerSize L N a) k = towerSize L N (a + k) := (towerSize_add L N a k).symm
  have hB : towerSize L (towerSize L N a) (k - j + (k - (k - j))) =
      towerSize L (towerSize L N a) k :=
    congrArg (towerSize L (towerSize L N a)) (Nat.add_sub_cancel' (Nat.sub_le k j))
  have hT : scalarTransport L (towerSize L N a) (k - j) (k - (k - j))
        (cast (levelFieldUnits_cast_eq L (towerSize L N a) (Nat.sub_le k j))
          (fun l ↦ W (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l)))
        (castSite ι (towerSize L (towerSize L N a) k)
          (towerSize L (towerSize L N a) (k - j + (k - (k - j)))) x) =
      scalarTransport L N (a + k - j) (a + k - (a + k - j))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le (a + k) j)) W)
        (castSite ι (towerSize L N (a + k)) (towerSize L N (a + k - j + (a + k - (a + k - j))))
          (castSite ι (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) x)) := by
    rw [scalarTransport_towerSize_castSite N a (k - j) (k - (k - j))]
    refine (scalarTransport_congr_castLink (m' := a + k - j) (k' := a + k - (a + k - j))
      (by omega) (by omega) _ _).trans ?_
    refine congrArg₂ (fun X y ↦ scalarTransport L N (a + k - j) (a + k - (a + k - j)) X y)
      (funext fun l ↦ ?_) ?_
    · exact cast_levelFieldUnits_towerSize_castLink N a k j W l
    · rw [castSite_trans (hB.symm), castSite_trans (hP.trans hA.symm), castSite_trans hP]
  unfold meanContourFrame
  rw [hT]

omit [Fintype n] [DecidableEq n] in
/-- **A derivative at `0` of a function of a field read through the cast**, along `a = b`: in the
direction of a single link it is the derivative in the direction of the cast link. -/
theorem fderiv_comp_castLink_apply_single {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : ℕ}
    [NeZero a] [NeZero b] (h : a = b) (G : (LatticeLink (ι → ZMod b) ι → E) → F)
    (l : LatticeLink (ι → ZMod a) ι) (v : E) :
    fderiv 𝕜 (fun x : LatticeLink (ι → ZMod a) ι → E ↦ G (fun l' ↦ x (castLink b a l'))) 0
        (Pi.single l v) =
      fderiv 𝕜 G 0 (Pi.single (castLink a b l) v) := by
  subst h
  simp only [castLink_self]

/-- **The rows of the straightened tower over `(ℤ/L^a N)^ι` are those over `(ℤ/N)^ι`**: for
`a + k = K` and `j ≤ k`, the derivative at `0` of the straightened iterate from the level `k` to
the level `k - j` of the field of level `K` read through `castLink`, in the direction of a single
link, is the derivative of the straightened iterate from the level `K` to the level `K - j` at the
cast link, in the direction of the cast link. -/
theorem fderiv_straightenedIterate_towerSize_castLink [NeZero L] (N a k K : ℕ) [NeZero N]
    (hK : a + k = K) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) {j : ℕ}
    (hj : j ≤ k) (c : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) (k - j))) ι)
    (l : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) k)) ι) (v : tracelessSubmodule n) :
    fderiv ℂ (fun x ↦ straightenedIterate L (towerSize L N a) (k - j) (k - (k - j))
        (cast (levelFieldUnits_cast_eq L (towerSize L N a) (Nat.sub_le k j))
          (fun l' ↦ W (castLink (towerSize L (towerSize L N a) k) (towerSize L N K) l'))) x c) 0
        (Pi.single (castLink (towerSize L (towerSize L N a) k)
          (towerSize L (towerSize L N a) (k - j + (k - (k - j)))) l) v) =
      fderiv ℂ (fun x ↦ straightenedIterate L N (K - j) (K - (K - j))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) W) x
          (castLink (towerSize L (towerSize L N a) (k - j)) (towerSize L N (K - j)) c)) 0
        (Pi.single (castLink (towerSize L (towerSize L N a) k)
          (towerSize L N (K - j + (K - (K - j)))) l) v) := by
  subst hK
  have hC : towerSize L N (a + k - j + (a + k - (a + k - j))) = towerSize L N (a + k) :=
    congrArg (towerSize L N) (by omega)
  have hA : towerSize L N (a + (k - j) + (k - (k - j))) = towerSize L N (a + k) :=
    congrArg (towerSize L N) (by omega)
  have hP : towerSize L (towerSize L N a) k = towerSize L N (a + k) := (towerSize_add L N a k).symm
  have hB : towerSize L (towerSize L N a) (k - j + (k - (k - j))) =
      towerSize L (towerSize L N a) k :=
    congrArg (towerSize L (towerSize L N a)) (Nat.add_sub_cancel' (Nat.sub_le k j))
  have hc : towerSize L (towerSize L N a) (k - j) = towerSize L N (a + (k - j)) :=
    (towerSize_add L N a (k - j)).symm
  have hfun : (fun x ↦ straightenedIterate L (towerSize L N a) (k - j) (k - (k - j))
        (cast (levelFieldUnits_cast_eq L (towerSize L N a) (Nat.sub_le k j))
          (fun l' ↦ W (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l'))) x
          c) =
      fun x ↦ straightenedIterate L N (a + k - j) (a + k - (a + k - j))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le (a + k) j)) W)
        (fun l' ↦ x (castLink (towerSize L N (a + k - j + (a + k - (a + k - j))))
          (towerSize L (towerSize L N a) (k - j + (k - (k - j)))) l'))
        (castLink (towerSize L (towerSize L N a) (k - j)) (towerSize L N (a + k - j)) c) := by
    funext x
    rw [straightenedIterate_towerSize_castLink N a (k - j) (k - (k - j))]
    refine (straightenedIterate_congr_castLink (m' := a + k - j) (k' := a + k - (a + k - j))
      (by omega) (by omega) _ _ _).trans ?_
    have e1 := funext fun l ↦ cast_levelFieldUnits_towerSize_castLink (L := L) N a k j W l
    have e2 : (fun l ↦ x (castLink (towerSize L N (a + (k - j) + (k - (k - j))))
        (towerSize L (towerSize L N a) (k - j + (k - (k - j))))
        (castLink (towerSize L N (a + k - j + (a + k - (a + k - j))))
          (towerSize L N (a + (k - j) + (k - (k - j)))) l))) =
        fun l ↦ x (castLink (towerSize L N (a + k - j + (a + k - (a + k - j))))
          (towerSize L (towerSize L N a) (k - j + (k - (k - j)))) l) :=
      funext fun l ↦ by rw [castLink_trans (hC.trans hA.symm)]
    have e3 := castLink_trans (ι := ι) (c := towerSize L N (a + k - j)) hc c
    rw [e3]
    exact congrArg₂ (fun X Y ↦ straightenedIterate L N (a + k - j) (a + k - (a + k - j)) X Y
      (castLink (towerSize L (towerSize L N a) (k - j)) (towerSize L N (a + k - j)) c)) e1 e2
  rw [hfun]
  refine (fderiv_comp_castLink_apply_single (𝕜 := ℂ) (hC.trans (hB.trans hP).symm).symm
    (fun y ↦ straightenedIterate L N (a + k - j) (a + k - (a + k - j))
      (cast (levelFieldUnits_cast_eq L N (Nat.sub_le (a + k) j)) W) y
      (castLink (towerSize L (towerSize L N a) (k - j)) (towerSize L N (a + k - j)) c)) _
      v).trans ?_
  rw [castLink_trans hB.symm]

end LatticeGauge.LargeField

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.LargeField.straighteningStep_castLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straighteningStep_castLink

/-- info:
'LatticeGauge.LargeField.straightenedIterate_towerSize_castLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straightenedIterate_towerSize_castLink

/-- info:
'LatticeGauge.LargeField.straightenedIterate_congr_castLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straightenedIterate_congr_castLink

/-- info:
'LatticeGauge.LargeField.castSite_torusBlockIndex' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.castSite_torusBlockIndex

/-- info:
'LatticeGauge.LargeField.complexContourMean_torusBlock_castSite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.complexContourMean_torusBlock_castSite

/-- info:
'LatticeGauge.LargeField.scalarTransport_towerSize_castSite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.scalarTransport_towerSize_castSite

/-- info:
'LatticeGauge.LargeField.scalarTransport_congr_castLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.scalarTransport_congr_castLink

/-- info:
'LatticeGauge.LargeField.cast_levelFieldUnits_towerSize_castLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.cast_levelFieldUnits_towerSize_castLink

/-- info:
'LatticeGauge.LargeField.meanContourFrame_towerSize_castSite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.meanContourFrame_towerSize_castSite

/-- info:
'LatticeGauge.LargeField.fderiv_comp_castLink_apply_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_comp_castLink_apply_single

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_towerSize_castLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_towerSize_castLink
