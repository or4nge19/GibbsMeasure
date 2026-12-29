/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransportInstances
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Faithful

/-!
# At the flat background the average of gauge transformations reads no contour

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 98 (1985), 17, §C, (78)–(80) (extract): the average of a gauge transformation `v` on
the block of `z` with centre `y` is
`ṽ(z) = v(y) exp (∑_{n, Γ} w_{n, Γ} log (v(y)⁻¹ V(Γ) v(y + n) V(Γ)⁻¹))`, the weights over the
offsets `n` of the block and a choice of contours `F_n` from `y` to `y + n`. (78) has one contour
per site; the sum over a contour choice is the carrier's form. At the flat background `V = 1` the
transport `V(Γ)` is `1`, so the summand reads the contour `Γ` only through its end point `y + n`,
the same for every contour of the choice. Hence:

* `relTransport_one_of_mem_contourFamily`: at `V = 1` the relative transport along a contour of the
  family of `n` from `x` is `v(x)⁻¹ v(x + n)`;
* `gaugeTransformAverageLog_one_eq_sum`: at `V = 1` the averaged logarithm is
  `∑_n L^{-d} log (v(y)⁻¹ v(y + n))`, for every contour choice (`IsContourChoice`);
* the average does not depend on the contour choice at `V = 1`, on one step
  (`gaugeTransformAverageLog_one_eq_of_isContourChoice`,
  `gaugeTransformAverage_one_eq_of_isContourChoice`) and on every level of the tower
  (`levelGaugeTransformAverage_one_eq_of_isContourChoice`,
  `finestGaugeTransformAverage_one_eq_of_isContourChoice`): one axial word per offset (the average
  of CMP 98, at which CMP 99a Theorem 4 is stated) and the contour family (the average of CMP 109
  (0.4)) give the same averages of gauge transformations at the flat background;
* **over a covariant block transport `W`**
  (`sum_localLog_transport_relative_one_eq_gaugeTransformAverageLog`): with `W(V)(y, x)` in the
  place of `V(Γ_{y,x})`, the same average at `V = 1` for every transport with the two-sided gauge
  covariance `W(V^u)(y, x) = u(y) W(V)(y, x) u(x)⁻¹`: the covariance at a constant gauge makes
  `W(1)(y, x)` central. The transport to the centre (`W(V)(y, y) = 1`) is not used. The averaged
  contour variable CMP 109 (0.11) is such a transport
  (`sum_localLog_specialUnitaryContourLieMean_relative_one_eq`);
* **the constraints CMP 99a (1.29) at `U₀ = 1`**
  (`LargeField.forall_finestGaugeTransformAverage_one_iff_isAveragedGaugeConstraint`,
  `IsBlockAverage.forall_finestGaugeTransformAverage_one_iff_isAveragedGaugeConstraint`): for every
  family of one-step averages that fixes the flat field, every member of `IsBlockAverage` in
  particular, and every two contour choices, the constraints with the backgrounds of `U₀ = 1` at
  that family are the constraints `IsAveragedGaugeConstraint` of the carrier at `U₀ = 1`. Of
  the class only `map_one` is used. CMP 109 (PDF p. 254) says that an axiomatization of the
  averages by a list of essential properties is possible and gives none; `IsBlockAverage` is the
  carrier's list.

**Weaker than the print, said first.** The flat background only: at a non-trivial background the
contour enters through `V(Γ)`, and the averages of the contour choices are not compared here. The
constraints (1.29) are compared, not the axial gauge of the field, which reads the averages of the
field.
-/

@[expose] public section

open Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### One step -/

section OneStep

variable {F F' : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**At `V = 1` the relative transport reads the contour through its end point** (CMP 98 (78)):
along a contour of the family of the offset `n` from `x`, `v(x)⁻¹ V(Γ) v(x + n) V(Γ)⁻¹` is
`v(x)⁻¹ v(x + n)`. -/
theorem relTransport_one_of_mem_contourFamily {M : ℕ} (v : (ι → ZMod M) → Aˣ)
    (x : ι → ZMod M) {n : ι → ℤ} {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
    relTransport (Pi.single · 1) (1 : LatticeLink (ι → ZMod M) ι → Aˣ) v x Γ =
      (v x)⁻¹ * v (x + fun ν ↦ (n ν : ZMod M)) := by
  rw [relTransport, pathHolonomy_one, pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one]
  simp only [mul_one, inv_one]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The averaged logarithm of a gauge transformation at `V = 1`** (CMP 98 (78)): for every choice of
contours (one axial word per offset, the average of CMP 98, at which CMP 99a Theorem 4 is stated;
or the contour family, the average of CMP 109 (0.4)), it is `∑_n L^{-d} log (v(y)⁻¹ v(y + n))`
over the offsets `n` of the block, `y` its centre. -/
theorem gaugeTransformAverageLog_one_eq_sum (hF : IsContourChoice F)
    (v : (ι → ZMod (L * N)) → Aˣ) (z : ι → ZMod N) :
    gaugeTransformAverageLog F L N 1 v z =
      ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A (((v (torusBlockCenter L N z))⁻¹ *
          v (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))) : Aˣ) : A) := by
  unfold gaugeTransformAverageLog contourAverage
  refine Finset.sum_congr rfl fun q _ ↦ congrArg _ ?_
  beta_reduce
  have hc : (#(F q) : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (hF q).1).ne'
  have hterm : ∀ Γ ∈ F q, ((#(F q) : ℝ))⁻¹ • localLog ℂ A ((relTransport (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) v (torusBlockCenter L N z) Γ : Aˣ) : A) =
      ((#(F q) : ℝ))⁻¹ • localLog ℂ A (((v (torusBlockCenter L N z))⁻¹ *
        v (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))) : Aˣ) : A) := fun Γ hΓ ↦ by
    rw [relTransport_one_of_mem_contourFamily v _ ((hF q).2 hΓ)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM at the flat field `V = 1`, for every unit-valued `v` and every two contour choices
(`IsContourChoice`: for each offset a non-empty set of axial words of that offset, equal weights).
The independence holds term by term: at `V = 1` the transport along every contour is `1` and the
summand is `log (v(y)⁻¹ v(y + n))` for every contour of the offset. CMP 98 (78) (PDF p. 30) has ONE
contour `Γ_{y,x}` per site; the sum over a set of contours is the carrier's form. Nothing is said at
a background other than `1`. **At `V = 1` the averaged logarithm does not depend on the contour
choice** (CMP 98 (78)): two choices of contours give the same averaged logarithm of every gauge
transformation. -/
theorem gaugeTransformAverageLog_one_eq_of_isContourChoice (hF : IsContourChoice F)
    (hF' : IsContourChoice F') (v : (ι → ZMod (L * N)) → Aˣ) (z : ι → ZMod N) :
    gaugeTransformAverageLog F L N 1 v z = gaugeTransformAverageLog F' L N 1 v z := by
  rw [gaugeTransformAverageLog_one_eq_sum hF, gaugeTransformAverageLog_one_eq_sum hF']

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM at the flat field `V = 1`, for every unit-valued `v` and every two contour choices
(`IsContourChoice`: for each offset a non-empty set of axial words of that offset, equal weights).
The independence holds term by term: at `V = 1` the transport along every contour is `1` and the
summand is `log (v(y)⁻¹ v(y + n))` for every contour of the offset. CMP 98 (78) (PDF p. 30) has ONE
contour `Γ_{y,x}` per site; the sum over a set of contours is the carrier's form. Nothing is said at
a background other than `1`. **At `V = 1` the average of a gauge transformation does not depend on
the contour choice** (CMP 98 (78)). -/
theorem gaugeTransformAverage_one_eq_of_isContourChoice (hF : IsContourChoice F)
    (hF' : IsContourChoice F') :
    gaugeTransformAverage F L N (1 : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) =
      gaugeTransformAverage F' L N 1 := by
  funext v z
  rw [gaugeTransformAverage, gaugeTransformAverage,
    gaugeTransformAverageLog_one_eq_of_isContourChoice hF hF' v z]

end OneStep

/-! ### The levels of the tower -/

section Tower

variable {F F' : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM at the flat field `V = 1`, for every unit-valued `v` and every two contour choices
(`IsContourChoice`: for each offset a non-empty set of axial words of that offset, equal weights).
The independence holds term by term: at `V = 1` the transport along every contour is `1` and the
summand is `log (v(y)⁻¹ v(y + n))` for every contour of the offset. CMP 98 (78) (PDF p. 30) has ONE
contour `Γ_{y,x}` per site; the sum over a set of contours is the carrier's form. Nothing is said at
a background other than `1`. **At the flat backgrounds the averages between two levels do not depend
on the contour choice** (CMP 98 (79)–(80)). -/
theorem levelGaugeTransformAverage_one_eq_of_isContourChoice (hF : IsContourChoice F)
    (hF' : IsContourChoice F') (i : ℕ) :
    ∀ k, levelGaugeTransformAverage F L N
        (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) i k =
      levelGaugeTransformAverage F' L N
        (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) i k
  | 0 => rfl
  | k + 1 => by
    funext v
    rw [levelGaugeTransformAverage_succ, levelGaugeTransformAverage_succ,
      levelGaugeTransformAverage_one_eq_of_isContourChoice hF hF' i k]
    exact congrArg (levelGaugeTransformAverage F' L N
        (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) i k)
      (congrFun (gaugeTransformAverage_one_eq_of_isContourChoice (N := towerSize L N (i + k))
        hF hF') v)

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM at the flat field `V = 1`, for every unit-valued `v` and every two contour choices
(`IsContourChoice`: for each offset a non-empty set of axial words of that offset, equal weights).
The independence holds term by term: at `V = 1` the transport along every contour is `1` and the
summand is `log (v(y)⁻¹ v(y + n))` for every contour of the offset. CMP 98 (78) (PDF p. 30) has ONE
contour `Γ_{y,x}` per site; the sum over a set of contours is the carrier's form. Nothing is said at
a background other than `1`. **At the flat backgrounds the averages of a gauge transformation of the
finest level do not depend on the contour choice**, on every level (CMP 98 (78)–(80)). -/
theorem finestGaugeTransformAverage_one_eq_of_isContourChoice (hF : IsContourChoice F)
    (hF' : IsContourChoice F') (K i : ℕ) :
    finestGaugeTransformAverage F L N K
        (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) i =
      finestGaugeTransformAverage F' L N K
        (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) i := by
  funext v
  unfold finestGaugeTransformAverage
  split_ifs with h
  · rw [levelGaugeTransformAverage_one_eq_of_isContourChoice hF hF' i]
  · rfl

end Tower

/-! ### Over a covariant block transport -/

section Transport

variable {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ} {G : Type*} [Group G]

omit [Fintype ι] in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**A covariant block transport at the flat field is central**: if `W(V^u)(y, x) =
u(y) W(V)(y, x) u(x)⁻¹` for every gauge `u` (`y` the centre of the block of `x`), then `W(1)(y, x)`
commutes with every element (the covariance at a constant gauge, which fixes the flat field). -/
theorem commute_transport_one_of_gaugeTransform {M : ℕ}
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (hT2 : ∀ (u : (ι → ZMod (L * M)) → G) (V : LatticeLink (ι → ZMod (L * M)) ι → G)
      (x : ι → ZMod (L * M)),
      T (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) x =
        u (torusBlockCenter L M (torusBlockIndex L M x)) * T V x * (u x)⁻¹)
    (x : ι → ZMod (L * M)) (g : G) : Commute (T 1 x) g := by
  have h1 : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (fun _ ↦ g) (1 : LatticeLink (ι → ZMod (L * M)) ι → G) = 1 := by
    funext l
    simp [gaugeTransform]
  have h := hT2 (fun _ ↦ g) 1 x
  rw [h1] at h
  calc T 1 x * g = g * T 1 x * g⁻¹ * g := by rw [← h]
    _ = g * T 1 x := by group

omit [Fintype ι] in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The relative transport of a gauge transformation over a covariant block transport, at the flat
field** (CMP 98 (78) with `W(1)(y, x)` in the place of `V(Γ_{y,x})`):
`v(y)⁻¹ W(1)(y, x) v(x) W(1)(y, x)⁻¹ = v(y)⁻¹ v(x)`, the transport being central
(`commute_transport_one_of_gaugeTransform`). -/
theorem transport_one_relative_eq {M : ℕ}
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (hT2 : ∀ (u : (ι → ZMod (L * M)) → G) (V : LatticeLink (ι → ZMod (L * M)) ι → G)
      (x : ι → ZMod (L * M)),
      T (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) x =
        u (torusBlockCenter L M (torusBlockIndex L M x)) * T V x * (u x)⁻¹)
    (v : (ι → ZMod (L * M)) → G) (y x : ι → ZMod (L * M)) :
    (v y)⁻¹ * T 1 x * v x * (T 1 x)⁻¹ = (v y)⁻¹ * v x := by
  rw [mul_assoc ((v y)⁻¹), (commute_transport_one_of_gaugeTransform T hT2 x (v x)).eq,
    ← mul_assoc, mul_inv_cancel_right]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM at `V = 1`, for every group `G`, every `φ`, every transport with the two-sided covariance
for all gauges and all fields (the only hypothesis on `T`; `T(·)(y, y) = 1` is not used), every
contour choice and every `G`-valued `v`. The covariance at a constant gauge makes `T(1)(y, x)`
central in `G`. At the axial word and at the averaged contour variable CMP 109 (0.11),
`T(1)(y, x) = 1` (`pathHolonomy_one`, `specialUnitaryContourLieMean_one`) and the identity is term
by term; no datum with `T(1)(y, x) ≠ 1` is shown here. The left side is CMP 98 (78) (PDF p. 30) with
`T(1)(y, x)` in the place of `V₀(Γ_{y,x})`, written out. No average of fields, no slice and nothing
of CMP 98 (106) is in the statement. **The average of gauge transformations over a covariant block
transport, at `V = 1`** (CMP 98 (78) with a transport `W(V)(y, x)` in the place of `V(Γ_{y,x})`):
for a transport `T` with values in a group `G`, mapped to the units by `φ`, with the two-sided gauge
covariance `T(V^u)(x) = u(y) T(V)(x) u(x)⁻¹` (`y` the centre of the block of `x`; the transport to
the centre is not used), the averaged logarithm
`∑_n L^{-d} log φ (v(y)⁻¹ T(1)(y + n) v(y + n) T(1)(y + n)⁻¹)` is the averaged logarithm of `φ ∘ v`
at `V = 1` for every contour choice. -/
theorem sum_localLog_transport_relative_one_eq_gaugeTransformAverageLog (φ : G →* Aˣ)
    (T : (LatticeLink (ι → ZMod (L * N)) ι → G) → (ι → ZMod (L * N)) → G)
    (hT2 : ∀ (u : (ι → ZMod (L * N)) → G) (V : LatticeLink (ι → ZMod (L * N)) ι → G)
      (x : ι → ZMod (L * N)),
      T (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) x =
        u (torusBlockCenter L N (torusBlockIndex L N x)) * T V x * (u x)⁻¹)
    (hF : IsContourChoice F) (v : (ι → ZMod (L * N)) → G) (z : ι → ZMod N) :
    ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A ((φ ((v (torusBlockCenter L N z))⁻¹ *
          T 1 (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))) *
          v (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))) *
          (T 1 (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))))⁻¹) : Aˣ) : A) =
      gaugeTransformAverageLog F L N 1 (fun x ↦ φ (v x)) z := by
  rw [gaugeTransformAverageLog_one_eq_sum hF]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [transport_one_relative_eq T hT2, map_mul, map_inv]

end Transport

/-! ### The averaged contour variable (0.11) -/

section Mean

variable {n : Type*} [Fintype n] [DecidableEq n] {F : (ι → ℤ) → Finset (List (ι × Bool))}
  {L N : ℕ} [NeZero L] [NeZero N]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM at `V = 1`, for every group `G`, every `φ`, every transport with the two-sided covariance
for all gauges and all fields (the only hypothesis on `T`; `T(·)(y, y) = 1` is not used), every
contour choice and every `G`-valued `v`. The covariance at a constant gauge makes `T(1)(y, x)`
central in `G`. At the axial word and at the averaged contour variable CMP 109 (0.11),
`T(1)(y, x) = 1` (`pathHolonomy_one`, `specialUnitaryContourLieMean_one`) and the identity is term
by term; no datum with `T(1)(y, x) ≠ 1` is shown here. The left side is CMP 98 (78) (PDF p. 30) with
`T(1)(y, x)` in the place of `V₀(Γ_{y,x})`, written out. No average of fields, no slice and nothing
of CMP 98 (106) is in the statement. **The average of gauge transformations over the averaged
contour variable (0.11), at `V = 1`**: it is the averaged logarithm of the carrier's average of
gauge transformations at `V = 1`, for every contour choice (`transport_one_relative_eq` with the
two-sided covariance `specialUnitaryContourLieMean_torusBlockOffset_gaugeTransform`; the transport
to the centre is not used). -/
theorem sum_localLog_specialUnitaryContourLieMean_relative_one_eq (hF : IsContourChoice F)
    (v : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) (z : ι → ZMod N) :
    ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ (Matrix n n ℂ) ((Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
          ((v (torusBlockCenter L N z))⁻¹ *
            specialUnitaryContourLieMean 1
              (torusBlockCenter L N (torusBlockIndex L N
                (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N)))))
              (torusBlockOffset L N (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N)))) *
            v (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))) *
            (specialUnitaryContourLieMean 1
              (torusBlockCenter L N (torusBlockIndex L N
                (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N)))))
              (torusBlockOffset L N
                (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N)))))⁻¹)) :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      gaugeTransformAverageLog F L N 1
        (fun x ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (v x))) z := by
  rw [gaugeTransformAverageLog_one_eq_sum hF]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [transport_one_relative_eq
    (fun U x ↦ specialUnitaryContourLieMean U (torusBlockCenter L N (torusBlockIndex L N x))
      (torusBlockOffset L N x))
    (fun u U x ↦ specialUnitaryContourLieMean_torusBlockOffset_gaugeTransform u U x) v]
  simp only [map_mul, map_inv]

end Mean

/-! ### The constraints (1.29) at the flat background -/

section Constraint

open LargeField

variable {n : Type*} [Fintype n] [DecidableEq n] {F F' : (ι → ℤ) → Finset (List (ι × Bool))}
  {L N K : ℕ}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM at `U₀ = 1`: for every family `A` of maps of level fields with `A j 1 = 1` (no other
property; in the second statement the one-step maps of a member of `IsBlockAverage`, of which only
`map_one` is used), every two contour choices, every family `Ω` of finite sets and every unit-valued
`v`, the conditions `(R₀v)‾^j(y) = 1` on the level sites with the backgrounds the `A`-averages of
`1` and the contours `F` are the carrier's `IsAveragedGaugeConstraint F′ Ω 1 v`. The backgrounds on
both sides are the constant `1`. The constraints on the gauge are compared, not the gauge condition
of the field; nothing is said at `U₀ ≠ 1`. CMP 109 (PDF p. 254) says that an axiomatization of the
averages by a list of essential properties is possible and gives none; `IsBlockAverage` is the
carrier's list. **At `U₀ = 1` the constraints (1.29) do not depend on the average nor on the contour
choice** (CMP 99a (1.29), CMP 98 (78)–(80)): for every family `A` of one-step averages that fixes
the flat field (`A j 1 = 1`), the averages of `U₀ = 1` by `A` are `1` on every level; so the
constraints with those backgrounds and the contours `F` are the carrier's constraints
`IsAveragedGaugeConstraint` (backgrounds of the average CMP 109 (0.4)) with the contours `F'`, at
`U₀ = 1`. Of the averages only `A j 1 = 1` is used. -/
theorem LargeField.forall_finestGaugeTransformAverage_one_iff_isAveragedGaugeConstraint
    (hF : IsContourChoice F) (hF' : IsContourChoice F')
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      finestGaugeTransformAverage F L N K
        (fun j (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) ↦ Unitary.toUnits
          (Matrix.specialUnitaryGroup.toUnitary
            (finestAverage L N j (1 : LevelField ι n L N K) l A)))
        i v y = 1) ↔
      IsAveragedGaugeConstraint F' Ω 1 v := by
  have hb : (fun j (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) ↦ Unitary.toUnits
      (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N j (1 : LevelField ι n L N K) l A))) =
      fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ) := by
    funext j l
    rw [finestAverage_one_of_map_one hA, map_one, map_one]
    rfl
  have hb' : finestBackground L N (1 : LevelField ι n L N K) =
      fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ) := by
    funext j l
    rw [finestBackground, finestAverage_one_apply, map_one, map_one]
    rfl
  have key : ∀ i y, finestGaugeTransformAverage F L N K
      (fun j (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) ↦ Unitary.toUnits
        (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N j (1 : LevelField ι n L N K) l A)))
      i v y = finestGaugeTransformAverage F' L N K
        (finestBackground L N (1 : LevelField ι n L N K)) i v y := by
    intro i y
    rw [hb, hb', finestGaugeTransformAverage_one_eq_of_isContourChoice hF hF']
  simp only [IsAveragedGaugeConstraint, key]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM at `U₀ = 1`: for every family `A` of maps of level fields with `A j 1 = 1` (no other
property; in the second statement the one-step maps of a member of `IsBlockAverage`, of which only
`map_one` is used), every two contour choices, every family `Ω` of finite sets and every unit-valued
`v`, the conditions `(R₀v)‾^j(y) = 1` on the level sites with the backgrounds the `A`-averages of
`1` and the contours `F` are the carrier's `IsAveragedGaugeConstraint F′ Ω 1 v`. The backgrounds on
both sides are the constant `1`. The constraints on the gauge are compared, not the gauge condition
of the field; nothing is said at `U₀ ≠ 1`. CMP 109 (PDF p. 254) says that an axiomatization of the
averages by a list of essential properties is possible and gives none; `IsBlockAverage` is the
carrier's list. **At `U₀ = 1` the constraints (1.29) are the same for every member of
`IsBlockAverage`** and every contour choice
(`LargeField.forall_finestGaugeTransformAverage_one_iff_isAveragedGaugeConstraint` at the one-step
maps of the member, by `map_one`; no other field of the class is used). `IsBlockAverage` is the
carrier's reading of a list of properties that CMP 109 (p. 254) announces and does not print. -/
theorem IsBlockAverage.forall_finestGaugeTransformAverage_one_iff_isAveragedGaugeConstraint
    {M₀ : ℕ} [NeZero L] [NeZero N]
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hF : IsContourChoice F) (hF' : IsContourChoice F')
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      finestGaugeTransformAverage F L N K
        (fun j (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) ↦ Unitary.toUnits
          (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N j (1 : LevelField ι n L N K) l
            fun j ↦ 𝓐 (towerSize L N j))))
        i v y = 1) ↔
      IsAveragedGaugeConstraint F' Ω 1 v :=
  LargeField.forall_finestGaugeTransformAverage_one_iff_isAveragedGaugeConstraint hF hF'
    (fun j ↦ h𝓐.map_one (towerSize L N j)) Ω v

end Constraint

end LatticeGauge
