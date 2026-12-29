/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockCoercive
public import GibbsMeasure.Model.LatticeGauge.Abelian.AverageTransfer
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScale
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerLinear

/-!
# The gauge transfer through `k` double-contour averages

The carrier's average of `k` steps is the iterated double-contour average `iterBlockAverage L N k`
on `(ℤ/towerSize L N k)^ι`; it is `k` straight-line averages minus a coarse gradient
(`iterBlockAverage_eq_iterLineAverage_sub_gradient`), and `k` straight-line averages are the one
straight-line average of side `L^k` (`iterLineAverage_eq_torusLineAverage_pow`). Read on
`(ℤ/L^k N)^ι` (`iterBlockAveragePow`, `iterContourPotentialPow`, through `towerSize_eq`):

  `Q_W X = Q_line X - ∇ (P X)` (`iterBlockAveragePow_eq`), `Q_line` of side `L^k`.

* **Gauge covariance** (`iterBlockAveragePow_gradient`), for odd `L`: `Q_W (∇χ) = ∇ (χ ∘ c)`, `c`
  the centres of the blocks of side `L^k`, since the iterated centres are those centres
  (`val_iterCentre`: `(c_k z)_ν = L^k z_ν + ⌊L^k / 2⌋`; `siteCast_iterCentre`).
* **The transfer** `T = 1 + ∇ E P` (`iterContourTransfer`), `E` the centre interpolation of side
  `L^k` (`centreInterp`), intertwines the averages, `Q_W T = Q_line`
  (`iterBlockAveragePow_iterContourTransfer`), and preserves the curl
  (`curl_iterContourTransfer`). Hence `T H` is a right inverse of `Q_W` and `T 𝔊` has values in
  `ker Q_W`, `H`, `𝔊` the Landau minimiser and the constrained Green function of `Q_line`.
* **Locality, uniformly in `k`**: if `|X| ≤ M` on the links within `2 (d + 1)(L^k - 1)` of the
  centre of `z`, then `|P X (z)| ≤ 2 d (L^k - 1) M` (`abs_iterContourPotential_le`,
  `abs_iterContourPotentialPow_le`), by induction on the levels from the locality of one contour
  potential (`abs_contourPotential_le`) and of the straight-line average
  (`abs_torusLineAverage_apply_le`). So `T` keeps every coarse decay
  (`abs_iterContourTransfer_apply_le`), and `T H`, `T 𝔊` have the bounds of `H`, `𝔊`:
  `|(T H)(l, c)| ≤ B ℓ⁻¹ e^{-δ d(⌊l⌋, c)}`
  (`exists_abs_iterContourTransfer_mul_constrainedMinimizer_apply_le`) and
  `|(T 𝔊 f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m` for `f` in the block `z'`
  (`exists_abs_iterContourTransfer_mul_one_sub_mulVec_le_of_block`), `ℓ = L^k`.

**Parity.** The double-contour average is that of CMP 109 (0.4): contours from the centre of the
block. CMP 109 (0.1)–(0.3) takes `L` odd, cubes of order `k` centred at points of the coarser
lattice; the centre of a cube of side `L^k` is then a site of the fine lattice and is the iterated
centre (`val_iterCentre`). For even `L` the iterated centre is not the centre of the block of side
`L^k` (`L = 2`, `k = 2`: offset `3`, not `2`). The corner blocks of CMP 95 (1.6) and CMP 98 (2)
are defined for every `L`, but CMP 95 (1.8) averages over one axial contour from the corner, a
different average. So `Odd L` here is CMP 109's hypothesis.

## References

* T. Bałaban, CMP 109 (1987), (0.1)–(0.4); CMP 95 (1984), (1.6)–(1.8), (1.16)–(1.18).
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The straight-line average is local -/

section Line

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straight-line average reads the links near the centre**: if `|X| ≤ M` on the links
within `(d + 1) L` of the centre of the block of `c`, then `|Q X (c)| ≤ L M`. -/
theorem abs_torusLineAverage_apply_le {X : LatticeLink (ι → ZMod (L * N)) ι → ℝ} {M : ℝ}
    (c : LatticeLink (ι → ZMod N) ι)
    (hX : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist (torusBlockCenter L N c.site) l.site ≤ Fintype.card ι * L + L → |X l| ≤ M) :
    |torusLineAverage L N X c| ≤ L * M := by
  have he : torusLineAverage L N X c =
      ∑ l, LinearMap.toMatrix' (torusLineAverage (ι := ι) L N) c l * X l := by
    rw [← LinearMap.toMatrix'_mulVec, mulVec, dotProduct]
  rw [he]
  calc |∑ l, LinearMap.toMatrix' (torusLineAverage (ι := ι) L N) c l * X l|
      ≤ ∑ l, |LinearMap.toMatrix' (torusLineAverage (ι := ι) L N) c l * X l| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, LinearMap.toMatrix' (torusLineAverage (ι := ι) L N) c l * M := by
        refine sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (toMatrix'_torusLineAverage_apply_nonneg c l)]
        by_cases h0 : LinearMap.toMatrix' (torusLineAverage (ι := ι) L N) c l = 0
        · rw [h0, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left
          (hX l (torusDist_le_of_toMatrix'_torusLineAverage_apply_ne_zero h0))
          (toMatrix'_torusLineAverage_apply_nonneg c l)
    _ = L * M := by rw [← sum_mul, sum_toMatrix'_torusLineAverage_apply_row]

end Line

/-! ### Contour potentials are local -/

section Potential

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The contour potential of `k` steps is local**, uniformly in `k`: if `|X| ≤ M` on the links
within `2 (d + 1)(L^k - 1)` of the iterated centre of `z`, then
`|iterContourPotential X (z)| ≤ 2 d (L^k - 1) M`. -/
theorem abs_iterContourPotential_le (hL : 2 ≤ L) (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (z : ι → ZMod N)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      torusDist l.site (iterCentre L N k z) ≤ 2 * (Fintype.card ι + 1) * ((L : ℝ) ^ k - 1) →
        |X l| ≤ M) :
    |iterContourPotential L N k X z| ≤ 2 * Fintype.card ι * ((L : ℝ) ^ k - 1) * M := by
  induction k generalizing M with
  | zero =>
    have h0 : iterContourPotential L N 0 X z = 0 := rfl
    rw [h0, abs_zero]
    simp
  | succ k ih =>
    set d : ℝ := (Fintype.card ι : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ (by linarith)
    have hLk1 : (L : ℝ) ^ (k + 1) = L * (L : ℝ) ^ k := by ring
    set c := iterCentre L N k z
    have hc : iterCentre L N (k + 1) z = torusBlockCenter L (towerSize L N k) c := rfl
    change |iterContourPotential L N k (torusLineAverage L (towerSize L N k) X) z +
        contourPotential L (towerSize L N k) X c| ≤ _
    -- the finest contour potential
    have hLL : (L : ℝ) ≤ L * (L : ℝ) ^ k := le_mul_of_one_le_right (by positivity) hLk
    have hR : d * L ≤ 2 * (d + 1) * ((L : ℝ) ^ (k + 1) - 1) := by
      rw [hLk1]
      nlinarith [mul_le_mul_of_nonneg_left hLL (by positivity : (0 : ℝ) ≤ 2 * (d + 1)),
        mul_nonneg hd (by linarith : (0 : ℝ) ≤ L - 2)]
    have h1 : |contourPotential L (towerSize L N k) X c| ≤ d * L * M := by
      refine abs_contourPotential_le hM c fun l hl ↦ hX l ?_
      rw [hc]
      exact hl.trans hR
    -- the coarser potentials of the line average
    have h2 : |iterContourPotential L N k (torusLineAverage L (towerSize L N k) X) z| ≤
        2 * d * ((L : ℝ) ^ k - 1) * (L * M) := by
      refine ih (torusLineAverage L (towerSize L N k) X) (by positivity) fun l' hl' ↦ ?_
      refine abs_torusLineAverage_apply_le l' fun l hl ↦ hX l ?_
      have hcen := LatticeGauge.torusDist_torusBlockCenter_le (L := L) l'.site c
      have htri := torusDist_triangle l.site (torusBlockCenter L (towerSize L N k) l'.site)
        (torusBlockCenter L (towerSize L N k) c)
      rw [torusDist_comm] at hl
      rw [hc, hLk1]
      have : (L : ℝ) * torusDist l'.site c ≤ L * (2 * (d + 1) * ((L : ℝ) ^ k - 1)) :=
        mul_le_mul_of_nonneg_left hl' (by positivity)
      have hdd : ((Fintype.card ι : ℕ) : ℝ) = d := rfl
      rw [hdd] at hl
      have hfin : d * L + L + L * (2 * (d + 1) * ((L : ℝ) ^ k - 1)) ≤
          2 * (d + 1) * (L * (L : ℝ) ^ k - 1) := by
        have e : 2 * (d + 1) * (L * (L : ℝ) ^ k - 1) -
            (d * L + L + L * (2 * (d + 1) * ((L : ℝ) ^ k - 1))) = (d + 1) * (L - 2) := by ring
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) (by linarith : (0 : ℝ) ≤ L - 2)]
      calc torusDist l.site (torusBlockCenter L (towerSize L N k) c)
          ≤ torusDist l.site (torusBlockCenter L (towerSize L N k) l'.site) +
            torusDist (torusBlockCenter L (towerSize L N k) l'.site)
              (torusBlockCenter L (towerSize L N k) c) := htri
        _ ≤ (d * L + L) + L * (2 * (d + 1) * ((L : ℝ) ^ k - 1)) :=
            add_le_add hl (hcen.trans this)
        _ ≤ _ := hfin
    calc |iterContourPotential L N k (torusLineAverage L (towerSize L N k) X) z +
          contourPotential L (towerSize L N k) X c|
        ≤ 2 * d * ((L : ℝ) ^ k - 1) * (L * M) + d * L * M :=
          (abs_add_le _ _).trans (add_le_add h2 h1)
      _ ≤ 2 * d * ((L : ℝ) ^ (k + 1) - 1) * M := by
          rw [hLk1]
          nlinarith [mul_nonneg hd hM]

end Potential

/-! ### Relabelling the side of the torus -/

section Cast

variable {M M' : ℕ}

omit [Fintype ι] [LinearOrder ι] in
theorem val_siteCast (h : M = M') (x : ι → ZMod M) (ν : ι) : (siteCast h x ν).val = (x ν).val := by
  subst h
  rw [siteCast_rfl]

omit [Fintype ι] [LinearOrder ι] in
theorem siteTransport_symm_apply (h : M = M') (χ : (ι → ZMod M') → ℝ) (x : ι → ZMod M) :
    siteTransport h.symm χ x = χ (siteCast h x) := by
  subst h
  rw [siteTransport_self, siteCast_rfl]

omit [Fintype ι] [LinearOrder ι] in
theorem linkTransport_symm_apply (h : M = M') (X : LatticeLink (ι → ZMod M') ι → ℝ)
    (l : LatticeLink (ι → ZMod M) ι) :
    linkTransport h.symm X l = X ⟨siteCast h l.site, l.dir⟩ := by
  subst h
  rw [linkTransport_self, siteCast_rfl]

end Cast

/-! ### The iterated centres -/

section Centre

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **The iterated centres are the centres of the blocks of side `L^k`**, for odd `L` (CMP 109
(0.1)–(0.3): centred cubes, `L` odd): `(c_k z)_ν = L^k z_ν + ⌊L^k / 2⌋`. -/
theorem val_iterCentre (hLo : Odd L) (k : ℕ) (z : ι → ZMod N) (ν : ι) :
    (iterCentre L N k z ν).val = L ^ k * (z ν).val + L ^ k / 2 := by
  -- for odd `a`, `b`: `a ⌊b/2⌋ + ⌊a/2⌋ = ⌊a b / 2⌋`
  have hodd : ∀ {a b : ℕ}, Odd a → Odd b → a * (b / 2) + a / 2 = a * b / 2 := by
    rintro a b ⟨r, rfl⟩ ⟨s, rfl⟩
    have h1 : (2 * s + 1) / 2 = s := by omega
    have h2 : (2 * r + 1) / 2 = r := by omega
    have h3 : (2 * r + 1) * (2 * s + 1) = 2 * (2 * r * s + r + s) + 1 := by ring
    rw [h1, h2, h3, show (2 * (2 * r * s + r + s) + 1) / 2 = 2 * r * s + r + s by omega]
    ring
  induction k with
  | zero => simp [iterCentre]
  | succ k ih =>
    change (torusBlockCenter L (towerSize L N k) (iterCentre L N k z) ν).val = _
    rw [val_torusBlockCenter, ih, mul_add, ← mul_assoc, ← pow_succ',
      add_assoc, hodd hLo hLo.pow, ← pow_succ']

omit [Fintype ι] [LinearOrder ι] in
/-- The iterated centre, read on `(ℤ/L^k N)^ι`, is the centre of the block of side `L^k`. -/
theorem siteCast_iterCentre (hLo : Odd L) (k : ℕ) (z : ι → ZMod N) :
    siteCast (towerSize_eq (L := L) (N := N) k) (iterCentre L N k z) =
      torusBlockCenter (L ^ k) N z := by
  funext ν
  apply ZMod.val_injective
  rw [val_siteCast, val_iterCentre hLo, val_torusBlockCenter]

end Centre

/-! ### The carrier's average of `k` steps on `(ℤ/L^k N)^ι` -/

section Pow

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The contour potential of `k` steps as a linear map** (`iterContourPotentialₗ_apply`). -/
noncomputable def iterContourPotentialₗ : (k : ℕ) →
    (LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) →ₗ[ℝ] (ι → ZMod N) → ℝ
  | 0 => 0
  | k + 1 => (iterContourPotentialₗ k).comp (torusLineAverage L (towerSize L N k)) +
      (LinearMap.funLeft ℝ ℝ (iterCentre L N k)).comp (contourPotentialₗ L (towerSize L N k))

omit [NeZero L] [NeZero N] in
theorem iterContourPotentialₗ_apply (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    iterContourPotentialₗ L N k X = iterContourPotential L N k X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterContourPotentialₗ L N k (torusLineAverage L (towerSize L N k) X) +
        contourPotential L (towerSize L N k) X ∘ iterCentre L N k =
      iterContourPotential L N k (torusLineAverage L (towerSize L N k) X) +
        contourPotential L (towerSize L N k) X ∘ iterCentre L N k
    rw [ih]

variable (L N) in
/-- **The carrier's average of `k` steps read on `(ℤ/L^k N)^ι`**: `iterBlockAverage` after the
relabelling `towerSize L N k = L^k N`. -/
noncomputable def iterBlockAveragePow (k : ℕ) :
    (LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod N) ι → ℝ :=
  (iterBlockAverage L N k).comp (linkTransport (towerSize_eq k).symm).toLinearMap

variable (L N) in
/-- **The contour potential of `k` steps read on `(ℤ/L^k N)^ι`.** -/
noncomputable def iterContourPotentialPow (k : ℕ) :
    (LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) →ₗ[ℝ] (ι → ZMod N) → ℝ :=
  (iterContourPotentialₗ L N k).comp (linkTransport (towerSize_eq k).symm).toLinearMap

omit [NeZero L] [NeZero N] in
theorem iterContourPotentialPow_apply (k : ℕ) (X : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) :
    iterContourPotentialPow L N k X =
      iterContourPotential L N k (linkTransport (towerSize_eq k).symm X) :=
  iterContourPotentialₗ_apply k _

/-- **`k` double-contour averages are the straight-line average of side `L^k` up to a coarse
gradient**: `Q_W X = Q_line X - ∇ (P X)`. -/
theorem iterBlockAveragePow_eq (k : ℕ) (X : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) :
    iterBlockAveragePow L N k X =
      torusLineAverage (L ^ k) N X -
        gradient (Pi.single · 1) (iterContourPotentialPow L N k X) := by
  change iterBlockAverage L N k (linkTransport (towerSize_eq k).symm X) = _
  rw [iterBlockAverage_eq_iterLineAverage_sub_gradient, iterLineAverage_eq_torusLineAverage_pow,
    linkTransport_linkTransport, linkTransport_self, iterContourPotentialPow_apply]

/-- **`k` double-contour averages of a gradient** are the gradient of its values at the centres
of the blocks of side `L^k`, for odd `L`: `Q_W (∇χ) = ∇ (χ ∘ centres)`. -/
theorem iterBlockAveragePow_gradient (hLo : Odd L) (k : ℕ) (χ : (ι → ZMod (L ^ k * N)) → ℝ) :
    iterBlockAveragePow L N k (gradient (Pi.single · 1) χ) =
      gradient (Pi.single · 1) (χ ∘ torusBlockCenter (L ^ k) N) := by
  change iterBlockAverage L N k (linkTransport (towerSize_eq k).symm (gradient _ χ)) = _
  rw [← gradient_siteTransport (towerSize_eq k).symm, iterBlockAverage_gradient]
  congr 1
  funext z
  rw [Function.comp_apply, siteTransport_symm_apply (towerSize_eq k), siteCast_iterCentre hLo,
    Function.comp_apply]

/-- **The contour potential of `k` steps is local**, uniformly in `k`: if `|X| ≤ M` on the links
within `2 (d + 1)(L^k - 1)` of the centre of the block of side `L^k` of `z`, then
`|P X (z)| ≤ 2 d (L^k - 1) M`. -/
theorem abs_iterContourPotentialPow_le (hL : 2 ≤ L) (hLo : Odd L) (k : ℕ)
    (X : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (z : ι → ZMod N)
    (hX : ∀ l : LatticeLink (ι → ZMod (L ^ k * N)) ι,
      torusDist l.site (torusBlockCenter (L ^ k) N z) ≤
        2 * (Fintype.card ι + 1) * ((L : ℝ) ^ k - 1) → |X l| ≤ M) :
    |iterContourPotentialPow L N k X z| ≤ 2 * Fintype.card ι * ((L : ℝ) ^ k - 1) * M := by
  rw [iterContourPotentialPow_apply]
  refine abs_iterContourPotential_le hL k _ hM z fun l hl ↦ ?_
  rw [linkTransport_symm_apply (towerSize_eq k)]
  refine hX _ ?_
  rwa [← torusDist_siteCast (towerSize_eq k), siteCast_iterCentre hLo] at hl

end Pow

/-! ### The gauge transfer of `k` steps -/

section Transfer

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The gauge transfer of `k` steps** `T A = A + ∇ (E (P A))` from the straight-line average of
side `L^k` to the carrier's average of `k` steps, `E` the centre interpolation of side `L^k`. -/
noncomputable def iterContourTransfer (k : ℕ) :
    (LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ :=
  LinearMap.id + (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι) (Pi.single · 1)).comp
    ((centreInterp (L ^ k) N).comp (iterContourPotentialPow L N k))

omit [NeZero L] [NeZero N] in
theorem iterContourTransfer_apply (k : ℕ) (A : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) :
    iterContourTransfer L N k A =
      A + gradient (Pi.single · 1) (centreInterp (L ^ k) N (iterContourPotentialPow L N k A)) :=
  rfl

/-- **The transfer intertwines the averages**: `Q_W (T A) = Q_line A`, for odd `L`. -/
theorem iterBlockAveragePow_iterContourTransfer (hLo : Odd L) (k : ℕ)
    (A : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) :
    iterBlockAveragePow L N k (iterContourTransfer L N k A) = torusLineAverage (L ^ k) N A := by
  have hc : (centreInterp (L ^ k) N (iterContourPotentialPow L N k A)) ∘
      torusBlockCenter (L ^ k) N = iterContourPotentialPow L N k A :=
    funext fun z ↦ centreInterp_torusBlockCenter _ z
  rw [iterContourTransfer_apply, map_add, iterBlockAveragePow_gradient hLo, hc,
    iterBlockAveragePow_eq, sub_add_cancel]

omit [NeZero L] [NeZero N] in
/-- **The transfer preserves the curl.** -/
theorem curl_iterContourTransfer (k : ℕ) (A : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) :
    curl (Pi.single · 1) (iterContourTransfer L N k A) = curl (Pi.single · 1) A := by
  rw [iterContourTransfer_apply, map_add, curl_gradient, add_zero]

/-- `Q_W T = Q_line` as matrices. -/
theorem toMatrix'_iterBlockAveragePow_mul_iterContourTransfer (hLo : Odd L) (k : ℕ) :
    LinearMap.toMatrix' (iterBlockAveragePow (ι := ι) L N k) *
        LinearMap.toMatrix' (iterContourTransfer (ι := ι) L N k) =
      LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N) := by
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  exact LinearMap.ext fun A ↦ iterBlockAveragePow_iterContourTransfer hLo k A

/-- `curl T = curl` as matrices. -/
theorem curlMatrix_mul_iterContourTransfer (k : ℕ) :
    curlMatrix ι (L ^ k * N) * LinearMap.toMatrix' (iterContourTransfer (ι := ι) L N k) =
      curlMatrix ι (L ^ k * N) := by
  rw [curlMatrix, ← LinearMap.toMatrix'_comp]
  congr 1
  exact LinearMap.ext fun A ↦ curl_iterContourTransfer k A

variable (ι) in
/-- **The transferred Landau minimiser is a right inverse of the carrier's average of `k`
steps**: `Q_W (T H) = 1`, `H = constrainedMinimizer 𝒜⁻¹ Q_line` of side `L^k`. -/
theorem toMatrix'_iterBlockAveragePow_mul_iterContourTransfer_mul_constrainedMinimizer
    (hLo : Odd L) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    LinearMap.toMatrix' (iterBlockAveragePow (ι := ι) L N k) *
        (LinearMap.toMatrix' (iterContourTransfer (ι := ι) L N k) *
          constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))) = 1 := by
  rw [← Matrix.mul_assoc, toMatrix'_iterBlockAveragePow_mul_iterContourTransfer hLo,
    mul_constrainedMinimizer_inv_lineLandauForm ι ha]

variable (ι) in
/-- **The transferred constrained Green function has values in the kernel of the carrier's
average of `k` steps**: `Q_W (T (1 - H Q_line) 𝒜⁻¹) = 0`. -/
theorem toMatrix'_iterBlockAveragePow_mul_iterContourTransfer_mul_one_sub (hLo : Odd L) (k : ℕ)
    {a : ℝ} (ha : 0 < a) :
    LinearMap.toMatrix' (iterBlockAveragePow (ι := ι) L N k) *
        (LinearMap.toMatrix' (iterContourTransfer (ι := ι) L N k) *
          ((1 - constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
              LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
            (lineLandauForm ι (L ^ k) N a)⁻¹)) = 0 := by
  rw [← Matrix.mul_assoc, toMatrix'_iterBlockAveragePow_mul_iterContourTransfer hLo,
    mul_one_sub_constrainedMinimizer_mul_inv_lineLandauForm ι ha]

end Transfer

/-! ### Bounds of the transfer of `k` steps -/

section Bounds

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The transfer of `k` steps keeps a coarse decay**, uniformly in `k`: if
`|u(l)| ≤ C e^{-δ d(⌊l⌋, w)}` then
`|(T u)(l)| ≤ C (1 + 8 d e^{(3d+2) δ} (e^{(d+1) δ} + 1)) e^{-δ d(⌊l⌋, w)}`. -/
theorem abs_iterContourTransfer_apply_le (hL : 2 ≤ L) (hLo : Odd L) (k : ℕ)
    {u : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (w : ι → ZMod N)
    (hu : ∀ l, |u l| ≤ C * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) w)))
    (l : LatticeLink (ι → ZMod (L ^ k * N)) ι) :
    |iterContourTransfer L N k u l| ≤
      C * (1 + 8 * Fintype.card ι * Real.exp (δ * (3 * Fintype.card ι + 2)) *
        (Real.exp (δ * (Fintype.card ι + 1)) + 1)) *
        Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) w)) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hLk' : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hcast : ((L ^ k : ℕ) : ℝ) = (L : ℝ) ^ k := by push_cast; rfl
  -- the contour potential near a block
  have hP : ∀ z : ι → ZMod N, |iterContourPotentialPow L N k u z| ≤
      ((L ^ k : ℕ) : ℝ) * (2 * d * (C * Real.exp (δ * (3 * d + 2)))) *
        Real.exp (-(δ * torusDist z w)) := fun z ↦ by
    set M := C * Real.exp (δ * (3 * d + 2)) * Real.exp (-(δ * torusDist z w))
    have hM : 0 ≤ M := by positivity
    refine (abs_iterContourPotentialPow_le hL hLo k u hM z fun l' hl' ↦ (hu l').trans ?_).trans ?_
    · have hz : torusDist z (linkBlock (L ^ k) N l') ≤ 3 * d + 2 := by
        have h := torusDist_torusBlockIndex_le_of_le (n := L ^ k) (N := N)
          (by rw [torusDist_comm]; exact hl' : torusDist (torusBlockCenter (L ^ k) N z) l'.site ≤
            2 * (d + 1) * ((L : ℝ) ^ k - 1))
        rw [torusBlockIndex_torusBlockCenter, hcast] at h
        have h1 : 2 * (d + 1) * ((L : ℝ) ^ k - 1) / (L : ℝ) ^ k ≤ 2 * (d + 1) := by
          rw [div_le_iff₀ hLk]
          nlinarith
        simp only [linkBlock]
        linarith
      have htri := torusDist_triangle z (linkBlock (L ^ k) N l') w
      simp only [M]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left hz hδ, mul_le_mul_of_nonneg_left htri hδ]
    · rw [hcast]
      have : 2 * d * ((L : ℝ) ^ k - 1) ≤ (L : ℝ) ^ k * (2 * d) := by nlinarith
      calc 2 * d * ((L : ℝ) ^ k - 1) * M ≤ (L : ℝ) ^ k * (2 * d) * M :=
            mul_le_mul_of_nonneg_right this hM
        _ = _ := by simp only [M]; ring
  have h := abs_add_gradient_centreInterp_apply_le (by positivity) hδ w hu hP l
  have hT : iterContourTransfer L N k u l = u l +
      gradient (Pi.single · 1) (centreInterp (L ^ k) N (iterContourPotentialPow L N k u)) l := by
    rw [iterContourTransfer_apply]
    rfl
  rw [hT]
  refine h.trans (le_of_eq ?_)
  simp only [d]
  ring

end Bounds

/-! ### The transferred operators of `k` steps -/

section Transferred

variable (ι) in
/-- **The transferred Landau minimiser of `k` steps decays at the block scale**:
`|(T H)(l, c)| ≤ B ℓ^{-1} e^{-δ d(⌊l⌋, c)}`, uniformly in `k` and `N`. -/
theorem exists_abs_iterContourTransfer_mul_constrainedMinimizer_apply_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N]
      (l : LatticeLink (ι → ZMod (L ^ k * N)) ι) (c : LatticeLink (ι → ZMod N) ι),
      |(LinearMap.toMatrix' (iterContourTransfer (ι := ι) L N k) *
          constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))) l c| ≤
        B / (L : ℝ) ^ k * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) c.site)) := by
  obtain ⟨BH, δH, hBH, hδH, hH⟩ :=
    exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_le ι hL ha
  set d : ℝ := (Fintype.card ι : ℝ)
  set K := 1 + 8 * d * Real.exp (δH * (3 * d + 2)) * (Real.exp (δH * (d + 1)) + 1)
  refine ⟨BH * K, δH, by positivity, hδH, fun k N _ l c ↦ ?_⟩
  set H := constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
    (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))
  have hcol : (LinearMap.toMatrix' (iterContourTransfer (ι := ι) L N k) * H) l c =
      iterContourTransfer L N k (fun l' ↦ H l' c) l := by
    rw [← LinearMap.toMatrix'_mulVec, mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol]
  have h := abs_iterContourTransfer_apply_le hL hLo k (u := fun l' ↦ H l' c)
    (C := BH / (L : ℝ) ^ k) (by positivity) hδH.le c.site (fun l' ↦ hH k N l' c) l
  refine h.trans (le_of_eq ?_)
  simp only [K, d]
  ring

variable (ι) in
/-- **The transferred constrained Green function of `k` steps has the block form**:
`|(T 𝔊 f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m` for `f` supported on the links based in the block `z'`
with `|f| ≤ m`, uniformly in `k` and `N`. -/
theorem exists_abs_iterContourTransfer_mul_one_sub_mulVec_le_of_block [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (z' : ι → ZMod N)
      (f : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ l, f l ≠ 0 → linkBlock (L ^ k) N l = z') → (∀ l, |f l| ≤ m) →
      ∀ l, |((LinearMap.toMatrix' (iterContourTransfer (ι := ι) L N k) *
          ((1 - constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
              LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
            (lineLandauForm ι (L ^ k) N a)⁻¹)) *ᵥ f) l| ≤
        B * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) z')) * m := by
  obtain ⟨B𝔊, δ𝔊, hB𝔊, hδ𝔊, h𝔊⟩ :=
    exists_abs_one_sub_constrainedMinimizer_mul_inv_lineLandauForm_mulVec_le_of_block ι hL ha
  set d : ℝ := (Fintype.card ι : ℝ)
  set K := 1 + 8 * d * Real.exp (δ𝔊 * (3 * d + 2)) * (Real.exp (δ𝔊 * (d + 1)) + 1)
  refine ⟨B𝔊 * K, δ𝔊, by positivity, hδ𝔊, fun k N _ z' f m hf hm l ↦ ?_⟩
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm l)
  set G := (1 - constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
    (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
      LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
    (lineLandauForm ι (L ^ k) N a)⁻¹
  have hvec : ((LinearMap.toMatrix' (iterContourTransfer (ι := ι) L N k) * G) *ᵥ f) l =
      iterContourTransfer L N k (G *ᵥ f) l := by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  rw [hvec]
  have h := abs_iterContourTransfer_apply_le hL hLo k (u := G *ᵥ f)
    (C := B𝔊 * ((L : ℝ) ^ k) ^ 2 * m) (by positivity) hδ𝔊.le z'
    (fun l' ↦ (h𝔊 k N z' f m hf hm l').trans (le_of_eq (by ring))) l
  refine h.trans (le_of_eq ?_)
  simp only [K, d]
  ring

end Transferred

end LatticeGauge.Abelian
