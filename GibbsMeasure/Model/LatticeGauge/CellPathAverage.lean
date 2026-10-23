/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity

/-!
# Path averages of the cells

The decay estimates of `GibbsMeasure.Model.LatticeGauge.MultiscaleGreen` hold for every
averaging of the cells with the properties `IsCellAverage`. This file supplies the averagings
made of transports along words inside the cells.

**Cell kernels.** An operator-valued kernel `M c x` defines the averaging
`(Q v)(c, ·) = ∑_{x ∈ cell c} M c x (v x)` (`cellKernelMatrix`); it reads each cell only on its
sites, and its entries are at most `1` if every `M c x` is a contraction.

**Path averages.** On the cell of corner `c`, `averagedTransport U (β c) (P x) (ρ x)` is the
average with weights `ρ x` of the transports from a base point `β c` to `x` along the words of
`P x` (`cellPathMatrix`). If the weights are a probability on `P x`, every word ends at `x`,
traverses only links of the box of the cell and has at most `m ℓ(c)` steps, then
(`isCellAverage_cellPathMatrix`) the path average is an averaging of the cells with lower bound
`cellBound d θ a ε₀ / 2 - a (m d ε₀)²` whenever the plaquettes of every cell are within
`ε₀ ℓ(c)^{-2}` of `1`. Proof: in the axial gauge of the box of the cell
(`exists_cornerBoxAxialGauge`) the links of the box are within `d ε₀ ℓ⁻¹` of `1`
(`norm_sub_one_le_of_cornerBoxTransport_eq_one`), so every transport of the average is within
`m d ε₀` of `1` (`norm_pathHolonomy_sub_one_le`), and the path average differs from the axial
cell sum by at most `m d ε₀ ∑ ‖v‖` on each cell (`IsCellAverage.of_norm_le_add`).

**The contour average.** `cellContourMatrix` takes for `β c` the centre `c + ⌊ℓ/2⌋` of the cell
(`cellCentre`) and for `P x` the family `contourFamily` of the shortest contours from the centre
to `x` made of one straight segment along each axis, in all orders, with equal weights: the
permutation families `𝐆(y, x)` of T. Bałaban, CMP 109 (1987) (0.4), here averaging the transports
of a field on the sites (the linear part of the average of gauge transformations, CMP 99 (1985)
(3.19), with Euclidean symmetric contours). It is an averaging of the cells with lower bound
`cellBound d θ a ε₀ / 2 - a (d² ε₀)²` (`isCellAverage_cellContourMatrix`), so the decay of
`G'(U)` holds for it with the constants of
`norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le`.
On the cells of layer `j ≥ 2` it averages over the contours of the whole cell; the averaging of
CMP 99 (3.19) composes `j` one-step averages instead, and is covered by
`isCellAverage_cellPathMatrix` once its composite words are shown to stay in the cell.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-! ### Cell kernels -/

section Kernel

/-- **The matrix of a cell kernel**: `(Q v)(c, ·) = ∑_{x ∈ cell c} M c x (v x)` on the corners
`c`; the entries outside the cells vanish. -/
noncomputable def cellKernelMatrix (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
  of fun r y ↦ if layerCorner L k Ω y.1 = r.1 then M r.1 y.1 (EuclideanSpace.single y.2 1) r.2
    else 0

variable {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}

omit [DecidableEq ι] [NeZero n] [Fintype κ] in
theorem cellKernelMatrix_apply_ne_zero {r y : (ι → ZMod n) × κ}
    (h : cellKernelMatrix L k Ω M r y ≠ 0) : layerCorner L k Ω y.1 = r.1 := by
  by_contra hne
  exact h (by simp [cellKernelMatrix, hne])

omit [DecidableEq ι] [NeZero n] in
theorem norm_cellKernelMatrix_apply_le (hM : ∀ c x v, ‖M c x v‖ ≤ ‖v‖)
    (r y : (ι → ZMod n) × κ) : ‖cellKernelMatrix L k Ω M r y‖ ≤ 1 := by
  simp only [cellKernelMatrix, of_apply]
  split_ifs
  · refine (PiLp.norm_apply_le _ _).trans ((hM _ _ _).trans ?_)
    rw [PiLp.norm_single, norm_one]
  · simp

theorem cellKernelMatrix_mulVec (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) (i : κ) :
    (cellKernelMatrix L k Ω M *ᵥ v) (c, i) =
      (∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), M c x (euclideanField v x)) i := by
  simp only [mulVec, dotProduct, cellKernelMatrix, of_apply, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  calc ∑ x, ∑ j, (if layerCorner L k Ω x = c then
        (M c x (EuclideanSpace.single j 1)) i * v (x, j) else 0)
      = ∑ x, (if layerCorner L k Ω x = c then ∑ j,
          (M c x (EuclideanSpace.single j 1)) i * v (x, j) else 0) :=
        sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun x _ ↦ ?_
        split_ifs
        · rw [apply_eq_sum_apply_single]
          rfl
        · rfl

/-- The norm of a row of a cell kernel is the norm of the kernel sum. -/
theorem sqrt_sum_norm_cellKernelMatrix_mulVec_sq (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) :
    Real.sqrt (∑ i, ‖(cellKernelMatrix L k Ω M *ᵥ v) (c, i)‖ ^ 2) =
      ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), M c x (euclideanField v x)‖ := by
  rw [EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (sum_congr rfl fun i _ ↦ by rw [cellKernelMatrix_mulVec])

end Kernel

/-! ### Averaged transports -/

section Averaged

variable {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}

variable (U) in
/-- **The averaged transport** from `b` along the words of `P` with the weights `ρ`:
`∑_{w ∈ P} ρ w U(w)`. -/
noncomputable def averagedTransport (b : ι → ZMod n) (P : Finset (List (ι × Bool)))
    (ρ : List (ι × Bool) → ℝ) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
  ∑ w ∈ P, (ρ w : ℂ) • ((pathHolonomy (Pi.single · 1) U b w : unitary _) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)

omit [Fintype ι] [NeZero n] [DecidableEq κ] in
theorem averagedTransport_apply (b : ι → ZMod n) (P : Finset (List (ι × Bool)))
    (ρ : List (ι × Bool) → ℝ) (v : EuclideanSpace ℂ κ) :
    averagedTransport U b P ρ v = ∑ w ∈ P, (ρ w : ℂ) •
      ((pathHolonomy (Pi.single · 1) U b w : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v := by
  simp [averagedTransport]

omit [Fintype ι] [NeZero n] [DecidableEq κ] in
/-- An average of transports is a contraction. -/
theorem norm_averagedTransport_apply_le {b : ι → ZMod n} {P : Finset (List (ι × Bool))}
    {ρ : List (ι × Bool) → ℝ} (hρ0 : ∀ w ∈ P, 0 ≤ ρ w) (hρ1 : ∑ w ∈ P, ρ w = 1)
    (v : EuclideanSpace ℂ κ) : ‖averagedTransport U b P ρ v‖ ≤ ‖v‖ := by
  rw [averagedTransport_apply]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  calc ∑ w ∈ P, ‖(ρ w : ℂ) • ((pathHolonomy (Pi.single · 1) U b w : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v‖
      = ∑ w ∈ P, ρ w * ‖v‖ := sum_congr rfl fun w hw ↦ by
        rw [norm_smul, Unitary.norm_map, Complex.norm_real, Real.norm_of_nonneg (hρ0 w hw)]
    _ = ‖v‖ := by rw [← sum_mul, hρ1, one_mul]

omit [Fintype ι] [NeZero n] [DecidableEq κ] in
/-- **An average of transports close to `1` is close to `1`.** -/
theorem norm_averagedTransport_apply_sub_le {b : ι → ZMod n} {P : Finset (List (ι × Bool))}
    {ρ : List (ι × Bool) → ℝ} (hρ0 : ∀ w ∈ P, 0 ≤ ρ w) (hρ1 : ∑ w ∈ P, ρ w = 1) {η : ℝ}
    (h : ∀ w ∈ P, ‖((pathHolonomy (Pi.single · 1) U b w : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ η) (v : EuclideanSpace ℂ κ) :
    ‖averagedTransport U b P ρ v - v‖ ≤ η * ‖v‖ := by
  set T : List (ι × Bool) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ := fun w ↦
    ((pathHolonomy (Pi.single · 1) U b w : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
  have hv : ∑ w ∈ P, (ρ w : ℂ) • v = v := by
    rw [← sum_smul, ← Complex.ofReal_sum, hρ1, Complex.ofReal_one, one_smul]
  have e : averagedTransport U b P ρ v - v = ∑ w ∈ P, (ρ w : ℂ) • (T w v - v) := by
    calc averagedTransport U b P ρ v - v
        = ∑ w ∈ P, (ρ w : ℂ) • T w v - ∑ w ∈ P, (ρ w : ℂ) • v := by
          rw [hv, averagedTransport_apply]
      _ = _ := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun w _ ↦ (smul_sub _ _ _).symm
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ w ∈ P, ‖(ρ w : ℂ) • (T w v - v)‖
      ≤ ∑ w ∈ P, ρ w * (η * ‖v‖) := sum_le_sum fun w hw ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hρ0 w hw)]
        refine mul_le_mul_of_nonneg_left ?_ (hρ0 w hw)
        have h1 : T w v - v = (T w - 1) v := by simp
        rw [h1]
        exact ((T w - 1).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (h w hw) (norm_nonneg v))
    _ = η * ‖v‖ := by rw [← sum_mul, hρ1, one_mul]

omit [Fintype ι] [NeZero n] [DecidableEq κ] in
/-- **Gauge covariance of the averaged transport** along words ending at `x`. -/
theorem averagedTransport_gaugeTransform_apply
    (u : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {b x : ι → ZMod n} {P : Finset (List (ι × Bool))} (ρ : List (ι × Bool) → ℝ)
    (hend : ∀ w ∈ P, pathEnd (Pi.single · 1) b w = x) (v : EuclideanSpace ℂ κ) :
    averagedTransport (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        b P ρ ((u x : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v) =
      (u b : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (averagedTransport U b P ρ v) := by
  rw [averagedTransport_apply, averagedTransport_apply, map_sum]
  refine sum_congr rfl fun w hw ↦ ?_
  rw [pathHolonomy_gaugeTransform, hend w hw, map_smul]
  congr 1
  simp only [coe_unitary_mul_apply, coe_unitary_inv_apply_apply]

end Averaged

/-! ### Path averages of the cells -/

section PathAverage

variable {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {o : List ι}

/-- **The path average of the cells**: on the cell of corner `c`, the averaged transport from
the base point `β c` to each site `x` of the cell along the words of `P x` with the weights
`ρ x`. -/
noncomputable def cellPathMatrix (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (β : (ι → ZMod n) → ι → ZMod n) (P : (ι → ZMod n) → Finset (List (ι × Bool)))
    (ρ : (ι → ZMod n) → List (ι × Bool) → ℝ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
  cellKernelMatrix L k Ω fun c x ↦ averagedTransport U (β c) (P x) (ρ x)

variable [LinearOrder ι]

omit [DecidableEq κ] in
/-- **The axial cell sum is controlled by a path average**: if the weights are a probability,
every word of `P x` ends at `x`, traverses only links of the box of the cell and has at most
`m ℓ(c)` steps, and the plaquettes of the cell are within `ε₀ ℓ(c)^{-2}` of `1`, then on the
cell of `c`, `‖∑_x T(x) φ x‖ ≤ ‖∑_x M c x (φ x)‖ + m d ε₀ ∑_x ‖φ x‖`, `T` the axial transport
and `M` the averaged transport. -/
theorem norm_sum_layerTransport_le_norm_sum_averagedTransport_add
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {β : (ι → ZMod n) → ι → ZMod n} {P : (ι → ZMod n) → Finset (List (ι × Bool))}
    {ρ : (ι → ZMod n) → List (ι × Bool) → ℝ} (hρ0 : ∀ x, ∀ w ∈ P x, 0 ≤ ρ x w)
    (hρ1 : ∀ x, ∑ w ∈ P x, ρ x w = 1)
    (hend : ∀ x, layerCorner L k Ω x = c → ∀ w ∈ P x, pathEnd (Pi.single · 1) (β c) w = x)
    (hlinks : ∀ x, layerCorner L k Ω x = c → ∀ w ∈ P x,
      ∀ l ∈ pathLinks (Pi.single · 1) (β c) w, ∃ j : ι → Fin (L ^ layer k Ω c),
        l.site = cornerBoxSite c j ∧ (j l.dir : ℕ) + 1 < L ^ layer k Ω c)
    {m : ℝ}
    (hlen : ∀ x, layerCorner L k Ω x = c → ∀ w ∈ P x, (w.length : ℝ) ≤ m * layerScale L k Ω c)
    (φ : (ι → ZMod n) → EuclideanSpace ℂ κ) :
    ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (φ x)‖ ≤
      ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          averagedTransport U (β c) (P x) (ρ x) (φ x)‖ +
        m * Fintype.card ι * ε₀ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  set ℓ := L ^ layer k Ω c
  have hℓ0 : 0 < ℓ := pow_pos hL0 _
  have : NeZero ℓ := ⟨hℓ0.ne'⟩
  have hℓn : ℓ ≤ n :=
    Nat.le_of_dvd (NeZero.pos n) ((pow_dvd_pow L (layer_le k Ω c)).trans hLn)
  have hscale : layerScale L k Ω c = (ℓ : ℝ) := by simp [layerScale, ℓ]
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  set δ := ε₀ / layerScale L k Ω c ^ 2
  have hδ : 0 ≤ δ := by simp only [δ, hscale]; positivity
  obtain ⟨u, hu₁, hu⟩ := exists_cornerBoxAxialGauge ho ho' hℓn c U
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
  -- the axial transports are the frames of the gauge
  have hTu : ∀ i : ι → Fin ℓ, cornerBoxTransport o U c i = u (cornerBoxSite c i) := fun i ↦ by
    have h := hu i
    rw [cornerBoxTransport_gaugeTransform ho ho', hu₁, one_mul, mul_inv_eq_one] at h
    exact h
  have hT : ∀ x, layerCorner L k Ω x = c → layerTransport o L k Ω U x = u x := fun x hx ↦ by
    have hx' := cornerBoxSite_cellOffset hL0 hΩ hblock hc hx
    rw [← hx', layerTransport_cornerBoxSite U hL0 hLn hΩ hblock hc, hTu]
  -- the links of the box in the axial gauge
  have hU' : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      ‖((plaquetteHolonomy (Pi.single · 1) U' p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ δ := fun p hp ↦ by
    have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (u p.site)⁻¹
      (plaquetteHolonomy (Pi.single · 1) U p)
    rw [inv_inv] at h
    rw [plaquetteHolonomy_gaugeTransform, h]
    exact hU p hp
  have hlink : ∀ (i : ι → Fin ℓ) (μ : ι), (i μ : ℕ) + 1 < ℓ →
      ‖((U' ⟨cornerBoxSite c i, μ⟩ : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Fintype.card ι * ℓ * δ :=
    fun i μ h ↦ norm_sub_one_le_of_cornerBoxTransport_eq_one ho ho' hU' hδ hu i h
  have hhol : ∀ x, layerCorner L k Ω x = c → ∀ w ∈ P x,
      ‖((pathHolonomy (Pi.single · 1) U' (β c) w : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ m * Fintype.card ι * ε₀ :=
    fun x hx w hw ↦ by
      refine (norm_pathHolonomy_sub_one_le (e := fun μ ↦ Pi.single μ 1) (U := U') (x := β c)
        (w := w)
        (η := Fintype.card ι * ℓ * δ) fun l hl ↦ ?_).trans ?_
      · obtain ⟨j, hj, hjd⟩ := hlinks x hx w hw l hl
        have hl' : l = ⟨cornerBoxSite c j, l.dir⟩ := by rw [← hj]
        rw [hl']
        exact hlink j l.dir hjd
      · calc (w.length : ℝ) * (Fintype.card ι * ℓ * δ)
            ≤ (m * ℓ) * (Fintype.card ι * ℓ * δ) := by
              have h := hlen x hx w hw
              rw [hscale] at h
              exact mul_le_mul_of_nonneg_right h (mul_nonneg (by positivity) hδ)
          _ = m * Fintype.card ι * ε₀ := by
              simp only [δ, hscale]
              field_simp
  -- comparison in the axial gauge
  set s := univ.filter (fun x ↦ layerCorner L k Ω x = c)
  set ψ : (ι → ZMod n) → EuclideanSpace ℂ κ := fun x ↦
    (u x : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (φ x)
  have hA : ∑ x ∈ s, ((layerTransport o L k Ω U x : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (φ x) = ∑ x ∈ s, ψ x :=
    sum_congr rfl fun x hx ↦ by rw [hT x (mem_filter.1 hx).2]
  have hM : ‖∑ x ∈ s, averagedTransport U (β c) (P x) (ρ x) (φ x)‖ =
      ‖∑ x ∈ s, averagedTransport U' (β c) (P x) (ρ x) (ψ x)‖ := by
    have e : ∑ x ∈ s, averagedTransport U' (β c) (P x) (ρ x) (ψ x) =
        (u (β c) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (∑ x ∈ s, averagedTransport U (β c) (P x) (ρ x) (φ x)) := by
      rw [map_sum]
      exact sum_congr rfl fun x hx ↦
        averagedTransport_gaugeTransform_apply u (ρ x) (hend x (mem_filter.1 hx).2) (φ x)
    rw [e, Unitary.norm_map]
  rw [hA, hM]
  have hsplit : ∑ x ∈ s, ψ x = ∑ x ∈ s, averagedTransport U' (β c) (P x) (ρ x) (ψ x) -
      ∑ x ∈ s, (averagedTransport U' (β c) (P x) (ρ x) (ψ x) - ψ x) := by
    rw [sum_sub_distrib, sub_sub_cancel]
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have hx' := (mem_filter.1 hx).2
  refine (norm_averagedTransport_apply_sub_le (hρ0 x) (hρ1 x) (hhol x hx') (ψ x)).trans
    (le_of_eq ?_)
  simp only [ψ, Unitary.norm_map]

/-- **A path average is an averaging of the cells.** If the weights are a probability, every
word of `P x` ends at `x`, traverses only links of the box of the cell and has at most `m ℓ(c)`
steps, and the plaquettes of every cell of corner `c` are within `ε₀ ℓ(c)^{-2}` of `1`, then for
`0 < θ ≤ 1` and `a ≥ 0` the path average is an averaging of the cells with lower bound
`cellBound d θ a ε₀ / 2 - a (m d ε₀)²`. -/
theorem isCellAverage_cellPathMatrix (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a)
    {β : (ι → ZMod n) → ι → ZMod n} {P : (ι → ZMod n) → Finset (List (ι × Bool))}
    {ρ : (ι → ZMod n) → List (ι × Bool) → ℝ} (hρ0 : ∀ x, ∀ w ∈ P x, 0 ≤ ρ x w)
    (hρ1 : ∀ x, ∑ w ∈ P x, ρ x w = 1)
    (hend : ∀ c x, layerCorner L k Ω x = c → ∀ w ∈ P x, pathEnd (Pi.single · 1) (β c) w = x)
    (hlinks : ∀ c, layerCorner L k Ω c = c → ∀ x, layerCorner L k Ω x = c → ∀ w ∈ P x,
      ∀ l ∈ pathLinks (Pi.single · 1) (β c) w, ∃ j : ι → Fin (L ^ layer k Ω c),
        l.site = cornerBoxSite c j ∧ (j l.dir : ℕ) + 1 < L ^ layer k Ω c)
    {m : ℝ}
    (hlen : ∀ c x, layerCorner L k Ω x = c → ∀ w ∈ P x,
      (w.length : ℝ) ≤ m * layerScale L k Ω c) :
    IsCellAverage L k Ω U (cellPathMatrix L k Ω β P ρ U) a
      (cellBound (Fintype.card ι) θ a ε₀ / 2 - a * (m * Fintype.card ι * ε₀) ^ 2) := by
  have hδ : ∀ v : (ι → ZMod n) × κ → ℂ, ∀ c, layerCorner L k Ω c = c →
      Real.sqrt (∑ i, ‖(layerCellSumMatrix o L k Ω U *ᵥ v) (c, i)‖ ^ 2) ≤
        Real.sqrt (∑ i, ‖(cellPathMatrix L k Ω β P ρ U *ᵥ v) (c, i)‖ ^ 2) +
          m * Fintype.card ι * ε₀ *
            ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ :=
    fun v c hc ↦ by
      rw [sum_norm_layerCellSumMatrix_mulVec_sq, Real.sqrt_sq (norm_nonneg _), cellPathMatrix,
        sqrt_sum_norm_cellKernelMatrix_mulVec_sq]
      exact norm_sum_layerTransport_le_norm_sum_averagedTransport_add hgeom ho ho' hε₀ hc
        (hU c hc) hρ0 hρ1 (hend c) (hlinks c hc) (hlen c) (euclideanField v)
  exact IsCellAverage.of_norm_le_add (Q := cellPathMatrix L k Ω β P ρ U) hgeom ha
    (isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀ hU hθ hθ1 ha)
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (norm_cellKernelMatrix_apply_le fun _ x v ↦ norm_averagedTransport_apply_le (hρ0 x) (hρ1 x) v)
    hδ

end PathAverage

/-! ### The contour average -/

section Contour

/-- The centre of the cell of corner `c`: the site `c + ⌊ℓ(c) / 2⌋` in every direction. -/
def cellCentre (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (c : ι → ZMod n) : ι → ZMod n :=
  c + fun _ ↦ ((L ^ layer k Ω c / 2 : ℕ) : ZMod n)

/-- The offset of `x` from the centre of its cell. -/
def centreOffset (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (x : ι → ZMod n) : ι → ℤ :=
  fun μ ↦ ((x μ - layerCorner L k Ω x μ).val : ℤ) - ((L ^ layer k Ω x / 2 : ℕ) : ℤ)

/-- **The contour average of the cells**: on the cell of corner `c`, the transports from the
centre of the cell to `x` along the shortest contours of the permutation family
`𝐆(centre, x)` (`contourFamily`), averaged with equal weights (T. Bałaban, CMP 109 (1987)
(0.4), for fields on the sites). -/
noncomputable def cellContourMatrix (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
  cellPathMatrix L k Ω (cellCentre L k Ω) (fun x ↦ contourFamily (centreOffset L k Ω x))
    (fun x _ ↦ ((#(contourFamily (centreOffset L k Ω x)) : ℕ) : ℝ)⁻¹) U

omit [NeZero n] in
theorem contourFamily_nonempty (m : ι → ℤ) : (contourFamily m).Nonempty :=
  ⟨axialWord (univ : Finset ι).toList m, mem_contourFamily.2
    ⟨_, nodup_toList _, fun μ ↦ mem_toList.2 (mem_univ μ), rfl⟩⟩

omit [NeZero n] in
/-- The words of a contour family have `∑ |m μ|` steps. -/
theorem length_of_mem_contourFamily {m : ι → ℤ} {w : List (ι × Bool)}
    (hw : w ∈ contourFamily m) : w.length = ∑ μ, (m μ).natAbs := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hw
  have hp : o.Perm (univ : Finset ι).toList :=
    (List.perm_ext_iff_of_nodup ho (nodup_toList _)).2 fun μ ↦ by simp [ho' μ]
  rw [length_axialWord, (hp.map _).sum_eq, sum_map_toList]

omit [DecidableEq ι] in
/-- The offset of a site of the cell of `c` from the corner is less than `ℓ(c)`; the site has the
layer of `c`, and its offset from the centre is the offset from the corner minus `⌊ℓ(c) / 2⌋`. -/
theorem val_sub_lt_and_centreOffset_eq (hgeom : IsMultiscaleGeometry L k Ω) {c x : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (hx : layerCorner L k Ω x = c) (μ : ι) :
    (x μ - c μ).val < L ^ layer k Ω c ∧ layer k Ω x = layer k Ω c ∧
      centreOffset L k Ω x μ = ((x μ - c μ).val : ℤ) - ((L ^ layer k Ω c / 2 : ℕ) : ℤ) := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  have hlay : layer k Ω x = layer k Ω c := by
    rw [← hx, layer_layerCorner hL0 hΩ hblock]
  have hdvd : L ^ layer k Ω c ∣ n := (pow_dvd_pow L (layer_le k Ω c)).trans hLn
  set i := cellOffset hL0 k Ω c x
  have hxi := congrFun (cornerBoxSite_cellOffset hL0 hΩ hblock hc hx) μ
  have hin : ((i μ : ℕ)) < n := (i μ).2.trans_le (Nat.le_of_dvd (NeZero.pos n) hdvd)
  have hsub : x μ - c μ = ((i μ : ℕ) : ZMod n) := by
    rw [← hxi]
    simp [cornerBoxSite, i]
  have hval : (x μ - c μ).val = i μ := by rw [hsub, ZMod.val_natCast_of_lt hin]
  refine ⟨hval ▸ (i μ).2, hlay, ?_⟩
  simp only [centreOffset, hx, hlay]

variable [LinearOrder ι]

/-- **The contour average is an averaging of the cells**: if the plaquettes of every cell of
corner `c` are within `ε₀ ℓ(c)^{-2}` of `1`, then for `0 < θ ≤ 1` and `a ≥ 0` it is one with lower
bound `cellBound d θ a ε₀ / 2 - a (d² ε₀)²`. -/
theorem isCellAverage_cellContourMatrix
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a) :
    IsCellAverage L k Ω U (cellContourMatrix L k Ω U) a
      (cellBound (Fintype.card ι) θ a ε₀ / 2 -
        a * (Fintype.card ι * Fintype.card ι * ε₀) ^ 2) := by
  have hL0 : 0 < L := hgeom.one_le
  have ho : (univ : Finset ι).toList.Nodup := nodup_toList _
  have ho' : ∀ μ, μ ∈ (univ : Finset ι).toList := fun μ ↦ mem_toList.2 (mem_univ μ)
  refine isCellAverage_cellPathMatrix hgeom ho ho' hε₀ hU hθ hθ1 ha
    (fun x w _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) (fun x ↦ ?_) (fun c x hx w hw ↦ ?_)
    (fun c hc x hx w hw l hl ↦ ?_) (fun c x hx w hw ↦ ?_)
  · rw [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (contourFamily_nonempty _).card_pos.ne')
  · -- the contours end at `x`
    have hc : layerCorner L k Ω c = c := by
      rw [← hx]
      exact layerCorner_layerCorner hL0 hgeom.nested hgeom.block x
    rw [pathEnd_of_mem_contourFamily hw, sum_zsmul_single_one]
    funext μ
    obtain ⟨-, -, hoff⟩ := val_sub_lt_and_centreOffset_eq hgeom hc hx μ
    simp only [Pi.add_apply, cellCentre, hoff, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    ring
  · -- the contours stay in the box of the cell
    obtain ⟨q, hq, hqd, hsite⟩ :=
      exists_eq_of_mem_pathLinks_of_mem_contourFamily (e := fun μ ↦ Pi.single μ 1) hw hl
    set ℓ := L ^ layer k Ω c
    have hℓ : 0 < ℓ := pow_pos hL0 _
    have hs : ℓ / 2 < ℓ := Nat.div_lt_self hℓ (by norm_num)
    have hb : ∀ μ, 0 ≤ ((ℓ / 2 : ℕ) : ℤ) + q μ ∧
        ((ℓ / 2 : ℕ) : ℤ) + max 0 (centreOffset L k Ω x μ) + 1 ≤ ℓ := fun μ ↦ by
      obtain ⟨hv, -, hoff⟩ := val_sub_lt_and_centreOffset_eq hgeom hc hx μ
      have := hq μ
      rw [hoff] at this ⊢
      omega
    refine ⟨fun μ ↦ ⟨(((ℓ / 2 : ℕ) : ℤ) + q μ).toNat, ?_⟩, ?_, ?_⟩
    · have := hb μ
      have := hq μ
      omega
    · rw [hsite, sum_zsmul_single_one]
      funext μ
      have h0 : (((((ℓ / 2 : ℕ) : ℤ) + q μ).toNat : ℕ) : ZMod n) =
          (((ℓ / 2 : ℕ) : ℤ) + q μ : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (hb μ).1]
      simp only [Pi.add_apply, cellCentre, cornerBoxSite, h0, Int.cast_add, Int.cast_natCast]
      ring
    · have := hb l.dir
      dsimp only
      omega
  · -- the contours have at most `d ℓ` steps
    have hc : layerCorner L k Ω c = c := by
      rw [← hx]
      exact layerCorner_layerCorner hL0 hgeom.nested hgeom.block x
    rw [length_of_mem_contourFamily hw]
    have hμ : ∀ μ, (centreOffset L k Ω x μ).natAbs ≤ L ^ layer k Ω c := fun μ ↦ by
      obtain ⟨hv, -, hoff⟩ := val_sub_lt_and_centreOffset_eq hgeom hc hx μ
      rw [hoff]
      have : L ^ layer k Ω c / 2 < L ^ layer k Ω c := Nat.div_lt_self (pow_pos hL0 _) (by norm_num)
      omega
    calc ((∑ μ, (centreOffset L k Ω x μ).natAbs : ℕ) : ℝ)
        ≤ ((∑ _μ : ι, L ^ layer k Ω c : ℕ) : ℝ) := by
          exact_mod_cast sum_le_sum fun μ _ ↦ hμ μ
      _ = Fintype.card ι * layerScale L k Ω c := by
          simp [layerScale]

end Contour

end LatticeGauge.Multiscale
