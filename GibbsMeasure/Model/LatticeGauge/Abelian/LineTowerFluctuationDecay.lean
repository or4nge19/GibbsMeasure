/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerFluctuation
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlockStep
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakened
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauScale
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScaleKernel
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.DecaySum

/-!
# The multiscale decay of the fluctuation curvatures and the local curvature of `H_k Q_k`

The fluctuation curvature of a coordinate of level `i` of the photon tower is the curvature of
`H_m Sq_i e_l`, `m` the number of levels below (`towerFluctCurvature_zero`,
`towerFluctCurvature_succ`). By the kernel bounds of `H_m` and `Sq_i`, uniform in the level and
the torus (`exists_lineBlockStep_bounds`, `exists_isExpLocal_sliceCovarianceRoot`), it decays
exponentially at the scale `L^m` of its level, with the amplitude `L^{-2m} L^{(4-d)m/2}`
(`exists_abs_curl_lineLandauMinimizer_sliceSqrt_le`). Summed over the coordinates of one level,
`∑_l |T e_l(p)| ∑_{d(q, p) ≥ D} |T e_l(q)| ≤ K e^{-β D / L^m}`
(`exists_sum_abs_curl_mul_sum_far_abs_curl_le`): the factor `L^{md}` of the sum over the fine
sites cancels the amplitude squared. Summing over the levels
(`exists_sum_abs_towerFluctCurvature_mul_le`):

**Theorem** (`exists_abs_curl_lineLandauMinimizer_iterLineAverage_sub_le`). For odd `L` there are
`K, β > 0` depending on `d` and `L` only such that, for every `k`, `N`, every fine field `A₀` on
`(ℤ/L^k N)^ι`, every constant curvature `f` and every plaquette `p`: if `curl A₀ = f` on the
plaquettes within fine distance `D > 0` of `p` and `|curl A₀ - f| ≤ M` everywhere, then

  `|curl (H_k Q_k A₀)(p) - f(p)| ≤ M ∑_{m < k} K e^{-β D / L^m}`.

With `D = L^k r` (`r` in units of the blocks of `Q_k`) and `L ≥ 2` the sum is at most
`q / (1 - q)`, `q = e^{-β r L}` (`Real.sum_range_exp_neg_mul_div_pow_le`): the Abelian
background of a field of constant curvature `f` near `p` has curvature `f` near `p` up to
`M K q / (1 - q)`, uniformly in `k` and the torus.

**What this is not.** It is the Abelian curvature input to [CA] Lemma 10.4
`lem-coefficient-bounds` (II)–(iii), not (iii) itself: (iii) is the coefficient identity
`β^r[A^{r'} ∘ U_k] = δ_{rr'}` for the non-Abelian background `U_k = exp (i H_k V)`, and the step
from the curvature bound to the coefficients is not formalised here. The error is small relative
to `|f|` only if `M = O(|f|)`; on a torus `M ≥ |f|` is forced, since a periodic field has zero
total flux in every plane (`sum_mul_curl_eq_zero`).
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Relabelling the side of the torus -/

section Cast

variable {M M' : ℕ}

/-- The links of `(ℤ/M)^ι` read in `(ℤ/M')^ι`, for `M = M'` (`siteCast`). -/
abbrev linkCast (h : M = M') : LatticeLink (ι → ZMod M) ι ≃ LatticeLink (ι → ZMod M') ι :=
  LatticeLink.congr (siteCast h) (Equiv.refl ι)

/-- The plaquettes of `(ℤ/M)^ι` read in `(ℤ/M')^ι`, for `M = M'` (`siteCast`). -/
abbrev plaquetteCast (h : M = M') :
    LatticePlaquette (ι → ZMod M) ι ≃ LatticePlaquette (ι → ZMod M') ι :=
  LatticePlaquette.congrSite (siteCast h)

omit [Fintype ι] in
theorem plaquetteTransport_apply' (h : M = M') (F : LatticePlaquette (ι → ZMod M) ι → ℝ)
    (p : LatticePlaquette (ι → ZMod M') ι) :
    plaquetteTransport h F p = F (plaquetteCast h.symm p) := by
  subst h
  change F p = F _
  congr 1
  ext <;> simp [LatticePlaquette.congrSite, siteCast]

theorem linkTransport_single (h : M = M') (l : LatticeLink (ι → ZMod M) ι) :
    linkTransport h (Pi.single l 1) = Pi.single (linkCast h l) 1 := by
  subst h
  rw [linkTransport_self]
  congr 1
  ext <;> simp [siteCast]

theorem torusDist_plaquetteCast (h : M = M') (p q : LatticePlaquette (ι → ZMod M) ι) :
    torusDist (plaquetteCast h p).site (plaquetteCast h q).site = torusDist p.site q.site :=
  torusDist_siteCast h p.site q.site

end Cast

/-! ### Sums over plaquettes and links -/

section Sums

/-- The sum of a site function over the plaquettes is at most `d²` times its sum over the sites. -/
theorem sum_plaquette_site_le {X : Type*} [Fintype X] {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ q : LatticePlaquette X ι, g q.site ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ x, g x := by
  classical
  rw [← Equiv.sum_comp LatticePlaquette.equivProd.symm, Fintype.sum_prod_type]
  have hs : ∀ x (o : {o : ι × ι // o.1 < o.2}),
      (LatticePlaquette.equivProd.symm (x, o) : LatticePlaquette X ι).site = x := fun _ _ ↦ rfl
  simp only [hs, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ ↦ hg x)
  have hc : Fintype.card {o : ι × ι // o.1 < o.2} ≤ Fintype.card ι ^ 2 :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod, sq])
  exact_mod_cast hc


end Sums

/-! ### The kernel of the top level -/

section Head

variable {L : ℕ} [NeZero L]

variable (L) in
/-- The block of side `L^m` of a site of the fine torus `(ℤ/L^m M)^ι` above `(ℤ/M)^ι`. -/
def towerBlock (m M : ℕ) (x : ι → ZMod (towerSize L M m)) : ι → ZMod M :=
  torusBlockIndex (L ^ m) M fun τ ↦
    ZMod.ringEquivCongr (towerSize_eq_towerSize_pow (L := L) m) (x τ)

/-- **The curvature of `H_m e_l` decays at the block scale**:
`|curl (H_m e_l)(p)| ≤ C L^{-2m} e^{-γ d(⌊p⌋, l)}`, uniformly in `m` and the torus. -/
theorem exists_abs_curl_lineLandauMinimizer_single_le (hL : Odd L) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (m M : ℕ) [NeZero M] (l : LatticeLink (ι → ZMod M) ι)
      (p : LatticePlaquette (ι → ZMod (towerSize L M m)) ι),
      |curl (Pi.single · 1) (lineLandauMinimizer L M m (Pi.single l 1)) p| ≤
        C * ((L : ℝ) ^ m)⁻¹ ^ 2 * Real.exp (-(γ * torusDist (towerBlock L m M p.site) l.site)) := by
  obtain ⟨C, γ, hγ, h⟩ := exists_lineBlockStep_bounds (ι := ι) L hL (θ := 0) le_rfl one_pos
  have hd : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  refine ⟨2 * max C 0, γ / (Fintype.card ι + 1), by positivity, by positivity,
    fun m M _ l p ↦ ?_⟩
  obtain ⟨-, -, -, -, h5, -⟩ := h m M
  have hLm : (0 : ℝ) < (L : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) m
  set E := Real.exp (-(γ * ‖fun σ ↦ (towerBlock L m M p.site σ - l.site σ).valMinAbs‖))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hdiff : ∀ μ α : ι,
      |lineLandauMinimizer L M m (Pi.single l 1) ⟨p.site + Pi.single α 1, μ⟩ -
        lineLandauMinimizer L M m (Pi.single l 1) ⟨p.site, μ⟩| ≤
        max C 0 * ((L : ℝ) ^ m)⁻¹ ^ 2 * E := fun μ α ↦ by
    have h1 := h5 l.site l.dir p.site μ α
    rw [abs_mul, abs_of_pos hLm] at h1
    have h2 : C * ((L : ℝ) ^ m)⁻¹ * E ≤ max C 0 * ((L : ℝ) ^ m)⁻¹ * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (inv_pos.2 hLm).le) hE
    have h3 := h1.trans h2
    rw [← le_div_iff₀' hLm] at h3
    calc _ ≤ max C 0 * ((L : ℝ) ^ m)⁻¹ * E / (L : ℝ) ^ m := h3
      _ = max C 0 * ((L : ℝ) ^ m)⁻¹ ^ 2 * E := by field_simp
  have hcurl : curl (Pi.single · 1) (lineLandauMinimizer L M m (Pi.single l 1)) p =
      (lineLandauMinimizer L M m (Pi.single l 1) ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        lineLandauMinimizer L M m (Pi.single l 1) ⟨p.site, p.dir2⟩) -
      (lineLandauMinimizer L M m (Pi.single l 1) ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
        lineLandauMinimizer L M m (Pi.single l 1) ⟨p.site, p.dir1⟩) := by
    rw [curl_apply]
    ring
  have hnorm : E ≤ Real.exp (-(γ / (Fintype.card ι + 1) *
      torusDist (towerBlock L m M p.site) l.site)) :=
    exp_neg_mul_norm_le_exp_neg_mul_torusDist (by positivity)
      (by rw [div_mul_cancel₀ _ hd.ne']) _ _
  rw [hcurl]
  calc _ ≤ max C 0 * ((L : ℝ) ^ m)⁻¹ ^ 2 * E + max C 0 * ((L : ℝ) ^ m)⁻¹ ^ 2 * E :=
        (abs_sub _ _).trans (add_le_add (hdiff _ _) (hdiff _ _))
    _ = 2 * max C 0 * ((L : ℝ) ^ m)⁻¹ ^ 2 * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)

/-- **The fluctuation curvature of the top level decays at its scale**:
`|curl (H_m Sq_m e_l)(p)| ≤ A L^{-2m} √s_m e^{-β d(⌊p⌋, l)}`, `s_m = L^{(4 - d) m}`, uniformly in
`m` and the torus. -/
theorem exists_abs_curl_lineLandauMinimizer_sliceSqrt_le (hL : Odd L) :
    ∃ A β : ℝ, 0 ≤ A ∧ 0 < β ∧ ∀ (m N : ℕ) [NeZero N] (l : LatticeLink (ι → ZMod (L * N)) ι)
      (p : LatticePlaquette (ι → ZMod (towerSize L (L * N) m)) ι),
      |curl (Pi.single · 1)
          (lineLandauMinimizer L (L * N) m (sliceSqrt ι L N m *ᵥ Pi.single l 1)) p| ≤
        A * (((L : ℝ) ^ m)⁻¹ ^ 2 * √(((L : ℝ) ^ m) ^ 4 / ((L : ℝ) ^ m) ^ Fintype.card ι)) *
          Real.exp (-(β * torusDist (towerBlock L m (L * N) p.site) l.site)) := by
  classical
  obtain ⟨C, γ, hC, hγ, hH⟩ := exists_abs_curl_lineLandauMinimizer_single_le (ι := ι) hL
  obtain ⟨CR, γR, hCR, hγR, hR⟩ := exists_isExpLocal_sliceCovarianceRoot (ι := ι) L hL
  set d := Fintype.card ι
  set aC : ℝ := (1 + (L : ℝ) ^ d / L) * Real.exp (d * L + 2 * L)
  have haC : 0 ≤ aC := by positivity
  set βS := min 1 γR / 2
  have hβS : 0 < βS := by positivity
  set aS := aC * CR * (d * (2 / (1 - Real.exp (-βS))) ^ d)
  have haS : 0 ≤ aS := by have := two_div_one_sub_exp_neg_pos hβS; positivity
  set β₀ := min γ βS / 2
  have hβ₀ : 0 < β₀ := by positivity
  set κ := (d : ℝ) * (2 / (1 - Real.exp (-β₀))) ^ d
  have hκ : 0 ≤ κ := by have := two_div_one_sub_exp_neg_pos hβ₀; positivity
  refine ⟨C * aS * κ, β₀, by positivity, hβ₀, fun m N _ l p ↦ ?_⟩
  set s : ℝ := ((L : ℝ) ^ m) ^ 4 / ((L : ℝ) ^ m) ^ d
  let H := lineLandauMinimizer (ι := ι) L (L * N) m
  let G := sliceSqrt ι L N m
  -- the kernels
  let F : Matrix (LatticePlaquette (ι → ZMod (towerSize L (L * N) m)) ι)
      (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
    fun q l' ↦ curl (Pi.single · 1) (H (Pi.single l' 1)) q
  have hF : ∀ q l', |F q l'| ≤ C * ((L : ℝ) ^ m)⁻¹ ^ 2 *
      Real.exp (-(γ * torusDist (towerBlock L m (L * N) q.site) l'.site)) :=
    fun q l' ↦ hH m (L * N) l' q
  have hP := (isExpLocal_sliceCoordinate (ι := ι) (N := N) hL).mul_link (hR m N) haC hCR one_pos
    hγR
  have hG : ∀ l' l'' : LatticeLink (ι → ZMod (L * N)) ι, |G l' l''| ≤
      √s * aS * Real.exp (-(βS * torusDist l'.site l''.site)) := fun l' l'' ↦ by
    have h1 := hP l' l''
    rw [show G l' l'' = √s * (sliceCoordinate ι L N * sliceCovarianceRoot ι L N m) l' l'' from rfl,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have hmul := abs_mul_apply_le_of_exp
    (fun q : LatticePlaquette (ι → ZMod (towerSize L (L * N) m)) ι ↦
      towerBlock L m (L * N) q.site) (fun l' : LatticeLink (ι → ZMod (L * N)) ι ↦ l'.site)
    (fun l' : LatticeLink (ι → ZMod (L * N)) ι ↦ l'.site) (by positivity)
    (by positivity) hγ.le hβS.le hF hG
    (fun q ↦ sum_exp_neg_mul_torusDist_link_le _ hβ₀) p l
  have hval : (F * G) p l =
      curl (Pi.single · 1) (H (G *ᵥ Pi.single l 1)) p := by
    let Φ : (LatticeLink (ι → ZMod (L * N)) ι → ℝ) →ₗ[ℝ]
        LatticePlaquette (ι → ZMod (towerSize L (L * N) m)) ι → ℝ :=
      (curl (Pi.single · 1)) ∘ₗ H
    change _ = Φ (G *ᵥ Pi.single l 1) p
    have hsingle (l' : LatticeLink (ι → ZMod (L * N)) ι) :
        (fun j ↦ if l' = j then (1 : ℝ) else 0) = Pi.single l' 1 := by
      funext j
      rw [Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [LinearMap.pi_apply_eq_sum_univ Φ, Finset.sum_apply, Matrix.mul_apply]
    refine sum_congr rfl fun l' _ ↦ ?_
    rw [hsingle, mulVec_single_one, mul_comm, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [← hval]
  calc |(F * G) p l| ≤ C * ((L : ℝ) ^ m)⁻¹ ^ 2 * (√s * aS) * κ *
        Real.exp (-(β₀ * torusDist (towerBlock L m (L * N) p.site) l.site)) := hmul
    _ = _ := by ring

/-- **The top level of the tower, summed against far plaquettes**:
`∑_l |T e_l(p)| ∑_{d(q, p) ≥ D} |T e_l(q)| ≤ K e^{-β D / L^m}`, uniformly in `m` and the torus.
The sum over the fine plaquettes gives `L^{md}`, which cancels the amplitude squared. -/
theorem exists_sum_abs_curl_mul_sum_far_abs_curl_le (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (m N : ℕ) [NeZero N]
      (p : LatticePlaquette (ι → ZMod (towerSize L (L * N) m)) ι) (D : ℝ),
      ∑ l : LatticeLink (ι → ZMod (L * N)) ι,
        |curl (Pi.single · 1)
            (lineLandauMinimizer L (L * N) m (sliceSqrt ι L N m *ᵥ Pi.single l 1)) p| *
          ∑ q with D ≤ torusDist q.site p.site,
            |curl (Pi.single · 1)
              (lineLandauMinimizer L (L * N) m (sliceSqrt ι L N m *ᵥ Pi.single l 1)) q| ≤
        K * Real.exp (-(β * D / (L : ℝ) ^ m)) := by
  obtain ⟨A, β, hA, hβ, hk⟩ := exists_abs_curl_lineLandauMinimizer_sliceSqrt_le (ι := ι) hL
  have hβ2 : 0 < β / 2 := by positivity
  have hκ0 := two_div_one_sub_exp_neg_pos hβ2
  refine ⟨A ^ 2 * Real.exp (β / 2 * Fintype.card ι) *
      ((Fintype.card ι : ℝ) * (2 / (1 - Real.exp (-(β / 2)))) ^ Fintype.card ι) *
      ((Fintype.card ι : ℝ) ^ 2 * (2 / (1 - Real.exp (-(β / 2)))) ^ Fintype.card ι), β / 2,
    by positivity, hβ2, fun m N _ p D ↦ ?_⟩
  have : NeZero (L ^ m) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have hx : (0 : ℝ) < (L : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) m
  have hsq : 0 ≤ ((L : ℝ) ^ m) ^ 4 / ((L : ℝ) ^ m) ^ Fintype.card ι := by positivity
  -- far plaquettes have far blocks
  have hfar : ∀ q : LatticePlaquette (ι → ZMod (towerSize L (L * N) m)) ι,
      D ≤ torusDist q.site p.site → D / (L : ℝ) ^ m - Fintype.card ι ≤
        torusDist (towerBlock L m (L * N) p.site) (towerBlock L m (L * N) q.site) := by
    intro q hq
    have h := torusDist_le_mul_torusDist_torusBlockIndex (ι := ι) (n := L ^ m) (N := L * N)
      (fun τ ↦ ZMod.ringEquivCongr (towerSize_eq_towerSize_pow (L := L) (N := L * N) m)
        (p.site τ))
      (fun τ ↦ ZMod.ringEquivCongr (towerSize_eq_towerSize_pow (L := L) (N := L * N) m)
        (q.site τ))
    have e := torusDist_siteCast (ι := ι)
      (towerSize_eq_towerSize_pow (L := L) (N := L * N) m) p.site q.site
    have h' : torusDist p.site q.site ≤ (L : ℝ) ^ m *
        torusDist (towerBlock L m (L * N) p.site) (towerBlock L m (L * N) q.site) +
          Fintype.card ι * ((L : ℝ) ^ m - 1) := by
      have := (le_of_eq e.symm).trans h
      simpa [towerBlock] using this
    rw [torusDist_comm] at hq
    rw [sub_le_iff_le_add, div_le_iff₀ hx]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  -- the sums
  have hSq : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      ∑ q : LatticePlaquette (ι → ZMod (towerSize L (L * N) m)) ι,
        Real.exp (-(β / 2 * torusDist (towerBlock L m (L * N) q.site) l.site)) ≤
        (Fintype.card ι : ℝ) ^ 2 * (((L : ℝ) ^ m) ^ Fintype.card ι *
          (2 / (1 - Real.exp (-(β / 2)))) ^ Fintype.card ι) := by
    intro l
    refine (sum_plaquette_site_le (g := fun y : ι → ZMod (towerSize L (L * N) m) ↦
      Real.exp (-(β / 2 * torusDist (towerBlock L m (L * N) y) l.site)))
      fun _ ↦ (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    let e : (ι → ZMod (towerSize L (L * N) m)) ≃ (ι → ZMod (L ^ m * (L * N))) :=
      Equiv.piCongrRight fun _ ↦
        (ZMod.ringEquivCongr (towerSize_eq_towerSize_pow (L := L) (N := L * N) m)).toEquiv
    have he := Equiv.sum_comp e fun y : ι → ZMod (L ^ m * (L * N)) ↦
      Real.exp (-(β / 2 * torusDist (torusBlockIndex (L ^ m) (L * N) y) l.site))
    have hc := sum_comp_torusBlockIndex (ι := ι) (n := L ^ m) (N := L * N)
      fun z ↦ Real.exp (-(β / 2 * torusDist z l.site))
    have hz : ∑ z : ι → ZMod (L * N), Real.exp (-(β / 2 * torusDist z l.site)) ≤
        (2 / (1 - Real.exp (-(β / 2)))) ^ Fintype.card ι := by
      calc _ = ∑ z : ι → ZMod (L * N), Real.exp (-(β / 2 * torusDist l.site z)) :=
            sum_congr rfl fun z _ ↦ by rw [torusDist_comm]
        _ ≤ _ := sum_exp_neg_mul_torusDist_le _ hβ2
    calc ∑ y : ι → ZMod (towerSize L (L * N) m),
          Real.exp (-(β / 2 * torusDist (towerBlock L m (L * N) y) l.site))
        = ∑ y : ι → ZMod (L ^ m * (L * N)),
          Real.exp (-(β / 2 * torusDist (torusBlockIndex (L ^ m) (L * N) y) l.site)) := he
      _ = ((L ^ m : ℕ) : ℝ) ^ Fintype.card ι * ∑ z : ι → ZMod (L * N),
          Real.exp (-(β / 2 * torusDist z l.site)) := hc
      _ ≤ _ := by
          rw [Nat.cast_pow]
          exact mul_le_mul_of_nonneg_left hz (by positivity)
  have hsum := sum_abs_mul_sum_filter_abs_le_of_le_exp_neg torusDist torusDist_triangle
      torusDist_comm
    (fun (l : LatticeLink (ι → ZMod (L * N)) ι)
      (q : LatticePlaquette (ι → ZMod (towerSize L (L * N) m)) ι) ↦
      curl (Pi.single · 1)
        (lineLandauMinimizer L (L * N) m (sliceSqrt ι L N m *ᵥ Pi.single l 1)) q)
    (fun q ↦ towerBlock L m (L * N) q.site) (fun l ↦ l.site)
    (a := A * (((L : ℝ) ^ m)⁻¹ ^ 2 * √(((L : ℝ) ^ m) ^ 4 / ((L : ℝ) ^ m) ^ Fintype.card ι)))
    (by positivity) hβ (fun l q ↦ hk m N l q) (fun q ↦ D ≤ torusDist q.site p.site) p
    (fun q hq ↦ hfar q hq) (by positivity) hSq (sum_exp_neg_mul_torusDist_link_le _ hβ2)
  refine hsum.trans (le_of_eq ?_)
  have hamp : (A * (((L : ℝ) ^ m)⁻¹ ^ 2 * √(((L : ℝ) ^ m) ^ 4 / ((L : ℝ) ^ m) ^ Fintype.card ι)))
      ^ 2 * ((L : ℝ) ^ m) ^ Fintype.card ι = A ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hsq]
    field_simp
  have hexp : Real.exp (-(β / 2 * (D / (L : ℝ) ^ m - Fintype.card ι))) =
      Real.exp (β / 2 * Fintype.card ι) * Real.exp (-(β / 2 * D / (L : ℝ) ^ m)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp, ← hamp]
  ring

end Head

/-! ### The levels of the tower -/

section Levels

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem single_inr_apply_inr {k N : ℕ} (c c' : TowerFluctCoord ι L N k) :
    (Pi.single (Sum.inr c) 1 : TowerCoord ι L N k → ℝ) (Sum.inr c') = if c' = c then 1 else 0 := by
  classical
  rw [Pi.single_apply]
  exact if_congr Sum.inr_injective.eq_iff rfl rfl

/-- **The fluctuation curvature of the top level** is the curvature of `H_m Sq_m e_l`,
relabelled. -/
theorem towerFluctCurvature_zero (hL : Odd L) (m N : ℕ) [NeZero N]
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    towerFluctCurvature ι L (m + 1) N ⟨0, l⟩ = plaquetteTransport (towerSize_succ' m).symm
      (curl (Pi.single · 1)
        (lineLandauMinimizer L (L * N) m (sliceSqrt ι L N m *ᵥ Pi.single l 1))) := by
  classical
  rw [towerFluctCurvature_eq, towerField_succ, curl_linkTransport]
  congr 1
  have hhead : (towerFluctCoord ι L
      (Pi.single (.inr ⟨0, l⟩) 1 : TowerCoord ι L N (m + 1) → ℝ)).head = Pi.single l 1 := by
    funext l'
    change (Pi.single (Sum.inr ⟨0, l⟩) 1 : TowerCoord ι L N (m + 1) → ℝ) (Sum.inr ⟨0, l'⟩) = _
    rw [single_inr_apply_inr, Pi.single_apply]
    exact if_congr sigma_mk_injective.eq_iff rfl rfl
  have htail : (towerFluctCoord ι L
      (Pi.single (.inr ⟨0, l⟩) 1 : TowerCoord ι L N (m + 1) → ℝ)).tail = 0 := by
    funext i
    have h0 : towerFluctCoord ι L (Pi.single (.inr ⟨0, l⟩) 1 : TowerCoord ι L N (m + 1) → ℝ)
        i.succ = 0 := by
      funext l'
      change (Pi.single (Sum.inr ⟨0, l⟩) 1 : TowerCoord ι L N (m + 1) → ℝ)
        (Sum.inr ⟨i.succ, l'⟩) = 0
      rw [single_inr_apply_inr]
      exact ite_eq_right_iff.2 fun h ↦ absurd (congrArg Sigma.fst h) (Fin.succ_ne_zero i)
    simp only [TowerFluct.tail, h0, map_zero]
    rfl
  rw [hhead, htail, map_zero, zero_add, curl_towerField_zero hL]

/-- **The fluctuation curvatures of the lower levels** are those of the tower above `(ℤ/L N)^ι`,
relabelled. -/
theorem towerFluctCurvature_succ (k N : ℕ) [NeZero N] (i : Fin k)
    (l : LatticeLink (ι → ZMod (towerSize L N (i + 1 + 1))) ι) :
    towerFluctCurvature ι L (k + 1) N ⟨i.succ, l⟩ = plaquetteTransport (towerSize_succ' k).symm
      (towerFluctCurvature ι L k (L * N) ⟨i, linkCast (towerSize_succ' (i + 1)) l⟩) := by
  classical
  rw [towerFluctCurvature_eq, towerFluctCurvature_eq, towerField_succ, curl_linkTransport]
  congr 1
  have hhead : (towerFluctCoord ι L
      (Pi.single (.inr ⟨i.succ, l⟩) 1 : TowerCoord ι L N (k + 1) → ℝ)).head = 0 := by
    funext l'
    change (Pi.single (Sum.inr ⟨i.succ, l⟩) 1 : TowerCoord ι L N (k + 1) → ℝ)
      (Sum.inr ⟨0, l'⟩) = 0
    rw [single_inr_apply_inr]
    exact ite_eq_right_iff.2 fun h ↦ absurd (congrArg Sigma.fst h).symm (Fin.succ_ne_zero i)
  have htail : (towerFluctCoord ι L
      (Pi.single (.inr ⟨i.succ, l⟩) 1 : TowerCoord ι L N (k + 1) → ℝ)).tail =
      towerFluctCoord ι L (Pi.single (.inr ⟨i, linkCast (towerSize_succ' (i + 1)) l⟩) 1 :
        TowerCoord ι L (L * N) k → ℝ) := by
    funext j
    by_cases hj : j = i
    · subst hj
      have h1 : towerFluctCoord ι L
          (Pi.single (.inr ⟨j.succ, l⟩) 1 : TowerCoord ι L N (k + 1) → ℝ) j.succ =
          Pi.single l 1 := by
        funext l'
        change (Pi.single (Sum.inr ⟨j.succ, l⟩) 1 : TowerCoord ι L N (k + 1) → ℝ)
          (Sum.inr ⟨j.succ, l'⟩) = _
        rw [single_inr_apply_inr, Pi.single_apply]
        exact if_congr sigma_mk_injective.eq_iff rfl rfl
      simp only [TowerFluct.tail, h1, linkTransport_single]
      funext l'
      change _ = (Pi.single (Sum.inr ⟨j, linkCast (towerSize_succ' (j + 1)) l⟩) 1 :
        TowerCoord ι L (L * N) k → ℝ) (Sum.inr ⟨j, l'⟩)
      rw [single_inr_apply_inr, Pi.single_apply]
      exact if_congr (sigma_mk_injective (i := j)
        (β := fun i : Fin k ↦ LatticeLink (ι → ZMod (towerSize L (L * N) (i + 1))) ι)).eq_iff.symm
        rfl rfl
    · have h1 : towerFluctCoord ι L
          (Pi.single (.inr ⟨i.succ, l⟩) 1 : TowerCoord ι L N (k + 1) → ℝ) j.succ = 0 := by
        funext l'
        change (Pi.single (Sum.inr ⟨i.succ, l⟩) 1 : TowerCoord ι L N (k + 1) → ℝ)
          (Sum.inr ⟨j.succ, l'⟩) = 0
        rw [single_inr_apply_inr]
        exact ite_eq_right_iff.2 fun h ↦ absurd (Fin.succ_injective _ (congrArg Sigma.fst h)) hj
      simp only [TowerFluct.tail, h1, map_zero]
      funext l'
      change (0 : ℝ) = (Pi.single (Sum.inr ⟨i, linkCast (towerSize_succ' (i + 1)) l⟩) 1 :
        TowerCoord ι L (L * N) k → ℝ) (Sum.inr ⟨j, l'⟩)
      rw [single_inr_apply_inr]
      exact (ite_eq_right_iff.2 fun h ↦ absurd (congrArg Sigma.fst h) hj).symm
  rw [hhead, htail, mulVec_zero, add_zero, map_zero]

end Levels

/-! ### The local curvature of `H_k Q_k` -/

section Transfer

variable {L : ℕ} [NeZero L]

/-- **The fluctuation curvatures summed against far plaquettes**, over all the levels:
`∑_c |T e_c(p)| ∑_{d(q, p) ≥ D} |T e_c(q)| ≤ ∑_{m < k} K e^{-β D / L^m}`, uniformly in `k` and the
torus. -/
theorem exists_sum_abs_towerFluctCurvature_mul_le (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N]
      (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (D : ℝ),
      ∑ c : TowerFluctCoord ι L N k, |towerFluctCurvature ι L k N c p| *
        ∑ q with D ≤ torusDist q.site p.site, |towerFluctCurvature ι L k N c q| ≤
      ∑ m ∈ range k, K * Real.exp (-(β * D / (L : ℝ) ^ m)) := by
  obtain ⟨K, β, hK, hβ, hhead⟩ := exists_sum_abs_curl_mul_sum_far_abs_curl_le (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k ↦ ?_⟩
  induction k with
  | zero =>
    intro N _ p D
    rw [Fintype.sum_sigma, Fin.sum_univ_zero, sum_range_zero]
  | succ k ih =>
    intro N _ p D
    have htr : ∀ (F : LatticePlaquette (ι → ZMod (towerSize L (L * N) k)) ι → ℝ) q,
        plaquetteTransport (towerSize_succ' (L := L) (N := N) k).symm F q =
          F (plaquetteCast (towerSize_succ' (L := L) (N := N) k) q) := fun F q ↦ by
      rw [plaquetteTransport_apply']
    have hq : ∀ F : LatticePlaquette (ι → ZMod (towerSize L (L * N) k)) ι → ℝ,
        ∑ q with D ≤ torusDist q.site p.site,
          |F (plaquetteCast (towerSize_succ' (L := L) (N := N) k) q)| =
        ∑ q with D ≤ torusDist q.site
          (plaquetteCast (towerSize_succ' (L := L) (N := N) k) p).site, |F q| := fun F ↦ by
      rw [sum_filter, sum_filter,
        ← Equiv.sum_comp (plaquetteCast (towerSize_succ' (L := L) (N := N) k))]
      simp only [torusDist_plaquetteCast]
    rw [Fintype.sum_sigma, Fin.sum_univ_succ, sum_range_succ, add_comm _ (K * _)]
    refine add_le_add ?_ ?_
    · calc _ = ∑ l : LatticeLink (ι → ZMod (L * N)) ι,
            |curl (Pi.single · 1)
              (lineLandauMinimizer L (L * N) k (sliceSqrt ι L N k *ᵥ Pi.single l 1))
              (plaquetteCast (towerSize_succ' (L := L) (N := N) k) p)| *
            ∑ q with D ≤ torusDist q.site
              (plaquetteCast (towerSize_succ' (L := L) (N := N) k) p).site,
              |curl (Pi.single · 1)
                (lineLandauMinimizer L (L * N) k (sliceSqrt ι L N k *ᵥ Pi.single l 1)) q| := by
            refine sum_congr rfl fun l _ ↦ ?_
            simp only [towerFluctCurvature_zero hL k N l, htr]
            rw [hq]
        _ ≤ _ := hhead k N _ D
    · have key := ih (L * N) (plaquetteCast (towerSize_succ' (L := L) (N := N) k) p) D
      rw [Fintype.sum_sigma] at key
      refine le_of_eq_of_le ?_ key
      refine sum_congr rfl fun i _ ↦ ?_
      refine Fintype.sum_equiv (linkCast (towerSize_succ' (L := L) (N := N) (i + 1))) _ _
        fun l ↦ ?_
      simp only [towerFluctCurvature_succ k N i l, htr]
      rw [hq]

/-- **The local curvature of the background**: if the curvature of a fine field `A₀` is a
constant curvature `f` within fine distance `D > 0` of the plaquette `p`, and `|curl A₀ - f| ≤ M`
everywhere, then `|curl (H_k Q_k A₀)(p) - f(p)| ≤ M ∑_{m < k} K e^{-β D / L^m}`, with `K`, `β`
depending on `d` and `L` only. -/
theorem exists_abs_curl_lineLandauMinimizer_iterLineAverage_sub_le (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N]
      (A₀ : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) (f : ι → ι → ℝ) (M D : ℝ)
      (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι), 0 < D →
      (∀ q, torusDist q.site p.site < D → curl (Pi.single · 1) A₀ q = f q.dir1 q.dir2) →
      (∀ q, |curl (Pi.single · 1) A₀ q - f q.dir1 q.dir2| ≤ M) →
      |curl (Pi.single · 1) (lineLandauMinimizer L N k (iterLineAverage L N k A₀)) p -
          f p.dir1 p.dir2| ≤ M * ∑ m ∈ range k, K * Real.exp (-(β * D / (L : ℝ) ^ m)) := by
  obtain ⟨K, β, hK, hβ, hS⟩ := exists_sum_abs_towerFluctCurvature_mul_le (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ A₀ f M D p hD hloc hM ↦ ?_⟩
  have hrep := congrFun (curl_sub_curl_lineLandauMinimizer_iterLineAverage_eq_sum hL k N A₀ f) p
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrep
  have hp : curl (Pi.single · 1) A₀ p = f p.dir1 p.dir2 := hloc p (by rw [torusDist_self]; exact hD)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM p)
  have hcoef : ∀ c : TowerFluctCoord ι L N k,
      |∑ q, (curl (Pi.single · 1) A₀ q - f q.dir1 q.dir2) * towerFluctCurvature ι L k N c q| ≤
        M * ∑ q with D ≤ torusDist q.site p.site, |towerFluctCurvature ι L k N c q| := by
    intro c
    rw [← sum_filter_add_sum_filter_not univ fun q ↦ D ≤ torusDist q.site p.site]
    have h0 : ∑ q with ¬ D ≤ torusDist q.site p.site,
        (curl (Pi.single · 1) A₀ q - f q.dir1 q.dir2) * towerFluctCurvature ι L k N c q = 0 :=
      sum_eq_zero fun q hq ↦ by
        rw [hloc q (not_le.1 (mem_filter.1 hq).2), sub_self, zero_mul]
    rw [h0, add_zero, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM q) (abs_nonneg _)
  calc |curl (Pi.single · 1) (lineLandauMinimizer L N k (iterLineAverage L N k A₀)) p -
        f p.dir1 p.dir2|
      = |curl (Pi.single · 1) A₀ p -
          curl (Pi.single · 1) (lineLandauMinimizer L N k (iterLineAverage L N k A₀)) p| := by
        rw [hp, abs_sub_comm]
    _ = |∑ c : TowerFluctCoord ι L N k, (∑ q, (curl (Pi.single · 1) A₀ q - f q.dir1 q.dir2) *
          towerFluctCurvature ι L k N c q) * towerFluctCurvature ι L k N c p| := by rw [hrep]
    _ ≤ ∑ c : TowerFluctCoord ι L N k, (M * ∑ q with D ≤ torusDist q.site p.site,
          |towerFluctCurvature ι L k N c q|) * |towerFluctCurvature ι L k N c p| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcoef c) (abs_nonneg _)
    _ = M * ∑ c : TowerFluctCoord ι L N k, |towerFluctCurvature ι L k N c p| *
          ∑ q with D ≤ torusDist q.site p.site, |towerFluctCurvature ι L k N c q| := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ ↦ ?_
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS k N p D) hM0


end Transfer

end LatticeGauge.Abelian
