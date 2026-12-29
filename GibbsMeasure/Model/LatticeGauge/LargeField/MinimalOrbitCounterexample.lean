/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# The literal Proposition 8 hypothesis of the minimal-orbit reduction is false

T. Bałaban, CMP 102 (1985) 277 (CMP 102b), Proposition 8 (F.md:173) bounds the minimal
critical configurations of (6) on the observations of the domains. The earlier hypothesis `h₈` of
`exists_isMinimalConfiguration_of_step` read it on the minimal configurations of the whole
current class of a region `X` (`domainRegularSet … (current …) … Ω k X`). On `X = univ` this is
false (rs33 §2, Divergences T1-H8-FORM): a
single `SU(2)` defect away from a one-cube domain `Ω₀` is a global minimum of the action on `Ω₀`
(which does not read it) with flat data, lies in the class at `B₅ε₁` and not in the class at
`B₃ε₁`.

* `exists_isMinimalConfiguration_not_mem_domainRegularSet`: for all `0 < B₃ < B₅`, every cap
  `a > 0`, block factor `L`, torus `N`, cube side `M ≥ 1` with `M + 2 < LN`, every `ϱ` and every
  `d ≥ 2`: there are `0 < ε₁ < a` with `B₅ε₁ < a`, a domain sequence of depth `1` with `Ω₀` a cube
  of side `M`, data with (7) at `ε₁` and a minimal configuration of the action on `Ω₀` among the
  fields of the class at `B₅ε₁` on the torus with these data, not in the class at `B₃ε₁`. So the
  earlier hypothesis `h₈` of the reduction at `K = 1`, `X = univ` fails for every pair `B₃ < B₅`.
* host lemmas: `LatticePlaquette.exists_mem_sub_apply_of_meets` (the links of a plaquette meeting
  `Ξ` start within one step of `Ξ` in every coordinate), `norm_coe_squareHolonomy_sub_one_le` (a
  square of unitaries is within the sum of the link defects of `1`),
  `Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt` (`1` is not isolated in `SU(2)`),
  `mixedLink_mixedData_one` and `mixedCurvatureSmall_mixedData_one` (the flat data have (7) at
  every `ε₁ > 0`).

The printed Proposition 8 reads the observations meeting the domains (CMP 102b (2) at `Ω₀`), on
which the defect is flat; `h₈` is now stated in that form (`exists_isMinimalConfiguration_of_step`:
the critical configurations of the class of `D⋆ ∂U` on `Ω₀`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The links of a plaquette meeting `Ξ` start within one step of `Ξ`** in every coordinate. -/
theorem LatticePlaquette.exists_mem_sub_apply_of_meets {n : ℕ}
    {p : LatticePlaquette (ι → ZMod n) ι} {Ξ : Set (ι → ZMod n)}
    (hp : p.Meets (Pi.single · 1) Ξ) {l : LatticeLink (ι → ZMod n) ι}
    (hl : l ∈ p.links (Pi.single · 1)) (κ : ι) :
    ∃ y ∈ Ξ, l.site κ - y κ = 0 ∨ l.site κ - y κ = 1 ∨ l.site κ - y κ = -1 := by
  have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  rcases hp with hy | hy | hy | hy <;> refine ⟨_, hy, ?_⟩ <;>
    rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.single_apply] <;> (try split_ifs) <;> (try subst_vars) <;>
    simp_all

omit [Fintype ι] [LinearOrder ι] in
/-- **A square of unitaries is within the sum of its link defects of `1`.** -/
theorem norm_coe_squareHolonomy_sub_one_le {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    {X : Type*} [Add X] (e : ι → X) (U : LatticeLink X ι → unitary A) (x : X) (μ ν : ι) :
    ‖((squareHolonomy e U x μ ν : unitary A) : A) - 1‖ ≤
      ‖(U ⟨x, μ⟩ : A) - 1‖ + ‖(U ⟨x + e μ, ν⟩ : A) - 1‖ + ‖(U ⟨x + e ν, μ⟩ : A) - 1‖ +
        ‖(U ⟨x, ν⟩ : A) - 1‖ := by
  have h2 (u v : unitary A) : ‖((u * v : unitary A) : A) - 1‖ ≤ ‖(u : A) - 1‖ + ‖(v : A) - 1‖ := by
    have e : ((u * v : unitary A) : A) - 1 = (u : A) * ((v : A) - 1) + ((u : A) - 1) := by
      simp only [Submonoid.coe_mul]
      noncomm_ring
    rw [e, add_comm (‖(u : A) - 1‖)]
    exact (norm_add_le _ _).trans (by rw [CStarRing.norm_coe_unitary_mul])
  unfold squareHolonomy
  refine (h2 _ _).trans ?_
  rw [CStarRing.norm_coe_unitary_inv_sub_one]
  refine add_le_add ((h2 _ _).trans ?_) le_rfl
  rw [CStarRing.norm_coe_unitary_inv_sub_one]
  exact add_le_add (h2 _ _) le_rfl

end LatticeGauge

namespace Matrix.specialUnitaryGroup

/-- **`1` is not isolated in `SU(2)`**: for every `r > 0` there is `g ∈ SU(2)` with
`0 < ‖g - 1‖ < r` (`g = diag(e^{it}, e^{-it})`, `‖g - 1‖ = 2 sin(t/2) ≤ t`). -/
theorem exists_norm_sub_one_pos_lt {r : ℝ} (hr : 0 < r) :
    ∃ g : specialUnitaryGroup (Fin 2) ℂ, 0 < ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ∧
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < r := by
  set t : ℝ := min r 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have htr : t < r := by
    have := min_le_left r 1
    linarith
  have ht1 : t < 1 := by
    have := min_le_right r 1
    linarith
  set d : Fin 2 → ℂ := ![Complex.exp (Complex.I * t), Complex.exp (Complex.I * ((-t : ℝ) : ℂ))]
    with hd
  have hconj (x : ℝ) : star (Complex.exp (Complex.I * x)) * Complex.exp (Complex.I * x) = 1 := by
    have hs : star (Complex.exp (Complex.I * x)) = Complex.exp (-(Complex.I * x)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp
    rw [hs, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hmem : diagonal d ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, det_diagonal, Fin.prod_univ_two]
    refine ⟨?_, ?_⟩
    · rw [← diagonal_one]
      congr 1
      funext i
      fin_cases i
      · exact hconj t
      · exact hconj (-t)
    · simp only [hd, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_add]
      push_cast
      simp
  have hsub : (diagonal d : Matrix (Fin 2) (Fin 2) ℂ) - 1 = diagonal (d - 1) := by
    rw [← diagonal_one, diagonal_sub]
    rfl
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · change 0 < ‖(diagonal d : Matrix (Fin 2) (Fin 2) ℂ) - 1‖
    rw [hsub, l2_opNorm_diagonal]
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm (d - 1) 0)
    simp only [hd, Pi.sub_apply, Matrix.cons_val_zero, Pi.one_apply,
      Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs]
    have hs : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
    rw [abs_of_pos hs]
    norm_num
    exact hs
  · change ‖(diagonal d : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < r
    rw [hsub, l2_opNorm_diagonal]
    refine (pi_norm_lt_iff hr).2 fun i ↦ ?_
    fin_cases i
    · refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_lt ?_
      rw [Real.norm_eq_abs, abs_of_pos ht0]
      exact htr
    · refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_lt ?_
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
      exact htr

end Matrix.specialUnitaryGroup

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **The mixed data of the flat field are flat** on every bond of every level. -/
theorem mixedLink_mixedData_one (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (i : Fin (K + 1))
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    mixedLink Ω (mixedData Ω (1 : LevelField ι n L N K)) i b = 1 := by
  have h1 (j : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω j)) :
      mixedData Ω (1 : LevelField ι n L N K) j b = 1 := by
    simp only [mixedData, finestAverage_one_apply]
  unfold mixedLink
  split_ifs with hb hi
  · exact h1 i _
  · have he : extendRetained Ω (mixedData Ω (1 : LevelField ι n L N K)) ⟨i + 1, by omega⟩ = 1 := by
      funext c
      simp only [extendRetained, Pi.one_apply]
      split_ifs
      · exact h1 _ _
      · rfl
    rw [he]
    exact congrFun torusSpecialUnitaryBlockAverageMap_one b
  · rfl

/-- **Witness of (7)**: the flat data have small mixed curvature at every `ε₁ > 0`. -/
theorem mixedCurvatureSmall_mixedData_one (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    MixedCurvatureSmall Ω ε₁ (mixedData Ω (1 : LevelField ι n L N K)) := by
  intro i p _
  have h : mixedHolonomy Ω (mixedData Ω (1 : LevelField ι n L N K)) i p = 1 := by
    simp only [mixedHolonomy, plaquetteHolonomy, squareHolonomy, mixedLink_mixedData_one,
      mul_one, inv_one]
  rw [h]
  simpa using hε₁

/-- **The earlier literal `h₈` of the minimal-orbit reduction is false** (rs33 §2, (7.1);
Divergences T1-H8-FORM): for every block factor `L`, torus `N`, cube side `M ≥ 1` with `M + 2 < LN`,
every `ϱ`, all constants `0 < B₃ < B₅`, every cap `a > 0` and every `d ≥ 2`, there are `0 < ε₁ < a`
with `B₅ε₁ < a`, a domain sequence `Ω` of depth `1` with `Ω₀` a nonempty cube, data `Φ` with (7) at
`ε₁` (the flat data) and an `SU(2)` field `U` minimal for the action on `Ω₀` among the fields of
`𝔘_1({Ω_j}, B₅ε₁)` on the torus with the data `Φ` (CMP 102b (6); `IsDomainMinimiser` on the
domains truncated after one step, region the torus), which is not in `𝔘_1({Ω_j}, B₃ε₁)` (CMP 102b
(8)). `U` is `1` except one link `D = diag(e^{it}, e^{-it})` away from the plaquettes
meeting `Ω₀`, and `ε₁ = 2m / (B₃ + B₅)` for the largest plaquette defect or current `m` of `U`. -/
theorem exists_isMinimalConfiguration_not_mem_domainRegularSet [Nontrivial ι] {L N M : ℕ}
    [NeZero L] [NeZero N] (hM : 0 < M) (hMN : M + 2 < L * N) (ϱ : ℝ) {B₃ B₅ : ℝ}
    (hB₃ : 0 < B₃) (hB : B₃ < B₅) {a : ℝ} (ha : 0 < a) :
    ∃ (ε₁ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (Φ : MixedField ι (Fin 2) L N 1 (truncatedDomains Ω 1))
      (U : LevelField ι (Fin 2) L N 1),
      0 < ε₁ ∧ ε₁ < a ∧ B₅ * ε₁ < a ∧ (Ω 0).Nonempty ∧ IsDomainSequence L N 1 M ϱ Ω ∧
      MixedCurvatureSmall (truncatedDomains Ω 1) ε₁ Φ ∧
      IsDomainMinimiser (current (Pi.single · 1) (Matrix.tracelessPartCLM (Fin 2)) 1)
        (fun _ ↦ B₅ * ε₁) (fun _ ↦ B₅ * ε₁) (truncatedDomains Ω 1) 1 Set.univ Φ U ∧
      U ∉ (domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM (Fin 2)) 1) L
        (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) Ω 1 Set.univ).preimage toUnitaryLevelField := by
  classical
  obtain ⟨μ₀, ν₀, hμν⟩ := exists_pair_lt ι
  have hn : towerSize L N 1 = L * N := rfl
  have : Fact (1 < towerSize L N 1) := ⟨by omega⟩
  -- the cube `Ω₀` of side `M` and the domains
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (ι → ZMod (towerSize L N 1)),
      ∀ x, x ∈ Q ↔ ∀ κ, (x κ).val < M :=
    ⟨Finset.univ.filter fun x ↦ ∀ κ, (x κ).val < M, fun x ↦ by simp⟩
  obtain ⟨Ω, hΩ0, hΩ1⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
      Ω 0 = Q ∧ ∀ j ≠ 0, Ω j = ∅ :=
    ⟨fun j ↦ if j = 0 then Q else ∅, ite_eq_left rfl, fun j hj ↦ ite_eq_right hj⟩
  have htr1 (j : ℕ) (hj : j ≠ 0) : truncatedDomains Ω 1 j = ∅ := by
    simp only [truncatedDomains]
    split_ifs <;> simp [hΩ1 j hj]
  have hlay (Θ : ℕ → Finset (ι → ZMod (towerSize L N 1))) (hΘ : ∀ j ≠ 0, Θ j = ∅) (x) :
      Multiscale.layer 1 Θ x = 0 := by
    rw [Multiscale.layer, Nat.findGreatest_eq_zero_iff]
    intro j hj _ hx
    rw [hΘ j hj.ne'] at hx
    exact Finset.notMem_empty _ hx
  have hpl (p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι) :
      plaquetteLayer (Pi.single · 1) 1 Ω p = 0 := by simp [plaquetteLayer, hlay Ω hΩ1]
  have hll (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) :
      linkLayer (Pi.single · 1) 1 Ω l = 0 := by simp [linkLayer, hlay Ω hΩ1]
  have hsp : levelSpacing L 0 = 1 := by simp [levelSpacing]
  have hdom : IsDomainSequence L N 1 M ϱ Ω := by
    refine ⟨fun j hj ↦ ?_, fun j hj x y hxy hx ↦ ?_, fun j hj x _ y hy ↦ ?_⟩
    · rw [hΩ1 (j + 1) (by omega)]
      exact Finset.empty_subset _
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · rw [hΩ0, hQ] at hx ⊢
        intro κ
        have h := hxy κ
        rw [pow_zero, mul_one, Nat.div_eq_of_lt (hx κ)] at h
        by_contra hc
        have := Nat.div_pos (not_lt.1 hc) hM
        omega
      · rw [hΩ1 1 one_ne_zero] at hx
        exact absurd hx (Finset.notMem_empty _)
    · rw [hΩ1 (j + 1) (by omega)] at hy
      exact absurd hy (Finset.notMem_empty _)
  -- the defect site `z`, away from `Ω₀`
  set z : ι → ZMod (towerSize L N 1) := fun _ ↦ ((M + 1 : ℕ) : ZMod (towerSize L N 1)) with hz
  have hzQ (y : ι → ZMod (towerSize L N 1)) (κ : ι) (hy : y ∈ Q) :
      z κ - y κ ≠ 0 ∧ z κ - y κ ≠ 1 ∧ z κ - y κ ≠ -1 := by
    have hyκ := (hQ y).1 hy κ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : y κ = ((M + 1 : ℕ) : ZMod (towerSize L N 1)) := (sub_eq_zero.1 h).symm
      rw [h', ZMod.val_natCast_of_lt (by omega)] at hyκ
      omega
    · have h' : y κ = ((M : ℕ) : ZMod (towerSize L N 1)) := by
        simp only [hz] at h
        push_cast at h ⊢
        linear_combination -h
      rw [h', ZMod.val_natCast_of_lt (by omega)] at hyκ
      omega
    · have h' : y κ = ((M + 2 : ℕ) : ZMod (towerSize L N 1)) := by
        simp only [hz] at h
        push_cast at h ⊢
        linear_combination -h
      rw [h', ZMod.val_natCast_of_lt (by omega)] at hyκ
      omega
  have hfar (p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι)
      (hp : p.Meets (Pi.single · 1) (Q : Set (ι → ZMod (towerSize L N 1))))
      (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (hl : l ∈ p.links (Pi.single · 1)) :
      l.site ≠ z := by
    intro hlz
    obtain ⟨y, hy, hy'⟩ := LatticePlaquette.exists_mem_sub_apply_of_meets hp hl μ₀
    rw [hlz] at hy'
    have h := hzQ y μ₀ (Finset.mem_coe.1 hy)
    tauto
  have hzQ' (κ : ι) (x : ι → ZMod (towerSize L N 1)) (hx : x κ = z κ) : x ∉ Q := fun h ↦
    (hzQ x κ h).1 (by rw [hx, sub_self])
  -- the field: `g` on the link `⟨z, μ₀⟩`, `1` elsewhere, `g` close to `1`
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 16 * Fintype.card ι := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = B₃ + B₅ := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; linarith
  have hr0 : 0 < a * min 1 S / (2 * C) := div_pos (mul_pos ha (lt_min one_pos hS0)) (by linarith)
  obtain ⟨g, hg0, hgr⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt hr0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := ⟨_, rfl⟩
  rw [← hδ] at hg0 hgr
  obtain ⟨U, hU⟩ : ∃ U : LevelField ι (Fin 2) L N 1, U = fun l ↦ if l = ⟨z, μ₀⟩ then g else 1 :=
    ⟨_, rfl⟩
  have hWl (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) :
      ‖((toUnitaryLevelField U l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ := by
    simp only [hU, toUnitaryLevelField]
    split_ifs
    · exact hδ.ge
    · simp [hg0.le]
  have hP (p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 4 * δ := by
    have h := norm_coe_squareHolonomy_sub_one_le (Pi.single · 1) (toUnitaryLevelField U) p.site
      p.dir1 p.dir2
    exact h.trans ((add_le_add (add_le_add (add_le_add (hWl _) (hWl _)) (hWl _)) (hWl _)).trans
      (le_of_eq (by ring)))
  have hJ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) :
      ‖current (Pi.single · 1) (Matrix.tracelessPartCLM (Fin 2)) 1 (toUnitaryLevelField U) l‖ ≤
        C * δ := by
    have h := norm_current_le_of_meets (Pi.single · 1) (Matrix.tracelessPartCLM (Fin 2)) one_pos
      (by linarith : (0 : ℝ) ≤ 4 * δ) (toUnitaryLevelField U) l fun p _ _ ↦ hP p
    have hπ := Matrix.norm_tracelessPartCLM_le (Fin 2)
    rw [one_pow, inv_one, one_mul] at h
    refine h.trans ?_
    calc (Fintype.card ι : ℝ) * (2 * (‖Matrix.tracelessPartCLM (Fin 2)‖ * (4 * δ)))
        ≤ Fintype.card ι * (2 * (2 * (4 * δ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hπ (by linarith)) zero_le_two) (by linarith)
      _ = C * δ := by rw [hC]; ring
  -- the plaquette at `z` carries the defect
  have hhol₀ : ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) ⟨z, μ₀, ν₀, hμν⟩ :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ = δ := by
    have h1 : U ⟨z + Pi.single μ₀ 1, ν₀⟩ = 1 := by rw [hU]; exact ite_eq_right (by simp [hμν.ne'])
    have h2 : U ⟨z + Pi.single ν₀ 1, μ₀⟩ = 1 := by rw [hU]; exact ite_eq_right (by simp)
    have h3 : U ⟨z, ν₀⟩ = 1 := by rw [hU]; exact ite_eq_right (by simp [hμν.ne'])
    have h0 : U ⟨z, μ₀⟩ = g := by rw [hU]; exact ite_eq_left rfl
    simp only [plaquetteHolonomy, squareHolonomy, toUnitaryLevelField, h0, h1, h2, h3, map_one,
      inv_one, mul_one]
    exact hδ.symm
  -- the largest observable `m`
  obtain ⟨f, hfp, hfl⟩ : ∃ f : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι ⊕
      LatticeLink (ι → ZMod (towerSize L N 1)) ι → ℝ,
      (∀ p, f (Sum.inl p) = ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖) ∧
      ∀ l, f (Sum.inr l) =
        ‖current (Pi.single · 1) (Matrix.tracelessPartCLM (Fin 2)) 1 (toUnitaryLevelField U) l‖ :=
    ⟨Sum.elim _ _, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : Nonempty (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι ⊕
      LatticeLink (ι → ZMod (towerSize L N 1)) ι) := ⟨Sum.inl ⟨z, μ₀, ν₀, hμν⟩⟩
  obtain ⟨o, ho⟩ := Finite.exists_max f
  have hm0 : δ ≤ f o := by
    have h := ho (Sum.inl ⟨z, μ₀, ν₀, hμν⟩)
    rwa [hfp, hhol₀] at h
  have hmC : f o ≤ C * δ := by
    rcases o with p | l
    · rw [hfp]
      exact (hP p).trans (by rw [hC]; nlinarith)
    · rw [hfl]
      exact hJ l
  obtain ⟨m, hm⟩ : ∃ m, f o = m := ⟨_, rfl⟩
  rw [hm] at hm0 hmC ho
  have hm0' : 0 < m := hg0.trans_le hm0
  have hmr : 2 * m < a * min 1 S := by
    have h1 : C * δ < C * (a * min 1 S / (2 * C)) := mul_lt_mul_of_pos_left hgr hC0
    have h2 : C * (a * min 1 S / (2 * C)) = a * min 1 S / 2 := by field_simp
    linarith
  have hmin1 : a * min 1 S ≤ a := by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 S) ha.le
    linarith
  have hminS : a * min 1 S ≤ a * S := mul_le_mul_of_nonneg_left (min_le_right 1 S) ha.le
  have hε₁ : 0 < 2 * m / S := div_pos (by linarith) hS0
  have h3 : B₃ * (2 * m / S) < m := by
    rw [mul_div_assoc', div_lt_iff₀ hS0, hS]
    nlinarith
  have h5 : m < B₅ * (2 * m / S) := by
    rw [mul_div_assoc', lt_div_iff₀ hS0, hS]
    nlinarith
  refine ⟨2 * m / S, Ω, mixedData (truncatedDomains Ω 1) 1, U, hε₁, ?_, ?_, ⟨0, ?_⟩, hdom,
    mixedCurvatureSmall_mixedData_one _ hε₁, ⟨?_, ?_, fun U' _ _ ↦ ?_⟩, fun hmem ↦ ?_⟩
  · rw [div_lt_iff₀ hS0]
    linarith
  · have : B₅ * (2 * m / S) < 2 * m := by
      rw [mul_div_assoc', div_lt_iff₀ hS0, hS]
      nlinarith
    linarith
  · rw [hΩ0, hQ]
    intro κ
    simpa using hM
  · rw [domainRegularSet_truncatedDomains_self]
    refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
    · simp only [hpl p, hsp, one_pow, mul_one]
      exact ((hfp p).symm.trans_le (ho _)).trans_lt h5
    · simp only [hll l, hsp, one_pow, mul_one]
      exact ((hfl l).symm.trans_le (ho _)).trans_lt h5
  · funext i b
    rcases i with ⟨i, hi⟩
    obtain ⟨b, hb⟩ := b
    have hb' := (mem_retainedBonds.1 hb).1
    simp only [levelSites, Finset.mem_image, Finset.mem_filter, hlay _ htr1] at hb'
    obtain rfl : i = 1 := by
      rcases hb' with ⟨x, ⟨_, h⟩, _⟩ | ⟨x, ⟨_, h⟩, _⟩ <;> omega
    have hx0 : truncatedDomains Ω 1 0 = Q := by simp [truncatedDomains, hΩ0]
    have hbz : b ≠ ⟨z, μ₀⟩ := by
      rintro rfl
      rcases hb' with ⟨x, ⟨hx, _⟩, hxb⟩ | ⟨x, ⟨hx, _⟩, hxb⟩
      · have hxz : x = z := (towerIndex_self x).symm.trans hxb
        rw [hx0, hxz] at hx
        exact hzQ' μ₀ z rfl hx
      · have hxz : x = z + Pi.single μ₀ 1 := (towerIndex_self x).symm.trans hxb
        rw [hx0, hxz] at hx
        exact hzQ' ν₀ _ (by simp [hμν.ne']) hx
    simp only [mixedData]
    rw [finestAverage_one_apply]
    change finestAverage L N 1 U b = 1
    rw [finestAverage_self_apply, hU]
    exact ite_eq_right hbz
  · rw [truncatedDomains_of_le (Nat.zero_le _)]
    have h0 : domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N 1))) U = 0 := by
      rw [domainWilsonAction_congr _ (U' := 1) fun l hl ↦ ?_, domainWilsonAction_one]
      obtain ⟨p, hp, hlp⟩ := hl
      rw [hΩ0] at hp
      have hlz := hfar p (LatticePlaquette.meets_of_corners_subset hp) l hlp
      rw [hU]
      exact ite_eq_right fun h ↦ hlz (by rw [h])
    rw [h0]
    exact domainWilsonAction_nonneg _ U'
  · have hmem' : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM (Fin 2)) 1) L (fun _ ↦ B₃ * (2 * m / S))
        (fun _ ↦ B₃ * (2 * m / S)) Ω 1 Set.univ := hmem
    rcases o with p | l
    · have h := hmem'.1 p (LatticePlaquette.meets_univ _ p)
      simp only [hpl p, hsp, one_pow, mul_one] at h
      rw [hfp] at hm
      rw [hm] at h
      linarith
    · have h := hmem'.2 l (Or.inl (Set.mem_univ _))
      simp only [hll l, hsp, one_pow, mul_one] at h
      rw [hfl] at hm
      rw [hm] at h
      linarith

end LatticeGauge.LargeField
