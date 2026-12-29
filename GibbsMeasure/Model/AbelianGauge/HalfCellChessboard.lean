/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellFold

/-!
# The chessboard estimate on the tori of half-integer cells

On the rectangular torus `∏ μ, ℤ/(K μ p)` with `2 K μ` cells of width `p/2` per direction and the
antiperiodic background (sides even or odd: the walls `x_μ = w p / 2` are site planes for even `w`
and link planes for odd `w` and odd `p`, `HalfCellWall`), base-cell observables `O κ` satisfy

* in one direction, `|Z[∏_κ copy_κ O_{Λ κ}]|^{2 K μ} ≤ ∏_j |Z[∏_κ copy_κ O_{Λ (κ with κ_μ := j)}]|`
  (`abs_halfTorusFunctional_pow_le_prod_slab`), from the Cauchy–Schwarz inequality at every wall
  (`sq_halfTorusFunctional_reflect_le`, through
  `MeasureTheory.GibbsMeasure.pow_le_prod_of_wallFold`);
* in all three directions, `|Z[∏_κ copy_κ O_κ]|^{∏ μ 2 K μ} ≤ ∏_κ Z[∏_{κ'} copy_{κ'} O_κ]`
  (`abs_halfTorusFunctional_prod_pow_le`), the folded factors being nonnegative
  (`halfTorusFunctional_fold_nonneg`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §3.1, L586–621.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Finset

namespace AbelianGauge

variable (p : ℕ) (K : Fin 3 → ℕ)

/-! ### The chessboard estimate in one direction -/

/-- A residue mod `n` as an index. -/
def finOfZMod {n : ℕ} [NeZero n] (z : ZMod n) : Fin n :=
  ⟨z.val, ZMod.val_lt z⟩

theorem finOfZMod_natCast {n : ℕ} [NeZero n] (J : Fin n) : finOfZMod ((J : ℕ) : ZMod n) = J :=
  Fin.ext (ZMod.val_natCast_of_lt J.isLt)

theorem bijective_finOfZMod {n : ℕ} [NeZero n] : Function.Bijective (finOfZMod (n := n)) :=
  ⟨fun _ _ h ↦ ZMod.val_injective n (congrArg Fin.val h),
    fun J ↦ ⟨(J : ℕ), finOfZMod_natCast J⟩⟩

/-- **The chessboard estimate in one direction** ([FILS78, §4], [Geo] Lemma (17.9), at the walls
of the half-integer cells, alternately site and link planes): for base-cell observables `O` and an
assignment `Λ` of observables to the cells,
`|Z[∏_κ copy_κ O_{Λ κ}]|^{2 K μ} ≤ ∏_j |Z[∏_κ copy_κ O_{Λ (κ with κ_μ := j)}]|`. -/
theorem abs_halfTorusFunctional_pow_le_prod_slab [∀ ν, NeZero (K ν * p)] {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (μ : Fin 3)
    {O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ κ, IsHalfCellObservable p (O κ)) (Λ : (∀ ν, Fin (2 * K ν)) → ∀ ν, Fin (2 * K ν)) :
    |halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ (O (Λ κ)) F)| ^
        (2 * K μ) ≤
      ∏ j : Fin (2 * K μ), |halfTorusFunctional p K w ρ M r
        (fun F ↦ ∏ κ, halfCellCopy p K κ (O (Λ (Function.update κ μ j))) F)| := by
  classical
  have hKμ : 0 < K μ := by
    have hn := NeZero.pos (K μ * p)
    exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
  have : NeZero (K μ) := ⟨hKμ.ne'⟩
  set z0 : Fin (2 * K μ) := ⟨0, by omega⟩
  set X : (ZMod (2 * K μ) → (∀ ν, Fin (2 * K ν)) → ∀ ν, Fin (2 * K ν)) →
      (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ :=
    fun β κ ↦ O (β ((κ μ : ℕ) : ZMod (2 * K μ)) (Function.update κ μ z0)) with hX
  set D : (ZMod (2 * K μ) → (∀ ν, Fin (2 * K ν)) → ∀ ν, Fin (2 * K ν)) → ℝ := fun β ↦
    |halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ (X β κ) F)| with hD
  have hXO : ∀ β κ, IsHalfCellObservable p (X β κ) := fun β κ ↦ hO _
  have hXm : ∀ (w' : ZMod (2 * K μ)) β κ, X β (halfCellWallMirror K μ w' κ) =
      O (β (2 * w' - 1 - ((κ μ : ℕ) : ZMod (2 * K μ))) (Function.update κ μ z0)) := by
    intro w' β κ
    simp only [hX, halfCellWallMirror_apply_self, natCast_halfWallMirrorIndex]
    congr 2
    simp only [halfCellWallMirror, Function.update_idem]
  have hCS : ∀ w' β, D β ^ 2 ≤ D (MeasureTheory.GibbsMeasure.wallFold (K μ) w' β) *
      D (MeasureTheory.GibbsMeasure.wallFold' (K μ) w' β) := by
    intro w' β
    set U := halfCellsAbove K μ w' with hU
    set θ := pullback (R := ℝ) (halfWallRefl p K μ w').toFun (halfWallRefl p K μ w').dirs
      (halfWallRefl p K μ w').sign (Pi.single · 1) 2 with hθ
    set A : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ :=
      fun F ↦ ∏ κ ∈ U, halfCellCopy p K κ (X β κ) F with hA
    set B : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ :=
      fun F ↦ ∏ κ ∈ U, halfCellCopy p K κ (X β (halfCellWallMirror K μ w' κ)) F with hB
    have hrefl : ∀ κ ∈ U, ¬((2 * w' - 1 - ((κ μ : ℕ) : ZMod (2 * K μ))) - w').val < K μ :=
      fun κ hκ h ↦ ((MeasureTheory.GibbsMeasure.val_sub_lt_iff_reflect w' _).1 h)
        ((mem_halfCellsAbove K).1 hκ)
    have h1 : ∀ F, ∏ κ, halfCellCopy p K κ (X β κ) F = A F * B (θ F) := fun F ↦
      prod_halfCellCopy_wall_split p K μ w' (X β) F
    have h2 : ∀ F, ∏ κ, halfCellCopy p K κ (X (MeasureTheory.GibbsMeasure.wallFold (K μ) w' β) κ)
        F = A F * A (θ F) := fun F ↦ by
      rw [prod_halfCellCopy_wall_split p K μ w']
      congr 1
      · refine Finset.prod_congr rfl fun κ hκ ↦ ?_
        simp only [hX, MeasureTheory.GibbsMeasure.wallFold,
          ite_eq_left ((mem_halfCellsAbove K).1 hκ)]
      · refine Finset.prod_congr rfl fun κ hκ ↦ ?_
        rw [hXm]
        simp only [hX, MeasureTheory.GibbsMeasure.wallFold, ite_eq_right (hrefl κ hκ),
          show 2 * w' - 1 - (2 * w' - 1 - ((κ μ : ℕ) : ZMod (2 * K μ))) =
            ((κ μ : ℕ) : ZMod (2 * K μ)) by ring]
        rfl
    have h3 : ∀ F, ∏ κ, halfCellCopy p K κ (X (MeasureTheory.GibbsMeasure.wallFold' (K μ) w' β) κ)
        F = B F * B (θ F) := fun F ↦ by
      rw [prod_halfCellCopy_wall_split p K μ w']
      congr 1
      · refine Finset.prod_congr rfl fun κ hκ ↦ ?_
        rw [hXm]
        simp only [hX, MeasureTheory.GibbsMeasure.wallFold',
          ite_eq_left ((mem_halfCellsAbove K).1 hκ)]
      · refine Finset.prod_congr rfl fun κ hκ ↦ ?_
        rw [hXm, hXm]
        simp only [MeasureTheory.GibbsMeasure.wallFold', ite_eq_right (hrefl κ hκ)]
        rfl
    have hAm : Measurable A := Finset.measurable_prod _ fun κ _ ↦
      measurable_halfCellCopy p K (hXO β κ).measurable κ
    have hBm : Measurable B := Finset.measurable_prod _ fun κ _ ↦
      measurable_halfCellCopy p K (hXO β _).measurable κ
    have hAd : DependsOn A (cubicUpperCells (fun i ↦ K i * p) μ ((w'.val * p : ℕ) : ℤ) 2) :=
      fun F F' h ↦ Finset.prod_congr rfl fun κ hκ ↦ halfCellCopy_congr_of_eqOn_wall p K μ w' κ
        ((mem_halfCellsAbove K).1 hκ) (hXO β κ).eq_of_eqOn h
    have hBd : DependsOn B (cubicUpperCells (fun i ↦ K i * p) μ ((w'.val * p : ℕ) : ℤ) 2) :=
      fun F F' h ↦ Finset.prod_congr rfl fun κ hκ ↦ halfCellCopy_congr_of_eqOn_wall p K μ w' κ
        ((mem_halfCellsAbove K).1 hκ) (hXO β _).eq_of_eqOn h
    have hint : ∀ G G' : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ,
        (G = A ∨ G = B) → (G' = A ∨ G' = B) →
        Integrable fun c : Configuration
            (fun ν ↦ cubicProjHom (fun i ↦ K i * p) (Pi.single ν 1)) r 1 ↦
          photonFermionWeight (cubicProjHom fun i ↦ K i * p) Matrix.pauli w ρ M
              (cubicBackground (fun i ↦ K i * p) 1) c *
            (G (fieldStrength _ r 1 c) * G' (θ (fieldStrength _ r 1 c))) := by
      intro G G' hG hG'
      rcases hG with rfl | rfl <;> rcases hG' with rfl | rfl
      · exact integrable_prod_halfCellsAbove_mul p K w ρ M hr μ w' (hXO β) (hXO β)
      · exact integrable_prod_halfCellsAbove_mul p K w ρ M hr μ w' (hXO β)
          (fun κ ↦ hXO β _)
      · exact integrable_prod_halfCellsAbove_mul p K w ρ M hr μ w' (fun κ ↦ hXO β _) (hXO β)
      · exact integrable_prod_halfCellsAbove_mul p K w ρ M hr μ w' (fun κ ↦ hXO β _)
          (fun κ ↦ hXO β _)
    have hcs := sq_halfTorusFunctional_reflect_le p K hw hρ M hr μ ((w'.val * p : ℕ) : ℤ) hAm hBm
      hAd hBd hint
    simp only [hD]
    rw [show (fun F ↦ ∏ κ, halfCellCopy p K κ (X β κ) F) = fun F ↦ A F * B (θ F) from funext h1,
      show (fun F ↦ ∏ κ, halfCellCopy p K κ
        (X (MeasureTheory.GibbsMeasure.wallFold (K μ) w' β) κ) F) = fun F ↦ A F * A (θ F) from
          funext h2,
      show (fun F ↦ ∏ κ, halfCellCopy p K κ
        (X (MeasureTheory.GibbsMeasure.wallFold' (K μ) w' β) κ) F) = fun F ↦ B F * B (θ F) from
          funext h3, sq_abs, ← abs_mul]
    exact hcs.trans (le_abs_self _)
  set α₀ : ZMod (2 * K μ) → (∀ ν, Fin (2 * K ν)) → ∀ ν, Fin (2 * K ν) :=
    fun z κ ↦ Λ (Function.update κ μ (finOfZMod z)) with hα₀
  have h := MeasureTheory.GibbsMeasure.pow_le_prod_of_wallFold (D := D) (fun β ↦ abs_nonneg _)
    hCS α₀
  have hl : D α₀ = |halfTorusFunctional p K w ρ M r
      (fun F ↦ ∏ κ, halfCellCopy p K κ (O (Λ κ)) F)| := by
    simp only [hD, hX, hα₀, Function.update_idem, finOfZMod_natCast, Function.update_eq_self]
  have hr' : ∀ z, D (fun _ ↦ α₀ z) = |halfTorusFunctional p K w ρ M r
      (fun F ↦ ∏ κ, halfCellCopy p K κ (O (Λ (Function.update κ μ (finOfZMod z)))) F)| := by
    intro z
    simp only [hD, hX, hα₀, Function.update_idem]
  rw [hl] at h
  refine h.trans (le_of_eq ?_)
  simp only [hr']
  exact Fintype.prod_bijective finOfZMod bijective_finOfZMod _ _ fun _ ↦ rfl

/-! ### The chessboard estimate -/

/-- **The half-cell chessboard estimate** ([VT] L609–621, “the cell theorem … also applies at
half-integer width”; [LP1] `eq:slab-chessboard-rectangular`): on the rectangular torus
`∏ μ, ℤ/(K μ p)` with `2 K μ` cells of width `p/2` per direction and the antiperiodic background,
sides even or odd, for base-cell observables `O κ`,
`|Z[∏_κ copy_κ O_κ]|^{∏ μ 2 K μ} ≤ ∏_κ Z[∏_{κ'} copy_{κ'} O_κ]`.
The Cauchy–Schwarz inequality at every wall (`sq_halfTorusFunctional_reflect_le`), the folds at
every wall in each direction (`abs_halfTorusFunctional_pow_le_prod_slab`), and the fold
positivity (`halfTorusFunctional_fold_nonneg`). -/
theorem abs_halfTorusFunctional_prod_pow_le [∀ μ, NeZero (K μ * p)] {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (O : (∀ μ, Fin (2 * K μ)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ κ, IsHalfCellObservable p (O κ)) :
    |halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ (O κ) F)| ^
        (∏ μ, 2 * K μ) ≤
      ∏ κ, halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ', halfCellCopy p K κ' (O κ) F) := by
  classical
  set Dz : ((∀ ν, Fin (2 * K ν)) → ∀ ν, Fin (2 * K ν)) → ℝ := fun Λ ↦
    |halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ (O (Λ κ)) F)| with hDz
  have hstep : ∀ μ Λ, Dz Λ ^ (2 * K μ) ≤
      ∏ j : Fin (2 * K μ), Dz (fun κ ↦ Λ (Function.update κ μ j)) := fun μ Λ ↦
    abs_halfTorusFunctional_pow_le_prod_slab p K hw hρ M hr μ hO Λ
  have hD0 : ∀ Λ, 0 ≤ Dz Λ := fun Λ ↦ abs_nonneg _
  have hpos : ∀ ν, 0 < 2 * K ν := fun ν ↦ by
    have hn := NeZero.pos (K ν * p)
    have : 0 < K ν := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
    omega
  set κ₀ : ∀ ν, Fin (2 * K ν) := fun ν ↦ ⟨0, hpos ν⟩
  set e : Fin (2 * K 0) × Fin (2 * K 1) × Fin (2 * K 2) → ∀ ν, Fin (2 * K ν) := fun x ↦
    Function.update (Function.update (Function.update κ₀ 2 x.2.2) 1 x.2.1) 0 x.1 with he
  have he0 : ∀ x, e x 0 = x.1 := fun x ↦ by simp [he]
  have he1 : ∀ x, e x 1 = x.2.1 := fun x ↦ by simp [he]
  have he2 : ∀ x, e x 2 = x.2.2 := fun x ↦ by simp [he]
  have hebij : Function.Bijective e := by
    refine ⟨fun x y h ↦ ?_, fun κ ↦ ⟨(κ 0, κ 1, κ 2), ?_⟩⟩
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      rw [he0, he0] at h0
      rw [he1, he1] at h1
      rw [he2, he2] at h2
      exact Prod.ext h0 (Prod.ext h1 h2)
    · funext ν
      fin_cases ν
      · exact he0 _
      · exact he1 _
      · exact he2 _
  have hconst : ∀ x κ, Function.update (Function.update (Function.update κ 2 x.2.2) 1 x.2.1) 0
      x.1 = e x := by
    intro x κ
    funext ν
    fin_cases ν
    · simp [he]
    · simp [he]
    · simp [he]
  -- the three directions
  have hall : Dz id ^ (2 * K 0 * (2 * K 1 * (2 * K 2))) ≤
      ∏ j₀ : Fin (2 * K 0), ∏ j₁ : Fin (2 * K 1), ∏ j₂ : Fin (2 * K 2),
        Dz (fun κ ↦ Function.update (Function.update (Function.update κ 2 j₂) 1 j₁) 0 j₀) := by
    calc Dz id ^ (2 * K 0 * (2 * K 1 * (2 * K 2)))
        = (Dz id ^ (2 * K 0)) ^ (2 * K 1 * (2 * K 2)) := pow_mul _ _ _
      _ ≤ (∏ j₀ : Fin (2 * K 0), Dz (fun κ ↦ Function.update κ 0 j₀)) ^
            (2 * K 1 * (2 * K 2)) :=
          pow_le_pow_left₀ (pow_nonneg (hD0 _) _) (hstep 0 id) _
      _ = ∏ j₀ : Fin (2 * K 0), (Dz (fun κ ↦ Function.update κ 0 j₀) ^ (2 * K 1)) ^ (2 * K 2) := by
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun _ _ ↦ pow_mul _ _ _
      _ ≤ ∏ j₀ : Fin (2 * K 0), (∏ j₁ : Fin (2 * K 1),
            Dz (fun κ ↦ Function.update (Function.update κ 1 j₁) 0 j₀)) ^ (2 * K 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (pow_nonneg (hD0 _) _) _) fun j₀ _ ↦
            pow_le_pow_left₀ (pow_nonneg (hD0 _) _) (hstep 1 _) _
      _ = ∏ j₀ : Fin (2 * K 0), ∏ j₁ : Fin (2 * K 1),
            Dz (fun κ ↦ Function.update (Function.update κ 1 j₁) 0 j₀) ^ (2 * K 2) :=
          Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ j₀ : Fin (2 * K 0), ∏ j₁ : Fin (2 * K 1), ∏ j₂ : Fin (2 * K 2),
            Dz (fun κ ↦ Function.update (Function.update (Function.update κ 2 j₂) 1 j₁) 0 j₀) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hD0 _) _)
            fun j₀ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (hD0 _) _) fun j₁ _ ↦
              hstep 2 _
  have hexp : ∏ μ : Fin 3, 2 * K μ = 2 * K 0 * (2 * K 1 * (2 * K 2)) := by
    rw [Fin.prod_univ_three, mul_assoc]
  have hl : Dz id = |halfTorusFunctional p K w ρ M r
      (fun F ↦ ∏ κ, halfCellCopy p K κ (O κ) F)| := rfl
  rw [hexp, ← hl]
  refine hall.trans (le_of_eq ?_)
  -- the constant assignments are the folds, nonnegative
  have hval : ∀ x : Fin (2 * K 0) × Fin (2 * K 1) × Fin (2 * K 2),
      Dz (fun κ ↦ Function.update (Function.update (Function.update κ 2 x.2.2) 1 x.2.1) 0 x.1) =
        halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ', halfCellCopy p K κ' (O (e x)) F) := by
    intro x
    simp only [hDz, hconst x]
    exact abs_of_nonneg (halfTorusFunctional_fold_nonneg p K hw hρ M hr (hO (e x)))
  rw [← Fintype.prod_bijective e hebij
    (fun x ↦ halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ', halfCellCopy p K κ' (O (e x)) F))
    (fun κ ↦ halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ', halfCellCopy p K κ' (O κ) F))
    fun _ ↦ rfl, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j₀ _ ↦ ?_
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun j₁ _ ↦ Finset.prod_congr rfl fun j₂ _ ↦ hval (j₀, j₁, j₂)

end AbelianGauge
