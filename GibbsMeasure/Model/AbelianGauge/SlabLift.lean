/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ConfigurationLift
public import GibbsMeasure.Model.AbelianGauge.TimeSlice
public import GibbsMeasure.Model.SlabDirac

/-!
# The path variables of a time slab are a local lift

On the lattice `T × Y` with the time step `τ` and the spatial steps `e'`, let `c` be a
configuration and `s` an integer time. Let `Ā₀` and `ā₀` be real cochains of `Y` with the phases
of the spatial links and of the temporal links of `c` at the time `s τ`, and with the magnetic
curvature of `c` on a set `H` of plaquettes of `Y`. Read through the spatial covering
`φ y = ∑ᵢ yᵢ e'ᵢ` (`Fintype.linearCombination`), they give the **slab cochain** of
`ℤ^{n+1} = ℤ × ℤⁿ` (`slabCochain`): `A₀ = Ā₀ ∘ φ` on the spatial links of the time `s`,
`A₁ = (Ā₀ + d ā₀ + F^el_s) ∘ φ` on those of the time `s + 1` and `a₀ = ā₀ ∘ φ` on the temporal
links between them.

The slab cochain is a lift of `c` on every box of the slab `[s, s + 1] × ℤⁿ` whose spatial
plaquettes cover plaquettes of `H` (`isLiftOn_slabCochain`). Its electric curvature is
`A₁ - A₀ - d a₀ = F^el_s` by construction; its magnetic curvature at the time `s + 1` is
`d Ā₀ + d F^el_s = F^mag_{s + 1}` by the Bianchi identity; and its phases at the time `s + 1` are
those of `c` because `A_{s + 1} ≡ A_s + d a_s + F^el_s mod r`
(`coe_add_coboundary_add_temporalSlice`).
This is the step of the proof of [LP1, prop:diag-coordinate-insertions]: *the unfolded path
variables are genuine local lifts on each `[j, j + 1] × hull(Λ_a)`*, with `H` the plaquettes off
the flux plaquette `σ₀`. With `liftRead_eq_of_isLiftOn_boxCells` a local insertion is read at the
path variables.

## Main definitions

* `AbelianGauge.tailCell`: the cell `⟨(x₀, (x₁, …, xₙ)), I⟩` of `ℤ × ℤⁿ` over a cell of `ℤ^{n+1}`.
* `AbelianGauge.slabCochain`: the slab cochain on `ℤ × ℤⁿ`.

## Main results

* `AbelianGauge.coe_add_coboundary_add_temporalSlice`: `A_{t + τ} ≡ A_t + d a_t + F^el_t mod r`.
* `AbelianGauge.isLiftOn_slabCochain`; `AbelianGauge.exists_slice_data`: the slices of a
  representative satisfy its hypotheses.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.2, proof of prop:diag-coordinate-insertions.
-/

@[expose] public section

noncomputable section

open CubicalCochain CubicalCell Set AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ}

/-! ### Cells of `ℤ^{n+1}` as cells of `ℤ × ℤⁿ` -/

/-- The cell `⟨(x₀, (x₁, …, xₙ)), I⟩` of `ℤ × ℤⁿ` over the cell `⟨x, I⟩` of `ℤ^{n+1}`. -/
def tailCell {k : ℕ} (c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) :
    CubicalCell (ℤ × (Fin n → ℤ)) (Fin (n + 1)) k :=
  ⟨(c.site 0, Fin.tail c.site), c.dirs⟩

/-- The map `x ↦ (x₀, (x₁, …, xₙ))` sends the unit steps of `ℤ^{n+1}` to the time and spatial steps
of `ℤ × ℤⁿ`. -/
theorem tail_add_single (x : Fin (n + 1) → ℤ) (μ : Fin (n + 1)) :
    (fun x : Fin (n + 1) → ℤ ↦ (x 0, Fin.tail x)) (x + Pi.single μ 1) =
      (x 0, Fin.tail x) + timeSteps (1 : ℤ) (fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℤ)) μ := by
  induction μ using Fin.cases with
  | zero =>
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp
    · simp [Fin.tail]
  | succ i =>
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp
    · simp [Fin.tail, Pi.single_apply]

theorem tailCell_linkEquiv_succ (t : ℤ) (y : Fin n → ℤ) (i : Fin n) :
    tailCell (linkEquiv (Fin.cons t y, i.succ) : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) =
      spatialCell t (linkEquiv (y, i)) := by
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · simp [tailCell, spatialCell]
  · simp [tailCell, spatialCell, linkEquiv_apply]

theorem tailCell_linkEquiv_zero (t : ℤ) (y : Fin n → ℤ) :
    tailCell (linkEquiv (Fin.cons t y, 0) : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) =
      temporalCell t (vertexEquiv y) := by
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · simp [tailCell, temporalCell]
  · simp [tailCell, temporalCell, linkEquiv_apply]

/-- **Cochains of `ℤ × ℤⁿ` read on `ℤ^{n+1}` commute with `d`.** -/
theorem coboundary_comp_tailCell {k : ℕ} (u : CubicalCell (ℤ × (Fin n → ℤ)) (Fin (n + 1)) k → ℝ) :
    coboundary (fun i ↦ Pi.single i 1) k (fun c ↦ u (tailCell c)) =
      fun c ↦ coboundary (timeSteps (1 : ℤ) fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℤ)) k u
        (tailCell c) :=
  coboundary_comp (φ := fun x : Fin (n + 1) → ℤ ↦ (x 0, Fin.tail x)) tail_add_single u

/-- The time lattice map of `T × Y` factors through `ℤ × ℤⁿ`. -/
theorem timeHom_eq {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] (τ : T) (e' : Fin n → Y)
    (x : Fin (n + 1) → ℤ) :
    timeHom τ e' x = (x 0 • τ, Fintype.linearCombination ℤ e' (Fin.tail x)) := by
  rw [timeHom_apply, Fintype.linearCombination_apply]
  rfl

theorem linearCombination_add_single {Y : Type*} [AddCommGroup Y] (e' : Fin n → Y)
    (y : Fin n → ℤ) (i : Fin n) :
    Fintype.linearCombination ℤ e' (y + Pi.single i 1) =
      Fintype.linearCombination ℤ e' y + e' i := by
  rw [map_add, Fintype.linearCombination_apply_single, one_smul]

/-! ### The slab cochain -/

/-- **The slab cochain** of `ℤ × ℤⁿ` at the time `s`: `A₀` and `A₁` on the spatial links of the
times `s` and `s + 1`, `a₀` on the temporal links `[s, s + 1] × v`, `0` on the other links. -/
def slabCochain (s : ℤ) (A₀ A₁ : CubicalCell (Fin n → ℤ) (Fin n) 1 → ℝ)
    (a₀ : CubicalCell (Fin n → ℤ) (Fin n) 0 → ℝ) :
    CubicalCell (ℤ × (Fin n → ℤ)) (Fin (n + 1)) 1 → ℝ :=
  fun c ↦ Sum.elim (fun p ↦ if p.1 = s then A₀ p.2 else if p.1 = s + 1 then A₁ p.2 else 0)
    (fun p ↦ if p.1 = s then a₀ p.2 else 0) ((cellEquiv (k := 0)).symm c)

variable (s : ℤ) (A₀ A₁ : CubicalCell (Fin n → ℤ) (Fin n) 1 → ℝ)
  (a₀ : CubicalCell (Fin n → ℤ) (Fin n) 0 → ℝ)

theorem slabCochain_spatialCell (t : ℤ) (b : CubicalCell (Fin n → ℤ) (Fin n) 1) :
    slabCochain s A₀ A₁ a₀ (spatialCell t b) =
      if t = s then A₀ b else if t = s + 1 then A₁ b else 0 := by
  rw [slabCochain, ← cellEquiv_inl, Equiv.symm_apply_apply]
  rfl

theorem slabCochain_temporalCell (t : ℤ) (v : CubicalCell (Fin n → ℤ) (Fin n) 0) :
    slabCochain s A₀ A₁ a₀ (temporalCell t v) = if t = s then a₀ v else 0 := by
  rw [slabCochain, ← cellEquiv_inr, Equiv.symm_apply_apply]
  rfl

theorem spatialSlice_slabCochain : spatialSlice s (slabCochain s A₀ A₁ a₀) = A₀ :=
  funext fun b ↦ by rw [spatialSlice, slabCochain_spatialCell, ite_eq_left rfl]

theorem spatialSlice_add_one_slabCochain :
    spatialSlice (s + 1) (slabCochain s A₀ A₁ a₀) = A₁ :=
  funext fun b ↦ by
    rw [spatialSlice, slabCochain_spatialCell, ite_eq_right (by omega), ite_eq_left rfl]

theorem temporalSlice_slabCochain : temporalSlice s (slabCochain s A₀ A₁ a₀) = a₀ :=
  funext fun v ↦ by rw [temporalSlice, slabCochain_temporalCell, ite_eq_left rfl]

/-! ### The phases one time step later -/

section Torus

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {τ : T} {e' : Fin n → Y} {r : ℝ}

/-- **The spatial phases one time step later** ([LP1, eq:slab-unfolded-curvatures]): if `Ā` and
`ā` carry the spatial and the temporal phases of `c` at the time `t`, then
`Ā + d ā + F^el_t ≡ A_{t + τ} mod r`. -/
theorem coe_add_coboundary_add_temporalSlice (c : Configuration (timeSteps τ e') r 1) (t : T)
    {Ā : CubicalCell Y (Fin n) 1 → ℝ} {ā : CubicalCell Y (Fin n) 0 → ℝ}
    (hA : ∀ b, (Ā b : AddCircle r) = phase e' r 1 (configurationSlice τ e' r 1 t c) b)
    (ha : ∀ v, (ā v : AddCircle r) = temporalPhase τ e' r t c v) (b : CubicalCell Y (Fin n) 1) :
    ((Ā b + coboundary e' 0 ā b + temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b : ℝ) :
      AddCircle r) = phase e' r 1 (configurationSlice τ e' r 1 (t + τ) c) b := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective b
    have hA' := hA (linkEquiv (x, μ))
    have h0 := ha (vertexEquiv x)
    have h1 := ha (vertexEquiv (x + e' μ))
    rw [configurationSlice_mk, phase_mk] at hA' ⊢
    simp only [temporalPhase, phase_mk, temporalSlice] at h0 h1
    have hF := coboundary_temporalCell τ e' A t (linkEquiv (x, μ))
    rw [fieldStrength_mk, temporalSlice, Pi.add_apply, hF, coboundary_zero_apply,
      coboundary_zero_apply, AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_sub, hA', h0, h1,
      AddCircle.coe_add, coe_mul_intCast_eq_zero, add_zero]
    simp only [spatialSlice, temporalSlice, AddCircle.coe_sub]
    abel

/-- **The slab data of a representative** (the witness of the hypotheses of
`isLiftOn_slabCochain`): for a representative `(A, z)` of `c`, the spatial and temporal slices of
`A` at the time `t` carry the phases of `c`, and `d A_t` is its magnetic curvature on the plaquettes
where the spatial integers `z_t` vanish. -/
theorem exists_slice_data (c : Configuration (timeSteps τ e') r 1) (t : T) :
    ∃ (Ā : CubicalCell Y (Fin n) 1 → ℝ) (ā : CubicalCell Y (Fin n) 0 → ℝ) (z : cocycles ℤ e' 2),
      (∀ b, (Ā b : AddCircle r) = phase e' r 1 (configurationSlice τ e' r 1 t c) b) ∧
      (∀ v, (ā v : AddCircle r) = temporalPhase τ e' r t c v) ∧
      ∀ σ, (z : CubicalCell Y (Fin n) 2 → ℤ) σ = 0 →
        coboundary e' 1 Ā σ = fieldStrength e' r 1 (configurationSlice τ e' r 1 t c) σ := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    refine ⟨spatialSlice t A, temporalSlice t A, spatialSliceCocycle τ e' t z, fun b ↦ ?_,
      fun v ↦ rfl, fun σ hσ ↦ ?_⟩
    · rw [configurationSlice_mk, phase_mk]
    · rw [configurationSlice_mk, fieldStrength_mk, Pi.add_apply, hσ]
      simp

end Torus

/-! ### The slab cochain is a lift on the boxes of the slab -/

section Lift

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {τ : T} {e' : Fin n → Y} {r : ℝ}

/-- **The slab cochain is a lift of `c` on the boxes of the slab** ([LP1, proof of
prop:diag-coordinate-insertions], *the unfolded path variables are genuine local lifts*): if `Ā₀`,
`ā₀` carry the spatial and the temporal phases of `c` at the time `s τ` and `d Ā₀` is the magnetic
curvature of `c` on the plaquettes `H`, then on a box of the slab `[s, s + 1] × ℤⁿ` whose spatial
plaquettes cover plaquettes of `H` the slab cochain of
`(Ā₀ ∘ φ, (Ā₀ + d ā₀ + F^el_s) ∘ φ, ā₀ ∘ φ)` is a lift of `c`. -/
theorem isLiftOn_slabCochain (c : Configuration (timeSteps τ e') r 1) (s : ℤ)
    {Ā₀ : CubicalCell Y (Fin n) 1 → ℝ} {ā₀ : CubicalCell Y (Fin n) 0 → ℝ}
    (hA : ∀ b, (Ā₀ b : AddCircle r) = phase e' r 1 (configurationSlice τ e' r 1 (s • τ) c) b)
    (ha : ∀ v, (ā₀ v : AddCircle r) = temporalPhase τ e' r (s • τ) c v)
    {H : Set (CubicalCell Y (Fin n) 2)}
    (hF : ∀ σ ∈ H, coboundary e' 1 Ā₀ σ =
      fieldStrength e' r 1 (configurationSlice τ e' r 1 (s • τ) c) σ)
    {lo hi : Fin (n + 1) → ℤ} (hlo : lo 0 = 2 * s - 1) (hhi : hi 0 = 2 * s + 3)
    (hH : ∀ σ ∈ boxCells coordFrame (fun i ↦ lo i.succ) (fun i ↦ hi i.succ) 2,
      (⟨Fintype.linearCombination ℤ e' σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H) :
    IsLiftOn (timeHom τ e') c (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2)
      (fun c' ↦ slabCochain s (fun b ↦ Ā₀ ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩)
        (fun b ↦ (Ā₀ + coboundary e' 0 ā₀ +
          temporalSlice (s • τ) (fieldStrength (timeSteps τ e') r 1 c))
            ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩)
        (fun v ↦ ā₀ ⟨Fintype.linearCombination ℤ e' v.site, v.dirs⟩) (tailCell c')) := by
  have hΦ : ∀ x i, Fintype.linearCombination ℤ e' (x + Pi.single i 1) =
      Fintype.linearCombination ℤ e' x + e' i := linearCombination_add_single e'
  have hdF : coboundary (timeSteps τ e') (1 + 1) (fieldStrength (timeSteps τ e') r 1 c) = 0 :=
    coboundary_fieldStrength c
  -- the time window of the box
  have hwin : ∀ {j : ℕ} (c' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) j),
      c' ∈ boxCells coordFrame lo hi j →
        s ≤ c'.site 0 ∧
          c'.site 0 + (if (0 : Fin (n + 1)) ∈ (c'.dirs : Finset _) then 1 else 0) ≤ s + 1 := by
    intro j c' hc'
    have := ((mem_boxCells_coordFrame_iff).1 hc' 0)
    rw [hlo, hhi] at this
    split_ifs at this ⊢ <;> omega
  -- the cell of `T × Y` read by `timeHom`
  have hcell : ∀ {j : ℕ} (c' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) j),
      (⟨timeHom τ e' c'.site, c'.dirs⟩ : CubicalCell (T × Y) (Fin (n + 1)) j) =
        ⟨((tailCell c').site.1 • τ, Fintype.linearCombination ℤ e' (tailCell c').site.2),
          (tailCell c').dirs⟩ := by
    intro j c'
    rw [timeHom_eq]
    rfl
  refine ⟨fun c' hc' ↦ ?_, fun σ' hσ' ↦ ?_⟩
  · -- the phases
    obtain ⟨hs0, hs1⟩ := hwin c' hc'
    beta_reduce
    rw [hcell c']
    obtain ⟨q, hq⟩ := (cellEquiv (k := 0)).surjective (tailCell c')
    have hsite : (tailCell c').site.1 = c'.site 0 := rfl
    have hdirs : (tailCell c').dirs = c'.dirs := rfl
    rw [← hq]
    rcases q with ⟨t, b⟩ | ⟨t, v⟩
    · have ht : t = c'.site 0 := by rw [← hsite, ← hq]; rfl
      have h0 : (0 : Fin (n + 1)) ∉ (c'.dirs : Finset _) := by
        rw [← hdirs, ← hq]
        exact zero_notMem_map_succEmb _
      rw [ite_eq_right h0, add_zero] at hs1
      rw [cellEquiv_inl, slabCochain_spatialCell]
      generalize Fintype.linearCombination ℤ e' = Φs
      change _ = phase (timeSteps τ e') r 1 c (spatialCell (t • τ) ⟨Φs b.site, b.dirs⟩)
      have hph : phase (timeSteps τ e') r 1 c (spatialCell (t • τ) ⟨Φs b.site, b.dirs⟩) =
          phase e' r 1 (configurationSlice τ e' r 1 (t • τ) c) ⟨Φs b.site, b.dirs⟩ := by
        rw [phase_configurationSlice]
        rfl
      rw [hph]
      rcases (show t = s ∨ t = s + 1 by omega) with h | h <;> rw [h]
      · rw [ite_eq_left rfl]
        exact hA _
      · rw [ite_eq_right (show ¬(s + 1 = s) by omega), ite_eq_left rfl, add_zsmul, one_zsmul]
        exact coe_add_coboundary_add_temporalSlice c (s • τ) hA ha _
    · have ht : t = c'.site 0 := by rw [← hsite, ← hq]; rfl
      have h0 : (0 : Fin (n + 1)) ∈ (c'.dirs : Finset _) := by
        rw [← hdirs, ← hq]
        exact Finset.mem_insert_self _ _
      rw [ite_eq_left h0] at hs1
      have hts : t = s := by omega
      rw [hts, cellEquiv_inr, slabCochain_temporalCell, ite_eq_left rfl]
      exact ha _
  · -- the curvature
    obtain ⟨hs0, hs1⟩ := hwin σ' hσ'
    have hd := congrFun (coboundary_comp_tailCell (k := 1) (slabCochain s
      (fun b ↦ Ā₀ ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩)
      (fun b ↦ (Ā₀ + coboundary e' 0 ā₀ +
        temporalSlice (s • τ) (fieldStrength (timeSteps τ e') r 1 c))
          ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩)
      (fun v ↦ ā₀ ⟨Fintype.linearCombination ℤ e' v.site, v.dirs⟩))) σ'
    rw [hd, hcell σ']
    have hF' : ∀ σ ∈ H, coboundary e' 1 Ā₀ σ =
        spatialSlice (s • τ) (fieldStrength (timeSteps τ e') r 1 c) σ := fun σ hσ ↦ by
      rw [hF σ hσ, fieldStrength_configurationSlice]
    generalize fieldStrength (timeSteps τ e') r 1 c = F at hF' hdF ⊢
    generalize Fintype.linearCombination ℤ e' = Φs at hΦ hH ⊢
    obtain ⟨q, hq⟩ := (cellEquiv (k := 1)).surjective (tailCell σ')
    have hsite : (tailCell σ').site.1 = σ'.site 0 := rfl
    have hdirs : (tailCell σ').dirs = σ'.dirs := rfl
    rw [← hq]
    rcases q with ⟨t, σ⟩ | ⟨t, b⟩
    · have ht : t = σ'.site 0 := by rw [← hsite, ← hq]; rfl
      have h0 : (0 : Fin (n + 1)) ∉ (σ'.dirs : Finset _) := by
        rw [← hdirs, ← hq]
        exact zero_notMem_map_succEmb _
      rw [ite_eq_right h0, add_zero] at hs1
      -- the spatial plaquette lies in the spatial box
      have hσH : (⟨Φs σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H := by
        refine hH σ ((mem_boxCells_coordFrame_iff).2 fun i ↦ ?_)
        have hb := (mem_boxCells_coordFrame_iff).1 hσ' i.succ
        have hs : σ'.site i.succ = σ.site i := by
          change Fin.tail σ'.site i = _
          rw [show Fin.tail σ'.site = (tailCell σ').site.2 from rfl, ← hq]
          rfl
        have hm : i.succ ∈ (σ'.dirs : Finset _) ↔ i ∈ (σ.dirs : Finset _) := by
          rw [← hdirs, ← hq]
          change i.succ ∈ (σ.dirs : Finset (Fin n)).map (Fin.succEmb n) ↔ _
          rw [Finset.mem_map]
          exact ⟨fun ⟨j, hj, hji⟩ ↦ (Fin.succ_injective n hji) ▸ hj, fun h ↦ ⟨i, h, rfl⟩⟩
        rw [hs] at hb
        simp only [hm] at hb
        exact hb
      rw [cellEquiv_inl, coboundary_spatialCell]
      change _ = spatialSlice (t • τ) F ⟨Φs σ.site, σ.dirs⟩
      rcases (show t = s ∨ t = s + 1 by omega) with h | h <;> rw [h]
      · rw [spatialSlice_slabCochain, congrFun (coboundary_comp (k := 1) hΦ Ā₀), hF' _ hσH]
      · rw [spatialSlice_add_one_slabCochain,
          congrFun (coboundary_comp (k := 1) hΦ
            (Ā₀ + coboundary e' 0 ā₀ + temporalSlice (s • τ) F)),
          map_add, map_add, coboundary_coboundary, add_zero, Pi.add_apply, hF' _ hσH,
          add_zsmul, one_zsmul]
        have hB := coboundary_temporalCell τ e' F (s • τ) ⟨Φs σ.site, σ.dirs⟩
        rw [hdF, Pi.zero_apply] at hB
        linarith
    · have ht : t = σ'.site 0 := by rw [← hsite, ← hq]; rfl
      have h0 : (0 : Fin (n + 1)) ∈ (σ'.dirs : Finset _) := by
        rw [← hdirs, ← hq]
        exact Finset.mem_insert_self _ _
      rw [ite_eq_left h0] at hs1
      have hts : t = s := by omega
      rw [hts, cellEquiv_inr, coboundary_temporalCell, spatialSlice_add_one_slabCochain,
        spatialSlice_slabCochain, temporalSlice_slabCochain,
        congrFun (coboundary_comp (k := 0) hΦ ā₀)]
      change _ = temporalSlice (s • τ) F ⟨Φs b.site, b.dirs⟩
      simp only [Pi.add_apply]
      ring

end Lift

end AbelianGauge
