/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import GibbsMeasure.Model.LatticeGauge.DomainSequence

/-!
# Active anchors, passive pockets and paid connectors

The boundary terms of the large-field operation of T. Bałaban, CMP 122 (1989) 355, (1.49)–(1.70),
are bounded by `exp (-κ d_{j,Z}(X))` with the **relative** linear size `d_{j,Z}`, which does not
charge the cubes of the large-field region `Z`. The printed persistence of such a bound for old
terms after later completions, (1.66)–(1.67), is false: two terms meeting only inside a pocket
`W` have relative sizes `0` while their union has relative size `n - 1` (research note RS1 §3).
The repair (RS1 §§5–6) charges every term to an **active anchor** `A` and lets passive pockets
`W` enlarge only the read support `A ∪ W`. This file proves the generic part.

* `relativeLinearSize W X`: the tree length of the networks inside the cubes of `X` meeting the
  cubes of `X ∖ W` (RS1 (5.2)); `anchorLinearSize A` is the plain linear size of `A` (RS1 (5.1)),
  the carrier's `treeLength`.
* **The anchor controls the current relative length** (RS1 Theorem 5.1):
  `relativeLinearSize W (A ∪ W) ≤ anchorLinearSize A` (`relativeLinearSize_union_le`), finite for
  a wall-connected anchor (`anchorLinearSize_ne_top`), so a bound `B e^{-ρ d(A)}` gives
  `B e^{-ρ d_W(A ∪ W)}` (`le_exp_relativeLinearSize_of_le`).
* **A connector is paid once** (RS1 Lemma 5.2, `norm_le_of_connector`,
  `norm_le_of_connector_half`): `d(A_y) ≤ d(A_F) + c_ℓ q` and
  `‖F_y‖ ≤ B e^{-ρ d(A_F)} e^{-λ q}` with `λ ≥ ρ′ c_ℓ` give `‖F_y‖ ≤ B e^{-ρ′ d(A_y)}`.
* **An iterable weighted transition** (RS1 Lemma 5.3, `sum_mul_exp_le_of_transition`).
* **The finite-assignment transfer** (RS1 Theorem 6.1, `norm_sum_le_of_transfer`).
* **Multilevel pockets on one scale** (RS8 §5.1): the common refinement of the cell maps of
  several levels represents every multilevel region exactly (`preimage_commonRefinement`); for
  nested cell maps the finest level does (`preimage_refineTo`), and the levels of the tower are
  nested (`towerIndex_towerIndex`, the alignment of the cells of the levels).
* **Same-lift relative torus length** (RS8 §5.2, `torusRelativeTreeLength`): the infimum over
  lifts `Z` of `X` of the tree length inside the cubes of `Z` meeting the lifted cubes over `B`;
  `torusRelativeTreeLength_self` (`B = X` gives the carrier's `torusTreeLength`) and the paid
  anchor comparison on the torus, `torusRelativeTreeLength_union_sdiff_le`
  (`d^rel(A ∪ W, A ∖ W) ≤ d(A)`).
-/

@[expose] public section

open EuclideanSpace Set
open scoped ENNReal

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι]

/-! ### Relative linear size -/

/-- **The relative linear size** `d_W(X)` (RS1 (5.2); CMP 122b `d_{j,Z}`): the least length of a
connected network inside the cubes of `X` meeting the closed cube of every member of `X ∖ W`. -/
noncomputable def relativeLinearSize (W X : Finset (ι → ℤ)) : ℝ≥0∞ :=
  treeLength (⋃ x ∈ X, unitCube x) (unitCube '' ((X \ W : Finset (ι → ℤ)) : Set (ι → ℤ)))

/-- **The linear size of an anchor** `d(A)` (RS1 (5.1)): the carrier's tree length of `A`. -/
noncomputable def anchorLinearSize (A : Finset (ι → ℤ)) : ℝ≥0∞ :=
  treeLength (⋃ a ∈ A, unitCube a) (unitCube '' (A : Set (ι → ℤ)))

/-- **The anchor controls the current relative length** (RS1 Theorem 5.1): a network admissible
for the anchor `A` is admissible for `A ∪ W` relative to the pocket `W`. -/
theorem relativeLinearSize_union_le (A W : Finset (ι → ℤ)) :
    relativeLinearSize W (A ∪ W) ≤ anchorLinearSize A := by
  refine treeLength_le_treeLength ?_ ?_
  · exact Set.biUnion_subset_biUnion_left (by simp)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨unitCube x, ⟨x, ?_, rfl⟩, subset_rfl⟩
    have hx' := Finset.mem_coe.1 hx
    rw [Finset.mem_sdiff, Finset.mem_union] at hx'
    exact Finset.mem_coe.2 (hx'.1.resolve_right hx'.2)

/-- **A wall-connected anchor has finite linear size**: `d(A) ≤ #A - 1`. -/
theorem anchorLinearSize_ne_top [DecidableEq ι] {A : Finset (ι → ℤ)}
    (hA : ((SimpleGraph.addCayley (Set.range fun i : ι ↦ Pi.single i (1 : ℤ))).induce
      (A : Set (ι → ℤ))).Connected) : anchorLinearSize A ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top A.card)
    (le_self_add.trans (treeLength_add_one_le_card hA))

/-- **A bound charged to the anchor is a bound in the relative length** (RS1 (5.4)), for
`ρ ≥ 0` and a wall-connected anchor. -/
theorem le_exp_relativeLinearSize_of_le [DecidableEq ι] {A W : Finset (ι → ℤ)}
    (hA : ((SimpleGraph.addCayley (Set.range fun i : ι ↦ Pi.single i (1 : ℤ))).induce
      (A : Set (ι → ℤ))).Connected) {x B ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : x ≤ B * Real.exp (-ρ * (anchorLinearSize A).toReal)) (hB : 0 ≤ B) :
    x ≤ B * Real.exp (-ρ * (relativeLinearSize W (A ∪ W)).toReal) := by
  refine hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
  have := ENNReal.toReal_mono (anchorLinearSize_ne_top hA) (relativeLinearSize_union_le A W)
  nlinarith

/-! ### Paid connectors -/

/-- **A connector is paid once** (RS1 Lemma 5.2, (5.5)): if `d(A_y) ≤ d(A_F) + c_ℓ q`,
`‖F_y‖ ≤ B e^{-ρ d(A_F)} e^{-λ q}`, `0 ≤ ρ′ ≤ ρ`, `q ≥ 0`, `d(A_F) ≥ 0` and `λ ≥ ρ′ c_ℓ`, then
`‖F_y‖ ≤ B e^{-ρ′ d(A_y)}`. -/
theorem norm_le_of_connector {x B ρ ρ' lam cℓ q dF dy : ℝ} (hB : 0 ≤ B) (hρ' : 0 ≤ ρ')
    (hρρ' : ρ' ≤ ρ) (hq : 0 ≤ q) (hdF : 0 ≤ dF) (hlam : ρ' * cℓ ≤ lam) (hd : dy ≤ dF + cℓ * q)
    (hx : x ≤ B * Real.exp (-ρ * dF) * Real.exp (-lam * q)) :
    x ≤ B * Real.exp (-ρ' * dy) := by
  refine hx.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
  have h1 : ρ' * dy ≤ ρ' * dF + ρ' * cℓ * q := by nlinarith
  have h2 : ρ' * dF ≤ ρ * dF := mul_le_mul_of_nonneg_right hρρ' hdF
  have h3 : ρ' * cℓ * q ≤ lam * q := mul_le_mul_of_nonneg_right hlam hq
  linarith

/-- **A connector is paid once, with half the connector decay to spare** (RS1 Lemma 5.2, (5.6)):
if `λ / 2 ≥ ρ′ c_ℓ`, the bound keeps the factor `e^{-λ q / 2}`. -/
theorem norm_le_of_connector_half {x B ρ ρ' lam cℓ q dF dy : ℝ} (hB : 0 ≤ B) (hρ' : 0 ≤ ρ')
    (hρρ' : ρ' ≤ ρ) (hq : 0 ≤ q) (hdF : 0 ≤ dF) (hlam : ρ' * cℓ ≤ lam / 2)
    (hd : dy ≤ dF + cℓ * q) (hx : x ≤ B * Real.exp (-ρ * dF) * Real.exp (-lam * q)) :
    x ≤ B * Real.exp (-ρ' * dy) * Real.exp (-(lam / 2) * q) := by
  refine hx.trans ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
  have h1 : ρ' * dy ≤ ρ' * dF + ρ' * cℓ * q := by nlinarith
  have h2 : ρ' * dF ≤ ρ * dF := mul_le_mul_of_nonneg_right hρρ' hdF
  have h3 : ρ' * cℓ * q ≤ lam / 2 * q := mul_le_mul_of_nonneg_right hlam hq
  linarith

/-- **An iterable weighted transition** (RS1 Lemma 5.3, (5.10)): if the outputs `u` of a term `t`
have `d(A_u) ≤ d(A_t) + c q(u)`, `‖F_u‖ ≤ ‖F_t‖ a(u) e^{-λ q(u)}`, `λ ≥ ρ c`, `ρ ≥ 0`, and
`∑_u a(u) e^{-(λ - ρ c) q(u)} ≤ C`, then `∑_u ‖F_u‖ e^{ρ d(A_u)} ≤ C ‖F_t‖ e^{ρ d(A_t)}`. -/
theorem sum_mul_exp_le_of_transition {U : Type*} (s : Finset U) {Ft ρ c lam dt C : ℝ}
    {Fu a q du : U → ℝ} (hFt : 0 ≤ Ft) (hρ : 0 ≤ ρ) (ha : ∀ u ∈ s, 0 ≤ a u)
    (hd : ∀ u ∈ s, du u ≤ dt + c * q u)
    (hF : ∀ u ∈ s, Fu u ≤ Ft * a u * Real.exp (-lam * q u))
    (hC : ∑ u ∈ s, a u * Real.exp (-(lam - ρ * c) * q u) ≤ C) :
    ∑ u ∈ s, Fu u * Real.exp (ρ * du u) ≤ C * (Ft * Real.exp (ρ * dt)) := by
  have hterm : ∀ u ∈ s, Fu u * Real.exp (ρ * du u) ≤
      Ft * Real.exp (ρ * dt) * (a u * Real.exp (-(lam - ρ * c) * q u)) := by
    intro u hu
    calc Fu u * Real.exp (ρ * du u)
        ≤ Ft * a u * Real.exp (-lam * q u) * Real.exp (ρ * du u) :=
          mul_le_mul_of_nonneg_right (hF u hu) (Real.exp_pos _).le
      _ ≤ Ft * a u * Real.exp (-lam * q u) * Real.exp (ρ * (dt + c * q u)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hd u hu) hρ
          · exact mul_nonneg (mul_nonneg hFt (ha u hu)) (Real.exp_pos _).le
      _ = Ft * Real.exp (ρ * dt) * (a u * Real.exp (-(lam - ρ * c) * q u)) := by
          have he : Real.exp (-lam * q u) * Real.exp (ρ * (dt + c * q u)) =
              Real.exp (ρ * dt) * Real.exp (-(lam - ρ * c) * q u) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
          calc Ft * a u * Real.exp (-lam * q u) * Real.exp (ρ * (dt + c * q u))
              = Ft * a u * (Real.exp (-lam * q u) * Real.exp (ρ * (dt + c * q u))) := by ring
            _ = Ft * Real.exp (ρ * dt) * (a u * Real.exp (-(lam - ρ * c) * q u)) := by
                rw [he]; ring
  calc ∑ u ∈ s, Fu u * Real.exp (ρ * du u)
      ≤ ∑ u ∈ s, Ft * Real.exp (ρ * dt) * (a u * Real.exp (-(lam - ρ * c) * q u)) :=
        Finset.sum_le_sum hterm
    _ = Ft * Real.exp (ρ * dt) * ∑ u ∈ s, a u * Real.exp (-(lam - ρ * c) * q u) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Ft * Real.exp (ρ * dt) * C :=
        mul_le_mul_of_nonneg_left hC (mul_nonneg hFt (Real.exp_pos _).le)
    _ = C * (Ft * Real.exp (ρ * dt)) := mul_comm _ _

/-! ### The finite-assignment transfer -/

/-- **The finite-assignment transfer** (RS1 Theorem 6.1, (6.5)): for elements `T_a` of a normed
space with `‖T_a‖ ≤ C_re B₀ e^{-κ D_a} e^{-κ_m m_a}`, `D_min ≤ D_a`, `B₀ e^{-(κ/2) D_min} ≤ 1`,
`D₊ ≤ D_a / L + C_d m_a` and the entropy bound
`∑_a e^{-(κ/2 - κ₊/L) D_a - (κ_m - κ₊ C_d) m_a} ≤ K_ent`, one has
`‖∑_a T_a‖ ≤ C_re K_ent e^{-κ₊ D₊}`. -/
theorem norm_sum_le_of_transfer {E I : Type*} [SeminormedAddCommGroup E] (s : Finset I)
    (T : I → E) (D m : I → ℝ) {L Cre B₀ κ κp κm Dmin Dp Cd Kent : ℝ} (hL : 0 < L)
    (hCre : 0 ≤ Cre) (hB₀ : 0 ≤ B₀) (hκ : 0 ≤ κ) (hκp : 0 ≤ κp)
    (hT : ∀ a ∈ s, ‖T a‖ ≤ Cre * B₀ * Real.exp (-κ * D a) * Real.exp (-κm * m a))
    (hmin : ∀ a ∈ s, Dmin ≤ D a) (hB : B₀ * Real.exp (-(κ / 2) * Dmin) ≤ 1)
    (hDp : ∀ a ∈ s, Dp ≤ D a / L + Cd * m a)
    (hent : ∑ a ∈ s, Real.exp (-(κ / 2 - κp / L) * D a - (κm - κp * Cd) * m a) ≤ Kent) :
    ‖∑ a ∈ s, T a‖ ≤ Cre * Kent * Real.exp (-κp * Dp) := by
  have hterm : ∀ a ∈ s, ‖T a‖ ≤ Cre * Real.exp (-κp * Dp) *
      Real.exp (-(κ / 2 - κp / L) * D a - (κm - κp * Cd) * m a) := by
    intro a ha
    have hBa : B₀ * Real.exp (-(κ / 2) * D a) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB₀) hB
      have := hmin a ha
      nlinarith
    have hsplit : Real.exp (-κ * D a) =
        Real.exp (-(κ / 2) * D a) * Real.exp (-(κ / 2) * D a) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : ‖T a‖ ≤ Cre * Real.exp (-(κ / 2) * D a) * Real.exp (-κm * m a) := by
      refine (hT a ha).trans ?_
      rw [hsplit]
      have he := (Real.exp_pos (-(κ / 2) * D a)).le
      have he' := (Real.exp_pos (-κm * m a)).le
      calc Cre * B₀ * (Real.exp (-(κ / 2) * D a) * Real.exp (-(κ / 2) * D a)) *
            Real.exp (-κm * m a)
          = Cre * (B₀ * Real.exp (-(κ / 2) * D a)) * Real.exp (-(κ / 2) * D a) *
            Real.exp (-κm * m a) := by ring
        _ ≤ Cre * 1 * Real.exp (-(κ / 2) * D a) * Real.exp (-κm * m a) := by gcongr
        _ = Cre * Real.exp (-(κ / 2) * D a) * Real.exp (-κm * m a) := by ring
    have h69 : κp * Dp ≤ κp / L * D a + κp * Cd * m a := by
      have := mul_le_mul_of_nonneg_left (hDp a ha) hκp
      have e : κp * (D a / L + Cd * m a) = κp / L * D a + κp * Cd * m a := by
        field_simp
      linarith
    calc ‖T a‖ ≤ Cre * Real.exp (-(κ / 2) * D a) * Real.exp (-κm * m a) := h1
      _ = Cre * Real.exp (-(κ / 2) * D a + -κm * m a) := by rw [Real.exp_add]; ring
      _ ≤ Cre * Real.exp (-κp * Dp + (-(κ / 2 - κp / L) * D a - (κm - κp * Cd) * m a)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCre
          linarith
      _ = Cre * Real.exp (-κp * Dp) *
          Real.exp (-(κ / 2 - κp / L) * D a - (κm - κp * Cd) * m a) := by
          rw [Real.exp_add]; ring
  calc ‖∑ a ∈ s, T a‖ ≤ ∑ a ∈ s, ‖T a‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ s, Cre * Real.exp (-κp * Dp) *
          Real.exp (-(κ / 2 - κp / L) * D a - (κm - κp * Cd) * m a) := Finset.sum_le_sum hterm
    _ = Cre * Real.exp (-κp * Dp) *
          ∑ a ∈ s, Real.exp (-(κ / 2 - κp / L) * D a - (κm - κp * Cd) * m a) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Cre * Real.exp (-κp * Dp) * Kent :=
        mul_le_mul_of_nonneg_left hent (mul_nonneg hCre (Real.exp_pos _).le)
    _ = Cre * Kent * Real.exp (-κp * Dp) := by ring

/-! ### Multilevel pockets on one scale -/

section Refinement

variable {T : Type*} {I : Type*} {C : I → Type*}

/-- **The common refinement** of the cell maps `c i` of the levels `i` (RS8 (5.1)): a point goes
to the tuple of its cells. -/
def commonRefinement (c : (i : I) → T → C i) (x : T) : (i : I) → C i :=
  fun i ↦ c i x

/-- **The representative of a region of level `i`** in the common refinement (RS8 (5.2)). -/
def refinementLift (i : I) (Y : Set (C i)) : Set ((i : I) → C i) :=
  {a | a i ∈ Y}

/-- **The common refinement represents every region exactly** (RS8 Theorem 5.1): the points
of the representative of `Y` are the points of `Y`. -/
theorem preimage_commonRefinement (c : (i : I) → T → C i) (i : I) (Y : Set (C i)) :
    commonRefinement c ⁻¹' refinementLift i Y = c i ⁻¹' Y :=
  rfl

/-- **The finest-level representative** of a region of level `i` (RS8 (5.5)). -/
def refineTo {Ci Cs : Type*} (ci : T → Ci) (cs : T → Cs) (Y : Set Ci) : Set Cs :=
  cs '' (ci ⁻¹' Y)

/-- **For nested cell maps the finest level represents every region exactly** (RS8 (5.5)): if
the cell of level `s` determines the cell of level `i`, then `c_s⁻¹ (Ref Y) = c_i⁻¹ Y`. -/
theorem preimage_refineTo {Ci Cs : Type*} {ci : T → Ci} {cs : T → Cs}
    (hnest : ∀ x y, cs x = cs y → ci x = ci y) (Y : Set Ci) :
    cs ⁻¹' refineTo ci cs Y = ci ⁻¹' Y := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    show ci x ∈ Y
    rw [← hnest y x hxy]
    exact hy
  · exact fun hx ↦ ⟨x, hx, rfl⟩

end Refinement

omit [Fintype ι] in
/-- **The levels of the tower are nested** (RS8 (5.6)): the site of level `i` of a fine site is
the site of level `i` of its site of level `j`, for `i ≤ j ≤ k`. -/
theorem towerIndex_towerIndex {L N k i j : ℕ} [NeZero L] [NeZero N] (hij : i ≤ j) (hjk : j ≤ k)
    (x : ι → ZMod (towerSize L N k)) :
    towerIndex L N j i (towerIndex L N k j x) = towerIndex L N k i x := by
  funext μ
  have h := val_towerIndex (L := L) (N := N) hjk x μ
  change (((towerIndex L N k j x μ).val / L ^ (j - i) : ℕ) : ZMod (towerSize L N i)) =
    (((x μ).val / L ^ (k - i) : ℕ) : ZMod (towerSize L N i))
  rw [h, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  omega

/-! ### Same-lift relative torus length -/

section Torus

variable {N : ℕ}

/-- **The same-lift relative torus length** (RS8 (5.7)–(5.8)): the infimum over the lifts `Z` of
`X` of the tree length of the networks inside the cubes of `Z` meeting the cubes of `Z` over
`B`. Required and ambient cubes use the same lift. -/
noncomputable def torusRelativeTreeLength (N : ℕ) (X B : Finset (ι → ZMod N)) : ℝ≥0∞ :=
  ⨅ (Z : Finset (ι → ℤ)) (_ : Z.image (fun n i ↦ (n i : ZMod N)) = X),
    treeLength (⋃ n ∈ Z, unitCube n)
      (unitCube '' {z | z ∈ Z ∧ (fun i ↦ (z i : ZMod N)) ∈ B})

/-- **Without pockets the relative length is the torus tree length** (RS8 (5.9)). -/
theorem torusRelativeTreeLength_self (X : Finset (ι → ZMod N)) :
    torusRelativeTreeLength N X X = torusTreeLength N X := by
  refine iInf_congr fun Z ↦ iInf_congr fun hZ ↦ ?_
  congr 2
  ext z
  constructor
  · exact fun hz ↦ hz.1
  · exact fun hz ↦ ⟨hz, hZ ▸ Finset.mem_image_of_mem _ hz⟩

/-- **The paid anchor controls the relative torus length** (RS8 Theorem 5.2): for torus sets `A`
and `W`, `d^rel(A ∪ W, A ∖ W) ≤ d(A)`. Every lift of `A` extends to a lift of `A ∪ W` by
representatives of `W ∖ A`, and a network for the lift of `A` is admissible for the extension. -/
theorem torusRelativeTreeLength_union_sdiff_le [DecidableEq ι] [NeZero N]
    (A W : Finset (ι → ZMod N)) :
    torusRelativeTreeLength N (A ∪ W) (A \ W) ≤ torusTreeLength N A := by
  refine le_torusTreeLength fun ZA hZA ↦ ?_
  -- representatives of the cells of `W` outside `A`
  set s : (ι → ZMod N) → (ι → ℤ) := fun x i ↦ ((x i).val : ℤ) with hs
  have hsπ : ∀ x : ι → ZMod N, (fun i ↦ ((s x i : ℤ) : ZMod N)) = x := fun x ↦ by
    funext i; simp [hs]
  set ZX : Finset (ι → ℤ) := ZA ∪ (W \ A).image s with hZX
  have hZX' : ZX.image (fun n i ↦ (n i : ZMod N)) = A ∪ W := by
    rw [hZX, Finset.image_union, hZA, Finset.image_image]
    have : ((W \ A).image ((fun n i ↦ (n i : ZMod N)) ∘ s)) = W \ A := by
      rw [show ((fun n i ↦ (n i : ZMod N)) ∘ s) = id from funext hsπ, Finset.image_id]
    rw [this]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  refine (iInf₂_le ZX hZX').trans (treeLength_le_treeLength ?_ ?_)
  · exact Set.biUnion_subset_biUnion_left (fun z hz ↦ Finset.mem_coe.2
      (Finset.mem_union_left _ (Finset.mem_coe.1 hz)))
  · rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
    refine ⟨unitCube z, ⟨z, ?_, rfl⟩, subset_rfl⟩
    rcases Finset.mem_union.1 hz with hz | hz
    · exact Finset.mem_coe.2 hz
    · exfalso
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [hsπ] at hzB
      exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hzB).1

end Torus

end LatticeGauge.LargeField
