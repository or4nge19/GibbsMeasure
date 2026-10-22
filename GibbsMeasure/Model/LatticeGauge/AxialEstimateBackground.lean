/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimate

/-!
# The nonlinear axial-gauge estimate at a general background

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Lemma 1, (1.24)–(1.25), pp. 79–80.

**The relative axial gauge.** Write a unitary field as `V′V₀` (CMP 99a (1.16)), `V₀` a background.
The transport of `V′` relative to `V₀` along a path `Γ` from `y` is the ordered product
`∏_{b ∈ Γ} R(V₀(Γ_{y, b₋})) V′_b` of (1.19), `R(g) h = g h g⁻¹` (`relativePathHolonomy`; the
relative variable of a forward step is `V′_b`, `relativePathHolonomy_cons_true`). Expanding as in
(1.21), `(V′V₀)(Γ) = (R(V₀)V′)(Γ) V₀(Γ)` (`relativePathHolonomy_eq`), so the axial gauge relative
to `V₀`, `(R(V₀)V′)(Γ_{y,x}) = 1` along the axial contour from the centre `y` of each block to each
of its sites `x`, is `(V′V₀)(Γ_{y,x}) = V₀(Γ_{y,x})` (`relativePathHolonomy_eq_one_iff`).

**Theorem** (`norm_sub_one_le_of_torusRelativeAxial`). On the torus `(ℤ/LN)^ι`, `d = |ι|`, let
`V′` be in the block axial gauge of an ordering `o` of the directions relative to `V₀`. If the
plaquette holonomies of `V₀` and of `V′V₀` are within `δ` of `1`, and on every coarse link the
double-contour averages (0.4) (`torusBlockAverageMap`) of `V′V₀` and of `V₀` are within `a` of each
other, then every link of `V′` is within `a + (π + 4) ((d + 1) L)² δ` of `1`.

**Proof.** Transform both fields by the axial frames `g(x) = V₀(Γ_{y,x})` of the background.
Both transformed fields are in the block axial gauge
(`pathHolonomy_gaugeTransform_torusAxialFrame_eq_one`), their plaquettes are conjugated, their
coarse links are transformed by the frames at the block centres, which keeps their distance `a`
(`torusBlockAverageMap_gaugeTransform`), and `‖V′_b - 1‖ = ‖(V′V₀)_b - (V₀)_b‖` is the distance
of the two transformed links. Inside a block both are within `((d + 1) L)² δ` of `1`
(`norm_sub_one_le_of_torusAxial_of_lt`). Across a face along `μ` each is within
`2 ((d + 1) L)² δ` of its straight transport `S` of `L` steps from the block centre
(`norm_sub_pathHolonomy_replicate_le_of_torusAxial`); the coarse links are
`exp (i Y) S` with `‖Y‖ ≤ π / 2 ((d + 1) L)² δ` (`norm_blockAverageGenerator_le`), so the two
straight transports are within `a + π ((d + 1) L)² δ` of each other.

**Comparison with the printed Lemma 1.** The printed hypotheses are (1.7) for `k = 1`,
`|U(∂p) - 1| < α₀ L⁻²` on `Ω₁`, for `V₀` and `V′V₀`, and (1.24): the relative axial gauge and
`|\overline{V′V₀} - \bar V₀| < α₁` on `Ω₁^{(1)}`; the conclusion (1.25) is
`|V′ - 1| < 4 d² α₀ + α₁` on `Ω₁`. Here the hypotheses hold on the whole torus, `δ = α₀ L⁻²` and
`a = α₁`, and the conclusion is `‖V′ - 1‖ ≤ α₁ + (π + 4) (d + 1)² α₀`: the same form, the constant
ours. Closeness of the averages is `hM`; equivalently the relative average (1.20)
`Ṽ′ = \overline{V′V₀} \bar V₀⁻¹` is within `a` of `1` (`CStarRing.norm_coe_unitary_sub`). The
printed proof bounds the links inside a block by `(d - 1)(L - 1) 2 α₀ L⁻²`, linearly in `L`; the
discrete Stokes bound used here gives `((d + 1) L)² δ`, the same order `α₀` at `δ = α₀ L⁻²`. The
case `V₀ = 1` is `norm_sub_one_le_of_torusAxial`, with `a + (π / 2 + 2) ((d + 1) L)² δ`.

**Not proved here.** The locality remark after the proof (p. 80): the bound for a bond uses (1.7)
and (1.24) only on the two blocks it meets. The discrete Stokes bound
`norm_pathHolonomy_sub_le_of_perm` and `norm_blockAverageGenerator_le` take the plaquette bound on
the whole torus.
-/

@[expose] public section

open Real

namespace LatticeGauge

variable {ι A : Type*}

/-! ### The transport relative to a background -/

section Relative

variable {X G : Type*} [AddGroup X] [Group G]

variable (e : ι → X) in
/-- **The transport of `V′` relative to a background `V₀`** along the word `w` from `x`
(T. Bałaban, CMP 99 (1985), 75, (1.19)): the ordered product `∏_b R(V₀(Γ_{x, b₋})) V′_b` over the
steps of the path, `R(g) h = g h g⁻¹`. The relative variable of a step is the transport of `V′V₀`
along it times the inverse transport of `V₀`: `V′_b` forward along the link `b`
(`relativePathHolonomy_cons_true`), `R(V₀_b⁻¹) V′_b⁻¹` backward
(`relativePathHolonomy_cons_false`). -/
def relativePathHolonomy (V₀ V' : LatticeLink X ι → G) : X → List (ι × Bool) → G
  | _, [] => 1
  | x, s :: w => stepTransport e (V' * V₀) x s * (stepTransport e V₀ x s)⁻¹ *
      (stepTransport e V₀ x s * relativePathHolonomy V₀ V' (stepTarget e x s) w *
        (stepTransport e V₀ x s)⁻¹)

variable {e : ι → X}

@[simp]
theorem relativePathHolonomy_nil (V₀ V' : LatticeLink X ι → G) (x : X) :
    relativePathHolonomy e V₀ V' x [] = 1 :=
  rfl

theorem relativePathHolonomy_cons_true (V₀ V' : LatticeLink X ι → G) (x : X) (μ : ι)
    (w : List (ι × Bool)) :
    relativePathHolonomy e V₀ V' x ((μ, true) :: w) =
      V' ⟨x, μ⟩ * (V₀ ⟨x, μ⟩ * relativePathHolonomy e V₀ V' (x + e μ) w * (V₀ ⟨x, μ⟩)⁻¹) := by
  simp [relativePathHolonomy, stepTransport, stepTarget]

theorem relativePathHolonomy_cons_false (V₀ V' : LatticeLink X ι → G) (x : X) (μ : ι)
    (w : List (ι × Bool)) :
    relativePathHolonomy e V₀ V' x ((μ, false) :: w) =
      (V₀ ⟨x - e μ, μ⟩)⁻¹ * (V' ⟨x - e μ, μ⟩)⁻¹ * V₀ ⟨x - e μ, μ⟩ *
        ((V₀ ⟨x - e μ, μ⟩)⁻¹ * relativePathHolonomy e V₀ V' (x - e μ) w * V₀ ⟨x - e μ, μ⟩) := by
  simp [relativePathHolonomy, stepTransport, stepTarget]

/-- **The transport of `V′V₀` is the relative transport times the transport of `V₀`** (the
expansion (1.21) along a path): `(R(V₀)V′)(Γ) = (V′V₀)(Γ) V₀(Γ)⁻¹`. -/
theorem relativePathHolonomy_eq (V₀ V' : LatticeLink X ι → G) (x : X) (w : List (ι × Bool)) :
    relativePathHolonomy e V₀ V' x w =
      pathHolonomy e (V' * V₀) x w * (pathHolonomy e V₀ x w)⁻¹ := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [relativePathHolonomy, ih, pathHolonomy_cons, pathHolonomy_cons]
    group

/-- **The relative axial condition** (1.19): the transport of `V′` relative to `V₀` along a path
is `1` iff `V′V₀` and `V₀` have the same transport along it. -/
theorem relativePathHolonomy_eq_one_iff {V₀ V' : LatticeLink X ι → G} {x : X}
    {w : List (ι × Bool)} :
    relativePathHolonomy e V₀ V' x w = 1 ↔
      pathHolonomy e (V' * V₀) x w = pathHolonomy e V₀ x w := by
  rw [relativePathHolonomy_eq, mul_inv_eq_one]

end Relative

/-! ### The estimate -/

section Field

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

omit [Fintype ι] [LinearOrder ι] in
/-- **The axial frames of a background put it in the block axial gauge**, and with it every field
with the same transports along the axial contours: gauge transforming by the frames
`g(x) = V₀(Γ_{y,x})`, the transport of `V₀` along the axial contour from the centre `y` of the
block of `x` to `x`, makes the transport of `W` along every axial contour `1`. -/
theorem pathHolonomy_gaugeTransform_torusAxialFrame_eq_one {G : Type*} [Group G] [Finite ι]
    [DecidableEq ι] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {V₀ W : LatticeLink (ι → ZMod (L * N)) ι → G}
    (hW : ∀ x, pathHolonomy (Pi.single · 1) W (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)) =
      pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)))
    (x : ι → ZMod (L * N)) :
    pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x))
            (axialWord o (torusBlockOffset L N x))) W)
        (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) =
      1 := by
  have := Fintype.ofFinite ι
  simp only [pathHolonomy_gaugeTransform, torusBlockIndex_torusBlockCenter,
    torusBlockOffset_torusBlockCenter, axialWord_zero, pathHolonomy_nil, one_mul, hW,
    pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one,
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset, mul_inv_cancel]

variable [CStarAlgebra A] {δ : ℝ}

/-- **The nonlinear axial-gauge estimate at a general background** (T. Bałaban, CMP 99 (1985),
75, Lemma 1, (1.24)–(1.25), pp. 79–80). On the torus `(ℤ/LN)^ι`, let `V′` be in the block axial
gauge of an ordering `o` of all directions relative to a background `V₀`:
`(V′V₀)(Γ_{y,x}) = V₀(Γ_{y,x})` along the axial contour from the centre of each block to each of its
sites (equivalently (1.19), `relativePathHolonomy_eq_one_iff`). If the plaquette holonomies of `V₀`
and of `V′V₀` are within `δ` of `1`, and on every coarse link the double-contour averages (0.4)
of `V′V₀` and of `V₀` are within `a` of each other, then every link of `V′` is within
`a + (π + 4) ((d + 1) L)² δ` of `1`. -/
theorem norm_sub_one_le_of_torusRelativeAxial (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {V₀ V' : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    (hV : ∀ x, pathHolonomy (Pi.single · 1) (V' * V₀)
        (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) =
      pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)))
    (hp₀ : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ δ)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (V' * V₀) p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) {a : ℝ}
    (hM : ∀ c, ‖((torusBlockAverageMap L N (V' * V₀) c : unitary A) : A) -
      torusBlockAverageMap L N V₀ c‖ ≤ a)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖((V' l : unitary A) : A) - 1‖ ≤
      a + (π + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  obtain ⟨x, μ⟩ := l
  set K := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ with hK
  have hK0 : 0 ≤ K := by positivity
  set g : (ι → ZMod (L * N)) → unitary A := fun x ↦ pathHolonomy (Pi.single · 1) V₀
    (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) with hg
  set U₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g (V' * V₀)
    with hU₁
  set V₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V₀ with hV₁
  have hU₁a : ∀ x, pathHolonomy (Pi.single · 1) U₁ (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1 :=
    pathHolonomy_gaugeTransform_torusAxialFrame_eq_one ho ho' hV
  have hV₁a : ∀ x, pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1 :=
    pathHolonomy_gaugeTransform_torusAxialFrame_eq_one ho ho' fun _ ↦ rfl
  -- plaquettes are conjugated
  have hconj (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
      (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
      (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g W) p :
          unitary A) : A) - 1‖ ≤ δ := by
    rw [plaquetteHolonomy_gaugeTransform]
    have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (g p.site)⁻¹
      (plaquetteHolonomy (Pi.single · 1) W p)
    rw [inv_inv] at h
    rw [h]
    exact hW p
  have hpU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U₁ p : unitary A) : A) - 1‖ ≤ δ :=
    hconj _ hp
  have hpV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V₁ p : unitary A) : A) - 1‖ ≤ δ :=
    hconj _ hp₀
  -- the coarse links are transformed by the frames at the block centres
  have hM₁ (c : LatticeLink (ι → ZMod N) ι) :
      ‖((torusBlockAverageMap L N U₁ c : unitary A) : A) - torusBlockAverageMap L N V₁ c‖ ≤ a := by
    rw [hU₁, hV₁, torusBlockAverageMap_gaugeTransform, torusBlockAverageMap_gaugeTransform,
      gaugeTransform_apply, gaugeTransform_apply, CStarRing.norm_coe_unitary_mul_mul_sub]
    exact hM c
  -- the link of `V′` is the distance of the transformed links
  have hlink : ‖((V' ⟨x, μ⟩ : unitary A) : A) - 1‖ =
      ‖((U₁ ⟨x, μ⟩ : unitary A) : A) - V₁ ⟨x, μ⟩‖ := by
    rw [hU₁, hV₁, gaugeTransform_apply, gaugeTransform_apply, Pi.mul_apply,
      CStarRing.norm_coe_unitary_mul_mul_sub, CStarRing.norm_coe_unitary_sub (V' ⟨x, μ⟩ * _),
      mul_inv_cancel_right]
  have ha : 0 ≤ a := (norm_nonneg _).trans (hM ⟨torusBlockIndex L N x, μ⟩)
  rw [hlink]
  obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x μ
  rcases lt_or_eq_of_le (show torusBlockOffset L N x μ + 1 ≤ L - (L / 2 : ℕ) by omega) with
    hx | hx
  · have e₁ := norm_sub_one_le_of_torusAxial_of_lt ho ho' hU₁a hpU hδ x μ hx
    have e₂ := norm_sub_one_le_of_torusAxial_of_lt ho ho' hV₁a hpV hδ x μ hx
    calc ‖((U₁ ⟨x, μ⟩ : unitary A) : A) - V₁ ⟨x, μ⟩‖
        ≤ ‖((U₁ ⟨x, μ⟩ : unitary A) : A) - 1‖ + ‖(1 : A) - V₁ ⟨x, μ⟩‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ K + K := by
          rw [norm_sub_rev (1 : A)]
          exact add_le_add e₁ e₂
      _ ≤ a + (π + 4) * K := by nlinarith [Real.pi_pos]
  · set y := torusBlockCenter L N (torusBlockIndex L N x)
    set c : LatticeLink (ι → ZMod N) ι := ⟨torusBlockIndex L N x, μ⟩
    have f₁ := norm_sub_pathHolonomy_replicate_le_of_torusAxial ho ho' hU₁a hpU hδ x μ hx
    have f₂ := norm_sub_pathHolonomy_replicate_le_of_torusAxial ho ho' hV₁a hpV hδ x μ hx
    set SU := pathHolonomy (Pi.single · 1) U₁ y (List.replicate L (μ, true))
    set SV := pathHolonomy (Pi.single · 1) V₁ y (List.replicate L (μ, true))
    set EU := selfAdjoint.expUnitary
      ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L U₁ y μ⟩
    set EV := selfAdjoint.expUnitary
      ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L V₁ y μ⟩
    have hMU : torusBlockAverageMap L N U₁ c = EU * SU := rfl
    have hMV : torusBlockAverageMap L N V₁ c = EV * SV := rfl
    have hEU : ‖((EU : unitary A) : A) - 1‖ ≤ π / 2 * K :=
      (Unitary.norm_expUnitary_sub_one_le _).trans
        (norm_blockAverageGenerator_le hδ hpU (NeZero.pos L) y μ)
    have hEV : ‖((EV : unitary A) : A) - 1‖ ≤ π / 2 * K :=
      (Unitary.norm_expUnitary_sub_one_le _).trans
        (norm_blockAverageGenerator_le hδ hpV (NeZero.pos L) y μ)
    have hS : ‖((SU : unitary A) : A) - SV‖ ≤ a + π * K := by
      have hSU : SU = EU⁻¹ * (EU * SU) := by group
      have hSV : SV = EV⁻¹ * (EV * SV) := by group
      rw [hSU, hSV]
      refine (CStarRing.norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans ?_
      rw [CStarRing.norm_coe_unitary_inv_sub_inv, ← hMU, ← hMV]
      have hE : ‖((EU : unitary A) : A) - EV‖ ≤ π / 2 * K + π / 2 * K :=
        (norm_sub_le_norm_sub_add_norm_sub _ (1 : A) _).trans
          (add_le_add hEU (by rw [norm_sub_rev]; exact hEV))
      linarith [hM₁ c]
    calc ‖((U₁ ⟨x, μ⟩ : unitary A) : A) - V₁ ⟨x, μ⟩‖
        ≤ ‖((U₁ ⟨x, μ⟩ : unitary A) : A) - SU‖ + ‖((SU : unitary A) : A) - V₁ ⟨x, μ⟩‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖((U₁ ⟨x, μ⟩ : unitary A) : A) - SU‖ +
          (‖((SU : unitary A) : A) - SV‖ + ‖((SV : unitary A) : A) - V₁ ⟨x, μ⟩‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ ≤ 2 * K + ((a + π * K) + 2 * K) :=
          add_le_add f₁ (add_le_add hS (by rw [norm_sub_rev]; exact f₂))
      _ = a + (π + 4) * K := by ring

end Field

end LatticeGauge
