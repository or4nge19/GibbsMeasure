/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChart
public import GibbsMeasure.Model.LatticeGauge.BackgroundField

/-!
# The straightened averages and the ordered scalar transport

`YM3/YM3_main.tex` @5d883a6 (YM3), `sec:flat-complex-averaging` (L18714–18797), in the centred
scheme: the plain average `𝓜` is the complex branch `complexBlockAverage` (I-3-53; YM3 L5356:
"`𝓜_𝗆^n U = 𝓜^n U`") and `W(y, x) = W_𝗆(y, x)` is the averaged contour variable
`complexContourMean` from the centre of the block `y` to `x` (L5270–5276). For a complex field `W`
of the fine torus `(ℤ/LN)^ι` and a `𝔤ᶜ`-valued fine form `a`, `W̃ = e^{ia} W` (`expField`):

* `straighteningAngle W a y m`: `ζ(W, a)(y, x) = i⁻¹ log (W̃(y, x) W(y, x)⁻¹)`, `x` the site of the
  block of `y` at the offset `m` (eq:straightening-maps, first line);
* `straighteningVertex W a y`: `𝗏(W, a)(y) = exp (i L^{-d} ∑_{x ∈ B(y)} ζ(W, a)(y, x))` (second
  line; YM3's `L^{-3}` at `d = 3`);
* `straighteningStep W a c`: `𝒬¹(W, a)(c) = i⁻¹ log [𝗏(c₋)⁻¹ 𝓜(W̃)(c) 𝗏(c₊) 𝓜(W)(c)⁻¹]` (third
  line), read through the traceless part (`toTraceless`, the identity on the source domain where
  the logarithm is `𝔤ᶜ`-valued);
* `straighteningStepDefined W a c`: the source's "whenever the contour variables, averages and
  series logarithms exist": `W` and `W̃` in the domain `𝒪'_c` of `𝓜`, and the arguments of the
  series logarithms within distance `1` of `1`;
* `straightenedIterate m k U a`: the straightened iterates (eq:flat-straightened-recursion,
  L18780–18784) from level `m + k` to level `m`, `a_{n+1} = 𝒬¹(W_n, a_n)`, `W_n = 𝓜^n U`, finest
  step first (the recursion of `complexLevelAverage`); `straightenedIterateDefined`: every step
  is taken on its domain at every determining link (`determiningLinks`);
* `scalarTransport m k U x`: `T_𝐔(y, x) = W_{k-1}(y, x_{k-1}) ⋯ W_0(x₁, x)`
  (eq:flat-complex-scalar-transport, L18835–18838), `x_j` the level-`j` site with `x ∈ B^j(x_j)`.

The inverse of a matrix is the native `Ring.inverse` (a true inverse on the domain), the logarithm
the series `NormedSpace.seriesLog`. Witnesses: at the flat field and `a = 0` every quantity is
trivial (`straighteningAngle_one_zero`, `straighteningVertex_one_zero`,
`straighteningStep_one_zero`, `straightenedIterate_one_zero`, `scalarTransport_one`).

NOT here (owed, lgt Divergences YM3-BG-OPERATORS): the factorization
eq:straightening-factorization, Proposition prop:flat-complex-averaging (definedness, holomorphy,
the kernel bounds and `d_A 𝒬_k(𝐔; 0) = Q_k(𝐔)`).
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Step

variable (L N : ℕ)

/-- **The straightening angle** `ζ(W, a)(y, x) = i⁻¹ log (W̃(y, x) W(y, x)⁻¹)`
(eq:straightening-maps, YM3 L18741–18742), `W̃ = e^{ia} W`, `x = c(y) + m` the site of the block of
the coarse site `y` at the offset `m` from its centre `c(y)`, `W(y, x)` the averaged contour
variable (`complexContourMean`, YM3's `W_𝗆(y, x)`, L5270–5276), `log` the series. -/
noncomputable def straighteningAngle (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N) (m : ι → ℤ) : Matrix n n ℂ :=
  (-Complex.I) • seriesLog ℂ
    (complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
        (torusBlockCenter L N y) m *
      Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m))

/-- **The straightening vertex** `𝗏(W, a)(y) = exp (i L^{-d} ∑_{x ∈ B(y)} ζ(W, a)(y, x))`
(eq:straightening-maps, YM3 L18743–18745; `L^{-3}` at `d = 3`), a unit. -/
noncomputable def straighteningVertex (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N) : (Matrix n n ℂ)ˣ :=
  expUnit (Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W a y m))

/-- **The one-step straightened average** `𝒬¹(W, a)(c) = i⁻¹ log [𝗏(W, a)(c₋)⁻¹ 𝓜(W̃)(c)
𝗏(W, a)(c₊) 𝓜(W)(c)⁻¹]` (eq:straightening-maps, YM3 L18746–18749), `𝓜` the complex branch
`complexBlockAverage` (the centred scheme), read through the traceless part. -/
noncomputable def straighteningStep (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (L * N))) : Form ι n (ι → ZMod N) := fun c ↦
  toTraceless n ((-Complex.I) • seriesLog ℂ
    (((straighteningVertex L N W a c.site)⁻¹ *
      complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) c *
        straighteningVertex L N W a (c.site + Pi.single c.dir 1) *
          (complexBlockAverage L N W c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))

/-- **The domain of the one-step straightened average** at the coarse link `c` (YM3 L18737–18739:
"Whenever the contour variables, averages and series logarithms exist"): `W` and `W̃ = e^{ia} W`
lie in the domain `𝒪'_c` of the complex branch (which contains the contour variables of both end
points), and the arguments of the series logarithms of `ζ` at both end points and of `𝒬¹` are
within distance `1` of `1`. -/
def straighteningStepDefined (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (L * N))) (c : LatticeLink (ι → ZMod N) ι) : Prop :=
  W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c ∧
    expField (fun l ↦ (a l : Matrix n n ℂ)) * W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c ∧
    (∀ y ∈ ({c.site, c.site + Pi.single c.dir 1} : Set (ι → ZMod N)),
      ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        ‖complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
            (torusBlockCenter L N y) m *
          Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m) - 1‖ <
            1) ∧
    ‖(((straighteningVertex L N W a c.site)⁻¹ *
      complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) c *
        straighteningVertex L N W a (c.site + Pi.single c.dir 1) *
          (complexBlockAverage L N W c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1

theorem straighteningAngle_one_zero (y : ι → ZMod N) (m : ι → ℤ) :
    straighteningAngle L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) 0 y m = 0 := by
  have h1 : expField (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ (0 : Matrix n n ℂ)) = 1 :=
    expField_zero
  simp [straighteningAngle, h1, complexContourMean_one]

theorem straighteningVertex_one_zero (y : ι → ZMod N) :
    straighteningVertex L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) 0 y = 1 := by
  ext1
  simp [straighteningVertex, straighteningAngle_one_zero]

theorem straighteningStep_one_zero :
    straighteningStep L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) 0 = 0 := by
  have h1 : expField (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ (0 : Matrix n n ℂ)) = 1 :=
    expField_zero
  funext c
  simp [straighteningStep, straighteningVertex_one_zero, h1, complexBlockAverage_one,
    seriesLog_one]

/-- **Witness of the domain of the one-step straightened average**: the flat field and `a = 0`. -/
theorem straighteningStepDefined_one_zero (c : LatticeLink (ι → ZMod N) ι) :
    straighteningStepDefined L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) 0 c := by
  have h1 : expField (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ (0 : Matrix n n ℂ)) = 1 :=
    expField_zero
  refine ⟨one_mem_complexBlockAverageDomain c, ?_, fun y _ m _ ↦ ?_, ?_⟩
  · simpa [h1] using one_mem_complexBlockAverageDomain (A := Matrix n n ℂ) (L := L) c
  · simp [h1, complexContourMean_one]
  · simp [straighteningVertex_one_zero, h1, complexBlockAverage_one]

end Step

section Tower

variable (L N : ℕ)

/-- **The straightened iterates** (eq:flat-straightened-recursion, YM3 L18780–18784) from level
`m + k` to level `m`: `a_{n+1} = 𝒬¹(W_n, a_n)`, `W_n = 𝓜^n 𝐔`, the finest step first (the
recursion of `complexLevelAverage`); YM3's `𝒬_k(𝐔; A) = a_k` with `a_0 = η A`. -/
noncomputable def straightenedIterate (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) →
      Form ι n (ι → ZMod (towerSize L N (m + k))) → Form ι n (ι → ZMod (towerSize L N m))
  | 0 => fun _ a ↦ a
  | k + 1 => fun U a ↦ straightenedIterate m k (complexBlockAverage L (towerSize L N (m + k)) U)
      (straighteningStep L (towerSize L N (m + k)) U a)

/-- **The domain of the straightened iterates** at the link `c` of level `m` (YM3 L18784:
"definedness is part of the proposition below"; L18737–18739): `True` for `k = 0`; for `k + 1`,
the one-step straightened average is taken on its domain at every determining link of `𝖣_k(c)` of
level `m + k`, and the next iterate is on its domain. -/
def straightenedIterateDefined (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) →
      Form ι n (ι → ZMod (towerSize L N (m + k))) →
        LatticeLink (ι → ZMod (towerSize L N m)) ι → Prop
  | 0 => fun _ _ _ ↦ True
  | k + 1 => fun U a c ↦
      (∀ l ∈ determiningLinks L N m k c,
        straighteningStepDefined L (towerSize L N (m + k)) U a l) ∧
      straightenedIterateDefined m k (complexBlockAverage L (towerSize L N (m + k)) U)
        (straighteningStep L (towerSize L N (m + k)) U a) c

variable {L N} in
/-- The straightened iterate does not depend on the expression used for its height. -/
theorem straightenedIterate_congr_height {m k k' : ℕ} (hk : k = k')
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {U' : LatticeLink (ι → ZMod (towerSize L N (m + k'))) ι → (Matrix n n ℂ)ˣ}
    {a : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    {a' : Form ι n (ι → ZMod (towerSize L N (m + k')))}
    (hU : HEq U U') (ha : HEq a a') :
    straightenedIterate L N m k U a = straightenedIterate L N m k' U' a' := by
  subst hk
  rw [eq_of_heq hU, eq_of_heq ha]

section SuccLeft

omit [Fintype n] [DecidableEq n] in
theorem heq_complexBlockAverage {A : Type*} [CStarAlgebra A] {a a' : ℕ} (h : a = a')
    {U : LatticeLink (ι → ZMod (L * towerSize L N a)) ι → Aˣ}
    {U' : LatticeLink (ι → ZMod (L * towerSize L N a')) ι → Aˣ} (hU : HEq U U') :
    HEq (complexBlockAverage L (towerSize L N a) U)
      (complexBlockAverage L (towerSize L N a') U') := by
  subst h
  rw [eq_of_heq hU]

theorem heq_straighteningStep {a a' : ℕ} (h : a = a')
    {U : LatticeLink (ι → ZMod (L * towerSize L N a)) ι → (Matrix n n ℂ)ˣ}
    {U' : LatticeLink (ι → ZMod (L * towerSize L N a')) ι → (Matrix n n ℂ)ˣ}
    {x : Form ι n (ι → ZMod (L * towerSize L N a))}
    {x' : Form ι n (ι → ZMod (L * towerSize L N a'))} (hU : HEq U U') (hx : HEq x x') :
    HEq (straighteningStep L (towerSize L N a) U x)
      (straighteningStep L (towerSize L N a') U' x') := by
  subst h
  rw [eq_of_heq hU, eq_of_heq hx]

omit [Fintype n] [DecidableEq n] in
/-- **The complex iterate with its coarsest step outermost**: `𝓜^{k+1} = 𝓜 ∘ 𝓜^k`, the last step
from level `m + 1` to level `m` (the field of level `m + (k + 1)` read at level `m + 1 + k`). -/
theorem complexLevelAverage_succ_left {A : Type*} [CStarAlgebra A] (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → Aˣ)
    (U' : LatticeLink (ι → ZMod (towerSize L N (m + 1 + k))) ι → Aˣ), HEq U U' →
    complexLevelAverage L N m (k + 1) U =
      complexBlockAverage L (towerSize L N m) (complexLevelAverage L N (m + 1) k U')
  | 0, U, U', hU => by
    obtain rfl : U = U' := eq_of_heq hU
    rfl
  | k + 1, U, U', hU =>
    complexLevelAverage_succ_left m k _ _ (heq_complexBlockAverage L N (by omega) hU)

/-- **The straightened iterates with their coarsest step outermost**:
`a_{k+1} = 𝒬¹(W_k, a_k)`, `W_k = 𝓜^k U` (eq:flat-straightened-recursion, YM3 L18780–18784). -/
theorem straightenedIterate_succ_left (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    (U' : LatticeLink (ι → ZMod (towerSize L N (m + 1 + k))) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))))
    (a' : Form ι n (ι → ZMod (towerSize L N (m + 1 + k)))), HEq U U' → HEq a a' →
    straightenedIterate L N m (k + 1) U a =
      straighteningStep L (towerSize L N m) (complexLevelAverage L N (m + 1) k U')
        (straightenedIterate L N (m + 1) k U' a')
  | 0, U, U', a, a', hU, ha => by
    obtain rfl : U = U' := eq_of_heq hU
    obtain rfl : a = a' := eq_of_heq ha
    rfl
  | k + 1, U, U', a, a', hU, ha =>
    straightenedIterate_succ_left m k _ _ _ _ (heq_complexBlockAverage L N (by omega) hU)
      (heq_straighteningStep L N (by omega) hU ha)

end SuccLeft

/-- **The ordered scalar transport** `T_𝐔(y, x) = W_{k-1}(y, x_{k-1}) ⋯ W_0(x₁, x)`
(eq:flat-complex-scalar-transport, YM3 L18835–18838) of the site `x` of level `m + k` to the
centre `y` of its block of level `m`: `x_j` is the level-`(m + k - j)` site whose block contains
`x`, and `W_j(x_{j+1}, x_j)` the averaged contour variable of `W_j = 𝓜^j 𝐔` from the centre of
the block `x_{j+1}` to `x_j`. Its source values are read where the complex iterates are defined
(`complexLevelAverageDefined`). -/
noncomputable def scalarTransport (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) →
      (ι → ZMod (towerSize L N (m + k))) → Matrix n n ℂ
  | 0 => fun _ _ ↦ 1
  | k + 1 => fun U x ↦
      scalarTransport m k (complexBlockAverage L (towerSize L N (m + k)) U)
          (torusBlockIndex L (towerSize L N (m + k)) x) *
        complexContourMean (Pi.single · 1) U
          (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
          (torusBlockOffset L (towerSize L N (m + k)) x)

theorem complexBlockAverage_one_eq (N' : ℕ) :
    complexBlockAverage L N' (1 : LatticeLink (ι → ZMod (L * N')) ι → (Matrix n n ℂ)ˣ) = 1 :=
  funext fun c ↦ complexBlockAverage_one c

/-- **Witness: the straightened iterates of `a = 0` at the flat field vanish.** -/
theorem straightenedIterate_one_zero (m : ℕ) : ∀ k : ℕ,
    straightenedIterate (n := n) L N m k
      (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) 0 = 0
  | 0 => rfl
  | k + 1 => by
    change straightenedIterate L N m k
      (complexBlockAverage L (towerSize L N (m + k))
        (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι →
          (Matrix n n ℂ)ˣ))
      (straighteningStep L (towerSize L N (m + k))
        (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι →
          (Matrix n n ℂ)ˣ) 0) = 0
    rw [complexBlockAverage_one_eq, straighteningStep_one_zero]
    exact straightenedIterate_one_zero m k

/-- **Witness of the domain of the straightened iterates**: the flat field and `a = 0`. -/
theorem straightenedIterateDefined_one_zero (m : ℕ) : ∀ (k : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
    straightenedIterateDefined (n := n) L N m k
      (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) 0 c
  | 0, _ => trivial
  | k + 1, c => by
    change (∀ l ∈ determiningLinks L N m k c,
        straighteningStepDefined L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι →
            (Matrix n n ℂ)ˣ) 0 l) ∧
      straightenedIterateDefined L N m k
        (complexBlockAverage L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι →
            (Matrix n n ℂ)ˣ))
        (straighteningStep L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι →
            (Matrix n n ℂ)ˣ) 0) c
    rw [complexBlockAverage_one_eq, straighteningStep_one_zero]
    exact ⟨fun l _ ↦ straighteningStepDefined_one_zero L _ l,
      straightenedIterateDefined_one_zero m k c⟩

/-- **Witness: the scalar transport of the flat field is `1`.** -/
theorem scalarTransport_one (m : ℕ) : ∀ (k : ℕ) (x : ι → ZMod (towerSize L N (m + k))),
    scalarTransport (n := n) L N m k
      (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) x = 1
  | 0, _ => rfl
  | k + 1, x => by
    change scalarTransport L N m k
        (complexBlockAverage L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι →
            (Matrix n n ℂ)ˣ))
        (torusBlockIndex L (towerSize L N (m + k)) x) *
      complexContourMean (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
        (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
        (torusBlockOffset L (towerSize L N (m + k)) x) = 1
    rw [complexBlockAverage_one_eq, complexContourMean_one, scalarTransport_one m k, one_mul]

end Tower

end LatticeGauge.LargeField
