/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianLocalHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# Local Hölder bounds for the covariant Laplace equation on every torus

The plaquette forms of `CovariantLaplacianLocalHolder` read a solution in the local Coulomb gauge
of a box of side of order `m`, which needs a torus of side at least of order `m`. On a smaller
torus the bounds still hold: pull the gauge field, the solution and its sources back along the
reduction `π : (ℤ/N)^ι → (ℤ/n)^ι` of a large cover, `n ∣ N`. A nearest-neighbour equation pulls
back exactly, the plaquettes and transports of `U ∘ π` are those of `U`, and the torus distance
does not increase under `π`. The local gauge lives on the cover only; no gauge, inverse or average
is asked to descend.

* `covariantLaplacian_comp_map_mulVec`: `(D'* D') (v ∘ φ) = (D* D v) ∘ φ` for an additive map `φ`
  sending the steps to the steps; `euclideanField_covariantDiffMatrix_comp_map_mulVec`: the same
  for `D` at a bond.
* `pathHolonomy_comp_map_apply_sub`: the transported differences of `F ∘ φ` along a word from `x`
  are those of `F` from `φ x`.
* `torusDist_torusReduce_le`: the reduction does not increase the torus distance;
  `torusDist_add_intCast_valMinAbs_sub`, `torusReduce_add_intCast_valMinAbs_sub`: the minimal lift
  `x₀' + ⌊x - x₀⌉` of a site `x` keeps its distance from a lift `x₀'` of `x₀`;
  `inCornerBox_torusReduce`: the plaquettes of a corner box reduce to plaquettes of the reduced box.
* `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift`,
  `norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift`: the value and gradient bounds of
  `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette` and
  `norm_covariantDiff_pathHolonomy_sub_le_of_plaquette` on every torus, from their premises at the
  radius `R + 1` and for every word of length at most `m` from a site within `R m` of `x₀`: on a
  small torus a word may wind around it, so the lift of its end is only known to lie within
  `(R + 1) m` of the lift of `x₀`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

section Transport

variable {ι X X' κ : Type*} [AddCommGroup X] [AddCommGroup X'] [Fintype κ] {e : ι → X}
  {e' : ι → X'}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **Transported differences of pulled-back fields**: for an additive map `φ` sending the steps
to the steps and a field `F` on the image lattice, the difference of `F ∘ φ` transported along a
word `w` from `x` by the pulled-back gauge field is the difference of `F` transported along `w`
from `φ x` (`pathHolonomy_comp_map`, `map_pathEnd`). -/
theorem pathHolonomy_comp_map_apply_sub (φ : X' →+ X) (hφ : ∀ μ, φ (e' μ) = e μ)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (F : X → 𝔼) (x : X') (w : List (ι × Bool)) :
    ((pathHolonomy e' (fun l ↦ U ⟨φ l.site, l.dir⟩) x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (F (φ (pathEnd e' x w))) - F (φ x) =
      ((pathHolonomy e U (φ x) w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (F (pathEnd e (φ x) w)) - F (φ x) := by
  rw [pathHolonomy_comp_map φ hφ U x w, map_pathEnd, show (φ ∘ e') = e from funext hφ]

end Transport

section Pullback

variable {ι X X' κ : Type*} [AddCommGroup X] [AddCommGroup X'] [Fintype X] [Fintype X']
  [DecidableEq X] [DecidableEq X'] [Fintype κ] [DecidableEq κ] {e : ι → X} {e' : ι → X'}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The covariant Laplacian of a pulled-back field** is the covariant Laplacian of the field,
read at the image, for an additive map `φ` sending the steps to the steps
(`covariantDiffMatrix_comp_map_mulVec`, `conjTranspose_covariantDiffMatrix_comp_map_mulVec`). -/
theorem covariantLaplacian_comp_map_mulVec [Fintype ι] (φ : X' →+ X)
    (hφ : ∀ μ, φ (e' μ) = e μ) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) :
    (((covariantDiffMatrix e' (fun _ _ ↦ True) (fun l ↦ U ⟨φ l.site, l.dir⟩))ᴴ *
        covariantDiffMatrix e' (fun _ _ ↦ True) (fun l ↦ U ⟨φ l.site, l.dir⟩)) *ᵥ
        fun s ↦ v (φ s.1, s.2)) =
      fun s ↦ (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) (φ s.1, s.2) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, covariantDiffMatrix_comp_map_mulVec φ hφ U v]
  exact conjTranspose_covariantDiffMatrix_comp_map_mulVec φ hφ U _

/-- **The covariant difference of a pulled-back field at a bond** is the covariant difference of
the field at the image bond, for an additive map `φ` sending the steps to the steps
(`covariantDiffMatrix_comp_map_mulVec`). -/
theorem euclideanField_covariantDiffMatrix_comp_map_mulVec (φ : X' →+ X)
    (hφ : ∀ μ, φ (e' μ) = e μ) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (z : X') (μ : ι) :
    euclideanField (covariantDiffMatrix e' (fun _ _ ↦ True) (fun l ↦ U ⟨φ l.site, l.dir⟩) *ᵥ
        fun s ↦ v (φ s.1, s.2)) (z, μ) =
      euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (φ z, μ) := by
  rw [covariantDiffMatrix_comp_map_mulVec φ hφ U v]
  exact euclideanField_comp (fun b : X' × ι ↦ (φ b.1, b.2))
    (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (z, μ)

end Pullback

section Torus

variable {ι : Type*} [Fintype ι]

/-- **The torus distance does not increase under the reduction** `(ℤ/n)^ι → (ℤ/m)^ι`, `m ∣ n`
(`ZMod.natAbs_valMinAbs_castHom_le` in each direction). -/
theorem torusDist_torusReduce_le {m n : ℕ} [NeZero m] (h : m ∣ n) (x y : ι → ZMod n) :
    torusDist (torusReduce ι h x) (torusReduce ι h y) ≤ torusDist x y := by
  unfold torusDist
  refine sum_le_sum fun ν _ ↦ ?_
  rw [torusReduce_apply, torusReduce_apply, ← map_sub]
  exact_mod_cast ZMod.natAbs_valMinAbs_castHom_le h (x ν - y ν)

/-- **The minimal lift keeps the distance**: for `n < N` and sites `x₀`, `x` of `(ℤ/n)^ι`, the site
`x₀' + ⌊x - x₀⌉` of `(ℤ/N)^ι` (`⌊·⌉` the minimal representative `ZMod.valMinAbs`, read in
`ZMod N`) is at the distance of `x` from `x₀` from any site `x₀'`. -/
theorem torusDist_add_intCast_valMinAbs_sub {n N : ℕ} [NeZero n] [NeZero N] (hnN : n < N)
    (x₀ x : ι → ZMod n) (x₀' : ι → ZMod N) :
    torusDist x₀' (x₀' + fun μ ↦ (((x μ - x₀ μ).valMinAbs : ℤ) : ZMod N)) = torusDist x₀ x := by
  unfold torusDist
  refine sum_congr rfl fun ν _ ↦ ?_
  have hk : 2 * (x ν - x₀ ν).valMinAbs.natAbs < N := by
    have := ZMod.natAbs_valMinAbs_le (x ν - x₀ ν)
    omega
  simp only [Pi.add_apply, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
  rw [ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hk, ← neg_sub (x ν) (x₀ ν),
    ZMod.natAbs_valMinAbs_neg]

omit [Fintype ι] in
/-- **The minimal lift reduces to the site**: if `x₀'` reduces to `x₀` under
`(ℤ/N)^ι → (ℤ/n)^ι`, `n ∣ N`, then `x₀' + ⌊x - x₀⌉` reduces to `x`. -/
theorem torusReduce_add_intCast_valMinAbs_sub {n N : ℕ} (h : n ∣ N) {x₀ : ι → ZMod n}
    {x₀' : ι → ZMod N} (hx₀ : torusReduce ι h x₀' = x₀) (x : ι → ZMod n) :
    torusReduce ι h (x₀' + fun μ ↦ (((x μ - x₀ μ).valMinAbs : ℤ) : ZMod N)) = x := by
  funext μ
  rw [map_add, Pi.add_apply, hx₀]
  simp only [torusReduce_apply, map_intCast, ZMod.coe_valMinAbs]
  abel

omit [Fintype ι] in
/-- **A plaquette of a corner box reduces to a plaquette of the reduced box**: under the
reduction `(ℤ/n)^ι → (ℤ/m)^ι`, `m ∣ n`, a plaquette of the box of side `ℓ` with corner `c` goes
to a plaquette of the box of side `ℓ` with the reduced corner (the same offsets). -/
theorem inCornerBox_torusReduce [LT ι] {m n : ℕ} (h : m ∣ n)
    {p : LatticePlaquette (ι → ZMod n) ι} {c : ι → ZMod n} {ℓ : ℕ} (hp : p.InCornerBox c ℓ) :
    LatticePlaquette.InCornerBox
      (⟨torusReduce ι h p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : LatticePlaquette (ι → ZMod m) ι)
      (torusReduce ι h c) ℓ := by
  obtain ⟨j, hj, h1, h2⟩ := hp
  refine ⟨j, ?_, h1, h2⟩
  change cornerBoxSite (torusReduce ι h c) j = torusReduce ι h p.site
  rw [← hj]
  funext μ
  simp only [cornerBoxSite, torusReduce_apply, map_add, map_natCast]

end Torus

section Lift

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The transported Hölder bound for the covariant Laplace equation from plaquettes, on every
torus**: the bound of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette` without
its lower bound on the side `n` of the torus. For an observation radius `R m` there are `ε₀ > 0`
and `C`, depending on `d`, `κ` and `R` only, such that on every torus `(ℤ/n)^ι`, if the plaquettes
of the corner box of side `2 (R' + 2) m + 2`, `R' = d (R + 3) + 4`, around `x₀` are within
`ε / m²` of `1` (`ε ≤ ε₀`), then for every `0 ≤ γ < 1`, every solution of `D* D u = D* J + f`
within `d (R + 3) m` of `x₀` with `‖u‖ ≤ Uv` and `‖J‖ ≤ H` within `d (R + 3) m + 1` and
`‖f‖ ≤ F` within `d (R + 3) m`, every site `x` within `R m` of `x₀` and every word `w` from `x` of
length at most `m`: `‖T_w u(x') - u(x)‖ ≤ m^{-γ} (A_U Uv + A_J m H + 6 m² F) |w|^γ`, with the
constants of that bound at the radius `R + 1`. Proof (the periodic cover): on `(ℤ/N)^ι`,
`N = n (K + 2)` with `K` its lower bound at `R + 1`, the pulled-back field `U ∘ π`, solution,
sources and plaquettes
(`plaquetteHolonomy_comp_map`, `inCornerBox_torusReduce`) satisfy its hypotheses around a lift
`x₀'` of `x₀` (`covariantLaplacian_comp_map_mulVec`,
`conjTranspose_covariantDiffMatrix_comp_map_mulVec`, `torusDist_torusReduce_le`); the minimal lift
`x'` of `x` is within `R m` of `x₀'` (`torusDist_add_intCast_valMinAbs_sub`) and the end of `w`
from `x'` within `(R + 1) m` (`torusDist_pathEnd_le`); the transported difference at `x'` is the
one at `x` (`pathHolonomy_comp_map_apply_sub`). No gauge on `(ℤ/n)^ι` is constructed: the local
gauge lives on the cover. The constants precede `γ`, `n`, `m`, `x₀`, the field `U` and the
solution. -/
theorem norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift [Nonempty ι]
    (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((Fintype.card ι * (R + 3) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (R + 3) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / m ^ 2) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
        (Uv H F : ℝ), 0 ≤ H →
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 3) : ℕ) * m →
        euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v) y =
        euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y +
          f y) →
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 3) : ℕ) * m + 1 →
        ‖euclideanField v y‖ ≤ Uv) →
      (∀ y ν, torusDist y x₀ ≤ (Fintype.card ι * (R + 3) : ℕ) * m + 1 →
        ‖euclideanField J (y, ν)‖ ≤ H) →
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 3) : ℕ) * m → ‖f y‖ ≤ F) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)), torusDist x₀ x ≤ R * m →
        (w.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            euclideanField v x‖ ≤
          (m : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ε) + 2 * 1) +
              6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ε ^ 2 + (C * ε) ^ 2) +
                2 * Fintype.card ι * 1 * (C * ε)) + C * ε) * Uv +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (C * ε + 1)) * m * H +
            6 * (m : ℝ) ^ 2 * F) * (w.length : ℝ) ^ γ := by
  obtain ⟨ε₀, hε₀, C, hC, H₀⟩ :=
    norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette (κ := κ) (ι := ι) (R + 1)
  rw [show R + 1 + 2 = R + 3 from rfl] at H₀
  refine ⟨ε₀, hε₀, C, hC, fun γ hγ0 hγ1 n _ m hm x₀ U ε hε0 hε hU v J f Uv H F hH heq hu hJ hf
    x w hx hwl ↦ ?_⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨N, hnN, hKN, hdvd⟩ : ∃ N : ℕ, n < N ∧
      2 * ((Fintype.card ι * (R + 3) + 4 + 2) * m) + 4 ≤ N ∧ n ∣ N := by
    generalize 2 * ((Fintype.card ι * (R + 3) + 4 + 2) * m) + 4 = K
    exact ⟨n * (K + 2), by nlinarith, by nlinarith, dvd_mul_right n _⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨x₀', hx₀'⟩ := exists_torusReduce_eq hdvd x₀
  obtain ⟨x', hx', hdx⟩ : ∃ x' : ι → ZMod N, torusReduce ι hdvd x' = x ∧
      torusDist x₀' x' = torusDist x₀ x :=
    ⟨_, torusReduce_add_intCast_valMinAbs_sub hdvd hx₀' x,
      torusDist_add_intCast_valMinAbs_sub hnN x₀ x x₀'⟩
  subst hx'
  subst hx₀'
  have hd : ∀ y : ι → ZMod N,
      torusDist (torusReduce ι hdvd y) (torusReduce ι hdvd x₀') ≤ torusDist y x₀' :=
    fun y ↦ torusDist_torusReduce_le hdvd y x₀'
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [← pathHolonomy_comp_map_apply_sub (e := (Pi.single · 1 : ι → ι → ZMod n))
    (e' := (Pi.single · 1 : ι → ι → ZMod N)) (torusReduce ι hdvd)
    (fun μ ↦ torusReduce_single hdvd μ) U (euclideanField v) x' w]
  refine H₀ γ hγ0 hγ1 N m hm hKN x₀' (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) ε hε0 hε
    ?_ (fun s ↦ v (torusReduce ι hdvd s.1, s.2))
    (fun r ↦ J ((torusReduce ι hdvd r.1.1, r.1.2), r.2)) (fun y ↦ f (torusReduce ι hdvd y))
    Uv H F hH ?_ ?_ ?_ ?_ x' w ?_ ?_ hwl
  · intro p hp
    rw [plaquetteHolonomy_comp_map (torusReduce ι hdvd) (fun μ ↦ torusReduce_single hdvd μ) U p]
    refine hU _ ?_
    have hc := inCornerBox_torusReduce hdvd hp
    have e : torusReduce ι hdvd
        (fun ν ↦ x₀' ν - (((Fintype.card ι * (R + 3) + 4 + 2) * m : ℕ) : ZMod N)) =
        fun ν ↦ torusReduce ι hdvd x₀' ν -
          (((Fintype.card ι * (R + 3) + 4 + 2) * m : ℕ) : ZMod n) := by
      funext ν
      rw [torusReduce_apply, map_sub, map_natCast, ← torusReduce_apply]
    rwa [e] at hc
  · intro y hy
    rw [covariantLaplacian_comp_map_mulVec (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U v,
      conjTranspose_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U J, euclideanField_comp (torusReduce ι hdvd) _ y,
      euclideanField_comp (torusReduce ι hdvd) _ y]
    exact heq _ ((hd y).trans hy)
  · intro y hy
    change ‖euclideanField v (torusReduce ι hdvd y)‖ ≤ Uv
    exact hu (torusReduce ι hdvd y) ((hd y).trans hy)
  · intro y ν hy
    change ‖euclideanField J (torusReduce ι hdvd y, ν)‖ ≤ H
    exact hJ (torusReduce ι hdvd y) ν ((hd y).trans hy)
  · exact fun y hy ↦ hf (torusReduce ι hdvd y) ((hd y).trans hy)
  · rw [hdx, Nat.cast_add, Nat.cast_one]
    linarith [hx, show ((R : ℝ) + 1) * m = R * m + m by ring]
  · have h1 := torusDist_triangle x₀' x' (pathEnd (Pi.single · 1 : ι → ι → ZMod N) x' w)
    have h2 := torusDist_pathEnd_le x' w
    rw [torusDist_comm] at h2
    rw [hdx] at h1
    rw [Nat.cast_add, Nat.cast_one]
    linarith [hx, hwl, show ((R : ℝ) + 1) * m = R * m + m by ring]

/-- **The transported Hölder bound for the covariant gradient from plaquettes, on every torus**:
the bound of `norm_covariantDiff_pathHolonomy_sub_le_of_plaquette` without its lower bound on the
side `n` of the torus. For an observation radius `R m` there are `ε₀ > 0` and `C`, depending on
`d`, `κ` and `R` only, such that on every torus `(ℤ/n)^ι`, if the plaquettes of the corner box of
side `2 (R' + 2) m + 2`, `R' = d (R + 3) + 4`, around `x₀` are within `ε / m²` of `1`
(`ε ≤ ε₀`), then for every `0 ≤ γ < 1`, every field `u` with `‖u‖ ≤ Uv` and `‖D u‖ ≤ V` within
`d (R + 3) m + 1` of `x₀` and `‖D* D u‖ ≤ W` within `d (R + 3) m`, every direction `μ`, every site
`x` within `R m` of `x₀` and every word `w` from `x` of length at most `m`, the transported
difference of `D_μ u` obeys the bound of that theorem with its constants at the radius `R + 1`.
Proof: the periodic cover of
`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift`, with the covariant
differences of the pulled-back field read at the image
(`euclideanField_covariantDiffMatrix_comp_map_mulVec`). The constants precede `γ`, `n`, `m`, `x₀`,
the field `U` and `u`. -/
theorem norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((Fintype.card ι * (R + 3) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (R + 3) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / m ^ 2) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (Uv V W : ℝ),
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 3) : ℕ) * m + 1 →
        ‖euclideanField v y‖ ≤ Uv) →
      (∀ y ν, torusDist y x₀ ≤ (Fintype.card ι * (R + 3) : ℕ) * m + 1 →
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (y, ν)‖ ≤
          V) →
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 3) : ℕ) * m →
        ‖euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v) y‖ ≤ W) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)), torusDist x₀ x ≤ R * m →
        (w.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
            euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
              (x, μ)‖ ≤
          (m : ℝ) ^ (1 - γ) * (w.length : ℝ) ^ γ *
            (32 / (1 - γ) * (W + 2 * Fintype.card ι * (1 + C * ε) * V / m +
                (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ε) +
                  Fintype.card ι * (C * ε ^ 2) + 3 * Fintype.card ι * (C * ε) ^ 2) * Uv /
                    (m : ℝ) ^ 2) +
              2 * (C * ε) * V / m +
              ((C * ε) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
                  6 * (1 + 2 * Fintype.card ι)) * (C * ε) +
                (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
                  (ε + 12 * (C * ε) ^ 2))) * Uv / (m : ℝ) ^ 2) := by
  obtain ⟨ε₀, hε₀, C, hC, H₀⟩ :=
    norm_covariantDiff_pathHolonomy_sub_le_of_plaquette (κ := κ) (ι := ι) (R + 1)
  rw [show R + 1 + 2 = R + 3 from rfl] at H₀
  refine ⟨ε₀, hε₀, C, hC, fun γ hγ0 hγ1 n _ m hm x₀ U ε hε0 hε hU v Uv V W hu hDu hW μ x w hx
    hwl ↦ ?_⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨N, hnN, hKN, hdvd⟩ : ∃ N : ℕ, n < N ∧
      2 * ((Fintype.card ι * (R + 3) + 4 + 2) * m) + 4 ≤ N ∧ n ∣ N := by
    generalize 2 * ((Fintype.card ι * (R + 3) + 4 + 2) * m) + 4 = K
    exact ⟨n * (K + 2), by nlinarith, by nlinarith, dvd_mul_right n _⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨x₀', hx₀'⟩ := exists_torusReduce_eq hdvd x₀
  obtain ⟨x', hx', hdx⟩ : ∃ x' : ι → ZMod N, torusReduce ι hdvd x' = x ∧
      torusDist x₀' x' = torusDist x₀ x :=
    ⟨_, torusReduce_add_intCast_valMinAbs_sub hdvd hx₀' x,
      torusDist_add_intCast_valMinAbs_sub hnN x₀ x x₀'⟩
  subst hx'
  subst hx₀'
  have hd : ∀ y : ι → ZMod N,
      torusDist (torusReduce ι hdvd y) (torusReduce ι hdvd x₀') ≤ torusDist y x₀' :=
    fun y ↦ torusDist_torusReduce_le hdvd y x₀'
  have key : ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod N)
        (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) x' w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True)
          (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) *ᵥ
            fun s ↦ v (torusReduce ι hdvd s.1, s.2))
          (pathEnd (Pi.single · 1 : ι → ι → ZMod N) x' w, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True)
          (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) *ᵥ
            fun s ↦ v (torusReduce ι hdvd s.1, s.2)) (x', μ)‖ =
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U (torusReduce ι hdvd x') w :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
          (pathEnd (Pi.single · 1 : ι → ι → ZMod n) (torusReduce ι hdvd x') w, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
          (torusReduce ι hdvd x', μ)‖ := by
    rw [euclideanField_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
        (fun μ ↦ torusReduce_single hdvd μ) U v _ μ,
      euclideanField_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
        (fun μ ↦ torusReduce_single hdvd μ) U v x' μ]
    exact congrArg norm (pathHolonomy_comp_map_apply_sub (e := (Pi.single · 1 : ι → ι → ZMod n))
      (e' := (Pi.single · 1 : ι → ι → ZMod N)) (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U
      (fun y ↦ euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
        (y, μ)) x' w)
  rw [← key]
  refine H₀ γ hγ0 hγ1 N m hm hKN x₀' (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) ε hε0 hε
    ?_ (fun s ↦ v (torusReduce ι hdvd s.1, s.2)) Uv V W ?_ ?_ ?_ μ x' w ?_ ?_ hwl
  · intro p hp
    rw [plaquetteHolonomy_comp_map (torusReduce ι hdvd) (fun μ ↦ torusReduce_single hdvd μ) U p]
    refine hU _ ?_
    have hc := inCornerBox_torusReduce hdvd hp
    have e : torusReduce ι hdvd
        (fun ν ↦ x₀' ν - (((Fintype.card ι * (R + 3) + 4 + 2) * m : ℕ) : ZMod N)) =
        fun ν ↦ torusReduce ι hdvd x₀' ν -
          (((Fintype.card ι * (R + 3) + 4 + 2) * m : ℕ) : ZMod n) := by
      funext ν
      rw [torusReduce_apply, map_sub, map_natCast, ← torusReduce_apply]
    rwa [e] at hc
  · intro y hy
    change ‖euclideanField v (torusReduce ι hdvd y)‖ ≤ Uv
    exact hu (torusReduce ι hdvd y) ((hd y).trans hy)
  · intro y ν hy
    rw [euclideanField_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U v y ν]
    exact hDu _ ν ((hd y).trans hy)
  · intro y hy
    rw [covariantLaplacian_comp_map_mulVec (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U v, euclideanField_comp (torusReduce ι hdvd) _ y]
    exact hW _ ((hd y).trans hy)
  · rw [hdx, Nat.cast_add, Nat.cast_one]
    linarith [hx, show ((R : ℝ) + 1) * m = R * m + m by ring]
  · have h1 := torusDist_triangle x₀' x' (pathEnd (Pi.single · 1 : ι → ι → ZMod N) x' w)
    have h2 := torusDist_pathEnd_le x' w
    rw [torusDist_comm] at h2
    rw [hdx] at h1
    rw [Nat.cast_add, Nat.cast_one]
    linarith [hx, hwl, show ((R : ℝ) + 1) * m = R * m + m by ring]

/-- **The hypotheses of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift`
hold jointly at the shear fields, on every torus**: for `U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` for
`μ ≠ ν₂`, with consecutive values of `V` within `ε / m²` of each other, the plaquette premise holds
(`norm_plaquetteHolonomy_sub_one_le_of_shear`); for any field `u` with `‖u‖ ≤ Uv`, the source
`J = D u` with `‖J‖ ≤ H` and `f = 0` the equation `D* D u = D* J` holds everywhere, so the bound
holds with `F = 0`. No lower bound on the side `n` is among the premises.
Exercises: (i) premise satisfiability only; since `J = D u`, the conclusion also follows from
covariant telescoping `|w| sup ‖D u‖ ≤ |w| H`. -/
example [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      ∀ (x₀ : ι → ZMod n) (ν₁ ν₂ : ι), ν₁ ≠ ν₂ → ∀ (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ → (∀ t, ‖(V (t + 1) : 𝔼 →L[ℂ] 𝔼) - V t‖ ≤ ε / m ^ 2) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (Uv H : ℝ), (∀ y, ‖euclideanField v y‖ ≤ Uv) → 0 ≤ H →
      (∀ q, ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) q‖ ≤
        H) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)), torusDist x₀ x ≤ R * m →
        (w.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            euclideanField v x‖ ≤
          (m : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ε) + 2 * 1) +
              6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ε ^ 2 + (C * ε) ^ 2) +
                2 * Fintype.card ι * 1 * (C * ε)) + C * ε) * Uv +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (C * ε + 1)) * m * H +
            6 * (m : ℝ) ^ 2 * 0) * (w.length : ℝ) ^ γ := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ :=
    norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun γ hγ0 hγ1 n _ m hm x₀ ν₁ ν₂ hν V ε hε0 hε hV U hU v Uv H hu hH
    hJ x w hx hwl ↦ ?_⟩
  exact h γ hγ0 hγ1 n m hm x₀ U ε hε0 hε
    (fun p _ ↦ LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_shear hν V hV U hU p) v
    (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (fun _ ↦ 0) Uv H 0 hH
    (fun y _ ↦ by rw [← Matrix.mulVec_mulVec, add_zero]) (fun y _ ↦ hu y)
    (fun y ν _ ↦ hJ (y, ν)) (fun _ _ ↦ norm_zero.le) x w hx hwl

/-- **The hypotheses of `norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift` hold jointly at
the shear fields, on every torus**: for `U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` for `μ ≠ ν₂`, with
consecutive values of `V` within `ε / m²` of each other, the plaquette premise holds
(`norm_plaquetteHolonomy_sub_one_le_of_shear`), and for any field `u` the bounds on `u`, `D u`,
`D* D u` hold with their suprema over the torus. No lower bound on the side `n` is among the
premises. Exercises: (i) premise satisfiability only; no field `u` is exhibited for which the
conclusion beats the bound `2 sup ‖D u‖` of the left side. -/
example [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      ∀ (x₀ : ι → ZMod n) (ν₁ ν₂ : ι), ν₁ ≠ ν₂ → ∀ (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ → (∀ t, ‖(V (t + 1) : 𝔼 →L[ℂ] 𝔼) - V t‖ ≤ ε / m ^ 2) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        torusDist x₀ x ≤ R * m → (w.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
            euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
              (x, μ)‖ ≤
          (m : ℝ) ^ (1 - γ) * (w.length : ℝ) ^ γ *
            (32 / (1 - γ) * (‖euclideanField (((covariantDiffMatrix (Pi.single · 1)
                  (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ
                    v)‖ + 2 * Fintype.card ι * (1 + C * ε) * ‖euclideanField
                  (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)‖ / m +
                (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ε) +
                  Fintype.card ι * (C * ε ^ 2) + 3 * Fintype.card ι * (C * ε) ^ 2) *
                    ‖euclideanField v‖ / (m : ℝ) ^ 2) +
              2 * (C * ε) * ‖euclideanField
                (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)‖ / m +
              ((C * ε) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
                  6 * (1 + 2 * Fintype.card ι)) * (C * ε) +
                (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
                  (ε + 12 * (C * ε) ^ 2))) * ‖euclideanField v‖ / (m : ℝ) ^ 2) := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ :=
    norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun γ hγ0 hγ1 n _ m hm x₀ ν₁ ν₂ hν V ε hε0 hε hV U hU v μ x w hx
    hwl ↦ ?_⟩
  exact h γ hγ0 hγ1 n m hm x₀ U ε hε0 hε
    (fun p _ ↦ LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_shear hν V hV U hU p) v _ _ _
    (fun y _ ↦ norm_le_pi_norm (euclideanField v) y)
    (fun y ν _ ↦ norm_le_pi_norm (euclideanField
      (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)) (y, ν))
    (fun y _ ↦ norm_le_pi_norm (euclideanField (((covariantDiffMatrix (Pi.single · 1)
      (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v)) y)
    μ x w hx hwl

end Lift

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_comp_map_apply_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_comp_map_apply_sub

/-- info:
'LatticeGauge.Multiscale.covariantLaplacian_comp_map_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.covariantLaplacian_comp_map_mulVec

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantDiffMatrix_comp_map_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_covariantDiffMatrix_comp_map_mulVec

/-- info:
'LatticeGauge.Multiscale.torusDist_torusReduce_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusDist_torusReduce_le

/-- info:
'LatticeGauge.Multiscale.torusDist_add_intCast_valMinAbs_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusDist_add_intCast_valMinAbs_sub

/-- info:
'LatticeGauge.Multiscale.torusReduce_add_intCast_valMinAbs_sub'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusReduce_add_intCast_valMinAbs_sub

/-- info:
'LatticeGauge.Multiscale.inCornerBox_torusReduce'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.inCornerBox_torusReduce

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift

/-- info:
'LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift
