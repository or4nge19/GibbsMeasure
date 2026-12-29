/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.CornerBox

/-!
# Word homotopies of lattice paths across oriented plaquettes

**Word homotopies** (`LatticeGauge.WordHomotopy`, Codex rs66 §10, rs67 §10.3). A word homotopy
from the step word `w` to `w'` is a finite sequence of elementary moves: the exchange of two
consecutive steps in distinct directions (`swap`), and the deletion or insertion of a backtrack
`s, s⁻¹` (`cancel`, `expand`). Like `SimpleGraph.Walk` it is data indexed by its ends. Its area
(`WordHomotopy.area`) is the number of exchanges; from a base site `x` its faces
(`WordHomotopy.faces`) are the plaquettes crossed by the exchanges (`swapPlaquette`) with their
orientations (`swapOrientation`), one per exchange (`WordHomotopy.length_faces`).

**One square at a time** (`exists_pathHolonomy_pair_mul_inv_eq`). Exchanging two steps `s, t` in
distinct directions at `x` multiplies the transport by a conjugate of the holonomy of the one
plaquette they span, or of its inverse, according to the orientation. For unitaries of a
C⋆-algebra the transport changes by exactly the distance of that plaquette holonomy to `1`
(`norm_pathHolonomy_pair_sub_eq`; sharper than `norm_pathHolonomy_pair_sub_le_of_near`, which
reads the plaquettes at four corners). Hence (`norm_pathHolonomy_sub_le_of_wordHomotopy`): if the
faces of a word homotopy from `x` have holonomies within `δ` of `1`, the transports along its two
ends differ by at most `area · δ`.

**Supported contractions** (Codex rs73 §3). The faces of a step moved left through a word lie on
the band between the word and its translate (`corners_mem_of_mem_faces_commuteLeft`); sweeping a
word through `ρ` layers (`exists_wordHomotopy_replicate_append`) and capping it there gives the
banded rectangle (`exists_wordHomotopy_rectangle_replicate`, area `ρ (2A + 2B) + A B`). The loop
of a link along a block of two contours `Q t^n B`, `Q t^{n+1} B` contracts through `|B|`
exchanges (`exists_wordHomotopy_loop_of_eq_replicate`); free cancellation and a common stem cost
no face (`exists_wordHomotopy_append_invRev`, `exists_wordHomotopy_conj`). A block `t^w` moves
left through a word `A` in `w |A|` exchanges (`WordHomotopy.commuteReplicate`), and the word
identity of a cell interface `A t^m B t ~ t^{m+1} A B` of Codex rs67 (3.2) costs
`|B| + (m + 1) |A|` exchanges (`WordHomotopy.cellInterface`, rs67 (3.1); its faces:
`corners_mem_of_mem_faces_cellInterface`). That the canonical corridor tree's root words have this
form (rs67 §3.1) is `LatticeGauge.exists_rootWord_corridorParent_of_ne` (`CorridorFilling`).
-/

@[expose] public section

namespace LatticeGauge

universe u

variable {X : Type*} {ι : Type u}

/-- **A word homotopy** of lattice step words from `w` to `w'` (Codex rs66 §10, rs67 §10.3): a
finite sequence of elementary moves, each acting after a prefix `pre` and before a suffix `suf`:
exchange two consecutive steps `s, t` in distinct directions (`swap`, one face), delete a
backtrack `s, s⁻¹` (`cancel`), or insert one (`expand`). -/
inductive WordHomotopy : List (ι × Bool) → List (ι × Bool) → Type u
  | refl (w : List (ι × Bool)) : WordHomotopy w w
  | swap {w : List (ι × Bool)} (pre : List (ι × Bool)) (s t : ι × Bool) (suf : List (ι × Bool))
      (h : s.1 ≠ t.1) :
      WordHomotopy (pre ++ t :: s :: suf) w → WordHomotopy (pre ++ s :: t :: suf) w
  | cancel {w : List (ι × Bool)} (pre : List (ι × Bool)) (s : ι × Bool) (suf : List (ι × Bool)) :
      WordHomotopy (pre ++ suf) w → WordHomotopy (pre ++ s :: (s.1, !s.2) :: suf) w
  | expand {w : List (ι × Bool)} (pre : List (ι × Bool)) (s : ι × Bool) (suf : List (ι × Bool)) :
      WordHomotopy (pre ++ s :: (s.1, !s.2) :: suf) w → WordHomotopy (pre ++ suf) w

/-- **The face of an exchange**: the plaquette spanned at `x` by two steps `s`, `t` in distinct
directions; its lowest vertex is `x`, moved back along the steps that point backwards. -/
def swapPlaquette [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X) (s t : ι × Bool)
    (h : s.1 ≠ t.1) : LatticePlaquette X ι :=
  ⟨x - (if s.2 then 0 else e s.1) - (if t.2 then 0 else e t.1), min s.1 t.1, max s.1 t.1,
    min_lt_max.2 h⟩

/-- **The orientation of an exchange** of the steps `s`, `t`: `true` iff the loop
`s, t, s⁻¹, t⁻¹` runs around `swapPlaquette` in the sense of its boundary
(`exists_pathHolonomy_pair_mul_inv_eq`). -/
def swapOrientation [LinearOrder ι] (s t : ι × Bool) : Bool :=
  (s.2 == t.2) == decide (s.1 < t.1)

namespace WordHomotopy

/-- The concatenation of two word homotopies. -/
def trans {w₁ w₂ w₃ : List (ι × Bool)} :
    WordHomotopy w₁ w₂ → WordHomotopy w₂ w₃ → WordHomotopy w₁ w₃
  | refl _, H' => H'
  | swap pre s t suf h H, H' => swap pre s t suf h (H.trans H')
  | cancel pre s suf H, H' => cancel pre s suf (H.trans H')
  | expand pre s suf H, H' => expand pre s suf (H.trans H')

/-- **The area of a word homotopy**: its number of exchanges. -/
def area {w w' : List (ι × Bool)} : WordHomotopy w w' → ℕ
  | refl _ => 0
  | swap _ _ _ _ _ H => H.area + 1
  | cancel _ _ _ H => H.area
  | expand _ _ _ H => H.area

/-- **The faces of a word homotopy from `x`**: the plaquette of each exchange at the end of its
prefix, with its orientation. -/
def faces [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X) {w w' : List (ι × Bool)} :
    WordHomotopy w w' → List (LatticePlaquette X ι × Bool)
  | refl _ => []
  | swap pre s t _ h H => (swapPlaquette e (pathEnd e x pre) s t h, swapOrientation s t) ::
      H.faces e x
  | cancel _ _ _ H => H.faces e x
  | expand _ _ _ H => H.faces e x

theorem area_trans {w₁ w₂ w₃ : List (ι × Bool)} (H : WordHomotopy w₁ w₂)
    (H' : WordHomotopy w₂ w₃) : (H.trans H').area = H.area + H'.area := by
  induction H with
  | refl _ => simp [trans, area]
  | swap _ _ _ _ _ _ ih => simp only [trans, area, ih]; omega
  | cancel _ _ _ _ ih => simp only [trans, area, ih]
  | expand _ _ _ _ ih => simp only [trans, area, ih]

theorem length_faces [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X)
    {w w' : List (ι × Bool)} (H : WordHomotopy w w') : (H.faces e x).length = H.area := by
  induction H with
  | refl _ => rfl
  | swap _ _ _ _ _ _ ih => simp only [faces, area, List.length_cons, ih]
  | cancel _ _ _ _ ih => exact ih
  | expand _ _ _ _ ih => exact ih

/-- A word homotopy with its ends replaced by equal words. -/
def copy {w₁ w₂ v₁ v₂ : List (ι × Bool)} (H : WordHomotopy w₁ w₂) (h₁ : w₁ = v₁)
    (h₂ : w₂ = v₂) : WordHomotopy v₁ v₂ :=
  h₁ ▸ h₂ ▸ H

@[simp]
theorem area_copy {w₁ w₂ v₁ v₂ : List (ι × Bool)} (H : WordHomotopy w₁ w₂) (h₁ : w₁ = v₁)
    (h₂ : w₂ = v₂) : (H.copy h₁ h₂).area = H.area := by
  subst h₁ h₂
  rfl

@[simp]
theorem faces_copy [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X) {w₁ w₂ v₁ v₂ : List (ι × Bool)}
    (H : WordHomotopy w₁ w₂) (h₁ : w₁ = v₁) (h₂ : w₂ = v₂) :
    (H.copy h₁ h₂).faces e x = H.faces e x := by
  subst h₁ h₂
  rfl

/-- **Moving a step left through a word** of steps in other directions (Codex rs67 §3.2, step
1): from `pre ++ B ++ t :: suf` to `pre ++ t :: (B ++ suf)`, one exchange with each step of `B`,
from the last to the first (`area_commuteLeft`). -/
def commuteLeft (t : ι × Bool) : (pre B suf : List (ι × Bool)) → (∀ s ∈ B, s.1 ≠ t.1) →
    WordHomotopy (pre ++ B ++ t :: suf) (pre ++ t :: (B ++ suf))
  | pre, [], suf, _ => (refl _).copy rfl (by simp)
  | pre, s :: B, suf, h =>
    ((commuteLeft t (pre ++ [s]) B suf fun r hr ↦ h r (by simp [hr])).copy (by simp)
      (by simp)).trans (swap pre s t (B ++ suf) (h s (by simp)) (refl _))

theorem area_commuteLeft (t : ι × Bool) (pre B suf : List (ι × Bool))
    (h : ∀ s ∈ B, s.1 ≠ t.1) : (commuteLeft t pre B suf h).area = B.length := by
  induction B generalizing pre with
  | nil => simp [commuteLeft, area]
  | cons s B ih => simp [commuteLeft, area_trans, area, ih]

theorem faces_trans [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X) {w₁ w₂ w₃ : List (ι × Bool)}
    (H : WordHomotopy w₁ w₂) (H' : WordHomotopy w₂ w₃) :
    (H.trans H').faces e x = H.faces e x ++ H'.faces e x := by
  induction H with
  | refl _ => rfl
  | swap _ _ _ _ _ _ ih => simp [trans, faces, ih]
  | cancel _ _ _ _ ih => simp [trans, faces, ih]
  | expand _ _ _ _ ih => simp [trans, faces, ih]

/-- **The faces of a step moved left** (Codex rs67 §3.2): the exchange of `t` with the `i`-th step
of `B` crosses the plaquette spanned by `B[i]` and `t` at the end of `pre ++ B.take i`. -/
theorem mem_faces_commuteLeft [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X) (t : ι × Bool)
    (pre B suf : List (ι × Bool)) (h : ∀ s ∈ B, s.1 ≠ t.1) {f : LatticePlaquette X ι × Bool}
    (hf : f ∈ (commuteLeft t pre B suf h).faces e x) :
    ∃ i, ∃ hi : i < B.length, f = (swapPlaquette e (pathEnd e x (pre ++ B.take i)) B[i] t
      (h _ (List.getElem_mem hi)), swapOrientation B[i] t) := by
  induction B generalizing pre with
  | nil => simp [commuteLeft, faces] at hf
  | cons s B ih =>
    simp only [commuteLeft, faces_trans, faces_copy, faces, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with hf | rfl
    · obtain ⟨i, hi, rfl⟩ := ih (pre ++ [s]) _ hf
      exact ⟨i + 1, by simp [hi], by simp⟩
    · exact ⟨0, by simp, by simp⟩

/-- **A word homotopy in a context**: `H` from `w` to `w'` acting after `pre` and before `suf`
(`area_whisker`; its faces are those of `H` from the end of `pre`, `faces_whisker`). -/
def whisker (pre suf : List (ι × Bool)) :
    {w w' : List (ι × Bool)} → WordHomotopy w w' →
      WordHomotopy (pre ++ w ++ suf) (pre ++ w' ++ suf)
  | _, _, refl _ => refl _
  | _, _, swap p s t q h H =>
    (swap (pre ++ p) s t (q ++ suf) h ((whisker pre suf H).copy (by simp) rfl)).copy (by simp) rfl
  | _, _, cancel p s q H =>
    (cancel (pre ++ p) s (q ++ suf) ((whisker pre suf H).copy (by simp) rfl)).copy (by simp) rfl
  | _, _, expand p s q H =>
    (expand (pre ++ p) s (q ++ suf) ((whisker pre suf H).copy (by simp) rfl)).copy (by simp) rfl

theorem area_whisker (pre suf : List (ι × Bool)) {w w' : List (ι × Bool)}
    (H : WordHomotopy w w') : (H.whisker pre suf).area = H.area := by
  induction H with
  | refl _ => rfl
  | swap _ _ _ _ _ _ ih => simp [whisker, area, ih]
  | cancel _ _ _ _ ih => simp [whisker, area, ih]
  | expand _ _ _ _ ih => simp [whisker, area, ih]

theorem faces_whisker [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X)
    (pre suf : List (ι × Bool)) {w w' : List (ι × Bool)} (H : WordHomotopy w w') :
    (H.whisker pre suf).faces e x = H.faces e (pathEnd e x pre) := by
  induction H with
  | refl _ => rfl
  | swap _ _ _ _ _ _ ih => simp [whisker, faces, ih, pathEnd_append]
  | cancel _ _ _ _ ih => simp [whisker, faces, ih]
  | expand _ _ _ _ ih => simp [whisker, faces, ih]

/-- **Cancelling a block** `s^k (s⁻¹)^k` after `pre` and before `suf`: no exchange. -/
def cancelReplicate (pre suf : List (ι × Bool)) (s : ι × Bool) : (k : ℕ) →
    WordHomotopy (pre ++ List.replicate k s ++ List.replicate k (s.1, !s.2) ++ suf) (pre ++ suf)
  | 0 => (refl _).copy (by simp) rfl
  | k + 1 => (cancel (pre ++ List.replicate k s) s (List.replicate k (s.1, !s.2) ++ suf)
      ((cancelReplicate pre suf s k).copy (by simp) rfl)).copy
        (by rw [List.replicate_succ' (n := k) (a := s), List.replicate_succ]; simp) rfl

theorem area_cancelReplicate (pre suf : List (ι × Bool)) (s : ι × Bool) (k : ℕ) :
    (cancelReplicate pre suf s k).area = 0 := by
  induction k with
  | zero => simp [cancelReplicate, area]
  | succ k ih => simp [cancelReplicate, area, ih]

theorem faces_cancelReplicate [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X)
    (pre suf : List (ι × Bool)) (s : ι × Bool) (k : ℕ) :
    (cancelReplicate pre suf s k).faces e x = [] := by
  induction k with
  | zero => simp [cancelReplicate, faces]
  | succ k ih => simp [cancelReplicate, faces, ih]

/-- **The rectangle** (Codex rs73 (3.2)): the boundary word `s^A t^B (s⁻¹)^A (t⁻¹)^B` of an
`A × B` rectangle contracts to the empty word row by row: move the first `t` left through `s^A`,
contract the rectangle `A × (B - 1)` behind it, cancel `t t⁻¹`. Its area is `A B`
(`area_rectangle`); its faces are the unit squares of the rectangle (`mem_faces_rectangle`). -/
def rectangle (s t : ι × Bool) (h : s.1 ≠ t.1) (A : ℕ) : (B : ℕ) →
    WordHomotopy (List.replicate A s ++ List.replicate B t ++ List.replicate A (s.1, !s.2) ++
      List.replicate B (t.1, !t.2)) []
  | 0 => (cancelReplicate [] [] s A).copy (by simp) rfl
  | B + 1 =>
    ((commuteLeft t [] (List.replicate A s) (List.replicate B t ++
        List.replicate A (s.1, !s.2) ++ List.replicate B (t.1, !t.2) ++ [(t.1, !t.2)])
        (fun r hr ↦ by rw [(List.mem_replicate.1 hr).2]; exact h)).copy
        (by rw [List.replicate_succ' (n := B) (a := (t.1, !t.2)), List.replicate_succ]; simp)
        rfl).trans
      ((((rectangle s t h A B).whisker [t] [(t.1, !t.2)]).copy (by simp) rfl).trans
        (cancel [] t [] (refl [])))

theorem area_rectangle (s t : ι × Bool) (h : s.1 ≠ t.1) (A B : ℕ) :
    (rectangle s t h A B).area = A * B := by
  induction B with
  | zero => simp [rectangle, area_cancelReplicate]
  | succ B ih =>
    simp [rectangle, area_trans, area_whisker, area_commuteLeft, area, ih]
    ring

/-- **The faces of the rectangle** from `x` are its unit squares: the plaquettes spanned by `s`
and `t` at the sites reached from `x` by `t^b s^a`, `a < A`, `b < B`, with one orientation. -/
theorem mem_faces_rectangle [AddGroup X] [LinearOrder ι] (e : ι → X) (s t : ι × Bool)
    (h : s.1 ≠ t.1) (A B : ℕ) (x : X) {f : LatticePlaquette X ι × Bool}
    (hf : f ∈ (rectangle s t h A B).faces e x) :
    ∃ a < A, ∃ b < B, f = (swapPlaquette e
      (pathEnd e x (List.replicate b t ++ List.replicate a s)) s t h, swapOrientation s t) := by
  induction B generalizing x with
  | zero => simp [rectangle, faces_cancelReplicate] at hf
  | succ B ih =>
    simp only [rectangle, faces_trans, faces_copy, faces_whisker, faces, List.append_nil,
      List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨i, hi, rfl⟩ := mem_faces_commuteLeft e x t [] _ _ _ hf
      simp only [List.length_replicate] at hi
      exact ⟨i, hi, 0, by omega, by simp [List.take_replicate, hi.le]⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ih _ hf
      exact ⟨a, ha, b + 1, by omega, by simp [List.replicate_succ]⟩

/-- **Cancelling a word against its reverse** `A A⁻¹` after `pre` and before `suf`: no
exchange. -/
def cancelInvRev (pre suf : List (ι × Bool)) : (A : List (ι × Bool)) →
    WordHomotopy (pre ++ A ++ FreeGroup.invRev A ++ suf) (pre ++ suf)
  | [] => (refl _).copy (by simp [FreeGroup.invRev]) rfl
  | s :: A => ((cancelInvRev (pre ++ [s]) ((s.1, !s.2) :: suf) A).copy
      (by simp [FreeGroup.invRev]) (by simp)).trans (cancel pre s suf (refl _))

theorem area_cancelInvRev (pre suf A : List (ι × Bool)) : (cancelInvRev pre suf A).area = 0 := by
  induction A generalizing pre suf with
  | nil => exact area_copy (refl _) _ _
  | cons s A ih => simp [cancelInvRev, area_trans, area, ih]

theorem faces_cancelInvRev [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X)
    (pre suf A : List (ι × Bool)) : (cancelInvRev pre suf A).faces e x = [] := by
  induction A generalizing pre suf with
  | nil => exact faces_copy e x (refl _) _ _
  | cons s A ih => simp [cancelInvRev, faces_trans, faces, ih]

/-- **Inserting a word and its reverse** `A A⁻¹` after `pre` and before `suf`: no exchange (the
inverse of `cancelInvRev`). -/
def expandInvRev (pre suf : List (ι × Bool)) : (A : List (ι × Bool)) →
    WordHomotopy (pre ++ suf) (pre ++ A ++ FreeGroup.invRev A ++ suf)
  | [] => (refl _).copy rfl (by simp [FreeGroup.invRev])
  | s :: A => expand pre s suf ((expandInvRev (pre ++ [s]) ((s.1, !s.2) :: suf) A).copy
      (by simp) (by simp [FreeGroup.invRev]))

theorem area_expandInvRev (pre suf A : List (ι × Bool)) : (expandInvRev pre suf A).area = 0 := by
  induction A generalizing pre suf with
  | nil => exact area_copy (refl _) _ _
  | cons s A ih => simp [expandInvRev, area, ih]

theorem faces_expandInvRev [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X)
    (pre suf A : List (ι × Bool)) : (expandInvRev pre suf A).faces e x = [] := by
  induction A generalizing pre suf with
  | nil => exact faces_copy e x (refl _) _ _
  | cons s A ih => simp [expandInvRev, faces, ih]

/-- **A common stem costs no face** (Codex rs73 §4, rs78 §6): a word homotopy `H` from `w` to the
empty word contracts `A w A⁻¹` through the same exchanges after the stem `A`, then cancels
`A A⁻¹`: the same area (`area_conjStem`), the faces of `H` at the end of `A`
(`faces_conjStem`). -/
def conjStem (A : List (ι × Bool)) {w : List (ι × Bool)} (H : WordHomotopy w []) :
    WordHomotopy (A ++ w ++ FreeGroup.invRev A) [] :=
  (H.whisker A (FreeGroup.invRev A)).trans ((cancelInvRev [] [] A).copy (by simp) rfl)

theorem area_conjStem (A : List (ι × Bool)) {w : List (ι × Bool)} (H : WordHomotopy w []) :
    (conjStem A H).area = H.area := by
  simp [conjStem, area_trans, area_whisker, area_cancelInvRev]

theorem faces_conjStem [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X) (A : List (ι × Bool))
    {w : List (ι × Bool)} (H : WordHomotopy w []) :
    (conjStem A H).faces e x = H.faces e (pathEnd e x A) := by
  simp [conjStem, faces_trans, faces_whisker, faces_cancelInvRev]

/-- **Sweeping a word across a step** (Codex rs73 (3.4), (3.7)): for a step `q` in a direction
distinct from those of `w`, `w` is homotopic to `q w q⁻¹` through `|w|` exchanges: insert `q q⁻¹`
after `w`, then move `q` left through `w` (`area_sweep`; its faces are those of `commuteLeft`,
`faces_sweep`: the band of squares spanned by the steps of `w` and `q`). -/
def sweep (q : ι × Bool) (w : List (ι × Bool)) (h : ∀ s ∈ w, s.1 ≠ q.1) :
    WordHomotopy w (q :: (w ++ [(q.1, !q.2)])) :=
  (expand w q [] ((commuteLeft q [] w [(q.1, !q.2)] h).copy (by simp) (by simp))).copy
    (by simp) rfl

theorem area_sweep (q : ι × Bool) (w : List (ι × Bool)) (h : ∀ s ∈ w, s.1 ≠ q.1) :
    (sweep q w h).area = w.length := by
  simp [sweep, area, area_commuteLeft]

theorem faces_sweep [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X) (q : ι × Bool)
    (w : List (ι × Bool)) (h : ∀ s ∈ w, s.1 ≠ q.1) :
    (sweep q w h).faces e x = (commuteLeft q [] w [(q.1, !q.2)] h).faces e x := by
  simp [sweep, faces]

/-- **Moving a block left through a word** (Codex rs67 §3.1, step 2): from `pre ++ A ++ t^w ++ suf`
to `pre ++ t^w ++ A ++ suf`, moving the steps of the block one at a time through `A`
(`area_commuteReplicate`: `w |A|` exchanges). -/
def commuteReplicate (t : ι × Bool) (A suf : List (ι × Bool)) (h : ∀ s ∈ A, s.1 ≠ t.1) :
    (w : ℕ) → (pre : List (ι × Bool)) →
      WordHomotopy (pre ++ A ++ List.replicate w t ++ suf) (pre ++ List.replicate w t ++ A ++ suf)
  | 0, _ => (refl _).copy rfl (by simp)
  | w + 1, pre => ((commuteLeft t pre A (List.replicate w t ++ suf) h).copy
      (by simp [List.replicate_succ]) (by simp)).trans
        ((commuteReplicate t A suf h w (pre ++ [t])).copy rfl (by simp [List.replicate_succ]))

theorem area_commuteReplicate (t : ι × Bool) (A suf : List (ι × Bool)) (h : ∀ s ∈ A, s.1 ≠ t.1)
    (w : ℕ) (pre : List (ι × Bool)) : (commuteReplicate t A suf h w pre).area = w * A.length := by
  induction w generalizing pre with
  | zero => simp [commuteReplicate, area]
  | succ w ih =>
    simp only [commuteReplicate, area_trans, area_copy, area_commuteLeft, ih]
    ring

/-- **The cell interface** (Codex rs67 (3.2)): from `A t^m B t` to `t^{m+1} A B` for words `A`,
`B` with no step along `t`: move the last `t` left through `B`, then the block `t^{m+1}` left
through `A`; `area_cellInterface`: `|B| + (m + 1) |A|` exchanges (rs67 (3.1)). -/
def cellInterface (t : ι × Bool) (A B : List (ι × Bool)) (hA : ∀ s ∈ A, s.1 ≠ t.1)
    (hB : ∀ s ∈ B, s.1 ≠ t.1) (m : ℕ) :
    WordHomotopy (A ++ List.replicate m t ++ B ++ [t]) (List.replicate (m + 1) t ++ A ++ B) :=
  ((commuteLeft t (A ++ List.replicate m t) B [] hB).copy rfl
    (by simp [List.replicate_succ'] : _ = [] ++ A ++ List.replicate (m + 1) t ++ B)).trans
      ((commuteReplicate t A B hA (m + 1) []).copy rfl (by simp))

theorem area_cellInterface (t : ι × Bool) (A B : List (ι × Bool)) (hA : ∀ s ∈ A, s.1 ≠ t.1)
    (hB : ∀ s ∈ B, s.1 ≠ t.1) (m : ℕ) :
    (cellInterface t A B hA hB m).area = B.length + (m + 1) * A.length := by
  simp only [cellInterface, area_trans, area_copy, area_commuteLeft, area_commuteReplicate]

end WordHomotopy

/-! ### The corners of a face -/

/-- **The corners of the face of an exchange** of the steps `s`, `t` at `y` are the sites `y`,
`y s`, `y t` and `y s t`: if these lie in `S`, so do the four corners of
`swapPlaquette e y s t h`. -/
theorem swapPlaquette_corners_mem [AddCommGroup X] [LinearOrder ι] (e : ι → X) (y : X)
    (s t : ι × Bool) (h : s.1 ≠ t.1) {S : Set X} (hy : y ∈ S) (hs : stepTarget e y s ∈ S)
    (ht : stepTarget e y t ∈ S) (hst : stepTarget e (stepTarget e y s) t ∈ S) :
    (swapPlaquette e y s t h).site ∈ S ∧
      (swapPlaquette e y s t h).site + e (swapPlaquette e y s t h).dir1 ∈ S ∧
      (swapPlaquette e y s t h).site + e (swapPlaquette e y s t h).dir2 ∈ S ∧
      (swapPlaquette e y s t h).site + e (swapPlaquette e y s t h).dir1 +
        e (swapPlaquette e y s t h).dir2 ∈ S := by
  obtain ⟨α, a⟩ := s
  obtain ⟨β, b⟩ := t
  have hαβ : α ≠ β := h
  rcases hαβ.lt_or_gt with hl | hl <;> cases a <;> cases b <;>
    simp only [swapPlaquette, stepTarget, Bool.false_eq_true, ↓reduceIte, sub_zero,
      min_eq_left hl.le, max_eq_right hl.le, min_eq_right hl.le, max_eq_left hl.le]
      at hy hs ht hst ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
      | (convert hy using 1 <;> abel1)
      | (convert hs using 1 <;> abel1)
      | (convert ht using 1 <;> abel1)
      | (convert hst using 1 <;> abel1)

/-- **The faces of the rectangle lie where its sites do**: if the sites reached from `x` by
`t^b s^a`, `a ≤ A`, `b ≤ B`, lie in `S`, every face of `rectangle s t h A B` from `x` has its four
corners in `S`. -/
theorem corners_mem_of_mem_faces_rectangle [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    (s t : ι × Bool) (h : s.1 ≠ t.1) (A B : ℕ) (x : X) {S : Set X}
    (hS : ∀ a ≤ A, ∀ b ≤ B, pathEnd e x (List.replicate b t ++ List.replicate a s) ∈ S)
    {f : LatticePlaquette X ι × Bool} (hf : f ∈ (WordHomotopy.rectangle s t h A B).faces e x) :
    f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
      f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  obtain ⟨a, ha, b, hb, rfl⟩ := WordHomotopy.mem_faces_rectangle e s t h A B x hf
  have hsa : ∀ a' b' : ℕ,
      stepTarget e (pathEnd e x (List.replicate b' t ++ List.replicate a' s)) s =
        pathEnd e x (List.replicate b' t ++ List.replicate (a' + 1) s) := by
    intro a' b'
    rw [List.replicate_succ', ← List.append_assoc]
    exact (pathEnd_append (e := e) x _ [s]).symm
  have htb : ∀ a' b' : ℕ,
      stepTarget e (pathEnd e x (List.replicate b' t ++ List.replicate a' s)) t =
        pathEnd e x (List.replicate (b' + 1) t ++ List.replicate a' s) := by
    intro a' b'
    rw [show stepTarget e (pathEnd e x (List.replicate b' t ++ List.replicate a' s)) t =
      pathEnd e x (List.replicate b' t ++ List.replicate a' s ++ [t]) from
        (pathEnd_append (e := e) x _ [t]).symm]
    exact pathEnd_eq_of_perm (List.perm_append_singleton t _) x
  refine swapPlaquette_corners_mem e _ s t h (hS a ha.le b hb.le) ?_ ?_ ?_
  · rw [hsa]
    exact hS (a + 1) ha b hb.le
  · rw [htb]
    exact hS a ha.le (b + 1) hb
  · rw [hsa, htb]
    exact hS (a + 1) ha (b + 1) hb

/-- On a commutative lattice a step taken after a path ends where the path ends from the target
of the step. -/
theorem stepTarget_pathEnd [AddCommGroup X] (e : ι → X) (y : X) (w : List (ι × Bool))
    (t : ι × Bool) : stepTarget e (pathEnd e y w) t = pathEnd e (stepTarget e y t) w := by
  rw [show stepTarget e (pathEnd e y w) t = pathEnd e y (w ++ [t]) from
    (pathEnd_append (e := e) y w [t]).symm]
  exact pathEnd_eq_of_perm (List.perm_append_singleton t w) y

/-- **The band of a step moved left lies where its two sides do** (Codex rs73 (3.4), (3.7)): if
the vertices of `B` from the end of `pre`, and from one step `t` further, lie in `S`, every face
of `commuteLeft t pre B suf h` from `x` has its four corners in `S`. -/
theorem corners_mem_of_mem_faces_commuteLeft [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    (x : X) (t : ι × Bool) (pre B suf : List (ι × Bool)) (h : ∀ s ∈ B, s.1 ≠ t.1) {S : Set X}
    (h₁ : ∀ i ≤ B.length, pathEnd e (pathEnd e x pre) (B.take i) ∈ S)
    (h₂ : ∀ i ≤ B.length, pathEnd e (stepTarget e (pathEnd e x pre) t) (B.take i) ∈ S)
    {f : LatticePlaquette X ι × Bool}
    (hf : f ∈ (WordHomotopy.commuteLeft t pre B suf h).faces e x) :
    f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
      f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  obtain ⟨i, hi, rfl⟩ := WordHomotopy.mem_faces_commuteLeft e x t pre B suf h hf
  have hs : stepTarget e (pathEnd e (pathEnd e x pre) (B.take i)) B[i] =
      pathEnd e (pathEnd e x pre) (B.take (i + 1)) := by
    rw [List.take_succ_eq_append_getElem hi, pathEnd_append]
    rfl
  rw [pathEnd_append]
  refine swapPlaquette_corners_mem e _ _ t (h _ (List.getElem_mem hi)) (h₁ i hi.le) ?_ ?_ ?_
  · rw [hs]
    exact h₁ (i + 1) hi
  · rw [stepTarget_pathEnd]
    exact h₂ i hi.le
  · rw [hs, stepTarget_pathEnd]
    exact h₂ (i + 1) hi

/-- **The bands of a block moved left lie where its layers do** (Codex rs67 §3.2): if the vertices
of `A` from the sites reached from `x` by `pre ++ t^j`, `j ≤ w`, lie in `S`, every face of
`commuteReplicate t A suf h w pre` from `x` has its four corners in `S`. -/
theorem corners_mem_of_mem_faces_commuteReplicate [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    (x : X) (t : ι × Bool) (A suf : List (ι × Bool)) (h : ∀ s ∈ A, s.1 ≠ t.1) {S : Set X}
    (w : ℕ) (pre : List (ι × Bool))
    (hS : ∀ j ≤ w, ∀ i ≤ A.length, pathEnd e (pathEnd e x (pre ++ List.replicate j t))
      (A.take i) ∈ S) {f : LatticePlaquette X ι × Bool}
    (hf : f ∈ (WordHomotopy.commuteReplicate t A suf h w pre).faces e x) :
    f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
      f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  induction w generalizing pre with
  | zero => simp [WordHomotopy.commuteReplicate, WordHomotopy.faces] at hf
  | succ w ih =>
    simp only [WordHomotopy.commuteReplicate, WordHomotopy.faces_trans, WordHomotopy.faces_copy,
      List.mem_append] at hf
    rcases hf with hf | hf
    · refine corners_mem_of_mem_faces_commuteLeft e x t pre A _ h (fun i hi ↦ ?_)
        (fun i hi ↦ ?_) hf
      · simpa using hS 0 (by omega) i hi
      · have h1 := hS 1 (by omega) i hi
        rwa [pathEnd_append, List.replicate_one] at h1
    · refine ih (pre ++ [t]) (fun j hj i hi ↦ ?_) hf
      have h1 := hS (j + 1) (by omega) i hi
      rwa [List.replicate_succ, ← List.singleton_append, ← List.append_assoc] at h1

/-- **The faces of the cell interface** (Codex rs67 §3.2): if the vertices of `B` from the end of
`A t^m` and of `A t^{m+1}`, and those of `A` from the sites reached from `x` by `t^j`,
`j ≤ m + 1`, lie in `S`, every face of `cellInterface t A B hA hB m` from `x` has its four corners
in `S`. -/
theorem corners_mem_of_mem_faces_cellInterface [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    (x : X) (t : ι × Bool) (A B : List (ι × Bool)) (hA : ∀ s ∈ A, s.1 ≠ t.1)
    (hB : ∀ s ∈ B, s.1 ≠ t.1) (m : ℕ) {S : Set X}
    (hB₁ : ∀ i ≤ B.length, pathEnd e (pathEnd e x (A ++ List.replicate m t)) (B.take i) ∈ S)
    (hB₂ : ∀ i ≤ B.length, pathEnd e (pathEnd e x (A ++ List.replicate (m + 1) t)) (B.take i) ∈ S)
    (hA' : ∀ j ≤ m + 1, ∀ i ≤ A.length, pathEnd e (pathEnd e x (List.replicate j t)) (A.take i) ∈ S)
    {f : LatticePlaquette X ι × Bool}
    (hf : f ∈ (WordHomotopy.cellInterface t A B hA hB m).faces e x) :
    f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
      f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  simp only [WordHomotopy.cellInterface, WordHomotopy.faces_trans, WordHomotopy.faces_copy,
    List.mem_append] at hf
  rcases hf with hf | hf
  · refine corners_mem_of_mem_faces_commuteLeft e x t _ B _ hB hB₁ (fun i hi ↦ ?_) hf
    have h1 := hB₂ i hi
    rwa [List.replicate_succ', ← List.append_assoc, pathEnd_append _ _ [t]] at h1
  · exact corners_mem_of_mem_faces_commuteReplicate e x t A B hA (m + 1) []
      (fun j hj i hi ↦ by simpa using hA' j hj i hi) hf

/-- **Sweeping a word through layers** (Codex rs73 (3.4)): for a step `q` in a direction distinct
from those of `w`, `w` is homotopic to `q^ρ w q^{-ρ}` through `ρ |w|` exchanges, one band per
layer. If the vertices of `w` from the sites reached from `x` by `q^k`, `k ≤ ρ`, lie in `S`, every
face has its four corners in `S`. -/
theorem exists_wordHomotopy_replicate_append [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    (x : X) (q : ι × Bool) (w : List (ι × Bool)) (h : ∀ s ∈ w, s.1 ≠ q.1) {S : Set X} (ρ : ℕ)
    (hS : ∀ k ≤ ρ, ∀ i ≤ w.length, pathEnd e (pathEnd e x (List.replicate k q)) (w.take i) ∈ S) :
    ∃ H : WordHomotopy w (List.replicate ρ q ++ w ++ List.replicate ρ (q.1, !q.2)),
      H.area = ρ * w.length ∧ ∀ f ∈ H.faces e x, f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧
        f.1.site + e f.1.dir2 ∈ S ∧ f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  induction ρ with
  | zero =>
    exact ⟨(WordHomotopy.refl w).copy rfl (by simp), by simp [WordHomotopy.area], by
      simp [WordHomotopy.faces]⟩
  | succ ρ ih =>
    obtain ⟨H, hA, hF⟩ := ih fun k hk ↦ hS k (by omega)
    refine ⟨H.trans (((WordHomotopy.sweep q w h).whisker (List.replicate ρ q)
      (List.replicate ρ (q.1, !q.2))).copy rfl (by
        rw [List.replicate_succ' (n := ρ) (a := q), List.replicate_succ]; simp)), ?_, ?_⟩
    · simp only [WordHomotopy.area_trans, WordHomotopy.area_copy, WordHomotopy.area_whisker,
        WordHomotopy.area_sweep, hA]
      ring
    · intro f hf
      rw [WordHomotopy.faces_trans, List.mem_append] at hf
      rcases hf with hf | hf
      · exact hF f hf
      · rw [WordHomotopy.faces_copy, WordHomotopy.faces_whisker, WordHomotopy.faces_sweep] at hf
        have hq : stepTarget e (pathEnd e x (List.replicate ρ q)) q =
            pathEnd e x (List.replicate (ρ + 1) q) := by
          rw [List.replicate_succ', pathEnd_append]
          rfl
        refine corners_mem_of_mem_faces_commuteLeft e _ q [] w _ h
          (fun i hi ↦ hS ρ (by omega) i hi) (fun i hi ↦ ?_) hf
        change pathEnd e (stepTarget e (pathEnd e x (List.replicate ρ q)) q) (w.take i) ∈ S
        rw [hq]
        exact hS (ρ + 1) le_rfl i hi

/-- **The banded rectangle** (Codex rs73 (3.4)–(3.5)): the boundary word of the `A × B` rectangle
spanned by `s`, `t` contracts after sweeping it `ρ` layers along a third direction `q` and
capping it there by `rectangle`: area `ρ (2A + 2B) + A B`. If the vertices of the boundary word
at every layer `k ≤ ρ` and the sites of the cap lie in `S`, every face has its corners in `S`. -/
theorem exists_wordHomotopy_rectangle_replicate [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    (x : X) (s t q : ι × Bool) (h : s.1 ≠ t.1) (hs : s.1 ≠ q.1) (ht : t.1 ≠ q.1) (A B ρ : ℕ)
    {S : Set X}
    (hband : ∀ k ≤ ρ, ∀ i ≤ 2 * A + 2 * B, pathEnd e (pathEnd e x (List.replicate k q))
      ((List.replicate A s ++ List.replicate B t ++ List.replicate A (s.1, !s.2) ++
        List.replicate B (t.1, !t.2)).take i) ∈ S)
    (hcap : ∀ a ≤ A, ∀ b ≤ B, pathEnd e (pathEnd e x (List.replicate ρ q))
      (List.replicate b t ++ List.replicate a s) ∈ S) :
    ∃ H : WordHomotopy (List.replicate A s ++ List.replicate B t ++ List.replicate A (s.1, !s.2) ++
        List.replicate B (t.1, !t.2)) [],
      H.area = ρ * (2 * A + 2 * B) + A * B ∧ ∀ f ∈ H.faces e x, f.1.site ∈ S ∧
        f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
          f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  have hlen : (List.replicate A s ++ List.replicate B t ++ List.replicate A (s.1, !s.2) ++
      List.replicate B (t.1, !t.2)).length = 2 * A + 2 * B := by
    simp only [List.length_append, List.length_replicate]
    ring
  have hdir : ∀ r ∈ List.replicate A s ++ List.replicate B t ++ List.replicate A (s.1, !s.2) ++
      List.replicate B (t.1, !t.2), r.1 ≠ q.1 := by
    intro r hr
    simp only [List.mem_append, List.mem_replicate] at hr
    rcases hr with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact hs
    · exact ht
    · exact hs
    · exact ht
  obtain ⟨H₁, hA₁, hF₁⟩ := exists_wordHomotopy_replicate_append e x q _ hdir ρ
    (fun k hk i hi ↦ hband k hk i (hlen ▸ hi))
  have hinv : FreeGroup.invRev (List.replicate ρ q) = List.replicate ρ (q.1, !q.2) := by
    simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
  refine ⟨H₁.trans ((WordHomotopy.conjStem (List.replicate ρ q)
    (WordHomotopy.rectangle s t h A B)).copy (by rw [hinv]) rfl), ?_, ?_⟩
  · rw [WordHomotopy.area_trans, WordHomotopy.area_copy, WordHomotopy.area_conjStem,
      WordHomotopy.area_rectangle, hA₁, hlen]
  · intro f hf
    rw [WordHomotopy.faces_trans, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hF₁ f hf
    · rw [WordHomotopy.faces_copy, WordHomotopy.faces_conjStem] at hf
      exact corners_mem_of_mem_faces_rectangle e s t h A B _ hcap hf

/-- **Moving a step left through a word and cancelling it against its reverse** (Codex rs73
§§3.3–3.4): a contraction of `pre ++ t :: suf` extends to one of
`pre ++ B ++ t :: (B⁻¹ ++ suf)` through `|B|` more exchanges, whose faces lie in `S` when the
vertices of `B` from the end of `pre`, and from one step `t` further, do. -/
theorem exists_wordHomotopy_append_cons_invRev [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    (x : X) (t : ι × Bool) (pre B suf : List (ι × Bool)) (h : ∀ s ∈ B, s.1 ≠ t.1) {S : Set X}
    (h₁ : ∀ i ≤ B.length, pathEnd e (pathEnd e x pre) (B.take i) ∈ S)
    (h₂ : ∀ i ≤ B.length, pathEnd e (stepTarget e (pathEnd e x pre) t) (B.take i) ∈ S) {n : ℕ}
    (H : ∃ H : WordHomotopy (pre ++ t :: suf) [], H.area ≤ n ∧ ∀ f ∈ H.faces e x,
      f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
        f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S) :
    ∃ H : WordHomotopy (pre ++ B ++ t :: (FreeGroup.invRev B ++ suf)) [], H.area ≤ B.length + n ∧
      ∀ f ∈ H.faces e x, f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
        f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  obtain ⟨H, hA, hF⟩ := H
  refine ⟨(WordHomotopy.commuteLeft t pre B (FreeGroup.invRev B ++ suf) h).trans
    (((WordHomotopy.cancelInvRev (pre ++ [t]) suf B).copy (by simp) (by simp)).trans H), ?_, ?_⟩
  · rw [WordHomotopy.area_trans, WordHomotopy.area_trans, WordHomotopy.area_copy,
      WordHomotopy.area_commuteLeft, WordHomotopy.area_cancelInvRev, zero_add]
    omega
  · intro f hf
    rw [WordHomotopy.faces_trans, WordHomotopy.faces_trans, WordHomotopy.faces_copy,
      WordHomotopy.faces_cancelInvRev, List.nil_append, List.mem_append] at hf
    rcases hf with hf | hf
    · exact corners_mem_of_mem_faces_commuteLeft e x t pre B _ h h₁ h₂ hf
    · exact hF f hf

/-- **Free cancellation** `P P⁻¹`: a contraction without exchanges, hence without faces. -/
theorem exists_wordHomotopy_append_invRev [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X)
    (P : List (ι × Bool)) (Q : LatticePlaquette X ι × Bool → Prop) {n : ℕ} :
    ∃ H : WordHomotopy (P ++ FreeGroup.invRev P) [], H.area ≤ n ∧ ∀ f ∈ H.faces e x, Q f :=
  ⟨(WordHomotopy.cancelInvRev [] [] P).copy (by simp) rfl, by
    simp [WordHomotopy.area_cancelInvRev], by simp [WordHomotopy.faces_cancelInvRev]⟩

/-- **Free expansion** `P P⁻¹` (`WordHomotopy.expandInvRev`): a contraction of
`pre ++ P ++ P⁻¹ ++ suf` gives one of `pre ++ suf` with the same area and the same faces. -/
theorem exists_wordHomotopy_of_append_invRev_append [AddGroup X] [LinearOrder ι] (e : ι → X)
    (x : X) (pre P suf : List (ι × Bool)) (Q : LatticePlaquette X ι × Bool → Prop) {n : ℕ}
    (H : ∃ H : WordHomotopy (pre ++ P ++ FreeGroup.invRev P ++ suf) [], H.area ≤ n ∧
      ∀ f ∈ H.faces e x, Q f) :
    ∃ H : WordHomotopy (pre ++ suf) [], H.area ≤ n ∧ ∀ f ∈ H.faces e x, Q f := by
  obtain ⟨H, hA, hF⟩ := H
  refine ⟨(WordHomotopy.expandInvRev pre suf P).trans H, ?_, fun f hf ↦ ?_⟩
  · rw [WordHomotopy.area_trans, WordHomotopy.area_expandInvRev, zero_add]
    exact hA
  · rw [WordHomotopy.faces_trans, WordHomotopy.faces_expandInvRev, List.nil_append] at hf
    exact hF f hf

/-- **A common stem costs no face** (`WordHomotopy.conjStem`) in the form of a supported
contraction: a contraction of `w` from the end of `A` gives one of `A w A⁻¹` from `x` with the
same area and the same faces. -/
theorem exists_wordHomotopy_conj [AddGroup X] [LinearOrder ι] (e : ι → X) (x : X)
    (A w : List (ι × Bool)) (Q : LatticePlaquette X ι × Bool → Prop) {n : ℕ}
    (H : ∃ H : WordHomotopy w [], H.area ≤ n ∧ ∀ f ∈ H.faces e (pathEnd e x A), Q f) :
    ∃ H : WordHomotopy (A ++ w ++ FreeGroup.invRev A) [], H.area ≤ n ∧ ∀ f ∈ H.faces e x, Q f := by
  obtain ⟨H, hA, hF⟩ := H
  refine ⟨WordHomotopy.conjStem A H, (WordHomotopy.area_conjStem A H).trans_le hA, fun f hf ↦ ?_⟩
  rw [WordHomotopy.faces_conjStem] at hf
  exact hF f hf

/-- **The planar sort** (Codex rs67 §5.1): two positive words `u`, `v` in two directions `i ≠ j`,
each with `p` steps along `i` and `q` along `j`, are homotopic through at most `p q` exchanges:
the contraction of `u v⁻¹` moves the next letter of `v` left through the letters of `u` before it
(all in the other direction), then cancels it against its inverse. Every face has its four
corners among the sites `x + m e_i + n e_j`, `m ≤ p`, `n ≤ q`. -/
theorem exists_wordHomotopy_planarSort [AddCommGroup X] [LinearOrder ι] (e : ι → X) {i j : ι}
    (hij : i ≠ j) {S : Set X} {v : List (ι × Bool)}
    (hv : ∀ s ∈ v, s = (i, true) ∨ s = (j, true)) :
    ∀ {p q : ℕ} {x : X} {u : List (ι × Bool)},
      (∀ m ≤ p, ∀ n ≤ q, x + m • e i + n • e j ∈ S) →
      (∀ s ∈ u, s = (i, true) ∨ s = (j, true)) →
      u.count (i, true) = p → u.count (j, true) = q → v.count (i, true) = p →
      v.count (j, true) = q →
      ∃ H : WordHomotopy (u ++ FreeGroup.invRev v) [], H.area ≤ p * q ∧ ∀ f ∈ H.faces e x,
        f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
          f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  have hne : ((i, true) : ι × Bool) ≠ (j, true) := fun h ↦ hij (congrArg Prod.fst h)
  have hrep : ∀ (y : X) (k : ℕ) (μ : ι), pathEnd e y (List.replicate k (μ, true)) = y + k • e μ :=
    fun y k μ ↦ by simp [pathEnd_eq_add_sum, List.map_replicate, List.sum_replicate]
  have hsplit : ∀ (a : ι × Bool) (l : List (ι × Bool)), a ∈ l →
      ∃ B C, l = B ++ a :: C ∧ a ∉ B := by
    intro a l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro h
      by_cases hb : b = a
      · exact ⟨[], l, by simp [hb], by simp⟩
      · obtain ⟨B, C, rfl, hB⟩ := ih ((List.mem_cons.1 h).resolve_left fun h' ↦ hb h'.symm)
        exact ⟨b :: B, C, rfl, by simp [hB, Ne.symm hb]⟩
  have hmem : ∀ {B C : List (ι × Bool)} {a r : ι × Bool}, r ∈ B ++ C → r ∈ B ++ a :: C :=
    fun hr ↦ List.mem_append.2 ((List.mem_append.1 hr).imp id (List.mem_cons_of_mem _))
  induction v with
  | nil =>
    intro p q x u _ hu hui huj hvi hvj
    simp only [List.count_nil] at hvi hvj
    subst hvi hvj
    have hu0 : u = [] := List.eq_nil_iff_forall_not_mem.2 fun s hs ↦ by
      rcases hu s hs with rfl | rfl
      · exact absurd (List.count_pos_iff.2 hs) (by omega)
      · exact absurd (List.count_pos_iff.2 hs) (by omega)
    subst hu0
    exact ⟨WordHomotopy.refl [], by simp [WordHomotopy.area],
      fun f hf ↦ by simp [WordHomotopy.faces] at hf⟩
  | cons s v ih =>
    intro p q x u hS hu hui huj hvi hvj
    have hv' : ∀ r ∈ v, r = (i, true) ∨ r = (j, true) := fun r hr ↦
      hv r (List.mem_cons_of_mem _ hr)
    rcases hv s List.mem_cons_self with rfl | rfl
    · -- the next letter is along `i`
      rw [List.count_cons_self] at hvi
      rw [List.count_cons_of_ne hne] at hvj
      obtain ⟨B, C, rfl, hB⟩ := hsplit (i, true) u (List.count_pos_iff.1 (by omega))
      have hBj : ∀ r ∈ B, r = (j, true) := fun r hr ↦
        (hu r (List.mem_append_left _ hr)).resolve_left fun h ↦ hB (h ▸ hr)
      have hBrep : B = List.replicate B.length (j, true) := List.eq_replicate_iff.2 ⟨rfl, hBj⟩
      have hBc : B.count (j, true) = B.length :=
        List.count_eq_length.2 fun r hr ↦ (hBj r hr).symm
      rw [List.count_append, List.count_cons_self] at hui
      rw [List.count_append, List.count_cons_of_ne hne] at huj
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨_, hvi.symm⟩
      obtain ⟨H', hA', hF'⟩ := @ih hv' p' q (x + e i) (B ++ C)
        (fun m hm n hn ↦ by
          have h := hS (m + 1) (by omega) n hn
          rw [succ_nsmul] at h
          convert h using 1
          abel)
        (fun r hr ↦ hu r (hmem hr)) (by rw [List.count_append]; omega)
        (by rw [List.count_append]; omega) (by omega) hvj
      obtain ⟨Hc, hAc, hFc⟩ := exists_wordHomotopy_conj e x [(i, true)]
        (B ++ C ++ FreeGroup.invRev v) _ ⟨H', hA', hF'⟩
      refine ⟨((WordHomotopy.commuteLeft (i, true) [] B
          (C ++ FreeGroup.invRev ((i, true) :: v)) fun r hr ↦ by
            rw [hBj r hr]; exact hij.symm).copy (by simp) (by simp [FreeGroup.invRev])).trans Hc,
        ?_, fun f hf ↦ ?_⟩
      · rw [WordHomotopy.area_trans, WordHomotopy.area_copy, WordHomotopy.area_commuteLeft,
          add_one_mul]
        omega
      · rw [WordHomotopy.faces_trans, WordHomotopy.faces_copy, List.mem_append] at hf
        rcases hf with hf | hf
        · refine corners_mem_of_mem_faces_commuteLeft e x (i, true) [] B _ _
            (fun k hk ↦ ?_) (fun k hk ↦ ?_) hf
          · rw [pathEnd_nil, hBrep, List.take_replicate, hrep]
            simpa using hS 0 (Nat.zero_le _) (min k B.length) (by omega)
          · have hst : stepTarget e x (i, true) = x + e i := rfl
            rw [pathEnd_nil, hst, hBrep, List.take_replicate, hrep]
            simpa using hS 1 (by omega) (min k B.length) (by omega)
        · exact hFc f hf
    · -- the next letter is along `j`
      rw [List.count_cons_of_ne hne.symm] at hvi
      rw [List.count_cons_self] at hvj
      obtain ⟨B, C, rfl, hB⟩ := hsplit (j, true) u (List.count_pos_iff.1 (by omega))
      have hBi : ∀ r ∈ B, r = (i, true) := fun r hr ↦
        (hu r (List.mem_append_left _ hr)).resolve_right fun h ↦ hB (h ▸ hr)
      have hBrep : B = List.replicate B.length (i, true) := List.eq_replicate_iff.2 ⟨rfl, hBi⟩
      have hBc : B.count (i, true) = B.length :=
        List.count_eq_length.2 fun r hr ↦ (hBi r hr).symm
      rw [List.count_append, List.count_cons_of_ne hne.symm] at hui
      rw [List.count_append, List.count_cons_self] at huj
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨_, hvj.symm⟩
      obtain ⟨H', hA', hF'⟩ := @ih hv' p q' (x + e j) (B ++ C)
        (fun m hm n hn ↦ by
          have h := hS m hm (n + 1) (by omega)
          rw [succ_nsmul] at h
          convert h using 1
          abel)
        (fun r hr ↦ hu r (hmem hr)) (by rw [List.count_append]; omega)
        (by rw [List.count_append]; omega) hvi (by omega)
      obtain ⟨Hc, hAc, hFc⟩ := exists_wordHomotopy_conj e x [(j, true)]
        (B ++ C ++ FreeGroup.invRev v) _ ⟨H', hA', hF'⟩
      refine ⟨((WordHomotopy.commuteLeft (j, true) [] B
          (C ++ FreeGroup.invRev ((j, true) :: v)) fun r hr ↦ by
            rw [hBi r hr]; exact hij).copy (by simp) (by simp [FreeGroup.invRev])).trans Hc,
        ?_, fun f hf ↦ ?_⟩
      · rw [WordHomotopy.area_trans, WordHomotopy.area_copy, WordHomotopy.area_commuteLeft,
          mul_add_one]
        omega
      · rw [WordHomotopy.faces_trans, WordHomotopy.faces_copy, List.mem_append] at hf
        rcases hf with hf | hf
        · refine corners_mem_of_mem_faces_commuteLeft e x (j, true) [] B _ _
            (fun k hk ↦ ?_) (fun k hk ↦ ?_) hf
          · rw [pathEnd_nil, hBrep, List.take_replicate, hrep]
            simpa using hS (min k B.length) (by omega) 0 (Nat.zero_le _)
          · have hst : stepTarget e x (j, true) = x + e j := rfl
            rw [pathEnd_nil, hst, hBrep, List.take_replicate, hrep]
            convert hS (min k B.length) (by omega) 1 (by omega) using 1
            rw [one_smul]
            abel
        · exact hFc f hf

/-- **The vertices of a final block** of a path lie in `S` if those of the path do. -/
theorem pathEnd_take_append_right_mem [AddGroup X] (e : ι → X) {S : Set X} {x : X}
    {P B : List (ι × Bool)} (h : ∀ k ≤ (P ++ B).length, pathEnd e x ((P ++ B).take k) ∈ S) :
    ∀ i ≤ B.length, pathEnd e (pathEnd e x P) (B.take i) ∈ S := by
  intro i hi
  have := h (P.length + i) (by simp only [List.length_append]; omega)
  rwa [List.take_length_add_append, pathEnd_append] at this

/-- **The loop of a link along a block of a contour** (Codex rs73 §§3.3–3.4): if the contours of
the two ends of a link `t` are `Q t^n B` and `Q t^{n+1} B`, with no step of `B` along `t`, the
fundamental loop `Q t^n B t B⁻¹ t^{-(n+1)} Q⁻¹` contracts through `|B|` exchanges (move `t` left
through `B`, cancel freely); its faces lie in `S` when the vertices of the two contours do. -/
theorem exists_wordHomotopy_loop_of_eq_replicate [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    (x : X) (t : ι × Bool) {wx wz Q B : List (ι × Bool)} {n : ℕ}
    (hwx : wx = Q ++ List.replicate n t ++ B) (hwz : wz = Q ++ List.replicate (n + 1) t ++ B)
    (hB : ∀ s ∈ B, s.1 ≠ t.1) {S : Set X}
    (hvx : ∀ k ≤ wx.length, pathEnd e x (wx.take k) ∈ S)
    (hvz : ∀ k ≤ wz.length, pathEnd e x (wz.take k) ∈ S) :
    ∃ H : WordHomotopy (wx ++ t :: FreeGroup.invRev wz) [], H.area ≤ B.length ∧
      ∀ f ∈ H.faces e x, f.1.site ∈ S ∧ f.1.site + e f.1.dir1 ∈ S ∧ f.1.site + e f.1.dir2 ∈ S ∧
        f.1.site + e f.1.dir1 + e f.1.dir2 ∈ S := by
  subst hwx hwz
  have hst : stepTarget e (pathEnd e x (Q ++ List.replicate n t)) t =
      pathEnd e x (Q ++ List.replicate (n + 1) t) := by
    rw [List.replicate_succ', ← List.append_assoc, pathEnd_append _ _ [t]]
    rfl
  have h₂ := pathEnd_take_append_right_mem e hvz
  rw [← hst] at h₂
  have key := exists_wordHomotopy_append_cons_invRev e x t (Q ++ List.replicate n t) B
    (FreeGroup.invRev (Q ++ List.replicate (n + 1) t)) hB (pathEnd_take_append_right_mem e hvx)
    h₂ (n := 0) (by
      rw [show Q ++ List.replicate n t ++ t :: FreeGroup.invRev (Q ++ List.replicate (n + 1) t) =
        Q ++ List.replicate (n + 1) t ++ FreeGroup.invRev (Q ++ List.replicate (n + 1) t) by
          rw [List.replicate_succ']; simp]
      exact exists_wordHomotopy_append_invRev e x _ _)
  rw [show Q ++ List.replicate n t ++ B ++ t :: FreeGroup.invRev (Q ++ List.replicate (n + 1) t ++
      B) = Q ++ List.replicate n t ++ B ++ t :: (FreeGroup.invRev B ++
        FreeGroup.invRev (Q ++ List.replicate (n + 1) t)) by
    rw [FreeGroup.invRev_append (L₁ := Q ++ List.replicate (n + 1) t)]]
  simpa using key

/-! ### One square at a time -/

section Holonomy

variable [AddCommGroup X] [LinearOrder ι] {e : ι → X}

/-- **Exchanging two steps across one plaquette** (the single-square interchange of Codex rs67
§9, §10.5): for steps `s`, `t` in distinct directions at `x`, the transport along `s, t` times
the inverse of the transport along `t, s` (the loop `s, t, s⁻¹, t⁻¹`) is a conjugate of the
holonomy of the plaquette `swapPlaquette e x s t h` if `swapOrientation s t`, and of its inverse
otherwise. -/
theorem exists_pathHolonomy_pair_mul_inv_eq {G : Type*} [Group G] (U : LatticeLink X ι → G)
    (x : X) (s t : ι × Bool) (h : s.1 ≠ t.1) :
    ∃ g : G, pathHolonomy e U x [s, t] * (pathHolonomy e U x [t, s])⁻¹ =
      g⁻¹ * (if swapOrientation s t then plaquetteHolonomy e U (swapPlaquette e x s t h)
        else (plaquetteHolonomy e U (swapPlaquette e x s t h))⁻¹) * g := by
  obtain ⟨α, a⟩ := s
  obtain ⟨β, b⟩ := t
  have hαβ : α ≠ β := h
  rw [← pathHolonomy_append_invRev U (pathEnd_eq_of_perm (List.Perm.swap (β, b) (α, a) []) x)]
  have hw : [(α, a), (β, b)] ++ FreeGroup.invRev [(β, b), (α, a)] =
      [(α, a), (β, b), (α, !a), (β, !b)] := by
    simp [FreeGroup.invRev]
  rw [hw]
  -- the loop is a rotation of the boundary of a square
  have hrot : ∀ (z : X) (γ δ : ι) (w₁ w₂ : List (ι × Bool)),
      w₁ ++ w₂ = [(γ, true), (δ, true), (γ, false), (δ, false)] → pathEnd e z w₁ = x →
      pathHolonomy e U x (w₂ ++ w₁) =
        (pathHolonomy e U z w₁)⁻¹ * squareHolonomy e U z γ δ * pathHolonomy e U z w₁ := by
    intro z γ δ w₁ w₂ hw hz
    rw [← hz, pathHolonomy_rotate U (by rw [hw, pathEnd_square]), hw,
      ← squareHolonomy_eq_pathHolonomy]
  cases a <;> cases b <;> simp only [Bool.not_false, Bool.not_true]
  · have hz : pathEnd e (x - e α - e β) [(α, true), (β, true)] = x := by
      simp [stepTarget]
      abel
    refine ⟨pathHolonomy e U (x - e α - e β) [(α, true), (β, true)],
      (hrot _ α β [(α, true), (β, true)] [(α, false), (β, false)] rfl hz).trans ?_⟩
    rcases hαβ.lt_or_gt with hl | hl
    · simp [swapPlaquette, plaquetteHolonomy, swapOrientation, hl, min_eq_left hl.le,
        max_eq_right hl.le]
    · simp [swapPlaquette, plaquetteHolonomy, swapOrientation, hl.not_gt, min_eq_right hl.le,
        max_eq_left hl.le, squareHolonomy_swap e U (x - e α - e β) β α]
  · have hz : pathEnd e (x - e α) [(β, true), (α, true), (β, false)] = x := by
      simp [stepTarget]
      abel
    refine ⟨pathHolonomy e U (x - e α) [(β, true), (α, true), (β, false)],
      (hrot _ β α [(β, true), (α, true), (β, false)] [(α, false)] rfl hz).trans ?_⟩
    rcases hαβ.lt_or_gt with hl | hl
    · simp [swapPlaquette, plaquetteHolonomy, swapOrientation, hl, min_eq_left hl.le,
        max_eq_right hl.le, squareHolonomy_swap e U (x - e α) α β]
    · simp [swapPlaquette, plaquetteHolonomy, swapOrientation, hl.not_gt, min_eq_right hl.le,
        max_eq_left hl.le]
  · have hz : pathEnd e (x - e β) [(β, true)] = x := by
      simp [stepTarget]
    refine ⟨pathHolonomy e U (x - e β) [(β, true)],
      (hrot _ β α [(β, true)] [(α, true), (β, false), (α, false)] rfl hz).trans ?_⟩
    rcases hαβ.lt_or_gt with hl | hl
    · simp [swapPlaquette, plaquetteHolonomy, swapOrientation, hl, min_eq_left hl.le,
        max_eq_right hl.le, squareHolonomy_swap e U (x - e β) α β]
    · simp [swapPlaquette, plaquetteHolonomy, swapOrientation, hl.not_gt, min_eq_right hl.le,
        max_eq_left hl.le]
  · refine ⟨pathHolonomy e U x [],
      (hrot x α β [] [(α, true), (β, true), (α, false), (β, false)] rfl rfl).trans ?_⟩
    rcases hαβ.lt_or_gt with hl | hl
    · simp [swapPlaquette, plaquetteHolonomy, swapOrientation, hl, min_eq_left hl.le,
        max_eq_right hl.le]
    · simp [swapPlaquette, plaquetteHolonomy, swapOrientation, hl.not_gt, min_eq_right hl.le,
        max_eq_left hl.le, squareHolonomy_swap e U x β α]

variable {A : Type*} [CStarAlgebra A]

/-- **Exchanging two steps changes the transport by one plaquette**: for unitaries of a
C⋆-algebra, exactly by the distance to `1` of the holonomy of `swapPlaquette e x s t h`. -/
theorem norm_pathHolonomy_pair_sub_eq (U : LatticeLink X ι → unitary A) (x : X)
    (s t : ι × Bool) (h : s.1 ≠ t.1) :
    ‖((pathHolonomy e U x [s, t] : unitary A) : A) - pathHolonomy e U x [t, s]‖ =
      ‖((plaquetteHolonomy e U (swapPlaquette e x s t h) : unitary A) : A) - 1‖ := by
  obtain ⟨g, hg⟩ := exists_pathHolonomy_pair_mul_inv_eq U x s t h
  rw [CStarRing.norm_coe_unitary_sub, hg, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one]
  split
  · rfl
  · exact CStarRing.norm_coe_unitary_inv_sub_one _

/-- **The transport along a word homotopy** (Codex rs67 (9.1)): if the faces of a word homotopy
`H` from `x` have holonomies within `δ` of `1`, the transports along its two ends differ by at
most `H.area * δ`. -/
theorem norm_pathHolonomy_sub_le_of_wordHomotopy {U : LatticeLink X ι → unitary A} {δ : ℝ}
    (x : X) {w w' : List (ι × Bool)} (H : WordHomotopy w w')
    (hU : ∀ p ∈ H.faces e x, ‖((plaquetteHolonomy e U p.1 : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy e U x w : unitary A) : A) - pathHolonomy e U x w'‖ ≤ H.area * δ := by
  induction H with
  | refl w => simp [WordHomotopy.area]
  | swap pre s t suf h H ih =>
    have hU₀ := hU (swapPlaquette e (pathEnd e x pre) s t h, swapOrientation s t)
      (by simp [WordHomotopy.faces])
    have ih' := ih fun p hp ↦ hU p (by simp [WordHomotopy.faces, hp])
    have hend : pathEnd e (pathEnd e x pre) [s, t] = pathEnd e (pathEnd e x pre) [t, s] :=
      pathEnd_eq_of_perm (List.Perm.swap t s []) _
    have e₁ : pathHolonomy e U x (pre ++ s :: t :: suf) = pathHolonomy e U x pre *
        pathHolonomy e U (pathEnd e x pre) [s, t] *
          pathHolonomy e U (pathEnd e (pathEnd e x pre) [s, t]) suf := by
      rw [show pre ++ s :: t :: suf = pre ++ ([s, t] ++ suf) from rfl, pathHolonomy_append,
        pathHolonomy_append, mul_assoc]
    have e₂ : pathHolonomy e U x (pre ++ t :: s :: suf) = pathHolonomy e U x pre *
        pathHolonomy e U (pathEnd e x pre) [t, s] *
          pathHolonomy e U (pathEnd e (pathEnd e x pre) [s, t]) suf := by
      rw [show pre ++ t :: s :: suf = pre ++ ([t, s] ++ suf) from rfl, pathHolonomy_append,
        pathHolonomy_append, mul_assoc, hend]
    have h₁ : ‖((pathHolonomy e U x (pre ++ s :: t :: suf) : unitary A) : A) -
        pathHolonomy e U x (pre ++ t :: s :: suf)‖ ≤ δ := by
      rw [e₁, e₂, CStarRing.norm_coe_unitary_mul_mul_sub, norm_pathHolonomy_pair_sub_eq U _ s t h]
      exact hU₀
    change _ ≤ ((H.area + 1 : ℕ) : ℝ) * δ
    calc _ ≤ ‖((pathHolonomy e U x (pre ++ s :: t :: suf) : unitary A) : A) -
            pathHolonomy e U x (pre ++ t :: s :: suf)‖ +
          ‖((pathHolonomy e U x (pre ++ t :: s :: suf) : unitary A) : A) -
            pathHolonomy e U x _‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ + H.area * δ := add_le_add h₁ ih'
      _ = ((H.area + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  | cancel pre s suf H ih =>
    rw [pathHolonomy_append_cons_cons_not]
    exact ih hU
  | expand pre s suf H ih =>
    rw [← pathHolonomy_append_cons_cons_not U x pre suf s]
    exact ih hU

/-- **The local background bound** (Codex rs78 (12), rs76 (4.3); CMP 122 (1989) 355, p. 382,
lines 787–805, reduction). Let `V″ = V′ V₀` with `V′ = 1` on the links of the root words `σ_x`,
`σ_z` from `r` to `x` and `z = x + e_μ`, and let `H` contract the fundamental loop
`σ_x (μ, +) σ_z⁻¹` with faces within `ε` of `1` for `V″`. If the background `V₀` is within `η` of
`1` on the links of the two root words and on `⟨x, μ⟩`, then
`‖V′(x, μ) - 1‖ ≤ H.area ε + (|σ_x| + |σ_z| + 1) η`: the axial-gauge value is controlled by the
faces of `H` alone (with `H.area ≤ 3 D²`, `|σ| ≤ 5 D` this is `3 D² ε + (10 D + 1) η`). -/
theorem norm_sub_one_le_of_wordHomotopy {V₀ V' : LatticeLink X ι → unitary A} {ε η : ℝ}
    {r x : X} {μ : ι} {σx σz : List (ι × Bool)} (hx : pathEnd e r σx = x)
    (hz : pathEnd e r σz = x + e μ) (hV'x : ∀ l ∈ pathLinks e r σx, V' l = 1)
    (hV'z : ∀ l ∈ pathLinks e r σz, V' l = 1)
    (H : WordHomotopy (σx ++ (μ, true) :: FreeGroup.invRev σz) [])
    (hε : ∀ p ∈ H.faces e r,
      ‖((plaquetteHolonomy e (fun l ↦ V' l * V₀ l) p.1 : unitary A) : A) - 1‖ ≤ ε)
    (hηx : ∀ l ∈ pathLinks e r σx, ‖((V₀ l : unitary A) : A) - 1‖ ≤ η)
    (hηz : ∀ l ∈ pathLinks e r σz, ‖((V₀ l : unitary A) : A) - 1‖ ≤ η)
    (hη : ‖((V₀ ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ η) :
    ‖((V' ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ H.area * ε + (σx.length + σz.length + 1) * η := by
  set ax := pathHolonomy e V₀ r σx
  set az := pathHolonomy e V₀ r σz
  have hax : pathHolonomy e (fun l ↦ V' l * V₀ l) r σx = ax :=
    pathHolonomy_congr fun l hl ↦ by simp [hV'x l hl]
  have haz : pathHolonomy e (fun l ↦ V' l * V₀ l) r σz = az :=
    pathHolonomy_congr fun l hl ↦ by simp [hV'z l hl]
  have hloop : pathHolonomy e (fun l ↦ V' l * V₀ l) r (σx ++ (μ, true) :: FreeGroup.invRev σz) =
      ax * (V' ⟨x, μ⟩ * V₀ ⟨x, μ⟩) * az⁻¹ := by
    rw [pathHolonomy_append, pathHolonomy_cons, hax, hx]
    have hend : stepTarget e x (μ, true) = pathEnd e r σz := by simp [stepTarget, hz]
    rw [hend, pathHolonomy_invRev, haz]
    simp [stepTransport, mul_assoc]
  have hW := norm_pathHolonomy_sub_le_of_wordHomotopy (U := fun l ↦ V' l * V₀ l) r H hε
  rw [hloop, pathHolonomy_nil, OneMemClass.coe_one] at hW
  have hV : V' ⟨x, μ⟩ = ax⁻¹ * (ax * (V' ⟨x, μ⟩ * V₀ ⟨x, μ⟩) * az⁻¹) * (az * (V₀ ⟨x, μ⟩)⁻¹) := by
    group
  have h1 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le ax⁻¹
    (ax * (V' ⟨x, μ⟩ * V₀ ⟨x, μ⟩) * az⁻¹) (az * (V₀ ⟨x, μ⟩)⁻¹)
  have h2 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le az 1 (V₀ ⟨x, μ⟩)⁻¹
  rw [mul_one] at h2
  rw [CStarRing.norm_coe_unitary_inv_sub_one] at h1 h2
  have hfx : ‖(ax : A) - 1‖ ≤ σx.length * η := norm_pathHolonomy_sub_one_le hηx
  have hfz : ‖(az : A) - 1‖ ≤ σz.length * η := norm_pathHolonomy_sub_one_le hηz
  rw [← hV] at h1
  simp only [OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h2
  calc ‖((V' ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ σx.length * η + H.area * ε + (σz.length * η + η) := by
        linarith
    _ = H.area * ε + (σx.length + σz.length + 1) * η := by ring

end Holonomy

end LatticeGauge
