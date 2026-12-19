module

public import LastIterate.Lower.Envelope
public import Mathlib.Data.Fintype.List

/-!
# From finite histories to last-iterate population risk

The same component must work at every query with its label. The table only specifies
post-update positions and one scalar per depth. We interpolate once per label and prove
the population bound for each ordered injection, including a full permutation.
-/

@[expose] public section

namespace LastIterate.Lower

open Finset
open scoped RealInnerProductSpace

variable {d n T : ℕ}

abbrev Word (n : ℕ) := List (Fin n)

/-- Valid prefixes just before a query to label `i`. -/
def Fresh (T : ℕ) (i : Fin n) (w : Word n) : Prop := w.Nodup ∧ i ∉ w ∧ w.length < T

/-- The three scalar inequalities on the prescribed histories. -/
structure Compatible (T : ℕ) (y : Word n → State d) (θ : ℕ → ℝ) : Prop where
  nonneg : ∀ (i : Fin n) w, Fresh T i w → 0 ≤ θ (w.length + 1)
  origin : ∀ i w, Fresh T i w →
    θ (w.length + 1) ≤ ⟪y w - y (w ++ [i]), y (w ++ [i])⟫
  pair : ∀ i w v, Fresh T i w → Fresh T i v →
    θ (w.length + 1) + ⟪y w - y (w ++ [i]), y (v ++ [i]) - y (w ++ [i])⟫ ≤
      θ (v.length + 1)

/-- Exact queries to a single family of fixed functions, including queries in
histories other than the sampled one. -/
def Realizes (T : ℕ) (y : Word n → State d) (θ : ℕ → ℝ) (F : Fin n → Component d) : Prop :=
  ∀ i w, Fresh T i w → (F i).g (y w) = y w - y (w ++ [i]) ∧
    (F i).f (y w) = θ (w.length + 1) + ‖y w - y (w ++ [i])‖ ^ 2 / 2

variable {y : Word n → State d} {θ : ℕ → ℝ} {F : Fin n → Component d}

/-- Finite interpolation simultaneously over all histories. -/
theorem Compatible.realize (h : Compatible T y θ) (hT : 0 < T) :
    ∃ F, Realizes T y θ F := by
  classical
  have each (i : Fin n) : ∃ f : Component d, ∀ w, Fresh T i w →
      f.g (y w) = y w - y (w ++ [i]) ∧
        f.f (y w) = θ (w.length + 1) + ‖y w - y (w ++ [i])‖ ^ 2 / 2 := by
    let I := {w : {l : Word n // l.Nodup} // i ∉ w.val ∧ w.val.length < T}
    have : Nonempty I := ⟨⟨⟨[], by simp⟩, by simp [hT]⟩⟩
    let L := fun j : I ↦ j.val.val
    have ok (j : I) : Fresh T i (L j) := ⟨j.val.property, j.property⟩
    obtain ⟨f, hf⟩ := interpolate (fun j ↦ y (L j)) (fun j ↦ y (L j ++ [i]))
      (fun j ↦ θ ((L j).length + 1)) (fun j ↦ h.nonneg _ _ (ok j))
      (fun j ↦ h.origin _ _ (ok j)) (fun j k ↦ h.pair _ _ _ (ok j) (ok k))
    exact ⟨f, fun w hw ↦ hf ⟨⟨w, hw.1⟩, hw.2⟩⟩
  choose F hF using each
  exact ⟨F, hF⟩

/-- Apply the component steps at unit step size starting from any state. -/
noncomputable def walk (F : Fin n → Component d) (x : State d) (w : Word n) : State d :=
  w.foldl (fun u i ↦ u - (F i).g u) x

theorem Realizes.walk_eq (h : Realizes T y θ F) (w : Word n) (hw : w.Nodup)
    (hl : w.length ≤ T) : walk F (y []) w = y w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    have hw' := List.nodup_append.mp hw
    simp only [List.length_append, List.length_singleton] at hl
    have hi : i ∉ w := fun hx ↦ hw'.2.2 _ hx _ (by simp) rfl
    have hq := (h i w ⟨hw'.1, hi, hl⟩).1
    rw [walk, List.foldl_append]
    change walk F (y []) w - (F i).g (walk F (y []) w) = _
    rw [ih hw'.1 (by omega), hq, sub_sub_cancel]

theorem Component.strong (f : Component d) : SmoothInterpolation f.f f.g 1 :=
  smoothInterpolation_of_convex_smooth one_pos f.grad f.convex
    (fun x y ↦ by simpa using f.smooth x y)

theorem walk_contract (F : Fin n → Component d) (x z : State d) (w : Word n) :
    ‖walk F x w - walk F z w‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  induction w generalizing x z with
  | nil => exact le_rfl
  | cons i w ih =>
    exact (ih (x - (F i).g x) (z - (F i).g z)).trans
      (nonexpansive_step (F i).strong one_pos (by norm_num) _ _)

/-- The sum of squared perturbations from omitting each visited label is at most
the squared initial radius. The residual squared radius is retained. -/
theorem deletion_energy (F : Fin n → Component d) (x : State d) (w : Word n) (hw : w.Nodup) :
    (∑ i ∈ w.toFinset, ‖walk F x w - walk F x (w.erase i)‖ ^ 2) +
      ‖walk F x w‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction w generalizing x with
  | nil => simp [walk]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.nodup_cons.mp hw
    have hmem : i ∉ w.toFinset := by simpa using hi
    let z := x - (F i).g x
    have hb := firm_step (F i).strong one_pos x 0
    rw [(F i).stationary, sub_zero, sub_zero, sub_zero] at hb
    norm_num at hb
    have hsum :
        (∑ j ∈ w.toFinset, ‖walk F x (i :: w) - walk F x ((i :: w).erase j)‖ ^ 2) =
        ∑ j ∈ w.toFinset, ‖walk F z w - walk F z (w.erase j)‖ ^ 2 := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := fun he ↦ hmem (he.symm ▸ hj)
      rw [List.erase_cons_tail (by simpa using hij : ¬(i == j) = true)]
      rfl
    have hd := walk_contract F z x w
    rw [show z - x = -(F i).g x by unfold z; abel, norm_neg] at hd
    rw [List.toFinset_cons, sum_insert hmem, List.erase_cons_head, hsum]
    change ‖walk F z w - walk F x w‖ ^ 2 + _ + ‖walk F z w‖ ^ 2 ≤ _
    change ‖z‖ ^ 2 + ‖(F i).g x‖ ^ 2 ≤ _ at hb
    linarith [ih z hw]

/-- At a specified query, the loss at any other point is bounded from below by
the prescribed height minus half the squared displacement. -/
theorem Realizes.compare (h : Realizes T y θ F) (i : Fin n) (v : Word n)
    (hv : Fresh T i v) (x : State d) :
    θ (v.length + 1) ≤ (F i).f x + ‖x - y v‖ ^ 2 / 2 := by
  obtain ⟨hg, hf⟩ := h i v hv
  have hc := convex_first_order (F i).grad (F i).convex (y v) x
  rw [hg, hf] at hc
  have hn := sq_nonneg ‖(y v - y (v ++ [i])) + (x - y v)‖
  rw [norm_add_sq_real] at hn
  linarith

/-- Deterministic population transfer, valid also for a strict prefix of a pass.
Only the visited labels are charged. -/
theorem Realizes.population (h : Realizes T y θ F) (w : Word n) (hw : w.Nodup)
    (hl : w.length = T) :
    T * θ T - ‖y []‖ ^ 2 / 2 ≤ ∑ i, (F i).f (walk F (y []) w) := by
  let x := walk F (y []) w
  let D := fun i ↦ ‖x - walk F (y []) (w.erase i)‖ ^ 2
  have hD : ∑ i ∈ w.toFinset, D i ≤ ‖y []‖ ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (deletion_energy F (y []) w hw)
  have hi (i : Fin n) (hi : i ∈ w.toFinset) : θ T ≤ (F i).f x + D i / 2 := by
    have hm := List.mem_toFinset.mp hi
    have hp : 0 < w.length := List.length_pos_of_mem hm
    have he := List.length_erase_of_mem hm
    have hv : Fresh T i (w.erase i) := ⟨hw.erase _, hw.not_mem_erase, by omega⟩
    have hh := h.compare i _ hv x
    rw [show (w.erase i).length + 1 = T by omega,
      ← h.walk_eq _ hv.1 hv.2.2.le] at hh
    exact hh
  have hs := sum_le_sum hi
  rw [sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup hw, hl, sum_add_distrib,
    ← sum_div] at hs
  have hsub : ∑ i ∈ w.toFinset, (F i).f x ≤ ∑ i, (F i).f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ (F i).nonneg x)
  change _ ≤ ∑ i, (F i).f x
  linarith

end LastIterate.Lower
