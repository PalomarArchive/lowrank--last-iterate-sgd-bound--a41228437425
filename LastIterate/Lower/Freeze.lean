module

public import LastIterate.Lower.Interval

/-!
# Freezing the first profile and removing the geometric floor

The difference of two target profiles cancels their floors. The entire
discrepancy in the source coefficients has total variation at most three
times the floor amplitude, independently of the number of ages.
-/

@[expose] public section

namespace LastIterate.Lower

open Finset Real

namespace Blocks

variable {a b n t s : ℕ} {B : Blocks a b}

/-- Cost of the actual signals, holding the source profile fixed across the step. -/
noncomputable def frozenCost (B : Blocks a b) (i : Fin a) (t s : ℕ) :=
  Record.frozen (B.signal i (t+1)) (B.signal i (s+1)) t -
  Record.frozen (B.signal i (t+1)) (B.signal i (t+1)) t

theorem delta_error {x : Record.Array2} {τ q : ℝ} (hτ : 0 ≤ τ)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (j : ℕ)
    (hh : |x t j - x (t+1) j| ≤ τ * (1-q)^2 * q^j / 2) :
    |Record.delta (Record.floorProfile x τ q) t j - (x (t+1) j - x (t+1) (j+1))| ≤
      2 * τ * (q^j - q^(j+1)) := by
  have h1 := sub_nonneg.mpr hq.2
  have h2 := hq.1
  have hu : τ * (1-q)^2 * q^j ≤ τ * (1-q) * q^j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one h1 (by linarith only [h2]) (by decide : 2 ≠ 0)) hτ) (by positivity)
  have hp : 0 ≤ τ * (1-q) * q^j := by positivity
  rw [Record.delta, Record.floorProfile, Record.floorProfile, pow_succ]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1, hu, hp],
    by linarith only [(abs_le.mp hh).2, hu, hp]⟩

theorem freeze {i : Fin a} {D : ℝ} (ht : 0 ≤ B.τ)
    (hq : B.q ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ j, |B.signal i t j - B.signal i (t+1) j| ≤
      B.τ * (1-B.q)^2 * B.q^j / 2)
    (hd : ∀ j, |B.signal i (s+1) j - B.signal i (t+1) j| ≤ D) :
    |B.cost i t s - B.frozenCost i t s| ≤ 3 * B.τ * D := by
  let x := B.signal i
  let y := fun j ↦ x (s+1) j - x (t+1) j
  let e := fun j ↦ Record.delta (B.age i) t j - (x (t+1) j - x (t+1) (j+1))
  have hD := (abs_nonneg _).trans (hd 0)
  have he : B.cost i t s - B.frozenCost i t s =
      -B.τ * y 0 + ∑ j ∈ range t, e j * y (j+1) := by
    simp only [cost, frozenCost, Record.frozen, y, e, x, age, Record.floorProfile,
      add_sub_add_right_eq_sub, pow_zero, mul_one, mul_sub, sub_mul, sum_sub_distrib]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_neg, abs_of_nonneg ht]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hd 0) ht) (abs_sum_le_sum_abs _ _))
  have hg (j : ℕ) (_ : j ∈ range t) :
      |e j * y (j+1)| ≤ 2 * B.τ * (B.q^j - B.q^(j+1)) * D := by
    rw [abs_mul]
    have hu : |e j| ≤ 2 * B.τ * (B.q^j - B.q^(j+1)) := delta_error ht hq j (hh j)
    exact mul_le_mul hu (hd _) (abs_nonneg _) ((abs_nonneg _).trans hu)
  apply le_trans (add_le_add_right (sum_le_sum hg) _)
  rw [← sum_mul, ← mul_sum, sum_range_sub', pow_zero]
  have hh' := hq.1
  linarith only [show 0 ≤ B.τ * B.q^t * D by positivity]

end Blocks

namespace Construction

variable {p : Params} {n s t : ℕ}

noncomputable def spanLog (n s t : ℕ) :=
  min 1 |log (r n (s+1)) - log (r n (t+1))|

theorem spanLog_nonneg (n s t : ℕ) : 0 ≤ spanLog n s t :=
  le_min zero_le_one (abs_nonneg _)

theorem spanLog_symm (n s t : ℕ) : spanLog n s t = spanLog n t s := by
  rw [spanLog, spanLog, abs_sub_comm]

theorem interval_change {f : ℕ → ℝ} {u : ℝ} (ht : t ≤ n) (hst : s ≤ t)
    (hu : ∀ j < n, |f j - f (j+1)| ≤ u) :
    |f s - f t| ≤ u * ((t:ℝ) - s) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [Nat.cast_succ]
    apply (abs_sub_le (f s) (f j) (f (j+1))).trans
    apply (add_le_add (ih (by omega)) (hu j ht)).trans
    exact le_of_eq (by ring)

theorem steps_log (hn : 0 < n) (ht : t < n) (hst : s ≤ t) :
    (t:ℝ) - s ≤ N n * spanLog n s t := by
  have ha := zero_lt_one.trans_le (r_ge hn ht)
  have he := time_antitone n (Nat.succ_le_succ hst)
  have hy := sub_nonneg.mpr (Real.log_le_log ha he)
  rw [spanLog, abs_of_nonneg hy, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  rw [show (t:ℝ)-s = r n (s+1) - r n (t+1) by unfold r; push_cast; ring]
  have hb : r n (s+1) ≤ N n := sub_le_self _ (Nat.cast_nonneg _)
  refine le_min ?_ ((log_distance ha (ha.trans_le he)).trans (mul_le_mul_of_nonneg_right hb hy))
  rw [mul_one]
  exact (sub_le_self _ ha.le).trans hb

noncomputable def motion (n : ℕ) := 10000 * (stages n:ℝ)^5 * step n * N n

theorem Mature.signal_change (h : Mature p n) (hp : Allowed p) (i : Fin (count n+3))
    (ht : t < n) (hs : s < n) (j : ℕ) :
    |signals p n i (s+1) j - signals p n i (t+1) j| ≤ motion n * spanLog n s t := by
  have hu (u : ℕ) (hu : u < n) :
      |signals p n i u j - signals p n i (u+1) j| ≤ 10000 * (stages n:ℝ)^5 * step n := by
    have hv := q_bounds (wmax_ge h.many)
    have hd := step_nonneg n
    exact (h.rate_change hp h.wide i u hu j).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hv.1 hv.2))
  have hv {u v : ℕ} (hv : v < n) (huv : u ≤ v) :
      |signals p n i (u+1) j - signals p n i (v+1) j| ≤ motion n * spanLog n u v := by
    have he := interval_change (f := fun l ↦ signals p n i l j) hv (Nat.succ_le_succ huv) hu
    have hd := step_nonneg n
    rw [Nat.cast_succ, Nat.cast_succ, add_sub_add_right_eq_sub] at he
    rw [motion, mul_assoc _ (N n:ℝ)]
    exact he.trans (mul_le_mul_of_nonneg_left (steps_log h.pos hv huv) (by positivity))
  rcases le_total s t with hst | hst
  · exact hv ht hst
  rw [abs_sub_comm, spanLog_symm]
  exact hv hs hst

theorem Mature.freeze_sum (h : Mature p n) (hp : Allowed p) (ht : t < n) (hs : s < n) :
    |∑ i, (data p n).cost i t s - ∑ i, (data p n).frozenCost i t s| ≤
      ((count n:ℝ)+3) * (3 * floorCoeff n * motion n) * spanLog n s t := by
  have hl := local_of_slowChange hp.toValid h.horizon h.many (h.slowChange hp h.wide)
  have he (i : Fin (count n+3)) (_ : i ∈ univ) :
      |(data p n).cost i t s - (data p n).frozenCost i t s| ≤
      3 * floorCoeff n * (motion n * spanLog n s t) :=
    Blocks.freeze hl.τ_nonneg ⟨hl.q_nonneg, hl.q_le⟩ (hl.slow i t ht)
      (h.signal_change hp i ht hs)
  apply (sum_change he).trans
  rw [card_univ, Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

end Construction

end LastIterate.Lower
