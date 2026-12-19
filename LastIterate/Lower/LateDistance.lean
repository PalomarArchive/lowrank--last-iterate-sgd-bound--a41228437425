module

public import LastIterate.Lower.DriftIntegral

/-!
# Distances on the clipped late interval and the active fast ramps
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params}

noncomputable def lateDistance (n t s : ℕ) := |y n (s+1) - y n (t+1)|

theorem y_nonneg (n t : ℕ) : 0 ≤ y n t := le_max_right _ _

theorem Mature.lateDistance_le (h : Mature p n) (ht : t < n) (hs : s < n) :
    lateDistance n t s ≤ distance n t s := by
  rw [lateDistance,h.y_eq hs,h.y_eq ht,distance]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_right]

theorem Mature.lateDistance_eq (h : Mature p n) (ht : t < n) (hs : s < n)
    (ha : 0 < y n (t+1)) (hb : 0 < y n (s+1)) :
    lateDistance n t s = distance n t s := by
  rw [h.y_eq ht] at ha
  rw [h.y_eq hs] at hb
  rw [lateDistance,h.y_eq hs,h.y_eq ht,max_eq_left (le_of_not_gt fun e ↦
    hb.not_ge (max_le e.le le_rfl)),max_eq_left (le_of_not_gt fun e ↦
    ha.not_ge (max_le e.le le_rfl)),sub_sub_sub_cancel_right,distance]

theorem Mature.y_reached (h : Mature p n) (ht : t < n) (hs : s < n) (he : reached n t s) :
    stages n * B n ≤ max (y n (t+1)) (y n (s+1)) := by
  have hh : 4 ≤ (stages n:ℝ) * B n := by
    linarith only [mul_le_mul_of_nonneg_left h.wide (Nat.cast_nonneg (α := ℝ) (stages n)),h.big]
  unfold reached at he
  rw [h.y_eq ht,h.y_eq hs]
  rcases le_max_iff.mp he with ha | ha
  · exact le_max_of_le_left (le_max_of_le_left (by linarith only [h.M_depth.2,ha,hh]))
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [h.M_depth.2,ha,hh]))

theorem Mature.fast_cap (h : Mature p n) (ht : t < n) (hs : s < n) :
    fastBudget n t s ≤ (min (lateDistance n t s) (B n))^2 := by
  have hb := B_pos h.many
  unfold fastBudget
  split_ifs with he
  · change reached n t s at he
    rw [costCap]
    rcases le_total (B n) (lateDistance n t s) with hh | hh
    · rw [min_eq_right hh]
      exact min_le_right _ _
    rw [min_eq_left hh]
    unfold lateDistance at hh
    have hg : B n < max (y n (t+1)) (y n (s+1)) := by
      linarith only [h.y_reached ht hs he,hb,mul_le_mul_of_nonneg_right h.big hb.le]
    have ha : 0 < y n (t+1) := by
      by_contra! ha
      exact hg.not_ge (max_le (ha.trans hb.le)
        (by linarith only [ha,(abs_le.mp hh).2]))
    have hc : 0 < y n (s+1) := by
      by_contra! hc
      exact hg.not_ge (max_le (by linarith only [hc,(abs_le.mp hh).1])
        (hc.trans hb.le))
    rw [h.lateDistance_eq ht hs ha hc,distance,sq_abs]
    exact min_le_left _ _
  exact sq_nonneg _

theorem Mature.lam_full (h : Mature p n) (he : 4 * stages n * B n ≤ ξ n t) :
    lam n t = 1 := by
  rw [lam,clip]
  apply min_eq_left
  apply le_max_of_le_right
  rw [le_div_iff₀ (zero_lt_one.trans_le h.stretch)]
  linarith only [he]

theorem Mature.back_full (h : Mature p n) (ht : t < n) (he : 0 < y n (t+1))
    (hd : ξ n (t+1) - ξ n (s+1) < B n) :
    lam n (t+1) = 1 ∧ lam n (s+1) = 1 := by
  rw [h.y_eq ht] at he
  have hg := lt_max_iff.mp he |>.resolve_right (lt_irrefl _)
  have hb := mul_le_mul_of_nonneg_right h.one_le (B_pos h.many).le
  exact ⟨h.lam_full (by linarith only [h.stretch,h.M_depth.1,hg]),
    h.lam_full (by linarith only [h.stretch,h.M_depth.1,hg,hb,hd])⟩

end LastIterate.Lower.Construction
