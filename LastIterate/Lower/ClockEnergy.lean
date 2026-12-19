module

public import LastIterate.Lower.ClockTime

/-!
# Integrated energy at the scale of the late weight
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {a b x : ℝ}

open MeasureTheory

theorem mass_derivative (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (weightMass n 0) (weight n x) x :=
  intervalIntegral.integral_hasDerivAt_right ((weight_cont hn).intervalIntegrable _ _)
    (weight_cont hn).stronglyMeasurable.stronglyMeasurableAtFilter (weight_cont hn).continuousAt

theorem Mature.log_mass (h : Mature p n) (hx : 0 < x) :
    HasDerivAt (fun u ↦ -weightMass n 0 (log (M n) - log u)) (W n x / x) x := by
  have he := ((mass_derivative h.horizon (log (M n) - log x)).comp x
    ((Real.hasDerivAt_log hx.ne').const_sub (log (M n)))).neg
  convert he using 1
  · rfl
  rw [W,Real.log_div (zero_lt_one.trans h.M_large).ne' hx.ne']
  ring

theorem Mature.integrated_weight (h : Mature p n) (ht : t ≤ n) (hs : s ≤ n) :
    (∫ x in clockTime n s..clockTime n t, W n x / x) = weightMass n (y n t) (y n s) := by
  have ha := h.clock_gt ht
  have hb := h.clock_gt hs
  have he : ContinuousOn (fun x ↦ W n x / x) (Set.uIcc (clockTime n s) (clockTime n t)) := by
    intro x hx
    have hh := zero_lt_one.trans (above_one hb ha hx)
    exact ((W_deriv h.horizon h.M_pos hh).continuousAt.div
      continuousAt_id hh.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ h.log_mass (zero_lt_one.trans (above_one hb ha hx))) he.intervalIntegrable,
    h.clock_log ht,h.clock_log hs,sub_sub_cancel,sub_sub_cancel,neg_sub_neg,weightMass,weightMass,
    intervalIntegral.integral_interval_sub_left ((weight_cont h.horizon).intervalIntegrable _ _)
      ((weight_cont h.horizon).intervalIntegrable _ _)]
  rfl

theorem Mature.forward_energy (h : Mature p n) (hp : Allowed p)
    (ht : t ≤ n) (hs : s ≤ n) (he : y n t ≤ y n s) :
    -(225 * p.ρ * weightMass n (y n t) (y n s)) ≤
      ∫ x in clockTime n t..clockTime n s, energy p n x := by
  have ha := h.clock_gt ht
  have hb := h.clock_gt hs
  have hh : clockTime n s ≤ clockTime n t := by
    rw [← Real.log_le_log_iff (zero_lt_one.trans hb) (zero_lt_one.trans ha),h.clock_log ht,
      h.clock_log hs]
    exact sub_le_sub_left he _
  have hc : ContinuousOn (fun x ↦ 225 * p.ρ * (W n x / x))
      (Set.uIcc (clockTime n s) (clockTime n t)) := by
    intro x hx
    have hx' := zero_lt_one.trans (above_one hb ha hx)
    exact (continuousAt_const.mul ((W_deriv h.horizon h.M_pos hx').continuousAt.div
      continuousAt_id hx'.ne')).continuousWithinAt
  rw [intervalIntegral.integral_symm, neg_le_neg_iff, ← h.integrated_weight ht hs,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hh (h.energy_int hp hb ha) hc.intervalIntegrable
    (fun _ hx ↦ h.energy_bound hp (hb.trans_le hx.1))

theorem Mature.backward_energy (h : Mature p n) (ht : t ≤ n) (hs : s ≤ n) (he : y n s ≤ y n t) :
    0 ≤ ∫ x in clockTime n t..clockTime n s, energy p n x := by
  apply intervalIntegral.integral_nonneg_of_forall _ (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← Real.log_le_log_iff (zero_lt_one.trans (h.clock_gt ht))
    (zero_lt_one.trans (h.clock_gt hs)),h.clock_log ht,h.clock_log hs]
  exact sub_le_sub_left he _

end LastIterate.Lower.Construction
