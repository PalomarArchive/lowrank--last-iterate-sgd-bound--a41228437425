module

public import LastIterate.Lower.VelocityChange

/-!
# An integral formula with the actual finite step subtracted
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n : ℕ} {a b x : ℝ}

open MeasureTheory

noncomputable def clockRemainder (p : Params) (n : ℕ) (a x : ℝ) :=
  energy p n x - ∑ j, (latePath p n (a+1) j - latePath p n a j) * velocity p n x j

theorem Mature.remainder_integral (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (hb : 1 < b) :
    (∫ x in a..b, clockRemainder p n a x) =
    (∫ x in a..b, energy p n x) - smoothProduct p n a b (a+1) := by
  let delta (j : Fin (dim n)) := latePath p n (a+1) j - latePath p n a j
  have hc (j : Fin (dim n)) : ContinuousOn (fun x ↦ velocity p n x j) (Set.uIcc a b) :=
    fun _ hx ↦ (h.velocity_cont hp (above_one ha hb hx) j).continuousWithinAt
  have hh (j : Fin (dim n)) (_ : j ∈ univ) :
      ContinuousOn (fun x ↦ delta j * velocity p n x j) (Set.uIcc a b) :=
    continuousOn_const.mul (hc j)
  have hi := (continuousOn_finsetSum univ hh).intervalIntegrable (μ := volume)
  unfold clockRemainder
  rw [intervalIntegral.integral_sub (h.energy_int hp ha hb) hi,
    intervalIntegral.integral_finsetSum (fun j hj ↦ (hh j hj).intervalIntegrable)]
  apply congrArg (fun v ↦ (∫ x in a..b, energy p n x) - v)
  rw [smoothProduct,pairing]
  apply sum_congr rfl
  intro j _
  have he (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun u ↦ latePath p n u j) (velocity p n x j) x := by
    have hx' := above_one ha hb hx
    rw [h.velocity_eq hp hx']
    exact h.late_deriv hp hx' j
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt he (hc j).intervalIntegrable]

theorem short_length (ha : 0 < a) (hb : 0 < b) (hd : |log b-log a| ≤ 1) :
    |b-a| ≤ 16*a * |log b-log a| := by
  rcases le_total a b with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha he))]
    exact (log_distance ha hb).trans (mul_le_mul_of_nonneg_right
      (close_time ha hb ((le_abs_self _).trans hd)) (sub_nonneg.mpr (Real.log_le_log ha he)))
  rw [abs_sub_comm,abs_sub_comm (log b),abs_of_nonneg (sub_nonneg.mpr he),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb he))]
  exact (log_distance hb ha).trans (mul_le_mul_of_nonneg_right (by linarith only [ha])
    (sub_nonneg.mpr (Real.log_le_log hb he)))

theorem log_unit (ha : 0 < a) (hb : 0 < b) (he : a+1 ≤ b ∨ b+1 ≤ a)
    (hx : x ∈ Set.Ioo a (a+1)) : |log x-log a| ≤ |log b-log a| := by
  rcases he with he | he
  · exact log_between ha hb (Set.mem_uIcc.mpr (.inl ⟨hx.1.le,hx.2.le.trans he⟩))
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hx.1.le))]
  apply le_of_mul_le_mul_left _ ha
  linarith only [log_step ha hx.1.le hx.2.le,he,log_distance hb ha,
    mul_le_mul_of_nonneg_left (neg_le_abs (log b-log a)) ha.le]

theorem Mature.remainder_point (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (hb : 1 < b)
    (hd : |log b-log a| ≤ 1) (he : a+1 ≤ b ∨ b+1 ≤ a) (hx : x ∈ Set.uIcc a b) :
    |clockRemainder p n a x| ≤ 76800 * (A p n a / a)^2 * |log b-log a| := by
  have ha' := zero_lt_one.trans ha
  have hb' := zero_lt_one.trans hb
  have hx' := above_one ha hb hx
  have hu := log_between ha' hb' hx
  have hv := h.speed_near hp ha' (zero_lt_one.trans hx')
    (by linarith only [abs_le.mp hu,hd])
  let B' := 320 * (A p n a / a) * |log b-log a|
  have hh (j : Fin (dim n)) (_ : j ∈ univ) :
      |velocity p n x j ^ 2 - (latePath p n (a+1) j - latePath p n a j) * velocity p n x j| ≤
      B' * |velocity p n x j| := by
    obtain ⟨u,hu',hg⟩ := h.step_velocity hp ha j
    rw [hg,sq,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (h.velocity_near hp ha' hx' (ha.trans hu'.1) hd hu (log_unit ha' hb' he hu') j)
      (abs_nonneg _)
  rw [clockRemainder,energy,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hh).trans
  rw [← mul_sum]
  have hz := A_nonneg p n a
  have hm : 0 ≤ B' := by unfold B'; positivity
  have h1 := mul_le_mul_of_nonneg_left (h.velocity_sum hp hx') hm
  have h2 := mul_le_mul_of_nonneg_left hv hm
  unfold B' at *
  linarith only [h1,h2]

end LastIterate.Lower.Construction
