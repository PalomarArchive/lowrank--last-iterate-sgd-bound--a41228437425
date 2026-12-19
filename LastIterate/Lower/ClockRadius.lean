module

public import LastIterate.Lower.ClockEnergy

/-!
# Monotonicity and exponential growth of the smooth clock radius
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {p : Params} {a b c x : ℝ}

theorem A_nonneg (p : Params) (n : ℕ) (x : ℝ) : 0 ≤ A p n x := sqrt_nonneg _

theorem Mature.W_anti (h : Mature p n) (ha : 0 < a) (hab : a ≤ b) : W n b ≤ W n a := by
  have hm := zero_lt_one.trans h.M_large
  rw [W,W,Real.log_div hm.ne' (ha.trans_le hab).ne',Real.log_div hm.ne' ha.ne']
  exact weight_mono h.horizon (sub_le_sub_left (Real.log_le_log ha hab) _)

theorem Mature.W_ratio (h : Mature p n) (ha : 0 < a) (hab : a ≤ b) :
    W n a ≤ exp ((log b-log a)/8) * W n b := by
  have hm := zero_lt_one.trans h.M_large
  rw [W,W,Real.log_div hm.ne' ha.ne',Real.log_div hm.ne' (ha.trans_le hab).ne']
  have he := weight_ratio h.horizon (sub_le_sub_left (Real.log_le_log ha hab) (log (M n)))
  rwa [sub_sub_sub_cancel_left] at he

theorem Mature.A_ratio (h : Mature p n) (hp : Allowed p) (ha : 0 < a) (hab : a ≤ b) :
    A p n b ≤ exp ((log b-log a)/2) * A p n a := by
  have hb := ha.trans_le hab
  have hw : 0 ≤ W n a := (weight_bounds h.horizon _).1.le
  have hr := hp.rho.1
  rw [← root_ratio ha hb,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have ha' := A_nonneg p n a
  have hb' := A_nonneg p n b
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,h.radius_sq hp hb,h.radius_sq hp ha,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  linarith only [mul_le_mul_of_nonneg_left (h.W_anti ha hab)
    (show 0 ≤ p.ρ*b*a by positivity)]

theorem Mature.A_grows (h : Mature p n) (hp : Allowed p) (ha : 0 < a) (hab : a ≤ b) :
    exp (3*(log b-log a)/8) * A p n a ≤ A p n b := by
  have hb := ha.trans_le hab
  have hd := sub_nonneg.mpr (Real.log_le_log ha hab)
  have hw : 0 ≤ W n b := (weight_bounds h.horizon _).1.le
  have hr := hp.rho.1
  have hh := (h.W_ratio ha hab).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show (log b-log a)/8 ≤ (log b-log a)/4 by linarith only [hd])) hw)
  have he : exp (3*(log b-log a)/8)^2 * exp ((log b-log a)/4) * a = b := by
    rw [sq,← Real.exp_add,← Real.exp_add,show 3*(log b-log a)/8 + 3*(log b-log a)/8 +
      (log b-log a)/4 = log b-log a by ring,Real.exp_sub,Real.exp_log ha,Real.exp_log hb,
      div_mul_cancel₀ _ ha.ne']
  have hv := A_nonneg p n a
  apply (sq_le_sq₀ (by positivity) (A_nonneg _ _ _)).mp
  rw [mul_pow,h.radius_sq hp ha,h.radius_sq hp hb]
  linarith only [mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ exp (3*(log b-log a)/8)^2 * p.ρ*a),
    congrArg (fun z ↦ p.ρ * z * W n b) he]

theorem Mature.A_speed (h : Mature p n) (hp : Allowed p) (ha : 0 < a) (hab : a ≤ b) :
    A p n b / b ≤ A p n a / a := by
  have hb := ha.trans_le hab
  have he : exp ((log b-log a)/2) ≤ b/a := by
    rw [← Real.exp_log (by positivity : 0 < b/a), Real.log_div hb.ne' ha.ne']
    exact Real.exp_le_exp.mpr (by linarith only [Real.log_le_log ha hab])
  have hh := (h.A_ratio hp ha hab).trans (mul_le_mul_of_nonneg_right he (A_nonneg p n a))
  rw [div_mul_eq_mul_div,le_div_iff₀ ha] at hh
  rw [div_le_div_iff₀ hb ha]
  linarith only [hh]


theorem Mature.A_step (h : Mature p n) (hp : Allowed p) (ha : 1 ≤ a) :
    A p n a / a / 8 ≤ A p n (a+1) - A p n a := by
  have ha' := zero_lt_one.trans_le ha
  have hf (x : ℝ) (hx : a ≤ x) := A_deriv h.horizon h.M_pos hp.toBounded (ha'.trans_le hx)
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (A p n) (lt_add_one a)
    (fun x hx ↦ (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x hx.1.le).differentiableAt.differentiableWithinAt)
  rw [(hf _ hx.1.le).deriv,add_sub_cancel_left,div_one] at he
  have hx' := ha'.trans hx.1
  have hh : A p n a / a ≤ 2 * (A p n x / x) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ha' hx']
    linarith only [mul_le_mul_of_nonneg_left (show x ≤ 2*a by linarith only [hx.2,ha])
      (A_nonneg p n a),mul_le_mul_of_nonneg_right
      (A_mono h.horizon h.M_pos hp.toBounded ha' hx.1.le) ha'.le]
  have hw : 0 ≤ W n x := (weight_bounds h.horizon _).1.le
  have hv := div_nonneg (A_nonneg p n x) hx'.le
  linarith only [hh,he,hv,mul_nonneg hw hv]

theorem Mature.step_velocity (h : Mature p n) (hp : Allowed p) (ha : 1 < a)
    (j : Fin (dim n)) :
    ∃ x ∈ Set.Ioo a (a+1), latePath p n (a+1) j - latePath p n a j = velocity p n x j := by
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (fun u ↦ latePath p n u j) (lt_add_one a)
    (fun _ hu ↦ (h.late_deriv hp (ha.trans_le hu.1) j).continuousAt.continuousWithinAt)
    (fun _ hu ↦ (h.late_deriv hp (ha.trans hu.1) j).differentiableAt.differentiableWithinAt)
  rw [add_sub_cancel_left,div_one] at he
  exact ⟨x,hx,he.symm⟩

theorem Mature.clock_product (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (hb : 1 < b) :
    |pairing (fun j ↦ latePath p n (a+1) j - latePath p n a j) (latePath p n b)| ≤
      75 * (A p n a / a) * A p n b := by
  have ha' := zero_lt_one.trans ha
  have he (j : Fin (dim n)) (_ : j ∈ univ) :
      |(latePath p n (a+1) j - latePath p n a j) * latePath p n b j| ≤
        15 * (A p n a / a) * A p n b * |smoothPath n (log b) j| := by
    obtain ⟨x,hx,he⟩ := h.step_velocity hp ha j
    have hh := (h.velocity_bound hp (ha.trans hx.1) j).trans
      (mul_le_mul_of_nonneg_left (h.A_speed hp ha' hx.1.le) (by norm_num))
    rw [he, abs_mul, show latePath p n b j = A p n b * smoothPath n (log b) j from rfl,
      abs_mul,abs_of_nonneg (A_nonneg p n b),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (A_nonneg p n b))
      (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  have hv := mul_nonneg (div_nonneg (A_nonneg p n a) ha'.le) (A_nonneg p n b)
  linarith only [mul_le_mul_of_nonneg_left (smooth_l1 n (Real.log_pos hb).le) hv]

theorem Mature.A_self (h : Mature p n) (hp : Allowed p) (ha : 0 < a) :
    A p n a / a * A p n a = p.ρ * W n a := by
  rw [div_mul_eq_mul_div,← sq,h.radius_sq hp ha]
  field_simp

end LastIterate.Lower.Construction
