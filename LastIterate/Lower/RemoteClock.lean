module

public import LastIterate.Lower.ClockRadius

/-!
# Exponential gain on backward comparisons of the smoothed path
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {a b : ℝ}

theorem Mature.remote_product (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (hb : 1 < b)
    (hN : log b ≤ L n) (hd : 4 ≤ log b - log a) :
    pairing (fun j ↦ latePath p n (a+1) j - latePath p n a j) (latePath p n b) ≤
      -(p.ρ * W n a * exp ((log b-log a)/8) / 640) := by
  have ha' := zero_lt_one.trans ha
  have hab := (Real.log_le_log_iff ha' (zero_lt_one.trans hb)).mp
    (by linarith only [hd] : log a ≤ log b)
  have he := smooth_order (Real.log_pos ha).le
    (Real.log_le_log ha' (lt_add_one a).le) hN (by linarith only [hd,log_shift ha.le])
  have hv := smooth_separate (Real.log_pos ha).le hN (by linarith only [hd])
  have hf := mul_le_mul_of_nonneg_left he (mul_nonneg (A_nonneg p n (a+1)) (A_nonneg p n b))
  have hg := mul_le_mul_of_nonneg_left hv (mul_nonneg (sub_nonneg.mpr
    (A_mono h.horizon h.M_pos hp.toBounded ha' (lt_add_one a).le)) (A_nonneg p n b))
  have hx := mul_le_mul (h.A_step hp ha.le) (h.A_grows hp ha' hab)
    (mul_nonneg (Real.exp_pos _).le (A_nonneg p n a))
    (sub_nonneg.mpr (A_mono h.horizon h.M_pos hp.toBounded ha' (lt_add_one a).le))
  have hy := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(log b-log a)/4)).le
  have hh : A p n a / a / 8 * (exp (3*(log b-log a)/8) * A p n a) *
      exp (-(log b-log a)/4) = p.ρ * W n a * exp ((log b-log a)/8) / 8 := by
    rw [← h.A_self hp ha',show exp ((log b-log a)/8) =
      exp (3*(log b-log a)/8) * exp (-(log b-log a)/4) by rw [← Real.exp_add]; ring_nf]
    ring
  rw [hh] at hy
  change pairing (fun j ↦ A p n (a+1) * smoothPath n (log (a+1)) j -
    A p n a * smoothPath n (log a) j) (fun j ↦ A p n b * smoothPath n (log b) j) ≤ _
  rw [pairing_sub, pairing_scale, pairing_scale]
  linarith only [hf,hg,hy]

theorem pairing_sub_right {ι : Type} [Fintype ι] (f g k : ι → ℝ) :
    pairing f (fun i ↦ g i - k i) = pairing f g - pairing f k := by
  simp only [pairing,mul_sub,sum_sub_distrib]

theorem Mature.product_bound (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (hb : 1 < b)
    (hd : log b - log a ≤ 4) :
    smoothProduct p n a b (a+1) ≤ 1275 * p.ρ * W n a := by
  have ha' := zero_lt_one.trans ha
  have hh : A p n b ≤ 16 * A p n a := by
    rcases le_total b a with he | he
    · linarith only [A_mono h.horizon h.M_pos hp.toBounded (zero_lt_one.trans hb) he,
        A_nonneg p n a]
    apply (h.A_ratio hp ha' he).trans
    exact mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr (by linarith only [hd] : (log b-log a)/2 ≤ 2)).trans exp_two_le)
      (A_nonneg p n a)
  have he := mul_le_mul_of_nonneg_left hh (div_nonneg (A_nonneg p n a) ha'.le)
  rw [smoothProduct,pairing_sub_right]
  linarith only [(abs_le.mp (h.clock_product hp ha hb)).2,
    (abs_le.mp (h.clock_product hp ha ha)).1,he,h.A_self hp ha']

theorem Mature.back_product (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (hb : 1 < b)
    (hN : log b ≤ L n) :
    smoothProduct p n a b (a+1) ≤ p.ρ * W n a * (1300 - exp ((log b-log a)/8)/640) := by
  have hr := mul_nonneg hp.rho.1 (show 0 ≤ W n a from (weight_bounds h.horizon _).1.le)
  rcases le_total (log b - log a) 4 with hd | hd
  · have he := (Real.exp_le_exp.mpr (by linarith only [hd] : (log b-log a)/8 ≤ 2)).trans exp_two_le
    linarith only [h.product_bound hp ha hb hd,hr,mul_le_mul_of_nonneg_left he hr]
  rw [smoothProduct,pairing_sub_right]
  linarith only [h.remote_product hp ha hb hN hd, (abs_le.mp (h.clock_product hp ha ha)).1,
    h.A_self hp (zero_lt_one.trans ha),hr]

end LastIterate.Lower.Construction
