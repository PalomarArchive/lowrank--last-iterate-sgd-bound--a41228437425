module

public import LastIterate.Lower.EarlySeparation

/-!
# Uniform upper bound for the later clock and planes

At large separations the step of the smoothed clock has nonpositive
product with the target. At short separations the velocity bound suffices.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n s t : ℕ} {a b c : ℝ} {p : Params}

theorem A_mono (hn : 3 ≤ n) (hM : 0 < M n) (hp : Bounded p) (ha : 0 < a) (hab : a ≤ b) :
    A p n a ≤ A p n b := by
  have hd (x : ℝ) (hx : 0 < x) := A_deriv hn hM hp hx
  have hh : MonotoneOn (A p n) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hx' : 0 < x := interior_subset hx
    have hw : 0 < W n x := (weight_bounds hn _).1
    have ha' : 0 ≤ A p n x := Real.sqrt_nonneg _
    rw [(hd x hx').deriv]
    positivity
  exact hh ha (ha.trans_le hab) hab

theorem late_far (hn : 3 ≤ n) (hM : 0 < M n) (hp : Bounded p)
    (ha : 1 < a) (hN : log b ≤ L n)
    (hc : a ≤ c) (hu : c ≤ a+1) (hd : 4 ≤ log b - log a) :
    pairing (fun j ↦ latePath p n c j - latePath p n a j) (latePath p n b) ≤ 0 := by
  have ha0 := zero_lt_one.trans ha
  have hcl := Real.log_le_log ha0 hc
  have he := smooth_order (Real.log_pos ha).le hcl hN
    (by linarith only [log_shift ha.le, hd, Real.log_le_log (ha0.trans_le hc) hu])
  have hv := smooth_separate (Real.log_pos ha).le hN (by linarith only [hd])
  have hpv := hv.trans (show -exp (-(log b-log a)/4) / 80 ≤ 0 by
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity))
  have hh : 0 ≤ A p n b := Real.sqrt_nonneg _
  have hh' : 0 ≤ A p n c := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg hh' hh)
  have h2 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right
    (A_mono hn hM hp ha0 hc) hh) hpv
  change pairing (fun j ↦ A p n c * smoothPath n (log c) j -
    A p n a * smoothPath n (log a) j) (fun j ↦ A p n b * smoothPath n (log b) j) ≤ 0
  rw [pairing_sub, pairing_scale, pairing_scale, sub_nonpos]
  exact h1.trans h2

theorem exp_two_le : exp 2 ≤ 16 := by
  have he : exp (1/2) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 4
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  exact hh

theorem late_pair (hn : 3 ≤ n) (hp : Bounded p)
    (ha : 1 < a) (hb : 1 < b) (hN : log b ≤ L n)
    (hc : a < c) (hm : c ≤ M n) (hu : c ≤ a+1) :
    pairing (fun j ↦ latePath p n c j - latePath p n a j) (latePath p n b) ≤
      240 * dim n := by
  have ha0 := zero_lt_one.trans ha
  have hb0 := zero_lt_one.trans hb
  have hM : 0 < M n := by exact_mod_cast (ha0.trans hc).trans_le hm
  rcases le_or_gt 4 (log b - log a) with hd | hd
  · exact (late_far hn hM hp ha hN hc.le hu hd).trans (by positivity)
  have hv : √b / √a ≤ 16 := by
    rw [root_ratio ha0 hb0]
    exact (Real.exp_le_exp.mpr (by linarith only [hd] :
      (log b - log a)/2 ≤ 2)).trans exp_two_le
  have he (j : Fin (dim n)) :
      (latePath p n c j - latePath p n a j) * latePath p n b j ≤ 240 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul (late_step_norm hn hp ha hc hm hu j) (latePath_le hn hp hb j)
      (abs_nonneg _) (by positivity)).trans
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [hv]
  apply (sum_le_sum (s := univ) fun j _ ↦ he j).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
theorem Mature.late_cross (h : Mature p n) (hp : Allowed p) (ht : t < n) (hs : s < n) :
    cross (lateClock p n) t s ≤ 255 * dim n := by
  obtain ⟨hl, hu⟩ := min_time n t (M n)
  rcases hl.eq_or_lt with he | he
  · simp only [cross, lateClock, he, sub_self, zero_mul, sum_const_zero]
    positivity
  have hr : r n (t+1) < M n := by
    by_contra! hh
    rw [min_eq_right hh] at he
    exact not_lt_of_ge (min_le_right _ _) he
  have hv : 1 < (pad n:ℝ) := by exact_mod_cast h.padding
  have hm := (hv.trans_le (pad_le_time ht)).trans hr
  have ha := lt_min (hv.trans_le (pad_le_time ht)) hm
  have hb := lt_min (hv.trans_le (pad_le_time hs)) hm
  have hN := (Real.log_le_log (zero_lt_one.trans hb) (min_le_left _ _)).trans (h.time_L hs)
  have hx := late_pair h.horizon hp.toBounded ha hb hN he (min_le_right _ _) hu
  have hh : (∑ j, (lateClock p n t j - lateClock p n (t+1) j) * lateClock p n (s+1) j) ≤
      240 * dim n := by
    simp only [lateClock, ← mul_sub, mul_mul_mul_comm (√p.σ) _ (√p.σ),
      Real.mul_self_sqrt hp.sigma.1, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left hx hp.sigma.1).trans
      (mul_le_of_le_one_left (by positivity) hp.sigma.2)
  have hq := sum_le_sum (s := univ) (fun j _ ↦ h.late_self hp ht j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hq
  simp only [cross, mul_sub, sum_sub_distrib]
  linarith only [hh,hq]

theorem Mature.plane_cross (h : Mature p n) (hp : Allowed p) (ht : t < n) (hs : s < n) :
    cross (fun j a ↦ plane p n j a.1 a.2) (ι := Fin (count n) × Bool) t s ≤
      16 * count n := by
  have he (i : Fin (count n) × Bool) :
      (plane p n t i.1 i.2 - plane p n (t+1) i.1 i.2) *
      (plane p n (s+1) i.1 i.2 - plane p n (t+1) i.1 i.2) ≤ 8 := by
    rw [mul_sub]
    linarith only [(abs_le.mp (h.plane_product hp ht hs i.1 i.2)).2, h.plane_self hp ht i.1 i.2]
  apply (sum_le_sum (s := univ) fun i _ ↦ he i).trans
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end LastIterate.Lower.Construction
