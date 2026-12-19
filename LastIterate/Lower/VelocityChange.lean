module

public import LastIterate.Lower.Direction

/-!
# Variation of the velocity on a short logarithmic interval
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {p : Params} {a b x y d : ℝ}

theorem Mature.speed_lip (h : Mature p n) (hp : Allowed p) (ha : 0 < a) (he : a ≤ b) :
    |A p n a / a - A p n b / b| ≤ A p n a / a * (log b - log a) := by
  have hb := ha.trans_le he
  rw [abs_of_nonneg (sub_nonneg.mpr (h.A_speed hp ha he))]
  apply le_of_mul_le_mul_right _ hb
  rw [sub_mul,div_mul_cancel₀ _ hb.ne',mul_right_comm (A p n a/a) (log b-log a)]
  have hh := mul_le_mul_of_nonneg_left (log_distance ha hb) (div_nonneg (A_nonneg p n a) ha.le)
  rw [mul_sub,div_mul_cancel₀ _ ha.ne',← mul_assoc] at hh
  linarith only [hh,A_mono h.horizon h.M_pos hp.toBounded ha he]

theorem Mature.velocity_lip (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (he : a ≤ b)
    (j : Fin (dim n)) :
    |velocity p n a j - velocity p n b j| ≤ 10 * (A p n a / a) * (log b-log a) := by
  have hb := ha.trans_le he
  have ha' := zero_lt_one.trans ha
  have hu := h.direction_lip ha he j
  rw [abs_sub_comm] at hu
  rw [h.velocity_eq hp ha,h.velocity_eq hp hb]
  apply (product_change (abs_of_nonneg (div_nonneg (A_nonneg p n a) ha'.le)).le
    (direction_bound h.horizon hb j) hu (h.speed_lip hp ha' he)).trans
  exact le_of_eq (by ring)

theorem close_time (ha : 0 < a) (hx : 0 < x) (he : log x - log a ≤ 1) : x ≤ 16*a := by
  have hh := (Real.exp_le_exp.mpr (by linarith only [he] : log x - log a ≤ 2)).trans exp_two_le
  rwa [Real.exp_sub,Real.exp_log hx,Real.exp_log ha,div_le_iff₀ ha] at hh

theorem Mature.speed_near (h : Mature p n) (hp : Allowed p) (ha : 0 < a) (hx : 0 < x)
    (he : log a - log x ≤ 1) : A p n x / x ≤ 16 * (A p n a / a) := by
  rcases le_total a x with hu | hu
  · linarith only [h.A_speed hp ha hu,div_nonneg (A_nonneg p n a) ha.le]
  rw [← mul_div_assoc,div_le_div_iff₀ hx ha]
  linarith only [mul_le_mul_of_nonneg_left (close_time hx ha he) (A_nonneg p n x),
    mul_le_mul_of_nonneg_right (A_mono h.horizon h.M_pos hp.toBounded hx hu) hx.le]

theorem Mature.velocity_near (h : Mature p n) (hp : Allowed p) (ha : 0 < a)
    (hx : 1 < x) (hy : 1 < y) (hd : d ≤ 1)
    (hu : |log x - log a| ≤ d) (hv : |log y - log a| ≤ d) (j : Fin (dim n)) :
    |velocity p n x j - velocity p n y j| ≤ 320 * (A p n a / a) * d := by
  have h0 := (abs_nonneg _).trans hu
  have hh {u v : ℝ} (h1 : 1 < u) (h2 : u ≤ v)
      (h3 : |log u - log a| ≤ d) (h4 : |log v - log a| ≤ d) :
      |velocity p n u j - velocity p n v j| ≤ 320 * (A p n a / a) * d := by
    apply (h.velocity_lip hp h1 h2 j).trans
    have h1' := zero_lt_one.trans h1
    have h5 : log v - log u ≤ 2*d := by linarith only [abs_le.mp h3,abs_le.mp h4]
    have h6 := h.speed_near hp ha h1' (by linarith only [hd,abs_le.mp h3])
    linarith only [mul_le_mul_of_nonneg_left h5 (div_nonneg (A_nonneg p n u) h1'.le),
      mul_le_mul_of_nonneg_right h6 h0]
  rcases le_total x y with he | he
  · exact hh hx he hu hv
  rw [abs_sub_comm]
  exact hh hy he hv hu

theorem log_between (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIcc a b) :
    |log x - log a| ≤ |log b-log a| := by
  rcases Set.mem_uIcc.mp hx with he | he
  · have h1 := Real.log_le_log ha he.1
    have h2 := Real.log_le_log (ha.trans_le he.1) he.2
    exact abs_le.mpr ⟨by linarith only [h1,abs_nonneg (log b-log a)],
      by linarith only [h2,le_abs_self (log b-log a)]⟩
  have h1 := Real.log_le_log hb he.1
  have h2 := Real.log_le_log (hb.trans_le he.1) he.2
  exact abs_le.mpr ⟨by linarith only [h1,neg_le_abs (log b-log a)],
    by linarith only [h2,abs_nonneg (log b-log a)]⟩

end LastIterate.Lower.Construction
