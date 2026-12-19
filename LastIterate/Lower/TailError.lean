module

public import LastIterate.Lower.FreezeBound

/-!
# Truncation of a finite age record

For a source beyond the cutoff there are at least two disjoint strings of
floor(n/8) earlier positions. A geometric sum on each string bounds the tail
by the inverse product of the padding and the minimum width.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {p : Params} {n t s : ℕ}

theorem Mature.first_half (h : Mature p n) (ht : cutoff n ≤ t) :
    2 * (n / 8) ≤ t := by
  have hm := h.many
  have hu : 2 ≤ (stages n)^(100*stages n) :=
    hm.trans (Nat.le_self_pow (by omega) _)
  have hv := (Nat.mul_le_mul_right (M₀ n) hu).trans
    (Nat.mul_div_le (N n) ((stages n)^(100*stages n)))
  have hw : n ≤ N n := Nat.le_add_right _ _
  have hn := h.horizon
  unfold cutoff at ht
  omega

theorem geo_bound {a : ℝ} (ha : 1 ≤ a) (k : ℕ) : k * Q a ^ k ≤ a := by
  have hq := q_bounds ha
  have ha' := zero_lt_one.trans_le ha
  have hu : (k:ℝ) * Q a^k ≤ ∑ j ∈ range k, Q a^j := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (s := range k) (fun j hj ↦ pow_le_pow_of_le_one hq.1 hq.2 (mem_range.mp hj).le)
  apply hu.trans
  have h1 : Q a ≠ 1 := (sub_lt_self (1:ℝ) (by positivity : 0 < 1/a)).ne
  rw [geom_sum_eq h1, show Q a - 1 = -(1/a) by unfold Q; ring,
    div_neg, neg_div', div_div_eq_mul_div, div_one]
  exact mul_le_of_le_one_left ha'.le (by linarith only [pow_nonneg hq.1 k])

theorem Mature.tail_size (h : Mature p n) :
    wmax n ^ 2 * (wmin n * pad n) ≤ ((n / 8 : ℕ):ℝ)^2 := by
  have hm := h.many
  have hm' : 0 < stages n := by omega
  have hn : 256 * ((stages n^(2700*stages n))^2 * stages n^(2400*stages n)) ≤ n := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 8))
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact (Nat.pow_le_pow_right hm' (by omega)).trans (stages_lower h.pos)
  have hh : 16 ≤ n := (show 16 ≤ stages n ^ 4 from Nat.pow_le_pow_left hm 4).trans
    ((Nat.pow_le_pow_right hm' (by omega)).trans (stages_lower h.pos))
  have hp : n ≤ 16 * (n / 8) := by omega
  have hu := Nat.mul_le_mul hn (pad_le h.pos)
  have hv := hu.trans (Nat.mul_le_mul hp hp)
  unfold wmax wmin
  norm_cast
  rw [sq]
  nlinarith only [hv]

theorem Mature.geometric_tail (h : Mature p n) (ht : cutoff n ≤ t) :
    Construction.tail n t ≤ step n / wmin n := by
  have hm := h.many
  have hk : 0 < n / 8 := by
    have hh : 8 ≤ n := (show 8 ≤ stages n ^ 3 from Nat.pow_le_pow_left hm 3).trans
      ((Nat.pow_le_pow_right (by omega : 0 < stages n) (by omega)).trans (stages_lower h.pos))
    omega
  have hw := zero_lt_one.trans_le (wmin_ge hm)
  have hp := pad_pos h.pos
  have hq := q_bounds (wmax_ge hm)
  apply (pow_le_pow_of_le_one hq.1 hq.2 (h.first_half ht)).trans
  rw [mul_comm 2, pow_mul, step, ← div_mul_eq_div_div, div_eq_mul_inv, one_mul]
  have hh := pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (geo_bound (wmax_ge hm) (n/8)) 2
  rw [mul_pow] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n/8:ℕ):ℝ)^2)
  apply hh.trans
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm (pad n:ℝ)]
  exact h.tail_size

theorem geometric_close {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (t : ℕ) :
    |Record.geometric (Q a) (Q b) t - (-a / (a+b-1))| ≤ Q a ^ t := by
  have ha' := zero_lt_one.trans ha
  have hq := q_bounds ha.le
  have hr := q_bounds hb.le
  have h1 : Q a * Q b < 1 := (mul_le_of_le_one_right hq.1 hr.2).trans_lt
    (sub_lt_self _ (by positivity : 0 < 1/a))
  have hh := sub_pos.mpr h1
  have hu := sub_nonneg.mpr hq.2
  have hv := hq.1
  have hw := hr.1
  rw [Record.geometric_eq h1.ne, show -(1-Q b)/(1-Q a*Q b) = -a/(a+b-1)
    from Record.width_kernel ha hb, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (by positivity), div_le_iff₀ hh]
  exact mul_le_mul (by linarith only [hr.2] : (1-Q a)*Q b ≤ 1-Q a*Q b)
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hq.1 hr.2) t)
    (by positivity) hh.le |>.trans (mul_comm _ _).le

noncomputable def correction (a b : ℝ) := a / (a+b) * (1 / (a+b-1))

theorem correction_eq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    -a / (a+b-1) = -a / (a+b) - correction a b := by
  have h1 : 0 < a+b := by linarith
  have h2 : 0 < a+b-1 := by linarith
  unfold correction
  field_simp
  ring

theorem correction_le {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    |correction a b| ≤ 1 / a := by
  have h0 := zero_lt_one.trans ha
  have h1 : 0 < a+b := by linarith
  have h2 : a ≤ a+b-1 := by linarith
  have h3 := h0.trans_le h2
  rw [correction, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity)
    ((div_le_one h1).mpr (by linarith : a ≤ a+b))).trans (one_div_le_one_div_of_le h0 h2)

private theorem fraction_diff {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : 0 < d) (hc : d < c + d) (h : b ≤ d) :
    |a/(c+b) - a/(c+d)| ≤ a/(c+b) * (log d - log b) := by
  have hc' : 0 < c := by linarith
  have h1 : 0 < c+b := by positivity
  have h2 : 0 < c+d := by positivity
  have he : a/(c+b) - a/(c+d) = a/(c+b) * ((d-b)/(c+d)) := by field_simp; ring
  rw [he, abs_of_nonneg (mul_nonneg (by positivity)
    (div_nonneg (sub_nonneg.mpr h) h2.le))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ h2, mul_comm]
  exact (log_distance hb hd).trans
    (mul_le_mul_of_nonneg_right hc.le (sub_nonneg.mpr (Real.log_le_log hb h)))

private theorem correction_mono_bound {a b d : ℝ}
    (ha : 1 < a) (hb : 1 < b) (h : b ≤ d) :
    |correction a b - correction a d| ≤ 2 * (1/a) * |log b - log d| := by
  have ha' := zero_lt_one.trans ha
  have hb' := zero_lt_one.trans hb
  have hd' := hb'.trans_le h
  have hv := sub_nonneg.mpr (Real.log_le_log hb' h)
  have h1 : |a/(a+b)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have h2 : |1/(a+d-1)| ≤ 1/a := by
    have hu : a ≤ a+d-1 := by linarith
    have := ha'.trans_le hu
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le ha' hu
  have h3 := fraction_diff (a := (1:ℝ)) zero_le_one hb' hd'
    (by linarith : d < a-1+d) h
  rw [show a-1+b = a+b-1 by ring, show a-1+d = a+d-1 by ring] at h3
  have h4 := fraction_diff ha'.le hb' hd' (by linarith : d < a+d) h
  apply (product_change h1 h2 h3 h4).trans
  rw [abs_sub_comm, abs_of_nonneg hv]
  linarith only [mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le ha' (by linarith : a ≤ a+b-1)) hv,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans h1) hv) (by positivity : 0 ≤ 1/a)]

theorem correction_lip {a b d : ℝ} (ha : 1 < a) (hb : 1 < b) (hd : 1 < d) :
    |correction a b - correction a d| ≤ 2 * (1/a) * |log b - log d| := by
  rcases le_total b d with h | h
  · exact correction_mono_bound ha hb h
  rw [abs_sub_comm, abs_sub_comm (log b)]
  exact correction_mono_bound ha hd h

end LastIterate.Lower.Construction
