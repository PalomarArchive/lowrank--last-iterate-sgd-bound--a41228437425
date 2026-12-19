module

public import LastIterate.Lower.LossBand

/-!
# Uniform forward, backward and local bounds for the total radial loss
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ} {a b U : ℝ}

theorem mass_extended (hn : 3 ≤ n) (he : 1 ≤ b-a) :
    weightMass n (a-2) (b+2) ≤ 11 * weightMass n a b := by
  have hh : a ≤ b := by linarith only [he]
  have h1 : weight n a ≤ weightMass n a b :=
    (le_mul_of_one_le_right (weight_bounds hn a).1.le he).trans (mass_bounds hn hh).1
  have h2 : weight n b ≤ 2 * weightMass n a b := by
    have hu := (mass_bounds hn (show b-1 ≤ b by linarith)).1
    rw [sub_sub_cancel] at hu
    linarith only [hu,weight_close hn (by linarith : b ≤ b-1+4),mass_append hn a (b-1) b,
      mass_pos hn (by linarith only [he] : a ≤ b-1)]
  linarith only [h1,h2,mass_append hn (a-2) a b,mass_append hn (a-2) b (b+2),
    mass_right hn (by linarith : a-2 ≤ a),mass_right hn (by linarith : b ≤ b+2),
    weight_close hn (by linarith : b+2 ≤ b+4)]

theorem Mature.charges_bound (h : Mature p n) (w : Window n t s) :
    charges n t s ≤ 24 * weightMass n (y n (t+1)-2) (max (y n (t+1)) (y n (s+1))+2) := by
  rw [show (24:ℝ) = 4*6 by norm_num]
  apply h.sum_band (by linarith only [le_max_left (y n (t+1)) (y n (s+1))]) (by norm_num)
  intro i hi
  obtain ⟨ha,hb⟩ := h.loss_band w i hi
  refine ⟨by linarith only [ha],hb,?_⟩
  rw [charge,mul_comm]
  exact mul_le_mul_of_nonneg_right (loss_bound (arg_pos w.ht i).le (arg_pos w.hs i).le)
    (h.weight_i i).1.le

theorem Mature.charges_forward (h : Mature p n) (w : Window n t s)
    (he : 1 ≤ y n (s+1) - y n (t+1)) : charges n t s ≤ 264 * massAt n t s := by
  have hh := h.charges_bound w
  rw [max_eq_right (by linarith only [he] : y n (t+1) ≤ y n (s+1))] at hh
  unfold massAt
  linarith only [hh,mass_extended h.horizon he]

theorem Mature.charges_backward (h : Mature p n) (w : Window n t s)
    (he : y n (s+1) < y n (t+1)) : charges n t s ≤ 264 * sourceWeight n t := by
  have hh := h.charges_bound w
  rw [max_eq_left he.le] at hh
  let a := y n (t+1)
  change _ ≤ 264 * weight n a
  change _ ≤ 24 * weightMass n (a-2) (a+2) at hh
  linarith only [hh,mass_right h.horizon (by linarith : a-2 ≤ a+2),
    weight_close h.horizon (by linarith : a+2 ≤ a+4),(weight_bounds h.horizon a).1]

noncomputable def bandCost (U : ℝ) := 20000 * exp ((U+2)/8) * (U+4)

theorem bandCost_pos (hu : 4 ≤ U) : 0 < bandCost U := by
  have h0 : 0 < U := by linarith only [hu]
  unfold bandCost
  positivity

theorem Mature.charges_near (h : Mature p n) (w : Window n t s) (hu : 4 ≤ U)
    (hd : lateDistance n t s ≤ U) :
    charges n t s ≤ bandCost U * sourceWeight n t * (min 1 (distance n t s))^2 := by
  let a := y n (t+1)
  let b := a + (U+2)
  let d := min 1 (distance n t s)
  have h0 : 0 ≤ U := by linarith only [hu]
  have hh : a-2 ≤ b := by unfold b; linarith only [h0]
  have he : charges n t s ≤ 4*(5000*d^2) * weightMass n (a-2) b := by
    apply h.sum_band hh (by positivity)
    intro i hi
    obtain ⟨ha,hb⟩ := h.loss_band w i hi
    refine ⟨by unfold a; linarith only [ha],?_,?_⟩
    · apply hb.trans
      unfold b a
      rw [← add_assoc]
      unfold lateDistance at hd
      exact add_le_add_left (max_le (by linarith only [h0])
        (by linarith only [abs_le.mp hd])) _
    rw [charge,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (h.weight_i i).1.le
    unfold d
    rw [h.distance_log w]
    exact loss_distance (zero_lt_one.trans_le (r_ge h.pos w.ht))
      (zero_lt_one.trans_le (r_ge h.pos w.hs)) (freq_pos i)
  have hv : weightMass n (a-2) b ≤ (exp ((U+2)/8) * weight n a) * (U+4) := by
    apply (mass_right h.horizon hh).trans
    rw [show b-(a-2) = U+4 by unfold b; ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hx := weight_ratio h.horizon (show a ≤ b by unfold b; linarith only [h0])
    rwa [show b-a = U+2 by unfold b; ring] at hx
  change _ ≤ bandCost U * weight n a * d^2
  unfold bandCost
  linarith only [he,mul_le_mul_of_nonneg_right hv (sq_nonneg d)]

end LastIterate.Lower.Construction
