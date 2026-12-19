module

public import LastIterate.Lower.PathDistance

/-!
# The early clock at the scale of the interpolation slack
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {a b c x : ℝ}

theorem raw_product (ha : 1 ≤ a) (hc : a ≤ c) (hu : c ≤ a+1)
    {v : Fin (dim n) → ℝ} (hv : (∑ j, |v j|) ≤ √a * x) :
    |pairing (fun j ↦ rawPath n c j - rawPath n a j) v| ≤ 3 * x := by
  have h0 := zero_lt_one.trans_le ha
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h0)
  rw [← abs_of_nonneg (sqrt_nonneg a), ← abs_mul, abs_of_nonneg (sqrt_nonneg a),
    pairing, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (j : Fin (dim n)) (_ : j ∈ univ) :
      |(rawPath n c j - rawPath n a j) * v j * √a| ≤ 3 * |v j| := by
    rw [mul_right_comm, abs_mul]
    exact mul_le_mul_of_nonneg_right (path_step n ha hc hu j) (abs_nonneg _)
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  linarith only [hv]

theorem Mature.early_eq (h : Mature p n) (hp : Allowed p)
    (ht : cutoff n ≤ t) (hs : cutoff n ≤ s) :
    cross (earlyClock p n) t s = p.γ / L n *
      pairing (fun j ↦ rawPath n (min (r n t) (M₀ n)) j - rawPath n (r n (t+1)) j)
        (fun j ↦ rawPath n (r n (s+1)) j - rawPath n (r n (t+1)) j) := by
  have hq : 0 ≤ p.γ / L n := div_nonneg hp.gamma.1 (zero_le_one.trans (log_ge h.horizon))
  have he (u : ℕ) (j : Fin (dim n)) :
      earlyClock p n u j = √(p.γ / L n) * rawPath n (min (r n u) (M₀ n)) j := by
    rw [earlyClock, rawPath, mul_assoc]
  simp only [cross, he, min_eq_left (h.after ht), min_eq_left (h.after hs),
    ← mul_sub, mul_mul_mul_comm (√(p.γ / L n)) _ (√(p.γ / L n)), Real.mul_self_sqrt hq,
    ← mul_sum, pairing]

theorem Mature.early_close (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hs : s < n) (hc : cutoff n ≤ t) (hd : cutoff n ≤ s)
    (hu : log (r n (s+1)) - log (r n (t+1)) ≤ 4) :
    cross (earlyClock p n) t s ≤ p.γ / L n *
      (270 * min 1 |log (r n (s+1)) - log (r n (t+1))|) := by
  have hh := min_time n t (M₀ n)
  rw [min_eq_left (h.after hc)] at hh
  rw [h.early_eq hp hc hd]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hp.gamma.1 (zero_le_one.trans (log_ge h.horizon)))
  have hr := raw_distance n (r_ge h.pos ht) (r_ge h.pos hs) hu
  rw [mul_comm 90, mul_assoc] at hr
  exact (le_abs_self _).trans ((raw_product (r_ge h.pos ht) hh.1 hh.2
    (v := fun j ↦ rawPath n (r n (s+1)) j - rawPath n (r n (t+1)) j) hr).trans
    (le_of_eq (by ring)))

theorem raw_cross_far (ha : 1 ≤ a) (hb : 0 < b) (hN : log b ≤ L n)
    (hd : 3 ≤ log b - log a) :
    pairing (fun j ↦ rawPath n (a+1) j - rawPath n a j)
      (fun j ↦ rawPath n b j - rawPath n a j) ≤ 15 - exp ((log b-log a)/4)/120 := by
  have he : ∑ j, |rawPath n a j| ≤ √a * 5 := by
    simp only [rawPath, abs_mul, abs_of_nonneg (sqrt_nonneg a), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (path_l1 n (Real.log_nonneg ha)) (sqrt_nonneg a)
  have hh := (abs_le.mp (raw_product ha (le_add_of_nonneg_right zero_le_one) le_rfl he)).1
  have hf := raw_far ha hb hN hd
  unfold pairing at *
  simp only [mul_sub, sum_sub_distrib]
  linarith only [hh,hf]

theorem Mature.early_long (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hs : s < n) (hc : cutoff n ≤ t) (hd : cutoff n ≤ s)
    (hu : 3 ≤ log (r n (s+1)) - log (r n (t+1))) :
    cross (earlyClock p n) t s ≤ p.γ / L n *
      (15 - exp ((log (r n (s+1)) - log (r n (t+1)))/4)/120) := by
  have ha := r_ge h.pos ht
  have hb := zero_lt_one.trans_le (r_ge h.pos hs)
  have hv : r n (t+1) < r n (s+1) :=
    (Real.log_lt_log_iff (zero_lt_one.trans_le ha) hb).mp (by linarith only [hu])
  have hh : s+1 ≤ t := by
    by_contra! he
    exact hv.not_ge (time_antitone n (Nat.succ_le_succ (by omega : t ≤ s)))
  have hm := (time_antitone n hh).trans (h.after hd)
  rw [h.early_eq hp hc hd, min_eq_left hm, r_step n t]
  exact mul_le_mul_of_nonneg_left (raw_cross_far ha hb (h.time_L hs) hu)
    (div_nonneg hp.gamma.1 (zero_le_one.trans (log_ge h.horizon)))

end LastIterate.Lower.Construction
