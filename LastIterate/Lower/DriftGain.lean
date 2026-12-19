module

public import LastIterate.Lower.LateDistance

/-!
# Directed estimates for the drifting record
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {a b d : ℝ}

theorem Mature.mass_gain (h : Mature p n) (hd : 1 ≤ b-a) :
    weightMass n a b ≤ 1152 * cubicGain (B n) (drift n b - drift n a) := by
  have hh : a ≤ b := by linarith only [hd]
  have hu := sub_nonneg.mpr (drift_mono h.horizon hh)
  have he := (cubic_bounds (B_pos h.many) hu).1
  rcases le_total ((drift n b - drift n a)^2) (B n^2) with hl | hl
  · rw [min_eq_left hl] at he
    linarith only [he,mass_le_cubic h.horizon hd]
  rw [min_eq_right hl] at he
  linarith only [he,hu,mass_le_drift h.horizon hh,
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h.width_ge) hu]

theorem Mature.last_drift (h : Mature p n) (ha : a ≤ b-d) (hu : 0 ≤ d)
    (hb : stages n * B n ≤ b) (hd : d ≤ B n) :
    d/2 ≤ drift n b - drift n a := by
  have hh := mul_le_mul_of_nonneg_right h.big (B_pos h.many).le
  have he := h.weight_high (by linarith only [hh,hb,hd,B_pos h.many] :
    stages n * B n / 2 ≤ b-d)
  have hf := (drift_bounds h.horizon (show b-d ≤ b by linarith only [hu])).1
  rw [sub_sub_cancel] at hf
  linarith only [hf,drift_mono h.horizon ha,mul_le_mul_of_nonneg_right
    (he.trans (weight_le_root h.horizon _)) hu]

theorem Mature.square_gain (h : Mature p n) (hd : 1 ≤ b-a) (hb : stages n * B n ≤ b) :
    (min (b-a) (B n))^2 ≤ 2304 * cubicGain (B n) (drift n b - drift n a) := by
  let u := min (b-a) (B n)
  have hu : 1 ≤ u := le_min hd h.width_ge
  have hv : u ≤ B n := min_le_right _ _
  have he := h.last_drift (by linarith only [show u ≤ b-a from min_le_left _ _] : a ≤ b-u)
    (by linarith only [hu]) hb hv
  have hy := (cubic_bounds (B_pos h.many) (by linarith only [he,hu] :
    0 ≤ drift n b - drift n a)).1
  have hq : (u/2)^2 ≤ min ((drift n b - drift n a)^2) (B n^2) :=
    le_min (pow_le_pow_left₀ (by linarith only [hu]) he 2)
      (pow_le_pow_left₀ (by linarith only [hu]) (by linarith only [hu,hv]) 2)
  have hx := mul_le_mul (show 1/2 ≤ drift n b - drift n a by linarith only [hu,he])
    hq (sq_nonneg _) (by linarith only [hu,he])
  change u^2 ≤ _
  linarith only [hx,hy]

theorem Mature.drift_floor (h : Mature p n) (hp : Allowed p)
    (hd : y n (t+1) ≤ y n (s+1)) :
    p.η * cubicGain (B n) (drift n (y n (s+1)) - drift n (y n (t+1))) ≤
      driftGain p n t s := by
  have hb := B_pos h.many
  have he := ratio_nonneg (div_nonneg (sub_nonneg.mpr (drift_mono h.horizon hd)) hb.le)
  have hh := mul_le_mul (lam_range n (t+1)).2 (lam_range n (s+1)).2
    (lam_range n (s+1)).1 zero_le_one
  rw [cubic_formula hb]
  unfold driftGain
  apply mul_le_mul_of_nonneg_left _ hp.eta.1
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh he)
    (pow_nonneg hb.le 3)]

theorem Mature.drift_nonnegative (h : Mature p n) (hp : Allowed p)
    (hd : y n (t+1) ≤ y n (s+1)) : 0 ≤ driftGain p n t s := by
  have hu := sub_nonneg.mpr (drift_mono h.horizon hd)
  exact (mul_nonneg hp.eta.1 (le_trans (by positivity)
    (cubic_bounds (B_pos h.many) hu).1)).trans (h.drift_floor hp hd)

theorem Mature.drift_forward (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hs : s < n) (hd : 1 ≤ y n (s+1) - y n (t+1)) :
    p.η / 4096 * (weightMass n (y n (t+1)) (y n (s+1)) + fastBudget n t s) ≤
      driftGain p n t s := by
  have hl : y n (t+1) ≤ y n (s+1) := by linarith only [hd]
  have hg := h.mass_gain hd
  have hu := sub_nonneg.mpr (drift_mono h.horizon hl)
  have hx := le_trans (a := (0:ℝ)) (by positivity) (cubic_bounds (B_pos h.many) hu).1
  have hh : fastBudget n t s ≤ 2304 *
      cubicGain (B n) (drift n (y n (s+1)) - drift n (y n (t+1))) := by
    by_cases he : reached n t s
    · have hy := h.y_reached ht hs he
      rw [max_eq_right hl] at hy
      apply (h.fast_cap ht hs).trans
      rw [lateDistance,abs_of_nonneg (sub_nonneg.mpr hl)]
      exact h.square_gain hd hy
    rw [fastBudget,ite_eq_right he]
    positivity
  apply le_trans _ (h.drift_floor hp hl)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh,hg,hx]) hp.eta.1

theorem Mature.drift_backward (h : Mature p n) (hp : Allowed p) (ht : t < n)
    (hd : ξ n (t+1) - ξ n (s+1) < B n) (he : y n (s+1) ≤ y n (t+1)) :
    -(p.η * weight n (y n (t+1)) * lateDistance n t s ^ 3)/16 ≤ driftGain p n t s := by
  rcases he.eq_or_lt with he | he
  · simp [lateDistance,driftGain,he,ratio_zero]
  obtain ⟨ha,hb⟩ := h.back_full ht ((y_nonneg n _).trans_lt he) hd
  have hu := sub_nonneg.mpr (drift_mono h.horizon he.le)
  have hh := (cubic_bounds (B_pos h.many) hu).2.trans
    (div_le_div_of_nonneg_right (drift_cube_le h.horizon he.le) (by norm_num))
  rw [cubic_formula (B_pos h.many)] at hh
  simp only [driftGain,ha,hb,mul_one]
  rw [lateDistance,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he.le),
    ← neg_sub (drift n (y n (t+1))), neg_div (B n),ratio_neg]
  linarith only [mul_le_mul_of_nonneg_left hh hp.eta.1]

end LastIterate.Lower.Construction
