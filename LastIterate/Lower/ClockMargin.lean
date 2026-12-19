module

public import LastIterate.Lower.EarlyCost

/-!
# Explicit constants for the early interpolation margin
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {a b c x : ℝ}

/-- A sufficient hierarchy for the constants of the slow phase. -/
structure Primed (p : Params) : Prop extends Allowed p where
  K_eq : p.K = 10^20
  gamma_pos : 0 < p.γ
  tiny : p.γ * 10^50 ≤ 1
  slow : p.ζ₀^2 ≤ p.γ

theorem Primed.K_nonneg (hp : Primed p) : 0 ≤ p.K := by rw [hp.K_eq]; positivity

theorem forward_poly (hx : 0 ≤ x) (hb : (10:ℝ)^20 ≤ b) :
    min 1 x + min (x^2) (b^2) + 270 * min 1 x ≤
      10^42 * min 1 x + (cubicGain b x - 10^20 * x) := by
  have hl := (cubic_bounds (by linarith only [hb] : 0 < b) hx).1
  have hu : 0 ≤ min (x^2) (b^2) := by positivity
  rcases le_total x (10^20) with hx' | hx'
  · have he := mul_nonneg hx hu
    have hd := min_le_left (x^2) (b^2)
    rcases le_total x 1 with h | h
    · rw [min_eq_right h]
      linarith only [hl,he,hd,mul_le_mul_of_nonneg_left h hx,hx]
    rw [min_eq_left h]
    linarith only [hl,he,hd,hx',pow_le_pow_left₀ hx hx' 2]
  have hd : (10^20:ℝ)^2 ≤ min (x^2) (b^2) :=
    le_min (pow_le_pow_left₀ (by positivity) hx' 2) (pow_le_pow_left₀ (by positivity) hb 2)
  rw [min_eq_left (by linarith only [hx'] : 1 ≤ x)]
  linarith only [hl,hx,mul_le_mul_of_nonneg_left hd hx,mul_le_mul_of_nonneg_right hx' hu]

theorem backward_poly (hx : 0 ≤ x) (hb : 0 < b) (hu : x ≤ 4) :
    min 1 x + min (x^2) (b^2) + 270 * min 1 x ≤
      10^20 * x - cubicGain b x := by
  have h2 := mul_le_mul_of_nonneg_right hu hx
  have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
  linarith only [hx,h2,h3,min_le_right 1 x,min_le_left (x^2) (b^2),(cubic_bounds hb hx).2]

theorem backward_exp (hx : 4 ≤ x) (hb : 0 < b) :
    min 1 x + min (x^2) (b^2) + (15 - exp (x/4)/120) ≤
      10^20 * x - cubicGain b x := by
  have h0 : 0 ≤ x := by linarith only [hx]
  have hh := (cubic_bounds hb h0).2
  have hu := min_le_left (1:ℝ) x
  have hd := min_le_left (x^2) (b^2)
  rcases le_total x (10^8) with he | he
  · linarith only [hx,hu,hd,hh,Real.exp_pos (x/4),mul_le_mul_of_nonneg_left he h0,
      mul_le_mul_of_nonneg_right he (sq_nonneg x)]
  have hf := Real.pow_div_factorial_le_exp (x/4) (by positivity) 4
  norm_num [Nat.factorial] at hf
  linarith only [hf,hx,hu,hd,hh,mul_le_mul_of_nonneg_right he (pow_nonneg h0 3),
    mul_le_mul_of_nonneg_right hx (sq_nonneg x), sq_nonneg x]


theorem Primed.forward (hp : Primed p) (hx : 0 ≤ x) (hb : (10:ℝ)^20 ≤ b)
    {l : ℝ} (hl : 0 < l) :
    p.γ / l * (min 1 x + min (x^2) (b^2) + 270 * min 1 x) ≤
      1/64/l/8 * min 1 x / 4 + p.γ / l * (cubicGain b x - p.K * x) := by
  apply (mul_le_mul_of_nonneg_left (forward_poly hx hb) (div_nonneg hp.gamma.1 hl.le)).trans
  rw [hp.K_eq, mul_add]
  apply add_le_add_left
  have hh : p.γ * 10^42 ≤ 1/2048 := by linarith only [hp.tiny, hp.gamma_pos]
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (show 0 ≤ min 1 x by positivity)) hl.le
  field_simp at he ⊢
  linarith only [he]

theorem Mature.clock_margin (h : Mature p n) (hp : Primed p) (hb : (10:ℝ)^20 ≤ B n)
    (ht : t < n) (hs : s < n) (hc : cutoff n ≤ t) (hd : cutoff n ≤ s) (hne : t ≠ s) :
    p.γ / L n * (min 1 |ξ n (s+1) - ξ n (t+1)| + costCap n t s) ≤
      (data p n).allowance n t s / 4 + p.γ / L n *
        (cubicGain (B n) (ξ n (s+1) - ξ n (t+1)) - p.K * (ξ n (s+1) - ξ n (t+1))) -
      cross (earlyClock p n) t s := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  rw [costCap, h.ramp_progress ht hs hc hd]
  rcases lt_or_gt_of_ne hne with he | he
  · have hx : 0 ≤ log (r n (t+1)) - log (r n (s+1)) :=
      sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le (r_ge h.pos hs))
        (time_antitone n (Nat.succ_le_succ he.le)))
    have hg := h.early_close hp.toAllowed ht hs hc hd (by linarith only [hx])
    rw [abs_sub_comm, abs_of_nonneg hx] at hg
    rw [abs_of_nonneg hx, allowance_forward p he, show (data p n).k = 1/64/L n from rfl]
    linarith only [hg,hp.forward hx hb hl]
  have hx : 0 ≤ log (r n (s+1)) - log (r n (t+1)) :=
    sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le (r_ge h.pos ht))
      (time_antitone n (Nat.succ_le_succ he.le)))
  rw [← neg_sub (log (r n (s+1))), abs_neg, abs_of_nonneg hx, neg_sq, cubic_odd, hp.K_eq]
  have hq := div_nonneg hp.gamma.1 hl.le
  have ha := h.allowance_nonneg ht hs
  rcases le_total (log (r n (s+1)) - log (r n (t+1))) 4 with hu | hu
  · have hg := h.early_close hp.toAllowed ht hs hc hd hu
    rw [abs_of_nonneg hx] at hg
    linarith only [hg,ha,mul_le_mul_of_nonneg_left (backward_poly hx (B_pos h.many) hu) hq]
  have hg := h.early_long hp.toAllowed ht hs hc hd (by linarith only [hu])
  linarith only [hg,ha,mul_le_mul_of_nonneg_left (backward_exp hu (B_pos h.many)) hq]

end LastIterate.Lower.Construction
