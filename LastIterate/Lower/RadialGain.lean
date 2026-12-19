module

public import LastIterate.Lower.WaveReward

/-!
# A quadratic reward after subtracting all radial losses
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {U : ℝ}

noncomputable def waveCore (p : Params) (n t s : ℕ) :=
  p.ε * rewards p n t s - p.ε^2 * charges n t s

noncomputable def boundaryCost (U : ℝ) :=
  (gainCoeff U * U^2 + bandCost U) * exp (U/8)

theorem boundaryCost_pos (hu : 4 ≤ U) : 0 < boundaryCost U := by
  have h1 := gainCoeff_pos hu
  have h2 := bandCost_pos hu
  unfold boundaryCost
  positivity

theorem distance_nonneg (n t s : ℕ) : 0 ≤ distance n t s := abs_nonneg _

theorem trunc_square {x : ℝ} (hx : 0 ≤ x) : (min 1 x)^2 ≤ min 1 x := by
  rw [sq]
  exact mul_le_of_le_one_right (le_min zero_le_one hx) (min_le_left _ _)

theorem Mature.late_square (h : Mature p n) (w : Window n t s) (hu : 4 ≤ U)
    (hd : lateDistance n t s ≤ U) :
    lateDistance n t s ^ 2 ≤ U^2 * min 1 (distance n t s) := by
  rw [mul_min_of_nonneg _ _ (sq_nonneg U),mul_one]
  have hh : 1 ≤ U := by linarith only [hu]
  have he := h.lateDistance_le w.ht w.hs
  have h0 : 0 ≤ lateDistance n t s := abs_nonneg _
  refine le_min (pow_le_pow_left₀ h0 hd 2) ?_
  rw [sq (lateDistance n t s)]
  exact mul_le_mul (hd.trans (le_self_pow₀ hh (by decide))) he h0 (sq_nonneg _)

theorem Mature.boundary_reward (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (hu : 4 ≤ U) (hd : lateDistance n t s ≤ U)
    (he : ¬ (0 < y n (t+1) ∧ 0 < y n (s+1))) :
    gainCoeff U / 2 * p.ε * sourceWeight n t * lateDistance n t s ^ 2 -
      boundaryCost U * edgeUnit n t s ≤ waveCore p n t s := by
  have hw := h.edge_weight hu hd he
  have h0 := h.source_pos t
  have ha := hp.small.1
  have hb : p.ε ≤ 1 := by linarith only [hp.small.2]
  have hc := bandCost_pos hu
  have hg := gainCoeff_pos hu
  have hr : 0 ≤ rewards p n t s := sum_nonneg (fun i _ ↦ h.reward_nonneg hp w.hs t i)
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hx := mul_le_mul hw (h.late_square w hu hd) (sq_nonneg _) (by positivity)
  have hy := mul_le_mul hw (trunc_square (distance_nonneg n t s)) (sq_nonneg _) (by positivity)
  have h1 := h.charges_near w hu hd
  rw [mul_assoc] at h1
  have hh := h1.trans (mul_le_mul_of_nonneg_left hy hc.le)
  have h2 := mul_le_mul (pow_le_one₀ ha hb (n := 2)) hh
    (show 0 ≤ charges n t s from sum_nonneg fun i _ ↦ mul_nonneg (h.weight_i i).1.le
      (le_max_left _ _)) zero_le_one
  have h3 := mul_le_mul (by linarith only [hb] : p.ε/2 ≤ 1) hx
    (mul_nonneg h0.le (sq_nonneg _)) zero_le_one
  rw [waveCore,boundaryCost,edgeUnit]
  have h4 := mul_le_mul_of_nonneg_left h3 hg.le
  simp only [div_eq_mul_inv] at h2 h4 ⊢
  linarith only [h2,h4,mul_nonneg ha hr]

theorem Mature.local_reward (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (hu : 4 ≤ U) (ho : p.ω = frequency U) (he : p.ε * bandCost U ≤ gainCoeff U / 2)
    (hd : lateDistance n t s ≤ U) :
    gainCoeff U / 2 * p.ε * sourceWeight n t * lateDistance n t s ^ 2 -
      boundaryCost U * edgeUnit n t s ≤ waveCore p n t s := by
  by_cases hx : 0 < y n (t+1) ∧ 0 < y n (s+1)
  · have hh := h.charges_near w hu hd
    rw [← h.lateDistance_eq w.ht w.hs hx.1 hx.2] at hh
    have hv := pow_le_pow_left₀ (le_min zero_le_one (abs_nonneg _))
      (min_le_right 1 (lateDistance n t s)) 2
    have hb := bandCost_pos hu
    have hw := h.source_pos t
    have ha := hp.small.1
    have hc := hh.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hb.le hw.le))
    rw [waveCore]
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg p.ε),
      mul_le_mul_of_nonneg_right he (by positivity :
        0 ≤ p.ε * sourceWeight n t * lateDistance n t s ^ 2),
      mul_le_mul_of_nonneg_left (h.rewards_near hp w hu ho hd hx.1 hx.2) ha,
      mul_nonneg (boundaryCost_pos hu).le (h.edge_nonneg t s)]
  exact h.boundary_reward hp w hu hd hx

end LastIterate.Lower.Construction
