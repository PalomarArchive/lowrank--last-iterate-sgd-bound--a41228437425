module

public import LastIterate.Lower.ClockMargin

/-!
# Base interpolation inequality including the fast ramp penalty
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params}

noncomputable def baseCoeff (p : Params) := min (p.γ/1000) (p.ζ₀^2/4000000)

theorem Primed.baseCoeff_pos (hp : Primed p) : 0 < baseCoeff p := by
  have h1 := hp.gamma_pos
  have h2 := hp.early
  unfold baseCoeff
  positivity

noncomputable def distance (n t s : ℕ) := |ξ n (s+1) - ξ n (t+1)|

noncomputable def budget (n t s : ℕ) := min 1 (distance n t s) + travel n t s ^ 2

open scoped Classical in
noncomputable def fastBudget (n t s : ℕ) := if reached n t s then costCap n t s else 0

noncomputable def baseGap (p : Params) (n t s : ℕ) :=
  (data p n).allowance n t s / 4 + mainGap p n t s +
    p.γ / L n * (cubicGain (B n) (ξ n (s+1) - ξ n (t+1)) -
      p.K * (ξ n (s+1) - ξ n (t+1))) - cross (earlyClock p n) t s

theorem costCap_nonneg (n t s : ℕ) : 0 ≤ costCap n t s := by unfold costCap; positivity

theorem fastBudget_nonneg (n t s : ℕ) : 0 ≤ fastBudget n t s := by
  unfold fastBudget
  split
  · exact costCap_nonneg _ _ _
  exact le_rfl

theorem budget_nonneg (n t s : ℕ) : 0 ≤ budget n t s := by
  unfold budget distance
  positivity

theorem Mature.travel_sq (h : Mature p n) (t s : ℕ) : travel n t s ^ 2 ≤ L n ^ 2 := by
  have hl := zero_le_one.trans h.stretch
  have he : |lam n (s+1) - lam n (t+1)| ≤ 1 := by
    obtain ⟨hs,hs'⟩ := lam_range n (s+1)
    obtain ⟨ht,ht'⟩ := lam_range n (t+1)
    exact abs_le.mpr ⟨by linarith only [hs,ht'],by linarith only [ht,hs']⟩
  have hd : |travel n t s| ≤ L n := by
    rw [travel, abs_mul, abs_of_nonneg hl]
    linarith only [mul_le_mul_of_nonneg_left he hl, hl, log_lower h.pos h.many]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2

theorem Mature.small_travel (h : Mature p n) (hd : ξ n (t+1) - ξ n (s+1) < B n)
    (he : travel n t s ≤ 12 * B n) :
    travel n t s ^ 2 ≤ 144 * costCap n t s := by
  have hl := zero_le_one.trans h.stretch
  have hu : |travel n t s| ≤ 12 * B n := by
    rcases le_total (ξ n (t+1)) (ξ n (s+1)) with hx | hx
    · have hz : 0 ≤ travel n t s := mul_nonneg hl (sub_nonneg.mpr
        (clip_mono (div_le_div_of_nonneg_right (sub_le_sub hx le_rfl) hl)))
      rwa [abs_of_nonneg hz]
    apply (h.travel_bound t s).trans
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith only [hd, B_pos h.many]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hw := pow_le_pow_left₀ (abs_nonneg _) (h.travel_bound t s) 2
  simp only [sq_abs] at hv hw
  rw [costCap, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 144)]
  exact le_min (by linarith only [hw,sq_nonneg (travel n t s)]) (by linarith only [hv])

theorem Mature.main_split (h : Mature p n) (hp : Primed p)
    (hd : ξ n (t+1) - ξ n (s+1) < B n) :
    -(p.γ / L n * costCap n t s)/4 ≤ mainGap p n t s + p.ζ^2 * fastBudget n t s := by
  have hh := h.main_floor hd
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp.slow
    (zero_le_one.trans (log_ge h.horizon))) (costCap_nonneg n t s)
  unfold speedSq at hh
  unfold fastBudget
  split_ifs at hh ⊢ <;> linarith only [hh,hu,mul_nonneg (sq_nonneg p.ζ) (costCap_nonneg n t s)]


theorem Mature.main_budget (h : Mature p n) (hp : Primed p)
    (hd : ξ n (t+1) - ξ n (s+1) < B n) :
    baseCoeff p / L n * travel n t s ^ 2 ≤ mainGap p n t s + p.ζ^2 * fastBudget n t s +
      p.γ / L n * costCap n t s := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hq := div_nonneg hp.gamma.1 hl.le
  have hc := mul_nonneg hq (costCap_nonneg n t s)
  rcases le_total (travel n t s) (12 * B n) with he | he
  · have hu := mul_le_mul_of_nonneg_left (h.small_travel hd he)
      (div_nonneg hp.baseCoeff_pos.le hl.le)
    have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show 1000 * baseCoeff p ≤ p.γ by
        linarith only [show baseCoeff p ≤ p.γ/1000 from min_le_left _ _]) hl.le)
      (costCap_nonneg n t s)
    rw [mul_div_assoc] at hb
    linarith only [hu,hb,hc,h.main_split hp hd]
  apply (mul_le_mul_of_nonneg_left (h.travel_sq t s)
    (div_nonneg hp.baseCoeff_pos.le hl.le)).trans
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ hl.ne']
  linarith only [hc,h.main_surplus he,mul_nonneg (sq_nonneg p.ζ) (fastBudget_nonneg n t s),
    mul_le_mul_of_nonneg_right (show baseCoeff p ≤ p.ζ₀^2/4000000 from min_le_right _ _) hl.le]

theorem Mature.base_margin (h : Mature p n) (hp : Primed p) (hb : (10:ℝ)^20 ≤ B n)
    (ht : t < n) (hs : s < n) (hc : cutoff n ≤ t) (hd : cutoff n ≤ s) (hne : t ≠ s)
    (hu : log (r n (s+1)) - log (r n (t+1)) < B n) :
    baseCoeff p / L n * budget n t s - p.ζ^2 * fastBudget n t s ≤ baseGap p n t s := by
  have he : ξ n (t+1) - ξ n (s+1) < B n := by
    rw [h.ramp_progress hs ht hd hc]
    exact hu
  have hq : baseCoeff p ≤ p.γ := by
    linarith only [show baseCoeff p ≤ p.γ/1000 from min_le_left _ _,hp.gamma_pos]
  have hh := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hq (zero_le_one.trans (log_ge h.horizon)))
    (show 0 ≤ min 1 |ξ n (s+1) - ξ n (t+1)| by positivity)
  rw [baseGap,budget,distance]
  linarith only [hh,h.main_budget hp he,h.clock_margin hp hb ht hs hc hd hne]

end LastIterate.Lower.Construction
