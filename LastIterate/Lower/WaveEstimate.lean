module

public import LastIterate.Lower.SwitchTurn

/-!
# Uniform estimates for the actual rotating histories
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {U : ℝ}

theorem Mature.switch_sum (h : Mature p n) (hp : Allowed p) (w : Window n t s) :
    ∑ i, switchCost p n t s i ≤ 194000 * edgeUnit n t s := by
  have hd := clipped_nonneg n t s
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have ha := zero_lt_one.trans_le (r_ge h.pos w.ht)
  by_cases he : switchDiff n t = 0
  · simp only [switchCost,he,abs_zero,mul_zero,zero_mul,sum_const_zero]
    exact mul_nonneg (by norm_num) (h.edge_nonneg t s)
  have hv : 0 ≤ arcSpan n t s := by unfold arcSpan; positivity
  have hh := turn_sum n hv (fun i ↦ |cos (swing p n t s i)-1|)
    (fun i ↦ ⟨abs_nonneg _,h.switch_angle hp w he i⟩)
  have hm := h.switch_time w.ht he
  have hs : (∑ i, freqScale n i) ≤ 2 * r n (t+1) := by linarith only [hm,h.sum_freq]
  apply (sum_le_sum (s := univ) (fun i _ ↦ h.switch_cost hp w he i)).trans
  rw [← mul_sum,sum_add_distrib,← sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hs hd) hh) (abs_nonneg _))
  apply (mul_le_mul_of_nonneg_right (h.chi_speed w.ht) (by positivity :
    0 ≤ 2 * r n (t+1) * clipped n t s + 12 * arcSpan n t s)).trans
  change _ ≤ 194000 * (clipped n t s / L n)
  rw [arcSpan]
  exact le_of_eq (by field_simp; ring)

theorem Mature.wave_estimate (h : Mature p n) (hp : Allowed p) (w : Window n t s) :
    waveCore p n t s - 194001 * edgeUnit n t s ≤ waveSum p n t s :=
  by linarith only [h.wave_raw hp w,h.switch_sum hp w,h.step_sum t s]

theorem Mature.wave_bounds (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (hu : 4 ≤ U) (ho : p.ω = frequency U) (he : p.ε * bandCost U ≤ gainCoeff U / 2) :
    WaveBounds p n t s U 264 (194001 + boundaryCost U) (gainCoeff U / 2) := by
  have hh := h.wave_estimate hp w
  have hb := mul_nonneg (boundaryCost_pos hu).le (h.edge_nonneg t s)
  have hr := mul_nonneg hp.small.1 (show 0 ≤ rewards p n t s from
    sum_nonneg fun i _ ↦ h.reward_nonneg hp w.hs t i)
  constructor
  · intro hd
    rw [waveCore] at hh
    linarith only [hh,hb,hr,mul_le_mul_of_nonneg_left (h.charges_forward w hd) (sq_nonneg p.ε)]
  · intro hd
    rw [waveCore] at hh
    linarith only [hh,hb,hr,mul_le_mul_of_nonneg_left (h.charges_backward w hd) (sq_nonneg p.ε)]
  intro hd
  linarith only [hh,h.local_reward hp w hu ho he hd]

theorem wave_family : WaveFamily := by
  refine ⟨264,by norm_num,?_⟩
  intro U hu
  have hg := gainCoeff_pos hu
  have hb := bandCost_pos hu
  refine ⟨gainCoeff U / 2,by positivity,?_⟩
  intro e he
  let ε := min (min (1/10) e) (gainCoeff U / 2 / bandCost U)
  have hε : 0 < ε := by unfold ε; positivity
  have h1 : ε ≤ 1/10 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε * bandCost U ≤ gainCoeff U / 2 :=
    (le_div_iff₀ hb).mp (min_le_right _ _)
  let p : Params := ⟨0,1,1,1,1,1,1,ε,frequency U⟩
  have hp : Allowed p := {
    early := zero_lt_one, late := zero_lt_one, small := ⟨hε.le,h1⟩, frequency := frequency_le hu
    gamma := ⟨zero_le_one,le_rfl⟩, rho := ⟨zero_le_one,le_rfl⟩, sigma := ⟨zero_le_one,le_rfl⟩
    eta := ⟨zero_le_one,le_rfl⟩, slow_le := le_rfl, fast_le := le_rfl
    omega := (frequency_pos U).le }
  have hc := boundaryCost_pos hu
  refine ⟨p,194001 + boundaryCost U,hp,hε,h2,by positivity,?_⟩
  filter_upwards [eventually_mature hp.toValid] with n h
  exact fun t s w ↦ h.wave_bounds hp w hu rfl h3

end LastIterate.Lower.Construction
