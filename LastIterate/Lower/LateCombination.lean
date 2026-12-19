module

public import LastIterate.Lower.WaveBounds

/-!
# Combining the three regimes without any additional asymptotic error
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ} {U K C c R d : ℝ}

structure Balance (p : Params) (U K c R : ℝ) : Prop extends Allowed p where
  k_ge : 1 ≤ K
  factor : R = 4096 * (1501 + K)
  window : U = 10^9 * (K + R + 1302)
  rho_eq : p.ρ = p.ε^2
  eta_eq : p.η = R * p.ρ
  local_le : (1300001 + R * U) * p.ρ ≤ c * p.ε

theorem Balance.factor_ge (h : Balance p U K c R) : 1 ≤ R := by
  linarith only [h.k_ge,h.factor]

theorem Balance.window_ge (h : Balance p U K c R) : 4 ≤ U := by
  linarith only [h.k_ge,h.factor_ge,h.window]

theorem Balance.exp_ge (h : Balance p U K c R) (hd : U ≤ d) :
    d^2 + 1300 + K + R*d^3/16 ≤ exp (d/8)/640 := by
  have hh : 1 ≤ d := by linarith only [hd,h.window_ge]
  have h0 := zero_le_one.trans hh
  have he := Real.pow_div_factorial_le_exp (d/8) (by positivity) 4
  norm_num [Nat.factorial] at he
  have hu : 10^9 * (K+R+1302) ≤ d := h.window.ge.trans hd
  have hv := one_le_pow₀ (n := 3) hh
  linarith only [he,hv,mul_le_mul_of_nonneg_right hu (pow_nonneg h0 3),
    mul_le_mul_of_nonneg_right hh (sq_nonneg d),
    mul_le_mul_of_nonneg_left hv (zero_le_one.trans h.k_ge),
    mul_nonneg (zero_le_one.trans h.factor_ge) (pow_nonneg h0 3),
    mul_nonneg (zero_le_one.trans h.k_ge) (pow_nonneg h0 3)]

theorem Mature.total_forward (h : Mature p n) (hp : Balance p U K c R) (w : Window n t s)
    (hw : WaveBounds p n t s U K C c) (hd : 1 ≤ y n (s+1) - y n (t+1)) :
    p.ρ/2 * fastBudget n t s - (C+450) * edgeUnit n t s ≤ lateGain p n t s := by
  have ht := h.drift_forward hp.toAllowed w.ht w.hs hd
  have hs := h.smooth_forward hp.toAllowed w.ht w.hs hd
  have hu := hw.forward hd
  have hm : 0 ≤ massAt n t s := by
    exact intervalIntegral.integral_nonneg_of_forall (by linarith only [hd])
      (fun _ ↦ (weight_bounds h.horizon _).1.le)
  rw [hp.eta_eq,hp.factor] at ht
  rw [← hp.rho_eq] at hu
  have hb := mul_nonneg hp.rho.1 (fastBudget_nonneg n t s)
  unfold massAt at *
  rw [lateGain,← waveSum]
  linarith only [ht,hs,hu,h.edge_nonneg t s,hb,mul_nonneg hp.rho.1 hm,
    mul_nonneg (zero_le_one.trans hp.k_ge) hb]

theorem Mature.total_backward (h : Mature p n) (hp : Balance p U K c R) (w : Window n t s)
    (hw : WaveBounds p n t s U K C c) (hd : U ≤ lateDistance n t s)
    (he : y n (s+1) < y n (t+1)) :
    p.ρ/2 * fastBudget n t s - (C+450) * edgeUnit n t s ≤ lateGain p n t s := by
  have hg := h.drift_backward hp.toAllowed w.ht
    (by rw [h.ramp_progress w.hs w.ht w.hd w.hc]; exact w.gap) he.le
  have hs := h.smooth_backward hp.toAllowed w.ht w.hs he
  have hu := hw.backward he
  have hf := h.source_fast w (by linarith only [he])
  have hh := mul_le_mul_of_nonneg_left (hp.exp_ge hd)
    (mul_nonneg hp.rho.1 (h.source_pos t).le)
  rw [hp.eta_eq] at hg
  rw [← hp.rho_eq] at hu
  unfold sourceWeight at *
  rw [lateGain,← waveSum]
  linarith only [hg,hs,hu,hh,h.edge_nonneg t s,mul_le_mul_of_nonneg_left hf hp.rho.1]

theorem Mature.total_local (h : Mature p n) (hp : Balance p U K c R) (w : Window n t s)
    (hw : WaveBounds p n t s U K C c) (hd : lateDistance n t s ≤ U)
    (he : y n (s+1) - y n (t+1) ≤ 1) :
    p.ρ/2 * fastBudget n t s - (C+450) * edgeUnit n t s ≤ lateGain p n t s := by
  have hu := hw.local_gain hd
  have hs := h.local_clock hp.toAllowed w he
  have hf := h.source_fast w he
  have hw' := mul_nonneg (h.source_pos t).le (sq_nonneg (lateDistance n t s))
  have hx := mul_le_mul_of_nonneg_right hp.local_le hw'
  have hg : -(p.η * U * (sourceWeight n t * lateDistance n t s ^ 2)) ≤ driftGain p n t s := by
    have hv := mul_nonneg hp.eta.1 hw'
    have hh := mul_nonneg (zero_le_one.trans (by linarith only [hp.window_ge] : 1 ≤ U)) hv
    rcases le_total (y n (t+1)) (y n (s+1)) with hl | hl
    · linarith only [h.drift_nonnegative hp.toAllowed hl,hh]
    apply le_trans _ (h.drift_backward hp.toAllowed w.ht
      (by rw [h.ramp_progress w.hs w.ht w.hd w.hc]; exact w.gap) hl)
    change _ ≤ -(p.η * sourceWeight n t * lateDistance n t s ^ 3)/16
    linarith only [hh,mul_le_mul_of_nonneg_right hd hv]
  rw [hp.eta_eq] at hg
  rw [lateGain,← waveSum]
  linarith only [hg,hs,hu,hx,mul_le_mul_of_nonneg_left hf hp.rho.1]

end LastIterate.Lower.Construction
