module

public import LastIterate.Lower.TurnData

/-!
# The exact finite-step gain relative to the radial integral
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ}

noncomputable def radialTerm (p : Params) (n t s : ℕ) (i : Fin (count n)) :=
  p.ε * bump (arg n t i) * (radiusFactor p n (t+1) i -
    radiusFactor p n (s+1) i * cos (swing p n t s i))

noncomputable def switchCost (p : Params) (n t s : ℕ) (i : Fin (count n)) :=
  freqScale n i * |switchDiff n t| * |radiusFactor p n (t+1) i -
    radiusFactor p n (s+1) i * cos (swing p n t s i)|

noncomputable def stepCost (n t s : ℕ) (i : Fin (count n)) :=
  13 * span n t s / freqScale n i ^ 2

theorem Mature.turn_lower (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (i : Fin (count n)) :
    radialTerm p n t s i - stepCost n t s i - switchCost p n t s i ≤ turnAt p n t s i := by
  have hk := freq_pos i
  have hk' : 1 ≤ freqScale n i := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hd : |swing p n t s i| ≤ span n t s / freqScale n i := by
    rw [swing_eq,abs_div,abs_mul,abs_of_nonneg hp.omega,abs_of_pos hk]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hp.frequency).trans
      (h.span_bound w)) hk.le
  exact turn_error hk' ⟨hp.omega,hp.frequency⟩ (h.radius_abs hp w.ht.le i)
    (h.radius_error hp w.ht i) (h.radius_inc hp w.ht i) (h.radius_abs hp w.hs i) hd
    (h.radius_diff hp w i)

theorem Mature.radial_eq (h : Mature p n) (w : Window n t s) (i : Fin (count n)) :
    scaleWeight n i * (p.ε^2 * (∫ u in arg n t i..arg n s i, bump u ^ 2) +
      radialTerm p n t s i) =
    p.ε * reward p n t s i + p.ε^2 * scaleWeight n i * radialIntegral (arg n t i) (arg n s i) := by
  have he : radialTerm p n t s i = p.ε * bump (arg n t i) * (radial p (arg n t i) -
      radial p (arg n s i) * cos (swing p n t s i)) := by
    by_cases ha : bump (arg n t i) = 0
    · simp [radialTerm,ha]
    obtain ⟨ht,_,hs⟩ := h.bump_on w i ha
    rw [radialTerm,radiusFactor,radiusFactor,ht,hs,one_mul,one_mul]
    rfl
  rw [he,reward,radial_integral_eq]
  linear_combination -p.ε * scaleWeight n i * bump (arg n t i) *
    radial_diff p (arg n t i) (arg n s i)

theorem Mature.one_scale (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (i : Fin (count n)) :
    p.ε * reward p n t s i - p.ε^2 * charge n t s i - stepCost n t s i - switchCost p n t s i ≤
      waveGain p n t s i := by
  have hv := clipped_nonneg n t s
  have hx : 0 ≤ stepCost n t s i := by unfold stepCost span; positivity
  have hk := freq_pos i
  have hy : 0 ≤ switchCost p n t s i := by unfold switchCost; positivity
  obtain ⟨hg,hu⟩ := h.weight_i i
  have hl : -radialIntegral (arg n t i) (arg n s i) ≤ loss (arg n t i) (arg n s i) :=
    le_max_right _ _
  change _ ≤ scaleWeight n i * (p.ε^2 * (∫ u in arg n t i..arg n s i, bump u ^ 2) +
    turnAt p n t s i)
  rw [charge]
  linarith only [h.radial_eq w i,mul_le_mul_of_nonneg_left (h.turn_lower hp w i) hg.le,
    mul_le_of_le_one_left hx hu,mul_le_of_le_one_left hy hu,
    mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg p.ε) hg.le)]

theorem Mature.wave_raw (h : Mature p n) (hp : Allowed p) (w : Window n t s) :
    waveCore p n t s - ∑ i, stepCost n t s i - ∑ i, switchCost p n t s i ≤ waveSum p n t s := by
  have hh := sum_le_sum (s := univ) (fun i _ ↦ h.one_scale hp w i)
  simp only [sum_sub_distrib,← mul_sum] at hh
  exact hh

end LastIterate.Lower.Construction
