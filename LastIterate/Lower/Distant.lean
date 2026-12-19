module

public import LastIterate.Lower.LateSeparation

/-!
# All backward comparisons separated by a ramp width

A separation of B yields a factor m^25 in the early clock. All remaining
terms together cost at most a constant times m^18, even with coarse size
bounds for the ideal records.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n s t : ℕ} {p : Params}

theorem Mixture.Fits.ideal_bound {ι : Type} [Fintype ι] {A : Mixture ι}
    (ha : A.Fits n) (hm : 2 ≤ stages n) (ht : t ≤ n) (hs : s ≤ n) :
    |A.ideal t s| ≤ (stages n:ℝ)^16 := by
  have hw := zero_lt_one.trans_le (wmin_ge hm)
  have he (i j : ι) :
      |idealTerm (A.coef t i) (A.coef s j) (A.width t i) (A.width s j)| ≤
        (stages n:ℝ)^12 := by
    have hi := hw.trans_le (ha.scale _ ht i).1
    have hj := hw.trans_le (ha.scale _ hs j).1
    rw [idealTerm, abs_mul, abs_div, abs_neg, abs_of_pos hi, abs_of_pos (add_pos hi hj)]
    apply (mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (add_pos hi hj)).mpr (le_add_of_nonneg_right hj.le))).trans
    rw [abs_mul, show 12 = 6+6 by decide, pow_add]
    exact mul_le_mul (ha.bound _ ht _) (ha.bound _ hs _) (abs_nonneg _) (by positivity)
  have hu (i : ι) : |∑ j, idealTerm (A.coef t i) (A.coef s j) (A.width t i)
      (A.width s j)| ≤ (stages n:ℝ)^14 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := univ) (fun j _ ↦ he i j)).trans
    rw [sum_const, card_univ, nsmul_eq_mul, show 14 = 2+12 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right ha.size (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun i _ ↦ hu i)).trans
  rw [sum_const, card_univ, nsmul_eq_mul, show 16 = 2+14 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right ha.size (by positivity)

theorem Mixture.Fits.directed_bound {ι : Type} [Fintype ι] {A : Mixture ι}
    (ha : A.Fits n) (hm : 2 ≤ stages n) (ht : t < n) (hs : s < n) :
    A.directed t s ≤ 2 * (stages n:ℝ)^16 := by
  unfold directed
  linarith only [(abs_le.mp (ha.ideal_bound hm ht hs)).2,
    (abs_le.mp (ha.ideal_bound hm ht ht)).1]

theorem Mature.profile_bounds (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K)
    (ht : t ≤ n) :
    -2 ≤ profileHeight p n t ∧ profileHeight p n t ≤ 2 * (stages n:ℝ)^4 := by
  have hn : 0 < N n := h.pos.trans_le (Nat.le_add_right _ _)
  have hr := r_ge h.pos ht
  have h1 : r n t / N n ≤ 1 := (div_le_one (by positivity : 0 < (N n:ℝ))).mpr
    (sub_le_self _ (Nat.cast_nonneg _))
  have h2 := div_nonneg (zero_le_one.trans hr) (Nat.cast_nonneg (α := ℝ) (N n))
  have hh : (data p n).height n t = profileHeight p n t + r n t / N n +
      2 * (data p n).k^2 * log ((data p n).left n t) := by
    rw [Blocks.height, show (data p n).base t = base p n t from rfl]
    unfold base earlyHeight profileHeight
    ring
  have hl : 0 ≤ 2 * (data p n).k^2 * log ((data p n).left n t) := by
    have he : (data p n).left n t = r n t := by simp [Blocks.left,data,r,N]
    rw [he]
    exact mul_nonneg (by positivity) (Real.log_nonneg hr)
  exact ⟨by linarith only [hh,h1,h.positive hp ht,h.log_bonus ht],
    by linarith only [hh,hl,h2,h.height_late hp hk ht]⟩

theorem Mature.ideal_upper (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K)
    (ht : t < n) (hs : s < n) :
    idealCost p n t s ≤ cross (earlyClock p n) t s + 1000000 * (stages n:ℝ)^18 := by
  have hm := h.many
  have hc := sum_le_sum (s := univ) (fun i _ ↦ (h.rotating_fits hp i).directed_bound hm ht hs)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  have hd : (dim n:ℝ) ≤ L n + 6 := by
    unfold dim
    push_cast
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans (log_ge h.horizon))]
  have hcount : (count n:ℝ) ≤ 3000 * (stages n:ℝ)^2 := by
    linarith only [count_le h.horizon,h.log_small]
  unfold idealCost
  linarith only [(h.profile_bounds hp hk ht).2, (h.profile_bounds hp hk hs).1,
    h.late_cross hp ht hs,h.plane_cross hp ht hs,hc,hd,hcount,h.log_small,
    (h.principal_fits hp).directed_bound hm ht hs,
    (h.widening_fits hp).directed_bound hm ht hs, (h.drifting_fits hp).directed_bound hm ht hs,
    mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (stages n:ℝ)^16),
    pow_le_pow_right₀ h.one_le (by decide : 16 ≤ 18),
    pow_le_pow_right₀ h.one_le (by decide : 4 ≤ 18),
    pow_le_pow_right₀ h.one_le (by decide : 2 ≤ 18), one_le_pow₀ (n := 18) h.one_le]

theorem Mature.power_gain (h : Mature p n) (hp : Allowed p)
    (hg : 1000000000000 ≤ p.γ * stages n) {d : ℝ} (hd : B n ≤ d) :
    2000000 * (stages n:ℝ)^18 ≤ p.γ / L n * exp (d/4) / 120 := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hh : (stages n:ℝ)^25 ≤ exp (d/4) := by
    have hm := h.many
    have hm0 : 0 < stages n := by omega
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_exp]
    push_cast
    unfold B width at hd
    linarith only [hd]
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (div_nonneg hp.gamma.1 hl.le)) (by norm_num))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 120), div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (stages n:ℝ)^24),
    mul_le_mul_of_nonneg_right h.log_small (by positivity : 0 ≤ (stages n:ℝ)^18),
    pow_le_pow_right₀ h.one_le (by decide : 20 ≤ 24), pow_nonneg
      (Nat.cast_nonneg (α := ℝ) (stages n)) 24]

/-- The entire long backward branch of the ideal comparison. -/
theorem Mature.distant (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K)
    (hg : 1000000000000 ≤ p.γ * stages n) (ht : t < n) (hs : s < n) (hc : cutoff n ≤ s)
    (hd : B n ≤ log (r n (s+1)) - log (r n (t+1))) :
    idealCost p n t s ≤ -3 * (stages n:ℝ)^4 := by
  have he := h.early_far hp ht hs hc
    (by linarith only [hd,h.wide])
  linarith only [he, h.power_gain hp hg hd, h.ideal_upper hp hk ht hs,
    pow_le_pow_right₀ h.one_le (by decide : 4 ≤ 18), one_le_pow₀ (n := 18) h.one_le]

theorem eventually_distant (hp : Allowed p) (hk : 0 ≤ p.K) (hg : 0 < p.γ) :
    ∀ᶠ n : ℕ in atTop, ∀ t < n, ∀ s < n, cutoff n ≤ s →
      B n ≤ log (r n (s+1)) - log (r n (t+1)) →
        idealCost p n t s ≤ -3 * (stages n:ℝ)^4 := by
  filter_upwards [eventually_mature hp.toValid, m_tendsto.eventually
    (eventually_ge_atTop (1000000000000 / p.γ))] with n h he
  have hu := (div_le_iff₀ hg).mp he
  rw [mul_comm] at hu
  exact fun _ ht _ hs hc hd ↦ h.distant hp hk hu ht hs hc hd

/-- All forward pairs and the backward pairs less than one ramp width apart. -/
def RemainingComparisons (p : Params) (n : ℕ) : Prop :=
  ∀ t < n, cutoff n ≤ t → ∀ s < n, cutoff n ≤ s → t ≠ s →
    log (r n (s+1)) - log (r n (t+1)) < B n →
    idealCost p n t s ≤ (data p n).allowance n t s / 4

theorem ideal_of_remaining (hp : Allowed p) (hk : 0 ≤ p.K) (hg : 0 < p.γ)
    (he : ∀ᶠ n : ℕ in atTop, RemainingComparisons p n) : IdealFamily := by
  refine ⟨p,hp,hk,?_⟩
  filter_upwards [eventually_distant hp hk hg, he] with n hd hr
  intro t ht ht' s hs hs' hne
  split
  · exact hd _ ht _ hs hs' ‹_›
  exact hr _ ht ht' _ hs hs' hne (lt_of_not_ge ‹_›)

end LastIterate.Lower.Construction
