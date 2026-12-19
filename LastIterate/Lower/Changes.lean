module

public import LastIterate.Lower.Variation

/-!
# One-step change of the main and widening records

The factor `step n * tail n j` controls the change at every age, even past the
length of the available history. Polynomial factors in the number of stages are
absorbed by the separation of the width scales.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter MeasureTheory

variable {p : Params} {n t : ℕ}

theorem product_change {a b c d u v s t : ℝ} (ha : |a| ≤ u) (hd : |d| ≤ v)
    (hc : |c-d| ≤ s) (hb : |a-b| ≤ t) : |a*c - b*d| ≤ u*s + t*v := by
  rw [show a*c - b*d = a*(c-d) + (a-b)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hd (abs_nonneg _) ((abs_nonneg _).trans hb))

theorem sum_change {ι : Type} {S : Finset ι} {f g : ι → ℝ} {a : ℝ}
    (h : ∀ i ∈ S, |f i - g i| ≤ a) :
    |∑ i ∈ S, f i - ∑ i ∈ S, g i| ≤ S.card * a := by
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

theorem drift_lip (hn : 3 ≤ n) (u v : ℝ) : |drift n u - drift n v| ≤ |u-v| := by
  have hw : Continuous (weight n) := by
    have h := sub_nonneg.mpr (log_ge hn)
    unfold weight
    exact continuous_const.div (by fun_prop) (fun x ↦ by positivity)
  have hc := hw.rpow_const (p := ((1:ℝ)/3)) (fun _ ↦ Or.inr (by norm_num))
  unfold drift
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hh (x : ℝ) (_ : x ∈ Set.uIoc v u) : ‖weight n x ^ ((1:ℝ)/3)‖ ≤ 1 := by
    obtain ⟨h1, h2⟩ := weight_bounds hn x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one h1.le h2 (by norm_num)
  simpa only [one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem drift_le (hn : 3 ≤ n) (ht : t ≤ n) : drift n (y n t) ≤ L n := by
  have hh := drift_lip hn (y n t) 0
  have he : drift n 0 = 0 := by simp [drift]
  rw [he, sub_zero, sub_zero, abs_of_nonneg (drift_nonneg hn t),
    abs_of_nonneg (show 0 ≤ y n t from le_max_right _ _)] at hh
  exact hh.trans (truncated_log_le hn ht (M_le n))

theorem Large.one_le (h : Large p n) : 1 ≤ (stages n:ℝ) := by
  have := h.many
  exact_mod_cast (show 1 ≤ stages n by omega)

theorem Large.B_le (h : Large p n) : B n ≤ stages n := by
  nlinarith only [h.width_ge, h.width_le]

theorem Large.stretch (h : Large p n) : 1 ≤ (stages n:ℝ) * B n :=
  one_le_mul_of_one_le_of_one_le h.one_le h.width_ge

theorem Large.lam_step (h : Large p n) (ht : t < n) :
    |lam n t - lam n (t+1)| ≤ step n := ramp_step ht _ h.stretch

theorem Large.χ_step (h : Large p n) (ht : t < n) :
    |χ n t - χ n (t+1)| ≤ step n := ramp_step ht _ h.stretch

theorem Large.z_step (h : Large p n) (ht : t < n) :
    |z n t - z n (t+1)| ≤ 5 * stages n * step n := by
  unfold z
  simp only [sub_sub]
  apply le_trans (sum_change (a := step n) (by
    intro i _
    exact ramp_step ht _ h.width_ge))
  rw [card_range, Nat.cast_mul, Nat.cast_ofNat]

theorem Large.amp_le (h : Large p n) (hp : Allowed p) {i : ℕ} (hi : i ≤ 5 * stages n) :
    amp p n i ≤ 11 * (stages n:ℝ)^2 := by
  have hu : slow p n ≤ stages n :=
    (show slow p n ≤ 1 by linarith only [h.first]).trans h.one_le
  have hv : fast p n ≤ stages n :=
    (mul_le_of_le_one_left (B_pos h.many).le hp.fast_le).trans h.B_le
  have ha : ((min i (4 * stages n) : ℕ):ℝ) ≤ 5 * stages n := by
    exact_mod_cast (min_le_left i (4*stages n)).trans hi
  have hb : ((i-4*stages n : ℕ):ℝ) ≤ 5 * stages n := by
    exact_mod_cast (Nat.sub_le i _).trans hi
  unfold amp
  linarith only [mul_le_mul ha hu h.slow0 (by positivity),
    mul_le_mul hb hv h.fast0 (by positivity), one_le_pow₀ (n := 2) h.one_le]

theorem hat_lip (i : ℕ) (x z : ℝ) : |hat i x - hat i z| ≤ |x-z| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left]
  simpa only [sub_sub_sub_cancel_right, abs_sub_comm] using abs_abs_sub_abs_le (z-i) (x-i)

theorem Large.main_step (h : Large p n) (hp : Allowed p) (ht : t < n) (j : ℕ) :
    |main p n t j - main p n (t+1) j| ≤ 330 * (stages n:ℝ)^4 * step n * tail n j := by
  unfold main
  have hd := step_nonneg n
  have hq := tail_nonneg h.many j
  apply le_trans (sum_change (a := 55 * (stages n:ℝ)^3 * step n * tail n j) ?_)
  · rw [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right h.one_le
      (by positivity : 0 ≤ (stages n:ℝ)^3 * step n * tail n j)]
  intro i _
  have hi := Nat.lt_succ_iff.mp i.isLt
  have hz := (hat_lip i.val _ _).trans (h.z_step ht)
  change |amp p n i.val * hat i.val (z n t) * _ - amp p n i.val * hat i.val (z n (t+1)) * _| ≤ _
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (amp_nonneg hp.toValid h.many _),
    abs_of_nonneg (pow_nonneg (fixed_q h.many i.val).1 _)]
  apply le_trans (mul_le_mul (mul_le_mul (h.amp_le hp hi) hz (abs_nonneg _) (by positivity))
    (fixed_tail h.many hi j) (pow_nonneg (fixed_q h.many _).1 _) (by positivity))
  exact le_of_eq (by ring)

noncomputable def moving (n : ℕ) (x : ℝ) (j : ℕ) := Q (wmin n * exp (x / B n))^j

theorem Large.moving_tail (h : Large p n) (hB : 400 ≤ B n)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (L n)) (j : ℕ) :
    |moving n x j| ≤ tail n j := by
  have hn := h.horizon
  have hb := B_pos h.many
  have hh := moving_width (by omega) h.many hB (div_le_div_of_nonneg_right hx.2 hb.le)
  have hw := one_le_mul_of_one_le_of_one_le (wmin_ge h.many)
    (Real.one_le_exp (div_nonneg hx.1 hb.le))
  unfold moving
  rw [abs_of_nonneg (pow_nonneg (q_bounds hw).1 _)]
  exact pow_le_pow_left₀ (q_bounds hw).1 (Q_mono (zero_lt_one.trans_le hw)
    (by linarith only [hh, hw])) j

theorem Large.moving_step (h : Large p n) (hB : 400 ≤ B n)
    {x u : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (L n)) (hu : u ∈ Set.Icc (0:ℝ) (L n))
    (hxu : |x-u| ≤ step n) (j : ℕ) :
    |moving n x j - moving n u j| ≤ 2 * step n * tail n j := by
  have hn := h.horizon
  have hb := B_pos h.many
  refine Q_vary_abs (wmin_ge h.many) (div_nonneg hx.1 hb.le) (div_nonneg hu.1 hb.le)
    (moving_width (by omega) h.many hB (div_le_div_of_nonneg_right hx.2 hb.le))
    (moving_width (by omega) h.many hB (div_le_div_of_nonneg_right hu.2 hb.le))
    (wmax_ge h.many) ?_ j
  rw [← sub_div, abs_div, abs_of_pos hb]
  exact (div_le_self (abs_nonneg _) h.width_ge).trans hxu

theorem Large.sqrt_bound (h : Large p n) {a : ℝ} (ha : a ≤ B n^3) :
    √a ≤ (stages n:ℝ)^2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ha.trans ?_⟩
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (B_pos h.many).le h.B_le 3).trans
    (pow_le_pow_right₀ h.one_le (by norm_num))

theorem Large.slow_sqrt (h : Large p n) (hp : Allowed p) :
    √(p.γ * B n ^ 3 / L n) ≤ (stages n:ℝ)^2 := by
  have hb := B_pos h.many
  exact h.sqrt_bound ((div_le_self (mul_nonneg hp.gamma.1 (by positivity))
    (log_ge h.horizon)).trans (mul_le_of_le_one_left (by positivity) hp.gamma.2))

theorem Large.late_sqrt (h : Large p n) (hp : Allowed p) :
    √p.σ * √(p.η * B n ^ 3) ≤ (stages n:ℝ)^2 := by
  have hb := B_pos h.many
  exact (mul_le_of_le_one_left (sqrt_nonneg _) (sqrt_le_one.mpr hp.sigma.2)).trans
    (h.sqrt_bound (mul_le_of_le_one_left (by positivity) hp.eta.2))

theorem Large.slow_step (h : Large p n) (hp : Allowed p) (hB : 400 ≤ B n)
    (ht : t < n) (j : ℕ) : |slowRecord p n t j - slowRecord p n (t+1) j| ≤
      2 * (stages n:ℝ)^2 * step n * tail n j := by
  have hh (k : ℕ) (hk : k ≤ n) : ξ n k ∈ Set.Icc (0:ℝ) (L n) :=
    ⟨le_max_right _ _, truncated_log_le h.horizon hk (M₀_le n)⟩
  have he := h.moving_step hB (hh t ht.le) (hh _ ht) (truncated_log_step ht (M₀ n)) j
  unfold slowRecord
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul (h.slow_sqrt hp) he (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem Large.late_step (h : Large p n) (hp : Allowed p) (hB : 400 ≤ B n)
    (ht : t < n) (j : ℕ) : |lateRecord p n t j - lateRecord p n (t+1) j| ≤
      3 * (stages n:ℝ)^2 * step n * tail n j := by
  have hh (k : ℕ) (hk : k ≤ n) : drift n (y n k) ∈ Set.Icc (0:ℝ) (L n) :=
    ⟨drift_nonneg h.horizon k, drift_le h.horizon hk⟩
  have he := h.moving_step hB (hh t ht.le) (hh _ ht) ((drift_lip h.horizon _ _).trans
    (truncated_log_step ht (M n))) j
  have hl : |lam n t| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ lam n t from (clip_range _).1)]
    exact (clip_range _).2
  have hb := product_change hl (h.moving_tail hB (hh _ ht) j) he (h.lam_step ht)
  unfold lateRecord
  rw [mul_assoc (√p.σ * _), mul_assoc (√p.σ * _), ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ √p.σ * √(p.η * B n^3))]
  exact (mul_le_mul (h.late_sqrt hp) hb (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end LastIterate.Lower.Construction
