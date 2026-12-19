module

public import LastIterate.Lower.Energy

/-!
# Total negative contribution to the height

There are at most three times the log-horizon many rotations. All their charges
vanish until after the first group of ramps. Afterwards the sum of the charges,
the cost of the growing record and the integrated squared speed is at most
a constant times the log-horizon, uniformly in time.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t : ℕ} {p : Params}

theorem count_le (hn : 3 ≤ n) : (count n:ℝ) ≤ 3 * L n := by
  have hN : 0 < N n := by unfold N; omega
  have he : count n ≤ Nat.log 2 (N n) + 1 :=
    (Nat.sub_le _ _).trans (Nat.add_le_add_right (Nat.log_mono_right (M_le n)) _)
  have he' : (count n:ℝ) ≤ Nat.log 2 (N n) + (1:ℝ) := by exact_mod_cast he
  have hh : (2:ℝ)^(Nat.log 2 (N n)) ≤ (N n:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    exact this
  have hu := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hu
  change _ ≤ L n at hu
  linarith only [hu, he', log_ge hn,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (N n)))]

theorem freq_le (hpad : 1 < pad n) (i : Fin (count n)) : freqScale n i ≤ M n := by
  have hi := i.isLt
  unfold count at hi
  have hM : M n ≠ 0 := by
    intro h
    have hh := Nat.log_pos (by decide : 1 < 2) hpad
    simp only [h, Nat.log_zero_right] at hi
    omega
  unfold freqScale
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.log 2 (pad n) + i.val ≤ Nat.log 2 (M n) by omega)).trans
      (Nat.pow_log_le_self 2 hM)

theorem bump_sq_zero {x : ℝ} (hx : 3 ≤ x) :
    (∫ u in x..3, bump u ^ 2) = 0 := by
  have he : Set.EqOn (fun u ↦ bump u ^ 2) (fun _ ↦ 0) (Set.uIcc x 3) := by
    rw [Set.uIcc_of_ge hx]
    intro u hu
    have h : bump u = 0 := max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
      (sub_nonpos.mpr hu.1)))
    simp [h]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const]
  simp

theorem bump_sq_le {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in x..3, bump u ^ 2) ≤ 3 := by
  rcases le_total 3 x with h | h
  · rw [bump_sq_zero h]
    norm_num
  apply le_trans _ (bump_integral hx).2
  exact intervalIntegral.integral_mono_on h ((bump_continuous.pow 2).intervalIntegrable _ _)
    (bump_continuous.intervalIntegrable _ _) (fun t _ ↦
      by rw [sq]; exact mul_le_of_le_one_right (bump_nonneg t) (bump_le t))

theorem waveCharge_le (hn : 3 ≤ n) (hp : Bounded p) (ht : t ≤ n) (i : Fin (count n)) :
    waveCharge p n t i ≤ 4100 := by
  have hw : 0 < scaleWeight n i ∧ scaleWeight n i ≤ 1 := weight_bounds hn _
  have hl : lam n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
  have hF : 0 < freqScale n i := by unfold freqScale; positivity
  have hh := bump_sq_le (div_nonneg (zero_le_one.trans (r_ge (by omega) ht)) hF.le)
  have he : p.ε^2 ≤ 1 := pow_le_one₀ hp.small.1 (by linarith only [hp.small.2])
  have h1 := (mul_le_of_le_one_left hw.1.le he).trans hw.2
  have h2 := (mul_le_of_le_one_right hw.1.le (pow_le_one₀ hl.1 hl.2 (n := 2))).trans hw.2
  rw [waveCharge, mul_pow, mul_pow, Real.sq_sqrt hw.1.le]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg p.ε) hw.1.le)]

theorem total_charge (hn : 3 ≤ n) (hp : Bounded p) (ht : t ≤ n) :
    ∑ i, waveCharge p n t i ≤ 12300 * L n := by
  apply (sum_le_sum (fun i _ ↦ waveCharge_le hn hp ht i)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [count_le hn]

theorem late_cutoff (hn : 0 < n) (hm : 2 ≤ stages n) (ht : t ≤ n)
    (hξ : ξ n t ≤ 3 * stages n * B n) : 3 * (M n:ℝ) ≤ r n t := by
  have hr := zero_lt_one.trans_le (r_ge hn ht)
  have hM := M₀_pos hn hm
  have hm' : 0 < stages n := by omega
  let d := (stages n:ℝ)^(300*stages n)
  have h1 : (M₀ n:ℝ) / r n t ≤ d := by
    apply (Real.log_le_log_iff (by positivity) (by unfold d; positivity)).mp
    apply (le_max_left _ _).trans (hξ.trans _)
    unfold d B width
    rw [Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have h2 : 3 * d ≤ (stages n:ℝ)^(700*stages n) := by
    unfold d
    have hm2 : (2:ℕ)^2 ≤ stages n^2 := Nat.pow_le_pow_left hm _
    have hm3 : 3 ≤ stages n^2 := by omega
    have hh := Nat.mul_le_mul_right (stages n^(300*stages n)) hm3
    rw [← pow_add] at hh
    exact_mod_cast hh.trans (Nat.pow_le_pow_right hm' (show 2+300*stages n ≤ 700*stages n by omega))
  have h3 : (stages n:ℝ)^(700*stages n) * M n ≤ M₀ n := by
    exact_mod_cast Nat.mul_div_le (M₀ n) (stages n^(700*stages n))
  apply le_of_mul_le_mul_right _ (show 0 < d by unfold d; positivity)
  linarith only [(div_le_iff₀ hr).mp h1, h3,
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (M n))]

theorem early_zero (hn : 0 < n) (hm : 2 ≤ stages n) (ht : t ≤ n) (hpad : 1 < pad n)
    (hξ : ξ n t ≤ 3 * stages n * B n) :
    auxHeight p n t + clockHeight p n t - ∑ i, waveCharge p n t i = 0 := by
  have hh := late_cutoff hn hm ht hξ
  have hM : (M n:ℝ) ≤ r n t := by linarith only [hh, Nat.cast_nonneg (α := ℝ) (M n)]
  have hB := B_pos hm
  have hlam : lam n t = 0 := by
    unfold lam clip
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hξ) (by positivity)),
      min_eq_right zero_le_one]
  have hy : y n t = 0 := max_eq_right (Real.log_nonpos
    (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (r_ge hn ht)))
    ((div_le_one (zero_lt_one.trans_le (r_ge hn ht))).mpr hM))
  have hw (i : Fin (count n)) : waveCharge p n t i = 0 := by
    have hk : 3 ≤ r n t / freqScale n i := by
      rw [le_div_iff₀ (by unfold freqScale; positivity)]
      linarith only [hh, freq_le hpad i]
    simp [waveCharge, hlam, bump_sq_zero hk]
  simp [auxHeight, clockHeight, hlam, hy, drift, min_eq_right hM, hw]

theorem aux_lower (hn : 3 ≤ n) (hm : 2 ≤ stages n) (he : p.η ∈ Set.Icc (0:ℝ) 1)
    (hB : B n^2 ≤ stages n) : -L n ≤ auxHeight p n t := by
  have hb := B_pos hm
  have hl : lam n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
  have h1 := (mul_le_of_le_one_right he.1 (pow_le_one₀ hl.1 hl.2 (n := 2))).trans he.2
  have h2 := mul_nonneg (mul_nonneg he.1 (sq_nonneg (B n))) (drift_nonneg hn t)
  unfold auxHeight
  linarith only [h2, mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ B n^3),
    mul_le_mul_of_nonneg_right hB hb.le, log_lower (by omega) hm, log_ge hn]

theorem total_lower (hn : 3 ≤ n) (hm : 2 ≤ stages n) (hp : Bounded p)
    (he : p.η ∈ Set.Icc (0:ℝ) 1) (hB : B n^2 ≤ stages n) (ht : t ≤ n)
    (hpad : 1 < pad n) :
    -(13000 * L n) ≤ p.σ * (auxHeight p n t + clockHeight p n t - ∑ i, waveCharge p n t i) := by
  apply le_trans (b := p.σ * -(13000 * L n))
  · exact le_mul_of_le_one_left (neg_nonpos.mpr (mul_nonneg (by norm_num)
      (zero_le_one.trans (log_ge hn)))) hp.sigma.2
  apply mul_le_mul_of_nonneg_left _ hp.sigma.1
  linarith only [aux_lower (t := t) hn hm he hB, clockHeight_bound hn hp ht hpad,
    total_charge hn hp ht, log_ge hn]

end LastIterate.Lower.Construction
