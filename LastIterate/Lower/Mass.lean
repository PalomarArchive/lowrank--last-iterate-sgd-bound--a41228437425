module

public import LastIterate.Lower.UpperHeight

/-!
# Squared record heights at the most recent label

The main heights form a convex mixture. The signed oscillatory parts cancel at
age zero. A single estimate controls the sum of the squares of all floor terms.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t : ℕ}

theorem hat_mass (n t : ℕ) :
    ∑ i : Fin (5 * stages n + 1), hat i.val (z n t) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ hat i (z n t))]
  have hx := z_nonneg n t
  have hl := Nat.floor_le hx
  have hu := Nat.lt_floor_add_one (z n t)
  simp only [hat_eq hx, sum_add_distrib, sum_ite_eq', mem_range]
  split_ifs <;> linarith only [hl, hu]

theorem Mature.main_zero (h : Mature p n) (hp : Allowed p) (t : ℕ) :
    main p n t 0 ^ 2 ≤ 49 * (stages n:ℝ)^3 := by
  have hb := B_pos h.many
  have he : main p n t 0 ≤ 7 * stages n * B n := by
    simp only [main, mainWeight, pow_zero, mul_one]
    apply le_trans _ (mul_le_of_le_one_right (by positivity) (hat_mass n t))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (h.amp_max hp i.isLt.le) (le_max_right _ _)
  have hh : 0 ≤ main p n t 0 := by
    simp only [main, mainWeight, pow_zero, mul_one]
    exact sum_nonneg (fun i _ ↦ mul_nonneg (h.admissible.nonneg _) (le_max_right _ _))
  linarith only [pow_le_pow_left₀ hh he 2,
    mul_le_mul_of_nonneg_left h.width_le (sq_nonneg (stages n:ℝ))]

theorem Mature.main_start (h : Mature p n) (he : ξ n t ≤ B n) : main p n t 0 = 1 := by
  simp only [main, mainWeight, h.z_zero he, pow_zero, mul_one]
  rw [sum_eq_single (0 : Fin (5*stages n+1))]
  · simp [amp]
  · intro i _ hi
    have hi' : (1:ℝ) ≤ i.val := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      max_eq_right (sub_nonpos.mpr hi'), mul_zero]
  · simp

theorem Mature.slow_zero (h : Mature p n) (hp : Allowed p) (t : ℕ) :
    slowRecord p n t 0 ^ 2 ≤ 1/100 := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hb := B_pos h.many
  have hg := hp.gamma.1
  rw [slowRecord, pow_zero, mul_one, Real.sq_sqrt (by positivity), div_le_iff₀ hl]
  linarith only [h.cubic, mul_le_of_le_one_left (by positivity : 0 ≤ B n^3) hp.gamma.2]

theorem Mature.late_zero (h : Mature p n) (hp : Allowed p) (t : ℕ) :
    lateRecord p n t 0 ^ 2 ≤ (stages n:ℝ)^3 := by
  have hb := B_pos h.many
  have he := hp.eta.1
  have hl : lam n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
  rw [lateRecord, pow_zero, mul_one, mul_pow, mul_pow, Real.sq_sqrt hp.sigma.1,
    Real.sq_sqrt (by positivity)]
  apply (mul_le_of_le_one_right (mul_nonneg hp.sigma.1 (by positivity))
    (pow_le_one₀ hl.1 hl.2 (n := 2))).trans
  exact (mul_le_of_le_one_left (by positivity) hp.sigma.2).trans
    ((mul_le_of_le_one_left (by positivity) hp.eta.2).trans
      (pow_le_pow_left₀ hb.le h.B_le _))

theorem wave_zero (p : Params) (n t : ℕ) (i : Fin (count n)) :
    waveRecord p n i t 0 = √p.σ * √(scaleWeight n i) * (4 * (32 * lam n t)) := by
  simp only [waveRecord, weight4, pow_zero, mul_one, ← mul_sum, Wave.coeff, Wave.weight_sum]

theorem Mature.wave_zero_le (h : Mature p n) (hp : Allowed p) (t : ℕ) (i : Fin (count n)) :
    waveRecord p n i t 0 ^ 2 ≤ 16384 := by
  have hw : 0 < scaleWeight n i ∧ scaleWeight n i ≤ 1 := weight_bounds h.horizon _
  have hl : lam n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
  rw [wave_zero, mul_pow, mul_pow, Real.sq_sqrt hp.sigma.1, Real.sq_sqrt hw.1.le]
  apply (mul_le_of_le_one_left (sq_nonneg _)
    ((mul_le_of_le_one_left hw.1.le hp.sigma.2).trans hw.2)).trans
  linarith only [pow_le_pow_left₀ hl.1 hl.2 2]

theorem signal_sum (p : Params) (n t : ℕ) :
    ∑ i, signals p n i t 0 ^ 2 = main p n t 0 ^ 2 + (slowRecord p n t 0 ^ 2 +
      (lateRecord p n t 0 ^ 2 + ∑ i, waveRecord p n i t 0 ^ 2)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [signals, Fin.cases_zero, Fin.cases_succ]

theorem Mature.floor_mass (h : Mature p n) :
    2 * ((count n:ℝ)+3) * floorCoeff n ^ 2 ≤ 1 := by
  have hm := h.many
  have hm' := zero_lt_one.trans_le h.one_le
  have hu : floorCoeff n ≤ ((stages n:ℝ)^2)⁻¹ := by
    simpa only [one_div, floorCoeff] using one_div_le_one_div_of_le
      (by positivity : 0 < (stages n:ℝ)^2)
      (pow_le_pow_right₀ h.one_le (by omega : 2 ≤ 2300 * stages n))
  have hv := pow_le_pow_left₀ (show 0 ≤ floorCoeff n by unfold floorCoeff; positivity) hu 2
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * ((count n:ℝ)+3))).trans
  rw [inv_pow, ← pow_mul, show 2 * 2 = (4:ℕ) from rfl, mul_inv_le_iff₀ (by positivity)]
  linarith only [count_le h.horizon, h.log_small, one_le_pow₀ (n := 2) h.one_le,
    mul_le_mul_of_nonneg_right h.big (sq_nonneg (stages n:ℝ)),
    pow_le_pow_right₀ h.one_le (by decide : 3 ≤ 4)]

theorem Mature.record_mass (h : Mature p n) (t : ℕ) :
    (∑ i, (data p n).age i t 0 ^ 2) ≤ 2 * (∑ i, signals p n i t 0 ^ 2) + 1 := by
  have he (i : Fin (count n + 3)) :
      (data p n).age i t 0 ^ 2 ≤ 2 * signals p n i t 0 ^ 2 + 2 * floorCoeff n ^ 2 := by
    simp only [Blocks.age, Record.floorProfile, data, pow_zero, mul_one]
    linarith only [sq_nonneg (signals p n i t 0 - floorCoeff n)]
  apply (sum_le_sum (fun i _ ↦ he i)).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_ofNat]
  linarith only [h.floor_mass]

theorem Mature.mass_early (h : Mature p n) (hp : Allowed p) (ht : t ≤ n) (he : ξ n t ≤ B n) :
    ∑ i, (data p n).age i t 0 ^ 2 ≤ 4 := by
  have hh := h.record_mass t
  have hl := (h.early_off ht he).1
  rw [signal_sum, h.main_start he,
    show (∑ i, waveRecord p n i t 0 ^ 2) = 0 by simp [wave_zero, hl],
    show lateRecord p n t 0 = 0 by simp [lateRecord, hl]] at hh
  linarith only [hh, h.slow_zero hp t]

theorem Mature.mass_late (h : Mature p n) (hp : Allowed p) (t : ℕ) :
    ∑ i, (data p n).age i t 0 ^ 2 ≤ (stages n:ℝ)^4 := by
  have hh := h.record_mass t
  rw [signal_sum] at hh
  have hv := sum_le_sum (s := univ) (fun i _ ↦ h.wave_zero_le hp t i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  linarith only [hh, h.main_zero hp t, h.slow_zero hp t, h.late_zero hp t, hv,
    h.log_small, count_le h.horizon, pow_le_pow_right₀ h.one_le (by decide : 2 ≤ 3),
    one_le_pow₀ (n := 3) h.one_le, mul_le_mul_of_nonneg_right h.big
      (by positivity : 0 ≤ (stages n:ℝ)^3)]

/-- The constructed supporting planes lie below zero at the common minimizer. -/
theorem Mature.against_zero (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K) (ht : t < n) :
    (data p n).height n (t+1) ≤ (data p n).clockCross t t -
      ∑ i, (data p n).age i (t+1) 0 ^ 2 := by
  by_cases hr : r n (t+1) ≤ threshold n
  · linarith only [h.clock_late hp ht hr, h.height_late hp hk ht, h.mass_late hp (t+1),
      show 0 ≤ (stages n:ℝ)^4 by positivity]
  have he := early_time h.pos h.many ht hr
  linarith only [h.clock_early hp ht hr, h.height_early hp hk ht he, h.mass_early hp ht he]

end LastIterate.Lower.Construction
