module

public import LastIterate.Lower.Sharp

/-!
# Exact interpolation before the logarithmic clock starts

Throughout the initial region all age profiles and all nonscalar clocks are
constant as functions of time. The scalar height change exactly equals the
corresponding directed product. This removes both orders of every comparison
whose endpoints lie in this region.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Filter Finset

variable {n t s : ℕ} {p : Params}

theorem time_antitone (n : ℕ) : Antitone (r n) := by
  intro t s h
  exact sub_le_sub_left (by exact_mod_cast h : (t:ℝ) ≤ s) _

theorem Mature.stopped (h : Mature p n) (ht : t ≤ n) (hx : (M₀ n:ℝ) ≤ r n t) :
    ξ n t = 0 := by
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  exact max_eq_right (Real.log_nonpos (by positivity) ((div_le_one hr).mpr hx))

theorem Mature.decrement_initial (h : Mature p n) (hx : (M₀ n:ℝ) ≤ r n t) :
    decrement n t = 1 / √(N n) := by
  have h0 := M₀_pos h.pos h.many
  have hs : (M₀ n:ℝ) / (stages n:ℝ)^100 < M₀ n :=
    div_lt_self (by positivity) (one_lt_pow₀ (by linarith only [h.big]) (by decide))
  rw [decrement, ite_eq_right (not_le.mpr (hs.trans_le hx)), add_zero]

theorem Mature.scalar_initial (h : Mature p n) (hx : (M₀ n:ℝ) ≤ r n t) :
    scalar n t = 10 * √(N n) - t * (1 / √(N n)) := by
  have hh (j : ℕ) (hj : j ∈ range t) : decrement n (j+1) = 1 / √(N n) :=
    h.decrement_initial (hx.trans (time_antitone n (mem_range.mp hj)))
  rw [scalar, sum_congr rfl hh, sum_const, card_range, nsmul_eq_mul]

theorem Mature.base_initial (h : Mature p n) (ht : t ≤ n) (hx : (M₀ n:ℝ) ≤ r n t) :
    (data p n).base t = r n t / N n := by
  have he := h.stopped ht hx
  have hb := B_pos h.many
  have hz := h.z_zero (he.le.trans hb.le)
  change base p n t = _
  rw [base, early_zero h.pos h.many ht h.padding (by rw [he]; positivity)]
  simp [earlyHeight, ψ, he, hz, Ramps.height, Ramps.mix, Ramps.value]

theorem Mature.off_initial (h : Mature p n) (ht : t ≤ n) (hx : (M₀ n:ℝ) ≤ r n t) :
    lam n t = 0 ∧ χ n t = 0 ∧ (M n:ℝ) ≤ r n t :=
  h.early_off ht ((h.stopped ht hx).le.trans (B_pos h.many).le)

theorem Mature.signal_initial (h : Mature p n) (ht : t ≤ n) (hs : s ≤ n)
    (hx : (M₀ n:ℝ) ≤ r n t) (hy : (M₀ n:ℝ) ≤ r n s) (i : Fin (count n + 3)) :
    signals p n i t = signals p n i s := by
  obtain ⟨hl, hc, _⟩ := h.off_initial ht hx
  obtain ⟨hl', hc', _⟩ := h.off_initial hs hy
  have hz := h.z_zero ((h.stopped ht hx).le.trans (B_pos h.many).le)
  have hz' := h.z_zero ((h.stopped hs hy).le.trans (B_pos h.many).le)
  funext j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp [signals, main, mainWeight, hz, hz']
  refine Fin.cases ?_ (fun i'' ↦ ?_) i'
  · change slowRecord p n t j = slowRecord p n s j
    rw [slowRecord, slowRecord, h.stopped ht hx, h.stopped hs hy]
  refine Fin.cases ?_ (fun k ↦ ?_) i''
  · change lateRecord p n t j = lateRecord p n s j
    simp [lateRecord, hl, hl']
  simp [signals, waveRecord, weight4, hl, hl', hc, hc', radiusFactor, Wave.coeff, Wave.weights]

theorem Mature.clock_initial (h : Mature p n) (ht : t < n) (hx : (M₀ n:ℝ) ≤ r n (t+1))
    (s : ℕ) : (data p n).clockCross t s = 1 / √(N n) * scalar n (s+1) := by
  have hy := hx.trans (time_antitone n (Nat.le_succ t))
  obtain ⟨_, hc, hm⟩ := h.off_initial ht hx
  obtain ⟨_, hc', hm'⟩ := h.off_initial ht.le hy
  have hu (j : Fin (dim n)) : earlyClock p n t j = earlyClock p n (t+1) j := by
    rw [earlyClock, earlyClock, min_eq_right hy, min_eq_right hx]
  have hv (j : Fin (dim n)) : lateClock p n t j = lateClock p n (t+1) j := by
    rw [lateClock, lateClock, min_eq_right hm', min_eq_right hm]
  have hw (i : Fin (count n)) (b : Bool) : plane p n t i b = plane p n (t+1) i b := by
    simp [plane, radiusFactor, hc, hc']
  simp only [Blocks.clockCross, data]
  rw [(Fintype.equivFin (Axis n)).symm.sum_comp (fun j ↦
    (clocks p n t j - clocks p n (t+1) j) * clocks p n (s+1) j)]
  simp only [Axis, Fintype.sum_sum_type, clocks, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    hu, hv, hw, sub_self, zero_mul, sum_const_zero, add_zero, scalar_step, h.decrement_initial hx]

theorem Mature.defect_initial (h : Mature p n) (ht : t < n) (hs : s < n)
    (hx : (M₀ n:ℝ) ≤ r n (t+1)) (hy : (M₀ n:ℝ) ≤ r n (s+1)) :
    defect p n t s = 0 := by
  have he (i : Fin (count n + 3)) :
      (data p n).age i (s+1) = (data p n).age i (t+1) := by
    funext j
    simp only [data, Blocks.age, Record.floorProfile, h.signal_initial hs ht hy hx]
  have hh (i : Fin (count n + 3)) : (data p n).cost i t s = 0 := by
    simp [Blocks.cost, he i]
  have hd : (1 / √(N n:ℝ))^2 = 1/(N n:ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [defect, hh, sum_const_zero, add_zero, h.base_initial ht hx, h.base_initial hs hy,
    h.clock_initial ht hx, h.scalar_initial hx, h.scalar_initial hy, r]
  rw [show ((N n:ℝ) - ((t+1:ℕ):ℝ))/N n - ((N n:ℝ) - ((s+1:ℕ):ℝ))/N n =
      (((s+1:ℕ):ℝ) - ((t+1:ℕ):ℝ)) * (1 / (N n:ℝ)) by ring, ← hd]
  ring

theorem Mature.allowance_nonneg (h : Mature p n) (ht : t < n) (hs : s < n) :
    0 ≤ (data p n).allowance n t s := by
  have hd (j : ℕ) : (data p n).left n j = r n j := by simp [Blocks.left, data, r, N]
  rw [Blocks.allowance, hd, hd]
  split
  · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.log_le_log
      (zero_lt_one.trans_le (r_ge h.pos ht)) ‹_›))
  have hl := log_ge h.horizon
  have hk : 0 ≤ (data p n).k := by
    change 0 ≤ 1 / 64 / L n
    positivity
  exact mul_nonneg (by positivity) (le_min zero_le_one (sub_nonneg.mpr (Real.log_le_log
    (zero_lt_one.trans_le (r_ge h.pos hs)) (le_of_not_ge ‹_›))))

/-- At least one of the two remaining times is strictly below the first cutoff. -/
def ActiveComparisons (p : Params) (n : ℕ) : Prop :=
  ∀ t < n, ∀ s < n, t ≠ s → min (r n (t+1)) (r n (s+1)) < (M₀ n:ℝ) →
    defect p n t s ≤ (data p n).allowance n t s

theorem Mature.comparisons (h : Mature p n) (ha : ActiveComparisons p n) :
    Comparisons p n := by
  intro t ht s hs hne
  rcases lt_or_ge (min (r n (t+1)) (r n (s+1))) (M₀ n:ℝ) with hh | hh
  · exact ha t ht s hs hne hh
  obtain ⟨hx, hy⟩ := le_min_iff.mp hh
  rw [h.defect_initial ht hs hx hy]
  exact h.allowance_nonneg ht hs

theorem uniform_of_active (hp : Allowed p) (hk : 0 ≤ p.K)
    (ha : ∀ᶠ n : ℕ in atTop, ActiveComparisons p n) : UniformComparisons := by
  refine ⟨p, hp, hk, ?_⟩
  filter_upwards [eventually_mature hp.toValid, ha] with n hm he
  exact hm.comparisons he

end LastIterate.Lower.Construction
