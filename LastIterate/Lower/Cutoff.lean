module

public import LastIterate.Lower.Inactive

/-!
# Moving the source to the first cutoff

All signals dominate their initial profiles at every age. While the logarithmic
clock is stopped, extending the source history therefore only increases the
truncated cost against a later target. The slack decreases in the same direction.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Filter Finset

variable {n t s u : ℕ} {p : Params}

noncomputable def cutoff (n : ℕ) := N n - M₀ n - 1

theorem Mature.pad_lt (h : Mature p n) : pad n < M₀ n := by
  by_contra! hh
  have he := h.stopped le_rfl (by rw [terminal_time]; exact_mod_cast hh)
  have hu := terminal_ξ h.pos h.many
  linarith only [he, hu, h.stretch]

theorem Mature.M₀_lt (h : Mature p n) : M₀ n < N n := by
  have hm := h.many
  have hN : 0 < N n := h.pos.trans_le (Nat.le_add_right _ _)
  exact Nat.div_lt_self hN (one_lt_pow₀ hm (by omega))

theorem Mature.cutoff_lt (h : Mature p n) : cutoff n < n := by
  have := h.pad_lt
  have := h.pos
  unfold cutoff N
  omega

theorem Mature.at_cutoff (h : Mature p n) : r n (cutoff n+1) = M₀ n := by
  have hh := h.M₀_lt
  rw [r, ← Nat.cast_sub (by unfold cutoff; omega)]
  congr 1
  unfold cutoff
  omega

theorem Mature.before (h : Mature p n) (ht : t ≤ cutoff n) :
    (M₀ n:ℝ) ≤ r n (t+1) := h.at_cutoff.ge.trans (time_antitone n (Nat.succ_le_succ ht))

theorem Mature.after (h : Mature p n) (ht : cutoff n ≤ t) :
    r n (t+1) ≤ (M₀ n:ℝ) := (time_antitone n (Nat.succ_le_succ ht)).trans h.at_cutoff.le

theorem hat_total (n t : ℕ) :
    ∑ i : Fin (5 * stages n + 1), hat i.val (z n t) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ hat i (z n t))]
  have hz := z_nonneg n t
  have hh := z_le n t
  have hl := Nat.floor_le hz
  have hi : ⌊z n t⌋₊ < 5 * stages n + 1 := Nat.lt_succ_of_le (by exact_mod_cast hl.trans hh)
  simp only [hat_eq hz, sum_add_distrib, sum_ite_eq', mem_range, ite_eq_left hi]
  split
  · ring
  · have he : ⌊z n t⌋₊ = 5 * stages n := by omega
    rw [he] at hl ⊢
    linarith only [hh, hl]

theorem Mature.main_initial (h : Mature p n) (ht : t ≤ n) (hx : (M₀ n:ℝ) ≤ r n t)
    (j : ℕ) : main p n t j = Q (wmin n)^j := by
  have hz := h.z_zero ((h.stopped ht hx).le.trans (B_pos h.many).le)
  unfold main
  rw [sum_eq_single (0 : Fin (5*stages n+1))]
  · simp [mainWeight, hz, amp]
  · intro i _ hi
    have hi' : (1:ℝ) ≤ i.val := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    rw [mainWeight, hz, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      max_eq_right (sub_nonpos.mpr hi'), mul_zero, zero_mul]
  · simp

theorem Mature.main_ge (h : Mature p n) (s j : ℕ) : Q (wmin n)^j ≤ main p n s j := by
  have hW := wmin_ge h.many
  have hq := (q_bounds hW).1
  conv_lhs => rw [← one_mul (Q (wmin n)^j), ← hat_total n s, sum_mul]
  apply sum_le_sum
  intro i _
  have ha : 1 ≤ amp p n i.val :=
    calc
      1 = amp p n 0 := by simp [amp]
      _ ≤ _ := h.admissible.mono (Nat.zero_le _)
  have hb : wmin n ≤ wmin n * 4^i.val :=
    le_mul_of_one_le_right (zero_le_one.trans hW) (one_le_pow₀ (by norm_num))
  have hx : 0 ≤ hat i.val (z n s) := le_max_right _ _
  exact mul_le_mul (le_mul_of_one_le_left hx ha)
    (pow_le_pow_left₀ hq (Q_mono (zero_lt_one.trans_le hW) hb) j) (pow_nonneg hq j)
    (mul_nonneg (zero_le_one.trans ha) hx)

theorem Mature.age_ge (h : Mature p n) (hp : Allowed p) (ht : t ≤ n) (hs : s ≤ n)
    (hx : (M₀ n:ℝ) ≤ r n t) (i : Fin (count n+3)) (j : ℕ) :
    (data p n).age i t j ≤ (data p n).age i s j := by
  simp only [Blocks.age, Record.floorProfile, data]
  apply add_le_add_left
  obtain ⟨hl, hc, _⟩ := h.off_initial ht hx
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · change main p n t j ≤ main p n s j
    rw [h.main_initial ht hx]
    exact h.main_ge _ _
  refine Fin.cases ?_ (fun b ↦ ?_) a
  · change slowRecord p n t j ≤ slowRecord p n s j
    rw [slowRecord, slowRecord, h.stopped ht hx, zero_div, Real.exp_zero, mul_one]
    have hW := wmin_ge h.many
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply pow_le_pow_left₀ (q_bounds hW).1
    exact Q_mono (zero_lt_one.trans_le hW) (le_mul_of_one_le_right (zero_le_one.trans hW)
      (Real.one_le_exp (div_nonneg (le_max_right _ _) (B_pos h.many).le)))
  refine Fin.cases ?_ (fun c ↦ ?_) b
  · change lateRecord p n t j ≤ lateRecord p n s j
    rw [show lateRecord p n t j = 0 by simp [lateRecord, hl]]
    exact (signal_shape hp.toValid h.horizon h.many s hs (Fin.succ (Fin.succ 0))).nonneg j
  change waveRecord p n c t j ≤ waveRecord p n c s j
  rw [show waveRecord p n c t j = 0 by
    simp [waveRecord, weight4, hl, hc, radiusFactor, Wave.coeff, Wave.weights]]
  exact (signal_shape hp.toValid h.horizon h.many s hs c.succ.succ.succ).nonneg j

theorem Mature.age_initial (h : Mature p n) (ht : t ≤ n) (hu : u ≤ n)
    (hx : (M₀ n:ℝ) ≤ r n t) (hy : (M₀ n:ℝ) ≤ r n u) (i : Fin (count n+3)) :
    (data p n).age i t = (data p n).age i u := by
  funext j
  simp only [Blocks.age, data, Record.floorProfile, h.signal_initial ht hu hx hy]

theorem Mature.cost_initial (h : Mature p n) (hp : Allowed p) (ht : t ≤ cutoff n)
    (hs : s < n) (i : Fin (count n + 3)) :
    (data p n).cost i t s ≤ (data p n).cost i (cutoff n) s := by
  have hc := h.cutoff_lt
  have h1 := ht.trans_lt hc
  have hh := h.before ht
  have hu := h.at_cutoff.ge
  have hl := local_of_slowChange hp.toValid h.horizon h.many (h.slowChange hp h.wide)
  have he : Record.delta ((data p n).age i) t =
      Record.delta ((data p n).age i) (cutoff n) := by
    funext j
    rw [Record.delta, Record.delta, h.age_initial h1.le hc.le
        (hh.trans (time_antitone n (Nat.le_succ _))) (hu.trans (time_antitone n (Nat.le_succ _))),
      h.age_initial h1 hc hh hu]
  rw [Blocks.cost, Blocks.cost, he, h.age_initial h1 hc hh hu]
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun j _ _ ↦
    mul_nonneg ((hl.age_order i hc).1 j) (sub_nonneg.mpr (h.age_ge hp hc hs hu i _)))

theorem Mature.initial_source (h : Mature p n) (hp : Allowed p) (ht : t ≤ cutoff n)
    (hs : s < n) : defect p n t s ≤ defect p n (cutoff n) s := by
  have hc := h.cutoff_lt
  have h1 := ht.trans_lt hc
  have hh := h.before ht
  have hu := h.at_cutoff.ge
  have he := h.defect_initial h1 hc hh hu
  have hz (i : Fin (count n+3)) : (data p n).cost i t (cutoff n) = 0 := by
    simp [Blocks.cost, h.age_initial h1 hc hh hu]
  simp only [defect, hz, sum_const_zero, h.clock_initial h1 hh] at he
  simp only [defect, h.clock_initial h1 hh, h.clock_initial hc hu]
  linarith only [he, sum_le_sum (s := univ) (fun i _ ↦ h.cost_initial hp ht hs i)]

theorem allowance_forward {j l : ℕ} (p : Params) (hjl : j < l) :
    (data p n).allowance n j l = (data p n).k / 8 *
      min 1 (log (r n (j+1)) - log (r n (l+1))) := by
  have hd (a : ℕ) : (data p n).left n a = r n a := by simp [Blocks.left, data, r, N]
  have he : r n (l+1) < r n (j+1) := sub_lt_sub_left
    (by exact_mod_cast Nat.succ_lt_succ hjl : ((j+1:ℕ):ℝ) < (l+1:ℕ)) _
  rw [Blocks.allowance, hd, hd, ite_eq_right he.not_ge]

theorem Mature.cut_source (h : Mature p n) (hp : Allowed p) (ht : t ≤ cutoff n)
    (hs : s < n) (hcs : cutoff n < s)
    (hb : defect p n (cutoff n) s ≤ (data p n).allowance n (cutoff n) s) :
    defect p n t s ≤ (data p n).allowance n t s := by
  apply (h.initial_source hp ht hs).trans (hb.trans _)
  rw [allowance_forward _ hcs, allowance_forward _ (ht.trans_lt hcs)]
  have hl := log_ge h.horizon
  have hk : 0 ≤ (data p n).k := by change 0 ≤ 1 / 64 / L n; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply min_le_min_left
  exact sub_le_sub (Real.log_le_log (zero_lt_one.trans_le (r_ge h.pos h.cutoff_lt))
    (time_antitone n (Nat.succ_le_succ ht))) le_rfl

end LastIterate.Lower.Construction
