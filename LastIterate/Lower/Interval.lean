module

public import LastIterate.Lower.ScalarCost

/-!
# Sufficient comparison on the final interval alone

Only the logarithmic clocks, the planes and the exponential records remain.
For a backward separation of at least one ramp width the manuscript proves
a large surplus. A surplus of twice the fourth power of the stage count
already covers comparisons with all earlier queries.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ}

noncomputable def profileHeight (p : Params) (n t : ℕ) :=
  ψ p n t + p.γ / L n * (B n^2/4 - p.K) * ξ n t +
    p.σ * (auxHeight p n t + clockHeight p n t - ∑ i, waveCharge p n t i)

noncomputable def cross {ι : Type} [Fintype ι] (X : ℕ → ι → ℝ) (t s : ℕ) :=
  ∑ i, (X t i - X (t+1) i) * (X (s+1) i - X (t+1) i)

/-- The cost after deleting the scalar coordinate and its height. -/
noncomputable def profileCost (p : Params) (n t s : ℕ) :=
  profileHeight p n (t+1) - profileHeight p n (s+1) +
  cross (earlyClock p n) t s + cross (lateClock p n) t s +
  cross (fun j a ↦ plane p n j a.1 a.2) (ι := Fin (count n) × Bool) t s +
  ∑ i, (data p n).cost i t s

theorem full_cost (p : Params) (n t s : ℕ) :
    defect p n t s = profileCost p n t s + scalarCost n t s := by
  have he (q : ℕ) : (data p n).clockCross t q =
      ∑ i, (clocks p n t i - clocks p n (t+1) i) * clocks p n (q+1) i :=
    (Fintype.equivFin (Axis n)).symm.sum_comp (fun j ↦
      (clocks p n t j - clocks p n (t+1) j) * clocks p n (q+1) j)
  have hh (q : ℕ) : (data p n).base q = profileHeight p n q + r n q / N n := by
    change base p n q = _
    unfold profileHeight base earlyHeight
    ring
  simp only [defect, he, hh, profileCost, Axis, Fintype.sum_sum_type, clocks,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, scalar_step, cross, mul_sub,
    sum_sub_distrib, scalarCost]
  ring

theorem Mature.allowance_le_one (h : Mature p n) (ht : t < n) (hs : s ≤ t) :
    (data p n).allowance n t s ≤ 1 := by
  rw [allowance_backward _ hs]
  have hh : log (r n (s+1)) ≤ L n :=
    Real.log_le_log (zero_lt_one.trans_le (r_ge h.pos (hs.trans_lt ht)))
      (sub_le_self _ (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left (le_trans
    (sub_le_self _ (Real.log_nonneg (r_ge h.pos ht))) hh) (sq_nonneg _)).trans
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  change (1 / 64 / L n)^2 * L n ≤ 1
  field_simp
  linarith only [h.log_big]

theorem Mature.long_backward (h : Mature p n) (ht : t < n)
    (hd : r n (t+1) ≤ threshold n) :
    B n ≤ log (r n (cutoff n+1)) - log (r n (t+1)) := by
  have hm := h.many
  have hm' : 0 < stages n := by omega
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  have h0 := M₀_pos h.pos h.many
  rw [h.at_cutoff, ← Real.log_div (by positivity) hr.ne']
  have he : (stages n:ℝ)^100 ≤ M₀ n / r n (t+1) := by
    rw [le_div_iff₀ hr, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (stages n:ℝ)^100)).mp hd
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow, Nat.cast_ofNat] at hh
  exact hh

theorem Mature.first_le (h : Mature p n) (hd : r n (t+1) ≤ threshold n) :
    defect p n t 0 ≤ defect p n t (cutoff n) + (stages n:ℝ)^4 := by
  have he := h.defect_target t (Nat.zero_le _) le_rfl
  have hN : 0 < N n := h.pos.trans_le (Nat.le_add_right _ _)
  have hl : slope n t = (stages n:ℝ)^4 / N n := by
    unfold threshold at hd
    rw [slope, decrement, ite_eq_left hd, ← div_mul_eq_div_div,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  rw [hl] at he
  have hu : r n (0+1) - r n (cutoff n+1) ≤ N n :=
    (sub_le_self _ (zero_le_one.trans (r_ge h.pos h.cutoff_lt))).trans
      (sub_le_self _ (Nat.cast_nonneg _))
  have hh := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (stages n:ℝ)^4 / N n by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hh
  linarith only [he, hh]

/-- Sufficient directed estimates for the explicit records, with both remaining
times in the interval from the padding to the first cutoff. -/
def IntervalComparisons (p : Params) (n : ℕ) : Prop :=
  ∀ t < n, cutoff n ≤ t → ∀ s < n, cutoff n ≤ s → t ≠ s →
    profileCost p n t s ≤
      if t < s then (data p n).allowance n t s
      else if log (r n (s+1)) - log (r n (t+1)) < B n then
        (data p n).allowance n t s / 2
      else -2 * (stages n:ℝ)^4

theorem Mature.interval_backward (h : Mature p n) (ha : IntervalComparisons p n)
    (ht : t < n) (hs : cutoff n ≤ s) (hst : s < t) :
    defect p n t s ≤ (data p n).allowance n t s ∧
      (B n ≤ log (r n (s+1)) - log (r n (t+1)) → defect p n t s ≤ -(stages n:ℝ)^4) := by
  have he := ha t ht (hs.trans hst.le) s (hst.trans ht) hs hst.ne'
  rw [ite_eq_right hst.not_gt] at he
  have hc := h.scalar_absorbed ht hs hst.le
  rw [full_cost]
  split_ifs at he with hd
  · exact ⟨by linarith only [hc, he], fun hv ↦ (hd.not_ge hv).elim⟩
  have hh : profileCost p n t s + scalarCost n t s ≤ -(stages n:ℝ)^4 := by
    linarith only [he, hc, h.allowance_le_one ht hst.le,
      show 1 ≤ (stages n:ℝ)^4 from one_le_pow₀ h.one_le]
  exact ⟨hh.trans ((neg_nonpos.mpr (by positivity)).trans
    (h.allowance_nonneg ht (hst.trans ht))), fun _ ↦ hh⟩

theorem Mature.tail (h : Mature p n) (ha : IntervalComparisons p n) :
    TailComparisons p n := by
  intro t ht hct s hs hs' hne
  rcases hs' with hcs | ⟨rfl, hd⟩
  · rcases lt_or_gt_of_ne hne with hl | hl
    · have he := ha t ht hct s hs hcs hne
      rw [ite_eq_left hl] at he
      rw [full_cost]
      exact (add_le_of_nonpos_right (scalarCost_forward n hl.le)).trans he
    exact (h.interval_backward ha ht hcs hl).1
  have hu := h.long_backward ht hd
  have hl : cutoff n < t := lt_of_le_of_ne hct (by
    intro he
    rw [he, sub_self] at hu
    exact (B_pos h.many).not_ge hu)
  have hh := (h.interval_backward ha ht le_rfl hl).2 hu
  apply (h.first_le hd).trans
  apply le_trans _ (h.allowance_nonneg ht hs)
  linarith only [hh]

/-- The uniform analytic estimate on one terminal interval. -/
def IntervalFamily : Prop :=
  ∃ p : Params, Allowed p ∧ 0 ≤ p.K ∧ ∀ᶠ n : ℕ in atTop, IntervalComparisons p n

theorem IntervalFamily.tail (h : IntervalFamily) : TailFamily := by
  obtain ⟨p, hp, hk, he⟩ := h
  refine ⟨p, hp, hk, ?_⟩
  filter_upwards [eventually_mature hp.toValid, he] with n hm ha
  exact hm.tail ha

theorem IntervalFamily.sharp (h : IntervalFamily) : SharpWR ∧ SharpWOR :=
  h.tail.sharp

theorem IntervalFamily.no_power_saving (h : IntervalFamily) {δ : ℝ} (hd : 0 < δ) :
    ¬ ImprovedWR δ ∧ ¬ ImprovedWOR δ :=
  h.tail.no_power_saving hd

end LastIterate.Lower.Construction
