module

public import LastIterate.Lower.MixtureData

/-!
# Uniform passage from finite histories to ideal cross coefficients

This removes all age sums from the remaining inequalities. Both the truncation
of the records and the replacement of the exact denominators are included.
The clocks and heights in the ideal cost are still the original finite ones.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ}

noncomputable def Mixture.directed {ι : Type} [Fintype ι] (A : Mixture ι) (t s : ℕ) :=
  A.ideal (t+1) (s+1) - A.ideal (t+1) (t+1)

noncomputable def idealRecord (p : Params) (n : ℕ) :
    Fin (count n + 3) → ℕ → ℕ → ℝ :=
  Fin.cases (principal p n).directed (Fin.cases (widening p n).directed
    (Fin.cases (drifting p n).directed (fun i ↦ (rotating p n i).directed)))

theorem Mature.frozen_to_ideal (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hc : cutoff n ≤ t) (hs : s < n) (hne : t ≠ s) (i : Fin (count n+3)) :
    |(data p n).frozenCost i t s - idealRecord p n i t s| ≤
      3 * floorCoeff n * motion n * spanLog n s t := by
  simp only [Blocks.frozenCost, data]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [signals, idealRecord, Fin.cases_zero, main_eq_profile, Mixture.directed]
    exact (h.principal_fits hp).estimate h ht hc hs hne
  refine Fin.cases ?_ (fun l ↦ ?_) j
  · simp only [signals, idealRecord, Fin.cases_zero, Fin.cases_succ, slow_eq_profile,
      Mixture.directed]
    exact (h.widening_fits hp).estimate h ht hc hs hne
  refine Fin.cases ?_ (fun k ↦ ?_) l
  · simp only [signals, idealRecord, Fin.cases_zero, Fin.cases_succ, late_eq_profile,
      Mixture.directed]
    exact (h.drifting_fits hp).estimate h ht hc hs hne
  simp only [signals, idealRecord, Fin.cases_succ, wave_eq_profile, Mixture.directed]
  exact (h.rotating_fits hp k).estimate h ht hc hs hne

theorem Mature.ideal_error (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hc : cutoff n ≤ t) (hs : s < n) (hne : t ≠ s) :
    |∑ i, (data p n).cost i t s - ∑ i, idealRecord p n i t s| ≤
      spanLog n s t / (16384 * L n^2) := by
  have he := sum_change (S := univ) (fun i _ ↦ h.frozen_to_ideal hp ht hc hs hne i)
  rw [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, ← mul_assoc] at he
  have hq : |∑ i, (data p n).frozenCost i t s - ∑ i, idealRecord p n i t s| ≤
      spanLog n s t / (32768 * L n^2) := by
    apply he.trans
    simpa only [div_eq_inv_mul, mul_one] using
      mul_le_mul_of_nonneg_right h.freeze_coeff (spanLog_nonneg n s t)
  apply (abs_sub_le _ (∑ i, (data p n).frozenCost i t s) _).trans
  apply (add_le_add (h.freeze_error hp ht hs) hq).trans
  exact le_of_eq (by ring)

noncomputable def idealCost (p : Params) (n t s : ℕ) :=
  profileHeight p n (t+1) - profileHeight p n (s+1) +
  cross (earlyClock p n) t s + cross (lateClock p n) t s +
  cross (fun j a ↦ plane p n j a.1 a.2) (ι := Fin (count n) × Bool) t s +
  (principal p n).directed t s + (widening p n).directed t s +
  (drifting p n).directed t s + ∑ i, (rotating p n i).directed t s

theorem Mature.profile_le (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hc : cutoff n ≤ t) (hs : s < n) (hne : t ≠ s) :
    profileCost p n t s ≤ idealCost p n t s + (data p n).allowance n t s / 4 := by
  have he := (abs_le.mp ((h.ideal_error hp ht hc hs hne).trans (h.quarter ht hs))).2
  have hh : ∑ i, idealRecord p n i t s = (principal p n).directed t s +
      ((widening p n).directed t s + ((drifting p n).directed t s +
      ∑ i, (rotating p n i).directed t s)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [idealRecord, Fin.cases_zero, Fin.cases_succ]
  rw [hh] at he
  unfold profileCost idealCost
  linarith only [he]

/-- The estimates after removing every age sum. Only ordered pairs
with both remaining times between the padding and the first cutoff occur. -/
def IdealComparisons (p : Params) (n : ℕ) : Prop :=
  ∀ t < n, cutoff n ≤ t → ∀ s < n, cutoff n ≤ s → t ≠ s →
    idealCost p n t s ≤
      if B n ≤ log (r n (s+1)) - log (r n (t+1)) then -3 * (stages n:ℝ)^4
      else (data p n).allowance n t s / 4

theorem Mature.interval (h : Mature p n) (hp : Allowed p) (ha : IdealComparisons p n) :
    IntervalComparisons p n := by
  intro t ht hc s hs hd hne
  have he := ha t ht hc s hs hd hne
  have hu := h.profile_le hp ht hc hs hne
  have hv := h.allowance_nonneg ht hs
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [ite_eq_left hl]
    split_ifs at he
    · linarith only [he, hu, hv, pow_nonneg (Nat.cast_nonneg (α := ℝ) (stages n)) 4]
    linarith only [he, hu, hv]
  rw [ite_eq_right hl.not_gt]
  split_ifs at he with hgap
  · rw [ite_eq_right hgap.not_gt]
    linarith only [he, hu, h.allowance_le_one ht hl.le, one_le_pow₀ (n := 4) h.one_le]
  rw [ite_eq_left (lt_of_not_ge hgap)]
  linarith only [he, hu]

/-- All constants are fixed before either the horizon or the two depths. -/
def IdealFamily : Prop :=
  ∃ p : Params, Allowed p ∧ 0 ≤ p.K ∧ ∀ᶠ n : ℕ in atTop, IdealComparisons p n

theorem IdealFamily.interval (h : IdealFamily) : IntervalFamily := by
  obtain ⟨p, hp, hk, he⟩ := h
  refine ⟨p, hp, hk, ?_⟩
  filter_upwards [eventually_mature hp.toValid, he] with n hm ha
  exact hm.interval hp ha

theorem IdealFamily.sharp (h : IdealFamily) : SharpWR ∧ SharpWOR :=
  h.interval.sharp

theorem IdealFamily.no_power_saving (h : IdealFamily) {δ : ℝ} (hd : 0 < δ) :
    ¬ ImprovedWR δ ∧ ¬ ImprovedWOR δ :=
  h.interval.no_power_saving hd

end LastIterate.Lower.Construction
