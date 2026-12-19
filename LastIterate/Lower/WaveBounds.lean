module

public import LastIterate.Lower.ShortClock

/-!
# Three normalized bounds on the finite dyadic rotation sum
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ} {U K C c : ℝ}

/-- Grid pairs for which the late comparison is used. -/
structure Window (n t s : ℕ) : Prop where
  ht : t < n
  hc : cutoff n ≤ t
  hs : s < n
  hd : cutoff n ≤ s
  ne : t ≠ s
  gap : log (r n (s+1)) - log (r n (t+1)) < B n
  active : switched n t s

noncomputable def edgeUnit (n t s : ℕ) := min 1 (distance n t s) / L n
noncomputable def waveSum (p : Params) (n t s : ℕ) := ∑ i, waveGain p n t s i
noncomputable def sourceWeight (n t : ℕ) := weight n (y n (t+1))
noncomputable def massAt (n t s : ℕ) := weightMass n (y n (t+1)) (y n (s+1))

/-- K is uniform in the size U of the bounded interval. C and c may depend on U. -/
structure WaveBounds (p : Params) (n t s : ℕ) (U K C c : ℝ) : Prop where
  forward : 1 ≤ y n (s+1) - y n (t+1) →
    -(K * p.ε^2 * massAt n t s) - C * edgeUnit n t s ≤ waveSum p n t s
  backward : y n (s+1) < y n (t+1) →
    -(K * p.ε^2 * sourceWeight n t) - C * edgeUnit n t s ≤ waveSum p n t s
  local_gain : lateDistance n t s ≤ U →
    c * p.ε * sourceWeight n t * lateDistance n t s ^ 2 - C * edgeUnit n t s ≤ waveSum p n t s

/-- The amplitude can be taken arbitrarily small after fixing the frequency window. -/
def WaveFamily : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ U : ℝ, 4 ≤ U → ∃ c : ℝ, 0 < c ∧
    ∀ e : ℝ, 0 < e → ∃ (p : Params) (C : ℝ), Allowed p ∧ 0 < p.ε ∧ p.ε ≤ e ∧
      0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t s, Window n t s → WaveBounds p n t s U K C c

theorem Mature.edge_nonneg (h : Mature p n) (t s : ℕ) : 0 ≤ edgeUnit n t s := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  unfold edgeUnit distance
  positivity

theorem Mature.source_pos (h : Mature p n) (t : ℕ) : 0 < sourceWeight n t :=
  (weight_bounds h.horizon _).1

theorem Mature.source_fast (h : Mature p n) (w : Window n t s)
    (hd : y n (s+1) - y n (t+1) ≤ 1) :
    fastBudget n t s / 2 ≤ sourceWeight n t * lateDistance n t s ^ 2 := by
  have hw := h.source_pos t
  by_cases he : reached n t s
  · have hy := h.y_reached w.ht w.hs he
    have hg : 2 ≤ (stages n:ℝ)*B n := by
      linarith only [mul_le_mul_of_nonneg_right h.big (B_pos h.many).le,h.wide]
    have hh : 1/2 ≤ sourceWeight n t := by
      apply h.weight_high
      rcases le_max_iff.mp hy with hy | hy <;> linarith only [hy,hg,hd]
    have hb := (h.fast_cap w.ht w.hs).trans (pow_le_pow_left₀ (le_min
      (abs_nonneg _) (B_pos h.many).le) (min_le_left _ _) 2)
    linarith only [hb,mul_le_mul_of_nonneg_right hh (sq_nonneg (lateDistance n t s))]
  rw [fastBudget,ite_eq_right he,zero_div]
  positivity

theorem Mature.local_clock (h : Mature p n) (hp : Allowed p)
    (w : Window n t s) (hd : y n (s+1) - y n (t+1) ≤ 1) :
    -(1300000 * p.ρ * sourceWeight n t * lateDistance n t s ^ 2) - 450 * edgeUnit n t s ≤
      smoothGain p n t s := by
  have he := h.edge_nonneg t s
  have hv := mul_nonneg (mul_nonneg hp.rho.1 (h.source_pos t).le) (sq_nonneg (lateDistance n t s))
  rcases le_or_gt (lateDistance n t s) 1 with hu | hu
  · rcases (y_nonneg n (t+1)).eq_or_lt with ha | ha
    · have hg := h.smooth_edge hp w.ht w.hs ha.symm hu
      rw [div_mul_eq_mul_div, mul_div_assoc] at hg
      unfold edgeUnit at *
      linarith only [hg,hv,mul_le_of_le_one_left he hp.rho.2]
    unfold sourceWeight at *
    linarith only [hv,he,(abs_le.mp (h.smooth_short hp w.ht w.hs ha hu)).1]
  rcases lt_or_ge (y n (s+1)) (y n (t+1)) with hx | hx
  · have hg := h.smooth_backward hp w.ht w.hs hx
    change p.ρ * sourceWeight n t * _ ≤ _ at hg
    have hw := mul_nonneg hp.rho.1 (h.source_pos t).le
    linarith only [hg,he,hw,mul_nonneg hw (Real.exp_pos (lateDistance n t s / 8)).le,
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hu.le) hw]
  have hl : lateDistance n t s ≤ 1 := by
    rw [lateDistance,abs_of_nonneg (sub_nonneg.mpr hx)]
    exact hd
  exact (hu.not_ge hl).elim

end LastIterate.Lower.Construction
