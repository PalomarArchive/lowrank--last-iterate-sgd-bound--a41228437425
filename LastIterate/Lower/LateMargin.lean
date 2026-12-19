module

public import LastIterate.Lower.LateWindow

/-!
# Absorbing the squared amplitude costs using the base margin
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {c C : ℝ}

theorem Mature.heightCost_le (h : Mature p n) (hp : Allowed p) :
    heightCost p n ≤ 13000 * L n := by
  have hh := sum_le_sum (s := univ) (f := scaleWeight n) (g := fun _ ↦ (1:ℝ))
    (fun i _ ↦ (weight_bounds h.horizon _).2)
  rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  have hb := B_pos h.many
  rw [heightCost]
  linarith only [h.cubic,log_ge h.horizon,hh,count_le h.horizon,
    mul_le_of_le_one_left (by positivity : 0 ≤ B n^3) hp.eta.2]

theorem Mature.heightCost_travel (h : Mature p n) (hp : Allowed p) (t s : ℕ) :
    heightCost p n * (lam n (t+1)-lam n (s+1))^2 ≤
      13000000000 / L n * travel n t s ^ 2 := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  apply (mul_le_mul_of_nonneg_right (h.heightCost_le hp) (sq_nonneg _)).trans
  rw [travel,mul_pow,← mul_assoc (13000000000 / L n),sub_sq_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [pow_le_pow_left₀ hl.le (log_upper h.pos h.many) 2]

/-- The normalized estimate has no dependence on the strength of the fast ramps
or the common prefactor used to insert the late blocks. -/
def LateComparisons (p : Params) (c C : ℝ) (n : ℕ) : Prop :=
  ∀ t < n, cutoff n ≤ t → ∀ s < n, cutoff n ≤ s → t ≠ s →
    log (r n (s+1)) - log (r n (t+1)) < B n → switched n t s →
    c * fastBudget n t s - C / L n * min 1 (distance n t s) ≤ lateGain p n t s

theorem Mature.absorb (h : Mature p n) (hp : Primed p)
    (hc : 0 ≤ C) (hσ : p.σ * (C + 13000000000) ≤ baseCoeff p) (hf : p.ζ^2 ≤ p.σ * c)
    (t s : ℕ) (he : c * fastBudget n t s - C / L n * min 1 (distance n t s) ≤
      lateGain p n t s) :
    p.ζ^2 * fastBudget n t s - baseCoeff p / L n * budget n t s ≤
      p.σ * (lateGain p n t s - heightCost p n * (lam n (t+1)-lam n (s+1))^2) := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hs := hp.sigma.1
  have ha : p.σ * (C / L n) ≤ baseCoeff p / L n := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hs,hσ]) hl.le
  have hb : p.σ * (13000000000 / L n) ≤ baseCoeff p / L n := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hσ,mul_nonneg hs hc]) hl.le
  rw [budget]
  linarith only [mul_le_mul_of_nonneg_right ha (by unfold distance; positivity :
    0 ≤ min 1 (distance n t s)),mul_le_mul_of_nonneg_right hb (sq_nonneg (travel n t s)),
    mul_le_mul_of_nonneg_right hf (fastBudget_nonneg n t s),
    mul_le_mul_of_nonneg_left (sub_le_sub he (h.heightCost_travel hp.toAllowed t s)) hs]

theorem Mature.remaining (h : Mature p n) (hp : Primed p) (hb : (10:ℝ)^20 ≤ B n)
    (hC : 0 ≤ C) (hσ : p.σ * (C + 13000000000) ≤ baseCoeff p) (hf : p.ζ^2 ≤ p.σ * c)
    (he : LateComparisons p c C n) : RemainingComparisons p n := by
  intro t ht hc s hs hd hne hu
  have hg : c * fastBudget n t s - C / L n * min 1 (distance n t s) ≤ lateGain p n t s := by
    by_cases ha : switched n t s
    · exact he _ ht hc _ hs hd hne hu ha
    rw [h.fast_zero ha,h.before_switch ht hs ha,mul_zero]
    have hl := zero_lt_one.trans_le (log_ge h.horizon)
    exact sub_le_self _ (by unfold distance; positivity)
  linarith only [h.base_margin hp hb ht hs hc hd hne hu, h.absorb hp hC hσ hf t s hg,
    h.gap_eq hp.toAllowed t s]

end LastIterate.Lower.Construction
