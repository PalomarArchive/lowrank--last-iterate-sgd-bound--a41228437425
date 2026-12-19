module

public import LastIterate.Lower.Surplus

/-!
# The cubic gain of a widening exponential record

Use the exponential quotient for tanh(x/2). The derivative of the
difference between its tangent and the quotient is half the square
of the quotient. The mean value theorem on the last half of an interval
gives a uniform lower bound through the transition from cubic to linear.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

noncomputable def ratio (x : ℝ) := (exp x - 1) / (exp x + 1)
noncomputable def tangentGap (x : ℝ) := x/2 - ratio x

theorem ratio_neg (x : ℝ) : ratio (-x) = -ratio x := by
  have hx := Real.exp_pos x
  rw [ratio, ratio, Real.exp_neg]
  field_simp
  ring

theorem ratio_zero : ratio 0 = 0 := by simp [ratio]

theorem ratio_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ratio x :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)) (by positivity)

theorem tangent_zero : tangentGap 0 = 0 := by simp [tangentGap, ratio_zero]

theorem tangent_derivative (x : ℝ) : HasDerivAt tangentGap (ratio x ^ 2 / 2) x := by
  have hu := (Real.hasDerivAt_exp x).sub_const 1
  have hv := (Real.hasDerivAt_exp x).add_const 1
  have he := ((hasDerivAt_id' x).div_const 2).sub
    (hu.div hv (by positivity : exp x + 1 ≠ 0))
  convert he using 1
  · rfl
  unfold ratio
  field_simp
  ring

theorem tangent_step {x y : ℝ} (h : x < y) :
    ∃ u ∈ Set.Ioo x y, tangentGap y - tangentGap x = (ratio u ^ 2 / 2) * (y-x) := by
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope tangentGap h
    (fun u _ ↦ (tangent_derivative u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (tangent_derivative u).differentiableAt.differentiableWithinAt)
  rw [(tangent_derivative u).deriv] at he
  exact ⟨u,hu,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

theorem tangent_mono : Monotone tangentGap := by
  intro x y h
  rcases h.eq_or_lt with rfl | hh
  · exact le_rfl
  obtain ⟨u,_,he⟩ := tangent_step hh
  exact sub_nonneg.mp ((mul_nonneg (by positivity) (sub_nonneg.mpr hh.le)).trans he.ge)

theorem ratio_le {x : ℝ} (hx : 0 ≤ x) : ratio x ≤ x/2 :=
  sub_nonneg.mp (tangent_zero.ge.trans (tangent_mono hx))

theorem ratio_lower {x : ℝ} (hx : 0 ≤ x) : min 1 x / 3 ≤ ratio x := by
  apply le_trans (b := x/(x+2))
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rcases le_total x 1 with h | h
    · rw [min_eq_right h]
      linarith only [mul_le_mul_of_nonneg_left h hx]
    rw [min_eq_left h]
    linarith only [h]
  rw [ratio, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Real.add_one_le_exp x]

theorem tangent_bounds {x : ℝ} (hx : 0 ≤ x) :
    x * min (x^2) 1 / 144 ≤ tangentGap x ∧ tangentGap x ≤ x^3/8 := by
  rcases hx.eq_or_lt with rfl | hp
  · norm_num [tangent_zero]
  have hh : 0 ≤ x/2 := by positivity
  obtain ⟨u, hu, he⟩ := tangent_step (show x/2 < x by linarith)
  have hu0 := hh.trans hu.1.le
  have hv : min 1 x / 6 ≤ ratio u := by
    apply le_trans _ (ratio_lower hu0)
    have ht : min 1 x / 2 ≤ min 1 u :=
      le_min (by linarith only [min_le_left (1:ℝ) x])
        (by linarith only [min_le_right (1:ℝ) x,hu.1])
    linarith only [ht]
  have hw := pow_le_pow_left₀ (div_nonneg (le_min zero_le_one hx) (by norm_num)) hv 2
  have hmin : min (x^2) 1 = (min 1 x)^2 := by
    rcases le_total x 1 with h | h
    · rw [min_eq_right h, min_eq_left (pow_le_one₀ hx h)]
    rw [min_eq_left h, min_eq_right (one_le_pow₀ h), one_pow]
  constructor
  · rw [hmin]
    linarith only [mul_le_mul_of_nonneg_left hw hx, he, tangent_mono hh, tangent_zero]
  obtain ⟨v,hv,he⟩ := tangent_step hp
  have hv' := pow_le_pow_left₀ (ratio_nonneg hv.1.le)
    ((ratio_le hv.1.le).trans (by linarith only [hv.2] : v/2 ≤ x/2)) 2
  linarith only [mul_le_mul_of_nonneg_left hv' hx, he, tangent_zero]

noncomputable def cubicGain (b x : ℝ) := b^3 / 2 * tangentGap (x/b)

theorem cubic_odd (b x : ℝ) : cubicGain b (-x) = -cubicGain b x := by
  rw [cubicGain, cubicGain, neg_div, tangentGap, tangentGap, ratio_neg]
  ring

theorem cubic_bounds {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    x * min (x^2) (b^2) / 288 ≤ cubicGain b x ∧ cubicGain b x ≤ x^3/16 := by
  obtain ⟨h1,h2⟩ := tangent_bounds (div_nonneg hx hb.le)
  have hc : 0 ≤ b^3/2 := by positivity
  rw [div_pow, show min (x^2/b^2) 1 = min (x^2) (b^2) / b^2 by
    rw [← min_div_div_right (by positivity : 0 ≤ b^2), div_self (by positivity)]] at h1
  constructor
  · exact le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_left h1 hc)
  exact (mul_le_mul_of_nonneg_left h2 hc).trans (le_of_eq (by field_simp; ring))

end LastIterate.Lower.Construction
