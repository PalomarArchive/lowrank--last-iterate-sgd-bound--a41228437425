module

public import LastIterate.Lower.Cubic

/-!
# Exact contributions of the two records of variable width
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n t s : ℕ} {p : Params}

theorem cubic_formula {b : ℝ} (hb : 0 < b) (x : ℝ) :
    cubicGain b x = b^2*x/4 - b^3/2 * ratio (x/b) := by
  rw [cubicGain, tangentGap]
  field_simp
  ring

private theorem width_eq {w : ℝ} (hw : 0 < w) (a b u v : ℝ) :
    idealTerm a b (w * exp u) (w * exp v) = a*b*(ratio (v-u)-1)/2 := by
  rw [idealTerm, ratio, Real.exp_sub]
  have hu := Real.exp_pos u
  have hv := Real.exp_pos v
  field_simp
  ring

theorem single_ideal (hm : 2 ≤ stages n) (a x : ℕ → ℝ) (t s : ℕ) :
    (single n a x).ideal t s =
      a t * a s * (ratio ((x s - x t)/B n) - 1) / 2 := by
  simp only [single, Mixture.ideal, Fintype.sum_unique]
  rw [width_eq (zero_lt_one.trans_le (wmin_ge hm)), ← sub_div]

theorem single_directed (hm : 2 ≤ stages n) (a x : ℕ → ℝ) (t s : ℕ) :
    (single n a x).directed t s =
      (a (t+1)^2 - a (s+1)^2)/4 + (a (t+1)-a (s+1))^2/4 +
      a (t+1) * a (s+1) / 2 * ratio ((x (s+1) - x (t+1))/B n) := by
  rw [Mixture.directed, single_ideal hm, single_ideal hm, sub_self, zero_div, ratio_zero]
  ring

theorem Mature.widening_gap (h : Mature p n) (hp : Allowed p) (t s : ℕ) :
    p.γ / L n * (B n^2/4 - p.K) * (ξ n (s+1) - ξ n (t+1)) -
      (widening p n).directed t s =
    p.γ / L n * (cubicGain (B n) (ξ n (s+1) - ξ n (t+1)) -
      p.K * (ξ n (s+1) - ξ n (t+1))) := by
  have hg := hp.gamma.1
  have hb := B_pos h.many
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  rw [widening, single_directed h.many, sub_self, sub_self, Real.mul_self_sqrt
    (by positivity : 0 ≤ p.γ * B n^3/L n), cubic_formula hb]
  ring

noncomputable def driftGain (p : Params) (n t s : ℕ) :=
  let X := drift n (y n (s+1)) - drift n (y n (t+1))
  p.η * (B n^2*X/4 - B n^3/2 * lam n (t+1) * lam n (s+1) * ratio (X/B n))

private theorem aux_identity (q a b x y d u v : ℝ) (he : q^2 = a*b) :
    a * ((-(b*y^2)/4 + v) - (-(b*x^2)/4 + u)) -
        (((q*x)^2 - (q*y)^2)/4 + (q*x-q*y)^2/4 + q*x*(q*y)/2*d) =
      a * ((v-u-b/2*x*y*d) - b*(x-y)^2/4) := by
  linear_combination (-x^2/2 + x*y/2 - x*y*d/2) * he

theorem Mature.drifting_gap (h : Mature p n) (hp : Allowed p) (t s : ℕ) :
    p.σ * (auxHeight p n (s+1) - auxHeight p n (t+1)) -
      (drifting p n).directed t s =
    p.σ * (driftGain p n t s - p.η * B n^3 * (lam n (t+1)-lam n (s+1))^2 / 4) := by
  have hb := B_pos h.many
  have hu := hp.eta.1
  have hq : (√p.σ * √(p.η * B n^3))^2 = p.σ * (p.η * B n^3) := by
    rw [mul_pow, Real.sq_sqrt hp.sigma.1, Real.sq_sqrt (by positivity)]
  simp only [drifting, single_directed h.many, auxHeight, driftGain, neg_mul]
  rw [aux_identity _ _ _ _ _ _ _ _ hq]
  ring

end LastIterate.Lower.Construction
