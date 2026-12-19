module

public import LastIterate.Lower.BaseGap

/-!
# Exact directed cost of a rotating four-width mixture
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params}

noncomputable def spin (p : Params) (n t : ℕ) (i : Fin (count n)) :=
  Wave.coeff (32 * lam n t) (√p.ω * radiusFactor p n t i) (angle p n t i)

private theorem rescale_term {w : ℝ} (hw : 0 < w) (x y a b c : ℝ) :
    idealTerm (c*x) (c*y) (w*a) (w*b) = c^2 * (-x*y*(a/(a+b))) := by
  rw [idealTerm, ← mul_add, neg_div, mul_div_mul_left _ _ hw.ne']
  ring

theorem Mature.rotating_ideal (h : Mature p n) (hp : Allowed p) (t s : ℕ)
    (i : Fin (count n)) :
    (rotating p n i).ideal t s =
      p.σ * scaleWeight n i * Wave.kernel (spin p n t i) (spin p n s i) := by
  have hw := zero_lt_one.trans_le (wmin_ge h.many)
  have hi : 0 ≤ scaleWeight n i := (weight_bounds h.horizon _).1.le
  simp only [Mixture.ideal, rotating, weight4, rescale_term hw, mul_pow,
    Real.sq_sqrt hp.sigma.1, Real.sq_sqrt hi, ← mul_sum, Wave.kernel, spin]

noncomputable def pairCost (p : Params) (n t s : ℕ) (i : Fin (count n)) :=
  Wave.record (32 * lam n (t+1)) (32 * lam n (s+1))
    (√p.ω * radiusFactor p n (t+1) i) (√p.ω * radiusFactor p n (s+1) i)
    (angle p n (t+1) i) (angle p n (s+1) i)

theorem Mature.rotating_eq (h : Mature p n) (hp : Allowed p) (t s : ℕ)
    (i : Fin (count n)) :
    (rotating p n i).directed t s = p.σ * scaleWeight n i * pairCost p n t s i := by
  rw [Mixture.directed,h.rotating_ideal hp,h.rotating_ideal hp,← mul_sub]
  rfl

noncomputable def circleCost (p : Params) (n t s : ℕ) (i : Fin (count n)) :=
  Wave.plane (√(freqScale n i) * radiusFactor p n (t+1) i)
    (√(freqScale n i) * radiusFactor p n t i)
    (√(freqScale n i) * radiusFactor p n (s+1) i)
    (angle p n (t+1) i) (angle p n (s+1) i) (p.ω / freqScale n i)

theorem angle_prev (p : Params) (n t : ℕ) (i : Fin (count n)) :
    angle p n t i = angle p n (t+1) i + p.ω / freqScale n i := by
  rw [angle, r_step n t, mul_add, mul_one, add_div]
  rfl

theorem Mature.plane_eq (h : Mature p n) (hp : Allowed p) (t s : ℕ)
    (i : Fin (count n)) :
    cross (fun j ↦ plane p n j i) t s = p.σ * scaleWeight n i * circleCost p n t s i := by
  have hk := freq_pos i
  have hi : 0 ≤ scaleWeight n i := (weight_bounds h.horizon _).1.le
  rw [cross, Fintype.sum_bool, circleCost, Wave.plane, ← angle_prev p n t i]
  simp only [plane, Bool.false_eq_true, ite_false, ite_true, Real.sqrt_mul hk.le]
  have hc : (√p.σ * √(scaleWeight n i))^2 = p.σ * scaleWeight n i := by
    rw [mul_pow,Real.sq_sqrt hp.sigma.1,Real.sq_sqrt hi]
  conv_rhs => rw [← hc]
  ring

theorem Mature.planes_eq (h : Mature p n) (hp : Allowed p) (t s : ℕ) :
    cross (fun j a ↦ plane p n j a.1 a.2) (ι := Fin (count n) × Bool) t s =
      ∑ i, p.σ * scaleWeight n i * circleCost p n t s i := by
  rw [cross, Fintype.sum_prod_type]
  exact sum_congr rfl (fun i _ ↦ h.plane_eq hp t s i)

end LastIterate.Lower.Construction
