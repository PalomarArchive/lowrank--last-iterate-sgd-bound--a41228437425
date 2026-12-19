module

public import LastIterate.Lower.RotationCost

/-!
# Finite-step cancellation at every dyadic scale
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params}

/-- The radial and angular errors are retained at the exact step size. -/
noncomputable def turn (k ω F G U d : ℝ) :=
  k * (U*cos (ω/k) - F) * (F - G*cos d) + (ω*F - k*U*sin (ω/k)) * G * sin d

noncomputable def turnAt (p : Params) (n t s : ℕ) (i : Fin (count n)) :=
  turn (freqScale n i) p.ω (radiusFactor p n (t+1) i) (radiusFactor p n (s+1) i)
    (radiusFactor p n t i) (angle p n (s+1) i - angle p n (t+1) i)

noncomputable def waveGain (p : Params) (n t s : ℕ) (i : Fin (count n)) :=
  scaleWeight n i * (p.ε^2 *
    (∫ u in (r n (t+1) / freqScale n i)..(r n (s+1) / freqScale n i), bump u ^ 2) +
    turnAt p n t s i)

theorem turn_eq (hp : Allowed p) (n t s : ℕ) (i : Fin (count n)) :
    ((128 * lam n (t+1))^2 - (128 * lam n (s+1))^2)/4 -
      pairCost p n t s i - circleCost p n t s i =
    turnAt p n t s i - 4096 * (lam n (t+1) - lam n (s+1))^2 := by
  have hh := Wave.normalized_step (32 * lam n (t+1)) (32 * lam n (s+1))
    (radiusFactor p n (t+1) i) (radiusFactor p n (s+1) i) (radiusFactor p n t i)
    1 p.ω (freqScale n i) (angle p n (t+1) i) (angle p n (s+1) i)
    (p.ω / freqScale n i) zero_le_one hp.omega (freq_pos i).le
  simp only [mul_one,one_mul] at hh
  unfold pairCost circleCost turnAt turn
  linarith only [hh]

theorem Mature.wave_eq (h : Mature p n) (hp : Allowed p) (t s : ℕ)
    (i : Fin (count n)) :
    p.σ * (waveCharge p n (t+1) i - waveCharge p n (s+1) i) -
      (rotating p n i).directed t s - p.σ * scaleWeight n i * circleCost p n t s i =
    p.σ * (waveGain p n t s i - 4096 * scaleWeight n i * (lam n (t+1)-lam n (s+1))^2) := by
  have hw : 0 ≤ scaleWeight n i := (weight_bounds h.horizon _).1.le
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((bump_continuous.pow 2).intervalIntegrable (r n (t+1) / freqScale n i)
      (r n (s+1) / freqScale n i) (μ := MeasureTheory.volume))
    ((bump_continuous.pow 2).intervalIntegrable _ 3)
  simp only [Pi.pow_apply] at hi
  rw [h.rotating_eq hp]
  simp only [waveGain, waveCharge, ← hi, mul_pow, Real.sq_sqrt hw]
  linear_combination p.σ * scaleWeight n i * turn_eq hp n t s i

noncomputable def heightCost (p : Params) (n : ℕ) :=
  p.η * B n^3 / 4 + 4096 * ∑ i, scaleWeight n i

noncomputable def smoothGain (p : Params) (n t s : ℕ) :=
  clockHeight p n (s+1) - clockHeight p n (t+1) -
    cross (fun j ↦ latePath p n (min (r n j) (M n))) t s

noncomputable def lateGain (p : Params) (n t s : ℕ) :=
  driftGain p n t s + smoothGain p n t s + ∑ i, waveGain p n t s i

theorem smooth_gain_eq (hp : Allowed p) (n t s : ℕ) :
    p.σ * (clockHeight p n (s+1) - clockHeight p n (t+1)) -
      cross (lateClock p n) t s = p.σ * smoothGain p n t s := by
  simp only [smoothGain, cross, lateClock, ← mul_sub, mul_mul_mul_comm (√p.σ) _ (√p.σ),
    Real.mul_self_sqrt hp.sigma.1, ← mul_sum]

theorem Mature.gap_eq (h : Mature p n) (hp : Allowed p) (t s : ℕ) :
    (data p n).allowance n t s / 4 - idealCost p n t s = baseGap p n t s +
      p.σ * (lateGain p n t s - heightCost p n * (lam n (t+1)-lam n (s+1))^2) := by
  have he := sum_congr (s₁ := univ) rfl (fun i _ ↦ h.wave_eq hp t s i)
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul] at he
  rw [idealCost,h.planes_eq hp,profileHeight,profileHeight,baseGap,mainGap,lateGain,heightCost]
  linarith only [he,h.widening_gap hp t s,h.drifting_gap hp t s,smooth_gain_eq hp n t s]

end LastIterate.Lower.Construction
