module

public import LastIterate.Lower.Profiles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Four exponential widths paired with a rotating plane

The skew form is evaluated directly on the four rational coefficients. We first prove
an exact finite-step cancellation identity, keeping separate radial and angular errors.
The quadratic lower bound is for the principal radial term on an active scale.
-/

@[expose] public section

namespace LastIterate.Lower.Wave

open Real

noncomputable def u : Fin 4 → ℝ :=
  ![325/289, -614/289, 1, 0]

noncomputable def v : Fin 4 → ℝ :=
  ![-52190/5103, 3655/243, 0, -24565/5103]

noncomputable def weights (a x y : ℝ) (i : Fin 4) := a + u i * x + v i * y

/-- The ratio of widths is independent of their common base. -/
noncomputable def kernel (P Q : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, -P i * Q j * ((4:ℝ)^i.val / (4^i.val + 4^j.val))

theorem weight_sum (a x y : ℝ) : (∑ i, weights a x y i) = 4*a := by
  norm_num [Fin.sum_univ_four, weights, u, v]
  ring

set_option maxHeartbeats 800000 in
theorem pairing (a x y b z w : ℝ) :
    kernel (weights a x y) (weights b z w) = -8*a*b - x*w + y*z := by
  norm_num [kernel, Fin.sum_univ_four, weights, u, v]
  ring

theorem weight_nonneg {a x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a) (i : Fin 4) :
    0 ≤ weights (32*a) x y i := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  fin_cases i <;> norm_num [weights, u, v] <;> linarith

/-- `A` is the constant part of one coordinate and `r` is its angular amplitude. -/
noncomputable def coeff (A r φ : ℝ) := weights A (r * cos φ) (r * sin φ)

theorem coeff_nonneg {r a : ℝ} (h : |r| ≤ a) (φ : ℝ) (i : Fin 4) :
    0 ≤ coeff (32*a) r φ i := by
  apply weight_nonneg
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one φ)).trans h
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one φ)).trans h

theorem cross (a b r s φ ψ : ℝ) :
    kernel (coeff a r φ) (coeff b s ψ) = -8*a*b - r*s*sin (ψ-φ) := by
  rw [coeff, coeff, pairing, sin_sub]
  ring

/-- Cross product with a record, after subtracting its diagonal. -/
noncomputable def record (a b r s φ ψ : ℝ) :=
  kernel (coeff a r φ) (coeff b s ψ) - kernel (coeff a r φ) (coeff a r φ)

/-- The exact two-coordinate dot product of the step and the difference to another state.
The step goes from angle `φ+h`, radius `U`, to angle `φ`, radius `R`. -/
noncomputable def plane (R U S φ ψ h : ℝ) :=
  (U*cos (φ+h) - R*cos φ) * (S*cos ψ - R*cos φ) +
  (U*sin (φ+h) - R*sin φ) * (S*sin ψ - R*sin φ)

theorem plane_eq (R U S φ ψ h : ℝ) :
    plane R U S φ ψ h =
      (U*cos h - R) * (S*cos (ψ-φ) - R) + U*sin h * S * sin (ψ-φ) := by
  rw [plane, cos_add, sin_add, cos_sub, sin_sub]
  linear_combination (R^2 - R*U*cos h) * sin_sq_add_cos_sq φ

/-- The identity includes the actual one-step angular error. When the product of
the two record amplitudes equals the angular coefficient, all sine terms cancel. -/
theorem paired_step (a b r s R U S φ ψ h : ℝ) :
    ((4*a)^2 - (4*b)^2)/4 - record a b r s φ ψ - plane R U S φ ψ h =
      -4*(a-b)^2 + (U*cos h - R) * (R-S) +
      (U*cos h - R) * S * (1-cos (ψ-φ)) +
      (r*s - U*sin h*S) * sin (ψ-φ) := by
  rw [record, cross, cross, sub_self, sin_zero, plane_eq]
  ring

/-- Normalize the plane by the frequency scale. The two signs are fixed by
`y(previous) - y(current)` in the update and `y(other) - y(current)` in the comparison. -/
theorem normalized_step (a b F G U p ω k φ ψ h : ℝ) (hp : 0 ≤ p) (hw : 0 ≤ ω)
    (hk : 0 ≤ k) :
    ((4*a)^2 - (4*b)^2)/4 -
      record a b (√(p*ω)*F) (√(p*ω)*G) φ ψ -
      plane (√(k*p)*F) (√(k*p)*U) (√(k*p)*G) φ ψ h =
    -4*(a-b)^2 + p * (k*(U*cos h - F)*(F-G) +
      k*(U*cos h - F)*G*(1-cos (ψ-φ)) + (ω*F - k*U*sin h)*G*sin (ψ-φ)) := by
  rw [paired_step]
  linear_combination
    (F*G*sin (ψ-φ)) * sq_sqrt (mul_nonneg hp hw) +
    ((U*cos h - F)*(F-G*cos (ψ-φ)) - U*G*sin h*sin (ψ-φ)) * sq_sqrt (mul_nonneg hk hp)

theorem one_sub_cos (d : ℝ) (hd : |d| ≤ 1) : d^2/4 ≤ 1 - cos d := by
  have hc := (abs_le.mp (Real.cos_bound hd)).2
  have h2 := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs, one_pow] at h2
  rw [show |d|^4 = (d^2)^2 by rw [← sq_abs d]; ring] at hc
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg d)]

/-- On the scale with active radius, the leading term supplies a positive
quadratic gap. `l` is a lower bound on the angle separation. -/
theorem radial_gain {p ε G d l : ℝ} (hp : 0 ≤ p) (he : 0 ≤ ε)
    (hg : 1/2 ≤ G) (hd : |d| ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ |d|) :
    p * ε * l^2 / 8 ≤ p * ε * G * (1 - cos d) := by
  have h2 := pow_le_pow_left₀ hl hl' 2
  rw [sq_abs] at h2
  have hh := one_sub_cos d hd
  have h3 := mul_le_mul hg hh (by positivity) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg hp he),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hp he)]

end LastIterate.Lower.Wave
