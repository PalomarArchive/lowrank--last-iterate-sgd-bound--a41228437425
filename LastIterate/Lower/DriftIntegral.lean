module

public import LastIterate.Lower.Weight

/-!
# Local control of the integrated weight by cubic drift
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {a b d : ℝ}

noncomputable def weightMass (n : ℕ) (a b : ℝ) := ∫ u in a..b, weight n u

theorem drift_sub (hn : 3 ≤ n) (a b : ℝ) :
    drift n b - drift n a = ∫ u in a..b, rootWeight n u := by
  exact intervalIntegral.integral_interval_sub_left ((rootWeight_cont hn).intervalIntegrable _ _)
    ((rootWeight_cont hn).intervalIntegrable _ _)

theorem drift_bounds (hn : 3 ≤ n) (hab : a ≤ b) :
    rootWeight n a * (b-a) ≤ drift n b - drift n a ∧
    drift n b - drift n a ≤ rootWeight n b * (b-a) := by
  rw [drift_sub hn]
  have he := (rootWeight_cont hn).intervalIntegrable (μ := MeasureTheory.volume) a b
  have hl := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := rootWeight n a)) he (fun _ h ↦ rootWeight_mono hn h.1)
  have hu := intervalIntegral.integral_mono_on hab he
    (intervalIntegrable_const (c := rootWeight n b)) (fun _ h ↦ rootWeight_mono hn h.2)
  rw [intervalIntegral.integral_const, smul_eq_mul,mul_comm] at hl hu
  exact ⟨hl,hu⟩

theorem drift_mono (hn : 3 ≤ n) : Monotone (drift n) := by
  intro a b hab
  exact sub_nonneg.mp ((mul_nonneg (rootWeight_pos hn a).le (sub_nonneg.mpr hab)).trans
    (drift_bounds hn hab).1)

theorem mass_bounds (hn : 3 ≤ n) (hab : a ≤ b) :
    weight n a * (b-a) ≤ weightMass n a b ∧
    weightMass n a b ≤ rootWeight n b ^ 2 * (drift n b - drift n a) := by
  have he := (weight_cont hn).intervalIntegrable (μ := MeasureTheory.volume) a b
  have hl := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := weight n a)) he (fun _ h ↦ weight_mono hn h.1)
  rw [intervalIntegral.integral_const, smul_eq_mul,mul_comm] at hl
  refine ⟨hl,?_⟩
  rw [drift_sub hn, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab he
    ((continuous_const.mul (rootWeight_cont hn)).intervalIntegrable _ _)
  intro x hx
  rw [← rootWeight_cube hn x, pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rootWeight_pos hn x).le (rootWeight_mono hn hx.2) 2) (rootWeight_pos hn x).le

theorem root_last_unit (hn : 3 ≤ n) (hab : 1 ≤ b-a) :
    rootWeight n b ≤ 2 * (drift n b - drift n a) := by
  have hh : b-1 ≤ b := by linarith
  have hl : rootWeight n (b-1) ≤ drift n b - drift n a := by
    have he := (drift_bounds hn hh).1
    rw [sub_sub_cancel,mul_one] at he
    linarith only [he,drift_mono hn (by linarith only [hab] : a ≤ b-1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
  have hx := rootWeight_pos hn (b-1)
  apply (pow_le_pow_iff_left₀ (rootWeight_pos hn b).le (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,rootWeight_cube hn,rootWeight_cube hn]
  linarith only [(weight_bounds hn (b-1)).1,weight_close hn (by linarith : b ≤ b-1+4)]

theorem mass_le_drift (hn : 3 ≤ n) (hab : a ≤ b) :
    weightMass n a b ≤ drift n b - drift n a :=
  (mass_bounds hn hab).2.trans (mul_le_of_le_one_left (sub_nonneg.mpr (drift_mono hn hab))
    (pow_le_one₀ (rootWeight_pos hn b).le (rootWeight_le hn b)))

theorem mass_le_cubic (hn : 3 ≤ n) (hab : 1 ≤ b-a) :
    weightMass n a b ≤ 4 * (drift n b - drift n a)^3 := by
  have hh : a ≤ b := by linarith only [hab]
  apply (mass_bounds hn hh).2.trans
  have hu := pow_le_pow_left₀ (rootWeight_pos hn b).le (root_last_unit hn hab) 2
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (drift_mono hn hh))]

theorem drift_cube_le (hn : 3 ≤ n) (hab : a ≤ b) :
    (drift n b - drift n a)^3 ≤ weight n b * (b-a)^3 := by
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (drift_mono hn hab)) (drift_bounds hn hab).2 3
  rwa [mul_pow,rootWeight_cube hn] at hh

end LastIterate.Lower.Construction
