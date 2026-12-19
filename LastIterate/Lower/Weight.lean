module

public import LastIterate.Lower.LateFamily

/-!
# Growth and saturation of the logistic weight
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {p : Params} {a b : ℝ}

theorem weight_cont (hn : 3 ≤ n) : Continuous (weight n) := by
  have hl := sub_nonneg.mpr (log_ge hn)
  unfold weight
  exact continuous_const.div (by fun_prop) (fun _ ↦ by positivity)

theorem weight_mono (hn : 3 ≤ n) : Monotone (weight n) := by
  intro a b hab
  have hl := sub_nonneg.mpr (log_ge hn)
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hab])) hl) _)

theorem weight_ratio (hn : 3 ≤ n) (hab : a ≤ b) :
    weight n b ≤ exp ((b-a)/8) * weight n a := by
  have hl := sub_nonneg.mpr (log_ge hn)
  have h1 := Real.one_le_exp (by linarith only [hab] : 0 ≤ (b-a)/8)
  have h2 : exp ((b-a)/8) * exp (-b/8) = exp (-a/8) := by
    rw [← Real.exp_add]; ring_nf
  unfold weight
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h1,congrArg (fun z ↦ (L n - 1) * z) h2]

theorem weight_close (hn : 3 ≤ n) (hab : b ≤ a + 4) : weight n b ≤ 2 * weight n a := by
  have hh := (weight_bounds hn a).1
  rcases le_total b a with he | he
  · linarith only [hh,weight_mono hn he]
  apply (weight_ratio hn he).trans
  apply mul_le_mul_of_nonneg_right _ hh.le
  apply (Real.exp_le_exp.mpr (by linarith only [hab] : (b-a)/8 ≤ 1/2)).trans
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem Mature.weight_high (h : Mature p n) (ha : stages n * B n / 2 ≤ a) :
    1/2 ≤ weight n a := by
  have hb := B_pos h.many
  have h0 : 0 ≤ a := by linarith only [h.stretch,ha]
  have hg : 1000000 ≤ a := by
    linarith only [ha,mul_le_mul h.big h.wide (by norm_num) (Nat.cast_nonneg (stages n) :
      (0:ℝ) ≤ stages n)]
  have he := Real.pow_div_factorial_le_exp (a/8) (by positivity) 2
  norm_num [Nat.factorial] at he
  have hu : L n ≤ exp (a/8) := by
    linarith only [he,ha,h0,log_upper h.pos h.many,mul_le_mul_of_nonneg_right hg h0]
  have hl := sub_nonneg.mpr (log_ge h.horizon)
  rw [weight,div_le_div_iff₀ (by norm_num) (by positivity),neg_div,Real.exp_neg,
    ← div_eq_mul_inv]
  linarith only [(div_le_one (Real.exp_pos (a/8))).mpr
    (by linarith only [hu] : L n - 1 ≤ exp (a/8))]

noncomputable def rootWeight (n : ℕ) (a : ℝ) := weight n a ^ ((1:ℝ)/3)

theorem rootWeight_cont (hn : 3 ≤ n) : Continuous (rootWeight n) :=
  (weight_cont hn).rpow_const (fun _ ↦ Or.inr (by norm_num))

theorem rootWeight_pos (hn : 3 ≤ n) (a : ℝ) : 0 < rootWeight n a :=
  Real.rpow_pos_of_pos (weight_bounds hn a).1 _

theorem rootWeight_le (hn : 3 ≤ n) (a : ℝ) : rootWeight n a ≤ 1 :=
  Real.rpow_le_one (weight_bounds hn a).1.le (weight_bounds hn a).2 (by norm_num)

theorem rootWeight_mono (hn : 3 ≤ n) : Monotone (rootWeight n) :=
  fun a _ h ↦ Real.rpow_le_rpow (weight_bounds hn a).1.le (weight_mono hn h) (by norm_num)

theorem rootWeight_cube (hn : 3 ≤ n) (a : ℝ) : rootWeight n a ^ 3 = weight n a := by
  unfold rootWeight
  rw [← Real.rpow_mul_natCast (weight_bounds hn a).1.le]
  norm_num

theorem weight_le_root (hn : 3 ≤ n) (a : ℝ) : weight n a ≤ rootWeight n a := by
  rw [← rootWeight_cube hn a]
  exact pow_le_of_le_one (rootWeight_pos hn a).le (rootWeight_le hn a) (by decide)

end LastIterate.Lower.Construction
