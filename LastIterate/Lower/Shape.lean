module

public import LastIterate.Lower.Construction

/-!
# Sign and shape checks for the concrete profiles

The auxiliary and oscillating profiles must be honest nonnegative mixtures. In
particular the four coefficients of a rotation can vary rapidly even while their
sum stays constant. The height and switch-on ramps keep every coefficient nonnegative.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

structure Valid (p : Params) : Prop where
  early : 0 < p.ζ₀
  late : 0 < p.ζ
  small : p.ε ∈ Set.Icc (0:ℝ) (1/10)
  frequency : p.ω ≤ 1

variable {p : Params} {n t : ℕ}

theorem pad_pos (hn : 0 < n) : 0 < pad n := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem pad_le (hn : 0 < n) : pad n ≤ n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := Real.rpow_le_rpow_of_exponent_le h (show (4:ℝ)/5 ≤ 1 by norm_num)
  rw [Real.rpow_one] at h1
  exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans h1

theorem r_ge (hn : 0 < n) (ht : t ≤ n) : 1 ≤ r n t := by
  have hp : 1 ≤ (pad n:ℝ) := by exact_mod_cast pad_pos hn
  have hl : (t:ℝ) ≤ n := by exact_mod_cast ht
  unfold r N
  push_cast
  linarith

theorem log_ge {n : ℕ} (hn : 3 ≤ n) : 1 ≤ L n := by
  have h : (3:ℝ) ≤ N n := by exact_mod_cast (show 3 ≤ N n by unfold N; omega)
  have h1 := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)
  norm_num at h1
  exact h1.trans (Real.log_le_log (by norm_num) h)

theorem B_pos (hm : 2 ≤ stages n) : 0 < B n := by
  have hx : 1 < (stages n:ℝ) := by exact_mod_cast hm
  exact mul_pos (by norm_num) (log_pos hx)

theorem wmin_ge (hm : 2 ≤ stages n) : 1 ≤ wmin n :=
  one_le_pow₀ (by exact_mod_cast (show 1 ≤ stages n by omega))

theorem wmax_ge (hm : 2 ≤ stages n) : 1 ≤ wmax n :=
  one_le_pow₀ (by exact_mod_cast (show 1 ≤ stages n by omega))

theorem q_bounds {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Q x ∧ Q x ≤ 1 := by
  have hp := zero_lt_one.trans_le hx
  exact ⟨sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le zero_lt_one hx),
    sub_le_self _ (by positivity)⟩

theorem fixed_q (hm : 2 ≤ stages n) (i : ℕ) :
    0 ≤ Q (wmin n * 4^i) ∧ Q (wmin n * 4^i) ≤ 1 :=
  q_bounds (one_le_mul_of_one_le_of_one_le (wmin_ge hm) (one_le_pow₀ (by norm_num)))

theorem clip_range (x : ℝ) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem switch_le (hm : 2 ≤ stages n) (t : ℕ) : χ n t ≤ lam n t := by
  have hB := B_pos hm
  apply min_le_min_left
  apply max_le_max_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [show 0 ≤ (stages n:ℝ) * B n by positivity]

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := le_max_left _ _
theorem bump_le (x : ℝ) : bump x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem bump_continuous : Continuous bump := by unfold bump; fun_prop

theorem bump_integral {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in x..3, bump u) ∈ Set.Icc (0:ℝ) 3 := by
  rcases le_total x 3 with h | h
  · have hu := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h
      (bump_continuous.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun t _ ↦ bump_le t)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hu
    exact ⟨intervalIntegral.integral_nonneg_of_forall h bump_nonneg, by linarith⟩
  · have he : Set.EqOn bump (fun _ ↦ 0) (Set.uIcc x 3) := by
      rw [Set.uIcc_of_ge h]
      intro u hu
      exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
        (sub_nonpos.mpr hu.1)))
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const]
    simp

theorem radial_bounds (hp : Valid p) {x : ℝ} (hx : 0 ≤ x) :
    radial p x ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨hl, hr⟩ := bump_integral hx
  have hb := mul_le_mul hp.small.2 hr hl (by norm_num)
  have ha := mul_nonneg hp.small.1 hl
  unfold radial
  constructor <;> linarith

theorem coeff_nonneg (hp : Valid p) (hn : 0 < n) (hm : 2 ≤ stages n)
    (ht : t ≤ n) (i : Fin (count n)) (l : Fin 4) : 0 ≤ weight4 p n t i l := by
  have hw : 0 ≤ r n t := zero_le_one.trans (r_ge hn ht)
  have hscale : 0 < freqScale n i := by unfold freqScale; positivity
  have hrad := radial_bounds hp (div_nonneg hw hscale.le)
  have hc : 0 ≤ χ n t := (clip_range _).1
  have hrad' : 0 ≤ radial p (r n t / freqScale n i) := by linarith [hrad.1]
  have hr : 0 ≤ radiusFactor p n t i := mul_nonneg hc hrad'
  refine mul_nonneg (by positivity) (Wave.coeff_nonneg ?_ _ _)
  rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hr)]
  exact (mul_le_of_le_one_left hr (Real.sqrt_le_one.mpr hp.frequency)).trans
    ((mul_le_of_le_one_right hc hrad.2).trans (switch_le hm t))

theorem amp_nonneg (hp : Valid p) (hm : 2 ≤ stages n) (i : ℕ) : 0 ≤ amp p n i := by
  have h1 := hp.early
  have h2 := hp.late
  have h3 := B_pos hm
  unfold amp slow fast
  positivity

theorem drift_nonneg (hn : 3 ≤ n) (t : ℕ) : 0 ≤ drift n (y n t) := by
  have h0 := sub_nonneg.mpr (log_ge hn)
  apply intervalIntegral.integral_nonneg_of_forall (le_max_right _ _)
  intro u
  unfold weight
  positivity

theorem signal_shape (hp : Valid p) (hn : 3 ≤ n) (hm : 2 ≤ stages n)
    (t : ℕ) (ht : t ≤ n) (i : Fin (count n + 3)) : Record.Shape (signals p n i t) := by
  have hB := B_pos hm
  have hW := wmin_ge hm
  refine Fin.cases ?_ (fun l ↦ ?_) i
  · exact Record.Shape.mixture (ι := Fin (5*stages n + 1))
      (c := fun j ↦ mainWeight p n t j.val)
      (fun j ↦ mul_nonneg (amp_nonneg hp hm j.val) (le_max_right _ _))
      (fun j ↦ (fixed_q hm j.val).1) (fun j ↦ (fixed_q hm j.val).2)
  refine Fin.cases ?_ (fun l' ↦ ?_) l
  · have hq := q_bounds (one_le_mul_of_one_le_of_one_le hW
      (Real.one_le_exp (div_nonneg (show 0 ≤ ξ n t from le_max_right _ _) hB.le)))
    exact (Record.Shape.geometric hq.1 hq.2).mul (sqrt_nonneg _)
  refine Fin.cases ?_ (fun j ↦ ?_) l'
  · have hq := q_bounds (one_le_mul_of_one_le_of_one_le hW
      (Real.one_le_exp (div_nonneg (drift_nonneg hn t) hB.le)))
    exact (Record.Shape.geometric hq.1 hq.2).mul
      (mul_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (clip_range _).1)
  exact Record.Shape.mixture (ι := Fin 4) (coeff_nonneg hp (by omega) hm ht j)
    (fun l ↦ (fixed_q hm l.val).1) (fun l ↦ (fixed_q hm l.val).2)

/-- Remaining pointwise variation bound for the explicit profiles. -/
def SlowChange (p : Params) (n : ℕ) : Prop :=
  ∀ i t, t < n → ∀ j, |signals p n i t j - signals p n i (t+1) j| ≤
    floorCoeff n * (1 - Q (wmax n))^2 * Q (wmax n)^j / 2

theorem local_of_slowChange (hp : Valid p) (hn : 3 ≤ n) (hm : 2 ≤ stages n)
    (hd : SlowChange p n) : (data p n).Local n := by
  have hl := log_ge hn
  have hl0 : 0 < L n := by linarith
  refine ⟨pad_pos (by omega), ?_, ?_, ?_, ?_, (q_bounds (wmax_ge hm)).1,
    (q_bounds (wmax_ge hm)).2, ?_, hd⟩
  · change 0 ≤ 1 / 64 / L n
    positivity
  · change 1 / 64 / L n ≤ 1 / 64
    exact div_le_self (by norm_num) hl
  · change 1 / 64 / L n * log ((n:ℝ) + pad n) ≤ 1 / 64
    rw [← Nat.cast_add, show log ((n + pad n : ℕ) : ℝ) = L n from rfl,
      div_mul_cancel₀ _ hl0.ne']
  · change 0 ≤ floorCoeff n
    unfold floorCoeff
    positivity
  · exact fun i t ht ↦ signal_shape hp hn hm _ ht i

end LastIterate.Lower.Construction
