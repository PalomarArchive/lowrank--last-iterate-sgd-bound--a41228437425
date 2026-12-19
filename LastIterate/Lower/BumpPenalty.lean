module

public import LastIterate.Lower.WaveFamily

/-!
# The radial integral and the support of its negative part
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {x y : ℝ}

open MeasureTheory

theorem bump_off_low (hx : x ≤ 1/2) : bump x = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [hx])))

theorem bump_off_high (hx : 3 ≤ x) : bump x = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (sub_nonpos.mpr hx)))

theorem bump_active (hx : 1 ≤ x) (hu : x ≤ 2) : bump x = 1 := by
  unfold bump
  rw [min_eq_left (le_min (by linarith only [hx] : 1 ≤ 2*x-1)
    (by linarith only [hu] : 1 ≤ 3-x)),max_eq_right zero_le_one]

theorem bump_lip (x y : ℝ) : |bump x - bump y| ≤ 2 * |x-y| := by
  unfold bump
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  simp only [sub_self,abs_zero]
  apply max_le (by positivity)
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero]
  apply max_le (by positivity)
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    sub_sub_sub_cancel_left,abs_sub_comm y x]
  exact max_le le_rfl (by linarith only [abs_nonneg (x-y)])

theorem radial_one (p : Params) (hx : 3 ≤ x) : radial p x = 1 := by
  have he : Set.EqOn bump (fun _ ↦ 0) (Set.uIcc x 3) := by
    rw [Set.uIcc_of_ge hx]
    exact fun _ hu ↦ bump_off_high hu.1
  simp [radial,intervalIntegral.integral_congr he]

theorem radial_diff (p : Params) (x y : ℝ) :
    radial p y - radial p x = p.ε * ∫ u in x..y, bump u := by
  rw [radial, radial, ← intervalIntegral.integral_add_adjacent_intervals
    (bump_continuous.intervalIntegrable x y) (bump_continuous.intervalIntegrable y 3)]
  ring

noncomputable def radialIntegral (x y : ℝ) :=
  ∫ u in x..y, bump u * (bump u - bump x)

noncomputable def loss (x y : ℝ) := max 0 (-radialIntegral x y)

theorem radial_integral_eq (x y : ℝ) :
    radialIntegral x y = (∫ u in x..y, bump u ^ 2) - (∫ u in x..y, bump u) * bump x := by
  simp only [radialIntegral, mul_sub, ← sq]
  rw [intervalIntegral.integral_sub (f := fun u ↦ bump u ^ 2)
    (g := fun u ↦ bump u * bump x) ((bump_continuous.pow 2).intervalIntegrable x y)
    ((bump_continuous.mul continuous_const).intervalIntegrable x y),
    intervalIntegral.integral_mul_const]

theorem radial_integral_quad (x y : ℝ) : |radialIntegral x y| ≤ 2 * |y-x|^2 := by
  have hh (u : ℝ) (hu : u ∈ Set.uIoc x y) : ‖bump u * (bump u-bump x)‖ ≤ 2 * |y-x| := by
    rw [Real.norm_eq_abs, abs_mul,abs_of_nonneg (bump_nonneg u)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (bump_le _)).trans
    apply (bump_lip u x).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases Set.mem_uIcc.mp (show u ∈ Set.uIcc x y from ⟨hu.1.le,hu.2⟩) with he | he
    · rw [abs_of_nonneg (sub_nonneg.mpr he.1),abs_of_nonneg (sub_nonneg.mpr (he.1.trans he.2))]
      linarith only [he.2]
    rw [abs_of_nonpos (sub_nonpos.mpr he.2),abs_of_nonpos (sub_nonpos.mpr (he.1.trans he.2))]
    linarith only [he.1]
  rw [radialIntegral,← Real.norm_eq_abs (∫ u in x..y, _)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans (le_of_eq (by ring))

theorem loss_quad (x y : ℝ) : loss x y ≤ 2 * |y-x|^2 :=
  max_le (by positivity) ((neg_le_abs _).trans (radial_integral_quad _ _))

theorem loss_bound (hx : 0 ≤ x) (hy : 0 ≤ y) : loss x y ≤ 6 := by
  have hi (a : ℝ) := (bump_continuous.pow 2).intervalIntegrable (μ := volume) a 3
  have hh := intervalIntegral.integral_add_adjacent_intervals
    ((bump_continuous.pow 2).intervalIntegrable x y) (hi y)
  simp only [Pi.pow_apply] at hh
  have hu := intervalIntegral.integral_add_adjacent_intervals
    (bump_continuous.intervalIntegrable (μ := volume) x y) (bump_continuous.intervalIntegrable y 3)
  have hv : 0 ≤ (∫ u in x..3, bump u ^ 2) := by
    rcases le_total x 3 with he | he
    · exact intervalIntegral.integral_nonneg_of_forall he (fun _ ↦ sq_nonneg _)
    exact (bump_sq_zero he).ge
  rw [loss,radial_integral_eq]
  apply max_le (by norm_num)
  have he : (∫ u in x..y, bump u) ≤ 3 := by
    linarith only [hu,(bump_integral hx).2,(bump_integral hy).1]
  linarith only [hh,hv,bump_sq_le hy,mul_le_mul_of_nonneg_right he (bump_nonneg x),bump_le x]

theorem loss_support (hl : 0 < loss x y) : 1/2 ≤ x ∧ min x y ≤ 3 := by
  have h0 : radialIntegral x y < 0 := by
    have hh := (lt_max_iff.mp hl).resolve_left (lt_irrefl _)
    linarith only [hh]
  have hz (hh : ∀ u ∈ Set.uIcc x y, bump u = 0) : False := by
    have he : Set.EqOn (fun u ↦ bump u * (bump u - bump x)) (fun _ ↦ 0) (Set.uIcc x y) :=
      fun u hu ↦ by simp [hh u hu]
    simp [radialIntegral,intervalIntegral.integral_congr he] at h0
  rcases le_total x y with he | he
  · have hx : bump x ≠ 0 := by
      intro hx
      rw [radial_integral_eq,hx,mul_zero,sub_zero] at h0
      exact h0.not_ge (intervalIntegral.integral_nonneg_of_forall he (fun _ ↦ sq_nonneg _))
    exact ⟨le_of_not_gt (fun hh ↦ hx (bump_off_low hh.le)),(min_le_left _ _).trans
      (le_of_not_gt (fun hh ↦ hx (bump_off_high hh.le)))⟩
  constructor
  · by_contra! hh
    apply hz
    rw [Set.uIcc_of_ge he]
    exact fun _ hu ↦ bump_off_low (hu.2.trans hh.le)
  by_contra! hh
  exact hz fun _ hu ↦ bump_off_high (hh.le.trans hu.1)

theorem radial_step (hp : Allowed p) {k : ℝ} (hk : 0 < k) (x : ℝ) :
    |k * (radial p (x + 1/k) - radial p x) - p.ε * bump x| ≤ 2/k := by
  have hh (u : ℝ) (hu : u ∈ Set.uIoc x (x+1/k)) : ‖bump u - bump x‖ ≤ 2 * (1/k) := by
    rw [Set.uIoc_of_le (le_add_of_nonneg_right (by positivity))] at hu
    rw [Real.norm_eq_abs]
    apply (bump_lip u x).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
    linarith only [hu.2]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (bump_continuous.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,
    abs_of_pos (by positivity : 0 < 1/k)] at he
  rw [radial_diff,show k * (p.ε * (∫ u in x..x+1/k, bump u)) - p.ε * bump x =
    p.ε * k * ((∫ u in x..x+1/k, bump u) - 1/k * bump x) by field_simp, abs_mul,
    abs_of_nonneg (mul_nonneg hp.small.1 hk.le)]
  apply (mul_le_mul_of_nonneg_left he (mul_nonneg hp.small.1 hk.le)).trans
  field_simp
  linarith only [hp.small.2]

end LastIterate.Lower.Construction
