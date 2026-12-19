module

public import LastIterate.Lower.Kernel

/-!
# The stationary record and Gaussian comparison at a fixed scale

The stationary potential is polynomial in the square root of the age profile.
After summing the resulting inequalities, the extra exponential from the
previous state is paid for by the missing-letter charge. The remaining kernel
distance and profile distance give a margin linear in the difference in lengths.
-/

@[expose] public section

namespace LastIterate.Lower.Gaussian

open Real Finset
open scoped RealInnerProductSpace

variable {k x y h z J S K j : ℝ}

noncomputable def potential (k x : ℝ) := 4 * x^3 / (3*k) + x^2 / k^2

/-- Here `x` is the square root of the profile. At the common last letter
the two values agree. At absent letters and on the flat tail the step is zero. -/
def AgeStep (k x y d : ℝ) : Prop :=
  x = y ∨ (x = 0 ∧ d = 0) ∨ d = 2*x/k + 1/k^2

theorem stationary_point {d : ℝ} (hk : 0 < k) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hd : AgeStep k x y d) :
    d * (y^2-x^2) + (y^2-x^2)^2/(2*k) ≤ potential k y - potential k x := by
  have he : potential k y - potential k x -
      ((2*x/k + 1/k^2) * (y^2-x^2) + (y^2-x^2)^2/(2*k)) =
      (y-x)^2 * (3*x*(1-x) + 3*y*(1-y) + x*(1-y) + 5*y*(1-x)) / (6*k) := by
    unfold potential
    field_simp
    ring
  have hh : (2*x/k + 1/k^2) * (y^2-x^2) + (y^2-x^2)^2/(2*k) ≤
      potential k y - potential k x := by
    rw [← sub_nonneg, he]
    have h1 := hx.1
    have h2 := hy.1
    have h3 := sub_nonneg.mpr hx.2
    have h4 := sub_nonneg.mpr hy.2
    positivity
  rcases hd with rfl | ⟨rfl, rfl⟩ | rfl
  · simp
  · apply le_trans _ hh
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_mul, zero_add]
    exact le_add_of_nonneg_left (by positivity)
  exact hh

theorem stationary_sum {ι : Type} [Fintype ι] (x y d : ι → ℝ) (hk : 0 < k)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ i, AgeStep k (x i) (y i) (d i))
    (he : ∑ i, potential k (x i) = ∑ i, potential k (y i)) :
    (∑ i, d i * (y i^2 - x i^2)) ≤ -(∑ i, (y i^2 - x i^2)^2)/(2*k) := by
  have hh := sum_le_sum (s := univ) fun i _ ↦ stationary_point hk (hx i) (hy i) (hd i)
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib, he, sub_self] at hh
  rw [neg_div]
  linarith only [hh]

theorem previous_kernel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b d : E) (k : ℝ) :
    exp (-‖a - d - b‖^2 / (2*k)) =
      exp (-‖a - b‖^2 / (2*k)) * exp (-‖d‖^2 / (2*k)) * exp (⟪d, a-b⟫/k) := by
  rw [sub_right_comm, norm_sub_sq_real, real_inner_comm, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem small_exp {x y : ℝ} (h : x ≤ y) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    exp x - 1 ≤ 2 * y := by
  have hh := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg hy.1]; exact hy.2 : |y| ≤ 1)
  rw [abs_of_nonneg hy.1] at hh
  linarith only [hh, le_abs_self (exp y - 1), Real.exp_le_exp.mpr h]

theorem lost_kernel (hh : 0 ≤ h) (hk : 0 < k) (hd : h ≤ 4*z) :
    min 1 (h/k) / 16 ≤ 1 - exp (-z/(2*k)) := by
  let u := min 1 (h/k)
  have hu : 0 ≤ u := le_min zero_le_one (by positivity)
  have hu' : u ≤ 1 := min_le_left _ _
  have hl : u / 8 ≤ z / (2*k) := by
    apply le_trans (div_le_div_of_nonneg_right (min_le_right 1 (h/k)) (by norm_num : (0:ℝ) ≤ 8))
    field_simp
    linarith only [hd]
  have he := (Real.add_one_le_exp (u/8)).trans (Real.exp_le_exp.mpr hl)
  rw [neg_div, Real.exp_neg]
  change u/16 ≤ _
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left he (by linarith only [hu'] : 0 ≤ 1-u/16),
    mul_le_mul_of_nonneg_left hu' hu, hu]

theorem linear_margin (hk : 0 < k) (hz : 0 ≤ z) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hd : h ≤ 2*z + 2*j) (hs : S ∈ Set.Icc (0:ℝ) (1/64)) :
    S/16 * min 1 (h/k) ≤ S * (1-exp (-z/(2*k))) + j/k := by
  rcases le_total h (4*j) with he | he
  · have hu : exp (-z/(2*k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hs.1 (sub_nonneg.mpr hu)))
    apply (mul_le_mul (by linarith only [hs.2] : S/16 ≤ 1/4)
      (min_le_right 1 (h/k)) (le_min zero_le_one (by positivity)) (by norm_num)).trans
    field_simp
    linarith only [he]
  have hm := lost_kernel (z := z) hh hk (by linarith only [hd, he])
  linarith only [mul_le_mul_of_nonneg_left hm hs.1, div_nonneg hj hk.le]

/-- This algebraic identity uses the query direction at the first word only.
Here `D`, `E`, `D₀` are the source, target and pre-update radii. -/
theorem comparison_eq {D : ℝ} (hD : 0 < D) (E D₀ K K₀ P : ℝ) :
    D₀*E*(K*K₀*P) - D*E*K - D₀*D*K₀ + D^2 =
      D*(D₀*K₀-D)*(E/D*K-1) + E*(D₀*K₀)*K*(P-1) := by
  field_simp
  ring

theorem absorption {X H : ℝ} (hk : 1 ≤ k) (hJ : J ∈ Set.Icc (0:ℝ) 1)
    (hj : 0 ≤ j) (hx : X ≤ -j/(2*k)) (hh : H ∈ Set.Icc (0:ℝ) (4*k)) :
    H * (exp ((J+X)/k)-1) + 16 * (X-J) ≤ -(j/k) := by
  have hk' := zero_lt_one.trans_le hk
  have hj' := div_nonneg hj hk'.le
  have hx' : X ≤ -(j/k)/2 := by
    rw [show -j/(2*k) = -(j/k)/2 by ring] at hx
    exact hx
  have he := small_exp (div_le_div_of_nonneg_right
    (by linarith only [hx', hj'] : J + X ≤ J) hk'.le)
    ⟨div_nonneg hJ.1 hk'.le, (div_le_self hJ.1 hk).trans hJ.2⟩
  have hu := (mul_le_mul_of_nonneg_left he hh.1).trans
    (mul_le_mul_of_nonneg_right hh.2 (mul_nonneg (by norm_num) (div_nonneg hJ.1 hk'.le)))
  rw [show 4*k*(2*(J/k)) = 8*J by field_simp; ring] at hu
  linarith only [hu, hJ.1, hx', hj']

/-- Two-sided time comparison at one scale. `X` is the signed profile product,
`J` the missing-letter weight, `j` the squared profile distance, `z` the squared
distance in the input to the Gaussian kernel, and `h` the absolute length difference. -/
theorem comparison {D E D₀ K₀ X : ℝ} (hk : 1 ≤ k) (hD : 0 < D)
    (hJ : J ∈ Set.Icc (0:ℝ) 1) (hj : 0 ≤ j) (hx : X ≤ -j/(2*k))
    (hz : 0 ≤ z) (hh : 0 ≤ h) (hd : h ≤ 2*z + 2*j)
    (he : E*(D₀*K₀) ∈ Set.Icc (0:ℝ) (4*k))
    (hs : D*(D₀*K₀-D) ∈ Set.Icc (0:ℝ) (1/64))
    (hr : E/D - 1 ≤ min 1 (h/k) / 256) :
    let K := exp (-z/(2*k))
    let P := exp ((J+X)/k)
    D₀*E*(K*K₀*P) - D*E*K - D₀*D*K₀ + D^2 + 16*(X-J) ≤
      -(D*(D₀*K₀-D)/32) * min 1 (h/k) := by
  let K := exp (-z/(2*k))
  have hk' := zero_lt_one.trans_le hk
  have hk0 : 0 ≤ K := (Real.exp_pos _).le
  have hk1 : K ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (by positivity))
  have hu : 0 ≤ min 1 (h/k) := le_min zero_le_one (div_nonneg hh hk'.le)
  have ha := absorption hk hJ hj hx
    (H := E*(D₀*K₀)*K) ⟨mul_nonneg he.1 hk0, (mul_le_of_le_one_right he.1 hk1).trans he.2⟩
  have hm := linear_margin hk' hz hh hj hd hs
  have hv := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hr hk0).trans
    (mul_le_of_le_one_right (div_nonneg hu (by norm_num)) hk1)) hs.1
  dsimp only
  rw [comparison_eq hD]
  unfold K at ha hv
  linarith only [ha, hm, hv, mul_nonneg hs.1 hu]

end LastIterate.Lower.Gaussian
