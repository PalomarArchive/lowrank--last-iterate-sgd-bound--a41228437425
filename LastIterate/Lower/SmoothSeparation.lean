module

public import LastIterate.Lower.Separation

/-!
# Separation after averaging over one unit of logarithmic time
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset MeasureTheory

variable {n : ℕ} {x y z : ℝ}

theorem pairing_swap {ι : Type} [Fintype ι] (a b : ι → ℝ) : pairing a b = pairing b a :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem pairing_sub {ι : Type} [Fintype ι] (a b c : ι → ℝ) :
    pairing (fun i ↦ a i - b i) c = pairing a c - pairing b c := by
  simp only [pairing, sub_mul, sum_sub_distrib]

theorem pairing_scale {ι : Type} [Fintype ι] (x y : ℝ) (a b : ι → ℝ) :
    pairing (fun i ↦ x * a i) (fun i ↦ y * b i) = x * y * pairing a b := by
  unfold pairing
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_mul_mul_comm _ _ _ _

theorem smooth_pair (hx : 0 ≤ x) (v : Fin (dim n) → ℝ) :
    pairing (smoothPath n x) v =
      ∫ u in (0:ℝ)..1, pairing (fun j ↦ extension n j (x+u)) v := by
  have hi (j : Fin (dim n)) (_ : j ∈ univ) : IntervalIntegrable
      (fun u ↦ extension n j (x+u) * v j) volume 0 1 :=
    (((extension_cont n j).comp (continuous_const.add continuous_id)).mul
      continuous_const).intervalIntegrable _ _
  simp only [pairing, smooth_eq n _ hx, intervalIntegral.integral_finsetSum hi,
    intervalIntegral.integral_mul_const]

theorem smooth_le (hx : 0 ≤ x) (v : Fin (dim n) → ℝ) {c : ℝ}
    (h : ∀ u ∈ Set.Icc (0:ℝ) 1, pairing (path n (x+u)) v ≤ c) :
    pairing (smoothPath n x) v ≤ c := by
  have hi : Continuous (fun u ↦ pairing (fun j ↦ extension n j (x+u)) v) :=
    continuous_finsetSum _ (fun j _ ↦ ((extension_cont n j).comp
      (continuous_const.add continuous_id)).mul continuous_const)
  rw [smooth_pair hx]
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hi.intervalIntegrable _ _) (intervalIntegrable_const (c := c)) (by
      intro u hu
      simpa only [pairing, path_eq n _ (add_nonneg hx hu.1)] using h u hu)
  simpa using he

theorem smooth_order (hx : 0 ≤ x) (hxz : x ≤ z) (hy : y ≤ L n) (hzy : z+3 ≤ y) :
    pairing (smoothPath n z) (smoothPath n y) ≤ pairing (smoothPath n x) (smoothPath n y) := by
  have hz := hx.trans hxz
  have hy0 : 0 ≤ y := by linarith only [hz,hzy]
  rw [pairing_swap, pairing_swap (smoothPath n x), ← sub_nonpos, pairing_swap,
    pairing_swap (smoothPath n y) (smoothPath n x), ← pairing_sub, pairing_swap]
  apply smooth_le hy0
  intro u hu
  rw [pairing_swap, pairing_sub, sub_nonpos, smooth_pair hz, smooth_pair hx]
  have hc (a : ℝ) : Continuous (fun r ↦
      pairing (fun j ↦ extension n j (a+r)) (path n (y+u))) :=
    continuous_finsetSum _ (fun j _ ↦ ((extension_cont n j).comp
      (continuous_const.add continuous_id)).mul continuous_const)
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hc z).intervalIntegrable _ _) ((hc x).intervalIntegrable _ _)
  intro v hv
  have hv0 := add_nonneg hx hv.1
  have hv1 := add_nonneg hz hv.1
  simpa only [pairing, path_eq n _ hv0, path_eq n _ hv1] using
    path_order hv0 (add_le_add_left hxz v)
      (add_le_add hy hu.2) (by linarith only [hu.1,hv.2,hzy])

theorem smooth_separate (hx : 0 ≤ x) (hy : y ≤ L n) (hxy : x+3 ≤ y) :
    pairing (smoothPath n x) (smoothPath n y) ≤ -exp (-(y-x)/4) / 80 := by
  have hy0 : 0 ≤ y := by linarith only [hx,hxy]
  apply smooth_le hx
  intro u hu
  rw [pairing_swap]
  apply smooth_le hy0
  intro v hv
  rw [pairing_swap]
  apply (path_separate (add_nonneg hx hu.1) (add_le_add hy hv.2)
    (by linarith only [hu.2,hv.1,hxy])).trans
  have hh := Real.exp_le_exp.mpr
    (show -(y-x)/4 + (-1/4) ≤ -(y+v-(x+u))/4 by linarith only [hu.1,hv.2])
  rw [Real.exp_add] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1/4))
    (Real.exp_pos (-(y-x)/4)).le, Real.exp_pos (-(y-x)/4)]

end LastIterate.Lower.Construction
