module

public import LastIterate.Lower.Terminal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dimension-free estimates for the deterministic path

The compressed tail still has bounded absolute sum. A finite sum of hat functions
extends each coordinate to the whole real line, so differentiating the moving average
only requires the fundamental theorem of calculus for continuous scalar functions.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter MeasureTheory
open scoped Topology

noncomputable section

def hat (i : ℕ) (x : ℝ) := max (1 - |x - i|) 0

theorem hat_eq {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    hat i x = (if i = ⌊x⌋₊ then 1 - (x - ⌊x⌋₊) else 0) +
      (if i = ⌊x⌋₊ + 1 then x - ⌊x⌋₊ else 0) := by
  have hl := Nat.floor_le hx
  have hu := Nat.lt_floor_add_one x
  unfold hat
  split_ifs with h h'
  · omega
  · rw [h, abs_of_nonneg (sub_nonneg.mpr hl), max_eq_left (by linarith), add_zero]
  · rw [‹i = ⌊x⌋₊ + 1›, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]
    ring
  · rw [zero_add, max_eq_right]
    rcases lt_or_ge i ⌊x⌋₊ with hi | hi
    · have hi' : (i:ℝ)+1 ≤ ⌊x⌋₊ := by exact_mod_cast Nat.succ_le_of_lt hi
      linarith only [hi', hl, le_abs_self (x-i)]
    · have hi' : (⌊x⌋₊:ℝ)+2 ≤ i := by exact_mod_cast (show ⌊x⌋₊+2 ≤ i by omega)
      linarith only [hi', hu, neg_le_abs (x-i)]

def extension (n : ℕ) (j : Fin (dim n)) (x : ℝ) :=
  ∑ i ∈ range (dim n), hat i x * vertex n i j

theorem extension_cont (n : ℕ) (j : Fin (dim n)) : Continuous (extension n j) := by
  unfold extension hat
  fun_prop

theorem path_eq (n : ℕ) (j : Fin (dim n)) {x : ℝ} (hx : 0 ≤ x) :
    path n x j = extension n j x := by
  have he (k : ℕ) (z : ℝ) :
      (∑ i ∈ range (dim n), (if i = k then z else 0) * vertex n i j) =
        z * vertex n k j := by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_range]
    split
    · rfl
    · simp [vertex, show j.val < k by omega]
  simp only [extension, hat_eq hx, add_mul, sum_add_distrib, he, path, Ramps.mix]

theorem vertex_l1 (n i : ℕ) :
    ∑ j : Fin (dim n), |vertex n i j| ≤ 5 := by
  let f (k : ℕ) : ℝ := if k < i then 0 else ((4:ℝ)/5)^(k-i)
  have hh (j : Fin (dim n)) : |vertex n i j| ≤ f j.val := by
    unfold f vertex
    split_ifs with h hi hj
    · simp
    · simp [hi]
    all_goals
      rw [show j.val-i = j.val-i-1+1 by omega, pow_succ, Nat.add_sub_cancel,
        abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((4:ℝ)/5)^(j.val-i-1))]
      norm_num
      linarith only [show 0 ≤ ((4:ℝ)/5)^(j.val-i-1) by positivity]
  apply (sum_le_sum (s := univ) (fun j _ ↦ hh j)).trans
  rw [Fin.sum_univ_eq_sum_range f]
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show dim n ≤ i + dim n by omega)) (by intro k _ _; unfold f; split <;> positivity))
  rw [sum_range_add, sum_eq_zero (fun k hk ↦ ite_eq_left (mem_range.mp hk)), zero_add]
  simp only [f, Nat.add_sub_cancel_left, Nat.not_lt_of_ge (Nat.le_add_right _ _),
    ite_false]
  have he := geom_sum_mul ((4:ℝ)/5) (dim n)
  linarith only [he, show 0 ≤ ((4:ℝ)/5)^(dim n) by positivity]

theorem path_l1 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j, |path n x j| ≤ 5 := by
  have h₀ := sub_nonneg.mpr (Nat.floor_le hx)
  have h₁ : 0 ≤ 1 - (x - ⌊x⌋₊) := by linarith [Nat.lt_floor_add_one x]
  unfold path Ramps.mix
  apply (sum_le_sum (fun j _ ↦ abs_add_le _ _)).trans
  simp only [abs_mul, abs_of_nonneg h₀, abs_of_nonneg h₁, sum_add_distrib, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (vertex_l1 n ⌊x⌋₊) h₁,
    mul_le_mul_of_nonneg_left (vertex_l1 n (⌊x⌋₊+1)) h₀]

theorem smooth_eq (n : ℕ) (j : Fin (dim n)) {x : ℝ} (hx : 0 ≤ x) :
    smoothPath n x j = ∫ u in (0:ℝ)..1, extension n j (x+u) := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro u hu
  exact path_eq n j (add_nonneg hx hu.1)

theorem smooth_l1 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j, |smoothPath n x j| ≤ 5 := by
  have hc (j : Fin (dim n)) : Continuous (fun u ↦ |extension n j (x+u)|) :=
    ((extension_cont n j).comp (continuous_const.add continuous_id)).abs
  have hi (j : Fin (dim n)) (_ : j ∈ univ) :=
    (hc j).intervalIntegrable (μ := volume) 0 1
  simp only [smooth_eq n _ hx]
  apply (sum_le_sum (fun j _ ↦ intervalIntegral.abs_integral_le_integral_abs zero_le_one)).trans
  rw [← intervalIntegral.integral_finsetSum hi]
  have hh := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((continuous_finsetSum _ (fun j _ ↦ hc j)).intervalIntegrable _ _)
    (intervalIntegrable_const (c := (5:ℝ))) (by
      intro u hu
      have h := add_nonneg hx hu.1
      simpa only [path_eq n _ h] using path_l1 n h)
  simpa using hh

theorem smooth_deriv (n : ℕ) (j : Fin (dim n)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u ↦ smoothPath n u j) (path n (x+1) j - path n x j) x := by
  have hc := extension_cont n j
  have hi (z : ℝ) := hc.intervalIntegrable (μ := volume) 0 z
  have hd (z : ℝ) := intervalIntegral.integral_hasDerivAt_right (hi z)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he := ((hd (x+1)).comp x ((hasDerivAt_id' x).add_const 1)).sub (hd x)
  rw [path_eq _ _ (by positivity : 0 ≤ x+1), path_eq _ _ hx.le]
  rw [mul_one] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [smooth_eq _ _ hy.le, intervalIntegral.integral_comp_add_left, add_zero]
  exact (intervalIntegral.integral_interval_sub_left (hi (y+1)) (hi y)).symm

end

end LastIterate.Lower.Construction
