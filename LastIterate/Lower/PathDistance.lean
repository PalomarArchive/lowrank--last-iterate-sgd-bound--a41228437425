module

public import LastIterate.Lower.Widening

/-!
# Dimension-free variation on the interpolated path

A single step in logarithmic time crosses at most one vertex. For a
longer interval the sum of the two endpoint norms is already sufficient.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {x y u a b : ℝ} {n : ℕ}

noncomputable def distance₁ {ι : Type} [Fintype ι] (v w : ι → ℝ) :=
  ∑ i, |v i - w i|

theorem distance₁_comm {ι : Type} [Fintype ι] (v w : ι → ℝ) :
    distance₁ v w = distance₁ w v := sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

theorem distance₁_triangle {ι : Type} [Fintype ι] (v w z : ι → ℝ) :
    distance₁ v z ≤ distance₁ v w + distance₁ w z := by
  unfold distance₁
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ abs_sub_le _ _ _

theorem distance₁_max {ι : Type} [Fintype ι] (v w : ι → ℝ) :
    distance₁ v w ≤ (∑ i, |v i|) + ∑ i, |w i| := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ abs_sub _ _

theorem segment_length (n i : ℕ) {v w : Fin (dim n) → ℝ} (hu : 0 ≤ u)
    (he : ∀ j, v j - w j = u * (vertex n (i+1) j - vertex n i j)) :
    distance₁ v w ≤ 10 * u := by
  simp only [distance₁,he,abs_mul,abs_of_nonneg hu,← mul_sum]
  rw [mul_comm 10]
  apply mul_le_mul_of_nonneg_left _ hu
  apply (distance₁_max _ _).trans
  linarith only [vertex_l1 n (i+1), vertex_l1 n i]

theorem path_distance_le (n : ℕ) (hx : 0 ≤ x) (he : x ≤ y) :
    distance₁ (path n y) (path n x) ≤ 10 * (y-x) := by
  have hy := hx.trans he
  have hl := Nat.floor_mono he
  have h0 := Nat.floor_le hy
  have h1 := Nat.lt_floor_add_one x
  rcases hl.eq_or_lt with h | h
  · apply segment_length n ⌊y⌋₊ (sub_nonneg.mpr he)
    intro j
    unfold path Ramps.mix
    rw [h]
    ring
  rcases (Nat.succ_le_of_lt h).eq_or_lt with hh | hh
  · have hv : (⌊x⌋₊:ℝ)+1 = ⌊y⌋₊ := by exact_mod_cast hh
    have ha : distance₁ (path n y) (vertex n ⌊y⌋₊) ≤ 10 * (y-⌊y⌋₊) := by
      apply segment_length n ⌊y⌋₊ (sub_nonneg.mpr h0)
      intro j
      unfold path Ramps.mix
      ring
    have hb : distance₁ (vertex n ⌊y⌋₊) (path n x) ≤ 10 * ((⌊x⌋₊:ℝ)+1-x) := by
      apply segment_length n ⌊x⌋₊ (sub_nonneg.mpr h1.le)
      intro j
      rw [← hh]
      unfold path Ramps.mix
      ring
    apply (distance₁_triangle _ (vertex n ⌊y⌋₊) _).trans
    linarith only [hv, ha, hb]
  have hh' : (⌊x⌋₊:ℝ)+2 ≤ ⌊y⌋₊ := by exact_mod_cast Nat.succ_le_of_lt hh
  apply (distance₁_max _ _).trans
  linarith only [path_l1 n hy,path_l1 n hx,hh',h1,h0]

theorem path_distance (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    distance₁ (path n y) (path n x) ≤ 10 * min 1 |y-x| := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10)]
  apply le_min
  · apply (distance₁_max _ _).trans
    linarith only [path_l1 n hx, path_l1 n hy]
  rcases le_total x y with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact path_distance_le n hx he
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he),distance₁_comm]
  exact path_distance_le n hy he

theorem root_distance (ha : 0 < a) (hb : 0 < b) (hd : log b - log a ≤ 4) :
    |√b - √a| ≤ 16 * √a * min 1 |log b - log a| := by
  have hu : √b / √a ≤ 16 := by
    rw [root_ratio ha hb]
    exact (Real.exp_le_exp.mpr (by linarith only [hd] :
      (log b - log a)/2 ≤ 2)).trans exp_two_le
  have hv := (div_le_iff₀ (by positivity : 0 < √a)).mp hu
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 16 * √a), mul_one]
  refine le_min (abs_le.mpr ⟨by linarith only [sqrt_nonneg a,sqrt_nonneg b],
    by linarith only [hv,sqrt_nonneg a]⟩) ?_
  have he {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hcd : c ≤ d) (hh : √d ≤ 16 * √a) :
      |√d - √c| ≤ 16 * √a * |log d - log c| := by
    have hl := sub_nonneg.mpr (Real.log_le_log hc hcd)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hcd)), abs_of_nonneg hl]
    apply le_trans _ (mul_le_mul_of_nonneg_right hh hl)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < √d)
    rw [← mul_assoc, Real.mul_self_sqrt hd.le, mul_sub, Real.mul_self_sqrt hd.le]
    apply (sub_le_sub le_rfl _).trans (log_distance hc hd)
    exact (Real.mul_self_sqrt hc.le).symm.le.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hcd) (sqrt_nonneg c))
  rcases le_total a b with h | h
  · exact he ha hb h hv
  rw [abs_sub_comm, abs_sub_comm (log b)]
  exact he hb ha h (by linarith only [sqrt_nonneg a])

theorem raw_distance (n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : log b - log a ≤ 4) :
    distance₁ (rawPath n b) (rawPath n a) ≤ 90 * √a * min 1 |log b - log a| := by
  have hl := path_distance n (Real.log_nonneg ha) (Real.log_nonneg hb)
  have hr := root_distance (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb) hd
  have hh (j : Fin (dim n)) (_ : j ∈ univ) :
      |rawPath n b j - rawPath n a j| ≤
        √a * |path n (log b) j - path n (log a) j| + |√b - √a| * |path n (log b) j| := by
    rw [rawPath, rawPath, show √b * path n (log b) j - √a * path n (log a) j =
      √a * (path n (log b) j - path n (log a) j) + (√b-√a) * path n (log b) j by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)])
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold distance₁ at hl
  linarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg a), hr,
    mul_le_mul_of_nonneg_left (path_l1 n (Real.log_nonneg hb)) (abs_nonneg (√b-√a))]

end LastIterate.Lower.Construction
