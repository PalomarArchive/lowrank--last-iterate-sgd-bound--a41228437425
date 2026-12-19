module

public import LastIterate.Lower.Scalar

/-!
# The early clock against the origin

The dependence on the ambient dimension drops out by using an absolute sum bound
at one endpoint and a coordinatewise step bound at the other endpoint.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t : ℕ}

theorem vertex_diff (n i k : ℕ) (j : Fin (dim n)) :
    |vertex n i j - vertex n k j| ≤ 2 := by
  exact (abs_sub _ _).trans (by linarith only [vertex_bound n i j, vertex_bound n k j])

theorem path_lip (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (j : Fin (dim n)) :
    |path n y j - path n x j| ≤ 2 * (y-x) := by
  have hy := hx.trans hxy
  have hl := Nat.floor_mono hxy
  have h0 := Nat.floor_le hy
  have h1 := Nat.lt_floor_add_one x
  rcases hl.eq_or_lt with h | h
  · have he : path n y j - path n x j =
        (y-x) * (vertex n (⌊y⌋₊+1) j - vertex n ⌊y⌋₊ j) := by
      unfold path Ramps.mix
      rw [h]
      ring
    rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (vertex_diff _ _ _ _) (sub_nonneg.mpr hxy)
  rcases (Nat.succ_le_of_lt h).eq_or_lt with hh | hh
  · have ha : path n y j - vertex n ⌊y⌋₊ j =
        (y-⌊y⌋₊) * (vertex n (⌊y⌋₊+1) j - vertex n ⌊y⌋₊ j) := by
      unfold path Ramps.mix
      ring
    have hb : vertex n ⌊y⌋₊ j - path n x j =
        ((⌊x⌋₊:ℝ)+1-x) * (vertex n (⌊x⌋₊+1) j - vertex n ⌊x⌋₊ j) := by
      rw [← hh]
      unfold path Ramps.mix
      ring
    apply (abs_sub_le _ (vertex n ⌊y⌋₊ j) _).trans
    rw [ha, hb, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h0),
      abs_of_pos (sub_pos.mpr h1)]
    have hh' : (⌊x⌋₊:ℝ)+1 = ⌊y⌋₊ := by exact_mod_cast hh
    linarith only [hh', mul_le_mul_of_nonneg_left (vertex_diff n (⌊y⌋₊+1) ⌊y⌋₊ j)
      (sub_nonneg.mpr h0), mul_le_mul_of_nonneg_left (vertex_diff n (⌊x⌋₊+1) ⌊x⌋₊ j)
      (sub_nonneg.mpr h1.le)]
  · have hh' : (⌊x⌋₊:ℝ)+2 ≤ ⌊y⌋₊ := by exact_mod_cast Nat.succ_le_of_lt hh
    apply (abs_sub _ _).trans
    linarith only [path_bound n hy j, path_bound n hx j, hh', h1, h0]

theorem log_step {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ a + 1) :
    a * (log b - log a) ≤ 1 := by
  have hb' := ha.trans_le hb
  rw [← Real.log_div hb'.ne' ha.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) ha.le).trans
  rw [mul_sub, mul_div_cancel₀ _ ha.ne']
  linarith only [hc]

theorem path_step (n : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (hc : b ≤ a + 1)
    (j : Fin (dim n)) :
    |(√b * path n (log b) j - √a * path n (log a) j) * √a| ≤ 3 := by
  have ha' := zero_lt_one.trans_le ha
  have hlog := Real.log_le_log ha' hb
  have h1 := mul_le_mul_of_nonneg_left (path_lip n (Real.log_nonneg ha) hlog j) ha'.le
  have h2 : (√b - √a) * √a ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg b)
    rw [Real.mul_self_sqrt (ha'.le.trans hb)] at hh
    rw [sub_mul, Real.mul_self_sqrt ha'.le]
    linarith only [hc, hh]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [abs_sub_comm]
  apply (mul_le_mul_of_nonneg_right (product_change
    (show |√a| ≤ √a by rw [abs_of_nonneg (sqrt_nonneg _)])
    (path_bound n (Real.log_nonneg (ha.trans hb)) j)
    (show |path n (log a) j - path n (log b) j| ≤ |path n (log b) j - path n (log a) j|
      by rw [abs_sub_comm])
    (show |√a - √b| ≤ √b - √a by rw [abs_sub_comm, abs_of_nonneg
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hb))])) (Real.sqrt_nonneg a) |>.trans ?_)
  have h3 := Real.sq_sqrt ha'.le
  linarith only [h2, h1, log_step ha' hb hc, congrArg
    (fun z ↦ z * |path n (log b) j - path n (log a) j|) h3]

theorem min_time (n t k : ℕ) :
    min (r n (t+1)) k ≤ min (r n t) k ∧
      min (r n t) k ≤ min (r n (t+1)) k + 1 := by
  rw [r_step n t, ← min_add_add_right]
  exact ⟨min_le_min_right _ (le_add_of_nonneg_right zero_le_one),
    min_le_min_left _ (le_add_of_nonneg_right zero_le_one)⟩

theorem Mature.early_self (h : Mature p n) (hp : Allowed p) (ht : t < n) :
    -1 ≤ ∑ j, (earlyClock p n t j - earlyClock p n (t+1) j) * earlyClock p n (t+1) j := by
  let a := min (r n (t+1)) (M₀ n)
  let b := min (r n t) (M₀ n)
  have ha : 1 ≤ a := le_min (r_ge h.pos ht) (by exact_mod_cast M₀_pos h.pos h.many)
  have hd := min_time n t (M₀ n)
  have hc : 0 ≤ p.γ / L n := div_nonneg hp.gamma.1 (zero_le_one.trans (log_ge h.horizon))
  have hh (j : Fin (dim n)) :
      -(p.γ / L n * 3) * |path n (log a) j| ≤
        (earlyClock p n t j - earlyClock p n (t+1) j) * earlyClock p n (t+1) j := by
    let e := (√b * path n (log b) j - √a * path n (log a) j) * √a
    have he : |e| ≤ 3 := path_step n ha hd.1 hd.2 j
    have hx := mul_le_mul_of_nonneg_right he (abs_nonneg (path n (log a) j))
    rw [← abs_mul] at hx
    have hy := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hx) hc
    have hz := congrArg (fun u ↦ u * (e * path n (log a) j)) (Real.sq_sqrt hc)
    change _ ≤ (√(p.γ / L n) * √b * path n (log b) j -
      √(p.γ / L n) * √a * path n (log a) j) * (√(p.γ / L n) * √a * path n (log a) j)
    unfold e at hy hz
    linarith only [hy, hz]
  apply le_trans _ (sum_le_sum (fun j _ ↦ hh j))
  rw [← mul_sum]
  have hu := mul_le_mul_of_nonneg_left (path_l1 n (Real.log_nonneg ha)) hc
  have hf : p.γ / L n ≤ 1/100 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le (log_ge h.horizon))]
    linarith only [hp.gamma.2, h.log_big]
  linarith only [hu, hf]

end LastIterate.Lower.Construction
