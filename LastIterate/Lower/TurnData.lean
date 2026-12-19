module

public import LastIterate.Lower.Switch

/-!
# Applying the angular error bound to the exact SGD time grid
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ}

noncomputable def span (n t s : ℕ) := N n * clipped n t s

theorem Mature.span_bound (h : Mature p n) (w : Window n t s) :
    |r n (s+1)-r n (t+1)| ≤ span n t s := by
  have ha := zero_lt_one.trans_le (r_ge h.pos w.ht)
  have hb := zero_lt_one.trans_le (r_ge h.pos w.hs)
  have ht : r n (t+1) ≤ N n := sub_le_self _ (Nat.cast_nonneg _)
  have hs : r n (s+1) ≤ N n := sub_le_self _ (Nat.cast_nonneg _)
  rw [span,clipped,h.distance_log w,mul_min_of_nonneg _ _ (Nat.cast_nonneg _),mul_one]
  apply le_min (abs_le.mpr ⟨by linarith only [hb,ht],by linarith only [ha,hs]⟩)
  rcases le_total (r n (t+1)) (r n (s+1)) with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha he))]
    exact (log_distance ha hb).trans (mul_le_mul_of_nonneg_right hs
      (sub_nonneg.mpr (Real.log_le_log ha he)))
  rw [abs_sub_comm,abs_sub_comm (log (r n (s+1))),abs_of_nonneg (sub_nonneg.mpr he),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb he))]
  exact (log_distance hb ha).trans (mul_le_mul_of_nonneg_right ht
    (sub_nonneg.mpr (Real.log_le_log hb he)))

theorem Mature.radius_diff (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (i : Fin (count n)) :
    |radiusFactor p n (t+1) i - radiusFactor p n (s+1) i| ≤ 2 * (span n t s / freqScale n i) := by
  have hh : χ n (t+1) ∈ Set.Icc (0:ℝ) 1 := clip_range _
  have hr := radial_bounds hp.toValid (arg_pos w.hs i).le
  have hk := freq_pos i
  have he := h.chi_distance t s
  rw [abs_sub_comm] at he
  have hd : clipped n t s ≤ span n t s / freqScale n i := by
    rw [le_div_iff₀ hk,span,mul_comm]
    exact mul_le_mul_of_nonneg_right ((freq_le h.padding i).trans
      (by exact_mod_cast M_le n)) (clipped_nonneg n t s)
  have hg := radial_lip hp.toValid (arg n t i) (arg n s i)
  unfold arg at hg hr
  rw [← sub_div,abs_div,abs_of_pos hk,abs_sub_comm (r n (t+1))] at hg
  apply (product_change (abs_le.mpr ⟨by linarith only [hh.1],hh.2⟩)
    (abs_le.mpr ⟨by linarith only [hr.1],hr.2⟩)
    (hg.trans (div_le_div_of_nonneg_right (h.span_bound w) hk.le)) (he.trans hd)).trans
  exact le_of_eq (by ring)

theorem Mature.radius_inc (h : Mature p n) (hp : Allowed p) (ht : t < n)
    (i : Fin (count n)) :
    |radiusFactor p n t i - radiusFactor p n (t+1) i| ≤ 3/freqScale n i := by
  have hh : χ n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
  have hr := radial_bounds hp.toValid (arg_pos ht i).le
  have hk := freq_pos i
  have hg := radial_lip hp.toValid (r n t / freqScale n i) (r n (t+1) / freqScale n i)
  rw [← sub_div,r_step n t,add_sub_cancel_left,abs_div,abs_one,abs_of_pos hk] at hg
  unfold arg at hr
  rw [radiusFactor, radiusFactor, r_step n t]
  apply (product_change (abs_le.mpr ⟨by linarith only [hh.1],hh.2⟩)
    (abs_le.mpr ⟨by linarith only [hr.1],hr.2⟩)
    hg (h.χ_bound ht i)).trans
  exact le_of_eq (by ring)

theorem Mature.radius_error (h : Mature p n) (hp : Allowed p) (ht : t < n)
    (i : Fin (count n)) :
    |freqScale n i * (radiusFactor p n t i - radiusFactor p n (t+1) i) -
      freqScale n i * switchDiff n t - p.ε * bump (arg n t i)| ≤ 2 / freqScale n i := by
  have hk := freq_pos i
  have he := log_shift (r_ge h.pos ht)
  rw [← r_step n t] at he
  have hx : radiusFactor p n t i - radiusFactor p n (t+1) i - switchDiff n t =
      radial p (arg n t i + 1 / freqScale n i) - radial p (arg n t i) := by
    rw [radiusFactor,radiusFactor,switchDiff,show r n t / freqScale n i =
      arg n t i + 1 / freqScale n i by rw [r_step n t,add_div]; rfl]
    rcases le_total (log (r n (t+1))-log (M n)) 2 with hu | hu
    · rw [h.chi_on ht (by linarith only [hu,h.wide]),
        h.chi_on ht.le (by linarith only [hu,he,h.wide]),one_mul,one_mul,sub_self,sub_zero]
      rfl
    have ha := h.arg_high ht hu i
    have hb := ha.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / freqScale n i))
    change _ * radial p _ - _ * radial p (arg n t i) - _ = _
    rw [radial_one p ha,radial_one p hb]
    ring
  rw [← mul_sub,hx]
  exact radial_step hp hk _

end LastIterate.Lower.Construction
