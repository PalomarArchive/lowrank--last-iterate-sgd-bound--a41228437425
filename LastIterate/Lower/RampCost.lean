module

public import LastIterate.Lower.Stair

/-!
# Cost of the principal record at both ramp speeds

The marker for the faster speed is conservative. Before it is set even
the segment immediately following the source of a multisegment comparison
has the slow speed.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n t s i : ℕ} {x y : ℝ} {p : Params}

def reached (n t s : ℕ) :=
  (33:ℝ) / 4 * stages n * B n ≤ max (ξ n (t+1)) (ξ n (s+1))

open scoped Classical in
noncomputable def speedSq (p : Params) (n t s : ℕ) :=
  p.ζ₀^2 / L n + if reached n t s then p.ζ^2 else 0

noncomputable def costCap (n t s : ℕ) :=
  min ((ξ n (s+1) - ξ n (t+1))^2) (B n^2)

theorem Mature.speed_nonneg (h : Mature p n) (t s : ℕ) :
    0 ≤ speedSq p n t s := by
  have hl := log_ge h.horizon
  unfold speedSq
  split <;> positivity

theorem Mature.slow_index (h : Mature p n) (ht : ξ n t < 33/4 * stages n * B n) :
    ⌊z n t⌋₊ < 4 * stages n := by
  have hm := h.many
  have hb := B_pos hm
  have hu : phase n t ≤ 2 * ((4*stages n-1:ℕ):ℝ) := by
    rw [phase, div_le_iff₀ hb, Nat.cast_sub (by omega)]
    push_cast
    linarith only [ht, mul_le_mul_of_nonneg_right h.big hb.le, hb]
  rw [z_eq hm]
  have hh := (Nat.floor_le (stair_range _ (phase n t)).1).trans
    (stair_upper (by omega : 4*stages n-1 ≤ 5*stages n) hu)
  exact lt_of_le_of_lt (Nat.cast_le.mp hh) (by omega)

theorem Mature.ramp_rate (h : Mature p n) (hi : i ≤ max ⌊z n (t+1)⌋₊ ⌊z n (s+1)⌋₊) :
    Ramps.inc (amp p n) i ^ 2 ≤ speedSq p n t s * B n^2 := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  rcases lt_or_ge i (4*stages n) with hh | hh
  · have he : Ramps.inc (amp p n) i = slow p n := by
      rw [Ramps.inc, amp_before _ hh, amp_before _ hh.le]
      push_cast
      ring
    rw [he, slow, div_pow, Real.sq_sqrt hl.le, mul_pow, mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold speedSq
    apply le_add_of_nonneg_right
    split <;> positivity
  have hr : reached n t s := by
    by_contra he
    obtain ⟨hx,hy⟩ := max_lt_iff.mp (lt_of_not_ge he)
    exact (not_le.mpr (max_lt (h.slow_index hx) (h.slow_index hy))) (hh.trans hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  have he : Ramps.inc (amp p n) (4 * stages n+j) = fast p n := by
    rw [Ramps.inc, Nat.add_assoc, amp_after, amp_after]
    push_cast
    ring
  rw [he, fast, mul_pow, speedSq, ite_eq_left hr]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

theorem Mature.shared_ramp (h : Mature p n) (hts : ξ n (t+1) ≤ ξ n (s+1))
    (hd : ξ n (s+1) - ξ n (t+1) < B n) :
    ∃ i x y, OnRamp n (t+1) i x ∧ OnRamp n (s+1) i y ∧
      i ≤ ⌊z n (t+1)⌋₊ ∧ (y-x)^2 * B n^2 ≤ costCap n t s := by
  have hb := B_pos h.many
  have he := phase_sub n (t+1) (s+1)
  have hh := div_nonneg (sub_nonneg.mpr hts) hb.le
  have hz : phase n (t+1) ≤ phase n (s+1) := sub_nonneg.mp (hh.trans he.ge)
  have hv := stair_short (5*stages n) hz (he.trans_lt ((div_lt_one hb).mpr hd))
  have hm := stair_mono (5*stages n) hz
  rw [← z_eq h.many, ← z_eq h.many] at hv hm
  let i := ⌊z n (t+1)⌋₊
  let x := z n (t+1) - i
  let y := z n (s+1) - i
  have hx : OnRamp n (t+1) i x := own_ramp _ _
  have hy : OnRamp n (s+1) i y := ⟨by unfold y; ring,
    sub_nonneg.mpr hv.1, by unfold y i; linarith only [hv.2.1]⟩
  refine ⟨i,x,y,hx,hy,le_rfl,?_⟩
  have hyx : y-x = z n (s+1) - z n (t+1) := sub_sub_sub_cancel_right _ _ _
  have h0 := sub_nonneg.mpr hm
  rw [costCap, hyx, ← mul_pow]
  apply le_min
  · exact pow_le_pow_left₀ (mul_nonneg h0 hb.le)
      ((le_div_iff₀ hb).mp (hv.2.2.trans he.le)) 2
  apply pow_le_pow_left₀ (mul_nonneg h0 hb.le) _ 2
  exact mul_le_of_le_one_left hb.le (by linarith only [hyx, hx.2.1,hy.2.2])
theorem Mature.short_main (h : Mature p n) (hd : |ξ n (s+1) - ξ n (t+1)| < B n) :
    -(speedSq p n t s * costCap n t s)/4 ≤ mainGap p n t s := by
  have hh : ∃ i x y, OnRamp n (t+1) i x ∧ OnRamp n (s+1) i y ∧
      i ≤ max ⌊z n (t+1)⌋₊ ⌊z n (s+1)⌋₊ ∧ (y-x)^2 * B n^2 ≤ costCap n t s := by
    rcases le_total (ξ n (t+1)) (ξ n (s+1)) with hu | hu
    · obtain ⟨i,x,y,ht,hs,hi,he⟩ := h.shared_ramp hu ((le_abs_self _).trans_lt hd)
      exact ⟨i,x,y,ht,hs,hi.trans (le_max_left _ _),he⟩
    rw [abs_sub_comm] at hd
    obtain ⟨i,x,y,ht,hs,hi,he⟩ := h.shared_ramp hu ((le_abs_self _).trans_lt hd)
    refine ⟨i,y,x,hs,ht,hi.trans (le_max_right _ _),?_⟩
    rw [costCap, sub_sq_comm, sub_sq_comm (ξ n (s+1))]
    exact he
  obtain ⟨i,x,y,ht,hs,hi,he⟩ := hh
  rw [mainGap_eq ht hs, Ramps.same_segment]
  linarith only [mul_le_mul_of_nonneg_left he (h.speed_nonneg t s),
    mul_le_mul_of_nonneg_right (h.ramp_rate hi) (sq_nonneg (y-x))]

theorem Mature.z_mono (h : Mature p n) (he : ξ n t ≤ ξ n s) : z n t ≤ z n s := by
  rw [z_eq h.many,z_eq h.many]
  exact stair_mono _ (sub_nonneg.mp (by
    rw [phase_sub]
    exact div_nonneg (sub_nonneg.mpr he) (B_pos h.many).le))

theorem Mature.forward_main (h : Mature p n) (hd : B n ≤ ξ n (s+1) - ξ n (t+1)) :
    -(speedSq p n t s * costCap n t s)/4 ≤ mainGap p n t s := by
  have hb := B_pos h.many
  have hz := h.z_mono (sub_nonneg.mp (hb.le.trans hd))
  have hi := Nat.floor_mono hz
  have hx := own_ramp n (t+1)
  have hy := own_ramp n (s+1)
  rw [costCap, min_eq_right (pow_le_pow_left₀ hb.le hd 2), mainGap_eq hx hy]
  have hu := h.ramp_rate (hi.trans (le_max_right ⌊z n (t+1)⌋₊ _))
  rcases hi.eq_or_lt with he | he
  · rw [he, Ramps.same_segment]
    rw [he] at hu hx
    have hv := pow_le_one₀ (sub_nonneg.mpr
      (sub_le_sub hz (le_refl (⌊z n (s+1)⌋₊:ℝ))))
      (sub_le_self _ hx.2.1 |>.trans hy.2.2) (n := 2)
    linarith only [hu, mul_le_mul_of_nonneg_left hv
      (sq_nonneg (Ramps.inc (amp p n) ⌊z n (s+1)⌋₊))]
  exact h.admissible.forward he hx.2 hy.2 hu
    (h.ramp_rate (he.trans_le (le_max_right _ _)))

theorem Mature.main_floor (h : Mature p n) (hd : ξ n (t+1) - ξ n (s+1) < B n) :
    -(speedSq p n t s * costCap n t s)/4 ≤ mainGap p n t s := by
  rcases le_or_gt (B n) (ξ n (s+1) - ξ n (t+1)) with he | he
  · exact h.forward_main he
  exact h.short_main (abs_lt.mpr ⟨by linarith only [hd],he⟩)

end LastIterate.Lower.Construction
