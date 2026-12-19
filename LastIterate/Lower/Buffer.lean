module

public import LastIterate.Lower.Margin

/-!
# Restoring the comparison with the common minimum

The extra scalar decreases by a constant at each step. Its self product pays
for the large fixed scaling of the Gaussian block, and its directed product is
exactly the change of its height. The initial cost is linear in the horizon.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Gaussian
open scoped RealInnerProductSpace

variable {n m d : ℕ} {p : Params} {w v : Word m} {i : Fin m}

noncomputable def extra (n t : ℕ) := 1 + r n t / N n
noncomputable def reserve (n t : ℕ) := 25000 * √(N n) + r n t / √(N n)

noncomputable def line (n : ℕ) (w : Word m) : State 1 :=
  WithLp.toLp 2 (fun _ ↦ reserve n w.length)

theorem line_inner (n : ℕ) (w v : Word m) :
    ⟪line n w, line n v⟫ = reserve n w.length * reserve n v.length := by
  rw [PiLp.inner_apply]
  simp [line, mul_comm]

theorem reserve_step (hn : 0 < n) (t s : ℕ) :
    (reserve n t - reserve n (t+1)) * reserve n s = 24999 + extra n s := by
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right _ _)
  have hh : reserve n t - reserve n (t+1) = 1 / √(N n) := by
    rw [reserve, reserve, r_step n t]
    ring
  rw [hh, reserve, extra, mul_add,
    show 1 / √(N n) * (25000 * √(N n)) = 25000 by field_simp]
  rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

theorem line_self (hn : 0 < n) (i : Fin m) (w : Word m) :
    selfProduct (line n) i w = 24999 + extra n (w.length+1) := by
  rw [selfProduct, inner_sub_left, line_inner, line_inner, List.length_append,
    List.length_singleton, ← sub_mul, reserve_step hn]

theorem line_pair (hn : 0 < n) (i : Fin m) (w v : Word m) :
    directedProduct (line n) i w v = extra n (v.length+1) - extra n (w.length+1) := by
  rw [directedProduct, inner_sub_right, inner_sub_left, inner_sub_left]
  simp only [line_inner, List.length_append, List.length_singleton, ← sub_mul, reserve_step hn]
  ring

theorem line_norm (hn : 0 < n) : ‖line n ([] : Word m)‖^2 = 25001^2 * (N n:ℝ) := by
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right _ _)
  have he : reserve n 0 = 25001 * √(N n) := by
    rw [reserve, r, Nat.cast_zero, sub_zero,
      show (N n:ℝ) / √(N n) = √(N n) from (div_eq_iff (by positivity)).mpr
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm]
    ring
  rw [← real_inner_self_eq_norm_sq, line_inner, List.length_nil, he, ← sq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem Mature.allowance (h : Mature p n) (hw : Fresh n i w) (hv : Fresh n i v) :
    (data p n).allowance n w.length v.length ≤ margin n w v / (512 * L n) := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hx := r_ge h.pos hw.2.2
  have hy := r_ge h.pos hv.2.2
  have hd (t : ℕ) : (data p n).left n t = r n t := by simp [Blocks.left, data, r, N]
  have hk : (data p n).k = 1/64/L n := rfl
  rw [Blocks.allowance, hd, hd, hk, margin]
  split
  · have he := Real.log_le_log (zero_lt_one.trans_le hx)
      (show r n (w.length+1) ≤ r n (v.length+1) from ‹_›)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he)]
    rw [le_div_iff₀ (by positivity), le_min_iff]
    have hu : log (r n (v.length+1)) ≤ L n :=
      Real.log_le_log (zero_lt_one.trans_le hy) (sub_le_self _ (Nat.cast_nonneg _))
    constructor
    · field_simp
      linarith only [hu, Real.log_nonneg hx, hl]
    · field_simp
      linarith only [mul_le_mul_of_nonneg_right (log_ge h.horizon) (sub_nonneg.mpr he), he]
  · have he := Real.log_le_log (zero_lt_one.trans_le hy) (le_of_not_ge ‹_›)
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact le_of_eq (by ring)

noncomputable def adjusted (n : ℕ) (Y : Word m → State d) (w : Word m) :=
  join (Y w) (line n w)

theorem adjusted_self (hn : 0 < n) {Y : Word m → State d} (hy : LinearMargin n Y)
    (hw : Fresh n i w) : extra n (w.length+1) ≤ selfProduct (adjusted n Y) i w := by
  unfold adjusted
  rw [self_join, line_self hn]
  linarith only [hy.self i w hw]

theorem Mature.adjusted_pair (h : Mature p n) {Y : Word m → State d} (hy : LinearMargin n Y)
    (hw : Fresh n i w) (hv : Fresh n i v) :
    directedProduct (adjusted n Y) i w v ≤ extra n (v.length+1) - extra n (w.length+1) -
      (data p n).allowance n w.length v.length := by
  unfold adjusted
  rw [directed_join, line_pair h.pos]
  linarith only [h.allowance hw hv, hy.pair i w v hw hv]

end LastIterate.Lower.Construction
