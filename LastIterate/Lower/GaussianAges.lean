module

public import LastIterate.Lower.GaussianRadius

/-!
# Gaussian inputs from moving labels

Use an alphabet enlarged by permanent auxiliary labels. A word already includes
the initial auxiliary prefix. Its length before the update is at least the scale,
so the entire changing part of the profile occurs at every query.
-/

@[expose] public section

namespace LastIterate.Lower.Gaussian

open Real Finset

variable {n k j : ℕ} {w v : Word n} {i : Fin n}

noncomputable def root (k j : ℕ) : ℝ := max (1 - (j:ℝ)/k) 0
noncomputable def drop (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => root k j ^ 2 - root k (j+1) ^ 2

theorem root_bound (k j : ℕ) : root k j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (by positivity)) zero_le_one⟩

theorem root_off (hk : 0 < k) (hj : k ≤ j) : root k j = 0 := by
  apply max_eq_right
  rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hj

theorem drop_value (hk : 0 < k) (hj : j < k) :
    drop k (j+1) = 2 * root k (j+1) / k + 1 / (k:ℝ)^2 := by
  have h1 : (j:ℝ) ≤ k := by exact_mod_cast hj.le
  have h2 : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast hj
  rw [drop, root, root, max_eq_left (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h1)),
    max_eq_left (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h2)), Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem drop_off (hk : 0 < k) (hj : k ≤ j) : drop k (j+1) = 0 := by
  rw [drop, root_off hk hj, root_off hk (Nat.le_succ_of_le hj), sub_self]

theorem drop_range (hk : 0 < k) (j : ℕ) : drop k j ∈ Set.Icc (0:ℝ) (2/k) := by
  cases j with
  | zero => exact ⟨le_rfl, by rw [drop]; positivity⟩
  | succ j =>
    rcases lt_or_ge j k with hj | hj
    · have h1 := (root_bound k (j+1)).1
      rw [drop_value hk hj]
      refine ⟨by positivity, ?_⟩
      have h2 : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast hj
      rw [root, max_eq_left (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h2)),
        Nat.cast_add, Nat.cast_one]
      field_simp
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    rw [drop_off hk hj]
    exact ⟨le_rfl, by positivity⟩

theorem drop_sum (hk : 0 < k) (hn : k < n) : ∑ a : Fin n, drop k a.val = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.val_zero, drop, zero_add]
    simp only [Fin.val_succ, drop]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ root k j ^ 2 - root k (j+1) ^ 2),
      sum_range_sub' (fun j ↦ root k j ^ 2), root_off hk (by omega : k ≤ n)]
    norm_num [root]

noncomputable def presence (w : Word n) (a : Fin n) : ℝ :=
  if (ranks w a).val < w.length then 1 else 0

noncomputable def X (k : ℕ) (w : Word n) (a : Fin n) := root k (ranks w a).val
noncomputable def δ (k : ℕ) (w : Word n) (a : Fin n) := drop k (ranks w a).val
noncomputable def coord (k : ℕ) (w : Word n) (a : Fin n) := presence w a - X k w a ^ 2
noncomputable def carrier (k : ℕ) (w : Word n) (a : Fin n) := 4 * (presence w a + X k w a ^ 2)

theorem present_count (hw : w.length ≤ n) : ∑ a, presence w a = (w.length:ℝ) := by
  unfold presence
  rw [Equiv.sum_comp (ranks w) (fun j : Fin n ↦ if j.val < w.length then (1:ℝ) else 0),
    Fin.sum_univ_eq_sum_range (fun j ↦ if j < w.length then (1:ℝ) else 0),
    ← sum_filter, show (range n).filter (· < w.length) = range w.length by
      ext; simp; omega, sum_const, card_range, nsmul_eq_mul, mul_one]

theorem last_rank (w : Word n) (i : Fin n) : (ranks (w ++ [i]) i).val = 0 := by
  rw [ranks_append, Fin.coe_cycleRange_of_le le_rfl, ite_eq_left rfl]

theorem age_change (hk : 0 < k) (hw : w.Nodup) (hi : i ∉ w) (hl : k ≤ w.length)
    (a : Fin n) :
    coord k w a = coord k (w ++ [i]) a - δ k (w ++ [i]) a ∧
    carrier k w a - carrier k (w ++ [i]) a =
      4 * δ k (w ++ [i]) a - if a = i then 8 else 0 := by
  have hu := unused_rank w hw i hi
  unfold coord carrier presence X δ
  by_cases he : a = i
  · subst a
    rw [last_rank, root_off hk (hl.trans hu), drop]
    simp [root, not_lt.mpr hu]
    norm_num
  have hne : ranks w a ≠ ranks w i := fun h ↦ he ((ranks w).injective h)
  rw [ranks_append, List.length_append, List.length_singleton, ite_eq_right he]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [Fin.coe_cycleRange_of_lt h, Nat.succ_lt_succ_iff, drop]
    constructor <;> ring
  rw [Fin.cycleRange_of_gt h]
  have ht : (ranks w i).val < (ranks w a).val := h
  have hd : drop k (ranks w a).val = 0 := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
      (show (ranks w a).val ≠ 0 by omega)
    rw [hb, drop_off hk (by omega)]
  rw [hd, ite_eq_right (by omega : ¬(ranks w a).val < w.length),
    ite_eq_right (by omega : ¬(ranks w a).val < w.length + 1)]
  simp

theorem X_last (k : ℕ) (w : Word n) (i : Fin n) : X k (w ++ [i]) i = 1 := by
  simp [X, last_rank, root]

theorem carrier_last (k : ℕ) (w : Word n) (i : Fin n) : carrier k (w ++ [i]) i = 8 := by
  simp [carrier, X_last, presence, last_rank]
  norm_num

theorem δ_sum (hk : 0 < k) (hn : k < n) (w : Word n) : ∑ a, δ k w a = 1 :=
  (Equiv.sum_comp (ranks w) (fun j ↦ drop k j.val)).trans (drop_sum hk hn)

theorem δ_sq (hk : 0 < k) (hn : k < n) (w : Word n) :
    ∑ a, δ k w a ^ 2 ∈ Set.Icc (0:ℝ) (2/k) := by
  refine ⟨sum_nonneg (fun i _ ↦ sq_nonneg _), ?_⟩
  have hh (a : Fin n) : δ k w a ^ 2 ≤ 2/k * δ k w a := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (drop_range hk _).2 (drop_range hk _).1
  apply (sum_le_sum (fun a _ ↦ hh a)).trans
  rw [← mul_sum, δ_sum hk hn, mul_one]

noncomputable def signed (k : ℕ) (w v : Word n) :=
  ∑ a, δ k w a * (X k v a ^ 2 - X k w a ^ 2)

noncomputable def mismatch (k : ℕ) (w v : Word n) :=
  ∑ a, (X k v a ^ 2 - X k w a ^ 2)^2

noncomputable def missing (k : ℕ) (w v : Word n) :=
  ∑ a, δ k w a * (presence w a - presence v a)

theorem missing_range (hk : 0 < k) (hn : k < n) (hw : k < w.length) (v : Word n) :
    missing k w v ∈ Set.Icc (0:ℝ) 1 := by
  have he (a : Fin n) :
      δ k w a * (presence w a - presence v a) ∈ Set.Icc (0:ℝ) (δ k w a) := by
    have h0 : 0 ≤ δ k w a := (drop_range hk _).1
    unfold presence
    split
    · split <;> simp [h0]
    · have ht : w.length ≤ (ranks w a).val := le_of_not_gt ‹_›
      have hz : δ k w a = 0 := by
        obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (show (ranks w a).val ≠ 0 by omega)
        rw [δ, hb, drop_off hk (by omega)]
      simp [hz]
  exact ⟨sum_nonneg (fun a _ ↦ (he a).1),
    (sum_le_sum (fun a _ ↦ (he a).2)).trans_eq (δ_sum hk hn w)⟩

theorem signed_le (hk : 0 < k) (w v : Word n) (i : Fin n) :
    signed k (w ++ [i]) (v ++ [i]) ≤ -mismatch k (w ++ [i]) (v ++ [i]) / (2*k) := by
  apply stationary_sum (X k (w ++ [i])) (X k (v ++ [i])) (δ k (w ++ [i]))
    (by positivity) (fun a ↦ root_bound _ _) (fun a ↦ root_bound _ _)
  · intro a
    by_cases he : a = i
    · exact Or.inl (by simp [he, X_last])
    have hj : (ranks (w ++ [i]) a).val ≠ 0 := by
      intro hh
      exact he ((ranks _).injective (Fin.ext (hh.trans (last_rank w i).symm)))
    obtain ⟨j, hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj
    unfold X δ
    rw [hj']
    rcases lt_or_ge j k with hh | hh
    · exact Or.inr (Or.inr (drop_value hk hh))
    exact Or.inr (Or.inl ⟨root_off hk (by omega), drop_off hk hh⟩)
  · let f (a : Fin n) := potential k (root k a.val)
    exact (Equiv.sum_comp (ranks (w ++ [i])) f).trans
      (Equiv.sum_comp (ranks (v ++ [i])) f).symm

theorem lengths (k : ℕ) (hw : w.length ≤ n) (hv : v.length ≤ n) :
    |(w.length:ℝ)-v.length| ≤
      2 * (∑ a, (coord k w a - coord k v a)^2) + 2 * mismatch k w v := by
  rw [← present_count hw, ← present_count hv, ← sum_sub_distrib, mismatch,
    mul_sum, mul_sum, ← sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  have hh : |presence w a - presence v a| = (presence w a - presence v a)^2 := by
    unfold presence
    split_ifs <;> norm_num
  rw [hh, coord, coord]
  linarith only [sq_nonneg (presence w a - presence v a + 2 * (X k v a ^ 2 - X k w a ^ 2))]

end LastIterate.Lower.Gaussian
