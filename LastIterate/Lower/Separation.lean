module

public import LastIterate.Lower.Ideal

/-!
# Correlations of the compressed geometric path

For a fixed later vertex all earlier vertices have proportional tails on
its support. The proportionality is exact even at the last coordinate,
where the remaining geometric series is compressed.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n i j k : ℕ} {x y z : ℝ}

noncomputable def pairing {ι : Type} [Fintype ι] (a b : ι → ℝ) :=
  ∑ l, a l * b l

theorem vertex_scale (hi : i ≤ k) (hk : k < j) :
    pairing (vertex n i) (vertex n j) =
      ((4:ℝ)/5)^(k-i) * pairing (vertex n k) (vertex n j) := by
  unfold pairing
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  by_cases hl : l.val < j
  · simp [vertex, hl]
  have hv : vertex n i l = ((4:ℝ)/5)^(k-i) * vertex n k l := by
    simp only [vertex, ite_eq_right (by omega : ¬l.val < i),
      ite_eq_right (by omega : ¬l.val = i), ite_eq_right (by omega : ¬l.val < k),
      ite_eq_right (by omega : ¬l.val = k)]
    rw [show l.val - i - 1 = k-i+(l.val-k-1) by omega, pow_add]
    ring
  rw [hv, mul_assoc]

theorem vertex_adjacent (hj : j+2 < dim n) :
    pairing (vertex n j) (vertex n (j+1)) ≤ -1/30 := by
  let a : Fin (dim n) := ⟨j+1, by omega⟩
  have ha : vertex n (j+1) a = 1 := by simp [vertex,a]
  have hb : vertex n j a = -1/10 := by norm_num [vertex,a, hj.ne]
  let f (l : ℕ) : ℝ := if l < j+2 then 0 else (1/45)*((16:ℝ)/25)^(l-j-2)
  have he (l : Fin (dim n)) (hl : l ∈ univ.erase a) :
      vertex n j l * vertex n (j+1) l ≤ f l.val := by
    have hn : l.val ≠ j+1 := fun h ↦ (mem_erase.mp hl).1 (Fin.ext h)
    rcases lt_or_ge l.val (j+1) with h | h
    · simp [vertex, h, f, show l.val < j+2 by omega]
    simp only [vertex, f, ite_eq_right (by omega : ¬l.val < j),
      ite_eq_right (by omega : ¬l.val = j), ite_eq_right (by omega : ¬l.val < j+1),
      ite_eq_right hn, ite_eq_right (by omega : ¬l.val < j+2)]
    rw [show l.val-j-1 = l.val-j-2+1 by omega,
      show l.val-(j+1)-1 = l.val-j-2 by omega, pow_succ,
      show (16:ℝ)/25 = (4/5)^2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    split <;> linarith only [sq_nonneg (((4:ℝ)/5)^(l.val-j-2))]
  have hu := (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg (erase_subset a univ)
    (fun l _ _ ↦ by unfold f; split <;> positivity))
  rw [Fin.sum_univ_eq_sum_range f] at hu
  have hv := sum_le_sum_of_subset_of_nonneg (f := f)
    (range_mono (show dim n ≤ (j+2) + dim n by omega))
    (by intro k _ _; unfold f; split <;> positivity)
  rw [sum_range_add, sum_eq_zero (fun k hk ↦ ite_eq_left (mem_range.mp hk)), zero_add] at hv
  have hx (k : ℕ) : f (j+2+k) = 1/45 * ((16:ℝ)/25)^k := by
    unfold f
    rw [ite_eq_right (by omega : ¬j+2+k < j+2), show j+2+k-j-2 = k by omega]
  simp only [hx, ← mul_sum] at hv
  unfold pairing
  rw [← add_sum_erase _ _ (mem_univ a), ha, hb]
  linarith only [hu, hv, geom_sum_mul ((16:ℝ)/25) (dim n),
    show 0 ≤ ((16:ℝ)/25)^(dim n) by positivity]
theorem vertex_separate (hij : i < j) (hj : j+1 < dim n) :
    pairing (vertex n i) (vertex n j) ≤ -((4:ℝ)/5)^(j-i-1)/30 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [vertex_scale (Nat.le_of_lt_succ hij) (Nat.lt_succ_self j),
    show j.succ-i-1 = j-i by omega]
  linarith only [mul_le_mul_of_nonneg_left (vertex_adjacent hj)
    (by positivity : 0 ≤ ((4:ℝ)/5)^(j-i))]

theorem vertex_order (hi : i ≤ k) (hk : k < j) (hj : j+1 < dim n) :
    pairing (vertex n k) (vertex n j) ≤ pairing (vertex n i) (vertex n j) := by
  have he : pairing (vertex n k) (vertex n j) ≤ 0 := (vertex_separate hk hj).trans (by
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity))
  rw [vertex_scale hi hk]
  exact le_mul_of_le_one_left he (pow_le_one₀ (by norm_num) (by norm_num))

theorem pairing_path_left (n : ℕ) (v : Fin (dim n) → ℝ) (x : ℝ) :
    pairing (path n x) v = Ramps.mix (x - ⌊x⌋₊)
      (pairing (vertex n ⌊x⌋₊) v) (pairing (vertex n (⌊x⌋₊+1)) v) := by
  simp only [pairing, path, Ramps.mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

theorem pairing_path_right (n : ℕ) (v : Fin (dim n) → ℝ) (x : ℝ) :
    pairing v (path n x) = Ramps.mix (x - ⌊x⌋₊)
      (pairing v (vertex n ⌊x⌋₊)) (pairing v (vertex n (⌊x⌋₊+1))) := by
  have hc (w : Fin (dim n) → ℝ) : pairing v w = pairing w v :=
    sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hc, pairing_path_left, hc (vertex n _), hc (vertex n _)]

theorem mix_order {u a b c d : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ d) :
    Ramps.mix u a b ≤ Ramps.mix u c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hb hu.1)

theorem mix_upper {u a b c : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ c) :
    Ramps.mix u a b ≤ c :=
  (mix_order hu ha hb).trans (by unfold Ramps.mix; exact le_of_eq (by ring))

theorem fractional (hx : 0 ≤ x) : x - ⌊x⌋₊ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hx), by linarith only [Nat.lt_floor_add_one x]⟩

theorem path_indices (hx : 0 ≤ x) (hy : y ≤ L n + 1) (hxy : x+2 ≤ y) :
    ⌊x⌋₊+1 < ⌊y⌋₊ ∧ ⌊y⌋₊+2 < dim n := by
  have h0 : 0 ≤ y := by linarith only [hx, hxy]
  have h1 : ((⌊x⌋₊:ℝ)+2) ≤ y := by linarith only [Nat.floor_le hx, hxy]
  have h2 : (⌊y⌋₊:ℝ) ≤ ⌈L n⌉₊ + (1:ℝ) := by
    linarith only [Nat.floor_le h0, hy, Nat.le_ceil (L n)]
  have h3 : ⌊y⌋₊ ≤ ⌈L n⌉₊ + 1 := by exact_mod_cast h2
  exact ⟨Nat.le_floor (by push_cast; linarith only [h1]), by unfold dim; omega⟩
theorem path_separate (hx : 0 ≤ x) (hy : y ≤ L n + 1) (hxy : x+2 ≤ y) :
    pairing (path n x) (path n y) ≤ -exp (-(y-x)/4) / 40 := by
  have hy0 : 0 ≤ y := by linarith only [hx,hxy]
  obtain ⟨hl,hd⟩ := path_indices hx hy hxy
  have he (i j : ℕ) (hi : ⌊x⌋₊ ≤ i) (hi' : i ≤ ⌊x⌋₊+1)
      (hj : ⌊y⌋₊ ≤ j) (hj' : j ≤ ⌊y⌋₊+1) :
      pairing (vertex n i) (vertex n j) ≤ -exp (-(y-x)/4)/40 := by
    have hij : i < j := by omega
    have h1 : ((j-i-1:ℕ):ℝ) ≤ y-x+1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have ha : (⌊x⌋₊:ℝ) ≤ i := by exact_mod_cast hi
      have hb : (j:ℝ) ≤ (⌊y⌋₊:ℝ)+1 := by exact_mod_cast hj'
      linarith only [ha,hb,Nat.floor_le hy0,Nat.lt_floor_add_one x]
    have hlog : -(1:ℝ)/4 ≤ log (4/5) :=
      le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/5))
    have hu : 4/5 * exp (-(y-x)/4) ≤ ((4:ℝ)/5)^(j-i-1) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_pow]
      have h3 : ((j-i-1:ℕ):ℝ) - 1 ≤ y-x := by linarith only [h1]
      rcases eq_or_ne (j-i-1) 0 with hz | hz
      · rw [hz, Nat.cast_zero]
        linarith only [Real.log_nonpos (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num), hxy]
      have h4 : (1:ℝ) ≤ ((j-i-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ j-i-1)
      linarith only [h3, mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr h4)]
    linarith only [vertex_separate hij (by omega : j+1 < dim n), hu, Real.exp_pos (-(y-x)/4)]
  rw [pairing_path_left, pairing_path_right, pairing_path_right]
  exact mix_upper (fractional hx)
    (mix_upper (fractional hy0) (he _ _ le_rfl (by omega) le_rfl (by omega))
      (he _ _ le_rfl (by omega) (by omega) le_rfl))
    (mix_upper (fractional hy0) (he _ _ (by omega) le_rfl le_rfl (by omega))
      (he _ _ (by omega) le_rfl (by omega) le_rfl))

theorem path_order (hx : 0 ≤ x) (hxz : x ≤ z) (hy : y ≤ L n + 1) (hzy : z+2 ≤ y) :
    pairing (path n z) (path n y) ≤ pairing (path n x) (path n y) := by
  have hz := hx.trans hxz
  obtain ⟨hl, hd⟩ := path_indices hz hy hzy
  have hf := Nat.floor_mono hxz
  have he (j : ℕ) (hj : ⌊y⌋₊ ≤ j) (hj' : j ≤ ⌊y⌋₊ + 1) :
      pairing (path n z) (vertex n j) ≤ pairing (path n x) (vertex n j) := by
    rw [pairing_path_left, pairing_path_left]
    have hm {i k : ℕ} (hi : i ≤ k) (hk : k ≤ ⌊z⌋₊+1) :
        pairing (vertex n k) (vertex n j) ≤ pairing (vertex n i) (vertex n j) :=
      vertex_order hi (by omega) (by omega)
    rcases hf.eq_or_lt with hh | hh
    · rw [hh]
      unfold Ramps.mix
      linarith only [mul_le_mul_of_nonneg_right (hm (Nat.le_succ _) le_rfl)
        (sub_nonneg.mpr hxz)]
    · apply le_trans (b := pairing (vertex n ⌊z⌋₊) (vertex n j))
      · exact mix_upper (fractional hz) le_rfl (hm (Nat.le_succ _) le_rfl)
      have hv := mix_order (fractional hx) (hm hf (Nat.le_succ _))
        (hm (Nat.succ_le_of_lt hh) (Nat.le_succ _))
      apply le_trans _ hv
      unfold Ramps.mix
      exact le_of_eq (by ring)
  rw [pairing_path_right, pairing_path_right]
  exact mix_order (fractional (by linarith only [hz,hzy]))
    (he _ le_rfl (by omega)) (he _ (by omega) le_rfl)

end LastIterate.Lower.Construction
