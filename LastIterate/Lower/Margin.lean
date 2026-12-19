module

public import LastIterate.Lower.Padded

/-!
# A uniform linear margin for independent sampling

We increase the common scale factor relative to the manuscript so that this
block covers exactly the allowance used in the full-pass reduction. A scalar
coordinate in the next module pays the resulting constant self-product cost.
-/

@[expose] public section

namespace LastIterate.Lower.Gaussian

open Real Finset Filter Construction

variable {n m d : ℕ} {i : Fin m} {w v : Word m}

structure LinearMargin (n : ℕ) (Y : Word m → State d) : Prop where
  initial : ‖Y []‖^2 ≤ 26112 * N n
  self : ∀ i w, Fresh n i w → -24576 ≤ selfProduct Y i w
  pair : ∀ i w v, Fresh n i w → Fresh n i v →
    directedProduct Y i w v ≤ -(margin n w v / (512 * L n))

structure Family (n m : ℕ) where
  dim : Index n → ℕ
  Z : ∀ j : Index n, Word (N n + m) → State (dim j)
  embed : ∀ j, Embedding (scale n j) (Z j)

theorem family_exists (n m : ℕ) : Nonempty (Family n m) := by
  choose D Z hZ using fun j : Index n ↦ exists_embedding (N n + m) (scale_pos j)
  exact ⟨⟨D, Z, hZ⟩⟩

namespace Family

variable (F : Family n m)

noncomputable def part (j : Index n) := block n (scale n j) (F.Z j)

noncomputable def total (w : Word m) :=
  √(128/L n) • bundle (fun j ↦ F.part j w)

variable (hn : 3 ≤ n) (hs : ∀ j : Index n, Scale (scale n j) (N n))

include hn hs

theorem initial : ‖F.total []‖^2 ≤ 26112 * N n := by
  have hl := zero_lt_one.trans_le (log_ge hn)
  have hh := sum_le_sum (s := univ) fun j _ ↦
    (F.embed j).block_norm (hs j) (scale_pos j) (scale_le (by omega) j)
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  rw [total, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
    bundle_norm, div_mul_eq_mul_div, div_le_iff₀ hl]
  unfold part
  linarith only [hh, mul_le_mul_of_nonneg_right (scale_count hn)
    (Nat.cast_nonneg (α := ℝ) (N n))]

theorem self (hw : Fresh n i w) : -24576 ≤ selfProduct F.total i w := by
  have hl := zero_lt_one.trans_le (log_ge hn)
  have hh := sum_le_sum (s := univ) fun j _ ↦
    (F.embed j).block_self (hs j) (scale_pos j) (scale_le (by omega) j) hw
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  unfold total
  rw [self_scale, self_bundle F.part, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ hl]
  unfold part
  linarith only [hh, scale_count hn]

theorem at_scale (hw : Fresh n i w) (hv : Fresh n i v) (j : Index n) :
    directedProduct (F.part j) i w v ≤ 0 ∧
    ((scale n j:ℝ) ≤ r n (w.length+1) → r n (w.length+1)+1 ≤ 2 * scale n j →
      directedProduct (F.part j) i w v ≤ -(margin n w v / 65536)) := by
  have hn' : 0 < n := by omega
  have hk := scale_pos j
  have hu := scale_le hn' j
  have hm : scale n j < N n + m := by have := i.isLt; omega
  have hh := (F.embed j).block_directed (hs j) hk hu hw hv
  have hq := change_sq hk hm (padded n (w ++ [i]))
  have hr := time_range hn' hw.2.2
  have hg := (hs j).gain_range hr hq
  constructor
  · exact hh.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (div_nonneg hg.1 (by norm_num))) (le_min zero_le_one (by positivity)))
  intro h1 h2
  have ha := (hs j).active_gain hr h1 h2 hq
  have hb := active_margin (by positivity) h1 (zero_lt_one.trans_le (r_ge hn' hv.2.2))
  apply hh.trans
  unfold margin
  linarith only [mul_le_mul ha hb (by positivity) hg.1]

theorem pair (hw : Fresh n i w) (hv : Fresh n i v) :
    directedProduct F.total i w v ≤ -(margin n w v / (512 * L n)) := by
  have hl := zero_lt_one.trans_le (log_ge hn)
  obtain ⟨j, h1, h2⟩ := active (by omega) hw.2.2
  have hh := (F.at_scale hn hs hw hv j).2 h1 h2
  have hu : ∑ a ∈ univ.erase j, directedProduct (F.part a) i w v ≤ 0 :=
    sum_nonpos (fun a _ ↦ (F.at_scale hn hs hw hv a).1)
  unfold total
  rw [directed_scale, directed_bundle F.part, Real.sq_sqrt (by positivity),
    ← add_sum_erase univ _ (mem_univ j), div_mul_eq_mul_div,
    show -(margin n w v / (512 * L n)) = -(margin n w v / 512) / L n by ring,
    div_le_div_iff_of_pos_right hl]
  linarith only [hh, hu]

theorem linearMargin : LinearMargin n F.total :=
  ⟨F.initial hn hs, fun _ _ hw ↦ F.self hn hs hw, fun _ _ _ hw hv ↦ F.pair hn hs hw hv⟩

end Family

/-- Unconditional for every large horizon and every finite alphabet. -/
theorem linear_margin_exists :
    ∀ᶠ n : ℕ in atTop, ∀ m, ∃ (d : ℕ) (Y : Word m → State d), LinearMargin n Y := by
  filter_upwards [eventually_ge_atTop 3, eventually_scales] with n hn hs
  intro m
  obtain ⟨F⟩ := family_exists n m
  exact ⟨_, F.total, F.linearMargin hn hs⟩

end LastIterate.Lower.Gaussian
