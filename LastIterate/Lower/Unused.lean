module

public import LastIterate.Lower.Records

/-!
# Unused labels

The unused labels give positive slack on both sides of the comparison. In this block
the two lists increase in rank, in contrast to the decreasing geometric records.
-/

@[expose] public section

namespace LastIterate.Lower.Unused

open Finset Real

noncomputable def slots (u : ℕ → ℝ) (t j : ℕ) : ℝ := if t ≤ j then u t else 0

theorem flat (u : ℕ → ℝ) {t j : ℕ} (h : t ≤ j) : slots u t j = slots u t t := by
  simp [slots, h]

theorem step_pos (u : ℕ → ℝ) {j : ℕ} (hj : 0 < j) (t : ℕ) :
    Record.step (slots u) t j = if t + 1 ≤ j then u t - u (t+1) else 0 := by
  unfold Record.step slots
  simp only [ite_eq_right hj.ne', show t ≤ j-1 ↔ t+1 ≤ j by omega]
  split <;> simp

theorem sorted {n : ℕ} [NeZero n] {u : ℕ → ℝ} {t s : ℕ}
    (hp : u (t+1) ≤ u t) (ha : 0 ≤ u (s+1)) :
    Record.Sorted n (slots u) t s := by
  apply MonotoneOn.monovaryOn
  · intro i hi j _ hij
    have hi0 : 0 < i.val :=
      Nat.pos_of_ne_zero fun h ↦ (mem_erase.mp hi).1 (Fin.ext (by simpa using h))
    have hj0 : 0 < j.val := by omega
    dsimp only
    rw [step_pos u hi0, step_pos u hj0]
    split_ifs <;> first | exact le_rfl | exact sub_nonneg.mpr hp | omega
  · intro i _ j _ hij
    dsimp only [slots]
    split_ifs <;> first | exact le_rfl | exact ha | omega

theorem product (n t s : ℕ) (u : ℕ → ℝ) :
    Record.product n (slots u) t s =
      ((n - max (t+1) (s+1) : ℕ) : ℝ) * ((u t - u (t+1)) * u (s+1)) := by
  unfold Record.product
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Record.step (slots u) t j * slots u (s+1) j)]
  have eq (j : ℕ) : Record.step (slots u) t j * slots u (s+1) j =
      if max (t+1) (s+1) ≤ j then (u t - u (t+1)) * u (s+1) else 0 := by
    by_cases h : j = 0
    · subst j
      simp [slots]
    simp only [step_pos u (Nat.pos_of_ne_zero h), slots, max_le_iff]
    split_ifs <;> simp <;> omega
  simp_rw [eq]
  rw [← sum_filter, show (range n).filter (max (t+1) (s+1) ≤ ·) =
      Ico (max (t+1) (s+1)) n by ext; simp [and_comm],
    sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- Exact cross term including an arbitrary number of dummy positions. -/
theorem product_pad {n t s : ℕ} (ht : t < n) (hs : s < n) (u : ℕ → ℝ) (p : ℕ) :
    Record.product n (slots u) t s + p * ((u t - u (t+1)) * u (s+1)) =
      (u t - u (t+1)) * (min ((n:ℝ)+p-(t+1:ℕ)) ((n:ℝ)+p-(s+1:ℕ)) * u (s+1)) := by
  rw [product, Nat.cast_sub (by omega), Nat.cast_max]
  rcases le_total t s with h | h
  · have he : ((t+1:ℕ) : ℝ) ≤ ((s+1:ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ h
    rw [max_eq_right he, min_eq_right (sub_le_sub_left he _)]
    ring
  · have he : ((s+1:ℕ) : ℝ) ≤ ((t+1:ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ h
    rw [max_eq_left he, min_eq_left (sub_le_sub_left he _)]
    ring

noncomputable def amp (k r : ℝ) := 1 + k * log r
noncomputable def diff (k r : ℝ) := amp k (r+1) - amp k r
noncomputable def gap (k r s : ℝ) :=
  2*k^2*(log s - log r) - diff k r * (min r s * amp k s - r * amp k r)

variable {r s k : ℝ}

theorem diff_bounds (hr : 1 ≤ r) (hk : 0 ≤ k) :
    k/2 ≤ r * diff k r ∧ r * diff k r ≤ k := by
  have hp : 0 < r := by linarith
  have hx : 0 < (r+1)/r := by positivity
  have h1 := one_sub_inv_le_log_of_pos hx
  have h2 := log_le_sub_one_of_pos hx
  rw [log_div (by positivity) hp.ne', inv_div, show 1 - r/(r+1) = 1/(r+1) by
    field_simp; ring] at h1
  rw [log_div (by positivity) hp.ne', show (r+1)/r - 1 = 1/r by field_simp; ring] at h2
  have h₁ := (div_le_iff₀ (by positivity : 0 < r + 1)).mp h1
  have h₂ := (le_div_iff₀ hp).mp h2
  have h₃ := sub_nonneg.mpr (log_le_log hp (by linarith : r ≤ r+1))
  have h₄ : 1/2 ≤ (log (r+1)-log r)*r := by nlinarith
  unfold diff amp
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₄ hk,
    mul_le_mul_of_nonneg_left h₂ hk]

theorem backward (hr : 1 ≤ r) (hk : 0 ≤ k) (hrs : r ≤ s) :
    k^2 * (log s - log r) ≤ gap k r s := by
  have h := (diff_bounds hr hk).2
  have hm := sub_nonneg.mpr (log_le_log (by linarith : 0 < r) hrs)
  unfold gap
  rw [min_eq_left hrs]
  unfold amp
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hk hm)]

theorem clipped_log (hs : 0 < s) (hsr : s ≤ r) :
    r * min 1 (log r - log s) ≤ 2 * (r-s) := by
  have hr := hs.trans_le hsr
  rcases le_total (2*s) r with h | h
  · linarith [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (log r-log s)) hr.le]
  have h1 := log_le_sub_one_of_pos (div_pos hr hs)
  rw [log_div hr.ne' hs.ne'] at h1
  have ht := (le_div_iff₀ hs).mp
    (show min 1 (log r-log s) + 1 ≤ r/s by linarith [min_le_right (1:ℝ) (log r-log s)])
  have h2 : 0 ≤ min 1 (log r-log s) :=
    le_min zero_le_one (sub_nonneg.mpr (log_le_log hs hsr))
  linarith only [ht, mul_le_mul_of_nonneg_right h h2]

theorem forward (hs : 1 ≤ s) (hsr : s ≤ r) (hk : 0 ≤ k) (hsmall : k ≤ 1/64)
    (hscale : k * log r ≤ 1/64) :
    k/8 * min 1 (log r - log s) ≤ gap k r s := by
  have hs' : 0 < s := by linarith
  have hr := hs.trans hsr
  have hd := (diff_bounds hr hk).1
  have hd0 : 0 ≤ diff k r :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ r * diff k r) (by linarith)
  have hl := log_le_log hs' hsr
  let u := min 1 (log r - log s)
  have hu : 0 ≤ u := le_min zero_le_one (by linarith)
  have hc : k * (log r - log s) ≤ u/64 := by
    unfold u
    rcases le_total (1:ℝ) (log r - log s) with h | h
    · rw [min_eq_left h]
      nlinarith [log_nonneg hs]
    · rw [min_eq_right h]
      nlinarith
  have ha : r - s ≤ r * amp k r - s * amp k s := by
    have h1 : 1 ≤ amp k s := le_add_of_nonneg_right (mul_nonneg hk (log_nonneg hs))
    have h2 : amp k s ≤ amp k r := add_le_add_right (mul_le_mul_of_nonneg_left hl hk) _
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hsr),
      mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ r)]
  have hb : r * u ≤ 2 * (r * amp k r - s * amp k s) :=
    (clipped_log hs' hsr).trans (by linarith)
  unfold gap
  rw [min_eq_right hsr]
  change k/8 * u ≤ _
  linarith only [mul_le_mul_of_nonneg_left hb hd0, mul_le_mul_of_nonneg_right hd hu,
    mul_le_mul_of_nonneg_left hc hk, mul_nonneg hk hu]

end LastIterate.Lower.Unused
