module

public import LastIterate.Lower.StepSum

/-!
# A telescoping bound for angular errors at the switch
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n : ℕ} {k v x : ℝ}

/-- The increments are comparable to the smaller of k and v²/k. -/
noncomputable def partialTurn (v k : ℝ) := k * v / (k + v)

theorem partialTurn_range (hv : 0 ≤ v) (hk : 0 < k) :
    partialTurn v k ∈ Set.Icc (0:ℝ) v := by
  unfold partialTurn
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [sq_nonneg v])⟩

theorem partialTurn_step (hv : 0 ≤ v) (hk : 0 < k) (hx : 0 ≤ x)
    (hu : x ≤ 2) (hh : x ≤ 2 * (v/k)^2) :
    k*x ≤ 12 * (partialTurn v (2*k) - partialTurn v k) := by
  have he : partialTurn v (2*k) - partialTurn v k = k*v^2 / ((2*k+v)*(k+v)) := by
    unfold partialTurn
    field_simp
    ring
  rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rcases le_total k v with hl | hl
  · have ha : (2*k+v)*(k+v) ≤ (3*v)*(2*v) :=
      mul_le_mul (by linarith only [hl]) (by linarith only [hl]) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hk.le hx),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ k*v^2 by positivity)]
  have ha : (2*k+v)*(k+v) ≤ (3*k)*(2*k) :=
    mul_le_mul (by linarith only [hl]) (by linarith only [hl]) (by positivity) (by positivity)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hk.le hx),
    mul_le_mul_of_nonneg_left hh hk.le]

theorem turn_sum (n : ℕ) (hv : 0 ≤ v) (f : Fin (count n) → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 2 ∧ f i ≤ 2 * (v/freqScale n i)^2) :
    ∑ i, freqScale n i * f i ≤ 12 * v := by
  have hh (i : Fin (count n)) (_ : i ∈ univ) :=
    partialTurn_step hv (freq_pos i) (hf i).1 (hf i).2.1 (hf i).2.2
  apply (sum_le_sum hh).trans
  rw [← mul_sum,telescope]
  have ha : 0 < octave n (count n) := by unfold octave; positivity
  have hb : 0 < octave n 0 := by unfold octave; positivity
  linarith only [(partialTurn_range hv ha).2,(partialTurn_range hv hb).1]

theorem Mature.sum_freq (h : Mature p n) : ∑ i, freqScale n i ≤ 2 * M n := by
  have he := telescope n (fun x ↦ x)
  simp only [two_mul, add_sub_cancel_right] at he
  have hm := h.M_pos
  have hu := Nat.log_mono_right (b := 2) h.M_pad.le
  have hh : octave n (count n) ≤ 2 * M n := by
    rw [octave,count,Nat.add_sub_of_le (Nat.le_succ_of_le hu),pow_succ']
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hm.ne')
  rw [he]
  exact (sub_le_self _ (by unfold octave; positivity)).trans hh

end LastIterate.Lower.Construction
