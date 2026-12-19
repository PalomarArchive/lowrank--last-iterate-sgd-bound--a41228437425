module

public import LastIterate.Lower.BumpPenalty

/-!
# A telescoping estimate for weighted dyadic sums
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {p : Params} {a b c x z : ℝ}

noncomputable def octave (n j : ℕ) : ℝ := 2^(Nat.log 2 (pad n) + j)

theorem telescope (n : ℕ) (f : ℝ → ℝ) :
    ∑ i, (f (2*freqScale n i) - f (freqScale n i)) =
      f (octave n (count n)) - f (octave n 0) := by
  have he (j : ℕ) : octave n (j+1) = 2 * octave n j := by
    rw [octave,← Nat.add_assoc,pow_succ',octave]
  rw [← sum_range_sub (fun j ↦ f (octave n j)) (count n),
    ← Fin.sum_univ_eq_sum_range (fun j ↦ f (octave n (j+1)) - f (octave n j))]
  exact sum_congr rfl (fun i _ ↦ by rw [he]; rfl)

theorem mass_append (hn : 3 ≤ n) (a b c : ℝ) :
    weightMass n a b + weightMass n b c = weightMass n a c :=
  intervalIntegral.integral_add_adjacent_intervals ((weight_cont hn).intervalIntegrable _ _)
    ((weight_cont hn).intervalIntegrable _ _)

theorem mass_pos (hn : 3 ≤ n) (hab : a ≤ b) : 0 ≤ weightMass n a b :=
  intervalIntegral.integral_nonneg_of_forall hab (fun x ↦ (weight_bounds hn x).1.le)

noncomputable def capMass (n : ℕ) (a b x : ℝ) :=
  weightMass n a (max a (min x b))

theorem capMass_bounds (hn : 3 ≤ n) (hab : a ≤ b) (x : ℝ) :
    capMass n a b x ∈ Set.Icc (0:ℝ) (weightMass n a b) := by
  refine ⟨mass_pos hn (le_max_left _ _),?_⟩
  unfold capMass
  linarith only [mass_append hn a (max a (min x b)) b,
    mass_pos hn (max_le hab (min_le_right x b))]

theorem capMass_mono (hn : 3 ≤ n) (a b : ℝ) : Monotone (capMass n a b) := by
  intro x y hxy
  have he := max_le_max_left a (min_le_min_right b hxy)
  unfold capMass
  linarith only [mass_pos hn he, mass_append hn a (max a (min x b)) (max a (min y b))]

theorem capMass_octave (hn : 3 ≤ n) (ha : a+1 ≤ x) (hb : x ≤ b) :
    weight n x ≤ 4 * (capMass n a b x - capMass n a b (x-log 2)) := by
  have hl : 1/2 ≤ log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have he : x-log 2 ≤ x := by linarith only [hl]
  rw [capMass,capMass,min_eq_left hb,min_eq_left (he.trans hb),
    max_eq_right (by linarith only [ha] : a ≤ x),
    max_eq_right (by linarith only [ha,hu] : a ≤ x-log 2)]
  have hh := (mass_bounds hn he).1
  rw [sub_sub_cancel] at hh
  linarith only [hh,mass_append hn a (x-log 2) x,
    mul_le_mul_of_nonneg_left hl (weight_bounds hn (x-log 2)).1.le,
    weight_close hn (by linarith only [hu] : x ≤ x-log 2+4)]

noncomputable def logScale (n : ℕ) (i : Fin (count n)) := log (M n / freqScale n i)

theorem Mature.sum_band (h : Mature p n) (hab : a ≤ b) (hc : 0 ≤ c)
    (f : Fin (count n) → ℝ) (hf : ∀ i, 0 < f i → a+1 ≤ logScale n i ∧ logScale n i ≤ b ∧
      f i ≤ c * scaleWeight n i) :
    ∑ i, f i ≤ 4*c * weightMass n a b := by
  let g (k : ℝ) := -capMass n a b (log (M n / k))
  have hm := zero_lt_one.trans h.M_large
  have hh (i : Fin (count n)) (_ : i ∈ univ) :
      f i ≤ 4*c * (g (2*freqScale n i) - g (freqScale n i)) := by
    have hk := freq_pos i
    have hd : g (2*freqScale n i) - g (freqScale n i) =
        capMass n a b (logScale n i) - capMass n a b (logScale n i-log 2) := by
      unfold g logScale
      rw [neg_sub_neg,show (M n:ℝ) / (2*freqScale n i) = M n / freqScale n i / 2 by ring,
        Real.log_div (by positivity : (M n:ℝ)/freqScale n i ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    rw [hd]
    rcases le_or_gt (f i) 0 with he | he
    · exact he.trans (mul_nonneg (by positivity) (sub_nonneg.mpr (capMass_mono h.horizon a b
        (sub_le_self _ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))))))
    obtain ⟨ha,hb,hi⟩ := hf i he
    exact hi.trans ((mul_le_mul_of_nonneg_left (capMass_octave h.horizon ha hb) hc).trans
      (le_of_eq (by ring)))
  apply (sum_le_sum hh).trans
  rw [← mul_sum,telescope]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold g
  linarith only [(capMass_bounds h.horizon hab (log (M n / octave n (count n)))).1,
    (capMass_bounds h.horizon hab (log (M n / octave n 0))).2]

end LastIterate.Lower.Construction
