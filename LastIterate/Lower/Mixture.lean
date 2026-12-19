module

public import LastIterate.Lower.TailError

/-!
# Ideal kernel for a mixture of exponentials

The coefficient correction is estimated in the difference of two products.
Estimating each product separately would lose the small factor corresponding
to the time separation.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Finset Real

variable {n t s : ℕ} {p : Params}

noncomputable def idealTerm (x y a b : ℝ) := x * y * (-a / (a+b))

private theorem pair_term {x u v a b d H S W : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hd : 1 < d) (hW : 0 < W) (hw : W ≤ a)
    (hx : |x| ≤ H) (hu : |u| ≤ H) (hv : |v| ≤ H)
    (hdiff : |u - v| ≤ H * S) (hlog : |log b - log d| ≤ S)
    (ht : Q a^t ≤ S / W) :
    |x * u * Record.geometric (Q a) (Q b) t - x * v * Record.geometric (Q a) (Q d) t -
      (idealTerm x u a b - idealTerm x v a d)| ≤ 5 * H^2 * S / W := by
  have hH := (abs_nonneg _).trans hx
  have ha0 := zero_lt_one.trans ha
  have hp := (geometric_close ha hb t).trans ht
  have hq := (geometric_close ha hd t).trans ht
  rw [correction_eq ha hb] at hp
  rw [correction_eq ha hd] at hq
  have he := product_change hu ((correction_le ha hd).trans
    (one_div_le_one_div_of_le hW hw)) ((correction_lip ha hb hd).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hW hw)
      (by norm_num : (0:ℝ) ≤ 2)) hlog (abs_nonneg _) (by positivity))) hdiff
  have h1 := mul_le_mul (mul_le_mul hx hu (abs_nonneg _) hH) hp (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (mul_le_mul hx hv (abs_nonneg _) hH) hq (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul hx he (abs_nonneg _) hH
  rw [← abs_mul, ← abs_mul] at h1 h2
  rw [← abs_mul] at h3
  unfold idealTerm
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1, (abs_le.mp h2).2, (abs_le.mp h3).2],
    by linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h3).1]⟩

theorem change_log {f : ℕ → ℝ} {u : ℝ} (hn : 0 < n) (ht : t < n) (hs : s < n)
    (hu : 0 ≤ u) (hh : ∀ j < n, |f j - f (j+1)| ≤ u) :
    |f (s+1) - f (t+1)| ≤ u * (N n * spanLog n s t) := by
  have he {a b : ℕ} (hb : b < n) (hab : a ≤ b) :
      |f (a+1) - f (b+1)| ≤ u * (N n * spanLog n a b) := by
    have hv := interval_change hb (Nat.succ_le_succ hab) hh
    rw [Nat.cast_succ, Nat.cast_succ, add_sub_add_right_eq_sub] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (steps_log hn hb hab) hu)
  rcases le_total s t with h | h
  · exact he ht h
  rw [abs_sub_comm, spanLog_symm]
  exact he hs h

theorem separated (hn : 0 < n) (ht : t < n) (hs : s < n) (hne : t ≠ s) :
    1 ≤ (N n:ℝ) * spanLog n s t := by
  have he {a b : ℕ} (hb : b < n) (hab : a < b) :
      1 ≤ (N n:ℝ) * spanLog n a b :=
    le_trans (le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + a ≤ b by omega)))
      (steps_log hn hb hab.le)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [spanLog_symm]
    exact he hs h
  exact he ht h

/-- Coefficients and widths as functions of the query depth. -/
structure Mixture (ι : Type) where
  coef : ℕ → ι → ℝ
  width : ℕ → ι → ℝ

namespace Mixture

variable {ι : Type} [Fintype ι] (A : Mixture ι)

noncomputable def profile (t j : ℕ) := ∑ i, A.coef t i * Q (A.width t i) ^ j

noncomputable def ideal (t s : ℕ) :=
  ∑ i, ∑ j, idealTerm (A.coef t i) (A.coef s j) (A.width t i) (A.width s j)

structure Fits (n : ℕ) : Prop where
  size : (Fintype.card ι:ℝ) ≤ (stages n:ℝ)^2
  scale : ∀ t ≤ n, ∀ i, A.width t i ∈ Set.Icc (wmin n) (wmax n)
  bound : ∀ t ≤ n, ∀ i, |A.coef t i| ≤ (stages n:ℝ)^6
  increments : ∀ t < n, ∀ i, |A.coef t i - A.coef (t+1) i| ≤ (stages n:ℝ)^6 * step n
  variation : ∀ t < n, ∀ i, |log (A.width t i) - log (A.width (t+1) i)| ≤ step n

theorem frozen_eq (u v t : ℕ) :
    Record.frozen (A.profile u) (A.profile v) t =
      ∑ i, ∑ j, A.coef u i * A.coef v j *
        Record.geometric (Q (A.width u i)) (Q (A.width v j)) t := by
  unfold profile
  rw [Record.frozen_sum (fun i j ↦ A.coef u i * Q (A.width u i)^j)
    (fun i j ↦ A.coef v i * Q (A.width v i)^j)]
  simp only [Record.frozen_single]

variable {A}

theorem Fits.approx (h : Mature p n) (ha : A.Fits n) (ht : t < n)
    (hc : cutoff n ≤ t) (hs : s < n) (hne : t ≠ s) :
    |Record.frozen (A.profile (t+1)) (A.profile (s+1)) t -
      Record.frozen (A.profile (t+1)) (A.profile (t+1)) t -
      (A.ideal (t+1) (s+1) - A.ideal (t+1) (t+1))| ≤
      (Fintype.card ι:ℝ) * (Fintype.card ι *
        (5 * ((stages n:ℝ)^6)^2 * (step n * (N n * spanLog n s t)) / wmin n)) := by
  have hm := h.many
  have hw : 1 < wmin n := one_lt_pow₀ (by linarith only [h.big]) (by omega)
  have hh := step_nonneg n
  simp only [frozen_eq, ideal, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun i _ ↦ ?_
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ ↦ ?_
  have he := ha.scale _ ht i
  have hu := change_log (f := fun u ↦ A.coef u j) h.pos ht hs
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 6) hh) (fun l hl ↦ ha.increments l hl j)
  rw [mul_assoc] at hu
  refine pair_term (hw.trans_le he.1) (hw.trans_le (ha.scale _ hs j).1)
    (hw.trans_le (ha.scale _ ht j).1) (zero_lt_one.trans hw) he.1
    (ha.bound _ ht i) (ha.bound _ hs j) (ha.bound _ ht j) hu
    (change_log (f := fun u ↦ log (A.width u j)) h.pos ht hs hh
      (fun l hl ↦ ha.variation l hl j)) ?_
  apply (pow_le_pow_left₀ (q_bounds (hw.le.trans he.1)).1
    (Q_mono (zero_lt_one.trans_le (hw.le.trans he.1)) he.2) t).trans
  exact (h.geometric_tail hc).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hh (separated h.pos ht hs hne)) (zero_le_one.trans hw.le))

theorem Fits.estimate (h : Mature p n) (ha : A.Fits n) (ht : t < n)
    (hc : cutoff n ≤ t) (hs : s < n) (hne : t ≠ s) :
    |Record.frozen (A.profile (t+1)) (A.profile (s+1)) t -
      Record.frozen (A.profile (t+1)) (A.profile (t+1)) t -
      (A.ideal (t+1) (s+1) - A.ideal (t+1) (t+1))| ≤
      3 * floorCoeff n * motion n * spanLog n s t := by
  have hm := h.many
  have hw := zero_lt_one.trans_le (wmin_ge hm)
  have hd := step_nonneg n
  have he := spanLog_nonneg n s t
  apply (ha.approx h ht hc hs hne).trans
  rw [← mul_assoc (Fintype.card ι:ℝ)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul ha.size ha.size
    (by positivity) (by positivity)) (by positivity)).trans
  have hh : (stages n:ℝ)^16 * (stages n:ℝ)^(2300*stages n) ≤ wmin n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ h.one_le (by omega : 16 + 2300 * stages n ≤ 2400 * stages n)
  have hm0 : 0 < stages n := by omega
  have h1 : (stages n:ℝ)^16 / wmin n ≤ floorCoeff n := by
    rw [floorCoeff, ← one_div, div_le_div_iff₀ hw (by positivity), one_mul]
    exact hh
  have h2 := h1.trans (le_mul_of_one_le_right (by unfold floorCoeff; positivity)
    (one_le_pow₀ (n := 5) h.one_le))
  unfold motion
  have h3 : 0 ≤ floorCoeff n := by unfold floorCoeff; positivity
  have hv := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ step n * (N n * spanLog n s t) by positivity)
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv, show 0 ≤ floorCoeff n * (stages n:ℝ)^5 *
    (step n * (N n * spanLog n s t)) by positivity]

end Mixture

end LastIterate.Lower.Construction
