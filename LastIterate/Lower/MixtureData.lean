module

public import LastIterate.Lower.Mixture

/-!
# Mixture bounds for the four types of records

Here the source and target arguments of each mixture are query depths, so
the first query has index one and the last has index n.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n t : ℕ} {p : Params}

noncomputable def principal (p : Params) (n : ℕ) : Mixture (Fin (5*stages n+1)) where
  coef t i := mainWeight p n t i
  width _ i := wmin n * 4^i.val

noncomputable def single (n : ℕ) (a x : ℕ → ℝ) : Mixture Unit where
  coef t _ := a t
  width t _ := wmin n * exp (x t / B n)

noncomputable def widening (p : Params) (n : ℕ) :=
  single n (fun _ ↦ √(p.γ * B n^3 / L n)) (ξ n)

noncomputable def drifting (p : Params) (n : ℕ) :=
  single n (fun t ↦ √p.σ * √(p.η * B n^3) * lam n t) (fun t ↦ drift n (y n t))

noncomputable def rotating (p : Params) (n : ℕ) (i : Fin (count n)) : Mixture (Fin 4) where
  coef t := weight4 p n t i
  width _ j := wmin n * 4^j.val

theorem main_eq_profile : main p n = (principal p n).profile := rfl

theorem slow_eq_profile : slowRecord p n = (widening p n).profile := by
  funext t j
  simp [slowRecord, widening, single, Mixture.profile]

theorem late_eq_profile : lateRecord p n = (drifting p n).profile := by
  funext t j
  simp [lateRecord, drifting, single, Mixture.profile]

theorem wave_eq_profile (i : Fin (count n)) :
    waveRecord p n i = (rotating p n i).profile := rfl

theorem Mature.principal_fits (h : Mature p n) (hp : Allowed p) :
    (principal p n).Fits n := by
  have h5 : 10000 * (stages n:ℝ)^5 ≤ (stages n:ℝ)^6 := by
    rw [pow_succ _ 5, mul_comm _ (stages n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) (by positivity)
  have hu := pow_le_pow_right₀ h.one_le (by decide : 2 ≤ 5)
  constructor
  · rw [Fintype.card_fin]
    push_cast
    linarith only [h.big, mul_le_mul_of_nonneg_right h.big
      (Nat.cast_nonneg (α := ℝ) (stages n))]
  · intro _ _ i
    exact ⟨le_mul_of_one_le_right (zero_le_one.trans (wmin_ge h.many))
      (one_le_pow₀ (by norm_num)), fixed_width h.many (Nat.lt_succ_iff.mp i.isLt)⟩
  · intro t _ i
    have hv := amp_nonneg hp.toValid h.many i.val
    change |amp p n i.val * hat i.val (z n t)| ≤ _
    rw [hat, abs_of_nonneg (mul_nonneg hv (le_max_right _ _))]
    apply (mul_le_of_le_one_right hv (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one)).trans
    linarith only [h.amp_le hp (Nat.lt_succ_iff.mp i.isLt), h5, hu,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (stages n)) 5]
  · intro t ht i
    change |amp p n i.val * hat i.val (z n t) - amp p n i.val * hat i.val (z n (t+1))| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (amp_nonneg hp.toValid h.many _)]
    apply (mul_le_mul (h.amp_le hp (Nat.lt_succ_iff.mp i.isLt))
      ((hat_lip _ _ _).trans (h.z_step ht)) (abs_nonneg _) (by positivity)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (step_nonneg _)
    linarith only [h5, pow_le_pow_right₀ h.one_le (by decide : 3 ≤ 5),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (stages n)) 5]
  · intro t ht i
    simp only [principal, sub_self, abs_zero]
    exact step_nonneg _

theorem Mature.single_fits (h : Mature p n) {a x : ℕ → ℝ}
    (ha : ∀ t, |a t| ≤ (stages n:ℝ)^2)
    (hx : ∀ t ≤ n, x t ∈ Set.Icc (0:ℝ) (L n))
    (hd : ∀ t < n, |a t - a (t+1)| ≤ (stages n:ℝ)^2 * step n)
    (he : ∀ t < n, |x t - x (t+1)| ≤ step n) :
    (single n a x).Fits n := by
  have hh := pow_le_pow_right₀ h.one_le (by decide : 2 ≤ 6)
  have hw := zero_lt_one.trans_le (wmin_ge h.many)
  have hb := B_pos h.many
  constructor
  · simpa using one_le_pow₀ (n := 2) h.one_le
  · intro t ht _
    have hh' := hx t ht
    have hu := moving_width h.pos h.many h.wide (div_le_div_of_nonneg_right hh'.2 hb.le)
    exact ⟨le_mul_of_one_le_right hw.le (one_le_exp (div_nonneg hh'.1 hb.le)),
      (le_mul_of_one_le_left (mul_nonneg hw.le (exp_pos _).le)
        (by norm_num : (1:ℝ) ≤ 2)).trans hu⟩
  · exact fun t _ _ ↦ (ha t).trans hh
  · exact fun t ht _ ↦ (hd t ht).trans (mul_le_mul_of_nonneg_right hh (step_nonneg _))
  · intro t ht i
    simp only [single, Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp,
      add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hb]
    exact (div_le_self (abs_nonneg _) h.width_ge).trans (he t ht)

theorem Mature.widening_fits (h : Mature p n) (hp : Allowed p) :
    (widening p n).Fits n := by
  apply h.single_fits
  · intro t
    simpa only [abs_of_nonneg (sqrt_nonneg _)] using h.slow_sqrt hp
  · exact fun _ ht ↦ ⟨le_max_right _ _, truncated_log_le h.horizon ht (M₀_le _)⟩
  · intro t ht
    rw [sub_self, abs_zero]
    exact mul_nonneg (sq_nonneg _) (step_nonneg _)
  · exact fun _ ht ↦ truncated_log_step ht _

theorem Mature.drifting_fits (h : Mature p n) (hp : Allowed p) :
    (drifting p n).Fits n := by
  apply h.single_fits
  · intro t
    have hl : lam n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
    have hv := hl.1
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hl.2).trans (h.late_sqrt hp)
  · exact fun _ ht ↦ ⟨drift_nonneg h.horizon _, drift_le h.horizon ht⟩
  · intro t ht
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √p.σ * √(p.η * B n^3))]
    exact mul_le_mul (h.late_sqrt hp) (h.lam_step ht) (abs_nonneg _) (by positivity)
  · exact fun _ ht ↦ (drift_lip h.horizon _ _).trans (truncated_log_step ht _)

theorem Mature.rotating_fits (h : Mature p n) (hp : Allowed p) (i : Fin (count n)) :
    (rotating p n i).Fits n := by
  have hm := h.many
  have hu : 352 ≤ (stages n:ℝ)^6 := by
    linarith only [h.big, pow_le_pow_right₀ h.one_le (by decide : 1 ≤ 6)]
  constructor
  · rw [Fintype.card_fin, Nat.cast_ofNat]
    exact_mod_cast Nat.pow_le_pow_left hm 2
  · intro _ _ l
    have hl := l.isLt
    exact ⟨le_mul_of_one_le_right (zero_le_one.trans (wmin_ge hm))
      (one_le_pow₀ (by norm_num)), fixed_width hm (by omega)⟩
  · intro t ht l
    have hh := coeff_nonneg hp.toValid h.pos hm ht i
    change |weight4 p n t i l| ≤ _
    rw [abs_of_nonneg (hh _)]
    have hv : weight4 p n t i l ≤ waveRecord p n i t 0 := by
      simp only [waveRecord, pow_zero, mul_one]
      exact single_le_sum (fun j _ ↦ hh j) (mem_univ l)
    apply hv.trans
    apply le_trans _ (show (128:ℝ) ≤ (stages n:ℝ)^6 by linarith only [hu])
    exact le_of_sq_le_sq (by linarith only [h.wave_zero_le hp t i]) (by norm_num)
  · exact fun _ ht l ↦ (h.weight4_step hp ht i l).trans
      (mul_le_mul_of_nonneg_right hu (step_nonneg _))
  · intro t ht l
    simp only [rotating, sub_self, abs_zero]
    exact step_nonneg _

end LastIterate.Lower.Construction
