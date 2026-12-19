module

public import LastIterate.Lower.Clock

/-!
# Upper bounds for the height in the comparison with zero

Before the large decrements the main ramp has not yet begun. Later a bound
on each amplitude, summed over the ramps, suffices.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t : ℕ}

theorem z_le (n t : ℕ) : z n t ≤ ((5 * stages n:ℕ):ℝ) := by
  unfold z
  apply (sum_le_sum (fun i _ ↦ (clip_range _).2)).trans
  rw [sum_const, card_range, nsmul_eq_mul, mul_one]

theorem Mature.z_zero (h : Mature p n) (he : ξ n t ≤ B n) : z n t = 0 := by
  have hb := B_pos h.many
  have hm' : 2 ≤ (stages n:ℝ) := by exact_mod_cast h.many
  apply sum_eq_zero
  intro j _
  unfold clip
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg _ hb.le), min_eq_right zero_le_one]
  linarith only [he, mul_le_mul_of_nonneg_right hm' hb.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hb.le]

theorem Mature.amp_max (h : Mature p n) (hp : Allowed p) {i : ℕ}
    (hi : i ≤ 5 * stages n + 1) : amp p n i ≤ 7 * stages n * B n := by
  have hm' := h.one_le
  have ha : ((min i (4 * stages n) : ℕ):ℝ) ≤ 4 * stages n := by
    exact_mod_cast min_le_right i (4*stages n)
  have hc : ((i-4*stages n:ℕ):ℝ) ≤ 2 * stages n := by
    have := h.many
    exact_mod_cast (show i-4*stages n ≤ 2*stages n by omega)
  have hd := B_pos h.many
  have h1 : slow p n ≤ B n := by linarith only [h.first, h.width_ge]
  have h2 : fast p n ≤ B n := mul_le_of_le_one_left hd.le hp.fast_le
  unfold amp
  linarith only [h.stretch, mul_le_mul ha h1 h.slow0 (by positivity),
    mul_le_mul hc h2 h.fast0 (by positivity)]

theorem Mature.value_upper (h : Mature p n) (hp : Allowed p) {i : ℕ}
    (hi : i ≤ 5 * stages n + 1) :
    Ramps.value (amp p n) i ≤ i * (7 * stages n * B n)^2 := by
  induction i with
  | zero => simp [Ramps.value]
  | succ i ih =>
    obtain ⟨h0, h1⟩ := h.admissible i
    have hu := (Ramps.gain_le h0 h1).trans
      (pow_le_pow_left₀ (h.admissible.nonneg _) (h.amp_max hp (by omega : i ≤ 5 * stages n + 1)) 2)
    rw [Ramps.value_succ, Nat.cast_succ]
    linarith only [ih (by omega), hu]

theorem Mature.ψ_upper (h : Mature p n) (hp : Allowed p) (t : ℕ) :
    ψ p n t ≤ (stages n:ℝ)^4 := by
  let i := ⌊z n t⌋₊
  let x := z n t - (i:ℝ)
  have hi : i ≤ 5 * stages n := by
    exact_mod_cast (Nat.floor_le (z_nonneg n t)).trans (z_le n t)
  have hx : 0 ≤ x := sub_nonneg.mpr (Nat.floor_le (z_nonneg n t))
  have hx' : x ≤ 1 := by unfold x i; linarith only [Nat.lt_floor_add_one (z n t)]
  have ha := h.amp_max hp (Nat.succ_le_succ hi)
  have hd : Ramps.inc (amp p n) i ≤ 7 * stages n * B n :=
    (sub_le_self _ (h.admissible.nonneg i)).trans ha
  have hb := pow_le_pow_left₀ (h.admissible i).1 hd 2
  have hc := mul_le_of_le_one_right
    (mul_nonneg (sq_nonneg (Ramps.inc (amp p n) i)) hx) (sub_le_self 1 hx)
  have he := hc.trans ((mul_le_of_le_one_right (sq_nonneg _) hx').trans hb)
  have hu := (h.admissible.value_mono (Nat.succ_le_succ hi)).trans
    (h.value_upper hp (le_refl (5 * stages n + 1)))
  push_cast at hu
  have hm := mul_le_mul_of_nonneg_right h.ratio (by positivity : 0 ≤ (stages n:ℝ)^3)
  have hv := mul_le_mul_of_nonneg_right h.one_le
    (sq_nonneg (7 * (stages n:ℝ) * B n))
  change Ramps.height (amp p n) i x ≤ _
  unfold Ramps.height Ramps.mix
  linarith only [he, hu, hm, hv, mul_le_mul_of_nonneg_left
    (h.admissible.value_mono (Nat.le_succ i)) (sub_nonneg.mpr hx'),
    show 0 ≤ (stages n:ℝ)^4 by positivity]

theorem Mature.log_bonus (h : Mature p n) (ht : t ≤ n) :
    2 * (data p n).k ^ 2 * log ((data p n).left n t) ≤ 1/4 := by
  have hl := log_ge h.horizon
  have hl' := zero_lt_one.trans_le hl
  have hr := r_ge h.pos ht
  have hu : log (r n t) ≤ L n := Real.log_le_log (zero_lt_one.trans_le hr)
    (sub_le_self _ (Nat.cast_nonneg t))
  have he : (data p n).left n t = r n t := by simp [Blocks.left, data, r, N]
  rw [he]
  change 2 * (1 / 64 / L n)^2 * log (r n t) ≤ _
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * (1 / 64 / L n)^2)).trans
  field_simp
  linarith only [hl]

theorem Mature.early_upper (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K) :
    earlyHeight p n t ≤ ψ p n t + B n ^ 2 / 4 / L n * ξ n t + 1 := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hN : 0 < N n := h.pos.trans_le (Nat.le_add_right _ _)
  apply add_le_add (add_le_add_right _ _) ((div_le_one (by positivity : 0 < (N n:ℝ))).mpr
    (sub_le_self _ (Nat.cast_nonneg t)))
  apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
  have he := mul_le_mul (div_le_div_of_nonneg_right hp.gamma.2 hl.le)
    (sub_le_self (B n^2/4) hk) (sub_nonneg.mpr h.K_le) (by positivity)
  exact he.trans (le_of_eq (by ring))

theorem Mature.cubic (h : Mature p n) : 100 * B n ^ 3 ≤ L n := by
  linarith only [log_lower h.pos h.many, mul_le_mul_of_nonneg_right h.width_le (B_pos h.many).le]

theorem Mature.height_early (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K)
    (ht : t ≤ n) (he : ξ n t ≤ B n) : (data p n).height n t ≤ 2 := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hu : B n^2 / 4 / L n * ξ n t ≤ 1/4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl]
    linarith only [h.cubic, mul_le_mul_of_nonneg_left he (sq_nonneg (B n)),
      show 0 ≤ B n^3 by have := B_pos h.many; positivity]
  have hz : ψ p n t = 0 := by
    simp [ψ, h.z_zero he, Ramps.height, Ramps.mix, Ramps.value]
  have hx : ξ n t ≤ 3 * stages n * B n := by
    linarith only [he, mul_le_mul_of_nonneg_right h.one_le (B_pos h.many).le, h.stretch]
  rw [Blocks.height, show (data p n).base t = base p n t from rfl, base,
    early_zero h.pos h.many ht h.padding hx]
  linarith only [h.early_upper hp hk (t := t), hz, hu, h.log_bonus ht]

theorem Mature.aux_upper (h : Mature p n) (hp : Allowed p) (ht : t ≤ n) :
    auxHeight p n t + clockHeight p n t - ∑ i, waveCharge p n t i ≤ B n ^ 2 * L n := by
  have he := hp.eta.1
  have hb := B_pos h.many
  have hl := log_ge h.horizon
  have hr := zero_le_one.trans (r_ge h.pos ht)
  have h1 : clockHeight p n t ≤ 0 := neg_nonpos.mpr
    (intervalIntegral.integral_nonneg_of_forall (min_le_right _ _)
      (fun _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _)))
  have h2 : 0 ≤ ∑ i, waveCharge p n t i := by
    apply sum_nonneg
    intro i _
    have hw : 0 < scaleWeight n i := (weight_bounds h.horizon _).1
    have hi : 0 ≤ ∫ u in r n t / freqScale n i..3, bump u ^ 2 := by
      rcases le_total (r n t / freqScale n i) 3 with hh | hh
      · exact intervalIntegral.integral_nonneg_of_forall hh (fun _ ↦ sq_nonneg _)
      rw [bump_sq_zero hh]
    unfold waveCharge
    positivity
  have h3 := mul_le_mul (mul_le_of_le_one_left (sq_nonneg (B n)) hp.eta.2)
    (drift_le h.horizon ht) (drift_nonneg h.horizon t) (sq_nonneg _)
  unfold auxHeight
  linarith only [h1, h2, h3, show 0 ≤ p.η * B n^3 * lam n t ^ 2 by positivity,
    mul_nonneg (sq_nonneg (B n)) (zero_le_one.trans hl)]

theorem Mature.height_late (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K) (ht : t ≤ n) :
    (data p n).height n t ≤ 2 * (stages n:ℝ)^4 := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hx : ξ n t ≤ L n := truncated_log_le h.horizon ht (M₀_le n)
  have hh := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ B n ^ 2 / 4 / L n)
  rw [div_mul_cancel₀ _ hl.ne'] at hh
  have hu := (mul_le_mul_of_nonneg_left (h.aux_upper hp ht) hp.sigma.1).trans
    (mul_le_of_le_one_left (by positivity) hp.sigma.2)
  rw [Blocks.height, show (data p n).base t = base p n t from rfl, base]
  linarith only [h.log_bonus ht, h.early_upper hp hk (t := t), hh, hu, h.ψ_upper hp t,
    mul_le_mul h.width_le h.log_small hl.le (Nat.cast_nonneg (stages n)), h.width_le,
    pow_le_pow_right₀ h.one_le (by decide : 1 ≤ 3), h.one_le,
    mul_le_mul_of_nonneg_right h.big (by positivity : 0 ≤ (stages n:ℝ)^3)]

end LastIterate.Lower.Construction
