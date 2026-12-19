module

public import LastIterate.Lower.Common

/-!
# Joint reduction for WR and WOR

Both conclusions below have the same explicit scalar hypothesis. There is no
additional hypothesis about the Gaussian block, the sampling events, the alphabet
size or the existence of a family of smooth interpolants.
-/

@[expose] public section

namespace LastIterate.Lower

open Real Filter

theorem polylog_next {T : ℕ} (ht : 0 < T) : polylog T ≤ 2 * polylog (T+1) := by
  have hl := one_le_ell ht
  have hx : ell T ≤ ell (T+1) := by
    unfold ell
    push_cast
    exact Real.log_le_log (by positivity) (by linarith)
  have hu : ell (T+1) ≤ 2 * ell T := by
    have he := Real.log_le_log (by positivity : 0 < ((T+1:ℕ):ℝ) + 2)
      (show ((T+1:ℕ):ℝ) + 2 ≤ ((T:ℝ)+2)^2 by push_cast; nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at he
    exact he
  have hh : lam (T+1) ≤ 2 * lam T := by
    have he := Real.log_le_log (by linarith only [hl,hx] : 0 < ell (T+1)+2)
      (show ell (T+1)+2 ≤ (ell T + 2)^2 by nlinarith only [hl,hu])
    rw [Real.log_pow, Nat.cast_ofNat] at he
    exact he
  rw [polylog, polylog, ← mul_div_assoc, div_le_div_iff₀ (lam_pos ht) (lam_pos (by omega))]
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hl) 3),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hl) hx 3) (lam_pos ht).le]

namespace Construction

private theorem radius_succ {T : ℕ} {R : ℝ} (hT : 2 ≤ T)
    (hr : R ≤ 2000000000 * ((T+1:ℕ):ℝ)) : R ≤ 4000000000 * T := by
  rw [Nat.cast_succ] at hr
  linarith only [hr, show (2:ℝ) ≤ T by exact_mod_cast hT]

private theorem terminal_succ {T : ℕ} {H z : ℝ} (ht : 0 < T)
    (hh : z^2 * polylog (T+1) / (24 * 10^11) ≤ H) :
    z^2 / (48 * 10^11) * polylog T ≤ H := by
  linarith only [hh, mul_le_mul_of_nonneg_left (polylog_next ht) (sq_nonneg z)]

theorem witnesses {p : Params} (hp : Allowed p) (hk : 0 ≤ p.K)
    (hc : ∀ᶠ n : ℕ in atTop, Comparisons p n) :
    ∀ᶠ n : ℕ in atTop, ∀ m, n ≤ m →
      ∃ (d : ℕ) (y : Word m → State d) (θ : ℕ → ℝ), Compatible n y θ ∧
        0 < ‖y []‖^2 ∧ ‖y []‖^2 ≤ 2000000000 * n ∧
        p.ζ^2 * polylog n / (24 * 10^11) ≤ θ n := by
  filter_upwards [hc, eventually_mature hp.toValid, terminal_height hp,
    Gaussian.linear_margin_exists] with n hc' hm hh he
  intro m hnm
  obtain ⟨d, Y, hy⟩ := he m
  obtain ⟨h0, hr⟩ := hm.common_radius hp hy
  exact ⟨_, commonState p n Y, commonHeight p n, hm.common_compatible hp hk hc' hnm hy,
    h0, hr, hh.trans (hm.height_le_common le_rfl)⟩

/-- Using the same finite comparison at horizon `T+1` yields the histories for
an independent run of length `T` and its fresh query. -/
theorem UniformComparisons.independent (h : UniformComparisons) : IndependentHistories := by
  obtain ⟨p, hp, hk, hc⟩ := h
  have hz := hp.late
  refine ⟨p.ζ^2 / (48 * 10^11), 4000000000, by positivity, by norm_num, ?_⟩
  have ht : Tendsto (fun T : ℕ ↦ T+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [eventually_ge_atTop 2, ht.eventually (witnesses hp hk hc)] with T hT he
  have hT' : 0 < T := by omega
  have ht3 : T+1 ≤ T^3 := by
    have h2 := Nat.mul_le_mul_right T hT
    have h3 := Nat.pow_le_pow_right hT' (by decide : 2 ≤ 3)
    rw [sq] at h3
    omega
  obtain ⟨d, Y, θ, hY, h0, hr, hh⟩ := he (T^3) ht3
  exact ⟨d, Y, θ, hY, h0, radius_succ hT hr, terminal_succ hT' hh⟩

theorem UniformComparisons.sharp (h : UniformComparisons) : SharpWR ∧ SharpWOR :=
  ⟨h.independent.sharp, sharp_of_comparisons h⟩

/-- The same family of comparisons rules out every fixed power saving
for both exact population risks. -/
theorem UniformComparisons.no_power_saving (h : UniformComparisons) {δ : ℝ} (hd : 0 < δ) :
    ¬ ImprovedWR δ ∧ ¬ ImprovedWOR δ :=
  ⟨h.sharp.1.no_power_saving hd, h.sharp.2.no_power_saving hd⟩

end Construction

end LastIterate.Lower
