module

public import LastIterate.Lower.LateCombination

/-!
# Choosing the late weights after the wave parameters
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ} {U K C c R : ℝ}

theorem Mature.total (h : Mature p n) (hp : Balance p U K c R) (w : Window n t s)
    (hw : WaveBounds p n t s U K C c) :
    p.ρ/2 * fastBudget n t s - (C+450) * edgeUnit n t s ≤ lateGain p n t s := by
  rcases le_total 1 (y n (s+1) - y n (t+1)) with hd | hd
  · exact h.total_forward hp w hw hd
  rcases le_total (lateDistance n t s) U with he | he
  · exact h.total_local hp w hw he hd
  apply h.total_backward hp w hw he
  by_contra! hf
  rw [lateDistance,abs_of_nonneg (sub_nonneg.mpr hf)] at he
  linarith only [he,hp.window_ge,hd]

theorem balanced_late (hp : Balance p U K c R) (hc : 0 < p.ρ) (hC : 0 ≤ C)
    (he : ∀ᶠ n : ℕ in atTop, ∀ t s, Window n t s → WaveBounds p n t s U K C c) :
    LateFamily := by
  refine ⟨p,p.ρ/2,C+450,hp.toAllowed,by positivity,by positivity,?_⟩
  filter_upwards [eventually_mature hp.toValid,he] with n h hn
  intro t ht ha s hs hb hne hu hh
  have w : Window n t s := ⟨ht,ha,hs,hb,hne,hu,hh⟩
  rw [div_mul_eq_mul_div (C+450),mul_div_assoc]
  exact h.total hp w (hn t s w)

noncomputable def balance (p : Params) (R : ℝ) : Params :=
  {p with ρ := p.ε^2, η := R * p.ε^2}

theorem balance_wave (p : Params) (R U K C c : ℝ) (n t s : ℕ) :
    WaveBounds (balance p R) n t s U K C c ↔ WaveBounds p n t s U K C c := by
  constructor <;> intro h <;> exact ⟨h.forward,h.backward,h.local_gain⟩

theorem balanced (hp : Allowed p) (hk : 1 ≤ K) (hr : R = 4096 * (1501 + K))
    (hu : U = 10^9 * (K + R + 1302))
    (he : p.ε ≤ min (1 / R) (c / (1300001 + R * U))) :
    Balance (balance p R) U K c R := by
  have h1 : 0 < R := by linarith only [hr,hk]
  have h2 : 0 < U := by linarith only [hu,hk,h1]
  have h3 := hp.small.1
  have h4 : p.ε ≤ 1 := by linarith only [hp.small.2]
  have h5 := (le_div_iff₀ h1).mp (he.trans (min_le_left _ _))
  have h6 := (le_div_iff₀ (by positivity : 0 < 1300001 + R*U)).mp (he.trans (min_le_right _ _))
  have h7 : R * p.ε^2 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right h5 h3,h4]
  have h8 : (1300001 + R * U) * p.ε^2 ≤ c * p.ε := by
    linarith only [mul_le_mul_of_nonneg_right h6 h3]
  exact {
    early := hp.early, late := hp.late, small := hp.small, frequency := hp.frequency
    gamma := hp.gamma, rho := ⟨sq_nonneg _,pow_le_one₀ h3 h4⟩, sigma := hp.sigma
    eta := ⟨mul_nonneg h1.le (sq_nonneg _),h7⟩, slow_le := hp.slow_le, fast_le := hp.fast_le
    omega := hp.omega, k_ge := hk, factor := hr, window := hu, rho_eq := rfl, eta_eq := rfl
    local_le := h8 }

theorem WaveFamily.late (h : WaveFamily) : LateFamily := by
  obtain ⟨K,hk,hw⟩ := h
  let R := 4096 * (1501 + K)
  let U := 10^9 * (K + R + 1302)
  have hr : 0 < R := by unfold R; linarith only [hk]
  have hu : 4 ≤ U := by unfold U; linarith only [hr,hk]
  have hu' : 0 < U := by linarith only [hu]
  obtain ⟨c,hc,he⟩ := hw U hu
  obtain ⟨p,C,hp,hε,hh,hC,ht⟩ := he (min (1 / R) (c / (1300001 + R * U))) (by positivity)
  apply balanced_late (balanced hp hk (R := R) rfl (U := U) rfl hh)
    (pow_pos hε 2) hC
  filter_upwards [ht] with n hn
  exact fun t s w ↦ (balance_wave p R U K C c n t s).mpr (hn t s w)

theorem WaveFamily.sharp (h : WaveFamily) : SharpWR ∧ SharpWOR := h.late.sharp

theorem WaveFamily.no_power_saving (h : WaveFamily) {δ : ℝ} (hd : 0 < δ) :
    ¬ ImprovedWR δ ∧ ¬ ImprovedWOR δ :=
  h.late.no_power_saving hd

end LastIterate.Lower.Construction
