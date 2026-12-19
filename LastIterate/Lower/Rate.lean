module

public import LastIterate.Lower.Profiles
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Endpoint and exclusion of a fixed exponent saving

These statements use the same logarithmic normalization as the upper bound. A
strictly positive initial radius is part of the lower-bound target.
-/

@[expose] public section

namespace LastIterate.Lower

open Filter

/-- Full-pass sharpness, including a uniform constant and a pathwise assertion. -/
def SharpWOR : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, 0 < β → Achieves n n β c

/-- A proposed uniform full-pass bound with a fixed log-power saving. -/
def ImprovedWOR (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d (p : SGDProblem d n), p.noiseSq = 0 →
    p.worRisk p.beta⁻¹ n ≤ C * p.beta * p.radiusSq * ell n ^ (3 - δ) / n

theorem ell_tendsto : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

theorem polylog_tendsto : Tendsto polylog atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), ell_tendsto.eventually (eventually_ge_atTop (2*b))]
    with n hn h
  have h1 := one_le_ell hn
  have hp := lam_pos hn
  have he : 0 < ell n := by linarith
  have h2 : 0 ≤ ell n * (ell n ^ 2 - 1) := mul_nonneg he.le (by nlinarith)
  rw [polylog, le_div_iff₀ hp]
  nlinarith [lam_le_two_ell hn, mul_le_mul_of_nonneg_right h hp.le,
    mul_le_mul_of_nonneg_left (lam_le_two_ell hn) he.le,
    mul_nonneg he.le (show 0 ≤ ell n ^ 2 - ell n by nlinarith)]

/-- The log-log denominator cannot absorb even an arbitrarily small fixed power. -/
theorem power_separation {δ C c : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C * ell n ^ (3 - δ) < c * polylog n := by
  have ho := (isLittleO_log_rpow_atTop hδ).def
    (show 0 < c / (4 * C) by positivity)
  filter_upwards [ell_tendsto.eventually ho, ell_tendsto.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop (0 : ℕ)] with n h hn hpos
  have hx : 0 < ell n := by linarith
  have hl : 0 ≤ Real.log (ell n) := Real.log_nonneg (by linarith)
  have hpow := Real.rpow_pos_of_pos hx δ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_pos hpow] at h
  have ha : lam n ≤ 2 * Real.log (ell n) := by
    have hh := Real.log_le_log (by positivity : 0 < ell n + 2)
      (show ell n + 2 ≤ ell n ^ 2 by nlinarith)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  have hsmall : C * lam n < c * ell n ^ δ := by
    nlinarith only [h, mul_le_mul_of_nonneg_left ha hC.le, mul_pos hc hpow]
  rw [Real.rpow_sub hx, Real.rpow_ofNat, polylog, ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff₀ hpow (lam_pos hpos)]
  linarith only [mul_lt_mul_of_pos_left hsmall (by positivity : 0 < ell n ^ 3)]

theorem SharpWOR.no_power_saving (h : SharpWOR) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ImprovedWOR δ := by
  obtain ⟨c, hc, hlow⟩ := h
  rintro ⟨C, hC, hupper⟩
  obtain ⟨n, hn, hs, hl, hu⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((power_separation hδ hC hc).and (hlow.and hupper))).exists
  obtain ⟨d, p, hb, hnoise, hr, _, _, _, hav⟩ := hl 1 one_pos
  have hh := hu d p hnoise
  rw [hb] at hh
  have hcontra := hav.trans hh
  rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n)] at hcontra
  linarith only [hcontra, mul_lt_mul_of_pos_right hs hr]

/-- Number of fast ramps in the manuscript. -/
def stages (n : ℕ) : ℕ := Nat.findGreatest (fun j ↦ j ^ (10000 * j) ≤ n) n

theorem stages_tendsto : Tendsto stages atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (b ^ (10000 * b))]
    with n h h'
  exact Nat.le_findGreatest h h'

theorem stages_lower {n : ℕ} (hn : 0 < n) : stages n ^ (10000 * stages n) ≤ n := by
  exact Nat.findGreatest_spec (P := fun j ↦ j ^ (10000 * j) ≤ n) (show 1 ≤ n from hn)
    (by rw [one_pow]; exact hn)

theorem stages_upper {n : ℕ} (hm : 2 ≤ stages n) :
    n < (stages n + 1) ^ (10000 * (stages n + 1)) := by
  by_contra! h
  have hh := Nat.lt_pow_self (n := 10000 * (stages n + 1))
    (by omega : 1 < stages n + 1)
  exact Nat.findGreatest_is_greatest (P := fun j ↦ j ^ (10000 * j) ≤ n)
    (Nat.lt_succ_self (stages n)) (by omega : stages n + 1 ≤ n) h

noncomputable def width (m : ℕ) : ℝ := 100 * Real.log m

/-- A quantitative estimate in the repository's shifted logarithms. -/
theorem polylog_le_stages {n : ℕ} (hn : 0 < n) (hm : 2 ≤ stages n) :
    polylog n ≤ 10^11 * (stages n : ℝ)^3 * width (stages n)^2 := by
  let m := stages n
  have hmr : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmp : 0 < (m : ℝ) := by linarith
  have hlog : (1 : ℝ) / 2 ≤ Real.log m := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) hmr)
  have hlow : (m : ℝ) ^ (10000*m) ≤ n := by exact_mod_cast stages_lower hn
  have h1 := Real.log_le_log (by positivity : 0 < (m : ℝ) ^ (10000*m))
    (hlow.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Real.log_pow] at h1
  push_cast at h1
  have hml : Real.log m ≤ lam n := by
    apply Real.log_le_log hmp
    unfold ell
    nlinarith only [h1, hlog, hmr]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbig : (n : ℝ) + 2 ≤ (((m : ℝ) + 1) ^ (10000*(m+1))) ^ 2 := by
    have hhigh' : (n : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ (10000*(m+1)) := by
      exact_mod_cast Nat.succ_le_of_lt (stages_upper hm)
    exact le_trans (b := ((n : ℝ) + 1)^2) (by nlinarith only [hn1])
      (pow_le_pow_left₀ (by positivity) hhigh' 2)
  have hh := Real.log_le_log (by positivity) hbig
  rw [Real.log_pow, Real.log_pow] at hh
  push_cast at hh
  have hc := Real.log_le_log (by positivity : 0 < (m : ℝ) + 1)
    (show (m : ℝ) + 1 ≤ (m : ℝ)^2 by nlinarith only [hmr])
  rw [Real.log_pow] at hc
  push_cast at hc
  have htop : ell n ≤ 80000 * (m : ℝ) * Real.log m := by
    unfold ell
    nlinarith only [hh, hlog, hmr, mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (m : ℝ) + 1)]
  have hcube := pow_le_pow_left₀ (by linarith only [one_le_ell hn] : 0 ≤ ell n) htop 3
  have hpos : 0 < Real.log m := by linarith only [hlog]
  have hmul := mul_le_mul_of_nonneg_left hml
    (by positivity : 0 ≤ (m : ℝ)^3 * Real.log m ^ 2)
  rw [polylog, div_le_iff₀ (lam_pos hn)]
  change ell n ^ 3 ≤ 10^11 * (m : ℝ)^3 * (100 * Real.log m)^2 * lam n
  linarith only [hcube, hmul, show 0 < (m : ℝ)^3 * Real.log m ^ 3 by positivity]

/-- The total gain from the final `m` changes in profile. We allow an arbitrary
nonnegative starting value and a larger initial amplitude. -/
theorem ramp_growth {m : ℕ} {d : ℝ} {ψ : ℕ → ℝ} (h0 : 0 ≤ ψ 0)
    (hstep : ∀ i < m, ((i : ℝ) + 1)^2 * d^2 / 4 ≤ ψ (i + 1) - ψ i) :
    (m : ℝ)^3 * d^2 / 12 ≤ ψ m := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have h := ih (fun i hi ↦ hstep i (by omega))
    have ha := hstep m (Nat.lt_succ_self m)
    push_cast
    linarith only [h, ha, sq_nonneg d, show 0 ≤ (m : ℝ) * d^2 by positivity]

/-- A finite set of sufficient scalar inequalities, at given amplitude and radius
constants. The height condition uses just the last `stages n` gains. -/
def RampData (n : ℕ) (ζ D : ℝ) : Prop :=
  ∃ (_ : NeZero n) (a b : ℕ) (P : Profiles (Fin a) (Fin b)) (ψ : ℕ → ℝ),
    P.Tests n n ∧ 0 < P.radius n ∧ P.radius n ≤ D * n ∧
    0 ≤ ψ 0 ∧ ψ (stages n) ≤ 2 * P.height n ∧
    ∀ i < stages n, ((i : ℝ) + 1)^2 * (ζ * width (stages n))^2 / 4 ≤ ψ (i + 1) - ψ i

/-- A uniform family of finite profile inequalities would suffice for the lower bound. -/
def RampFamily : Prop :=
  ∃ ζ D : ℝ, 0 < ζ ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, RampData n ζ D

private theorem height_ineq {n : ℕ} {ζ θ ψ : ℝ}
    (hn : 0 < n) (hm : 2 ≤ stages n)
    (hψ : (stages n : ℝ)^3 * (ζ * width (stages n))^2 / 12 ≤ ψ) (hθ : ψ ≤ 2 * θ) :
    ζ^2 / (24 * 10^11) * polylog n ≤ θ := by
  linarith only [hψ, hθ, mul_le_mul_of_nonneg_left
    (polylog_le_stages hn hm) (sq_nonneg ζ)]

private theorem budget {n r D L a θ : ℝ} (hn : 0 < n) (hD : 0 < D)
    (ha : 0 < a) (hL : D / a ≤ L) (hr : r ≤ D * n) (hθ : a * L ≤ θ) :
    a / (2 * D) * r * L * n ≤ n * (n * θ - r / 2) := by
  have h0 := (div_le_iff₀ ha).mp hL
  have h1 := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ a / (2 * D) * L by have := (div_pos hD ha).le.trans hL; positivity)
  have he : D * n * (a / (2 * D) * L) = n * (a * L) / 2 := by field_simp
  rw [he] at h1
  rw [mul_comm _ n]
  apply mul_le_mul_of_nonneg_left _ hn.le
  linarith only [h1, hr, mul_le_mul_of_nonneg_left hθ hn.le, mul_le_mul_of_nonneg_left h0 hn.le]

theorem RampFamily.sharp (h : RampFamily) : SharpWOR := by
  obtain ⟨ζ, D, hz, hD, hprof⟩ := h
  let a := ζ^2 / (24 * 10^11)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a / (2 * D), by positivity, ?_⟩
  filter_upwards [hprof, stages_tendsto.eventually (eventually_ge_atTop 2),
    polylog_tendsto.eventually (eventually_ge_atTop (D / a)), eventually_gt_atTop (0 : ℕ)]
    with n hn hm hl hpos
  obtain ⟨inst, k, b, P, ψ, hp, hr, hr', h0, he, hstep⟩ := hn
  intro β hb
  have hh := height_ineq hpos hm (ramp_growth h0 hstep) he
  exact P.achieves hp hpos le_rfl hb hr (budget (by positivity) hD ha hl hr' hh)

end LastIterate.Lower
