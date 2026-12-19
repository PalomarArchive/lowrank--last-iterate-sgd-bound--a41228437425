module

public import LastIterate.Lower.Sharpness

/-!
# Prescribed smoothness, radius and population size

Rescale every history before constructing the fixed losses. A single positive
constant then works for arbitrary smoothness and radius and for every population
in the ranges specified below.
-/

@[expose] public section

namespace LastIterate.Lower

open Filter
open scoped RealInnerProductSpace

variable {n T d : ℕ} {y : Word n → State d} {θ : ℕ → ℝ} {R β c : ℝ}

theorem Compatible.rescale (h : Compatible T y θ) (a : ℝ) :
    Compatible T (fun w ↦ a • y w) (fun t ↦ a^2 * θ t) where
  nonneg i w hw := mul_nonneg (sq_nonneg a) (h.nonneg i w hw)
  origin i w hw := by
    rw [← smul_sub,real_inner_smul_left,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left (h.origin i w hw) (sq_nonneg a)]
  pair i w v hw hv := by
    rw [← smul_sub,← smul_sub,real_inner_smul_left,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left (h.pair i w v hw hv) (sq_nonneg a)]

/-- The length bound and the alphabet size can be chosen separately. -/
def Normalized (T : ℕ) (c : ℝ) : Prop :=
  ∀ n : ℕ, T ≤ n → ∀ R : ℝ, 0 < R →
    ∃ (d : ℕ) (y : Word n → State d) (θ : ℕ → ℝ), Compatible T y θ ∧
      ‖y []‖^2 = R^2 ∧ c * R^2 * polylog T ≤ T * θ T

theorem normalized_histories : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, Normalized T c := by
  obtain ⟨p,hp,hk,hc⟩ := Construction.uniform_comparisons
  let c := (p.ζ^2 / (24 * 10^11)) / 2000000000
  have hz := hp.late
  have hc' : 0 < c := by unfold c; positivity
  refine ⟨c,hc',?_⟩
  filter_upwards [Construction.witnesses hp hk hc,
    polylog_tendsto.eventually (eventually_ge_atTop 0)] with T hT hl
  intro n hn R hR
  obtain ⟨d,y,θ,hy,h0,hr,hh⟩ := hT n hn
  let a := R / ‖y []‖
  have hv : 0 < ‖y []‖ := lt_of_le_of_ne (norm_nonneg _) (fun he ↦ by
    rw [← he] at h0; norm_num at h0)
  have he : a^2 * ‖y []‖^2 = R^2 := by unfold a; field_simp
  refine ⟨d,_,_,hy.rescale a,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]
  have h1 : c * ‖y []‖^2 * polylog T ≤ T * θ T := by
    have hg := mul_le_mul_of_nonneg_right hr (mul_nonneg hc'.le hl)
    have ht := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) T)
    unfold c at hg ⊢
    linarith only [hg,ht]
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg a)]

def AtRadius (p : SGDProblem d n) (β R : ℝ) : Prop :=
  p.beta = β ∧ p.noiseSq = 0 ∧ p.radiusSq = R^2 ∧ p.xstar = 0 ∧ ∀ i, p.loss i 0 = 0

theorem Normalized.full_or_partial (h : Normalized T c) (ht : 0 < T) (hn : T ≤ n)
    (hb : 0 < β) (hr : 0 < R) (he : 1 ≤ c * polylog T) :
    ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
      (∀ w : Word n, w.Nodup → w.length = T →
        c/8 * β * R^2 * polylog T / n ≤ p.population (p.run β⁻¹ w) - p.population p.xstar) ∧
      c/8 * β * R^2 * polylog T / n ≤ p.worRisk β⁻¹ T := by
  obtain ⟨d,y,θ,hy,h0,hh⟩ := h n hn R hr
  obtain ⟨p,hβ,hx,hz,hnoise,hmin,hpath,hmean⟩ := hy.transfer ht hn hb
  have h1 : c/8 * β * R^2 * polylog T / n ≤ β * (T * θ T - ‖y []‖^2/2) / n := by
    rw [h0]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hh hb.le,
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ β * R^2),
      mul_nonneg hb.le (sq_nonneg R)]
  refine ⟨d,p,⟨hβ,hnoise,?_,hz,hmin⟩,?_,h1.trans hmean⟩
  · simp [SGDProblem.radiusSq,hx,hz,h0]
  intro w hw hl
  rw [hz]
  exact h1.trans (hpath w hw hl).2


theorem distinct_half (ht : 0 < T) (hn : T*(T+1) ≤ n) : 1/2 ≤ distinctProb n (T+1) := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  apply le_trans _ (distinct_probability hn' _)
  have hu : (T:ℝ) * (T+1) ≤ n := by exact_mod_cast hn
  rw [le_sub_comm,show (1:ℝ)-1/2 = 1/2 by norm_num,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  linarith only [hu]

theorem Normalized.independent (h : Normalized (T+1) c) (ht : 0 < T) (hn : T*(T+1) ≤ n)
    (hb : 0 < β) (hr : 0 < R) (hc : 0 < c) (hl : 0 ≤ polylog T) :
    ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
      c/8 * β * R^2 * polylog T / T ≤ p.wrRisk β⁻¹ T := by
  have hn' : T+1 ≤ n := (Nat.le_mul_of_pos_left _ ht).trans hn
  obtain ⟨d,y,θ,hy,h0,hh⟩ := h n hn' R hr
  obtain ⟨p,hβ,hx,hz,hnoise,hmin,hmean⟩ := hy.transfer_wr (by omega) hb
  refine ⟨d,p,⟨hβ,hnoise,?_,hz,hmin⟩,le_trans ?_ hmean⟩
  · simp [SGDProblem.radiusSq,hx,hz,h0]
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have he : c * R^2 * polylog T ≤ 2 * ((T:ℝ)+1) * θ (T+1) := by
    rw [Nat.cast_succ] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (polylog_next ht)
      (by positivity : 0 ≤ c * R^2)]
  have hy' : 0 ≤ θ (T+1) := nonneg_of_mul_nonneg_right
    ((show 0 ≤ c * R^2 * polylog T by positivity).trans he) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (distinct_half ht hn)
    (show 0 ≤ β * θ (T+1) by positivity))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < T)]
  linarith only [mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_right ht' (mul_nonneg hb.le hy')]

/-- One absolute constant works simultaneously for arbitrary positive β and R.
The two sampling schemes may use different losses and dimensions. -/
theorem fixed_radius :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, ∀ β R : ℝ, 0 < β → 0 < R → ∀ n : ℕ,
      (T*(T+1) ≤ n → ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
        c * β * R^2 * polylog T / T ≤ p.wrRisk β⁻¹ T) ∧
      (T ≤ n → ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
        (∀ w : Word n, w.Nodup → w.length = T →
          c * β * R^2 * polylog T / n ≤ p.population (p.run β⁻¹ w) - p.population p.xstar) ∧
        c * β * R^2 * polylog T / n ≤ p.worRisk β⁻¹ T) := by
  obtain ⟨c,hc,he⟩ := normalized_histories
  have ht : Tendsto (fun T : ℕ ↦ T+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),he,ht.eventually he,
    polylog_tendsto.eventually (eventually_ge_atTop (1/c))] with T hT h h' hl
  have h0 : 0 ≤ polylog T := (by positivity : 0 ≤ 1/c).trans hl
  have hu : 1 ≤ c * polylog T := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl
  intro β R hβ hR n
  exact ⟨fun hn ↦ h'.independent hT hn hβ hR hc h0,fun hn ↦ h.full_or_partial hT hn hβ hR hu⟩

end LastIterate.Lower
