module

public import LastIterate.Lower.Rate

/-!
# Independent sampling and the extra query

Draw one additional independent label after the final SGD update. On distinct
words the height prescription lower bounds that query. Nonnegativity is all
that is used on the event of a repeated label.
-/

@[expose] public section

namespace LastIterate.Lower

open Finset Filter

variable {n d T : ℕ} {β : ℝ}

noncomputable def distinctWord (w : Word n) : ℝ := if w.Nodup then 1 else 0

noncomputable def distinctProb (n m : ℕ) :=
  uniformMean (fun ω : WR n m ↦ distinctWord (List.ofFn ω))

theorem append_nodup (w : Word n) (i : Fin n) : (w ++ [i]).Nodup ↔ i ∉ w ∧ w.Nodup := by
  rw [List.nodup_append_comm]
  exact List.nodup_cons

theorem distinct_step (hn : 0 < n) (w : Word n) :
    distinctWord w - w.length / (n:ℝ) ≤ uniformMean (fun i ↦ distinctWord (w ++ [i])) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he (i : Fin n) :
      distinctWord w + -(if i ∈ w.toFinset then 1 else 0) ≤ distinctWord (w ++ [i]) := by
    simp only [distinctWord, append_nodup, List.mem_toFinset]
    split_ifs <;> norm_num
    all_goals tauto
  have hv := uniformMean_mono he
  rw [uniformMean_add, uniformMean_const] at hv
  apply le_trans _ hv
  simp only [uniformMean, Fintype.card_fin, sum_neg_distrib, sum_ite_mem,
    univ_inter, sum_const, nsmul_eq_mul, mul_one, neg_div, sub_eq_add_neg]
  exact add_le_add_right (neg_le_neg (div_le_div_of_nonneg_right
    (by exact_mod_cast w.toFinset_card_le) (Nat.cast_nonneg n))) _

/-- Union bound, obtained directly from finite uniform means. -/
theorem distinct_probability (hn : 0 < n) (m : ℕ) :
    1 - (m:ℝ) * (m-1) / (2*n) ≤ distinctProb n m := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  induction m with
  | zero =>
    simp only [distinctProb, List.ofFn_zero, uniformMean_const]
    norm_num [distinctWord]
  | succ m ih =>
    have h (ω : WR n m) :
        distinctWord (List.ofFn ω) + -((m:ℝ)/n) ≤
          uniformMean (fun i ↦ distinctWord (List.ofFn ω ++ [i])) := by
      simpa only [List.length_ofFn, sub_eq_add_neg] using distinct_step hn (List.ofFn ω)
    have hv := uniformMean_mono h
    rw [uniformMean_add, uniformMean_const,
      ← wr_last_query (fun ω : WR n m ↦ fun i ↦ distinctWord (List.ofFn ω ++ [i]))] at hv
    unfold distinctProb
    simp only [List.ofFn_succ', List.concat_eq_append]
    apply le_trans _ hv
    rw [Nat.cast_succ, show 1 - ((m:ℝ)+1) * (m+1-1) / (2*n) =
      1 - (m:ℝ) * (m-1) / (2*n) + -(m/n) by ring]
    exact add_le_add_left ih _

theorem distinct_cube (hT : 2 ≤ T) : 1 / 2 ≤ distinctProb (T^3) (T+1) := by
  have ht : 0 < T := by omega
  have ht' : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  apply le_trans _ (distinct_probability (by positivity) _)
  push_cast
  rw [le_sub_comm, show (1:ℝ)-1/2 = 1/2 by norm_num, div_le_div_iff₀
    (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg (T:ℝ)),
    mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) T)]

theorem distinct_query (n T : ℕ) (a : ℝ) (f : WR n T → Fin n → ℝ)
    (h0 : ∀ ω i, 0 ≤ f ω i)
    (h : ∀ ω i, (List.ofFn ω).Nodup → i ∉ List.ofFn ω → a ≤ f ω i) :
    a * distinctProb n (T+1) ≤ uniformMean (fun ω ↦ uniformMean (f ω)) := by
  have he (ω : WR n T) (i : Fin n) :
      a * distinctWord (List.ofFn ω ++ [i]) ≤ f ω i := by
    rw [distinctWord]
    split
    · obtain ⟨hi, hw⟩ := (append_nodup _ _).mp ‹_›
      rw [mul_one]
      exact h ω i hw hi
    rw [mul_zero]
    exact h0 ω i
  have hh := uniformMean_mono (fun ω ↦ uniformMean_mono (he ω))
  rw [← wr_last_query (fun ω : WR n T ↦ fun i ↦ a * distinctWord (List.ofFn ω ++ [i]))] at hh
  unfold distinctProb uniformMean at *
  simp only [List.ofFn_succ', List.concat_eq_append, ← mul_sum, mul_div_assoc] at *
  exact hh

/-- Realization and transfer for the repository's exact WR expectation. A history
with repeats is evaluated using the same interpolated functions as every other word. -/
theorem Compatible.transfer_wr {y : Word n → State d} {θ : ℕ → ℝ}
    (h : Compatible (T+1) y θ) (hn : 0 < n) (hb : 0 < β) :
    ∃ p : SGDProblem d n, p.beta = β ∧ p.x0 = y [] ∧ p.xstar = 0 ∧ p.noiseSq = 0 ∧
      (∀ i, p.loss i 0 = 0) ∧ β * θ (T+1) * distinctProb n (T+1) ≤ p.wrRisk β⁻¹ T := by
  obtain ⟨F, hF⟩ := h.realize (by omega)
  let p := problem F (y []) hn hb
  have hzero (i : Fin n) : p.loss i 0 = 0 := by simp [p, problem, (F i).zero]
  have hpop : p.population p.xstar = 0 := by
    change p.population 0 = _
    simp [SGDProblem.population, uniformMean, hzero]
  refine ⟨p, rfl, rfl, rfl, p.noiseSq_zero_iff.mpr ?_, hzero, ?_⟩
  · intro i
    simp [p, problem, (F i).stationary]
  simp only [SGDProblem.wrRisk, hpop, sub_zero]
  apply distinct_query n T _ (fun ω i ↦ p.loss i (p.run β⁻¹ (List.ofFn ω)))
  · exact fun _ i ↦ mul_nonneg hb.le ((F i).nonneg _)
  intro ω i hw hi
  have hv : Fresh (T+1) i (List.ofFn ω) := ⟨hw, hi, by simp⟩
  have hr : p.run β⁻¹ (List.ofFn ω) = y (List.ofFn ω) :=
    (problem_run F (y []) hn hb _).trans (hF.walk_eq _ hw (by simp))
  rw [hr]
  change _ ≤ β * (F i).f _
  rw [(hF i _ hv).2, List.length_ofFn]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hb.le

/-- The WR target uses exactly the population size of the Gaussian construction. -/
def SharpWR : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, ∀ β : ℝ, 0 < β →
    ∃ d, ∃ p : SGDProblem d (T^3), p.beta = β ∧ p.noiseSq = 0 ∧ 0 < p.radiusSq ∧
      p.xstar = 0 ∧ (∀ i, p.loss i 0 = 0) ∧
      c * β * p.radiusSq * polylog T / T ≤ p.wrRisk β⁻¹ T

def ImprovedWR (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ d n (p : SGDProblem d n), p.noiseSq = 0 →
    p.wrRisk p.beta⁻¹ T ≤ C * p.beta * p.radiusSq * ell T ^ (3 - δ) / T

/-- Sufficient geometric data for the independent-sampling lower bound. -/
def IndependentHistories : Prop :=
  ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ T : ℕ in atTop,
    ∃ (d : ℕ) (y : Word (T^3) → State d) (θ : ℕ → ℝ),
      Compatible (T+1) y θ ∧ 0 < ‖y []‖^2 ∧ ‖y []‖^2 ≤ D*T ∧ c * polylog T ≤ θ (T+1)

theorem IndependentHistories.sharp (h : IndependentHistories) : SharpWR := by
  obtain ⟨c, D, hc, hD, he⟩ := h
  refine ⟨c / (2 * D), by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop 2, polylog_tendsto.eventually (eventually_ge_atTop 0)]
    with T ht hT hl
  obtain ⟨d, y, θ, hy, h0, hr, hh⟩ := ht
  intro β hb
  have hT' : 0 < T := by omega
  obtain ⟨p, hp, hx, hz, hn, hm, hu⟩ := hy.transfer_wr (by positivity) hb
  have hrad : p.radiusSq = ‖y []‖^2 := by simp [SGDProblem.radiusSq, hx, hz]
  refine ⟨d, p, hp, hn, hrad.symm ▸ h0, hz, hm, le_trans ?_ hu⟩
  have hn' := (mul_nonneg hc.le hl).trans hh
  have hv := mul_le_mul (mul_le_mul_of_nonneg_left hh hb.le)
    (distinct_cube hT) (by norm_num) (mul_nonneg hb.le hn')
  apply le_trans _ hv
  rw [hrad, div_le_iff₀ (by positivity : (0:ℝ) < T)]
  have hw := mul_le_mul_of_nonneg_right hr hl
  field_simp
  linarith only [hw]

theorem SharpWR.no_power_saving (h : SharpWR) {δ : ℝ} (hδ : 0 < δ) : ¬ ImprovedWR δ := by
  obtain ⟨c, hc, hlow⟩ := h
  rintro ⟨C, hC, hupper⟩
  obtain ⟨T, ht, hs, hl, hu⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((power_separation hδ hC hc).and (hlow.and hupper))).exists
  obtain ⟨d, p, hb, hn, hr, _, _, hwr⟩ := hl 1 one_pos
  have hh := hu d _ p hn
  rw [hb] at hh
  have hcontra := hwr.trans hh
  rw [div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < T)] at hcontra
  linarith only [hcontra, mul_lt_mul_of_pos_right hs hr]

end LastIterate.Lower
