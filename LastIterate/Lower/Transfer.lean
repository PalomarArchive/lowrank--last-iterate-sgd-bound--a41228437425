module

public import LastIterate.Lower.Histories

/-!
# Scalar height bounds imply lower bounds for the repository's SGD problem

The transfer theorem outputs the original convex, smooth, zero-noise problem, with the
specified smoothness parameter. Its conclusion evaluates both the actual population
after each admissible word and the exact uniform WOR average.
-/

@[expose] public section

namespace LastIterate.Lower

open Finset

variable {d n T : ℕ} {β : ℝ}

noncomputable def problem (F : Fin n → Component d) (x : State d)
    (hn : 0 < n) (hb : 0 < β) : SGDProblem d n where
  loss i u := β * (F i).f u
  grad i u := β • (F i).g u
  beta := β
  x0 := x
  xstar := 0
  population_nonempty := hn
  beta_pos := hb
  hasGradient i u := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact ((F i).grad u).hasFDerivAt.const_smul β
  convex i := (F i).convex.smul hb.le
  smooth i u v := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left ((F i).smooth _ _) hb.le
  minimizes u := by
    exact uniformMean_mono fun i ↦ by
      rw [(F i).zero, mul_zero]
      exact mul_nonneg hb.le ((F i).nonneg _)

theorem problem_run (F : Fin n → Component d) (x : State d) (hn : 0 < n) (hb : 0 < β)
    (w : Word n) : (problem F x hn hb).run β⁻¹ w = walk F x w := by
  simp only [SGDProblem.run, problem, inv_smul_smul₀ hb.ne', walk]

/-- The full assignment of states can be discarded after interpolation. The output is
one fixed SGD problem with a bound valid for *every* ordered sample. -/
theorem Compatible.transfer {y : Word n → State d} {θ : ℕ → ℝ}
    (h : Compatible T y θ) (hT : 0 < T) (hTn : T ≤ n) (hb : 0 < β) :
    ∃ p : SGDProblem d n, p.beta = β ∧ p.x0 = y [] ∧ p.xstar = 0 ∧ p.noiseSq = 0 ∧
      (∀ i, p.loss i 0 = 0) ∧
      (∀ w : Word n, w.Nodup → w.length = T → p.run β⁻¹ w = y w ∧
        β * (T * θ T - ‖y []‖ ^ 2 / 2) / n ≤ p.population (p.run β⁻¹ w) - p.population 0) ∧
      β * (T * θ T - ‖y []‖ ^ 2 / 2) / n ≤ p.worRisk β⁻¹ T := by
  obtain ⟨F, hF⟩ := h.realize hT
  have hn := hT.trans_le hTn
  let p := problem F (y []) hn hb
  have hzero (i : Fin n) : p.loss i 0 = 0 := by simp [p, problem, (F i).zero]
  have hpop : p.population 0 = 0 := by simp [SGDProblem.population, uniformMean, hzero]
  have hp (w : Word n) (hw : w.Nodup) (hl : w.length = T) :
      p.run β⁻¹ w = y w ∧
      β * (T * θ T - ‖y []‖ ^ 2 / 2) / n ≤ p.population (p.run β⁻¹ w) - p.population 0 := by
    have hr : p.run β⁻¹ w = walk F (y []) w := problem_run _ _ _ _ _
    rw [hr, hpop, sub_zero]
    refine ⟨hF.walk_eq w hw hl.le, ?_⟩
    rw [SGDProblem.population, uniformMean, Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hh := mul_le_mul_of_nonneg_left (hF.population w hw hl) hb.le
    rw [mul_sum] at hh
    exact hh
  refine ⟨p, rfl, rfl, rfl, p.noiseSq_zero_iff.mpr ?_, hzero, hp, ?_⟩
  · intro i
    simp [p, problem, (F i).stationary]
  · have : Nonempty (WOR n T) := ⟨Fin.castLEEmb hTn⟩
    rw [← uniformMean_const (Ω := WOR n T) (β * _ / _)]
    exact uniformMean_mono fun ω ↦ (hp _ (List.nodup_ofFn.mpr ω.injective)
      List.length_ofFn).2

/-- A pathwise lower bound with exactly the same normalization as the upper theorem. -/
def Achieves (n T : ℕ) (β c : ℝ) : Prop :=
  ∃ d, ∃ p : SGDProblem d n, p.beta = β ∧ p.noiseSq = 0 ∧ 0 < p.radiusSq ∧
    p.xstar = 0 ∧ (∀ i, p.loss i 0 = 0) ∧
    (∀ w : Word n, w.Nodup → w.length = T →
      c * β * p.radiusSq * polylog T / T ≤ p.population (p.run β⁻¹ w) - p.population p.xstar) ∧
    c * β * p.radiusSq * polylog T / T ≤ p.worRisk β⁻¹ T

/-- Sufficient finite inequalities. Only the height at depth `T` enters the rate. -/
theorem Compatible.achieves {y : Word n → State d} {θ : ℕ → ℝ} {c : ℝ}
    (h : Compatible T y θ) (hT : 0 < T) (hTn : T ≤ n) (hb : 0 < β)
    (hr : 0 < ‖y []‖ ^ 2)
    (hθ : c * ‖y []‖ ^ 2 * polylog T * n ≤ T * (T * θ T - ‖y []‖ ^ 2 / 2)) :
    Achieves n T β c := by
  obtain ⟨p, hβ, hx, hz, hnoise, hmin, hp, hav⟩ := h.transfer hT hTn hb
  have he : p.radiusSq = ‖y []‖ ^ 2 := by simp [SGDProblem.radiusSq, hx, hz]
  have hn := hT.trans_le hTn
  have hle : c * β * p.radiusSq * polylog T / T ≤ β * (T * θ T - ‖y []‖ ^ 2 / 2) / n := by
    rw [he, div_le_div_iff₀ (by positivity : (0 : ℝ) < T) (by positivity : (0 : ℝ) < n)]
    linarith only [mul_le_mul_of_nonneg_left hθ hb.le]
  refine ⟨d, p, hβ, hnoise, he.symm ▸ hr, hz, hmin, ?_, hle.trans hav⟩
  intro w hw hl
  rw [hz]
  exact hle.trans (hp w hw hl).2

end LastIterate.Lower
