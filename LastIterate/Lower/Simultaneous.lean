module

public import LastIterate.Lower.EveryOrder

/-!
# Simultaneous sharpness for loss and mean squared component gradient

The same fixed problem works with and without replacement whenever the
population is large enough for the distinct histories to have probability
at least one half under independent sampling.
-/

@[expose] public section

namespace LastIterate.Lower

open Filter

variable {T n : ℕ} {a : ℝ}

theorem mean_of_orders (f : Word n → ℝ) (ht : 0 < T) (hn : T ≤ n)
    (ha : 0 ≤ a) (hf : ∀ w, 0 ≤ f w)
    (h : ∀ w, w.Nodup → w.length = T → 2*a ≤ f w) :
    a ≤ uniformMean (fun w : WOR n T ↦ f (List.ofFn (fun i ↦ w i))) ∧
    (T*(T-1) ≤ n → a ≤ uniformMean (fun w : WR n T ↦ f (List.ofFn w))) := by
  constructor
  · have : Nonempty (WOR n T) := ⟨Fin.castLEEmb hn⟩
    rw [← uniformMean_const (Ω := WOR n T) a]
    exact uniformMean_mono fun w ↦ (by linarith only [ha] : a ≤ 2*a).trans
      (h _ (List.nodup_ofFn.mpr w.injective) List.length_ofFn)
  intro hm
  have hp : 1/2 ≤ distinctProb n T := by
    have h1 : (T:ℝ)*(T-1) ≤ n := by
      have he : (T:ℝ)*((T-1:ℕ):ℝ) ≤ n := by exact_mod_cast hm
      rwa [Nat.cast_sub ht,Nat.cast_one] at he
    have hh := ht.trans_le hn
    apply le_trans _ (distinct_probability hh _)
    rw [le_sub_comm,show (1:ℝ)-1/2 = 1/2 by norm_num,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h1]
  apply le_trans (by linarith only [mul_le_mul_of_nonneg_left hp ha] :
    a ≤ 2*a * distinctProb n T)
  rw [distinctProb,← uniformMean_mul]
  apply uniformMean_mono
  intro w
  rw [distinctWord]
  split
  · rw [mul_one]
    exact h _ ‹_› List.length_ofFn
  rw [mul_zero]
  exact hf _

/-- For every population size at least the horizon, one problem realizes both
lower bounds on every injective word, and hence in WOR expectation. If the
population size is at least T(T-1), it also realizes both WR lower bounds. -/
theorem simultaneous :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, ∀ β R : ℝ, 0 < β → 0 < R → ∀ n : ℕ, T ≤ n →
      ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
        (∀ w : Word n, w.Nodup → w.length = T →
          c * β * R^2 * polylog T / T ≤ p.population (p.run β⁻¹ w) - p.population p.xstar ∧
          c * β^2 * R^2 * ell T^2 / T ≤ gradientMean p (p.run β⁻¹ w)) ∧
        c * β * R^2 * polylog T / T ≤ p.worRisk β⁻¹ T ∧
        c * β^2 * R^2 * ell T^2 / T ≤ worGradient p T ∧
        (T*(T-1) ≤ n →
          c * β * R^2 * polylog T / T ≤ p.wrRisk β⁻¹ T ∧
          c * β^2 * R^2 * ell T^2 / T ≤ wrGradient p T) := by
  obtain ⟨c,hc,he⟩ := joint_histories
  have ht : Tendsto (fun T : ℕ ↦ T+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨c/16,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),he,ht.eventually he,
    polylog_tendsto.eventually (eventually_ge_atTop (1/c)),
    ell_tendsto.eventually (eventually_ge_atTop (4/c))] with T hT h h' hl hg
  have hp : 0 ≤ polylog T := (by positivity : 0 ≤ 1/c).trans hl
  have h1 : 1 ≤ c * polylog T := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl
  have h2 : 4 ≤ c * ell T ^ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hg.trans (le_self_pow₀ (one_le_ell hT) (by decide)))
  intro β R hb hr n hn
  have ho : EveryOrder n T R (c * R^2 * polylog T) (c * R^2 * ell T^2) := by
    rcases le_total n (2*T) with hm | hm
    · exact h.visited hT hn hm hr h1 h2
    exact h'.unused hT hm hr hc hp
  obtain ⟨d,F,x,hx,hw⟩ := ho
  have hn' := hT.trans_le hn
  let p := problem F x hn' hb
  let A := c/16 * β * R^2 * polylog T / T
  let B := c/16 * β^2 * R^2 * ell T^2 / T
  have ha : 0 ≤ A := by unfold A; positivity
  have hb' : 0 ≤ B := by unfold B; positivity
  have hz : p.population p.xstar = 0 := by
    simp [p,problem,SGDProblem.population,uniformMean,Component.zero]
  have heach (w : Word n) (hd : w.Nodup) (hl : w.length = T) :
      2*A ≤ p.population (p.run β⁻¹ w) - p.population p.xstar ∧
      2*B ≤ gradientMean p (p.run β⁻¹ w) := by
    obtain ⟨hu,hv⟩ := hw w hd hl
    rw [hz,sub_zero,show p.run β⁻¹ w = walk F x w from problem_run F x hn' hb w]
    constructor
    · change 2*A ≤ uniformMean (fun i ↦ β * (F i).f (walk F x w))
      rw [uniformMean_mul]
      exact le_trans (le_of_eq (by unfold A; ring)) (mul_le_mul_of_nonneg_left hu hb.le)
    change 2*B ≤ uniformMean (fun i ↦ ‖β • (F i).g (walk F x w)‖^2)
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,uniformMean_mul]
    exact le_trans (le_of_eq (by unfold B; ring)) (mul_le_mul_of_nonneg_left hv (sq_nonneg β))
  have hu := mean_of_orders (fun w ↦ p.population (p.run β⁻¹ w) - p.population p.xstar)
    hT hn ha (fun _ ↦ sub_nonneg.mpr (p.minimizes _)) (fun w hd hl ↦ (heach w hd hl).1)
  have hv := mean_of_orders (fun w ↦ gradientMean p (p.run β⁻¹ w)) hT hn hb'
    (fun _ ↦ uniformMean_nonneg _ fun _ ↦ sq_nonneg _) (fun w hd hl ↦ (heach w hd hl).2)
  refine ⟨d,p,problem_radius F hn' hb hx,?_,hu.1,hv.1,fun hm ↦ ⟨hu.2 hm,hv.2 hm⟩⟩
  intro w hd hl
  exact ⟨(by linarith only [ha] : A ≤ 2*A).trans (heach w hd hl).1,
    (by linarith only [hb'] : B ≤ 2*B).trans (heach w hd hl).2⟩

end LastIterate.Lower
