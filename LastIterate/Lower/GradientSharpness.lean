module

public import LastIterate.Lower.GradientHistory

/-!
# Lower bounds for the mean squared component gradient of the final iterate
-/

@[expose] public section

namespace LastIterate.Lower

open Filter Finset

variable {T n d : ℕ} {R β c : ℝ}

noncomputable def gradientMean (p : SGDProblem d n) (x : State d) :=
  uniformMean fun i ↦ ‖p.grad i x‖ ^ 2

noncomputable def wrGradient (p : SGDProblem d n) (T : ℕ) :=
  uniformMean fun w : WR n T ↦ gradientMean p (p.run p.beta⁻¹ (List.ofFn w))

noncomputable def worGradient (p : SGDProblem d n) (T : ℕ) :=
  uniformMean fun w : WOR n T ↦ gradientMean p (p.run p.beta⁻¹ (List.ofFn (fun i ↦ w i)))

theorem problem_radius (F : Fin n → Component d) {x : State d} (hn : 0 < n)
    (hb : 0 < β) (hx : ‖x‖^2 = R^2) : AtRadius (problem F x hn hb) β R := by
  exact ⟨rfl,(problem F x hn hb).noiseSq_zero_iff.mpr
    (fun i ↦ by simp [problem,(F i).stationary]),
    by simp [SGDProblem.radiusSq,problem,hx],rfl,fun i ↦ by simp [problem,(F i).zero]⟩

theorem GradientHistories.pass (h : GradientHistories T c) (ht : 0 < T) (hn : T ≤ n)
    (hb : 0 < β) (hr : 0 < R) (he : 4 ≤ c * ell T ^ 2) :
    ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
      (∀ w : Word n, w.Nodup → w.length = T →
        c/4 * β^2 * R^2 * ell T^2 / n ≤ gradientMean p (p.run β⁻¹ w)) ∧
      c/4 * β^2 * R^2 * ell T^2 / n ≤ worGradient p T := by
  obtain ⟨d,y,θ,hy,hx,hg⟩ := h n hn R hr
  obtain ⟨F,hF⟩ := hy.realize ht
  have hn' := ht.trans_le hn
  let p := problem F (y []) hn' hb
  have hw (w : Word n) (h1 : w.Nodup) (h2 : w.length = T) :
      c/4 * β^2 * R^2 * ell T^2 / n ≤ gradientMean p (p.run β⁻¹ w) := by
    have hh := hF.gradient_population hg w h1 h2
    rw [mul_div_cancel₀ _ (by positivity : (T:ℝ) ≠ 0),hx] at hh
    have hh' : c/4 * R^2 * ell T^2 ≤ ∑ i, ‖(F i).g (walk F (y []) w)‖^2 := by
      linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg R)]
    unfold p
    rw [problem_run,gradientMean,uniformMean,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [problem,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh' (sq_nonneg β))
  refine ⟨d,p,problem_radius F hn' hb hx,hw,?_⟩
  have : Nonempty (WOR n T) := ⟨Fin.castLEEmb hn⟩
  rw [worGradient,← uniformMean_const (Ω := WOR n T) (c/4 * β^2 * R^2 * ell T^2 / n)]
  exact uniformMean_mono fun w ↦ hw _ (List.nodup_ofFn.mpr w.injective) List.length_ofFn

theorem GradientHistories.independent (h : GradientHistories (T+1) c) (ht : 0 < T)
    (hn : T*(T+1) ≤ n) (hb : 0 < β) (hr : 0 < R) (hc : 0 < c) :
    ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
      c/4 * β^2 * R^2 * ell T^2 / T ≤ wrGradient p T := by
  have hn' : T+1 ≤ n := (Nat.le_mul_of_pos_left _ ht).trans hn
  have hn0 : 0 < n := by omega
  obtain ⟨d,y,θ,hy,hx,hg⟩ := h n hn' R hr
  obtain ⟨F,hF⟩ := hy.realize (by omega)
  let p := problem F (y []) hn0 hb
  let G := c * R^2 * ell (T+1)^2 / ((T+1:ℕ):ℝ)
  refine ⟨d,p,problem_radius F hn0 hb hx,?_⟩
  apply le_trans (b := β^2 * G * distinctProb n (T+1))
  · apply le_trans _ (mul_le_mul_of_nonneg_left (distinct_half ht hn)
      (by unfold G; positivity : 0 ≤ β^2 * G))
    have h1 : ell T ≤ ell (T+1) := by
      unfold ell
      push_cast
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 := pow_le_pow_left₀ (zero_le_one.trans (one_le_ell ht)) h1 2
    have hu : 1 ≤ (T:ℝ) := by exact_mod_cast ht
    unfold G
    rw [Nat.cast_succ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (ell T)),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) T)]
  apply distinct_query n T _ (fun w i ↦ ‖p.grad i (p.run β⁻¹ (List.ofFn w))‖^2)
  · exact fun _ _ ↦ sq_nonneg _
  intro w i hw hi
  have hv : Fresh (T+1) i (List.ofFn w) := ⟨hw,hi,by simp⟩
  have hh := hg i _ hv (by simp)
  have he : p.run β⁻¹ (List.ofFn w) = y (List.ofFn w) :=
    (problem_run F (y []) hn0 hb _).trans (hF.walk_eq _ hw (by simp))
  rw [he]
  change _ ≤ ‖β • (F i).g (y (List.ofFn w))‖^2
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,(hF i _ hv).1]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg β)

/-- For each sampling law the mean squared component gradient requires the
second power of the logarithm. The WOR statement holds for every ordering. -/
theorem gradient_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, ∀ β R : ℝ, 0 < β → 0 < R → ∀ n : ℕ,
      (T*(T+1) ≤ n → ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
        c * β^2 * R^2 * ell T^2 / T ≤ wrGradient p T) ∧
      (T ≤ n → ∃ d, ∃ p : SGDProblem d n, AtRadius p β R ∧
        (∀ w : Word n, w.Nodup → w.length = T →
          c * β^2 * R^2 * ell T^2 / n ≤ gradientMean p (p.run β⁻¹ w)) ∧
        c * β^2 * R^2 * ell T^2 / n ≤ worGradient p T) := by
  obtain ⟨c,hc,he⟩ := gradient_histories
  have ht : Tendsto (fun T : ℕ ↦ T+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),he,ht.eventually he,
    ell_tendsto.eventually (eventually_ge_atTop (4/c))] with T hT h h' hl
  have hu : 4 ≤ c * ell T ^ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hl.trans (le_self_pow₀ (one_le_ell hT) (by decide)))
  intro β R hβ hR n
  exact ⟨fun hn ↦ h'.independent hT hn hβ hR hc,fun hn ↦ h.pass hT hn hβ hR hu⟩

end LastIterate.Lower
