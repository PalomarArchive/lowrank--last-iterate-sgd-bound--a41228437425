module

public import LastIterate.Lower.GradientSharpness

/-!
# Sharp lower bounds at every sampling fraction

For at least half a pass, transfer the terminal heights through deletions.
For shorter prefixes, use every unused label as a fresh terminal query.
Both quantities are large for the same fixed finite family of losses.
-/

@[expose] public section

namespace LastIterate.Lower

open Filter Finset

variable {T n : ℕ} {R c a b : ℝ}

/-- Lower bounds for every ordering, at unit smoothness. -/
def EveryOrder (n T : ℕ) (R a b : ℝ) : Prop :=
  ∃ d, ∃ (F : Fin n → Component d) (x : State d), ‖x‖^2 = R^2 ∧
    ∀ w : Word n, w.Nodup → w.length = T →
      a / 8 / T ≤ uniformMean (fun i ↦ (F i).f (walk F x w)) ∧
      b / 8 / T ≤ uniformMean (fun i ↦ ‖(F i).g (walk F x w)‖^2)

theorem visited_mean (f : Fin n → ℝ) (ht : 0 < T) (hn : T ≤ n) (hm : n ≤ 2*T)
    (ha : 0 ≤ a) (h : a / 4 ≤ ∑ i, f i) : a / 8 / T ≤ uniformMean f := by
  have hn' := ht.trans_le hn
  have hm' : (n:ℝ) ≤ 2*T := by exact_mod_cast hm
  rw [uniformMean,Fintype.card_fin,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm' ha,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) T)]

theorem unused_mean (f : Fin n → ℝ) (w : Word n) (hw : w.Nodup) (hl : w.length = T)
    (ht : 0 < T) (hn : 2*T ≤ n) (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ i, i ∉ w → a / 4 / T ≤ f i) : a / 8 / T ≤ uniformMean f := by
  have hn' : 0 < n := by omega
  have hm : n ≤ 2 * w.toFinsetᶜ.card := by
    rw [card_compl,Fintype.card_fin,List.toFinset_card_of_nodup hw,hl]
    omega
  have hm' : (n:ℝ) ≤ 2 * w.toFinsetᶜ.card := by exact_mod_cast hm
  rw [uniformMean,Fintype.card_fin,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i ∈ w.toFinsetᶜ, a / 4 / T := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hm' ha]
    _ ≤ ∑ i ∈ w.toFinsetᶜ, f i :=
      sum_le_sum fun i hi ↦ h i (by simpa using hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ h0 i

theorem JointHistories.visited (h : JointHistories T c)
    (ht : 0 < T) (hn : T ≤ n) (hm : n ≤ 2*T) (hr : 0 < R)
    (he : 1 ≤ c * polylog T) (hg : 4 ≤ c * ell T ^ 2) :
    EveryOrder n T R (c * R^2 * polylog T) (c * R^2 * ell T^2) := by
  obtain ⟨d,y,θ,hy,hx,hh,hs⟩ := h n hn R hr
  obtain ⟨F,hF⟩ := hy.realize ht
  refine ⟨d,F,_,hx,?_⟩
  intro w hw hl
  have h1 : R^2 ≤ c * R^2 * polylog T := by
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg R)]
  have h2 : 4 * R^2 ≤ c * R^2 * ell T^2 := by
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg R)]
  constructor
  · apply visited_mean _ ht hn hm ((sq_nonneg _).trans h1)
    exact le_trans (by rw [hx]; linarith only [hh,h1,sq_nonneg R]) (hF.population w hw hl)
  · apply visited_mean _ ht hn hm ((by positivity : 0 ≤ 4 * R^2).trans h2)
    have hu := hF.gradient_population hs w hw hl
    rw [mul_div_cancel₀ _ (by positivity : (T:ℝ) ≠ 0),hx] at hu
    linarith only [h2,hu]

theorem next_query (ht : 0 < T) (ha : 0 ≤ a) (h : a ≤ 2 * ((T+1:ℕ):ℝ) * b) :
    a / 4 / T ≤ b := by
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have hb := nonneg_of_mul_nonneg_right (ha.trans h)
    (by positivity : 0 < 2 * ((T+1:ℕ):ℝ))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < T)]
  rw [Nat.cast_succ] at h
  linarith only [h,mul_le_mul_of_nonneg_right ht' hb]

theorem JointHistories.unused (h : JointHistories (T+1) c)
    (ht : 0 < T) (hn : 2*T ≤ n) (hr : 0 < R) (hc : 0 < c) (hp : 0 ≤ polylog T) :
    EveryOrder n T R (c * R^2 * polylog T) (c * R^2 * ell T^2) := by
  obtain ⟨d,y,θ,hy,hx,hh,hs⟩ := h n (by omega) R hr
  obtain ⟨F,hF⟩ := hy.realize (by omega)
  refine ⟨d,F,_,hx,?_⟩
  intro w hw hl
  rw [hF.walk_eq w hw (by omega)]
  have hv (i : Fin n) (hi : i ∉ w) : Fresh (T+1) i w := ⟨hw,hi,by omega⟩
  constructor
  · apply unused_mean _ w hw hl ht hn (by positivity) (fun i ↦ (F i).nonneg _)
    intro i hi
    rw [(hF i w (hv i hi)).2,hl]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply next_query ht (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left (polylog_next ht)
      (by positivity : 0 ≤ c * R^2)]
  · apply unused_mean _ w hw hl ht hn (by positivity) (fun _ ↦ sq_nonneg _)
    intro i hi
    rw [(hF i w (hv i hi)).1]
    apply le_trans _ (hs i w (hv i hi) (by omega))
    apply next_query ht (by positivity)
    rw [mul_assoc (2:ℝ),mul_div_cancel₀ _ (by positivity : ((T+1:ℕ):ℝ) ≠ 0)]
    have h1 : ell T ≤ ell (T+1) := by
      unfold ell
      push_cast
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 := pow_le_pow_left₀ (zero_le_one.trans (one_le_ell ht)) h1 2
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c * R^2),
      show 0 ≤ c * R^2 * ell (T+1)^2 by positivity]

end LastIterate.Lower
