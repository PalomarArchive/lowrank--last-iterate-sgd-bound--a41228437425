module

public import LastIterate.Lower.TerminalStep

/-!
# Transfer of squared gradient lower bounds from terminal queries
-/

@[expose] public section

namespace LastIterate.Lower

open Real Filter Finset

variable {T d n : ℕ} {y : Word n → State d} {θ : ℕ → ℝ}
  {F : Fin n → Component d} {G : ℝ}

def GradientHistories (T : ℕ) (c : ℝ) : Prop :=
  ∀ n : ℕ, T ≤ n → ∀ R : ℝ, 0 < R →
    ∃ (d : ℕ) (y : Word n → State d) (θ : ℕ → ℝ), Compatible T y θ ∧
      ‖y []‖^2 = R^2 ∧ TerminalStep T y (c * R^2 * ell T ^ 2 / T)

/-- One assignment has both a large terminal loss height and large terminal gradients. -/
def JointHistories (T : ℕ) (c : ℝ) : Prop :=
  ∀ n : ℕ, T ≤ n → ∀ R : ℝ, 0 < R →
    ∃ (d : ℕ) (y : Word n → State d) (θ : ℕ → ℝ), Compatible T y θ ∧
      ‖y []‖^2 = R^2 ∧ c * R^2 * polylog T ≤ T * θ T ∧
      TerminalStep T y (c * R^2 * ell T ^ 2 / T)

theorem joint_histories : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, JointHistories T c := by
  obtain ⟨p,hp,hk,hc⟩ := Construction.uniform_comparisons
  have hz := hp.late
  refine ⟨p.ζ^2 / (24 * 10^11 * 2000000000),by positivity,?_⟩
  filter_upwards [hc,Construction.eventually_mature hp.toValid,Gaussian.linear_margin_exists,
    Construction.terminal_height hp,polylog_tendsto.eventually (eventually_ge_atTop 0)]
    with T hT h hg hh hl
  intro n hn R hR
  obtain ⟨d,Y,hY⟩ := hg n
  have hy := h.common_compatible hp hk hT hn hY
  obtain ⟨h0,hr⟩ := h.common_radius hp hY
  let z := Construction.commonState p T Y
  let a := R / ‖z []‖
  have hv : 0 < ‖z []‖ := lt_of_le_of_ne (norm_nonneg _) (fun he ↦ by
    change 0 < ‖z []‖^2 at h0
    rw [← he] at h0; norm_num at h0)
  have he : a^2 * ‖z []‖^2 = R^2 := by unfold a; field_simp
  change ‖z []‖^2 ≤ 2000000000 * T at hr
  refine ⟨_,_,_,hy.rescale a,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]
  · rw [← he]
    have h1 := hh.trans (h.height_le_common le_rfl)
    linarith only [mul_le_mul_of_nonneg_right hr
      (by positivity : 0 ≤ p.ζ^2 * a^2 * polylog T),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (T:ℝ) * a^2)]
  intro i w hw hl
  apply le_trans _ ((h.terminal_step hp Y).rescale a i w hw hl)
  rw [← he,div_le_iff₀ (by exact_mod_cast h.pos : (0:ℝ)<T)]
  linarith only [mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ p.ζ^2 * a^2 * ell T ^ 2),
    show 0 ≤ (T:ℝ) * p.ζ^2 * a^2 * ell T ^ 2 by positivity]

theorem gradient_histories : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, GradientHistories T c := by
  obtain ⟨c,hc,h⟩ := joint_histories
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with T hT
  intro n hn R hR
  obtain ⟨d,y,θ,hy,hx,_,hg⟩ := hT n hn R hR
  exact ⟨d,y,θ,hy,hx,hg⟩

theorem Realizes.gradient_population (h : Realizes T y θ F) (hg : TerminalStep T y G)
    (w : Word n) (hw : w.Nodup) (hl : w.length = T) :
    T * G / 2 - ‖y []‖ ^ 2 ≤ ∑ i, ‖(F i).g (walk F (y []) w)‖ ^ 2 := by
  let x := walk F (y []) w
  let D := fun i ↦ ‖x - walk F (y []) (w.erase i)‖ ^ 2
  have hD : ∑ i ∈ w.toFinset, D i ≤ ‖y []‖ ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (deletion_energy F (y []) w hw)
  have hi (i : Fin n) (hi : i ∈ w.toFinset) : G / 2 ≤ ‖(F i).g x‖^2 + D i := by
    have hm := List.mem_toFinset.mp hi
    have hp := List.length_pos_of_mem hm
    have he := List.length_erase_of_mem hm
    have hv : Fresh T i (w.erase i) := ⟨hw.erase _, hw.not_mem_erase, by omega⟩
    have hh := hg i _ hv (by omega)
    rw [← (h i _ hv).1, ← h.walk_eq _ hv.1 hv.2.2.le] at hh
    let z := walk F (y []) (w.erase i)
    have hb : ‖(F i).g z‖ ≤ ‖(F i).g x‖ + ‖x-z‖ := by
      linarith only [norm_sub_le ((F i).g x) ((F i).g z),
        (F i).smooth x z,norm_sub_norm_le ((F i).g z) ((F i).g x),
        norm_sub_rev ((F i).g z) ((F i).g x)]
    change G / 2 ≤ ‖(F i).g x‖^2 + ‖x-z‖^2
    change G ≤ ‖(F i).g z‖^2 at hh
    linarith only [hh,pow_le_pow_left₀ (norm_nonneg _) hb 2,sq_nonneg (‖(F i).g x‖ - ‖x-z‖)]
  have hs := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup hw,hl,sum_add_distrib] at hs
  have hsub : ∑ i ∈ w.toFinset, ‖(F i).g x‖^2 ≤ ∑ i, ‖(F i).g x‖^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ sq_nonneg _)
  change _ ≤ ∑ i, ‖(F i).g x‖^2
  linarith only [hs,hsub,hD]

end LastIterate.Lower
