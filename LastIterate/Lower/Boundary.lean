module

public import LastIterate.Lower.Cutoff
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Reducing early targets to two endpoints

With the source fixed, the cost is affine in the target's remaining time above
the first cutoff. Its allowance is concave there. Therefore only the first query
and the cutoff query need to be checked against each later source.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Filter Finset

variable {n t s u : ℕ} {p : Params}

theorem affine_log {a x b c m k : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b)
    (hk : 0 ≤ k) (hl : c + m*a ≤ k*log a) (hr : c + m*b ≤ k*log b) :
    c + m*x ≤ k*log x := by
  have hh : x ∈ segment ℝ a b := by rw [segment_eq_Icc (hx.trans hb)]; exact ⟨hx, hb⟩
  obtain ⟨u, v, hu, hv, huv, he⟩ := hh
  have hy := strictConcaveOn_log_Ioi.concaveOn.2
    (show a ∈ Set.Ioi (0:ℝ) from ha) (show b ∈ Set.Ioi (0:ℝ) from (ha.trans_le hx).trans_le hb)
    hu hv huv
  rw [he] at hy
  simp only [smul_eq_mul] at he hy
  linarith only [mul_le_mul_of_nonneg_left hy hk, mul_le_mul_of_nonneg_left hl hu,
    mul_le_mul_of_nonneg_left hr hv, congrArg (fun z ↦ z*c) huv, congrArg (fun z ↦ m*z) he]

theorem Mature.clock_target (h : Mature p n) (t : ℕ) (hs : s ≤ cutoff n) (hu : u ≤ cutoff n) :
    (data p n).clockCross t s - (data p n).clockCross t u =
      decrement n (t+1) * (scalar n (s+1) - scalar n (u+1)) := by
  have hx := h.before hs
  have hy := h.before hu
  obtain ⟨_, hc, hm⟩ := h.off_initial (hs.trans_lt h.cutoff_lt) hx
  obtain ⟨_, hc', hm'⟩ := h.off_initial (hu.trans_lt h.cutoff_lt) hy
  have he (j : Fin (dim n)) : earlyClock p n (s+1) j = earlyClock p n (u+1) j := by
    rw [earlyClock, earlyClock, min_eq_right hx, min_eq_right hy]
  have hl (j : Fin (dim n)) : lateClock p n (s+1) j = lateClock p n (u+1) j := by
    rw [lateClock, lateClock, min_eq_right hm, min_eq_right hm']
  have hw (i : Fin (count n)) (b : Bool) : plane p n (s+1) i b = plane p n (u+1) i b := by
    simp [plane, radiusFactor, hc, hc']
  have eq (q : ℕ) : (data p n).clockCross t q =
      ∑ i, (clocks p n t i - clocks p n (t+1) i) * clocks p n (q+1) i :=
    (Fintype.equivFin (Axis n)).symm.sum_comp (fun j ↦
      (clocks p n t j - clocks p n (t+1) j) * clocks p n (q+1) j)
  rw [eq, eq]
  simp only [Axis, Fintype.sum_sum_type, clocks, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    he, hl, hw, scalar_step, add_sub_add_right_eq_sub, mul_sub]

noncomputable def slope (n t : ℕ) := decrement n (t+1) / √(N n) - 1 / N n

theorem Mature.defect_target (h : Mature p n) (t : ℕ) (hs : s ≤ cutoff n)
    (hu : u ≤ cutoff n) :
    defect p n t s - defect p n t u = slope n t * (r n (s+1) - r n (u+1)) := by
  have hs' := hs.trans_lt h.cutoff_lt
  have hu' := hu.trans_lt h.cutoff_lt
  have hx := h.before hs
  have hy := h.before hu
  have he (i : Fin (count n + 3)) : (data p n).cost i t s = (data p n).cost i t u := by
    rw [Blocks.cost, Blocks.cost, h.age_initial hs' hu' hx hy i]
  have hh := h.clock_target t hs hu
  rw [h.scalar_initial hx, h.scalar_initial hy] at hh
  simp only [defect, he, h.base_initial hs' hx, h.base_initial hu' hy, slope, r]
  simp only [Nat.cast_succ] at hh ⊢
  ring_nf at hh ⊢
  linarith only [hh]

theorem allowance_backward (p : Params) (hst : s ≤ t) :
    (data p n).allowance n t s = (data p n).k ^ 2 *
      (log (r n (s+1)) - log (r n (t+1))) := by
  have hd (j : ℕ) : (data p n).left n j = r n j := by simp [Blocks.left, data, r, N]
  rw [Blocks.allowance, hd, hd, ite_eq_left (time_antitone n (Nat.succ_le_succ hst))]

theorem Mature.cut_target (h : Mature p n) (ht : cutoff n ≤ t) (hs : s ≤ cutoff n)
    (hc : defect p n t (cutoff n) ≤ (data p n).allowance n t (cutoff n))
    (h0 : defect p n t 0 ≤ (data p n).allowance n t 0) :
    defect p n t s ≤ (data p n).allowance n t s := by
  let k := (data p n).k^2
  let c := defect p n t (cutoff n) - slope n t * r n (cutoff n+1) + k * log (r n (t+1))
  have hh (j : ℕ) (hj : j ≤ cutoff n) :
      defect p n t j ≤ (data p n).allowance n t j ↔
        c + slope n t * r n (j+1) ≤ k * log (r n (j+1)) := by
    rw [allowance_backward _ (hj.trans ht)]
    have he := h.defect_target t hj le_rfl
    unfold c k
    constructor <;> intro he' <;> linarith only [he, he']
  exact (hh _ hs).mpr (affine_log (zero_lt_one.trans_le (r_ge h.pos h.cutoff_lt))
    (time_antitone n (Nat.succ_le_succ hs))
    (time_antitone n (Nat.succ_le_succ (Nat.zero_le s))) (sq_nonneg _)
    ((hh _ le_rfl).mp hc) ((hh _ (Nat.zero_le _)).mp h0))

theorem slope_zero (ht : threshold n < r n (t+1)) : slope n t = 0 := by
  unfold threshold at ht
  rw [slope, decrement, ite_eq_right ht.not_ge, add_zero,
    show 1 / √(N n:ℝ) / √(N n:ℝ) = (1 / √(N n:ℝ))^2 by ring,
    div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), sub_self]

/-- Up to the change in the scalar decrement, the left endpoint is redundant. -/
theorem Mature.cut_only (h : Mature p n) (ht : cutoff n ≤ t)
    (hd : threshold n < r n (t+1)) (hs : s ≤ cutoff n)
    (hc : defect p n t (cutoff n) ≤ (data p n).allowance n t (cutoff n)) :
    defect p n t s ≤ (data p n).allowance n t s := by
  have he := h.defect_target t hs le_rfl
  rw [slope_zero hd, zero_mul, sub_eq_zero] at he
  rw [he]
  refine hc.trans ?_
  rw [allowance_backward _ ht, allowance_backward _ (hs.trans ht)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (Real.log_le_log (zero_lt_one.trans_le (r_ge h.pos h.cutoff_lt))
      (time_antitone n (Nat.succ_le_succ hs))) le_rfl) (sq_nonneg _)

/-- Only pairs in the final interval and comparisons against the initial
query after the change in the scalar decrement are needed. -/
def TailComparisons (p : Params) (n : ℕ) : Prop :=
  ∀ t < n, cutoff n ≤ t → ∀ s < n,
    (cutoff n ≤ s ∨ (s = 0 ∧ r n (t+1) ≤ threshold n)) → t ≠ s →
      defect p n t s ≤ (data p n).allowance n t s

theorem Mature.of_tail (h : Mature p n) (hp : Allowed p) (ha : TailComparisons p n) :
    Comparisons p n := by
  intro t ht s hs hne
  have hc := h.cutoff_lt
  rcases le_or_gt t (cutoff n) with hl | hl
  · rcases le_or_gt s (cutoff n) with hu | hu
    · rw [h.defect_initial ht hs (h.before hl) (h.before hu)]
      exact h.allowance_nonneg ht hs
    exact h.cut_source hp hl hs hu (ha _ hc le_rfl s hs (Or.inl hu.le) hu.ne)
  rcases le_or_gt s (cutoff n) with hu | hu
  · have hb := ha t ht hl.le _ hc (Or.inl le_rfl) hl.ne'
    rcases le_or_gt (r n (t+1)) (threshold n) with hd | hd
    · exact h.cut_target hl.le hu hb (ha t ht hl.le 0 h.pos (Or.inr ⟨rfl, hd⟩) (by omega))
    exact h.cut_only hl.le hd hu hb
  exact ha t ht hl.le s hs (Or.inl hu.le) hne

/-- Uniform tail comparisons for the explicit profiles. The same constants
must work for every pair, eventually in the horizon. -/
def TailFamily : Prop :=
  ∃ p : Params, Allowed p ∧ 0 ≤ p.K ∧ ∀ᶠ n : ℕ in atTop, TailComparisons p n

theorem TailFamily.uniform (h : TailFamily) : UniformComparisons := by
  obtain ⟨p,hp,hk,hh⟩ := h
  refine ⟨p,hp,hk,?_⟩
  filter_upwards [eventually_mature hp.toValid,hh] with n he ha
  exact he.of_tail hp ha

theorem TailFamily.sharp (h : TailFamily) : SharpWR ∧ SharpWOR :=
  h.uniform.sharp

theorem TailFamily.no_power_saving (h : TailFamily) {δ : ℝ} (hd : 0 < δ) :
    ¬ ImprovedWR δ ∧ ¬ ImprovedWOR δ :=
  h.uniform.no_power_saving hd

end LastIterate.Lower.Construction
