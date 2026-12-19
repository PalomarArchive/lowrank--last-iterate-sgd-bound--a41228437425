module

public import LastIterate.Lower.Mass

/-!
# Reduction of full-pass sharpness to a two-depth inequality

All entries in the directed comparison are fixed scalar functions of the
parameters, horizon and two step indices. In particular no existence of convex
functions, gradient oracle or choice of loss values occurs in this hypothesis.
The uniform comparison is proved in `Sharpness.lean`.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Filter Finset

/-- The excess of the source supporting plane at the target depth, after
separating the unused-label block and extending the shorter record by zeros. -/
noncomputable def defect (p : Params) (n t s : ℕ) : ℝ :=
  let b := data p n
  b.base (t+1) - b.base (s+1) +
    (b.clockCross t s - b.clockCross t t) + ∑ i, b.cost i t s

theorem defect_self (p : Params) (n t : ℕ) : defect p n t t = 0 := by
  simp [defect, Blocks.cost]

theorem allowance_self (p : Params) (n t : ℕ) : (data p n).allowance n t t = 0 := by
  simp [Blocks.allowance]

/-- A finite family of directed scalar comparisons. Both orientations matter. -/
def Comparisons (p : Params) (n : ℕ) : Prop :=
  ∀ t < n, ∀ s < n, t ≠ s → defect p n t s ≤ (data p n).allowance n t s

/-- The uniform comparison. Constants must work for all sufficiently
large horizons, with no dependence on the two depths. -/
def UniformComparisons : Prop :=
  ∃ p : Params, Allowed p ∧ 0 ≤ p.K ∧ ∀ᶠ n : ℕ in atTop, Comparisons p n

variable {p : Params} {n : ℕ}

theorem Mature.certificate (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K)
    (hc : Comparisons p n) : (data p n).Certificate n p.ζ 236 (amp p n) where
  toLocal := local_of_slowChange hp.toValid h.horizon h.many (h.slowChange hp h.wide)
  positive _ ht := h.positive hp ht
  against_zero _ ht := h.against_zero hp hk ht
  comparisons t ht s hs := by
    change defect p n t s ≤ _
    by_cases he : t = s
    · rw [he, defect_self, allowance_self]
    exact hc t ht s hs he
  radius := initial_bound h.horizon h.many hp.toBounded
  admissible := h.admissible
  fast i _ := h.fast_lower i
  finish := h.finish hp

/-- At each horizon the sole two-depth hypothesis suffices for exact realization
on every history of distinct labels. -/
theorem Mature.compatible (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K)
    (hc : Comparisons p n) :
    Compatible n (((data p n).profiles n).state (n := n)) ((data p n).height n) := by
  let : NeZero n := ⟨h.pos.ne'⟩
  exact Profiles.compatible _ (h.certificate hp hk hc).toEstimates.tests

theorem UniformComparisons.certificates (h : UniformComparisons) : HasCertificates := by
  obtain ⟨p, hp, hk, he⟩ := h
  refine ⟨p.ζ, 236, hp.late, by norm_num, ?_⟩
  filter_upwards [eventually_mature hp.toValid, he] with n hm hc
  exact ⟨_, _, data p n, amp p n, hm.certificate hp hk hc⟩

theorem sharp_of_comparisons (h : UniformComparisons) : SharpWOR :=
  h.certificates.sharp

theorem no_power_saving_of_comparisons (h : UniformComparisons) {δ : ℝ} (hd : 0 < δ) :
    ¬ ImprovedWOR δ :=
  (sharp_of_comparisons h).no_power_saving hd

end LastIterate.Lower.Construction
