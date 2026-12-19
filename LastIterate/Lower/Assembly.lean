module

public import LastIterate.Lower.Unused
public import LastIterate.Lower.Ramps
public import LastIterate.Lower.Rotations

/-!
# Assembly of the blocks

We use one shared coordinate of size `√p * u` for the `p` identical dummy slots.
All the comparisons below are finite sums on time and age indices. The test on the
directed cost only concerns the records and the shared coordinates. The allowance
for that test is proved from the unused-label block.
-/

@[expose] public section

namespace LastIterate.Lower

open Finset Real Filter

/-- The `signal` array does not include the fixed geometric floor. The `base`
height excludes the logarithmic contribution from unused labels. -/
structure Blocks (a b : ℕ) where
  pad : ℕ
  k : ℝ
  τ : ℝ
  q : ℝ
  signal : Fin a → Record.Array2
  clock : Fin b → ℕ → ℝ
  base : ℕ → ℝ

namespace Blocks

variable {a b n : ℕ} (B : Blocks a b)

noncomputable def left (n t : ℕ) : ℝ := (n:ℝ) + B.pad - t

noncomputable def slot (n t : ℕ) : ℝ := Unused.amp B.k (B.left n t)

noncomputable def age (i : Fin a) := Record.floorProfile (B.signal i) B.τ B.q

noncomputable def height (n t : ℕ) : ℝ := B.base t + 2 * B.k^2 * log (B.left n t)

noncomputable def profiles (n : ℕ) : Profiles (Fin (a+1)) (Fin (b+1)) where
  record := Fin.cases (Unused.slots (B.slot n)) (fun i ↦ Record.used (B.age i))
  shared := Fin.cases (fun t ↦ √(B.pad:ℝ) * B.slot n t) B.clock
  height := B.height n

noncomputable def clockCross (t s : ℕ) : ℝ :=
  ∑ i, (B.clock i t - B.clock i (t+1)) * B.clock i (s+1)

noncomputable def initial (n : ℕ) : ℝ :=
  (∑ i, B.clock i 0 ^ 2) + ((n:ℝ) + B.pad) * B.slot n 0 ^ 2

/-- Inner product at a query of depth `t+1` against another of depth `s+1`.
The unused-label block has been separated from the rest. -/
noncomputable def rest (n t s : ℕ) : ℝ :=
  B.clockCross t s + ∑ i, Record.product n (Record.used (B.age i)) t s

theorem flat (n : ℕ) : (B.profiles n).Flat n := by
  intro i t j _ hj
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · exact Unused.flat _ hj
  · exact Record.flat _ hj

theorem radius_eq (n : ℕ) : (B.profiles n).radius n = B.initial n := by
  rw [Profiles.radius, Fin.sum_univ_succ, Fin.sum_univ_succ
    (fun i : Fin (a+1) ↦ ∑ j : Fin n, (B.profiles n).record i 0 j.val ^ 2)]
  simp only [profiles, Fin.cases_zero, Fin.cases_succ, Record.used, Unused.slots, Nat.zero_le,
    ite_true, Nat.not_lt_zero, ite_false, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    initial, mul_pow, Real.sq_sqrt (Nat.cast_nonneg B.pad)]
  ring

theorem cross_eq {t s : ℕ} (ht : t < n) (hs : s < n) :
    (B.profiles n).cross n t s = B.rest n t s +
      (B.slot n t - B.slot n (t+1)) *
        (min (B.left n (t+1)) (B.left n (s+1)) * B.slot n (s+1)) := by
  change (∑ i, ((B.profiles n).shared i t - (B.profiles n).shared i (t+1)) *
    (B.profiles n).shared i (s+1)) +
    (∑ i, Record.product n ((B.profiles n).record i) t s) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ
    (fun i ↦ Record.product n ((B.profiles n).record i) t s)]
  have hh := Unused.product_pad ht hs (B.slot n) B.pad
  simp only [profiles, Fin.cases_zero, Fin.cases_succ, rest, clockCross, left]
  rw [← mul_sub, mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg B.pad)]
  linarith only [hh]

/-- The remaining finite cost after allocating the unused-label height. -/
noncomputable def residual (n t s : ℕ) : ℝ :=
  B.base (t+1) + (B.rest n t s - B.rest n t t) - B.base (s+1)

theorem gap_eq {t s : ℕ} (ht : t < n) (hs : s < n) :
    (B.profiles n).height (s+1) - (B.profiles n).height (t+1) -
      ((B.profiles n).cross n t s - (B.profiles n).cross n t t) =
    Unused.gap B.k (B.left n (t+1)) (B.left n (s+1)) - B.residual n t s := by
  rw [B.cross_eq ht hs, B.cross_eq ht ht, min_self]
  change B.height n (s+1) - B.height n (t+1) - _ = _
  have h : B.left n (t+1) + 1 = B.left n t := by unfold left; push_cast; ring
  unfold height slot Unused.gap Unused.diff residual
  rw [h]
  ring

/-- The rank comparisons and the allowance are uniform in the two depths. -/
noncomputable def allowance (n t s : ℕ) : ℝ :=
  if B.left n (t+1) ≤ B.left n (s+1) then
    B.k^2 * (log (B.left n (s+1)) - log (B.left n (t+1)))
  else B.k/8 * min 1 (log (B.left n (t+1)) - log (B.left n (s+1)))

/-- Elementary bounds for the padding, fixed floor and one-step variation. -/
structure Local (B : Blocks a b) (n : ℕ) : Prop where
  pad_pos : 0 < B.pad
  k_nonneg : 0 ≤ B.k
  k_small : B.k ≤ 1/64
  scale : B.k * log ((n:ℝ) + B.pad) ≤ 1/64
  τ_nonneg : 0 ≤ B.τ
  q_nonneg : 0 ≤ B.q
  q_le : B.q ≤ 1
  shape : ∀ i t, t < n → Record.Shape (B.signal i (t+1))
  slow : ∀ i t, t < n → ∀ j, |B.signal i t j - B.signal i (t+1) j| ≤
    B.τ * (1 - B.q)^2 * B.q^j / 2

variable {B}

theorem Local.left_ge (h : B.Local n) {t : ℕ} (ht : t ≤ n) : 1 ≤ B.left n t := by
  have hp : (1:ℝ) ≤ B.pad := by exact_mod_cast h.pad_pos
  have ht' : (t:ℝ) ≤ n := by exact_mod_cast ht
  unfold left
  linarith

theorem Local.slot_pos (h : B.Local n) {t : ℕ} (ht : t ≤ n) : 0 ≤ B.slot n t :=
  add_nonneg zero_le_one (mul_nonneg h.k_nonneg (log_nonneg (h.left_ge ht)))

theorem Local.slot_dec (h : B.Local n) {t : ℕ} (ht : t < n) :
    B.slot n (t+1) ≤ B.slot n t := by
  have hh := h.left_ge ht
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (log_le_log (by linarith : 0 < B.left n (t+1)) (by unfold left; push_cast; linarith))
    h.k_nonneg) _

theorem Local.age_shape (h : B.Local n) (i : Fin a) {t : ℕ} (ht : t < n) :
    Record.Shape (B.age i (t+1)) :=
  (h.shape i t ht).add ((Record.Shape.geometric h.q_nonneg h.q_le).mul h.τ_nonneg)

theorem Local.age_order (h : B.Local n) (i : Fin a) {t : ℕ} (ht : t < n) :
    (∀ j, 0 ≤ Record.delta (B.age i) t j) ∧ Antitone (Record.delta (B.age i) t) :=
  Record.floor_order h.τ_nonneg h.q_nonneg h.q_le (h.shape i t ht) (h.slow i t ht)

theorem Local.ordered [NeZero n] (h : B.Local n) : (B.profiles n).Ordered n n := by
  intro k t s ht hs
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · exact Unused.sorted (n := n) (h.slot_dec ht) (h.slot_pos hs)
  · exact Record.sorted (n := n) (h.age_shape i hs).nonneg (h.age_shape i hs).decreasing
      (h.age_order i ht).1 (h.age_order i ht).2

theorem Local.slack (h : B.Local n) {t s : ℕ} (ht : t < n) (hs : s < n) :
    B.allowance n t s ≤ Unused.gap B.k (B.left n (t+1)) (B.left n (s+1)) := by
  unfold allowance
  split
  · exact Unused.backward (h.left_ge ht) h.k_nonneg ‹_›
  · have hl := h.left_ge ht
    have he := log_le_log (by linarith : 0 < B.left n (t+1))
      (sub_le_self ((n:ℝ) + B.pad) (Nat.cast_nonneg (t+1)))
    exact Unused.forward (h.left_ge hs) (le_of_not_ge ‹_›) h.k_nonneg h.k_small
      ((mul_le_mul_of_nonneg_left he h.k_nonneg).trans h.scale)

/-- The right-hand side of the finite truncation inequality for each record. -/
noncomputable def cost (B : Blocks a b) (i : Fin a) (t s : ℕ) : ℝ :=
  -B.age i (t+1) 0 * (B.age i (s+1) 0 - B.age i (t+1) 0) +
    ∑ j ∈ range t, Record.delta (B.age i) t j * (B.age i (s+1) (j+1) - B.age i (t+1) (j+1))

theorem Local.residual_le (h : B.Local n) {t s : ℕ} (ht : t < n) (hs : s < n) :
    B.residual n t s ≤ B.base (t+1) - B.base (s+1) +
      (B.clockCross t s - B.clockCross t t) + ∑ i, B.cost i t s := by
  have hv :
      ∑ i, (Record.product n (Record.used (B.age i)) t s -
        Record.product n (Record.used (B.age i)) t t) ≤ ∑ i, B.cost i t s :=
    sum_le_sum fun i _ ↦ Record.product_le ht (h.age_shape i hs).nonneg (h.age_order i ht).1
  rw [sum_sub_distrib] at hv
  unfold residual rest
  linarith only [hv]

theorem Local.self_le (h : B.Local n) {t : ℕ} (ht : t < n) :
    B.clockCross t t - ∑ i, B.age i (t+1) 0 ^ 2 ≤ (B.profiles n).cross n t t := by
  rw [B.cross_eq ht ht, min_self]
  have hx := h.left_ge ht
  have hp := mul_nonneg (sub_nonneg.mpr (h.slot_dec ht))
    (mul_nonneg (zero_le_one.trans hx) (h.slot_pos ht))
  have hs : ∑ i, -(B.age i (t+1) 0)^2 ≤
      ∑ i, Record.product n (Record.used (B.age i)) t t :=
    sum_le_sum fun i _ ↦ Record.product_self_ge ht (h.age_shape i ht).nonneg (h.age_order i ht).1
  rw [sum_neg_distrib] at hs
  unfold rest
  linarith only [hs, hp]

/-- Finite scalar checks used in addition to shape and variation. -/
structure Estimates (B : Blocks a b) (n : ℕ) : Prop extends B.Local n where
  positive : ∀ t < n, 0 ≤ B.height n (t+1)
  against_zero : ∀ t < n, B.height n (t+1) ≤ B.clockCross t t - ∑ i, B.age i (t+1) 0 ^ 2
  comparisons : ∀ t < n, ∀ s < n, B.base (t+1) - B.base (s+1) +
    (B.clockCross t s - B.clockCross t t) + ∑ i, B.cost i t s ≤ B.allowance n t s

theorem Estimates.tests [NeZero n] (h : B.Estimates n) : (B.profiles n).Tests n n where
  flat := B.flat n
  ordered := h.toLocal.ordered
  nonneg := h.positive
  origin t ht := (h.against_zero t ht).trans (h.toLocal.self_le ht)
  directed t ht s hs := by
    have hle := (h.toLocal.residual_le ht hs).trans
      ((h.comparisons t ht s hs).trans (h.toLocal.slack ht hs))
    linarith only [B.gap_eq ht hs, hle]

theorem Local.initial_pos (h : B.Local n) : 0 < B.initial n := by
  have h1 : 1 ≤ B.slot n 0 :=
    le_add_of_nonneg_right (mul_nonneg h.k_nonneg (log_nonneg (h.left_ge (Nat.zero_le _))))
  have h2 : 0 < B.slot n 0 := zero_lt_one.trans_le h1
  have h3 := h.pad_pos
  unfold initial
  positivity

/-- A certificate for the concrete scale `m = stages n`. The parameters `ζ,D` must
be fixed independently of `n` for an asymptotic conclusion. -/
structure Certificate (B : Blocks a b) (n : ℕ) (ζ D : ℝ) (amp : ℕ → ℝ) : Prop
    extends B.Estimates n where
  radius : B.initial n ≤ D * n
  admissible : Ramps.Admissible amp
  fast : ∀ i < stages n, ((i:ℝ)+1) * (ζ * width (stages n)) ≤ amp (4 * stages n + i)
  finish : Ramps.value amp (5 * stages n) ≤ 2 * B.height n n

theorem Certificate.data {ζ D : ℝ} {amp : ℕ → ℝ}
    (h : B.Certificate n ζ D amp) (hn : 0 < n) (hz : 0 < ζ) : RampData n ζ D := by
  have hne : NeZero n := ⟨hn.ne'⟩
  have hd : 0 ≤ ζ * width (stages n) :=
    mul_nonneg hz.le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
  refine ⟨hne, a+1, b+1, B.profiles n, fun i ↦ Ramps.value amp (4 * stages n + i),
    h.toEstimates.tests, ?_, ?_, h.admissible.value_nonneg _, ?_, h.admissible.fast_steps hd h.fast⟩
  · rw [B.radius_eq]
    exact h.toLocal.initial_pos
  · rw [B.radius_eq]
    exact h.radius
  · dsimp only
    rw [show 4 * stages n + stages n = 5 * stages n by omega]
    exact h.finish

end Blocks

/-- Existence of a uniform family of scalar certificates. The theorem below
connects these certificates to the asymptotic lower bound. -/
def HasCertificates : Prop :=
  ∃ ζ D : ℝ, 0 < ζ ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (a b : ℕ) (B : Blocks a b) (amp : ℕ → ℝ), B.Certificate n ζ D amp

theorem HasCertificates.sharp (h : HasCertificates) : SharpWOR := by
  obtain ⟨ζ, D, hz, hD, hh⟩ := h
  apply RampFamily.sharp
  refine ⟨ζ, D, hz, hD, ?_⟩
  filter_upwards [hh, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  obtain ⟨a, b, B, amp, he⟩ := hn
  exact he.data hpos hz

theorem HasCertificates.no_power_saving (h : HasCertificates) {δ : ℝ} (hd : 0 < δ) :
    ¬ ImprovedWOR δ :=
  h.sharp.no_power_saving hd

end LastIterate.Lower
