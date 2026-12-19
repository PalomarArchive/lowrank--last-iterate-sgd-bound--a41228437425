module

public import LastIterate.Lower.Buffer

/-!
# One directed comparison for both sampling laws

The ordinary records have the same scalar cross products on every alphabet
with at least as many letters as steps. The independent construction replaces
the unused-label coordinates by a Gaussian block and an extra scalar coordinate.
-/

@[expose] public section

namespace LastIterate.Lower

open Real Finset Filter
open scoped RealInnerProductSpace

namespace Blocks

variable {a b n m : ℕ} (B : Blocks a b)

/-- All components other than the unused-label coordinates. -/
noncomputable def core : Profiles (Fin a) (Fin b) where
  record i := Record.used (B.age i)
  shared := B.clock
  height := B.base

theorem core_flat (n : ℕ) : B.core.Flat n :=
  fun _ _ _ _ hj ↦ Record.flat _ hj

theorem core_radius (m : ℕ) :
    B.core.radius m = ∑ i, B.clock i 0 ^ 2 := by
  simp [Profiles.radius, core, Record.used]

theorem core_cross {t : ℕ} (ht : t < n) (hm : n ≤ m) (s : ℕ) :
    B.core.cross m t s = B.rest n t s := by
  change B.clockCross t s + (∑ i, Record.product m (Record.used (B.age i)) t s) = _
  unfold rest
  simp only [Record.product_eq ht, Record.product_eq (ht.trans_le hm)]

variable {B} {w v : Word m} {i : Fin m}

theorem Local.core_ordered [NeZero m] (h : B.Local n) : B.core.Ordered m n :=
  fun j _ _ ht hs ↦ Record.sorted (n := m) (h.age_shape j hs).nonneg
    (h.age_shape j hs).decreasing (h.age_order j ht).1 (h.age_order j ht).2

theorem Estimates.core_self (h : B.Estimates n) (hm : n ≤ m) (hw : Fresh n i w) :
    B.height n (w.length+1) ≤ selfProduct B.core.state i w := by
  rw [selfProduct, B.core.self_eq (B.core_flat n) hw, B.core_cross hw.2.2 hm]
  apply (h.against_zero _ hw.2.2).trans
  have hs : ∑ j, -(B.age j (w.length+1) 0)^2 ≤
      ∑ j, Record.product n (Record.used (B.age j)) w.length w.length :=
    sum_le_sum fun j _ ↦ Record.product_self_ge hw.2.2 (h.toLocal.age_shape j hw.2.2).nonneg
      (h.toLocal.age_order j hw.2.2).1
  rw [sum_neg_distrib] at hs
  rw [sub_eq_add_neg]
  exact add_le_add_right hs _

theorem Estimates.core_directed (h : B.Estimates n) (hm : n ≤ m) (hw : Fresh n i w)
    (hv : Fresh n i v) :
    B.base (w.length+1) + directedProduct B.core.state i w v ≤
      B.base (v.length+1) + B.allowance n w.length v.length := by
  let : NeZero m := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  have he := B.core.cross_le (B.core_flat n) h.toLocal.core_ordered hw hv
  rw [B.core_cross hw.2.2 hm] at he
  rw [directedProduct, inner_sub_right, B.core.self_eq (B.core_flat n) hw, B.core_cross hw.2.2 hm]
  have hh := (h.toLocal.residual_le hw.2.2 hv.2.2).trans (h.comparisons _ hw.2.2 _ hv.2.2)
  unfold residual at hh
  linarith only [he, hh]

end Blocks

namespace Construction

open Gaussian

variable {n m d : ℕ} {p : Params}

noncomputable def commonState (p : Params) (n : ℕ) (Y : Word m → State d) (w : Word m) :=
  join ((data p n).core.state w) (adjusted n Y w)

noncomputable def commonHeight (p : Params) (n t : ℕ) :=
  (data p n).base t + extra n t

theorem Mature.height_le_common (h : Mature p n) {t : ℕ} (ht : t ≤ n) :
    (data p n).height n t ≤ commonHeight p n t := by
  have hh := div_nonneg (zero_le_one.trans (r_ge h.pos ht)) (Nat.cast_nonneg (α := ℝ) (N n))
  rw [commonHeight, Blocks.height, extra]
  linarith only [h.log_bonus ht, hh]

theorem Mature.common_compatible (h : Mature p n) (hp : Allowed p) (hk : 0 ≤ p.K)
    (hc : Comparisons p n) (hm : n ≤ m) {Y : Word m → State d} (hy : LinearMargin n Y) :
    Compatible n (commonState p n Y) (commonHeight p n) := by
  have he := (h.certificate hp hk hc).toEstimates
  constructor
  · intro i w hw
    exact (he.positive _ hw.2.2).trans (h.height_le_common hw.2.2)
  · intro i w hw
    change commonHeight p n (w.length+1) ≤ selfProduct (commonState p n Y) i w
    unfold commonState commonHeight
    rw [self_join]
    have h1 := he.core_self hm hw
    rw [Blocks.height] at h1
    have h2 := mul_nonneg (by positivity : 0 ≤ 2 * (data p n).k^2)
      (Real.log_nonneg (he.toLocal.left_ge hw.2.2))
    linarith only [h1, h2, adjusted_self h.pos hy hw]
  intro i w v hw hv
  change commonHeight p n (w.length+1) + directedProduct (commonState p n Y) i w v ≤ _
  unfold commonState commonHeight
  rw [directed_join]
  linarith only [he.core_directed hm hw hv, h.adjusted_pair hy hw hv]

theorem Mature.common_radius (h : Mature p n) (hp : Allowed p)
    {Y : Word m → State d} (hy : LinearMargin n Y) :
    0 < ‖commonState p n Y []‖^2 ∧ ‖commonState p n Y []‖^2 ≤ 2000000000 * n := by
  have hn := h.pos
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right _ _)
  have hu : (N n:ℝ) ≤ 2 * n := by
    exact_mod_cast (show N n ≤ 2*n by have := pad_le hn; unfold N; omega)
  rw [commonState, adjusted, join_norm, join_norm, line_norm h.pos,
    Profiles.radius_eq, Blocks.core_radius]
  constructor
  · positivity
  linarith only [initial_clocks h.horizon h.many hp.toBounded, hy.initial, hu,
    Nat.cast_nonneg (α := ℝ) n]

end Construction

end LastIterate.Lower
