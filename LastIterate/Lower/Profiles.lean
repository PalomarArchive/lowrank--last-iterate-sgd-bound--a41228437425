module

public import LastIterate.Lower.Transfer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.Order.Rearrangement

/-!
# Simultaneous comparisons by age

A label's rank after a step is obtained by moving the new label to the front.
Unused labels occupy the final ranks. Each record can use its own monotonicity
direction. The remaining coordinates depend only on time. This reduces all pairs of
histories to a finite collection of scalar comparisons between depths.
-/

@[expose] public section

namespace LastIterate.Lower

open Finset
open scoped RealInnerProductSpace

variable {n T : ℕ}

/-- Newest label first, with unused labels in their initial relative order. -/
def ranks (w : Word n) : Equiv.Perm (Fin n) :=
  w.foldl (fun p i ↦ p.trans (Fin.cycleRange (p i))) (Equiv.refl _)

theorem ranks_append (w : Word n) (i j : Fin n) :
    ranks (w ++ [i]) j = Fin.cycleRange (ranks w i) (ranks w j) := by
  simp [ranks, List.foldl_append]

theorem unused_rank (w : Word n) (hw : w.Nodup) (j : Fin n) (hj : j ∉ w) :
    w.length ≤ (ranks w j).val := by
  induction w using List.reverseRecOn generalizing j with
  | nil => exact Nat.zero_le _
  | append_singleton w i ih =>
    obtain ⟨hw, _, hd⟩ := List.nodup_append.mp hw
    have hi : i ∉ w := fun h ↦ hd _ h _ (by simp) rfl
    simp only [List.mem_append, List.mem_singleton, not_or] at hj
    have h1 := ih hw _ hj.1
    have h2 := ih hw _ hi
    have hne : ranks w j ≠ ranks w i := fun h ↦ hj.2 ((ranks w).injective h)
    rw [ranks_append, List.length_append, List.length_singleton]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Fin.coe_cycleRange_of_lt h]
      omega
    · rw [Fin.cycleRange_of_gt h]
      omega

/-- A profile at step count `t` and rank `j`, including the value on unused labels
for `j ≥ t`. The second array describes coordinates shared by all words of equal length. -/
structure Profiles (K A : Type) where
  record : K → ℕ → ℕ → ℝ
  shared : A → ℕ → ℝ
  height : ℕ → ℝ

namespace Profiles

variable {K A : Type} (P : Profiles K A)

/-- Rank-space difference for the update from length `t` to length `t+1`. -/
noncomputable def update (k : K) (t j : ℕ) : ℝ :=
  P.record k t (if j = 0 then t else j - 1) - P.record k (t + 1) j

def Flat (T : ℕ) : Prop :=
  ∀ k t j, t < T → t ≤ j → P.record k t j = P.record k t t

theorem record_step (h : P.Flat T) (k : K) {i : Fin n} {w : Word n}
    (hw : Fresh T i w) (j : Fin n) :
    P.record k w.length (ranks w j).val -
        P.record k (w.length + 1) (ranks (w ++ [i]) j).val =
      P.update k w.length (ranks (w ++ [i]) j).val := by
  rw [update, ranks_append]
  have hi := unused_rank w hw.1 i hw.2.1
  rcases lt_trichotomy (ranks w j) (ranks w i) with hlt | he | hgt
  · rw [Fin.coe_cycleRange_of_lt hlt]
    simp
  · rw [he, Fin.coe_cycleRange_of_le (le_refl _), ite_eq_left rfl, ite_eq_left rfl,
      h k _ _ hw.2.2 hi]
  · rw [Fin.cycleRange_of_gt hgt, ite_eq_right (by omega : (ranks w j).val ≠ 0),
      h k _ (ranks w j).val hw.2.2 (by omega), h k _ ((ranks w j).val - 1) hw.2.2 (by omega)]

variable [Fintype K] [Fintype A]

abbrev Coords (n : ℕ) (K A : Type) := A ⊕ K × Fin n

/-- Concrete Euclidean state, with one copy of the label space per record. -/
noncomputable def state (w : Word n) : State (Fintype.card (Coords n K A)) :=
  WithLp.toLp 2 (fun j ↦ Sum.elim (fun a ↦ P.shared a w.length)
    (fun p : K × Fin n ↦ P.record p.1 w.length (ranks w p.2).val)
    ((Fintype.equivFin (Coords n K A)).symm j))

theorem inner_state (w v : Word n) :
    ⟪P.state w, P.state v⟫ =
      (∑ a, P.shared a w.length * P.shared a v.length) +
      ∑ k, ∑ i : Fin n, P.record k w.length (ranks w i).val *
        P.record k v.length (ranks v i).val := by
  let f := fun u : Word n ↦ Sum.elim (fun a ↦ P.shared a u.length)
    (fun p : K × Fin n ↦ P.record p.1 u.length (ranks u p.2).val)
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  exact ((Fintype.equivFin (Coords n K A)).symm.sum_comp
    (fun j ↦ f w j * f v j)).trans (by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      rfl)

/-- The aligned cross product for a source query after `t` steps and a target after
`s` steps. Both histories are then extended by the same last label. -/
noncomputable def cross (n t s : ℕ) : ℝ :=
  (∑ a, (P.shared a t - P.shared a (t + 1)) * P.shared a (s + 1)) +
    ∑ k, ∑ j : Fin n, P.update k t j.val * P.record k (s + 1) j.val

noncomputable def radius (n : ℕ) : ℝ :=
  (∑ a, P.shared a 0 ^ 2) + ∑ k, ∑ j : Fin n, P.record k 0 j.val ^ 2

theorem radius_eq (n : ℕ) : ‖P.state ([] : Word n)‖ ^ 2 = P.radius n := by
  rw [← real_inner_self_eq_norm_sq, inner_state]
  simp [radius, ranks, sq]

variable [NeZero n]

/-- Monotonicity is only required away from the last label. -/
def Ordered (n : ℕ) [NeZero n] (T : ℕ) : Prop :=
  ∀ k t s, t < T → s < T →
    MonovaryOn (fun j : Fin n ↦ P.update k t j.val)
      (fun j ↦ P.record k (s + 1) j.val) (↑(univ.erase (0 : Fin n)) : Set (Fin n))

private theorem reorder (f g : Fin n → ℝ) (p q : Equiv.Perm (Fin n)) (i : Fin n)
    (hp : p i = 0) (hq : q i = 0)
    (h : MonovaryOn f g (↑(univ.erase (0 : Fin n)) : Set (Fin n))) :
    ∑ j, f (p j) * g (q j) ≤ ∑ j, f j * g j := by
  let σ := p.symm.trans q
  have hs : σ 0 = 0 := by simp [σ, p.symm_apply_eq.mpr hp.symm, hq]
  have he : {j | σ j ≠ j} ⊆ (↑(univ.erase (0 : Fin n)) : Set (Fin n)) := by
    intro j hj
    simp only [mem_coe, mem_erase, mem_univ, and_true]
    exact fun hh ↦ hj (hh.symm ▸ hs)
  have hr := h.sum_mul_comp_perm_le_sum_mul (σ := σ) he
  have heq : ∑ j, f (p j) * g (q j) = ∑ j, f j * g (σ j) := by
    simpa [σ] using Equiv.sum_comp p (fun j ↦ f j * g (σ j))
  rw [heq, ← add_sum_erase univ _ (mem_univ (0 : Fin n)),
    ← add_sum_erase univ (fun j ↦ f j * g j) (mem_univ (0 : Fin n)), hs]
  exact add_le_add_right hr _

omit [NeZero n] in
private theorem expand (hf : P.Flat T) {i : Fin n} {w : Word n}
    (hw : Fresh T i w) (v : Word n) :
    ⟪P.state w - P.state (w ++ [i]), P.state (v ++ [i])⟫ =
      (∑ a, (P.shared a w.length - P.shared a (w.length + 1)) * P.shared a (v.length + 1)) +
      ∑ k, ∑ j : Fin n, P.update k w.length (ranks (w ++ [i]) j).val *
        P.record k (v.length + 1) (ranks (v ++ [i]) j).val := by
  rw [inner_sub_left, inner_state, inner_state, add_sub_add_comm, ← sum_sub_distrib,
    ← sum_sub_distrib]
  simp only [List.length_append, List.length_singleton, ← sum_sub_distrib, ← sub_mul,
    P.record_step hf _ hw]

omit [NeZero n] in
theorem self_eq (hf : P.Flat T) {i : Fin n} {w : Word n} (hw : Fresh T i w) :
    ⟪P.state w - P.state (w ++ [i]), P.state (w ++ [i])⟫ = P.cross n w.length w.length := by
  rw [P.expand hf hw w, cross]
  congr 1
  exact sum_congr rfl fun k _ ↦ Equiv.sum_comp (ranks (w ++ [i]))
    (fun j ↦ P.update k w.length j.val * P.record k (w.length + 1) j.val)

theorem cross_le (hf : P.Flat T) (ho : P.Ordered n T) {i : Fin n} {w v : Word n}
    (hw : Fresh T i w) (hv : Fresh T i v) :
    ⟪P.state w - P.state (w ++ [i]), P.state (v ++ [i])⟫ ≤ P.cross n w.length v.length := by
  rw [P.expand hf hw v, cross]
  refine add_le_add_right (sum_le_sum fun k _ ↦ ?_) _
  exact reorder _ _ (ranks (w ++ [i])) (ranks (v ++ [i])) i
    (by rw [ranks_append, Fin.cycleRange_self]) (by rw [ranks_append, Fin.cycleRange_self])
    (ho k _ _ hw.2.2 hv.2.2)

/-- Only the time and rank variables occur in these tests. No hypotheses refer to
states of SGD, a sampling law, gradients, or convex functions. -/
structure Tests (P : Profiles K A) (n : ℕ) [NeZero n] (T : ℕ) : Prop where
  flat : P.Flat T
  ordered : P.Ordered n T
  nonneg : ∀ t < T, 0 ≤ P.height (t + 1)
  origin : ∀ t < T, P.height (t + 1) ≤ P.cross n t t
  directed : ∀ t < T, ∀ s < T, P.height (t + 1) + (P.cross n t s - P.cross n t t) ≤
    P.height (s + 1)

theorem compatible (h : P.Tests n T) :
    Compatible T (P.state (n := n)) P.height where
  nonneg _ _ hw := h.nonneg _ hw.2.2
  origin _ _ hw := (h.origin _ hw.2.2).trans_eq (P.self_eq h.flat hw).symm
  pair i w v hw hv := by
    rw [inner_sub_right, P.self_eq h.flat hw]
    exact (add_le_add_right (sub_le_sub (P.cross_le h.flat h.ordered hw hv) le_rfl) _).trans
      (h.directed _ hw.2.2 _ hv.2.2)

theorem achieves (h : P.Tests n T) (hT : 0 < T) (hTn : T ≤ n) {β c : ℝ} (hb : 0 < β)
    (hr : 0 < P.radius n)
    (hθ : c * P.radius n * polylog T * n ≤ T * (T * P.height T - P.radius n / 2)) :
    Achieves n T β c := by
  apply (P.compatible h).achieves hT hTn hb <;> rwa [P.radius_eq]

end Profiles

end LastIterate.Lower
