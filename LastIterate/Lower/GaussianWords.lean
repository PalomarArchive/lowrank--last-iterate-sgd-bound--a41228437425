module

public import LastIterate.Lower.GaussianAges

/-!
# Signed comparisons for actual padded words at one scale

The input to the kernel, the carrier and the correction are literal vectors on
the enlarged label set. A single finite table of Gaussian vectors works for all
pairs, in both time directions and also at equal depths.
-/

@[expose] public section

namespace LastIterate.Lower.Gaussian

open Real Finset
open scoped RealInnerProductSpace

variable {n k d : ℕ} {w v : Word n} {i : Fin n} {r s N : ℝ}

noncomputable def input (k : ℕ) (w : Word n) : State n := WithLp.toLp 2 (coord k w)
noncomputable def changeVec (k : ℕ) (w : Word n) : State n := WithLp.toLp 2 (δ k w)
noncomputable def ordinary (k : ℕ) (w : Word n) : State n := WithLp.toLp 2 (carrier k w)

theorem squared (f : Fin n → ℝ) :
    ‖(WithLp.toLp 2 f : State n)‖^2 = ∑ i, f i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply, sq]

theorem displacement (hk : 0 < k) (hw : w.Nodup) (hi : i ∉ w) (hl : k ≤ w.length) :
    input k w = input k (w ++ [i]) - changeVec k (w ++ [i]) := by
  ext a
  exact (age_change hk hw hi hl a).1

theorem correction (k : ℕ) (w v : Word n) :
    ⟪changeVec k w, input k w - input k v⟫ = missing k w v + signed k w v := by
  rw [PiLp.inner_apply, missing, signed, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  change ⟪δ k w a, coord k w a - coord k v a⟫ = _
  rw [Real.inner_apply, coord, coord]
  ring

theorem ordinary_change (hk : 0 < k) (hw : w.Nodup) (hi : i ∉ w) (hl : k ≤ w.length)
    (v : Word n) :
    ⟪ordinary k w - ordinary k (w ++ [i]), ordinary k (v ++ [i]) - ordinary k (w ++ [i])⟫ =
      16 * (signed k (w ++ [i]) (v ++ [i]) - missing k (w ++ [i]) (v ++ [i])) := by
  rw [PiLp.inner_apply, signed, missing, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro a _
  change ⟪carrier k w a - carrier k (w ++ [i]) a,
    carrier k (v ++ [i]) a - carrier k (w ++ [i]) a⟫ = _
  rw [Real.inner_apply, (age_change hk hw hi hl a).2]
  by_cases he : a = i
  · subst a
    simp [carrier_last, δ, last_rank, drop]
  rw [ite_eq_right he, carrier, carrier]
  ring

theorem ordinary_self (hk : 0 < k) (hw : w.Nodup) (hi : i ∉ w) (hl : k ≤ w.length) :
    -64 ≤ ⟪ordinary k w - ordinary k (w ++ [i]), ordinary k (w ++ [i])⟫ := by
  have hh (a : Fin n) :
      (if a = i then (-64:ℝ) else 0) ≤
      (carrier k w a - carrier k (w ++ [i]) a) * carrier k (w ++ [i]) a := by
    rw [(age_change hk hw hi hl a).2]
    split
    · subst a
      norm_num [carrier_last, δ, last_rank, drop]
    · have hd : 0 ≤ δ k (w ++ [i]) a := (drop_range hk _).1
      have he : 0 ≤ presence (w ++ [i]) a := by unfold presence; split <;> norm_num
      rw [sub_zero, carrier]
      positivity
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  exact le_trans (by simp) (sum_le_sum (s := univ) fun a _ ↦ hh a)

/-- A simultaneous embedding, including the empty word and all query prefixes.
The kernel input depends only on the rank permutation and the presence indicators. -/
def Embedding (k : ℕ) (Z : Word n → State d) : Prop :=
  ∀ w v, ⟪Z w, Z v⟫ = overlap k (‖input k w - input k v‖^2)

theorem exists_embedding (n : ℕ) (hk : 0 < k) :
    ∃ (d : ℕ) (Z : Word n → State d), Embedding k Z := by
  classical
  let I := Equiv.Perm (Fin n) × (Fin n → Bool)
  let idx (w : Word n) : I := (ranks w, fun a ↦ decide ((ranks w a).val < w.length))
  let f (u : I) : State n := WithLp.toLp 2 (fun a ↦
    (if u.2 a then 1 else 0) - root k (u.1 a).val ^ 2)
  have hf (w : Word n) : f (idx w) = input k w := by
    ext a
    simp [f, idx, input, coord, presence, X]
  obtain ⟨Z, hZ⟩ := features f (by positivity : 0 < (k:ℝ))
  refine ⟨_, fun w ↦ Z (idx w), fun w v ↦ ?_⟩
  rw [hZ, hf, hf]
  rfl

variable {Z : Word n → State d}

noncomputable def scaled (k : ℕ) (Z : Word n → State d) (r : ℝ) (w : Word n) :=
  radius k r • Z w

theorem Embedding.diagonal (h : Embedding k Z) (w : Word n) : ⟪Z w, Z w⟫ = 1 := by
  rw [h w w]
  simp [overlap]

theorem Embedding.step (h : Embedding k Z) (hk : 0 < k) (hw : w.Nodup) (hi : i ∉ w)
    (hl : k ≤ w.length) :
    ⟪Z w, Z (w ++ [i])⟫ = overlap k (‖changeVec k (w ++ [i])‖^2) := by
  rw [h, displacement hk hw hi hl, sub_right_comm, sub_self, zero_sub, norm_neg]

theorem Embedding.cross (h : Embedding k Z) (hk : 0 < k) (hw : w.Nodup) (hi : i ∉ w)
    (hl : k ≤ w.length) (v : Word n) :
    ⟪Z w, Z v⟫ = overlap k (‖input k (w ++ [i]) - input k v‖^2) *
      overlap k (‖changeVec k (w ++ [i])‖^2) *
      exp ((missing k (w ++ [i]) v + signed k (w ++ [i]) v)/k) := by
  rw [h, displacement hk hw hi hl, overlap, previous_kernel, correction]
  rfl

theorem input_distance (k : ℕ) (hw : w.length ≤ n) (hv : v.length ≤ n) :
    |(w.length:ℝ)-v.length| ≤ 2 * ‖input k w - input k v‖^2 + 2 * mismatch k w v := by
  have he : input k w - input k v = WithLp.toLp 2 (fun a ↦ coord k w a - coord k v a) := rfl
  rw [he, squared]
  exact lengths k hw hv

theorem change_sq (hk : 0 < k) (hn : k < n) (w : Word n) :
    ‖changeVec k w‖^2 ∈ Set.Icc (0:ℝ) (2/k) := by
  rw [changeVec, squared]
  exact δ_sq hk hn w

theorem Embedding.self (h : Embedding k Z) (hk : 0 < k) (hw : w.Nodup) (hi : i ∉ w)
    (hl : k ≤ w.length) (r : ℝ) :
    ⟪scaled k Z (r+1) w - scaled k Z r (w ++ [i]), scaled k Z r (w ++ [i])⟫ =
      gain k r (‖changeVec k (w ++ [i])‖^2) := by
  rw [scaled, scaled, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, h.diagonal, h.step hk hw hi hl, gain]
  ring

/-- One scale of the Gaussian block, with both updates ending in the same label.
The source and target can have arbitrary overlap and are not assumed to be nested. -/
theorem Embedding.compare (h : Embedding k Z) (a : Scale k N) (hk : 0 < k)
    (hw : w.Nodup) (hi : i ∉ w) (hl : k ≤ w.length) (hv : (v ++ [i]).Nodup)
    (hr : r ∈ Set.Icc (0:ℝ) N) (hr' : r+1 ≤ N) (hs : s ∈ Set.Icc (0:ℝ) N)
    (ht : s-r = (w.length:ℝ) - v.length) :
    ⟪scaled k Z (r+1) w - scaled k Z r (w ++ [i]),
      scaled k Z s (v ++ [i]) - scaled k Z r (w ++ [i])⟫ +
      ⟪ordinary k w - ordinary k (w ++ [i]), ordinary k (v ++ [i]) - ordinary k (w ++ [i])⟫ ≤
    -(gain k r (‖changeVec k (w ++ [i])‖^2) / 32) * min 1 (|s-r|/k) := by
  have hw' := (append_nodup w i).mpr ⟨hi, hw⟩
  have hwlen := List.Nodup.length_le_card hw'
  have hvlen := List.Nodup.length_le_card hv
  rw [Fintype.card_fin] at hwlen hvlen
  have hl' : k < (w ++ [i]).length := by simpa using hl
  have hn := hl'.trans_le hwlen
  have hd := input_distance k hwlen hvlen
  rw [show (((w ++ [i]).length:ℝ) - (v ++ [i]).length) = s-r by
    rw [ht]; simp] at hd
  have he := a.compare hr hr' hs (change_sq hk hn (w ++ [i]))
    (missing_range hk hn hl' (v ++ [i]))
    (sum_nonneg (fun _ _ ↦ sq_nonneg _)) (signed_le hk w v i) (sq_nonneg _) hd
  rw [ordinary_change hk hw hi hl, inner_sub_right, h.self hk hw hi hl,
    inner_sub_left, scaled, scaled, scaled, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, h.cross hk hw hi hl, h (w ++ [i]) (v ++ [i])]
  dsimp only at he
  unfold gain at he ⊢
  linarith only [he]

end LastIterate.Lower.Gaussian
