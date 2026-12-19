module

public import LastIterate.Lower.Dyadic

/-!
# One scale on a population of arbitrary size

The dummy prefix supplies all ages before the first real query. The initial
squared norm at each scale is bounded by 68 times the padded horizon, independently
of the number of real labels.
-/

@[expose] public section

namespace LastIterate.Lower.Gaussian

open Real Finset Construction
open scoped RealInnerProductSpace

variable {n m d k : ℕ} {i : Fin m} {w v : Word m}

noncomputable def padded (n : ℕ) (w : Word m) : Word (N n + m) :=
  List.ofFn (Fin.castAdd m) ++ w.map (Fin.natAdd (N n))

theorem padded_length (n : ℕ) (w : Word m) : (padded n w).length = N n + w.length := by
  simp [padded]

theorem padded_append (n : ℕ) (w : Word m) (i : Fin m) :
    padded n (w ++ [i]) = padded n w ++ [Fin.natAdd (N n) i] := by simp [padded]

theorem padded_nodup (n : ℕ) (hw : w.Nodup) : (padded n w).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr (Fin.castAddEmb m).injective,
    hw.map (Fin.natAddEmb (N n)).injective, ?_⟩
  intro a ha b hb he
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hb
  have hh := congrArg Fin.val he
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
  omega

theorem pad_fresh (hw : Fresh n i w) :
    (padded n w).Nodup ∧ Fin.natAdd (N n) i ∉ padded n w := by
  have hh := padded_nodup n ((append_nodup _ _).mpr ⟨hw.2.1, hw.1⟩)
  rw [padded_append, append_nodup] at hh
  exact hh.symm

theorem ordinary_norm (w : Word m) (hk : 0 < k) (hl : k ≤ w.length) (hw : w.length ≤ m) :
    ‖ordinary k w‖^2 ≤ 64 * w.length := by
  rw [ordinary, squared, ← present_count hw, mul_sum]
  refine sum_le_sum (fun a _ ↦ ?_)
  rw [carrier]
  have hx : X k w a ∈ Set.Icc (0:ℝ) 1 := root_bound _ _
  unfold presence
  split
  · apply pow_le_pow_left₀ (by positivity : 0 ≤ 4 * (1 + X k w a ^ 2))
      (show 4 * (1 + X k w a ^ 2) ≤ 8 by
        linarith only [pow_le_one₀ hx.1 hx.2 (n := 2)]) 2 |>.trans
    norm_num
  have he : X k w a = 0 := root_off hk (hl.trans (le_of_not_gt ‹_›))
  norm_num [he]

noncomputable def block (n k : ℕ) (Z : Word (N n + m) → State d) (w : Word m) :=
  join (scaled k Z (r n w.length) (padded n w)) (ordinary k (padded n w))

noncomputable def margin (n : ℕ) (w v : Word m) :=
  min 1 |log (r n (w.length+1)) - log (r n (v.length+1))|

variable {Z : Word (N n + m) → State d}

theorem time_range (hn : 0 < n) {t : ℕ} (ht : t ≤ n) :
    r n t ∈ Set.Icc (0:ℝ) (N n) :=
  ⟨zero_le_one.trans (r_ge hn ht), sub_le_self _ (Nat.cast_nonneg _)⟩

theorem Embedding.block_norm (h : Embedding k Z) (a : Scale k (N n)) (hk : 0 < k)
    (hu : k ≤ N n) : ‖block n k Z []‖^2 ≤ 68 * N n := by
  let u := padded n ([] : Word m)
  have he : u.length = N n := by simp [u, padded_length]
  have hd := ordinary_norm u hk (by omega) (by omega)
  rw [he] at hd
  have hz : ‖Z u‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq, h.diagonal]
  have hr := a.radius_range (show (N n:ℝ) ∈ Set.Icc (0:ℝ) (N n) from
    ⟨Nat.cast_nonneg _, le_rfl⟩)
  have hb := pow_le_pow_left₀ ((sqrt_nonneg _).trans hr.1) hr.2 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hb
  rw [block, join_norm, scaled, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show r n ([] : Word m).length = (N n:ℝ) by simp [r]]
  change radius k (N n) ^ 2 * ‖Z u‖^2 + ‖ordinary k u‖^2 ≤ _
  rw [hz]
  linarith only [hd, hb, a.small]

theorem Embedding.block_self (h : Embedding k Z) (a : Scale k (N n)) (hk : 0 < k)
    (hu : k ≤ N n) (hw : Fresh n i w) : -64 ≤ selfProduct (block n k Z) i w := by
  have hn : 0 < n := Nat.zero_lt_of_lt hw.2.2
  obtain ⟨hw', hi⟩ := pad_fresh hw
  have hl : k ≤ (padded n w).length := by rw [padded_length]; omega
  have hm : k < N n + m := by have := i.isLt; omega
  unfold block
  rw [self_join]
  simp only [selfProduct, padded_append, List.length_append, List.length_singleton]
  conv_rhs => lhs; lhs; lhs; rw [r_step n w.length]
  rw [h.self hk hw' hi hl]
  exact le_add_of_nonneg_of_le
    (a.gain_range (time_range hn hw.2.2) (change_sq hk hm _)).1 (ordinary_self hk hw' hi hl)

theorem Embedding.block_directed (h : Embedding k Z) (a : Scale k (N n)) (hk : 0 < k)
    (hu : k ≤ N n) (hw : Fresh n i w) (hv : Fresh n i v) :
    directedProduct (block n k Z) i w v ≤
      -(gain k (r n (w.length+1)) (‖changeVec k (padded n (w ++ [i]))‖^2) / 32) *
        min 1 (|r n (v.length+1) - r n (w.length+1)|/k) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hw.2.2
  obtain ⟨hw', hi⟩ := pad_fresh hw
  have hl : k ≤ (padded n w).length := by rw [padded_length]; omega
  have hv' := padded_nodup n ((append_nodup v i).mpr ⟨hv.2.1, hv.1⟩)
  rw [padded_append] at hv'
  unfold block
  rw [directed_join]
  simp only [directedProduct, padded_append, List.length_append, List.length_singleton]
  conv_lhs => lhs; lhs; lhs; rw [r_step n w.length]
  apply h.compare a hk hw' hi hl hv' (time_range hn hw.2.2) _
    (time_range hn hv.2.2)
  · rw [padded_length, padded_length, r, r]
    push_cast
    ring
  rw [← r_step]
  exact (time_range hn hw.2.2.le).2

end LastIterate.Lower.Gaussian
