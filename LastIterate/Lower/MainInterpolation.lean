module

public import LastIterate.Lower.Distant

/-!
# Bilinear interpolation of the principal record

A ramp endpoint may be viewed from either adjacent segment. We allow
both representations, including the last vertex of the finite table.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {p : Params} {n t s i j : ℕ} {x y : ℝ}

theorem hat_segment (i : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    hat k (i+x) = (if k = i then 1-x else 0) + (if k = i+1 then x else 0) := by
  rcases hx with ⟨hl, hu⟩
  change 0 ≤ x at hl
  change x ≤ 1 at hu
  unfold hat
  by_cases he : k = i
  · rw [he, ite_eq_left rfl, ite_eq_right (by omega : ¬i = i+1),
      add_sub_cancel_left, abs_of_nonneg hl, max_eq_left (sub_nonneg.mpr hu), add_zero]
  by_cases he' : k = i+1
  · rw [ite_eq_right he, ite_eq_left he', he', Nat.cast_succ, abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]
    ring
  rw [ite_eq_right he, ite_eq_right he', add_zero, max_eq_right]
  rcases lt_or_gt_of_ne he with h | h
  · have hv : (k:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith only [hv,hl,le_abs_self ((i:ℝ)+x-k)]
  have hv : (i:ℝ)+2 ≤ k := by exact_mod_cast (by omega : i+2 ≤ k)
  linarith only [hv,hu,neg_le_abs ((i:ℝ)+x-k)]

theorem hat_sum {m : ℕ} (hi : (i:ℝ)+x ≤ m) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (f : ℕ → ℝ) :
    ∑ k : Fin (m+1), hat k.val (i+x) * f k.val = Ramps.mix x (f i) (f (i+1)) := by
  have hu : i ≤ m := by exact_mod_cast (le_add_of_nonneg_right hx.1).trans hi
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ hat k (i+x) * f k)]
  simp only [hat_segment i hx, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    mem_range, ite_eq_left (Nat.lt_succ_of_le hu), Ramps.mix]
  split
  · rfl
  · have hh : (m:ℝ) = i := by exact_mod_cast (show m = i by omega)
    rw [show x = 0 by linarith only [hh,hi,hx.1], zero_mul]

def OnRamp (n t i : ℕ) (x : ℝ) : Prop :=
  z n t = i+x ∧ x ∈ Set.Icc (0:ℝ) 1

theorem own_ramp (n t : ℕ) :
    OnRamp n t ⌊z n t⌋₊ (z n t - ⌊z n t⌋₊) :=
  ⟨by ring, fractional (z_nonneg n t)⟩

theorem OnRamp.height (h : OnRamp n t i x) (p : Params) :
    ψ p n t = Ramps.height (amp p n) i x := by
  have hl := (show (i:ℝ) ≤ z n t by rw [h.1]; exact le_add_of_nonneg_right h.2.1)
  rcases h.2.2.eq_or_lt with he | he
  · have hu : z n t = ((i+1:ℕ):ℝ) := by rw [h.1, he, Nat.cast_succ]
    rw [ψ, hu, Nat.floor_natCast, sub_self, he]
    simp [Ramps.height, Ramps.mix]
  have hf : ⌊z n t⌋₊ = i := by
    exact (Nat.le_floor hl).antisymm' (Nat.lt_succ_iff.mp
      (Nat.floor_lt (z_nonneg n t) |>.mpr (by push_cast; linarith only [h.1,he])))
  rw [ψ, hf, h.1, add_sub_cancel_left]

theorem principal_expansion (p : Params) (n t s : ℕ) :
    (principal p n).ideal t s =
      ∑ i : Fin (5*stages n+1), hat i.val (z n t) *
        ∑ j : Fin (5*stages n+1), hat j.val (z n s) * Ramps.vertex (amp p n) i.val j.val := by
  unfold Mixture.ideal
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [principal, idealTerm, mainWeight, hat, Ramps.vertex]
  have hw : wmin n ≠ 0 := by
    unfold wmin
    rcases eq_or_ne (stages n) 0 with hh | hh
    · simp [hh]
    exact pow_ne_zero _ (by exact_mod_cast hh)
  rw [← mul_add, neg_div, mul_div_mul_left _ _ hw]
  ring

theorem OnRamp.ideal (ht : OnRamp n t i x) (hs : OnRamp n s j y) (p : Params) :
    (principal p n).ideal t s = Ramps.cross (amp p n) i j x y := by
  have hi := z_le n t
  have hj := z_le n s
  rw [ht.1] at hi
  rw [hs.1] at hj
  rw [principal_expansion, ht.1, hs.1]
  simp only [hat_sum hj hs.2 (Ramps.vertex (amp p n) _)]
  exact hat_sum hi ht.2 (fun k ↦
    Ramps.mix y (Ramps.vertex (amp p n) k j) (Ramps.vertex (amp p n) k (j+1)))

noncomputable def mainGap (p : Params) (n t s : ℕ) :=
  ψ p n (s+1) - ψ p n (t+1) - (principal p n).directed t s

theorem mainGap_eq (ht : OnRamp n (t+1) i x) (hs : OnRamp n (s+1) j y) (p : Params) :
    mainGap p n t s = Ramps.gap (amp p n) i j x y := by
  rw [mainGap, ht.height p, hs.height p, Mixture.directed, ht.ideal hs p, ht.ideal ht p]
  rfl

end LastIterate.Lower.Construction
