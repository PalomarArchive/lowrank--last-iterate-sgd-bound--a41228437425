module

public import LastIterate.Lower.Profiles

/-!
# Finite age records

The entries belonging to the last label, older labels, and unused labels are treated
separately. This file keeps the finite truncation and the change of profile during the
last step. The static single-exponential formula includes the finite tail.
-/

@[expose] public section

namespace LastIterate.Lower.Record

open Finset

abbrev Array2 := ℕ → ℕ → ℝ

/-- A coordinate at a rank which has not yet been reached is zero. -/
noncomputable def used (b : Array2) (t j : ℕ) : ℝ := if j < t then b t j else 0

noncomputable def step (b : Array2) (t j : ℕ) : ℝ :=
  b t (if j = 0 then t else j-1) - b (t+1) j

noncomputable def delta (b : Array2) (t j : ℕ) : ℝ := b t j - b (t+1) (j+1)

noncomputable def product (n : ℕ) (b : Array2) (t s : ℕ) :=
  ∑ j : Fin n, step b t j.val * b (s+1) j.val

def Sorted (n : ℕ) [NeZero n] (b : Array2) (t s : ℕ) : Prop :=
  MonovaryOn (fun j : Fin n ↦ step b t j.val) (fun j ↦ b (s+1) j.val)
    (↑(univ.erase (0 : Fin n)) : Set (Fin n))

theorem flat (b : Array2) {t j : ℕ} (hj : t ≤ j) : used b t j = used b t t := by
  simp [used, not_lt.mpr hj]

theorem step_zero (b : Array2) (t : ℕ) : step (used b) t 0 = -b (t+1) 0 := by
  simp [step, used]

theorem step_succ (b : Array2) (t j : ℕ) :
    step (used b) t (j+1) = if j < t then delta b t j else 0 := by
  by_cases h : j < t <;> simp [step, used, delta, h]

theorem sorted {n : ℕ} [NeZero n] {b : Array2} {t s : ℕ}
    (hb : ∀ j, 0 ≤ b (s+1) j) (ha : Antitone (b (s+1)))
    (hp : ∀ j, 0 ≤ delta b t j) (hd : Antitone (delta b t)) :
    Sorted n (used b) t s := by
  have hs : Antitone (used b (s+1)) := by
    intro i j hij
    unfold used
    split_ifs with hi hj hj
    · exact ha hij
    · omega
    · exact hb _
    · exact le_rfl
  apply AntitoneOn.monovaryOn _ (fun i _ j _ hij ↦ hs (show i.val ≤ j.val from hij))
  intro i hi j hj hij
  have hi0 : 0 < i.val := by
    exact Nat.pos_of_ne_zero fun h ↦ (mem_erase.mp hi).1 (Fin.ext (by simpa using h))
  have hj0 : 0 < j.val := by omega
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
  dsimp only
  rw [hl, hr, step_succ, step_succ]
  split_ifs with hr' hl' hl'
  · exact hd (by omega)
  · omega
  · exact hp l
  · exact le_rfl

/-- Exact evaluation, including zero padding of *both* histories. -/
theorem product_eq {n t s : ℕ} (ht : t < n) (b : Array2) :
    product n (used b) t s =
      -b (t+1) 0 * b (s+1) 0 + ∑ j ∈ range (min t s), delta b t j * b (s+1) (j+1) := by
  unfold product
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ step (used b) t j * used b (s+1) j)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [sum_range_succ', step_zero,
    show used b (s+1) 0 = b (s+1) 0 by simp [used], add_comm]
  congr 1
  rw [← sum_range_add_sum_Ico _ (show min t s ≤ m by omega)]
  have hz : ∑ j ∈ Ico (min t s) m, step (used b) t (j+1) * used b (s+1) (j+1) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hh := (mem_Ico.mp hj).1
    rw [step_succ, used]
    split_ifs <;> first | omega | ring
  rw [hz, add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  have hh := mem_range.mp hj
  rw [step_succ, used, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem product_self_ge {n t : ℕ} (ht : t < n) {b : Array2}
    (hb : ∀ j, 0 ≤ b (t+1) j) (hp : ∀ j, 0 ≤ delta b t j) :
    -(b (t+1) 0)^2 ≤ product n (used b) t t := by
  rw [product_eq ht, neg_mul, sq]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hb _))

theorem product_le {n t s : ℕ} (ht : t < n) {b : Array2}
    (hb : ∀ j, 0 ≤ b (s+1) j) (hp : ∀ j, 0 ≤ delta b t j) :
    product n (used b) t s - product n (used b) t t ≤
      -b (t+1) 0 * (b (s+1) 0 - b (t+1) 0) +
        ∑ j ∈ range t, delta b t j * (b (s+1) (j+1) - b (t+1) (j+1)) := by
  rw [product_eq ht, product_eq ht, min_self]
  simp_rw [mul_sub, sum_sub_distrib]
  have hh : ∑ j ∈ range (min t s), delta b t j * b (s+1) (j+1) ≤
      ∑ j ∈ range t, delta b t j * b (s+1) (j+1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
      (fun j _ _ ↦ mul_nonneg (hp j) (hb _))
  linarith

/-- A single frozen geometric cross coefficient with exactly `t` older positions. -/
noncomputable def geometric (q r : ℝ) (t : ℕ) : ℝ :=
  -1 + ∑ j ∈ range t, (q^j - q^(j+1)) * r^(j+1)

theorem geometric_eq {q r : ℝ} (h : q*r ≠ 1) (t : ℕ) :
    geometric q r t = -(1-r)/(1-q*r) - (1-q)*r*(q*r)^t/(1-q*r) := by
  unfold geometric
  have hs (j : ℕ) : (q^j - q^(j+1)) * r^(j+1) = (1-q)*r*(q*r)^j := by
    rw [pow_succ, pow_succ, mul_pow]
    ring
  simp_rw [hs]
  rw [← mul_sum, geom_sum_eq h]
  have hh := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

theorem width_kernel {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    -(1-(1-1/b))/(1-(1-1/a)*(1-1/b)) = -a/(a+b-1) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have h : 0 < a+b-1 := by linarith
  have he : 1-(1-1/a)*(1-1/b) = (a+b-1)/(a*b) := by field_simp; ring
  rw [he]
  field_simp
  ring

/-- A positive nonincreasing sequence with nonincreasing first differences. -/
structure Shape (f : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ f j
  decreasing : Antitone f
  convex : Antitone fun j ↦ f j - f (j+1)

theorem Shape.geometric {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    Shape (fun j ↦ q^j) where
  nonneg _ := by positivity
  decreasing _ _ hij := pow_le_pow_of_le_one hq hq1 hij
  convex := by
    intro i j hij
    dsimp only
    rw [pow_succ, pow_succ, ← mul_one_sub, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 hij) (sub_nonneg.mpr hq1)

theorem Shape.add {f g : ℕ → ℝ} (hf : Shape f) (hg : Shape g) :
    Shape (fun j ↦ f j + g j) where
  nonneg j := add_nonneg (hf.nonneg j) (hg.nonneg j)
  decreasing _ _ h := add_le_add (hf.decreasing h) (hg.decreasing h)
  convex := by
    intro i j h
    dsimp only
    linarith only [hf.convex h, hg.convex h]

theorem Shape.mul {f : ℕ → ℝ} {c : ℝ} (hf : Shape f) (hc : 0 ≤ c) :
    Shape (fun j ↦ c * f j) where
  nonneg j := mul_nonneg hc (hf.nonneg j)
  decreasing _ _ h := mul_le_mul_of_nonneg_left (hf.decreasing h) hc
  convex := by
    intro i j h
    dsimp only
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hf.convex h) hc

theorem Shape.mixture {ι : Type} [Fintype ι] {c q : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    Shape (fun j ↦ ∑ i, c i * q i ^ j) := by
  have h (i : ι) := (Shape.geometric (hq i) (hq1 i)).mul (hc i)
  refine ⟨fun j ↦ sum_nonneg fun i _ ↦ (h i).nonneg j, ?_, ?_⟩
  · exact fun _ _ he ↦ sum_le_sum fun i _ ↦ (h i).decreasing he
  · intro i j he
    dsimp only
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_le_sum fun a _ ↦ (h a).convex he

noncomputable def floorProfile (b : Array2) (τ q : ℝ) (t j : ℕ) := b t j + τ*q^j

/-- A fixed, slower exponential ensures ordering even if the mixture itself changes
between consecutive time steps. The smallness test is pointwise in the age. -/
theorem floor_order {b : Array2} {t : ℕ} {τ q : ℝ} (ht : 0 ≤ τ) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hs : Shape (b (t+1)))
    (hd : ∀ j, |b t j - b (t+1) j| ≤ τ * (1-q)^2 * q^j / 2) :
    (∀ j, 0 ≤ delta (floorProfile b τ q) t j) ∧ Antitone (delta (floorProfile b τ q) t) := by
  constructor
  · intro j
    have h1 := (abs_le.mp (hd j)).1
    have h2 := hs.decreasing (Nat.le_succ j)
    unfold delta floorProfile
    rw [pow_succ]
    have h3 := mul_nonneg (mul_nonneg ht (pow_nonneg hq j))
      (show 0 ≤ 1-q^2 by nlinarith)
    linarith only [h1, h2, h3]
  · apply antitone_nat_of_succ_le
    intro j
    have hp := hs.convex (Nat.le_succ j)
    have h₁ := (abs_le.mp (hd j)).1
    have h₂ := (abs_le.mp (hd (j+1))).2
    rw [pow_succ q j] at h₂
    unfold delta floorProfile
    rw [pow_succ q (j+1), pow_succ q j]
    have h₃ : 0 ≤ τ * (1-q)^2 * q^j * (1-q) := by
      have := sub_nonneg.mpr hq1
      positivity
    linarith only [hp, h₁, h₂, h₃]

/-- Freezing only the first record gives this finite bilinear form. -/
noncomputable def frozen (b c : ℕ → ℝ) (t : ℕ) : ℝ :=
  -b 0 * c 0 + ∑ j ∈ range t, (b j - b (j+1)) * c (j+1)

theorem frozen_single (a b q r : ℝ) (t : ℕ) :
    frozen (fun j ↦ a * q^j) (fun j ↦ b * r^j) t = a*b*geometric q r t := by
  simp only [frozen, geometric, pow_zero, mul_one, mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ ↦ by ring

theorem frozen_sum {ι κ : Type} [Fintype ι] [Fintype κ] (b : ι → ℕ → ℝ)
    (c : κ → ℕ → ℝ) (t : ℕ) :
    frozen (fun j ↦ ∑ i, b i j) (fun j ↦ ∑ k, c k j) t =
      ∑ i, ∑ k, frozen (b i) (c k) t := by
  simp only [frozen, sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  · simp only [sum_mul, mul_sum]
    exact sum_comm
  · rw [sum_comm]
    simp only [sum_comm (s := range t), sum_mul, mul_sum]

/-- A deterministic error estimate for replacing the moving profile at depth `t`
by the frozen one at `t+1`. The missing older labels have the favorable sign. -/
theorem freeze_le {n t s : ℕ} (ht : t < n) {b : Array2}
    (hb : ∀ j, 0 ≤ b (s+1) j) (hp : ∀ j, 0 ≤ delta b t j) {D : ℝ}
    (hd : ∀ j, |b (s+1) (j+1) - b (t+1) (j+1)| ≤ D) :
    product n (used b) t s - product n (used b) t t ≤
      frozen (b (t+1)) (b (s+1)) t - frozen (b (t+1)) (b (t+1)) t +
        (∑ j ∈ range t, |b t j - b (t+1) j|) * D := by
  apply (product_le ht hb hp).trans
  unfold frozen
  rw [sum_mul, add_sub_add_comm, ← sum_sub_distrib, add_assoc, ← sum_add_distrib, mul_sub]
  apply add_le_add_right
  refine sum_le_sum fun j _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left (hd j) (abs_nonneg (b t j - b (t+1) j))
  rw [← abs_mul] at h
  unfold delta
  linarith only [(le_abs_self _).trans h]

end LastIterate.Lower.Record
