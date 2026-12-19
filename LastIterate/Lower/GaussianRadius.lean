module

public import LastIterate.Lower.Gaussian
public import LastIterate.Lower.Variation

/-!
# The dyadic kernel radii

The radius at remaining time `r` is the square root of the scale times an
exponential with a short linear ramp. The bounds account for the exact preceding
step, including its Gaussian overlap.
-/

@[expose] public section

namespace LastIterate.Lower.Gaussian

open Real Construction

variable {k N r s q : ℝ}

noncomputable def exponent (k r : ℝ) := 4*r/k^2 + clip (r/k-1)/1024
noncomputable def radius (k r : ℝ) := √k * exp (exponent k r)
noncomputable def overlap (k q : ℝ) := exp (-q/(2*k))
noncomputable def increment (k r q : ℝ) := exponent k (r+1) - exponent k r - q/(2*k)
noncomputable def gain (k r q : ℝ) :=
  radius k r * (radius k (r+1) * overlap k q - radius k r)

structure Scale (k N : ℝ) : Prop where
  one : 1 ≤ k
  small : k ≤ N
  large : N / k^2 ≤ 1 / 4096

theorem Scale.pos (a : Scale k N) : 0 < k := zero_lt_one.trans_le a.one

theorem Scale.inv_le (a : Scale k N) : 1 / k ≤ 1 / 4096 := by
  have hk := a.pos
  rw [show 1/k = k/k^2 by field_simp]
  exact (div_le_div_of_nonneg_right a.small (sq_nonneg k)).trans a.large

theorem Scale.exponent_range (a : Scale k N) (hr : r ∈ Set.Icc (0:ℝ) N) :
    exponent k r ∈ Set.Icc (0:ℝ) (1/512) := by
  have hh := (div_le_div_of_nonneg_right hr.2 (sq_nonneg k)).trans a.large
  obtain ⟨h1, h2⟩ := clip_range (r/k-1)
  have h0 := hr.1
  unfold exponent
  constructor
  · positivity
  rw [mul_div_assoc]
  linarith only [hh, h2]

theorem Scale.radius_range (a : Scale k N) (hr : r ∈ Set.Icc (0:ℝ) N) :
    radius k r ∈ Set.Icc (√k) (2 * √k) := by
  have he := a.exponent_range hr
  have hu := small_exp le_rfl (show exponent k r ∈ Set.Icc (0:ℝ) 1 from
    ⟨he.1, by linarith only [he.2]⟩)
  refine ⟨le_mul_of_one_le_right (sqrt_nonneg _) (Real.one_le_exp he.1), ?_⟩
  unfold radius
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [he.2, hu]) (sqrt_nonneg k)

theorem Scale.ratio (a : Scale k N) (r s : ℝ) :
    radius k s / radius k r = exp (exponent k s - exponent k r) := by
  have hk := a.pos
  rw [radius, radius, mul_div_mul_left _ _ (by positivity), Real.exp_sub]

theorem Scale.ratio_bound (a : Scale k N) (hr : r ∈ Set.Icc (0:ℝ) N)
    (hs : s ∈ Set.Icc (0:ℝ) N) :
    radius k s / radius k r - 1 ≤ min 1 (|s-r|/k) / 256 := by
  have hk := a.pos
  have hu : 0 ≤ min 1 (|s-r|/k) := le_min zero_le_one (by positivity)
  have hv := min_le_left 1 (|s-r|/k)
  have hb : exponent k s - exponent k r ≤ min 1 (|s-r|/k) / 512 := by
    rcases le_total 1 (|s-r|/k) with h | h
    · rw [min_eq_left h]
      linarith only [(a.exponent_range hs).2, (a.exponent_range hr).1]
    rw [min_eq_right h]
    have he := clip_lip (s/k-1) (r/k-1)
    rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hk] at he
    have hh := mul_le_mul_of_nonneg_left a.inv_le (by positivity : 0 ≤ |s-r|/k)
    have hd := div_le_div_of_nonneg_right (le_abs_self (s-r)) (sq_nonneg k)
    rw [show |s-r|/k*(1/k) = |s-r|/k^2 by ring] at hh
    rw [exponent, exponent, show 4*s/k^2 + clip (s/k-1)/1024 -
        (4*r/k^2 + clip (r/k-1)/1024) =
        4*((s-r)/k^2) + (clip (s/k-1)-clip (r/k-1))/1024 by ring]
    linarith only [hd, hh, (abs_le.mp he).2]
  rw [a.ratio]
  apply (small_exp hb ⟨by positivity, by linarith only [hv]⟩).trans
  exact le_of_eq (by ring)

theorem Scale.inc_bounds (a : Scale k N) (r : ℝ) (hq : q ∈ Set.Icc (0:ℝ) (2/k)) :
    increment k r q ∈ Set.Icc (0:ℝ) (1/(512*k)) := by
  have hk := a.pos
  have hm : r/k - 1 ≤ (r+1)/k - 1 :=
    sub_le_sub (div_le_div_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) hk.le) le_rfl
  have hd : clip (r/k-1) ≤ clip ((r+1)/k-1) := min_le_min_left _ (max_le_max_left _ hm)
  have he := clip_lip ((r+1)/k-1) (r/k-1)
  rw [abs_of_nonneg (sub_nonneg.mpr hd), abs_of_nonneg (sub_nonneg.mpr hm),
    sub_sub_sub_cancel_right, ← sub_div, add_sub_cancel_left] at he
  have hz := (div_le_div_of_nonneg_right hq.2 (by positivity : 0 ≤ 2*k))
  rw [show 2/k/(2*k) = 1/k^2 by ring] at hz
  have hu := div_le_div_of_nonneg_right a.inv_le hk.le
  rw [show 1/k/k = 1/k^2 by ring, show 1/4096/k = (1/k)/4096 by ring] at hu
  rw [increment, exponent, exponent, show 4*(r+1)/k^2 + clip ((r+1)/k-1)/1024 -
      (4*r/k^2 + clip (r/k-1)/1024) = 4*(1/k^2) +
      (clip ((r+1)/k-1)-clip (r/k-1))/1024 by ring]
  constructor
  · linarith only [hd, hz, show 0 ≤ 1/k^2 by positivity]
  · rw [show 1/(512*k) = (1/k)/512 by ring]
    linarith only [hu, he, div_nonneg hq.1 (by positivity : 0 ≤ 2*k)]

theorem Scale.active_inc (a : Scale k N) (hr : k ≤ r) (hu : r+1 ≤ 2*k)
    (hq : q ∈ Set.Icc (0:ℝ) (2/k)) : 1/(1024*k) ≤ increment k r q := by
  have hk := a.pos
  have hd (x : ℝ) (hx : k ≤ x) (hx' : x ≤ 2*k) : clip (x/k-1) = x/k-1 := by
    have he : 1 ≤ x/k := (le_div_iff₀ hk).mpr (by linarith only [hx])
    have hf := (div_le_iff₀ hk).mpr hx'
    rw [clip, max_eq_right (sub_nonneg.mpr he), min_eq_right (by linarith only [hf])]
  have hh := div_le_div_of_nonneg_right hq.2 (by positivity : 0 ≤ 2*k)
  rw [show 2/k/(2*k) = 1/k^2 by ring] at hh
  rw [increment, exponent, exponent, hd _ (by linarith only [hr]) hu,
    hd _ hr (by linarith only [hu])]
  calc
    _ ≤ 4*(1/k^2) + 1/(1024*k) - q/(2*k) := by
      linarith only [hh, show 0 ≤ 1/k^2 by positivity]
    _ = _ := by ring

theorem gain_eq (k r q : ℝ) :
    gain k r q = radius k r ^ 2 * (exp (increment k r q) - 1) := by
  have he : radius k (r+1) * overlap k q = radius k r * exp (increment k r q) := by
    unfold radius overlap increment
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [gain, he]
  ring

theorem Scale.gain_range (a : Scale k N) (hr : r ∈ Set.Icc (0:ℝ) N)
    (hq : q ∈ Set.Icc (0:ℝ) (2/k)) : gain k r q ∈ Set.Icc (0:ℝ) (1/64) := by
  have hk := a.pos
  obtain ⟨hl, hu⟩ := a.inc_bounds r hq
  have hb := a.radius_range hr
  have he := small_exp hu
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith only [a.one]⟩
  have hw := pow_le_pow_left₀ ((sqrt_nonneg _).trans hb.1) hb.2 2
  rw [mul_pow, Real.sq_sqrt hk.le] at hw
  rw [gain_eq]
  have hh := sub_nonneg.mpr (Real.one_le_exp hl)
  refine ⟨mul_nonneg (sq_nonneg _) hh, (mul_le_mul hw he hh (by positivity)).trans ?_⟩
  exact le_of_eq (by field_simp; norm_num)

theorem Scale.active_gain (a : Scale k N) (hr : r ∈ Set.Icc (0:ℝ) N)
    (hl : k ≤ r) (hu : r+1 ≤ 2*k) (hq : q ∈ Set.Icc (0:ℝ) (2/k)) :
    1/1024 ≤ gain k r q := by
  have hk := a.pos
  have he := a.active_inc hl hu hq
  have hx : 1/(1024*k) ≤ exp (increment k r q) - 1 :=
    by linarith only [he, Real.add_one_le_exp (increment k r q)]
  have hw := pow_le_pow_left₀ (sqrt_nonneg _) (a.radius_range hr).1 2
  rw [Real.sq_sqrt hk.le] at hw
  rw [gain_eq]
  exact le_trans (by field_simp; exact le_rfl)
    (mul_le_mul hw hx (by positivity) (sq_nonneg _))

theorem Scale.size (a : Scale k N) (hr : r ∈ Set.Icc (0:ℝ) N)
    (hs : s ∈ Set.Icc (0:ℝ) N) (hq : 0 ≤ q) :
    radius k s * (radius k r * overlap k q) ∈ Set.Icc (0:ℝ) (4*k) := by
  have hk := a.pos
  have h1 := a.radius_range hr
  have h2 := a.radius_range hs
  have h3 : overlap k q ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (by positivity))
  have h4 : 0 ≤ radius k r * overlap k q := by unfold radius overlap; positivity
  refine ⟨mul_nonneg ((sqrt_nonneg _).trans h2.1) h4, ?_⟩
  apply (mul_le_mul h2.2 ((mul_le_of_le_one_right ((sqrt_nonneg _).trans h1.1) h3).trans h1.2)
    h4 (by positivity)).trans
  rw [← sq, mul_pow, Real.sq_sqrt hk.le]
  norm_num

theorem Scale.compare (a : Scale k N) (hr : r ∈ Set.Icc (0:ℝ) N) (hr' : r+1 ≤ N)
    (hs : s ∈ Set.Icc (0:ℝ) N) (hq : q ∈ Set.Icc (0:ℝ) (2/k)) {J j X z : ℝ}
    (hJ : J ∈ Set.Icc (0:ℝ) 1) (hj : 0 ≤ j) (hx : X ≤ -j/(2*k))
    (hz : 0 ≤ z) (hd : |s-r| ≤ 2*z + 2*j) :
    let D := radius k r
    let E := radius k s
    let D₀ := radius k (r+1)
    D₀*E*(overlap k z*overlap k q*exp ((J+X)/k)) - D*E*overlap k z -
        D₀*D*overlap k q + D^2 + 16*(X-J) ≤
      -(gain k r q / 32) * min 1 (|s-r|/k) := by
  have hk := a.pos
  exact comparison a.one (by unfold radius; positivity : 0 < radius k r)
    hJ hj hx hz (abs_nonneg _) hd
    (a.size ⟨by linarith only [hr.1], hr'⟩ hs hq.1) (a.gain_range hr hq)
    (a.ratio_bound hr hs)

end LastIterate.Lower.Gaussian
