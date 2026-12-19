module

public import LastIterate.Lower.RadialGain

/-!
# Finite-step angular and radial errors of a rotation
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {k ω F G H d x δ e v : ℝ}

theorem cos_quadratic (x : ℝ) : |cos x - 1| ≤ x^2 := by
  rw [show cos x - 1 = -2 * sin (x/2)^2 by
    have he := Real.cos_two_mul' (x/2)
    rw [show 2*(x/2) = x by ring] at he
    linarith only [he,Real.sin_sq_add_cos_sq (x/2)],abs_mul,abs_of_nonneg (sq_nonneg (sin (x/2)))]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x/2)) 2
  rw [sq_abs,sq_abs] at hh
  norm_num
  linarith only [hh,sq_nonneg x]

theorem sin_quadratic (hx : 0 ≤ x) (hu : x ≤ 1) : |x - sin x| ≤ x^2 := by
  have he := Real.sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx])
  rw [abs_of_nonneg hx] at he
  have h3 := pow_le_pow_of_le_one hx hu (by decide : 2 ≤ 3)
  have h5 := pow_le_pow_of_le_one hx hu (by decide : 2 ≤ 5)
  exact abs_le.mpr ⟨by linarith only [abs_le.mp he,h5,h3,pow_nonneg hx 3,sq_nonneg x],
    by linarith only [abs_le.mp he,h5,h3,sq_nonneg x]⟩

theorem cos_linear (x : ℝ) : |cos x - 1| ≤ |x| := by
  simpa using Real.abs_cos_sub_cos_le x 0

theorem turn_radial (hk : 1 ≤ k) (ho : ω ∈ Set.Icc (0:ℝ) 1) (hh : |H| ≤ 1)
    (he : |k * (H-F) - k*δ - e| ≤ 2/k) :
    |k * (H*cos (ω/k)-F) - k*δ - e| ≤ 3/k := by
  have hk' := zero_lt_one.trans_le hk
  have hh' := (pow_le_pow_left₀ (div_nonneg ho.1 hk'.le)
    (div_le_div_of_nonneg_right ho.2 hk'.le) 2)
  have hg : |k * H * (cos (ω/k)-1)| ≤ 1/k := by
    rw [abs_mul,abs_mul,abs_of_pos hk']
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hh hk'.le)
      ((cos_quadratic _).trans hh') (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)
  simp only [div_eq_mul_inv] at he hg ⊢
  exact abs_le.mpr ⟨by linarith only [abs_le.mp he,abs_le.mp hg],
    by linarith only [abs_le.mp he,abs_le.mp hg]⟩

theorem turn_angular (hk : 1 ≤ k) (ho : ω ∈ Set.Icc (0:ℝ) 1) (hh : |H| ≤ 1)
    (he : |H-F| ≤ 3/k) : |ω*F - k*H*sin (ω/k)| ≤ 4/k := by
  have hk' := zero_lt_one.trans_le hk
  have ho' := div_nonneg ho.1 hk'.le
  have hs := sin_quadratic ho' ((div_le_one hk').mpr (ho.2.trans hk))
  have hg : |k * H * (ω/k - sin (ω/k))| ≤ 1/k := by
    rw [abs_mul,abs_mul,abs_of_pos hk']
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hh hk'.le)
      (hs.trans (pow_le_pow_left₀ ho' (div_le_div_of_nonneg_right ho.2 hk'.le) 2))
      (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)
  rw [show k * H * (ω/k - sin (ω/k)) = ω*H - k*H*sin (ω/k) by field_simp] at hg
  have hv : |ω * (H-F)| ≤ 3/k := by
    rw [abs_mul,abs_of_nonneg ho.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ho.2).trans he
  simp only [div_eq_mul_inv] at hv hg ⊢
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hv,abs_le.mp hg],
    by linarith only [abs_le.mp hv,abs_le.mp hg]⟩

theorem turn_error (hk : 1 ≤ k) (ho : ω ∈ Set.Icc (0:ℝ) 1) (hh : |H| ≤ 1)
    (he : |k * (H-F) - k*δ - e| ≤ 2/k) (hu : |H-F| ≤ 3/k)
    (hg : |G| ≤ 1) (hd : |d| ≤ v/k) (hf : |F-G| ≤ 2*(v/k)) :
    e * (F-G*cos d) - 13 * v / k^2 - k * |δ| * |F-G*cos d| ≤ turn k ω F G H d := by
  have hk' := zero_lt_one.trans_le hk
  have ha : |F-G*cos d| ≤ 3*(v/k) := by
    have hx : |G*(cos d-1)| ≤ v/k := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hg).trans ((cos_linear d).trans hd)
    exact abs_le.mpr ⟨by linarith only [abs_le.mp hf,abs_le.mp hx],
      by linarith only [abs_le.mp hf,abs_le.mp hx]⟩
  have hb : |G*sin d| ≤ v/k := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hg).trans (Real.abs_sin_le_abs.trans hd)
  have h1 := mul_le_mul (turn_radial hk ho hh he) ha (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (turn_angular hk ho hh hu) hb (abs_nonneg _) (by positivity)
  rw [← abs_mul,show 3/k*(3*(v/k)) = 9*v/k^2 by ring] at h1
  rw [← abs_mul,show 4/k*(v/k) = 4*v/k^2 by ring] at h2
  have h3 := neg_le_abs (k * δ * (F-G*cos d))
  rw [abs_mul,abs_mul,abs_of_pos hk'] at h3
  rw [turn]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h3,(abs_le.mp h1).1,(abs_le.mp h2).1]

end LastIterate.Lower.Construction
