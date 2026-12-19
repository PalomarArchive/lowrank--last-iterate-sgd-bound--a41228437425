module

public import LastIterate.Lower.DriftGain

/-!
# The velocity of the smooth clock and its energy
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {p : Params} {a b x : ℝ}

open MeasureTheory

noncomputable def direction (n : ℕ) (x : ℝ) (j : Fin (dim n)) :=
  (7 + W n x)/16 * smoothPath n (log x) j +
    (path n (log x+1) j - path n (log x) j)

noncomputable def velocity (p : Params) (n : ℕ) (x : ℝ) (j : Fin (dim n)) :=
  deriv (fun u ↦ latePath p n u j) x

noncomputable def energy (p : Params) (n : ℕ) (x : ℝ) := ∑ j, velocity p n x j ^ 2

theorem Mature.late_deriv (h : Mature p n) (hp : Allowed p) (hx : 1 < x) (j : Fin (dim n)) :
    HasDerivAt (fun u ↦ latePath p n u j) (A p n x / x * direction n x j) x := by
  have he := (A_deriv h.horizon h.M_pos hp.toBounded (zero_lt_one.trans hx)).mul
    ((smooth_deriv n j (Real.log_pos hx)).comp x
      (Real.hasDerivAt_log (zero_lt_one.trans hx).ne'))
  convert he using 1
  · rfl
  simp only [direction,Function.comp_apply]
  ring

theorem Mature.velocity_eq (h : Mature p n) (hp : Allowed p) (hx : 1 < x) (j : Fin (dim n)) :
    velocity p n x j = A p n x / x * direction n x j :=
  (h.late_deriv hp hx j).deriv

theorem Mature.velocity_sum (h : Mature p n) (hp : Allowed p) (hx : 1 < x) :
    ∑ j, |velocity p n x j| ≤ 15 * (A p n x / x) :=
  late_speed h.horizon h.M_pos hp.toBounded hx

theorem Mature.velocity_bound (h : Mature p n) (hp : Allowed p) (hx : 1 < x) (j : Fin (dim n)) :
    |velocity p n x j| ≤ 15 * (A p n x / x) :=
  (single_le_sum (f := fun i ↦ |velocity p n x i|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans (h.velocity_sum hp hx)

theorem path_cont (n : ℕ) (j : Fin (dim n)) (hx : 0 < x) :
    ContinuousAt (fun u ↦ path n u j) x :=
  (extension_cont n j).continuousAt.congr (Filter.eventuallyEq_of_mem
    (lt_mem_nhds hx) fun _ hu ↦ (path_eq n j (le_of_lt hu)).symm)

theorem Mature.velocity_cont (h : Mature p n) (hp : Allowed p) (hx : 1 < x)
    (j : Fin (dim n)) : ContinuousAt (fun u ↦ velocity p n u j) x := by
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hc := Real.continuousAt_log hx'.ne'
  have ha := (A_deriv h.horizon h.M_pos hp.toBounded hx').continuousAt
  have hw := (W_deriv h.horizon h.M_pos hx').continuousAt
  have hg : ContinuousAt (fun u ↦ A p n u / u * direction n u j) x := by
    apply (ha.div continuousAt_id hx'.ne').mul
    apply ContinuousAt.add
    · exact ((continuousAt_const.add hw).div_const _).mul
        ((smooth_deriv n j hl).continuousAt.comp hc)
    have hf : ContinuousAt (fun u ↦ log u + 1) x := hc.add continuousAt_const
    have he : 0 < (fun u ↦ log u + 1) x := by dsimp; positivity
    exact ((path_cont n j he).comp (f := fun u ↦ log u + 1) hf).sub ((path_cont n j hl).comp hc)
  exact hg.congr (Filter.eventuallyEq_of_mem (lt_mem_nhds hx)
    (fun _ hu ↦ (h.velocity_eq hp hu j).symm))

theorem above_one (ha : 1 < a) (hb : 1 < b) (hx : x ∈ Set.uIcc a b) : 1 < x :=
  (lt_min ha hb).trans_le hx.1

theorem Mature.energy_int (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (energy p n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_finsetSum _ (fun j _ x hx ↦
    ((h.velocity_cont hp (above_one ha hb hx) j).pow 2).continuousWithinAt)

theorem Mature.radius_sq (h : Mature p n) (hp : Allowed p) (ha : 0 < a) :
    A p n a ^ 2 = p.ρ * a * W n a :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg hp.rho.1 ha.le) (weight_bounds h.horizon _).1.le)

theorem Mature.energy_bound (h : Mature p n) (hp : Allowed p) (hx : 1 < x) :
    energy p n x ≤ 225 * p.ρ * (W n x / x) := by
  have hx' := zero_lt_one.trans hx
  have he := sum_sq_le_sq_sum_of_nonneg (s := univ)
    (fun j _ ↦ abs_nonneg (velocity p n x j))
  simp only [sq_abs] at he
  apply he.trans
  apply (pow_le_pow_left₀ (by positivity) (h.velocity_sum hp hx) 2).trans
  rw [mul_pow,div_pow,h.radius_sq hp hx']
  field_simp
  exact le_of_eq (by ring)

end LastIterate.Lower.Construction
