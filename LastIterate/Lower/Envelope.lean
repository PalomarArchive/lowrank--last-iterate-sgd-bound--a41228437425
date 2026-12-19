module

public import LastIterate.Targets

/-!
# Realizing prescribed proximal steps

The finite interpolation lemma used in the lower bound. The function minimized in the
envelope is the maximum of zero and finitely many affine functions plus a quadratic.
No extension theorem or existence of compatible smooth losses is assumed.
-/

@[expose] public section

namespace LastIterate.Lower

open Filter Set Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- A nonnegative convex component with unit smoothness and a zero at the origin. -/
structure Component (d : ℕ) where
  f : State d → ℝ
  g : State d → State d
  grad : ∀ x, HasGradientAt f (g x) x
  convex : ConvexOn ℝ univ f
  smooth : ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖
  nonneg : ∀ x, 0 ≤ f x
  zero : f 0 = 0
  stationary : g 0 = 0

/-- An affine minorant of `H` attaining equality at `z`. -/
def Supports (H : State d → ℝ) (z g : State d) : Prop :=
  ∀ w, H z + ⟪g, w - z⟫ ≤ H w

private theorem support_unique {H : State d → ℝ} {x y z : State d}
    (hy : Supports H y (x - y)) (hz : Supports H z (x - z)) : y = z := by
  have h := hy z
  have k := hz y
  rw [← neg_sub z y, inner_neg_right] at k
  have he : ⟪x - y, z - y⟫ - ⟪x - z, z - y⟫ = ‖z - y‖ ^ 2 := by
    rw [← inner_sub_left, show x - y - (x - z) = z - y by abel, real_inner_self_eq_norm_sq]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (show ‖z - y‖ ^ 2 = 0 by nlinarith [sq_nonneg ‖z - y‖])))).symm

private theorem exists_support {H : State d → ℝ} (hc : Continuous H)
    (hn : ∀ z, 0 ≤ H z) (hv : ConvexOn ℝ univ H) (x : State d) :
    ∃ z, Supports H z (x - z) := by
  let J := fun z ↦ H z + ‖x - z‖ ^ 2 / 2
  have hJ : Continuous J :=
    hc.add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)
  have hb : Bornology.IsBounded {z | J z ≤ J x} := by
    apply (Metric.isBounded_closedBall (x := x) (r := H x + 1)).subset
    intro z hz
    change H z + ‖x - z‖ ^ 2 / 2 ≤ H x + ‖x - x‖ ^ 2 / 2 at hz
    rw [sub_self, norm_zero] at hz
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    nlinarith [hn z, sq_nonneg (‖x - z‖ - 1)]
  obtain ⟨z, hz⟩ := hJ.exists_forall_le_of_isBounded x hb
  refine ⟨z, fun w ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let t := min 1 (ε / (1 + ‖w - z‖ ^ 2))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have he := (le_div_iff₀ (by positivity : 0 < 1 + ‖w - z‖ ^ 2)).mp
    (show t ≤ ε / (1 + ‖w - z‖ ^ 2) from min_le_right _ _)
  have h := hv.2 (mem_univ z) (mem_univ w) (sub_nonneg.mpr ht1) ht.le
    (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul] at h
  have hh := hz ((1 - t) • z + t • w)
  dsimp only [J] at hh
  rw [show x - ((1 - t) • z + t • w) = (x - z) - t • (w - z) by module,
    norm_sub_sq_real (x - z), inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hh
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [hh, h, mul_le_mul_of_nonneg_left he ht.le, sq_nonneg t,
    mul_nonneg (sq_nonneg t) (sq_nonneg ‖w - z‖)]

/-- Smooth an arbitrary continuous convex nonnegative function vanishing at zero.
Each supporting plane specifies an exact gradient query of its envelope. -/
theorem envelope {H : State d → ℝ} (hc : Continuous H) (hv : ConvexOn ℝ univ H)
    (hn : ∀ z, 0 ≤ H z) (h0 : H 0 = 0) :
    ∃ f : Component d, ∀ x z, Supports H z (x - z) →
      f.g x = x - z ∧ f.f x = H z + ‖x - z‖ ^ 2 / 2 := by
  choose p hp using exists_support hc hn hv
  let g := fun x ↦ x - p x
  let f := fun x ↦ H (p x) + ‖g x‖ ^ 2 / 2
  have hg (x y : State d) :
      f x + ⟪g x, y - x⟫ + ‖g y - g x‖ ^ 2 / 2 ≤ f y := by
    have h : H (p x) + ⟪g x, p y - p x⟫ ≤ H (p y) := hp x (p y)
    rw [show p y - p x = y - x - (g y - g x) by unfold g; abel, inner_sub_right,
      inner_sub_right (g x) (g y) (g x), real_inner_self_eq_norm_sq] at h
    dsimp only [f]
    rw [norm_sub_sq_real (g y) (g x), real_inner_comm (g x) (g y)]
    linarith
  have hlin (x y : State d) : f x + ⟪g x, y - x⟫ ≤ f y := by
    linarith [hg x y, sq_nonneg ‖g y - g x‖]
  have hL (x y : State d) : ‖g x - g y‖ ≤ ‖x - y‖ := by
    have a := hg x y
    rw [← neg_sub x y, inner_neg_right, norm_sub_rev (g y)] at a
    have h := real_inner_le_norm (g x - g y) (x - y)
    rw [inner_sub_left] at h
    nlinarith [hg y x, norm_nonneg (g x - g y), norm_nonneg (x - y)]
  have hgrad (x : State d) : HasGradientAt f (g x) x := by
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc'
    refine Metric.eventually_nhds_iff.mpr ⟨c, hc', fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy
    have a := hlin y x
    rw [← neg_sub y x, inner_neg_right] at a
    have h := real_inner_le_norm (g y - g x) (y - x)
    rw [inner_sub_left] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hlin x y] :
      0 ≤ f y - f x - ⟪g x, y - x⟫)]
    linarith [mul_le_mul_of_nonneg_right ((hL y x).trans hy.le) (norm_nonneg (y - x))]
  have hconv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    let z := a • x + b • y
    have he : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right,
        show a • (x - z) + b • (y - z) = 0 by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
          exact sub_self z, inner_zero_right]
    change f z ≤ a * f x + b * f y
    linarith [mul_le_mul_of_nonneg_left (hlin z x) ha,
      mul_le_mul_of_nonneg_left (hlin z y) hb, congrArg (· * f z) hab]
  have p0 : p 0 = 0 := support_unique (hp 0) (fun w ↦ by simpa [h0] using hn w)
  refine ⟨⟨f, g, hgrad, hconv, hL, fun x ↦ add_nonneg (hn _) (by positivity),
    by simp [f, g, p0, h0], by simp [g, p0]⟩, ?_⟩
  intro x z h
  have he := support_unique (hp x) h
  change x - p x = x - z ∧ H (p x) + ‖x - p x‖ ^ 2 / 2 = _
  rw [he]
  exact ⟨rfl, rfl⟩

/-- Finite interpolation in post-update coordinates. The two input states of each
query are `x i` (before the step) and `y i` (after it). -/
theorem interpolate {ι : Type} [Fintype ι] [Nonempty ι]
    (x y : ι → State d) (θ : ι → ℝ)
    (hn : ∀ i, 0 ≤ θ i) (ho : ∀ i, θ i ≤ ⟪x i - y i, y i⟫)
    (hpair : ∀ i j, θ i + ⟪x i - y i, y j - y i⟫ ≤ θ j) :
    ∃ F : Component d, ∀ i, F.g (x i) = x i - y i ∧
      F.f (x i) = θ i + ‖x i - y i‖ ^ 2 / 2 := by
  let A := fun i (z : State d) ↦ θ i + ⟪x i - y i, z - y i⟫
  let S := Finset.univ.sup' Finset.univ_nonempty A
  let H := fun z ↦ max 0 (S z)
  have leS (i : ι) (z : State d) : A i z ≤ S z := by
    unfold S
    rw [Finset.sup'_apply]
    exact Finset.le_sup' (fun j ↦ A j z) (Finset.mem_univ i)
  have Sle (z : State d) (a : ℝ) (h : ∀ i, A i z ≤ a) : S z ≤ a := by
    unfold S
    rw [Finset.sup'_apply]
    exact Finset.sup'_le _ _ (fun i _ ↦ h i)
  have hc : Continuous S :=
    Continuous.finset_sup' _ fun i _ ↦ continuous_const.add
      (continuous_const.inner (continuous_id.sub continuous_const))
  have hv : ConvexOn ℝ univ S := by
    refine ⟨convex_univ, ?_⟩
    intro z _ w _ a b ha hb hab
    apply Sle
    intro i
    have h : A i (a • z + b • w) = a * A i z + b * A i w := by
      dsimp only [A]
      rw [show a • z + b • w - y i = a • (z - y i) + b • (w - y i) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul],
        inner_add_right, inner_smul_right, inner_smul_right]
      linarith [congrArg (· * θ i) hab]
    rw [h]
    exact add_le_add (mul_le_mul_of_nonneg_left (leS i z) ha)
      (mul_le_mul_of_nonneg_left (leS i w) hb)
  have hvH : ConvexOn ℝ univ H := (convexOn_const 0 (convex_univ : Convex ℝ _)).sup hv
  have h0 : H 0 = 0 := by
    apply max_eq_left
    apply Sle
    intro i
    simp only [A, zero_sub, inner_neg_right]
    linarith [ho i]
  obtain ⟨F, hF⟩ := envelope (H := H) (continuous_const.max hc) hvH
    (fun _ ↦ le_max_left _ _) h0
  refine ⟨F, fun i ↦ ?_⟩
  have hy : H (y i) = θ i := by
    refine le_antisymm (max_le (hn i) (Sle _ _ (hpair · i))) ?_
    simpa only [A, sub_self, inner_zero_right, add_zero] using
      (leS i (y i)).trans (le_max_right 0 (S (y i)))
  have hs : Supports H (y i) (x i - y i) := by
    intro z
    rw [hy]
    exact (leS i z).trans (le_max_right _ _)
  simpa only [hy] using hF _ _ hs

end LastIterate.Lower
