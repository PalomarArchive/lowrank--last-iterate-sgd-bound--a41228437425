module

public import LastIterate.Lower.Independent
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Exact Gaussian features on a finite set of histories

Entrywise exponential preserves positive semidefiniteness by the Schur product
theorem and a limit of entrywise powers. Factoring the resulting real Gram
matrix yields finite-dimensional features, with no approximation of the kernel.
-/

@[expose] public section

namespace LastIterate.Lower.Gaussian

open Filter Matrix Real
open scoped Topology RealInnerProductSpace MatrixOrder

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rank_one (v : ι → ℝ) : (Matrix.of fun i j ↦ v i * v j).PosSemidef := by
  simpa only [show (Matrix.gram ℝ v) = Matrix.of (fun i j ↦ v i * v j) by
    ext i j; rw [gram_apply, Real.inner_apply, of_apply]] using Matrix.posSemidef_gram ℝ v

theorem entry_power {A : Matrix ι ι ℝ} (ha : A.PosSemidef) (n : ℕ) :
    (Matrix.of fun i j ↦ A i j ^ n).PosSemidef := by
  induction n with
  | zero => simpa using rank_one (fun _ : ι ↦ 1)
  | succ n ih =>
    have he : (Matrix.of fun i j ↦ A i j ^ (n+1)) =
        (Matrix.of fun i j ↦ A i j ^ n) ⊙ A := by
      ext i j
      simp only [hadamard_apply, of_apply, pow_succ]
    rw [he]
    exact ih.hadamard ha

theorem entry_exp {A : Matrix ι ι ℝ} (ha : A.PosSemidef) :
    (Matrix.of fun i j ↦ exp (A i j)).PosSemidef := by
  let f (n : ℕ) := Matrix.of fun i j ↦ (1 + A i j / n)^n
  have he (n : ℕ) : (f n).PosSemidef := by
    have hh : (Matrix.of fun i j ↦ 1 + A i j / n) =
        (Matrix.of fun _ _ : ι ↦ (1:ℝ)*1) + (n:ℝ)⁻¹ • A := by
      ext i j
      simp [div_eq_inv_mul]
    exact entry_power (A := Matrix.of fun i j ↦ 1 + A i j / n)
      (hh.symm ▸ (rank_one (fun _ : ι ↦ 1)).add (ha.smul (by positivity : 0 ≤ (n:ℝ)⁻¹))) n
  have ht : Tendsto f atTop (𝓝 (Matrix.of fun i j ↦ exp (A i j))) := by
    exact tendsto_pi_nhds.mpr (fun i ↦ tendsto_pi_nhds.mpr
      (fun j ↦ Real.tendsto_one_add_div_pow_exp (A i j)))
  exact Matrix.posSemidef_is_closed.mem_of_tendsto ht (Eventually.of_forall he)

theorem kernel_psd (v : ι → E) {k : ℝ} (hk : 0 < k) :
    (Matrix.of fun i j ↦ exp (-‖v i - v j‖^2 / (2*k))).PosSemidef := by
  let g (i : ι) := exp (-‖v i‖^2 / (2*k))
  have hh := (rank_one g).hadamard (entry_exp
    ((Matrix.posSemidef_gram ℝ v).smul (inv_pos.mpr hk).le))
  convert hh using 1
  ext i j
  simp only [hadamard_apply, of_apply, g, Matrix.smul_apply, smul_eq_mul, gram_apply,
    norm_sub_sq_real, ← Real.exp_add]
  congr 1
  ring

theorem features (v : ι → E) {k : ℝ} (hk : 0 < k) :
    ∃ Z : ι → State (Fintype.card ι), ∀ i j,
      ⟪Z i, Z j⟫ = exp (-‖v i - v j‖^2 / (2*k)) := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (kernel_psd v hk).nonneg
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun i ↦ WithLp.toLp 2 (fun j ↦ B (e j) i), ?_⟩
  intro i j
  have hh := congrArg (fun A : Matrix ι ι ℝ ↦ A i j) hB
  simp only [of_apply, star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial] at hh
  rw [hh, PiLp.inner_apply]
  simp only [Real.inner_apply]
  exact e.sum_comp (fun a ↦ B a i * B a j)

end LastIterate.Lower.Gaussian
