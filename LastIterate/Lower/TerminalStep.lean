module

public import LastIterate.Lower.FixedRadius

/-!
# A lower bound on the size of every fresh terminal gradient

The main record starts at zero on an unused letter. After the query that
letter has rank zero and the entire last amplitude enters its coordinate.
-/

@[expose] public section

namespace LastIterate.Lower

open Real Finset Filter
open scoped RealInnerProductSpace

variable {n T m d e : ℕ} {p : Construction.Params}

theorem join_lower (x x' : State d) (y y' : State e) :
    ‖x-x'‖^2 ≤ ‖join x y - join x' y'‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,join_inner,join_norm,join_norm]
  linarith only [show 0 ≤ ‖y‖^2 - 2*⟪y,y'⟫ + ‖y'‖^2 by
    rw [← norm_sub_sq_real]; exact sq_nonneg _]

theorem Profiles.step_coord {K A : Type} [Fintype K] [Fintype A]
    (P : Profiles K A) (k : K) (w v : Word m) (i : Fin m) :
    (P.record k w.length (ranks w i).val - P.record k v.length (ranks v i).val)^2 ≤
    ‖P.state w - P.state v‖^2 := by
  let j := Fintype.equivFin (Coords m K A) (.inr (k,i))
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp only [Real.inner_apply,← sq]
  apply le_trans _ (single_le_sum (f := fun l ↦ ((P.state w - P.state v) l)^2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ j))
  simp [j,state]

def TerminalStep (T : ℕ) (y : Word m → State d) (G : ℝ) : Prop :=
  ∀ i w, Fresh T i w → w.length + 1 = T → G ≤ ‖y w - y (w ++ [i])‖^2

theorem TerminalStep.rescale {y : Word m → State d} {G : ℝ} (h : TerminalStep T y G) (a : ℝ) :
    TerminalStep T (fun w ↦ a • y w) (a^2 * G) := by
  intro i w hw hl
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left (h i w hw hl) (sq_nonneg _)

namespace Construction

theorem Mature.final_weight (h : Mature p n) (hp : Allowed p) :
    p.ζ * ell n / 1000 ≤ (data p n).age 0 n 0 := by
  have hh : ell n ≤ L n := by
    apply Real.log_le_log (by positivity : 0 < (n:ℝ)+2)
    unfold N
    push_cast
    exact add_le_add_right (by exact_mod_cast h.padding : (2:ℝ) ≤ pad n) _
  have he : p.ζ * ell n / 1000 ≤ amp p n (5*stages n) := by
    rw [show 5*stages n = 4*stages n+stages n by omega,amp_after,fast]
    linarith only [mul_le_mul_of_nonneg_left (hh.trans (log_upper h.pos h.many)) hp.late.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (stages n)) h.slow0]
  have hu : amp p n (5*stages n) ≤ main p n n 0 := by
    let i : Fin (5*stages n+1) := ⟨5*stages n,Nat.lt_succ_self _⟩
    simp only [main,pow_zero,mul_one]
    apply le_trans _ (single_le_sum (f := fun j : Fin (5*stages n+1) ↦ mainWeight p n n j.val)
      (fun j _ ↦ mul_nonneg (amp_nonneg hp.toValid h.many j.val) (le_max_right _ _))
      (mem_univ i))
    simp [mainWeight,z_final h.pos h.many,i]
  change _ ≤ main p n n 0 + floorCoeff n * Q (wmax n)^0
  rw [pow_zero,mul_one]
  exact (he.trans hu).trans (le_add_of_nonneg_right (by unfold floorCoeff; positivity))

theorem Mature.terminal_step (h : Mature p n) (hp : Allowed p) (Y : Word m → State d) :
    TerminalStep n (commonState p n Y) ((p.ζ * ell n / 1000)^2) := by
  intro i w hw hl
  rw [commonState,commonState]
  apply le_trans _ (join_lower _ _ _ _)
  apply le_trans _ ((data p n).core.step_coord 0 w (w ++ [i]) i)
  have he : (ranks (w ++ [i]) i).val = 0 := by
    rw [ranks_append,Fin.coe_cycleRange_of_le (le_refl _),ite_eq_left rfl]
  have hh := unused_rank w hw.1 i hw.2.1
  simp only [Blocks.core,Record.used,he,List.length_append,List.length_singleton,hl,
    ite_eq_right hh.not_gt,ite_eq_left h.pos,zero_sub,neg_sq]
  have hz := hp.late
  have hu := zero_lt_one.trans_le (one_le_ell h.pos)
  exact pow_le_pow_left₀ (by positivity) (h.final_weight hp) 2

end Construction

end LastIterate.Lower
