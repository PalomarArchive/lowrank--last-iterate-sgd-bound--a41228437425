module

public import LastIterate.Lower.GaussianWords
public import LastIterate.Lower.Endpoint

/-!
# Orthogonal sums of finite histories

A product between the source update and a target state is additive over blocks.
We use the same two identities to handle the auxiliary label coordinates, their
sum across dyadic scales, and the final combination with the ordinary records.
-/

@[expose] public section

namespace LastIterate.Lower

open Real Finset
open scoped RealInnerProductSpace

variable {n d e : ℕ} {ι : Type} [Fintype ι] {D : ι → ℕ}

noncomputable def join (x : State d) (y : State e) : State (d+e) :=
  WithLp.toLp 2 (Fin.append (fun i ↦ x i) (fun j ↦ y j))

theorem join_inner (x x' : State d) (y y' : State e) :
    ⟪join x y, join x' y'⟫ = ⟪x,x'⟫ + ⟪y,y'⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_add, PiLp.inner_apply, PiLp.inner_apply]
  simp [join, Fin.append_left, Fin.append_right]

theorem join_norm (x : State d) (y : State e) :
    ‖join x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, join_inner]

noncomputable def bundle (x : ∀ i, State (D i)) :
    State (Fintype.card (Σ i, Fin (D i))) :=
  WithLp.toLp 2 (fun j ↦
    let a := (Fintype.equivFin (Σ i, Fin (D i))).symm j
    x a.1 a.2)

theorem bundle_inner (x y : ∀ i, State (D i)) :
    ⟪bundle x, bundle y⟫ = ∑ i, ⟪x i, y i⟫ := by
  rw [PiLp.inner_apply]
  exact ((Fintype.equivFin (Σ i, Fin (D i))).symm.sum_comp
    (fun a ↦ ⟪x a.1 a.2, y a.1 a.2⟫)).trans (by
      rw [Fintype.sum_sigma]
      simp only [PiLp.inner_apply])

theorem bundle_norm (x : ∀ i, State (D i)) : ‖bundle x‖^2 = ∑ i, ‖x i‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, bundle_inner]

noncomputable def selfProduct (Y : Word n → State d) (i : Fin n) (w : Word n) :=
  ⟪Y w - Y (w ++ [i]), Y (w ++ [i])⟫

noncomputable def directedProduct (Y : Word n → State d) (i : Fin n) (w v : Word n) :=
  ⟪Y w - Y (w ++ [i]), Y (v ++ [i]) - Y (w ++ [i])⟫

theorem self_join (X : Word n → State d) (Y : Word n → State e) (i : Fin n) (w : Word n) :
    selfProduct (fun u ↦ join (X u) (Y u)) i w = selfProduct X i w + selfProduct Y i w := by
  simp only [selfProduct, inner_sub_left, join_inner]
  ring

theorem directed_join (X : Word n → State d) (Y : Word n → State e) (i : Fin n)
    (w v : Word n) :
    directedProduct (fun u ↦ join (X u) (Y u)) i w v =
      directedProduct X i w v + directedProduct Y i w v := by
  simp only [directedProduct, inner_sub_right, inner_sub_left, join_inner]
  ring

theorem self_bundle (X : ∀ a, Word n → State (D a)) (i : Fin n) (w : Word n) :
    selfProduct (fun u ↦ bundle (fun a ↦ X a u)) i w = ∑ a, selfProduct (X a) i w := by
  simp only [selfProduct, inner_sub_left, bundle_inner, sum_sub_distrib]

theorem directed_bundle (X : ∀ a, Word n → State (D a)) (i : Fin n) (w v : Word n) :
    directedProduct (fun u ↦ bundle (fun a ↦ X a u)) i w v =
      ∑ a, directedProduct (X a) i w v := by
  simp only [directedProduct, inner_sub_right, inner_sub_left, bundle_inner, sum_sub_distrib]

theorem self_scale (X : Word n → State d) (i : Fin n) (w : Word n) (c : ℝ) :
    selfProduct (fun u ↦ c • X u) i w = c^2 * selfProduct X i w := by
  rw [selfProduct, ← smul_sub, real_inner_smul_left, real_inner_smul_right, selfProduct]
  ring

theorem directed_scale (X : Word n → State d) (i : Fin n) (w v : Word n) (c : ℝ) :
    directedProduct (fun u ↦ c • X u) i w v = c^2 * directedProduct X i w v := by
  rw [directedProduct, ← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right,
    directedProduct]
  ring

end LastIterate.Lower
