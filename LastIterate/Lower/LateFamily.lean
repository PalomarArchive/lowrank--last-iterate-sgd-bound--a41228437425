module

public import LastIterate.Lower.LateMargin

/-!
# Reduction of both population bounds to one normalized late estimate
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {c C : ℝ}

/-- Only the four constants η, ρ, ε and ω enter the late estimate. -/
def LateFamily : Prop :=
  ∃ (p : Params) (c C : ℝ), Allowed p ∧ 0 < c ∧ 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, LateComparisons p c C n

noncomputable def tune (p : Params) (σ ζ : ℝ) : Params :=
  { p with K := 10^20, γ := 1/10^50, ζ₀ := 1/10^50, σ := σ, ζ := ζ }

theorem tune_primed (hp : Allowed p) {σ ζ : ℝ} (hs : σ ∈ Set.Icc (0:ℝ) 1)
    (hf : ζ ∈ Set.Ioc (0:ℝ) 1) : Primed (tune p σ ζ) where
  early := by norm_num [tune]
  late := hf.1
  small := hp.small
  frequency := hp.frequency
  gamma := by norm_num [tune,Set.mem_Icc]
  rho := hp.rho
  sigma := hs
  eta := hp.eta
  slow_le := by norm_num [tune]
  fast_le := hf.2
  omega := hp.omega
  K_eq := rfl
  gamma_pos := by norm_num [tune]
  tiny := by norm_num [tune]
  slow := by norm_num [tune]

theorem tune_late (p : Params) (σ ζ c C : ℝ) (n : ℕ) :
    LateComparisons (tune p σ ζ) c C n ↔ LateComparisons p c C n := by
  rfl

theorem tune_exists (hp : Allowed p) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ σ ζ, Primed (tune p σ ζ) ∧ σ * (C + 13000000000) ≤ baseCoeff (tune p σ ζ) ∧
      ζ^2 ≤ σ * c := by
  let a := baseCoeff (tune p 1 1)
  have ha : 0 < a := (tune_primed hp (σ := 1) (ζ := 1)
    ⟨zero_le_one, le_rfl⟩ ⟨zero_lt_one,le_rfl⟩).baseCoeff_pos
  let σ := min 1 (a / (C + 13000000000))
  have hs : 0 < σ := by unfold σ; positivity
  let ζ := min 1 (σ * c)
  have hf : 0 < ζ := by unfold ζ; positivity
  refine ⟨σ,ζ,tune_primed hp ⟨hs.le,min_le_left _ _⟩ ⟨hf,min_le_left _ _⟩,?_,?_⟩
  · exact (le_div_iff₀ (by positivity : 0 < C + 13000000000)).mp (min_le_right 1
      (a / (C + 13000000000)))
  rw [sq]
  exact (mul_le_of_le_one_right hf.le (show ζ ≤ 1 from min_le_left _ _)).trans (min_le_right _ _)

theorem LateFamily.ideal (h : LateFamily) : IdealFamily := by
  obtain ⟨p,c,C,hp,hc,hC,he⟩ := h
  obtain ⟨σ,ζ,hq,hs,hf⟩ := tune_exists hp hc hC
  apply ideal_of_remaining hq.toAllowed hq.K_nonneg hq.gamma_pos
  filter_upwards [eventually_mature hq.toValid, B_tendsto.eventually
    (eventually_ge_atTop (10^20)),he] with n hm hb hh
  exact hm.remaining hq hb hC hs hf ((tune_late p σ ζ c C n).mpr hh)

theorem LateFamily.sharp (h : LateFamily) : SharpWR ∧ SharpWOR := h.ideal.sharp

theorem LateFamily.no_power_saving (h : LateFamily) {δ : ℝ} (hd : 0 < δ) :
    ¬ ImprovedWR δ ∧ ¬ ImprovedWOR δ :=
  h.ideal.no_power_saving hd

end LastIterate.Lower.Construction
