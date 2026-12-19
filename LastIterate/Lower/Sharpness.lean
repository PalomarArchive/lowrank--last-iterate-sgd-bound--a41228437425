module

public import LastIterate.Main
public import LastIterate.Lower.WaveEstimate

/-!
# Sharp last-iterate population bounds at the interpolating step

The step is the reciprocal of the smoothness constant. The lower bounds use
populations of size T³ for independent sampling and T for a full pass.
-/

@[expose] public section

namespace LastIterate.Lower

namespace Construction

theorem late_family : LateFamily := wave_family.late

theorem ideal_family : IdealFamily := late_family.ideal

theorem uniform_comparisons : UniformComparisons := ideal_family.interval.tail.uniform

end Construction

theorem sharp_wr : SharpWR := Construction.ideal_family.sharp.1

theorem sharp_wor : SharpWOR := Construction.ideal_family.sharp.2

/-- Matching upper and lower rates for the original population risks. -/
theorem sharp_interpolation : InterpolationClaim ∧ SharpWR ∧ SharpWOR :=
  ⟨interpolationClaim, sharp_wr, sharp_wor⟩

/-- No fixed positive saving on the third power is possible in either sampling law. -/
theorem no_power_saving {δ : ℝ} (hδ : 0 < δ) : ¬ ImprovedWR δ ∧ ¬ ImprovedWOR δ :=
  ⟨sharp_wr.no_power_saving hδ, sharp_wor.no_power_saving hδ⟩

end LastIterate.Lower
