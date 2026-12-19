module

import LastIterate.Lower.Simultaneous
import Lean.Util.CollectAxioms

/-!
# Inspect the sharpness results

Print the exact rates, sampling laws and statements of the public theorems.
Check every imported lower-bound declaration against the project's axiom list.
-/

open LastIterate LastIterate.Lower LastIterate.Lower.Construction

#print LastIterate.ell
#print LastIterate.lam
#print polylog
#print SGDProblem
#print SGDProblem.run
#print SGDProblem.wrRisk
#print SGDProblem.worRisk
#print InterpolationClaim
#print Achieves
#print SharpWOR
#print SharpWR
#print ImprovedWOR
#print ImprovedWR
#print AtRadius
#print gradientMean
#print wrGradient
#print worGradient
#check sharp_wr
#check sharp_wor
#check sharp_interpolation
#check no_power_saving
#check fixed_radius
#check gradient_lower
#check simultaneous
#print axioms sharp_wr
#print axioms sharp_wor
#print axioms sharp_interpolation
#print axioms no_power_saving
#print axioms fixed_radius
#print axioms gradient_lower
#print axioms simultaneous
#print axioms uniform_comparisons
#print axioms ideal_family
#print axioms wave_family
#print axioms Mature.base_margin
#print axioms Mature.drift_forward
#print axioms Mature.smooth_short
#print axioms Mature.wave_estimate
#print axioms Gaussian.linear_margin_exists
#print axioms Mature.ideal_error
#print axioms Compatible.transfer_wr
#print axioms Compatible.transfer

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if (`LastIterate.Lower).isPrefixOf name then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} uses forbidden axiom {axiomName}"
      checked := checked + 1
  if checked == 0 then
    throwError "No lower-bound declarations were audited"
  logInfo m!"Axiom audit passed for {checked} lower-bound declarations."
