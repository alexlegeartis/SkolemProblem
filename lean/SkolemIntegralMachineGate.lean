import SkolemIntegralMachineGateUse
import SkolemIntegralMachineGatePR

/-! The machine predicate and the semantic integrality theorem use the
same geometry header and the dedicated integrality code. -/

namespace OSP.Skolem.IntegralMachine
open SegreDecode

theorem pr_integral {T : Type} [Primcodable T] : Primrec₂ (integral (T := T)) := by
  change Primrec₂ (fromJob (T := T) density geoProjective)
  exact pr_fromJob pr_density pr_geoProjective

#print axioms pr_integral
end OSP.Skolem.IntegralMachine
