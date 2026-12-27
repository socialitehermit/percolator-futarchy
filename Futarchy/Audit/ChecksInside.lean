import LeanSVM.Verify.ChecksInside
import Futarchy.GovernanceModule

/-!
# Futarchy.Audit.ChecksInside

No instruction check in `Futarchy.GovernanceModule.dispatch` reads past the end of any account
or instruction buffer.
-/
set_option autoImplicit false

namespace Futarchy.Audit
open LeanSVM LeanSVM.Verify

def FutarchyChecksInside : Prop := ChecksInside Futarchy.GovernanceModule.dispatch

end Futarchy.Audit
