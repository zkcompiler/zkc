import Zkc.Core.Service.Served
import Zkc.Tests.Core.Shapes

/-!
A service that answers requests in place, on a service written for the test.

The service answers a request of key `9` that carries one natural and asks a natural: twice the
natural where it is below ten, and no reply where it is not (a check that fails). A role under
it gets the answer with no effect below (`served_reply`) or stops with reason `reject`
(`served_stop`); a request of another key, and one that another role hears, go below as they
are (`unserved_key`, `unserved_heard`). The same on the protocol's side, where a stop names the
owner (`protocol_reply`, `protocol_stop`), and a request of a role that is not served goes
below (`protocol_other_owner`). The service is a line for two roles (`doublingLine`).
-/

namespace Zkc.Core.ServedTests
open Zkc.Core Zkc.Core.Shapes

/-- The service's one entry: at key `9`, from a natural to a natural, twice a natural below
ten and a rejection at the request at ten or more. -/
def doublingEntry : Service.Entry plainModel where
  key := ⟨9⟩
  operand := .nat
  result := .nat
  run n at_ := if n < 10 then .ok (2 * n) else .error (.declared .reject at_)

def doubling : Service plainModel := Service.ofEntries [doublingEntry]

def here : Occurrence := ⟨[], ⟨2⟩⟩

/-- A role asks the service of the key, with the hearers, about a natural, and returns the
reply. -/
def asks (key : Key) (hearers : List Role) (n : Nat) : Program plainModel Nat :=
  .call (.own (.request key) hearers here [.nat] (.cons n .nil) .nat) fun v => .done v

theorem served_reply : doubling.onRole.run (asks ⟨9⟩ [] 3) () = .done (6, ()) := rfl

theorem served_stop : doubling.onRole.run (asks ⟨9⟩ [] 12) () = .halt (.declared .reject here) :=
  rfl

theorem unserved_key :
    doubling.onRole.run (asks ⟨8⟩ [] 3) () =
      .call (.own (.request ⟨8⟩) [] here [.nat] (.cons 3 .nil) .nat) fun v => .done (v, ()) :=
  rfl

theorem unserved_heard :
    doubling.onRole.run (asks ⟨9⟩ [1] 3) () =
      .call (.own (.request ⟨9⟩) [1] here [.nat] (.cons 3 .nil) .nat) fun v => .done (v, ()) :=
  rfl

/-- The protocol's event of the same request, owned by a role. -/
def asked (owner : Role) (n : Nat) : Protocol plainModel Nat :=
  .call (.given (.request ⟨9⟩) owner [] here [.nat] (.cons n .nil) .nat) fun v => .done v

theorem protocol_reply : (doubling.onProtocol [0, 1]).run (asked 0 3) () = .done (6, ()) := rfl

theorem protocol_stop :
    (doubling.onProtocol [0, 1]).run (asked 1 12) () = .halt ([1], .declared .reject here) := rfl

theorem protocol_other_owner :
    (doubling.onProtocol [0, 1]).run (asked 2 3) () =
      .call (.given (.request ⟨9⟩) 2 [] here [.nat] (.cons 3 .nil) .nat) fun v => .done (v, ()) :=
  rfl

/-- The service as a line of a scheme whose prover is role 0 and whose verifier is role 1. -/
def doublingLine : Line plainModel 0 1 := doubling.line 0 1

/-- The role that is served below asks nothing that the service answers. -/
example : (doubling.onRole.run (asks ⟨9⟩ [] 3) ()).Each (fun _ _ => True)
    (fun op => ¬ doubling.Serves op) (fun _ => True) (fun _ => True) :=
  doubling.onRole_unserved _

/-- The request of the test is one that the service answers, so the statement above is about
something. -/
example : doubling.Serves (.own (.request ⟨9⟩) [] here [.nat] (.cons 3 .nil) .nat) :=
  (rfl : (doubling.answer ⟨9⟩ [.nat] (.cons 3 .nil) .nat here).isSome = true)

/-- Inside a retry: the role's side lets attempts through, and no stop of it is an abort, so a
retry around the role takes no rejection of the service for an attempt to repeat. -/
example : doubling.onRole.LetsAttemptsThrough := doubling.onRole_through

example : RoleLine.StopsOnly (M := plainModel) ⟨Unit, .ok (), doubling.onRole⟩
    (fun why => why.isAbort = false) :=
  doubling.roleLine_stops <| Service.ofEntries_stops _ fun e inside n at_ why stops => by
    obtain rfl := List.mem_singleton.mp inside
    unfold doublingEntry at stops
    simp only at stops
    split at stops
    · cases stops
    · cases stops; rfl

/-- A service with no entry leaves a role as it is. -/
example : (Service.ofEntries (M := plainModel) []).onRole.run (asks ⟨9⟩ [] 3) () =
    (asks ⟨9⟩ [] 3).map (·, ()) :=
  Service.ofEntries_nil_run _

end Zkc.Core.ServedTests
