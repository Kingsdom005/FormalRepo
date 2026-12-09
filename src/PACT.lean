import PACT.Arch
import PACT.NonInterference
import PACT.Heap
import PACT.Paging
import PACT.Scheduler
import PACT.Interrupts
import PACT.Kernel
import PACT.KernelRefine
import PACT.Core
import PACT.Machine
import PACT.Semantics
import PACT.Safety
import PACT.Credit
import PACT.Footprint
import PACT.MiniC
import PACT.Faults
import PACT.Explore
import PACT.Generic
import PACT.Pattern
import PACT.CExpr
import PACT.CSubset
import PACT.Inheritance
import PACT.FailureWitness
import PACT.PortCost
import PACT.ArchSemantics
import PACT.Scenario
import PACT.Irredundancy

/-!
Machine-checked semantic core of the PACT model.

The public root imports every proof-complete module in this repository: the
abstract core and safety proofs, the executable concrete subsystem models,
the MiniC refinement slice, fault-shape negatives and the bounded audit.
-/
