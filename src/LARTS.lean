import LARTS.Core
import LARTS.Semantics
import LARTS.Safety
import LARTS.Footprint
import LARTS.MiniC
import LARTS.Faults

/-!
Machine-checked semantic core for the LARTS unified execution model.

The public root imports only proof-complete modules.  Legacy exploratory UEM
files remain outside this import graph until their statements are either
reproved or retired.
-/
