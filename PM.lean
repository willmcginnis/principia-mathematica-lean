-- Principia Mathematica in Lean 4. One entry file per volume; Vol. II and III to follow.
import PM.Vol1
-- ✱9 by its own method, alongside ✱10's, and the check that the two agree
import PM.Found9
-- ✱1–✱5 again, generated, with the type of variable names a parameter: no String (docs/GENERIC_TWIN.md);
-- and the check that it gives each of the 193 released ✱1–✱5 propositions at String (✱1·2–✱1·6 and the
-- 188 theorems of the replay files; not the three results about the system, which concern the semantics)
import PM.Generic
import PM.GenericInstances
