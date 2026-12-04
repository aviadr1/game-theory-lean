/-
# Solution to `CockroachPoker/SinglePass`

Both halves are certificates that the kernel checks by computation, using the
checkers proved sound in `GameTheory/ZeroSumGame.lean`:
`checkNoPureNash` (every pure pair has a profitable deviation) and `checkNash`
(the 50/50 pair is a saddle point with value `0/1`).
-/

import Problems.CockroachPoker.SinglePass

namespace Solutions.CockroachPoker.SinglePass

open GameTheory Games.CockroachPoker

theorem proof : Problems.CockroachPoker.SinglePass.statement :=
  ⟨singlePass.no_pure_nash_of_check (by decide),
    singlePass.nash_of_checkNash coinFlip coinFlip 0 1 (by decide)⟩

end Solutions.CockroachPoker.SinglePass
