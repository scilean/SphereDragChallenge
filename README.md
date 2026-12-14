# The sphere drag challenge

Write a program that computes the drag on a sphere moving through a viscous fluid, and prove that
its output is within 1% of the true value (up to a small absolute tolerance), for every Reynolds
number. The announcement and the motivation are in the [blog post](https://scilean.github.io/blog/).

The statement is formalized in Lean 4 with Mathlib:

- [`SphereDragChallenge/SphereDrag.lean`](SphereDragChallenge/SphereDrag.lean): the problem. Navier–Stokes
  flow past the unit sphere, long-time and ensemble averages of the force coefficients, and the
  challenge: `IsCertifiedSolverOn` for a set of Reynolds numbers, `IsCertifiedSolver` for all of them.
- [`SphereDragChallenge/InitialVelocity.lean`](SphereDragChallenge/InitialVelocity.lean): the random
  initial velocity, a no-slip free stream with a small perturbation that breaks the axial symmetry.
- [`SphereDragChallenge/SanityChecks.lean`](SphereDragChallenge/SanityChecks.lean): proofs that the random
  initial velocity is admissible and almost surely not axisymmetric, and that the ensemble average
  reduces to a single run if almost every run has the same average. Not part of the challenge.

The realistic goal is an interval of Reynolds numbers (`IsCertifiedSolverOn`), the larger the better.
Other partial resolutions are welcome too: the benchmark Reynolds numbers `benchmarkReynoldsNumbers`
(1, 100, 250, 300, 1000), only the mean drag, or a solver generic in the
scalar type that is certified over the real numbers and run with floats.

## Taking part

- A bug in the statement: open an issue. Fixing the statement is the most valuable contribution
  right now.
- A resolution, partial or complete: open an issue with a link to the code and the proof.

## Resolutions

None yet.
