# Checkpoint 14: verified build repair

This commit integrates the repaired Checkpoint 14 overlay on base commit
`ad4662bef1ed80a33e2810e4b270e6e73055de70`. It fixes the original overlay’s
Lean 4.19 compatibility issues without changing the final theorem statements
or the Lean and Mathlib pins.

## Reproduce

1. Check out this version of the repository.
2. Install the project's pinned Lean toolchain and, if desired, fetch Mathlib's
   cache with `lake exe cache get`.
3. Run `bash verify_v05.sh --check-open`.

The script builds the full V05 target, audits 582 declarations and checks the
compatibility entry point. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. See `verification/` for the logs.
