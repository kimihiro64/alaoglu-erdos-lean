# Rational prime powers and prime ratios via independent logarithms

This source bundle supplies both independent cases of the [Left to Solve reduction at revision 10a58d1](https://github.com/lefttosolve2/open-math-agents/commit/10a58d1faf153da5052cbc9d4f36d77d69e34b32). The copy in `reductions/` has Git blob `bd4616ed1469d1c7a2ff1fe21bd353f4b47a0909`. The file in `OMAReductions/` keeps all three definitions and the reduction argument and expands the final target over Mathlib for standalone replay.

* `proofs/` holds two independent files. Each proves its assigned predicate as `OMA.solution`. Compile them separately.
* `AlaogluLogs.lean` combines both results, the dependent case and the original all-real-exponent theorem. The three case proofs and final theorem each have an axiom report.
* `vendor/lean/OAI/` holds all 680 source modules required by the logarithm argument. `providers.json` lists the imports, SHA-256 and upstream Git blob for each. The 57 final proof applications appear directly in each proof file.
* `checks.json` records local results. The LTS checker uses Lean 4.33.1. It rejects imports of the additional OAI modules. The standard checker submission consists of the reduction and the dependent-triple proof.

## Argument

Take a rational basis of the span of complex logarithms of algebraic numbers. OpenAI's logarithm-independence result makes this family algebraically independent. A homogeneous product identity among linear forms in this family is a polynomial identity. It therefore survives a rational linear projection. In an identity $ad=bc$, project along the line spanned by $a$. One of $b,c$ must lie on that line. Clearing denominators contradicts the prescribed integer linear independence, with $b=c$ in the triple case.

## Consecutive colossally abundant numbers

[AlaogluRatios.lean](AlaogluRatios.lean) proves both original theorems in a single Lean file using the same vendored modules. It includes the two-sided predicates from the pinned Formal Conjectures source, the explicit-gain reduction of [PR #291508](https://github.com/lefttosolve2/open-math-agents/pull/291508), the full arithmetic proof and the proof that two distinct primes cannot tie. Supply `--with-ratios` for the additional replay. [Local checks](ratio-checks.json) include all seven axiom reports.

## Replay

Use Python 3.12, Git, Lean 4.34.1 at `5045d0056413266e57c625dcd7c365b10e377c52`, and a clean Mathlib checkout at `d13f23b723b8a846827a245b89c10fc7d3f11612` with its pinned packages and matching compiled cache in the standard Lake directories. Supply absolute paths for the executables and checkout. From the extracted source directory, in PowerShell, run

```powershell
$env:PYTHONUTF8 = '1'
$env:PYTHONIOENCODING = 'utf-8'
& $python -I -X utf8 .\verify.py --lean $lean --git $git --mathlib $mathlib --workers 2
```

The default builds the vendored Lean sources offline in a new directory. Each compiler invocation has a 30-minute timeout. The optional `--inspect` checks source hashes and the environment only. The optional `--reuse` takes a trusted directory containing prebuilt `OAI/` objects. It checks the compiler headers but does not recompile the providers. Our local replay used the latter mode with objects previously compiled from the pinned sources. No prebuilt objects are included.
