# Two Alaoglu–Erdős conjectures in Lean

The two statements use the binders from [Formal Conjectures, pinned revision 9097e2f](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L172-L185).

* [PrimeCore.lean](PrimeCore.lean) proves that if two distinct primes raised to a common real exponent are rational, then the exponent is an integer.
* [RatioFinal.lean](RatioFinal.lean) proves that consecutive colossally abundant integers have prime ratio. It uses the two-sided maximum over integers strictly greater than one. [Crossing.lean](Crossing.lean) contains the two original predicates.

## Proof outline

[CoreProof.lean](CoreProof.lean) selects the proof of Four Exponentials from [OpenAI family 382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md). It retains the 58 applications needed for that result, in dependency order, with their upstream names. The package includes the 682 imported source modules used by those applications. [sources.json](sources.json) records their upstream Git blob identifiers, SHA-256 hashes and imports.

[Bridge.lean](Bridge.lean) applies Four Exponentials to the logarithms of the two primes and the pair consisting of one and the common exponent. Irrationality would make one of four rational numbers transcendental. For a rational exponent, applying the prime valuation after clearing its denominator gives an integer equal to the exponent.

For the ratio result, consider consecutive maximizers m and n with m < n. At an exponent where their scores agree, any integer below m or above n is bounded by an endpoint score. A strict improvement inside the interval would give a new maximizer strictly between m and n by finite maximization. This proves the common-exponent lemma in [Crossing.lean](Crossing.lean).

[Gain.lean](Gain.lean) proves that the larger maximizer already dominates the integer one. If its score were below one, coprime factorization would force it to be a prime power. The prime-power scores would decrease strictly, so it would be prime. But 2 has a higher score than every larger prime.

[CAFormula.lean](CAFormula.lean) gives the optimal exponents for each prime. [RatioBridge.lean](RatioBridge.lean) excludes two simultaneous ties using the rational prime-powers theorem. Exactly one prime exponent changes, and it increases by one.

## Offline replay

Use Lean 4.34.1 at compiler commit `5045d0056413266e57c625dcd7c365b10e377c52`, Python 3.12 and Git. The only mathematical dependency outside this directory is Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` with its pinned packages and compiled cache in the usual Lake directories. The checker performs no downloads. The source archive requires no OpenAI checkout or prebuilt OpenAI objects.

In PowerShell, set `$python`, `$lean` and `$git` to the absolute paths of the three executables and `$mathlib` to the absolute path of the pinned Mathlib checkout. From this directory run

```powershell
$env:PYTHONUTF8 = '1'
$env:PYTHONIOENCODING = 'utf-8'
& $python .\Replay.py inspect --lean $lean --git $git --mathlib $mathlib
if ($LASTEXITCODE -ne 0) { throw 'Dependency check failed' }
& $python .\Replay.py build --lean $lean --git $git --mathlib $mathlib --workers 4
if ($LASTEXITCODE -ne 0) { throw 'Proof replay failed' }
```

Each compiler invocation has a 30-minute timeout. The worker count controls independent Lean processes. Build products and logs are kept under `build/`. The replay checks the two headline declarations and selected intermediate results in [CoreAudit.lean](CoreAudit.lean) and [RatioAudit.lean](RatioAudit.lean). It requires exactly `propext`, `Classical.choice` and `Quot.sound` in each axiom report.

## Scope

This is a standalone source replay. Neither target depends on a Formal Conjectures placeholder. The Left to Solve checker uses a different toolchain and restricts imports after the assigned module to Mathlib. See the [submission checker](https://github.com/lefttosolve2/open-math-agents/blob/ef22984d77150b9d92d645b68312f8c9261dc00b/tools/lint.py#L857-L899) and [batch procedure](https://github.com/lefttosolve2/open-math-agents/blob/ef22984d77150b9d92d645b68312f8c9261dc00b/tools/batch_pr.sh#L5-L15).

## Attribution

The vendored formalization and the reused reductions retain their upstream attribution. See [NOTICE](NOTICE), [LICENSE](LICENSE) and the individual source headers.
