import Bridge
import CoreProof

/-!
# Alaoglu–Erdős on rational powers of primes

Specialize the proof of Four Exponentials in openai/math, family 382.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md
-/

namespace ColossallyAbundantNumber

theorem alaoglu_erdos_prime_powers_rational_conjecture (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) :
    ∃ k : ℤ, x = k := by
  exact AlaogluErdos.of_four_exponentials
    OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture p q x hp hq hpq hr₁ hr₂

end ColossallyAbundantNumber
