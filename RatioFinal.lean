import PrimeCore
import RatioBridge

/-! # The two-sided Alaoglu–Erdős prime-ratio conjecture -/

namespace ColossallyAbundantNumber

theorem alaoglu_erdos_colossally_abundant_prime_ratio_conjecture (m n : ℕ)
    (h : AreConsecutiveColossallyAbundant m n) :
    ∃ p : ℕ, p.Prime ∧ n = p * m := by
  exact ratio_of_rational alaoglu_erdos_prime_powers_rational_conjecture m n h

end ColossallyAbundantNumber
