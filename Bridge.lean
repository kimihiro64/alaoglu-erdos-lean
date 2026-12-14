import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rational powers of distinct primes

The reduction and logarithm lemma adapt @LordMike's accepted R1.
The valuation proof adapts the accepted R1.H2. Sources via Left to Solve:
https://github.com/lefttosolve2/open-math-agents/blob/9b46d1823f5811896172f79615ce2bd0829f9b9b/reductions/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/9b46d1823f5811896172f79615ce2bd0829f9b9b/proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H2.lean

The explicit binders below remove the dependency on Formal Conjectures.
-/

namespace AlaogluErdos

/-- The four exponentials conjecture. -/
def FourExponentials : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

/-- A rational power of a prime that is rational has an integer exponent. -/
theorem rational_exponent :
  ∀ (p : ℕ) (t : ℚ), p.Prime → (∃ r : ℚ, (p : ℝ) ^ (t : ℝ) = r) → ∃ k : ℤ, t = k := by
  intro p t hp ⟨r, hr⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have ht : (t : ℝ) * (t.den : ℝ) = (t.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num t
  have heq : (r : ℝ) ^ t.den = (p : ℝ) ^ t.num := by
    rw [← hr, ← Real.rpow_mul_natCast hp0, ht, Real.rpow_intCast]
  have hrat : r ^ t.den = (p : ℚ) ^ t.num := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact heq
  have hv := congrArg (padicValRat p) hrat
  rw [padicValRat.pow, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one] at hv
  refine ⟨padicValRat p r, ?_⟩
  apply (mul_left_inj' (show (t.den : ℚ) ≠ 0 by positivity)).mp
  calc
    t * t.den = (t.num : ℚ) := Rat.mul_den_eq_num t
    _ = (padicValRat p r : ℚ) * t.den := by
      exact_mod_cast hv.symm.trans (mul_comm _ _)

/-- The logarithms of two distinct primes are linearly independent over `ℚ`. -/
lemma log_indep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (s t : ℚ)
    (h : (s : ℝ) * Real.log p + (t : ℝ) * Real.log q = 0) : s = 0 ∧ t = 0 := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  by_cases ht : t = 0
  · subst ht
    simp only [Rat.cast_zero, zero_mul, add_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact ⟨by exact_mod_cast h, rfl⟩
    · exact absurd h hlp.ne'
  exfalso
  -- log q = c * log p with c = -s / t a positive rational
  set c : ℚ := -s / t with hc
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hcq : Real.log q = (c : ℝ) * Real.log p := by
    rw [hc]
    push_cast
    field_simp
    linarith
  have hcpos : 0 < c := by
    have : 0 < (c : ℝ) := by
      by_contra hneg
      have : (c : ℝ) * Real.log p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hlp.le
      linarith
    exact_mod_cast this
  have hnum : 0 < c.num := Rat.num_pos.mpr hcpos
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hm0 : 0 < m := by omega
  have hcm : (c : ℝ) = (m : ℝ) / (c.den : ℝ) := by
    have h1 : (c : ℝ) = ((c.num : ℚ) / (c.den : ℚ) : ℚ) := by rw [Rat.num_div_den]
    rw [h1, hm]
    push_cast
    rfl
  have hden : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  have hlog : Real.log ((q : ℝ) ^ c.den) = Real.log ((p : ℝ) ^ m) := by
    rw [Real.log_pow, Real.log_pow, hcq, hcm]
    field_simp
  have hpow : (q : ℝ) ^ c.den = (p : ℝ) ^ m :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by have := hq.pos; positivity))
      (Set.mem_Ioi.mpr (by have := hp.pos; positivity)) hlog
  have hnat : q ^ c.den = p ^ m := by exact_mod_cast hpow
  have hdvd : q ∣ p ^ m := by
    rw [← hnat]
    exact dvd_pow_self q c.den_pos.ne'
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  exact hpq this.symm

theorem of_four_exponentials (four : FourExponentials) (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) :
    ∃ k : ℤ, x = k := by
  by_cases hx : Irrational x
  · exfalso
    obtain ⟨r₁, h₁⟩ := hr₁
    obtain ⟨r₂, h₂⟩ := hr₂
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hX : LinearIndependent ℚ ![((Real.log p : ℝ) : ℂ), ((Real.log q : ℝ) : ℂ)] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      apply log_indep hp hq hpq s t
      have h' : (((s : ℝ) * Real.log p + (t : ℝ) * Real.log q : ℝ) : ℂ) = 0 := by
        rw [← hst]
        simp only [Rat.smul_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast]
      exact Complex.ofReal_eq_zero.mp h'
    have hY : LinearIndependent ℚ ![(1 : ℂ), (x : ℂ)] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hre : (s : ℝ) + (t : ℝ) * x = 0 := by
        have h' : (((s : ℝ) + (t : ℝ) * x : ℝ) : ℂ) = 0 := by
          rw [← hst]
          simp only [Rat.smul_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast,
            mul_one]
        exact Complex.ofReal_eq_zero.mp h'
      by_cases ht : t = 0
      · subst ht
        simp only [Rat.cast_zero, zero_mul, add_zero] at hre
        exact ⟨by exact_mod_cast hre, rfl⟩
      · exfalso
        have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
        apply hx
        refine ⟨-s / t, ?_⟩
        push_cast
        field_simp
        linarith
    obtain ⟨i, j, hij⟩ := four _ _ hX hY
    apply hij
    have key : ∀ r : ℚ, IsAlgebraic ℚ ((r : ℝ) : ℂ) := fun r => by
      have := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r
      simpa using this
    have e1 : Complex.exp ((Real.log p : ℝ) : ℂ) = (((p : ℚ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hp0]
      simp
    have e2 : Complex.exp ((Real.log q : ℝ) : ℂ) = (((q : ℚ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hq0]
      simp
    have e3 : Complex.exp (((Real.log p : ℝ) : ℂ) * (x : ℂ)) = ((r₁ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← h₁, Real.rpow_def_of_pos hp0]
    have e4 : Complex.exp (((Real.log q : ℝ) : ℂ) * (x : ℂ)) = ((r₂ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← h₂, Real.rpow_def_of_pos hq0]
    fin_cases i <;> fin_cases j
    · show IsAlgebraic ℚ (Complex.exp (((Real.log p : ℝ) : ℂ) * 1))
      rw [mul_one, e1]
      exact key p
    · show IsAlgebraic ℚ (Complex.exp (((Real.log p : ℝ) : ℂ) * (x : ℂ)))
      rw [e3]
      exact key r₁
    · show IsAlgebraic ℚ (Complex.exp (((Real.log q : ℝ) : ℂ) * 1))
      rw [mul_one, e2]
      exact key q
    · show IsAlgebraic ℚ (Complex.exp (((Real.log q : ℝ) : ℂ) * (x : ℂ)))
      rw [e4]
      exact key r₂
  · rw [Irrational, not_not] at hx
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨k, hk⟩ := rational_exponent p t hp hr₁
    exact ⟨k, by rw [hk]; push_cast; rfl⟩

end AlaogluErdos
