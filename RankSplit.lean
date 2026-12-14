import CoreProof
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
# Supplement to the rational prime-powers proof

The two propositions below and the proof of the reduction are the Left to
Solve R2 argument with the target expanded over Mathlib. The supplementary
proofs progression and determinant discharge both hypotheses from CoreProof.
After building the main project with Replay.py, compile this optional file
from the same directory using Lean 4.34.1 with the build directory prepended
to the Mathlib search path. The final commands list the axioms of all three results.
-/

-- Reduction ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R2
-- Credit: @kimihiro64

/-!
# Separating the two rational logarithm obstructions

H1 concerns three logarithms in geometric progression. H2 only concerns
four logarithms of positive rationals linearly independent over the integers.
A rational relation on the original four logs gives a nontrivial geometric
progression by multiplying powers. This avoids any hypothesis about complex
exponentials, algebraic values, or arbitrary independent real arguments.
-/

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2

def H1 : Prop :=
  ∀ A B C : ℚ, 0 < A → 0 < B → 0 < C → A ≠ 1 →
    Real.log (B : ℝ) ^ 2 = Real.log (A : ℝ) * Real.log (C : ℝ) →
    ∃ t : ℚ, Real.log (B : ℝ) = (t : ℝ) * Real.log (A : ℝ)

def H2 : Prop :=
  ∀ u v r s : ℚ, 0 < u → 0 < v → 0 < r → 0 < s →
    (∀ a b c d : ℤ, (a : ℝ) * Real.log (u : ℝ) + (b : ℝ) * Real.log (v : ℝ) =
      (c : ℝ) * Real.log (r : ℝ) + (d : ℝ) * Real.log (s : ℝ) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
    Real.log (u : ℝ) * Real.log (s : ℝ) ≠ Real.log (v : ℝ) * Real.log (r : ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7aa0aece79851f8f575268b77f1caf7e78ae0625/proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H2.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7aa0aece79851f8f575268b77f1caf7e78ae0625/reductions/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.lean (via LTS Wiki)
-- Logarithm argument by @LordMike.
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

lemma log_pair {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (a b : ℤ) :
    Real.log ((u ^ a * v ^ b : ℚ) : ℝ) =
      (a : ℝ) * Real.log (u : ℝ) + (b : ℝ) * Real.log (v : ℝ) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  push_cast
  rw [Real.log_mul (zpow_pos hu' a).ne' (zpow_pos hv' b).ne', Real.log_zpow, Real.log_zpow]

theorem main : H1 → H2 → ∀ (p q : ℕ) (x : ℝ), p.Prime → q.Prime → p ≠ q →
    (∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) → (∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) →
    ∃ k : ℤ, x = k := by
  intro gp det p q x hp hq hpq hr₁ hr₂
  obtain ⟨r, hr⟩ := hr₁
  obtain ⟨s, hs⟩ := hr₂
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have pp : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have qp : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have rp : 0 < r := by
    have : (0 : ℝ) < r := hr ▸ Real.rpow_pos_of_pos hp0 x
    exact_mod_cast this
  have sp : 0 < s := by
    have : (0 : ℝ) < s := hs ▸ Real.rpow_pos_of_pos hq0 x
    exact_mod_cast this
  have lr : Real.log (r : ℝ) = x * Real.log p := by rw [← hr, Real.log_rpow hp0]
  have ls : Real.log (s : ℝ) = x * Real.log q := by rw [← hs, Real.log_rpow hq0]
  have dep : ∃ a b c d : ℤ, (a : ℝ) * Real.log p + (b : ℝ) * Real.log q =
      (c : ℝ) * Real.log (r : ℝ) + (d : ℝ) * Real.log (s : ℝ) ∧ ¬ (c = 0 ∧ d = 0) := by
    by_contra none
    have hh := det p q r s pp qp rp sp
    push_cast at hh
    apply hh
    · intro a b c d h
      have z : c = 0 ∧ d = 0 := by
        by_contra hz
        exact none ⟨a,b,c,d,h,hz⟩
      obtain ⟨rfl, rfl⟩ := z
      have h' := log_indep hp hq hpq (a : ℚ) (b : ℚ) (by simpa using h)
      exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2, rfl, rfl⟩
    · rw [lr, ls]
      ring
  obtain ⟨a,b,c,d,hrel,hcd⟩ := dep
  let A := (p : ℚ) ^ c * (q : ℚ) ^ d
  let B := (p : ℚ) ^ a * (q : ℚ) ^ b
  let C := r ^ a * s ^ b
  have la : Real.log (A : ℝ) = (c : ℝ) * Real.log p + (d : ℝ) * Real.log q := by
    simpa [A] using log_pair pp qp c d
  have nz : Real.log (A : ℝ) ≠ 0 := by
    intro h
    rw [la] at h
    have z := log_indep hp hq hpq (c : ℚ) (d : ℚ) (by simpa using h)
    exact hcd ⟨by exact_mod_cast z.1, by exact_mod_cast z.2⟩
  have lb : Real.log (B : ℝ) = (a : ℝ) * Real.log p + (b : ℝ) * Real.log q := by
    simpa [B] using log_pair pp qp a b
  have bx : Real.log (B : ℝ) = x * Real.log (A : ℝ) := by
    rw [lb, hrel, lr, ls, la]
    ring
  have cx : Real.log (C : ℝ) = x * Real.log (B : ℝ) := by
    unfold C
    rw [log_pair rp sp, lr, ls, lb]
    ring
  have na : A ≠ 1 := fun h => nz (by simp [h])
  obtain ⟨t, ht⟩ := gp A B C (mul_pos (zpow_pos pp c) (zpow_pos qp d))
    (mul_pos (zpow_pos pp a) (zpow_pos qp b)) (mul_pos (zpow_pos rp a) (zpow_pos sp b)) na
    (by rw [cx, bx]; ring)
  have xt := mul_right_cancel₀ nz (bx.symm.trans ht)
  obtain ⟨k, hk⟩ := rational_exponent p t hp ⟨r, by rw [← xt, hr]⟩
  exact ⟨k, by rw [xt, hk]; push_cast; rfl⟩

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2

private lemma independent {u v : ℝ} (hu : u ≠ 0) (h : ¬ ∃ t : ℚ, v = t * u) :
    LinearIndependent ℚ ![(u : ℂ), (v : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have rel : (a : ℝ) * u + (b : ℝ) * v = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [← hab]
    simp only [Rat.smul_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast]
  by_cases hb : b = 0
  · subst b
    simp only [Rat.cast_zero, zero_mul, add_zero, mul_eq_zero] at rel
    exact ⟨by exact_mod_cast rel.resolve_right hu, rfl⟩
  exfalso
  apply h
  refine ⟨-a/b, ?_⟩
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linarith

private theorem rectangle (u v r s : ℚ) (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) (hs : 0 < s)
    (nz : Real.log (u : ℝ) ≠ 0)
    (eq : Real.log (u : ℝ) * Real.log (s : ℝ) = Real.log (v : ℝ) * Real.log (r : ℝ)) :
    (∃ t : ℚ, Real.log (v : ℝ) = t * Real.log (u : ℝ)) ∨
    (∃ t : ℚ, Real.log (r : ℝ) = t * Real.log (u : ℝ)) := by
  by_contra bad
  rw [not_or] at bad
  let x := Real.log (r : ℝ) / Real.log (u : ℝ)
  have hX := independent nz bad.1
  have hY : LinearIndependent ℚ ![(1 : ℂ), (x : ℂ)] := by
    have a : ¬ ∃ t : ℚ, x = t * (1 : ℝ) := by
      rintro ⟨t, ht⟩
      rw [mul_one] at ht
      exact bad.2 ⟨t,(div_eq_iff nz).mp ht⟩
    simpa only [Complex.ofReal_one] using independent one_ne_zero a
  obtain ⟨i,j,hij⟩ := OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture _ _ hX hY
  have unique (z : ℚ) (hz : 0 < z) :
      IsAlgebraic ℚ (Complex.exp ((Real.log (z : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hz)]
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) z
  have ur : Real.log (u : ℝ) * x = Real.log (r : ℝ) := by
    unfold x
    field_simp
  have vs : Real.log (v : ℝ) * x = Real.log (s : ℝ) := by
    unfold x
    field_simp
    exact eq.symm
  apply hij
  fin_cases i <;> fin_cases j
  · change IsAlgebraic ℚ (Complex.exp (((Real.log (u : ℝ)) : ℂ) * 1))
    rw [mul_one]
    exact unique _ hu
  · change IsAlgebraic ℚ (Complex.exp (((Real.log (u : ℝ)) : ℂ) * x))
    rw [← Complex.ofReal_mul, ur]
    exact unique _ hr
  · change IsAlgebraic ℚ (Complex.exp (((Real.log (v : ℝ)) : ℂ) * 1))
    rw [mul_one]
    exact unique _ hv
  · change IsAlgebraic ℚ (Complex.exp (((Real.log (v : ℝ)) : ℂ) * x))
    rw [← Complex.ofReal_mul, vs]
    exact unique _ hs

theorem progression : H1 := by
  intro A B C ha hb hc h1 eq
  have nz : Real.log (A : ℝ) ≠ 0 := by
    intro h
    have z := Real.exp_log (show (0 : ℝ) < A by exact_mod_cast ha)
    rw [h, Real.exp_zero] at z
    exact h1 (by exact_mod_cast z.symm)
  rw [sq] at eq
  exact (rectangle A B B C ha hb hb hc nz eq.symm).elim id id

theorem determinant : H2 := by
  intro u v r s hu hv hr hs lin eq
  have nz : Real.log (u : ℝ) ≠ 0 := by
    intro h
    have z := (lin 1 0 0 0 (by simp [h])).1
    omega
  have clear (t : ℚ) : (t : ℝ) * (t.den : ℝ) = (t.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num t
  rcases rectangle u v r s hu hv hr hs nz eq with ⟨t, ht⟩ | ⟨t, ht⟩
  · have z := (lin t.num (-(t.den : ℤ)) 0 0 (by
      push_cast
      rw [ht, ← clear t]
      ring)).2.1
    have := t.den_pos
    omega
  · have z := (lin t.num 0 t.den 0 (by
      push_cast
      rw [ht, ← clear t]
      ring)).2.2.1
    have := t.den_pos
    omega

theorem direct (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) :
    ∃ k : ℤ, x = k := by
  exact main progression determinant p q x hp hq hpq hr₁ hr₂

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2

#print axioms OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.progression
#print axioms OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.determinant
#print axioms OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.direct
