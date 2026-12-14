import Crossing
import Gain

/-!
# Prime ratios from the rational prime-powers conjecture

At a common exponent each prime has either one optimal exponent or two
adjacent optimal exponents. Two distinct ties contradict the input theorem.
-/

open CARatiosFC
namespace ColossallyAbundantNumber

theorem ratio_of_rational
    (rational : ∀ (p q : ℕ) (x : ℝ), p.Prime → q.Prime → p ≠ q →
      (∃ u : ℚ, (p : ℝ) ^ x = u) → (∃ v : ℚ, (q : ℝ) ^ x = v) → ∃ k : ℤ, x = k)
    (m n : ℕ) (h : AreConsecutiveColossallyAbundant m n) :
    ∃ p : ℕ, p.Prime ∧ n = p * m := by
  have hmn := h.1
  have hm := h.2.1.1
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨e, he, eq, best⟩ := shared_exponent h
  have ha := include_one he (by omega : 2 < n) best
  have hnmax : IsMaxG e n := by
    refine ⟨by omega, fun k hk => ?_⟩
    rcases hk.eq_or_lt with rfl | hkl
    · rw [gEps_one]
      exact ha
    · exact best k hkl
  have hmmax : IsMaxG e m :=
    ⟨by omega, fun k hk => (hnmax.2 k hk).trans eq.ge⟩
  have exps (p : ℕ) (hp : p.Prime) :=
    And.intro ((isMaxExp_iff he hp _).mp (maxExp_of_maxG e hmmax.1 hmmax p hp))
      ((isMaxExp_iff he hp _).mp (maxExp_of_maxG e hnmax.1 hnmax p hp))
  obtain ⟨p, hp, lt⟩ : ∃ p, p.Prime ∧ m.factorization p < n.factorization p := by
    by_contra! hall
    exact (not_le_of_gt hmn) (Nat.le_of_dvd (by omega) (factorization_le_of hn0 hm0 hall))
  obtain ⟨ht, hsucc⟩ : Tie e p ∧ n.factorization p = m.factorization p + 1 := by
    obtain ⟨hm', hn'⟩ := exps p hp
    rcases hm' with hm' | ⟨_, hm'⟩ <;> rcases hn' with hn' | ⟨ht, hn'⟩
    · omega
    · exact ⟨ht, by omega⟩
    · omega
    · omega
  have other (q : ℕ) (hq : q.Prime) (ne : p ≠ q) : n.factorization q = m.factorization q := by
    have unique : ¬ Tie e q := by
      intro htq
      obtain ⟨k, hk⟩ := rational p q e hp hq ne (tie_rpow_rat hp ht) (tie_rpow_rat hq htq)
      have lt1 := tie_lt_one hp ht
      rw [hk] at he lt1
      have h0 : 0 < k := by exact_mod_cast he
      have h1 : k < 1 := by exact_mod_cast lt1
      omega
    obtain ⟨hm', hn'⟩ := exps q hq
    exact (hn'.resolve_right (fun u => unique u.1)).trans
      (hm'.resolve_right (fun u => unique u.1)).symm
  refine ⟨p, hp, Nat.factorization_inj hn0 (mul_ne_zero hp.ne_zero hm0) ?_⟩
  rw [Nat.factorization_mul hp.ne_zero hm0]
  ext q
  rw [Finsupp.add_apply]
  by_cases hq : q.Prime
  · by_cases ne : p = q
    · subst q
      rw [hp.factorization_self, hsucc, add_comm]
    · have hnd : ¬ q ∣ p := fun hdiv => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, other q hq ne]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

end ColossallyAbundantNumber
