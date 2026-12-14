import CAFormula

/-!
# Consecutive two-sided maximizers share an exponent

The two predicates are copied verbatim from Formal Conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean (Apache-2.0).
Only the finite interval from m to n is used for existence of a maximizer.
-/

open CARatiosFC
open scoped ArithmeticFunction.sigma
namespace ColossallyAbundantNumber

def IsColossallyAbundant (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

def AreConsecutiveColossallyAbundant (m n : ℕ) : Prop :=
  m < n ∧ IsColossallyAbundant m ∧ IsColossallyAbundant n ∧
    ∀ k : ℕ, m < k → k < n → ¬ IsColossallyAbundant k

private lemma rescale (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    gEps b n * (n : ℝ) ^ (b - a) = gEps a n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ) ^ (1 + b) = (n : ℝ) ^ (1 + a) * (n : ℝ) ^ (b - a) := by
    rw [← Real.rpow_add hn']
    congr 1
    ring
  unfold gEps
  rw [he]
  have ht := Real.rpow_pos_of_pos hn' (b - a)
  field_simp

private lemma larger_at_lower {m n : ℕ} {a b : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hab : a ≤ b) (h : gEps b m ≤ gEps b n) :
    gEps a m ≤ gEps a n := by
  rw [← rescale m hm a b, ← rescale n (hm.trans_le hmn) a b]
  apply mul_le_mul h _ (by positivity) (gEps_nonneg b n)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmn) (sub_nonneg.mpr hab)

private lemma smaller_at_higher {m n : ℕ} {a b : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hab : a ≤ b) (h : gEps a n ≤ gEps a m) :
    gEps b n ≤ gEps b m := by
  have hp : 0 < (m : ℝ) ^ (b - a) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [rescale m hm a b]
  apply le_trans _ ((rescale n (hm.trans_le hmn) a b).le.trans h)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmn) (sub_nonneg.mpr hab))
    (gEps_nonneg b n)

private lemma score_cont {k : ℕ} (hk : 0 < k) : Continuous (fun e : ℝ => gEps e k) := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  exact continuous_const.div ((Real.continuous_const_rpow pos.ne').comp
    (continuous_const.add continuous_id)) (fun e => (Real.rpow_pos_of_pos pos (1 + e)).ne')

theorem shared_exponent {m n : ℕ} (h : AreConsecutiveColossallyAbundant m n) :
    ∃ e : ℝ, 0 < e ∧ gEps e m = gEps e n ∧ ∀ k : ℕ, 1 < k → gEps e k ≤ gEps e n := by
  obtain ⟨hmn, ⟨hm, a, ha, hm'⟩, ⟨hn, b, hb, hn'⟩, gap⟩ := h
  change ∀ k : ℕ, 1 < k → gEps a k ≤ gEps a m at hm'
  change ∀ k : ℕ, 1 < k → gEps b k ≤ gEps b n at hn'
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  rcases le_total a b with hab | hba
  · have he := le_antisymm (larger_at_lower mp hmn.le hab (hn' m hm)) (hm' n hn)
    exact ⟨a, ha, he, fun k hk => (hm' k hk).trans he.le⟩
  let f (e : ℝ) := gEps e m - gEps e n
  have hc : Continuous f := (score_cont mp).sub (score_cont np)
  have hzero : (0 : ℝ) ∈ Set.Icc (f b) (f a) :=
    ⟨sub_nonpos.mpr (hn' m hm), sub_nonneg.mpr (hm' n hn)⟩
  obtain ⟨e, ⟨hbe, hea⟩, het⟩ := intermediate_value_Icc hba hc.continuousOn hzero
  have he : 0 < e := hb.trans_le hbe
  have eq : gEps e m = gEps e n := sub_eq_zero.mp het
  have left : ∀ k, 1 < k → k ≤ m → gEps e k ≤ gEps e n := by
    intro k hk hkm
    exact (larger_at_lower (by omega) hkm hea (hm' k hk)).trans eq.le
  have right : ∀ k, n ≤ k → gEps e k ≤ gEps e n :=
    fun k hnk => smaller_at_higher np hnk hbe (hn' k (hn.trans_le hnk))
  obtain ⟨z, hz, maxz⟩ := Finset.exists_max_image (Finset.Icc m n) (gEps e)
    ⟨n, Finset.mem_Icc.mpr ⟨hmn.le, le_rfl⟩⟩
  obtain ⟨hmz, hzn⟩ := Finset.mem_Icc.mp hz
  have nz := maxz n (Finset.mem_Icc.mpr ⟨hmn.le, le_rfl⟩)
  have best : ∀ k, 1 < k → gEps e k ≤ gEps e z := by
    intro k hk
    rcases le_total k m with u | u
    · exact (left k hk u).trans nz
    rcases le_total n k with v | v
    · exact (right k v).trans nz
    exact maxz k (Finset.mem_Icc.mpr ⟨u, v⟩)
  refine ⟨e, he, eq, fun k hk => (best k hk).trans ?_⟩
  rcases hmz.eq_or_lt with u | u
  · exact ((congrArg (gEps e) u).symm.trans eq).le
  rcases hzn.eq_or_lt with v | v
  · exact (congrArg (gEps e) v).le
  exact (gap z u v ⟨hm.trans_le hmz, e, he, best⟩).elim

end ColossallyAbundantNumber
