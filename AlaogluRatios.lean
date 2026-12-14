import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion
import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import OAI.NumberTheory.Transcendence.Curves.Cover.Perfect
import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
import OAI.NumberTheory.Transcendence.Curves.Localization.Packet
import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
import OAI.NumberTheory.Transcendence.Curves.Paths.Riemann
import OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds
import OAI.NumberTheory.Transcendence.Curves.Perfect
import OAI.NumberTheory.Transcendence.Curves.RCost.Height
import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.TransferProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowProof
import OAI.NumberTheory.Transcendence.Drive.Closure
import OAI.NumberTheory.Transcendence.Drive.Path
import OAI.NumberTheory.Transcendence.Exponential.Braid.Obstruction
import OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs
import OAI.NumberTheory.Transcendence.Exponential.Displacement.Path
import OAI.NumberTheory.Transcendence.Exponential.Instructions.Obstruction
import OAI.NumberTheory.Transcendence.Exponential.Kummer.Numerical
import OAI.NumberTheory.Transcendence.Exponential.Kummer.PathSystem
import OAI.NumberTheory.Transcendence.Exponential.Lift.Close
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Descend
import OAI.NumberTheory.Transcendence.Exponential.Probe.Primes
import OAI.NumberTheory.Transcendence.Exponential.Readout.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
import OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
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

-- Reduction ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R2
-- Credit: @kimihiro64

/-!
# Separating the two rational logarithm obstructions

H1 and H2 exclude quadratic relations among three and four independent
logarithms respectively. H3 handles dependent triples by Gelfond-Schneider.
A rational relation on the original four logs gives a nontrivial geometric
progression by multiplying powers. This avoids any hypothesis about complex
exponentials, algebraic values, or arbitrary independent real arguments.
-/

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2

def H1 : Prop :=
  ∀ A B C : ℚ, 0 < A → 0 < B → 0 < C → A ≠ 1 →
    (∀ a b c : ℤ, (a : ℝ) * Real.log (A : ℝ) + (b : ℝ) * Real.log (B : ℝ) =
      (c : ℝ) * Real.log (C : ℝ) → a = 0 ∧ b = 0 ∧ c = 0) →
    Real.log (B : ℝ) ^ 2 ≠ Real.log (A : ℝ) * Real.log (C : ℝ)

def H2 : Prop :=
  ∀ u v r s : ℚ, 0 < u → 0 < v → 0 < r → 0 < s →
    (∀ a b c d : ℤ, (a : ℝ) * Real.log (u : ℝ) + (b : ℝ) * Real.log (v : ℝ) =
      (c : ℝ) * Real.log (r : ℝ) + (d : ℝ) * Real.log (s : ℝ) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
    Real.log (u : ℝ) * Real.log (s : ℝ) ≠ Real.log (v : ℝ) * Real.log (r : ℝ)

def H3 : Prop :=
  ∀ A B C : ℚ, 0 < A → 0 < B → 0 < C → A ≠ 1 →
    ¬ (∀ a b c : ℤ, (a : ℝ) * Real.log (A : ℝ) + (b : ℝ) * Real.log (B : ℝ) =
      (c : ℝ) * Real.log (C : ℝ) → a = 0 ∧ b = 0 ∧ c = 0) →
    Real.log (B : ℝ) ^ 2 = Real.log (A : ℝ) * Real.log (C : ℝ) →
    ∃ t : ℚ, Real.log (B : ℝ) = (t : ℝ) * Real.log (A : ℝ)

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

theorem main : H1 → H2 → H3 → ∀ (p q : ℕ) (x : ℝ), p.Prime → q.Prime → p ≠ q →
    (∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) → (∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) →
    ∃ k : ℤ, x = k := by
  intro no_gp det dependent p q x hp hq hpq hr₁ hr₂
  have gp :
    ∀ A B C : ℚ, 0 < A → 0 < B → 0 < C → A ≠ 1 →
      Real.log (B : ℝ) ^ 2 = Real.log (A : ℝ) * Real.log (C : ℝ) →
      ∃ t : ℚ, Real.log (B : ℝ) = (t : ℝ) * Real.log (A : ℝ) := by
    intro U V W hu hv hw ne eq
    by_cases hi : (∀ a b c : ℤ, (a : ℝ) * Real.log (U : ℝ) + (b : ℝ) * Real.log (V : ℝ) =
      (c : ℝ) * Real.log (W : ℝ) → a = 0 ∧ b = 0 ∧ c = 0)
    · exact False.elim (no_gp U V W hu hv hw ne hi eq)
    · exact dependent U V W hu hv hw ne hi eq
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

-- Selected verbatim from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCover :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCover.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.PerfectCover :=
  @OAI.NumberTheory.Transcendence.Curves.PerfectCover.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Perfect.assembled :
    OAI.NumberTheory.Transcendence.Curves.Perfect :=
  @OAI.NumberTheory.Transcendence.Curves.Perfect.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{0})

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.Clopen :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
  @OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled :
    OAI.NumberTheory.Transcendence.Curves.ProGalois :=
  @OAI.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/LogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/LogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCurve :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean
theorem OAI.NumberTheory.Transcendence.Drive.Closure.assembled :
    OAI.NumberTheory.Transcendence.Drive.Closure :=
  @OAI.NumberTheory.Transcendence.Drive.assemblyStepClosure

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled)


-- lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean
theorem OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.CoverReadyQual :=
  @OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)


-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Windows :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Supply :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/LogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid :=
  @OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox :=
  @OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
    (@OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn :=
  @OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift :=
  @OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAI.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAI.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»})

/-!
# Two rational logarithm obstructions

Adapted from the projection argument in OpenAI's MixedTate/Four.lean at
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. Only a homogeneous
identity is needed here, so specializing the span needs no constant term.
-/

namespace RationalLogarithms

open MvPolynomial

private theorem specialize {ι : Type} {v : ι → ℂ} (h : AlgebraicIndependent ℚ v)
    {a b c d : ℂ}
    (ha : a ∈ Submodule.span ℚ (Set.range v))
    (hb : b ∈ Submodule.span ℚ (Set.range v))
    (hc : c ∈ Submodule.span ℚ (Set.range v))
    (hd : d ∈ Submodule.span ℚ (Set.range v))
    (eqn : a * d = b * c) (f : ℂ →ₗ[ℚ] ℂ) : f a * f d = f b * f c := by
  let w i := f (v i)
  have lift {x} (hx : x ∈ Submodule.span ℚ (Set.range v)) :
      ∃ P : MvPolynomial ι ℚ, aeval v P = x ∧ aeval w P = f x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨X i, aeval_X _ _, aeval_X _ _⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P,hP,kP⟩ := hx
      obtain ⟨Q,hQ,kQ⟩ := hy
      exact ⟨P+Q, by rw [map_add, hP, hQ], by rw [map_add, kP, kQ, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨P,hP,kP⟩ := hx
      exact ⟨r • P, by rw [map_smul, hP], by rw [map_smul, kP, map_smul]⟩
  obtain ⟨A,hA,kA⟩ := lift ha
  obtain ⟨B,hB,kB⟩ := lift hb
  obtain ⟨C,hC,kC⟩ := lift hc
  obtain ⟨D,hD,kD⟩ := lift hd
  have e : A * D = B * C := h (by rw [map_mul, map_mul, hA, hB, hC, hD]; exact eqn)
  rw [← kA, ← kB, ← kC, ← kD, ← map_mul, e, map_mul]

private theorem project {ι : Type} {w : ι → ℂ} (h : AlgebraicIndependent ℚ w)
    {a b c d : ℂ}
    (ha : a ∈ Submodule.span ℚ (Set.range w))
    (hb : b ∈ Submodule.span ℚ (Set.range w))
    (hc : c ∈ Submodule.span ℚ (Set.range w))
    (hd : d ∈ Submodule.span ℚ (Set.range w)) (eqn : a * d = b * c) :
    (∃ t : ℚ, t • a = b) ∨ (∃ t : ℚ, t • a = c) := by
  let S := Submodule.span ℚ {a}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (x) : f x = 0 ↔ x ∈ S := by simp [f]
  have e := specialize h ha hb hc hd eqn f
  rw [(hf _).mpr (Submodule.mem_span_singleton_self _), zero_mul, eq_comm,
    mul_eq_zero, hf, hf] at e
  simpa only [S, Submodule.mem_span_singleton] using e

private theorem clear_ratio {x y : ℝ} (t : ℚ) (h : t • (x : ℂ) = (y : ℂ)) :
    (t.num : ℝ) * x = (t.den : ℝ) * y := by
  have e : (t : ℝ) * x = y := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast, Rat.smul_def] using h
  have ht : (t : ℝ) * (t.den : ℝ) = (t.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num t
  rw [← ht, ← e]
  ring

open OAI.NumberTheory.Transcendence

private theorem rational_rectangle (a b c d : ℚ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eqn : Real.log (a : ℝ) * Real.log (d : ℝ) =
      Real.log (b : ℝ) * Real.log (c : ℝ)) :
    (∃ t : ℚ, t • (Real.log (a : ℝ) : ℂ) = (Real.log (b : ℝ) : ℂ)) ∨
    (∃ t : ℚ, t • (Real.log (a : ℝ) : ℂ) = (Real.log (c : ℝ) : ℂ)) := by
  let L := {z : ℂ | Complex.exp z ∈ qbar}
  obtain ⟨v, hv, hs, hi⟩ := exists_linearIndependent ℚ L
  have ai := Exponential.LogAI.assembled.{0} _ _ (fun i => hv i.2) hi
  have mem (r : ℚ) (hr : 0 < r) :
      (Real.log (r : ℝ) : ℂ) ∈ Submodule.span ℚ (Set.range ((↑) : v → ℂ)) := by
    rw [Subtype.range_coe_subtype]
    change (Real.log (r : ℝ) : ℂ) ∈ Submodule.span ℚ v
    rw [hs]
    apply Submodule.subset_span
    change Complex.exp (Real.log (r : ℝ) : ℂ) ∈ qbar
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hr)]
    apply mem_algebraicClosure_iff.mpr
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r
  exact project (ai.restrictScalars (algebraMap ℚ qbar).injective)
    (mem a ha) (mem b hb) (mem c hc) (mem d hd) (by exact_mod_cast eqn)

theorem independent_triple : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.H1 := by
  intro A B C ha hb hc _ne lin eq
  rw [sq] at eq
  obtain ⟨t, ht⟩ := (rational_rectangle A B B C ha hb hb hc eq.symm).elim id id
  have e := clear_ratio t ht
  have z := (lin t.num (-(t.den : ℤ)) 0 (by push_cast; rw [e]; ring)).2.1
  have := t.den_pos
  omega

theorem independent_quadruple : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.H2 := by
  intro u v r s hu hv hr hs lin eq
  rcases rational_rectangle u v r s hu hv hr hs eq with ⟨t, ht⟩ | ⟨t, ht⟩
  · have e := clear_ratio t ht
    have z := (lin t.num (-(t.den : ℤ)) 0 0 (by push_cast; rw [e]; ring)).2.1
    have := t.den_pos
    omega
  · have e := clear_ratio t ht
    have z := (lin t.num 0 t.den 0 (by push_cast; rw [e]; ring)).2.2.1
    have := t.den_pos
    omega

theorem dependent_triple : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.H3 := by
  intro A B C ha hb hc _ne _dep eq
  rw [sq] at eq
  obtain ⟨t, ht⟩ := (rational_rectangle A B B C ha hb hb hc eq.symm).elim id id
  refine ⟨t, ?_⟩
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast, Rat.smul_def] using ht.symm

end RationalLogarithms

namespace ColossallyAbundantNumber

theorem alaoglu_erdos_prime_powers_rational_conjecture (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) :
    ∃ k : ℤ, x = k := by
  exact OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.main
    RationalLogarithms.independent_triple RationalLogarithms.independent_quadruple
    RationalLogarithms.dependent_triple p q x hp hq hpq hr₁ hr₂

end ColossallyAbundantNumber

-- Source: google-deepmind/formal-conjectures, 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean, Apache-2.0.
open scoped ArithmeticFunction.sigma
namespace ColossallyAbundantNumber

def IsColossallyAbundant (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

def AreConsecutiveColossallyAbundant (m n : ℕ) : Prop :=
  m < n ∧ IsColossallyAbundant m ∧ IsColossallyAbundant n ∧
    ∀ k : ℕ, m < k → k < n → ¬ IsColossallyAbundant k

end ColossallyAbundantNumber

-- Credit: @kimihiro64
-- Consecutive two-sided maximizers. The arithmetic step gives a common
-- parameter and records every changing prime as an explicit local tie.
-- The remaining step only rules out two simultaneous ties.
namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ (p q a b : ℕ) (e : ℝ), p.Prime → q.Prime → p ≠ q → 0 < e → e < 1 →
    (p : ℝ) ^ (1 + e) = p + 1 / (σ 1 (p ^ a) : ℝ) →
    (q : ℝ) ^ (1 + e) = q + 1 / (σ 1 (q ^ b) : ℝ) → False

def H2 : Prop :=
  ∀ m n : ℕ, ColossallyAbundantNumber.AreConsecutiveColossallyAbundant m n →
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      (∃ p : ℕ, p.Prime ∧ n.factorization p = m.factorization p + 1) ∧
      ∀ p : ℕ, p.Prime → n.factorization p ≠ m.factorization p →
        ∃ a : ℕ, (p : ℝ) ^ (1 + e) = p + 1 / (σ 1 (p ^ a) : ℝ)

theorem main : H1 → H2 → ∀ m n : ℕ,
    ColossallyAbundantNumber.AreConsecutiveColossallyAbundant m n →
    ∃ p : ℕ, p.Prime ∧ n = p * m := by
  intro no_ties arithmetic m n h
  have hmn := h.1
  have hm := h.2.1.1
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨e, he, he1, ⟨p, hp, hsucc⟩, ties⟩ := arithmetic m n h
  obtain ⟨a, ha⟩ := ties p hp (by omega)
  have other (q : ℕ) (hq : q.Prime) (ne : p ≠ q) : n.factorization q = m.factorization q := by
    by_contra hq'
    obtain ⟨b, hb⟩ := ties q hq hq'
    exact no_ties p q a b e hp hq ne he he1 ha hb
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

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2
theorem distinctGains : H1 := by
  intro p q a b e hp hq ne he he1 hpa hqb
  have rat (r k : ℕ) (hr : r.Prime)
      (h : (r : ℝ) ^ (1 + e) = r + 1 / (σ 1 (r ^ k) : ℝ)) :
      ∃ t : ℚ, (r : ℝ) ^ e = t := by
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
    rw [Real.rpow_add hr0, Real.rpow_one] at h
    refine ⟨((r : ℚ) + 1 / (σ 1 (r ^ k) : ℚ)) / r, ?_⟩
    push_cast
    rw [eq_div_iff hr0.ne', mul_comm]
    exact h
  obtain ⟨k, hk⟩ :=
    ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture p q e hp hq ne
      (rat p a hp hpa) (rat q b hq hqb)
  rw [hk] at he he1
  have hk0 : 0 < k := by exact_mod_cast he
  have hk1 : k < 1 := by exact_mod_cast he1
  omega

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2

-- Credit: @kimihiro64
-- Specialize our common-exponent argument to the imported definitions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7aa0aece79851f8f575268b77f1caf7e78ae0625/proofs/ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_or_semiprime_ratio.lean (via LTS Wiki)
-- Portions of Sky's CARatiosFC/Local.lean as ported by @senamakel.
-- https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/tree/eabb6173b6271ce4b6ca91c92caab5adb5d44060
-- Changed imports and selected the prime-local and multiplicativity arguments.
-- The six exponentials proof is not included here.
/-
NOTICE of the original package (retained as required by Apache-2.0, section 4(d)):

ColossallyAbundantMaximizers (standalone package)
Copyright 2026 Sky (GitHub: ChironTheCentaur)

The original work in this package (CARatiosFC/, LeanClassics/, ColossallyAbundantMaximizers.lean, check.py,
AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

SixExponentials.lean and SixExponentials/Basic/*.lean are copied byte for byte from carlok/six-exponentials-lean,
commit b42d65be65fc4e4a7cea3ba965aabea8f1df8028, Copyright (c) 2026 Carlo Perassi, licensed under the Apache License,
Version 2.0 (see LICENSE.six-exponentials; provenance in vendor/SOURCE.txt, hashes in vendor/SHA256SUMS).

The definitions in CARatiosFC/Defs.lean and the statements of encard_colossallyAbundant_maximizers_le_four
(CARatiosFC/Maximizers.lean) and alaoglu_erdos_prime_or_semiprime_ratio (CARatiosFC/Ratio.lean) are copied verbatim
from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean, commit ea8e3e19),
Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
-/

open scoped ArithmeticFunction.sigma
open Real

namespace CARatiosFC

/-- `g ε n = σ(n) / n^(1+ε)`, the quantity in formal-conjectures' colossally abundant definitions. -/
noncomputable def gEps (ε : ℝ) (n : ℕ) : ℝ := (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

lemma gEps_one (ε : ℝ) : gEps ε 1 = 1 := by simp [gEps]

lemma gEps_mul_of_coprime (ε : ℝ) {m n : ℕ} (h : m.Coprime n) :
    gEps ε (m * n) = gEps ε m * gEps ε n := by
  unfold gEps
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]

lemma gEps_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ gEps ε n := by
  unfold gEps; positivity

lemma gEps_pos (ε : ℝ) {n : ℕ} (hn : n ≠ 0) : 0 < gEps ε n := by
  unfold gEps
  have h1 : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn
  have h1' : (0 : ℝ) < σ 1 n := by exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have := Real.rpow_pos_of_pos hn' (1 + ε)
  positivity

/-- Euler product of `g ε` over any finite set of primes containing the prime factors. -/
lemma gEps_eq_prod (ε : ℝ) {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (hP : n.primeFactors ⊆ P) :
    gEps ε n = ∏ p ∈ P, gEps ε (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization (gEps ε) (fun x y h => gEps_mul_of_coprime ε h) (gEps_one ε) hn]
  exact Finsupp.prod_of_support_subset _ (by rwa [Nat.support_factorization]) _
    (fun p _ => by simp [gEps_one])

/- ## One prime -/

/-- `σ(p^a)` as a real number. -/
noncomputable def sig (p a : ℕ) : ℝ := (σ 1 (p ^ a) : ℝ)

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ (a + 1)) = p * σ 1 (p ^ a) + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma sig_zero (p : ℕ) : sig p 0 = 1 := by simp [sig]

lemma sig_succ {p : ℕ} (hp : p.Prime) (a : ℕ) : sig p (a + 1) = p * sig p a + 1 := by
  unfold sig; rw [sigma_prime_pow_succ hp]; push_cast; ring

lemma sig_nonneg (p a : ℕ) : 0 ≤ sig p a := by unfold sig; positivity

lemma sig_ge {p : ℕ} (hp : p.Prime) : ∀ a : ℕ, (a : ℝ) + 1 ≤ sig p a
  | 0 => by simp [sig_zero]
  | a + 1 => by
    have ih := sig_ge hp a
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    rw [sig_succ hp]; push_cast
    nlinarith [sig_nonneg p a]

lemma sig_pos {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 < sig p a := by
  have := sig_ge hp a; have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith

lemma sig_strictMono {p : ℕ} (hp : p.Prime) : StrictMono (sig p) := by
  refine strictMono_nat_of_lt_succ fun a => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [sig_succ hp]; nlinarith [sig_nonneg p a]

lemma gEps_prime_pow (ε : ℝ) (p a : ℕ) : gEps ε (p ^ a) = sig p a / ((p : ℝ) ^ (1 + ε)) ^ a := by
  unfold gEps sig
  push_cast
  rw [Real.rpow_pow_comm (Nat.cast_nonneg p)]

/-- `c = p^(1+ε)` and `δ = c - p`. -/
noncomputable def delta (ε : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (1 + ε) - p

lemma delta_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) : 0 < delta ε p := by
  unfold delta
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have := Real.rpow_lt_rpow_of_exponent_lt hp1 (show (1 : ℝ) < 1 + ε by linarith)
  rw [Real.rpow_one] at this
  linarith

lemma gEps_succ_sub (ε : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    gEps ε (p ^ (a + 1)) - gEps ε (p ^ a) =
      (1 - delta ε p * sig p a) / ((p : ℝ) ^ (1 + ε)) ^ (a + 1) := by
  rw [gEps_prime_pow, gEps_prime_pow, sig_succ hp]
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  unfold delta
  field_simp
  ring

/-- The largest exponent at which `a ↦ g ε (p^a)` is still rising: `min {a | 1 ≤ δ σ(p^a)}`. -/
noncomputable def topExp (ε : ℝ) (p : ℕ) : ℕ := sInf {a : ℕ | 1 ≤ delta ε p * sig p a}

/-- `p` ties: two consecutive exponents both maximize `g ε (p^·)`. -/
def Tie (ε : ℝ) (p : ℕ) : Prop := delta ε p * sig p (topExp ε p) = 1

lemma topExp_set_nonempty {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    {a : ℕ | 1 ≤ delta ε p * sig p a}.Nonempty := by
  have hδ := delta_pos hε hp
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / delta ε p)
  refine ⟨n, ?_⟩
  have h1 : 1 < n * delta ε p := (div_lt_iff₀ hδ).mp hn
  have h2 := sig_ge hp n
  show 1 ≤ delta ε p * sig p n
  nlinarith

lemma one_le_topExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    1 ≤ delta ε p * sig p (topExp ε p) :=
  Nat.sInf_mem (topExp_set_nonempty hε hp)

lemma lt_one_of_lt_topExp {ε : ℝ} {p a : ℕ} (h : a < topExp ε p) : delta ε p * sig p a < 1 :=
  not_le.mp (Nat.notMem_of_lt_sInf h)

/-- Exponents maximizing `g ε (p^·)`. -/
def IsMaxExp (ε : ℝ) (p a : ℕ) : Prop := ∀ b : ℕ, gEps ε (p ^ b) ≤ gEps ε (p ^ a)

/-- Per-prime argmax: `{A}` or, exactly when `p` ties, `{A, A + 1}`. -/
theorem isMaxExp_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsMaxExp ε p a ↔ a = topExp ε p ∨ (Tie ε p ∧ a = topExp ε p + 1) := by
  set A := topExp ε p with hAdef
  set f : ℕ → ℝ := fun b => gEps ε (p ^ b) with hf
  have hδ := delta_pos hε hp
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hden : ∀ k : ℕ, 0 < ((p : ℝ) ^ (1 + ε)) ^ (k + 1) := fun k => pow_pos hc _
  have hdiff : ∀ k, f (k + 1) - f k = (1 - delta ε p * sig p k) / ((p : ℝ) ^ (1 + ε)) ^ (k + 1) :=
    fun k => gEps_succ_sub ε hp k
  have up : ∀ k, k < A → f k < f (k + 1) := by
    intro k hk
    have h1 := lt_one_of_lt_topExp hk
    have : 0 < f (k + 1) - f k := by rw [hdiff]; exact div_pos (by linarith) (hden k)
    linarith
  have down : ∀ k, A + 1 ≤ k → f (k + 1) < f k := by
    intro k hk
    have h1 := one_le_topExp hε hp
    have h2 : sig p A < sig p k := sig_strictMono hp (by omega)
    have h3 : 1 < delta ε p * sig p k := by nlinarith
    have : f (k + 1) - f k < 0 := by rw [hdiff]; exact div_neg_of_neg_of_pos (by linarith) (hden k)
    linarith
  have step_le : f (A + 1) ≤ f A := by
    have h1 := one_le_topExp hε hp
    have : f (A + 1) - f A ≤ 0 := by rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hden A).le
    linarith
  have step_eq : f (A + 1) = f A ↔ Tie ε p := by
    have e := hdiff A
    constructor
    · intro h
      rw [h, sub_self] at e
      have := (div_eq_zero_iff.mp e.symm).resolve_right (hden A).ne'
      show delta ε p * sig p A = 1
      linarith
    · intro h
      have h' : delta ε p * sig p A = 1 := h
      rw [h', sub_self, zero_div, sub_eq_zero] at e
      exact e
  have up_chain : ∀ d b, b + d < A → f b < f (b + d + 1) := by
    intro d
    induction d with
    | zero => intro b hb; simpa using up b (by omega)
    | succ d ih =>
      intro b hb
      have h1 := ih b (by omega)
      have h2 := up (b + d + 1) (by omega)
      have e : b + (d + 1) + 1 = b + d + 1 + 1 := by ring
      rw [e]; linarith
  have below : ∀ b, b < A → f b < f A := by
    intro b hb
    have := up_chain (A - b - 1) b (by omega)
    have e : b + (A - b - 1) + 1 = A := by omega
    rwa [e] at this
  have down_chain : ∀ d, f (A + 1 + d + 1) < f (A + 1) := by
    intro d
    induction d with
    | zero => simpa using down (A + 1) le_rfl
    | succ d ih =>
      have h2 := down (A + 1 + d + 1) (by omega)
      have e : A + 1 + (d + 1) + 1 = A + 1 + d + 1 + 1 := by ring
      rw [e]; linarith
  have above : ∀ b, A + 1 < b → f b < f (A + 1) := by
    intro b hb
    have := down_chain (b - A - 2)
    have e : A + 1 + (b - A - 2) + 1 = b := by omega
    rwa [e] at this
  have hAmax : ∀ b, f b ≤ f A := by
    intro b
    rcases lt_trichotomy b A with h | h | h
    · exact (below b h).le
    · rw [h]
    · rcases Nat.lt_or_ge (A + 1) b with h' | h'
      · linarith [above b h']
      · have : b = A + 1 := by omega
        rw [this]; exact step_le
  constructor
  · intro hmax
    have hmax' : ∀ b, f b ≤ f a := hmax
    rcases lt_trichotomy a A with h | h | h
    · linarith [below a h, hmax' A]
    · exact Or.inl h
    · rcases Nat.lt_or_ge (A + 1) a with h' | h'
      · linarith [above a h', hmax' A]
      · have ha : a = A + 1 := by omega
        refine Or.inr ⟨step_eq.mp ?_, ha⟩
        rw [ha] at hmax'
        exact le_antisymm step_le (hmax' A)
  · rintro (h | ⟨ht, h⟩)
    · intro b; rw [h]; exact hAmax b
    · intro b
      show f b ≤ f a
      rw [h, step_eq.mpr ht]; exact hAmax b

lemma tie_delta {ε : ℝ} {p : ℕ} (ht : Tie ε p) : (p : ℝ) ^ (1 + ε) = p + 1 / sig p (topExp ε p) := by
  have h : delta ε p * sig p (topExp ε p) = 1 := ht
  unfold delta at h
  have hs : sig p (topExp ε p) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  field_simp
  linarith

/-- A tie forces `ε < 1`. -/
theorem tie_lt_one {ε : ℝ} {p : ℕ} (hp : p.Prime) (ht : Tie ε p) : ε < 1 := by
  have h := tie_delta ht
  have hs1 : 1 ≤ sig p (topExp ε p) := by have := sig_ge hp (topExp ε p); have := Nat.cast_nonneg (α := ℝ) (topExp ε p); linarith
  have hinv : 1 / sig p (topExp ε p) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hlt : (p : ℝ) ^ (1 + ε) < (p : ℝ) ^ (2 : ℝ) := by
    rw [h, Real.rpow_two]; nlinarith
  have := (Real.rpow_lt_rpow_left_iff hp1).mp hlt
  linarith

/- ## Global maximizers -/

/-- `n ≥ 1` maximizes `g ε` over all `m ≥ 1`. -/
def IsMaxG (ε : ℝ) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → gEps ε m ≤ gEps ε n

/-- A global maximizer must maximize each prime factor separately. -/
theorem maxExp_of_maxG (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsMaxG ε n → ∀ p, p.Prime → IsMaxExp ε p (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  rintro ⟨-, hmax⟩ p hp b
  by_contra hlt
  push Not at hlt
  set a := n.factorization p
  set k := n / p ^ a with hk
  have hnk : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hk0 : k ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
  have hcop : (p ^ b).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left b
  have hcop' : (p ^ a).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left a
  have hm : 1 ≤ p ^ b * k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hk0)
  have h1 := hmax _ hm
  rw [gEps_mul_of_coprime ε hcop, ← hnk, gEps_mul_of_coprime ε hcop'] at h1
  have := gEps_pos ε hk0
  nlinarith

lemma factorization_le_of {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p, p.Prime → m.factorization p ≤ n.factorization p) : m ∣ n := by
  rw [← Nat.factorization_le_iff_dvd hm hn]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end CARatiosFC

open CARatiosFC
open scoped ArithmeticFunction.sigma
namespace ColossallyAbundantNumber

-- Existence uses only the finite interval from m to n.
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

-- For n > 2, comparison with all k > 1 suffices for comparison with 1.
private lemma prime_score {e : ℝ} {p : ℕ} (hp : p.Prime) :
    gEps e p = ((p : ℝ) + 1) / p / (p : ℝ) ^ e := by
  have u := gEps_prime_pow e p (0 + 1)
  rw [sig_succ hp, sig_zero, mul_one, Real.rpow_add (by exact_mod_cast hp.pos), Real.rpow_one] at u
  simp only [zero_add, pow_one] at u
  rw [u]
  field_simp

private lemma prime_lt_two {e : ℝ} (he : 0 < e) {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    gEps e p < gEps e 2 := by
  rw [prime_score hp, prime_score Nat.prime_two]
  have hp' : (2 : ℝ) < p := by exact_mod_cast h
  push_cast
  have hnum : ((p : ℝ) + 1) / p < (2 + 1 : ℝ) / 2 := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < p) (by norm_num : (0 : ℝ) < 2)]
    linarith
  apply lt_of_lt_of_le (div_lt_div_of_pos_right hnum (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) e))
  exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_le_rpow (by norm_num) hp'.le he.le)

theorem include_one {e : ℝ} (he : 0 < e) {n : ℕ} (hn : 2 < n)
    (best : ∀ k : ℕ, 1 < k → gEps e k ≤ gEps e n) : 1 ≤ gEps e n := by
  by_contra! bad
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  let a := n.factorization p
  let k := n / p ^ a
  have ha : 0 < a := hp.factorization_pos_of_dvd hn0 hd
  have hpa : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt
  have hk0 : 0 < k := Nat.ordCompl_pos p hn0
  have cop : (p ^ a).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left a
  have fac : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hk : k = 1 := by
    by_contra kn
    have weak := (best (p ^ a) hpa).trans_lt bad
    have sc : gEps e n < gEps e k := calc
      gEps e n = gEps e (p ^ a) * gEps e k := by rw [← gEps_mul_of_coprime e cop, fac]
      _ < 1 * gEps e k := mul_lt_mul_of_pos_right weak (gEps_pos e hk0.ne')
      _ = _ := one_mul _
    exact sc.not_ge (best k (by omega))
  rw [hk, mul_one] at fac
  have weak := (best p hp.one_lt).trans_lt bad
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdelt : 1 < delta e p := by
    have v := gEps_prime_pow e p (0 + 1)
    rw [sig_succ hp, sig_zero, mul_one] at v
    simp only [zero_add, pow_one] at v
    rw [v, div_lt_one (Real.rpow_pos_of_pos pp _)] at weak
    unfold delta
    linarith
  have dec : StrictAnti (fun b : ℕ => gEps e (p ^ b)) := by
    apply strictAnti_nat_of_succ_lt
    intro b
    apply sub_neg.mp
    rw [gEps_succ_sub e hp]
    have hs : 1 ≤ sig p b := (le_add_of_nonneg_left (Nat.cast_nonneg b)).trans (sig_ge hp b)
    have hb : 1 < delta e p * sig p b :=
      hdelt.trans_le (le_mul_of_one_le_right (by linarith) hs)
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos (Real.rpow_pos_of_pos pp _) _)
  have ha1 : a = 1 := by
    by_contra ne
    have c : gEps e (p ^ a) < gEps e (p ^ 1) := dec (by omega : 1 < a)
    rw [fac, pow_one] at c
    exact c.not_ge (best p hp.one_lt)
  rw [ha1, pow_one] at fac
  have np : n.Prime := fac ▸ hp
  exact (prime_lt_two he np hn).not_ge (best 2 (by omega))

end ColossallyAbundantNumber

open ColossallyAbundantNumber

theorem verified_arithmetic : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2.H2 := by
  intro m n h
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
  refine ⟨e, he, tie_lt_one hp ht, ⟨p, hp, hsucc⟩, ?_⟩
  intro q hq hne
  obtain ⟨hm', hn'⟩ := exps q hq
  refine ⟨topExp e q, ?_⟩
  apply tie_delta
  by_contra hnot
  exact hne ((hn'.resolve_right (fun u => hnot u.1)).trans
    (hm'.resolve_right (fun u => hnot u.1)).symm)

namespace ColossallyAbundantNumber

theorem alaoglu_erdos_colossally_abundant_prime_ratio_conjecture (m n : ℕ)
    (h : AreConsecutiveColossallyAbundant m n) :
    ∃ p : ℕ, p.Prime ∧ n = p * m := by
  exact OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2.main
    OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2.distinctGains verified_arithmetic m n h

end ColossallyAbundantNumber

#print axioms RationalLogarithms.independent_triple
#print axioms RationalLogarithms.independent_quadruple
#print axioms RationalLogarithms.dependent_triple
#print axioms ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture
#print axioms OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2.distinctGains
#print axioms verified_arithmetic
#print axioms ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture
