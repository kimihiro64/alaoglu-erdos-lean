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

#print axioms RationalLogarithms.independent_triple
#print axioms RationalLogarithms.independent_quadruple
#print axioms RationalLogarithms.dependent_triple
#print axioms ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture
