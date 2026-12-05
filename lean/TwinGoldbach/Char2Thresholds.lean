/-
  TwinGoldbach/Char2Thresholds.lean
  Exact kernel-checked (`decide`, zero `native_decide`, zero custom axioms)
  large-integer-power certificates for Theorem 1.1, Theorem 1.5, and the
  classical sieve baselines (Richert, Greaves) in characteristic 2.
-/
import TwinGoldbach.SwitchAlgebra

namespace TwinGoldbach

set_option exponentiation.threshold 1000

/-- Theorem 1.1(a), exact certificate at `q = 2^13 = 8192` (scalar twins and Goldbach):
    witness `(x, y) = (2/7, 5/14)` yields `s₁ = 2/7`, `s₂ = (y-x)/(1-x) = 1/10`,
    `z = (1 - x - y)/4 = 5/56`, `2z = 5/28`. -/
theorem char2_scalar_cert_2_13 :
    apPasses (2 ^ 13) 2 7 true ∧
    apPasses (2 ^ 13) 1 10 false ∧
    betPasses (2 ^ 13) 5 56 3 ∧
    betPasses (2 ^ 13) 5 28 5 := by
  decide

/-- Monotonicity lift: the scalar switch certificate holds for EVERY `q ≥ 2^13`. -/
theorem char2_scalar_all_ge_2_13 (q : Nat) (hq : 2 ^ 13 ≤ q) :
    apPasses q 2 7 true ∧
    apPasses q 1 10 false ∧
    betPasses q 5 56 3 ∧
    betPasses q 5 28 5 := by
  have h := char2_scalar_cert_2_13
  exact ⟨apPasses_mono_q hq h.1, apPasses_mono_q hq h.2.1,
         betPasses_mono_q hq h.2.2.1, betPasses_mono_q hq h.2.2.2⟩

/-- Theorem 1.1(b), exact certificate at `q = 2^14 = 16384` (general affine pairs):
    witness `(x, y) = (3/11, 5/11)` yields `s₁ = 3/11`, `r₁ = 1/14`,
    `z = 3/44`, `2z = 3/22`. -/
theorem char2_affine_cert_2_14 :
    apPasses (2 ^ 14) 3 11 true ∧
    betPasses (2 ^ 14) 1 14 3 ∧
    betPasses (2 ^ 14) 3 44 3 ∧
    betPasses (2 ^ 14) 3 22 5 := by
  decide

/-- Monotonicity lift: the general-affine switch certificate holds for EVERY `q ≥ 2^14`. -/
theorem char2_affine_all_ge_2_14 (q : Nat) (hq : 2 ^ 14 ≤ q) :
    apPasses q 3 11 true ∧
    betPasses q 1 14 3 ∧
    betPasses q 3 44 3 ∧
    betPasses q 3 22 5 := by
  have h := char2_affine_cert_2_14
  exact ⟨apPasses_mono_q hq h.1, betPasses_mono_q hq h.2.1,
         betPasses_mono_q hq h.2.2.1, betPasses_mono_q hq h.2.2.2⟩

/-- Theorem 1.1(c), exact certificate at `q = 2^14` with AP level `θ = 1/100`:
    witness `(x, y) = (7/25, 9/20)` yields `s₁ = 27/100`, `r₁ = 1/16`,
    `z = 13/202`, `2z = 13/101`. -/
theorem char2_affine_ap_cert_2_14 :
    apPasses (2 ^ 14) 27 100 true ∧
    betPasses (2 ^ 14) 1 16 3 ∧
    betPasses (2 ^ 14) 13 202 3 ∧
    betPasses (2 ^ 14) 13 101 5 := by
  decide

/-- Theorem 1.1(a) sharpness obstruction at `q = 2^12 = 4096`:
    `X = P⁻¹(12) > 3/10`, `U = M⁻¹(12) > 1/13`, and `B₃⁻¹(12) > 1/9`,
    forcing the lower bound `2X + (1-X)U > 2*(3/10) + (7/10)*(1/13) = 85/130`
    to strictly exceed the upper bound `1 - 4*B₃⁻¹(12) < 1 - 4/9 = 5/9`. -/
theorem char2_obstruction_2_12 :
    ¬ apPasses (2 ^ 12) 3 10 true ∧
    ¬ apPasses (2 ^ 12) 1 13 false ∧
    ¬ betPasses (2 ^ 12) 1 9 3 ∧
    (2 * 3 * 13 + 7 * 1) * 9 > 5 * 130 := by
  decide

/-- Theorem 1.5, exact k-point Chowla thresholds in characteristic 2:
    `k = 3` passes at `2^11` and fails at `2^10`;
    `k = 4` passes at `2^12` and fails at `2^11`;
    `k = 5` passes at `2^13` and fails at `2^12`. -/
theorem char2_chowla_thresholds :
    betPasses (2 ^ 11) 1 6 3 ∧ ¬ betPasses (2 ^ 10) 1 6 3 ∧
    betPasses (2 ^ 12) 1 8 3 ∧ ¬ betPasses (2 ^ 11) 1 8 3 ∧
    betPasses (2 ^ 13) 1 10 3 ∧ ¬ betPasses (2 ^ 12) 1 10 3 := by
  decide

/-- Classical Richert weighted-sieve inequality `4^25 < 3^32` (equivalently
    `25/32 < log 3 / log 4`) verifying the exact `P_2` baseline threshold. -/
theorem richert_baseline_ineq : 4 ^ 25 < 3 ^ 32 := by
  decide

/-- Classical Greaves linear-sieve constant verification:
    `500 / 103 < 5 - 124820 / 10^6` (`4.854368... < 4.875180`). -/
theorem greaves_baseline_ineq : 500 * 1000000 < 103 * (5 * 1000000 - 124820) := by
  decide

end TwinGoldbach
