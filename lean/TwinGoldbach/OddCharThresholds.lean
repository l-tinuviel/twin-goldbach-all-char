/-
  TwinGoldbach/OddCharThresholds.lean
  Exact kernel-checked (`decide`, zero `native_decide`, zero custom axioms)
  large-integer-power certificates for Theorem 1.2 (unified odd-characteristic
  twins, Goldbach, and general affine pairs across all p >= 3).
-/
import TwinGoldbach.SwitchAlgebra

namespace TwinGoldbach

set_option exponentiation.threshold 1000

/-- Improvement factor over Sawin-Shusterman (Annals 2022, `q > 685090 p^2`):
    `685090 / 243 = 2819` (a factor > 2819 improvement in the universal threshold). -/
theorem odd_universal_improvement_factor : 685090 / 243 = 2819 ∧ 243 * 2819 < 685090 := by
  decide

/-- Exact odd-characteristic scalar switch certificate at `q = 3^8 = 6561`:
    `(X_hi, r_hi, U_hi) = (3/10, 1/25, 1/15)` satisfies `c = 3/25` and
    `1 - 2(3/10) - (7/10)(1/15) - 2(3/25) = 17/150 > 0`. -/
theorem odd_scalar_cert_3_8 :
    apPasses (3 ^ 8) 3 10 true ∧
    betPasses (3 ^ 8) 1 25 1 ∧
    apPasses (3 ^ 8) 1 15 false ∧
    2 * 3 * 150 + 7 * 10 + 2 * 3 * 60 < 10 * 150 := by
  decide

/-- Exact odd-characteristic general-affine certificate at `q = 3^8 = 6561`:
    `(X_hi, r_hi) = (3/10, 1/28)` gives `c = 3/28`, `U_aff = 6/31 < 3/14`,
    and positive margin `1 - 2(3/10) - (7/10)(3/14) - 6/28 > 0`. -/
theorem odd_affine_cert_3_8 :
    apPasses (3 ^ 8) 3 10 true ∧
    betPasses (3 ^ 8) 1 28 1 ∧
    (2 * 3 * 14 < 3 * 31) ∧
    (2 * 3 * 140 + 7 * 30 + 6 * 50 < 10 * 140) := by
  decide

/-- Exact odd-characteristic scalar and affine certificates at `q = 5^6 = 15625`:
    `(X_hi, r_hi, U_hi) = (13/50, 1/45, 1/20)` (and `U_aff = 2/10 = 1/5`). -/
theorem odd_cert_5_6 :
    apPasses (5 ^ 6) 13 50 true ∧
    betPasses (5 ^ 6) 1 45 1 ∧
    apPasses (5 ^ 6) 1 20 false ∧
    (2 * 5 * 10 ≤ 2 * (45 + 5)) ∧
    (2 * 13 * 90 + 37 * 18 + 2 * 5 * 100 < 50 * 90) := by
  decide

/-- Exact odd-characteristic scalar certificate at `q = 7^5 = 16807`. -/
theorem odd_scalar_cert_7_5 :
    apPasses (7 ^ 5) 13 50 true ∧
    betPasses (7 ^ 5) 1 45 1 ∧
    apPasses (7 ^ 5) 1 20 false ∧
    (2 * 13 * 180 + 37 * 9 + 2 * 7 * 200 < 50 * 180) := by
  decide

/-- Exact odd-characteristic general-affine certificate at `q = 7^5 = 16807`:
    `(X_hi, r_hi) = (32/125, 1/48)` gives `c = 7/48`, `U_aff = 14/55`. -/
theorem odd_affine_cert_7_5 :
    apPasses (7 ^ 5) 32 125 true ∧
    betPasses (7 ^ 5) 1 48 1 ∧
    (2 * 32 * 48 * 55 + 93 * 14 * 48 + 2 * 7 * 125 * 55 < 125 * 48 * 55) := by
  decide

/-- Exact odd-characteristic scalar and affine certificates at `q = 11^5 = 161051`. -/
theorem odd_cert_11_5 :
    apPasses (11 ^ 5) 1 5 true ∧
    betPasses (11 ^ 5) 1 100 1 ∧
    apPasses (11 ^ 5) 1 50 false ∧
    (2 * 1 * 100 * 111 + 4 * 22 * 100 + 2 * 11 * 5 * 111 < 5 * 100 * 111) := by
  decide

/-- Exact odd-characteristic scalar certificate at `q = 13^4 = 28561`. -/
theorem odd_scalar_cert_13_4 :
    apPasses (13 ^ 4) 6 25 true ∧
    betPasses (13 ^ 4) 1 60 1 ∧
    apPasses (13 ^ 4) 1 30 false ∧
    (2 * 6 * 60 + 19 * 2 + 2 * 13 * 25 < 25 * 60) := by
  decide

/-- Exact odd-characteristic general-affine certificate at `q = 13^5 = 371293`. -/
theorem odd_affine_cert_13_5 :
    apPasses (13 ^ 5) 1 5 true ∧
    betPasses (13 ^ 5) 1 100 1 ∧
    (2 * 1 * 100 * 113 + 4 * 26 * 100 + 2 * 13 * 5 * 113 < 5 * 100 * 113) := by
  decide

/-- Exact odd-characteristic general-affine certificate at `q = 17^4 = 83521`:
    `(X_hi, r_hi) = (11/50, 1/105)` gives `c = 17/105`, `U_aff = 34/122`. -/
theorem odd_affine_cert_17_4 :
    apPasses (17 ^ 4) 11 50 true ∧
    betPasses (17 ^ 4) 1 105 1 ∧
    (2 * 11 * 105 * 122 + 39 * 34 * 105 + 2 * 17 * 50 * 122 < 50 * 105 * 122) := by
  decide

/-- Exact odd-characteristic scalar certificate at `q = 79^3 = 493039`:
    `(X_hi, r_hi, U_hi) = (9/50, 1/250, 1/125)` proves all `q = p^3` with `p ≥ 79` pass. -/
theorem odd_scalar_cert_79_3 :
    apPasses (79 ^ 3) 9 50 true ∧
    betPasses (79 ^ 3) 1 250 1 ∧
    apPasses (79 ^ 3) 1 125 false ∧
    (2 * 9 * 250 + 41 * 2 + 2 * 79 * 50 < 50 * 250) := by
  decide

/-- Exact odd-characteristic failure obstruction at `q = 3^7 = 2187`:
    `X > 1/3`, `r > 1/18`, `U > 1/10` force negative margin `1 - 2(1/3) - (2/3)(1/10) - 2(3/18) < 0`. -/
theorem odd_obstruction_3_7 :
    ¬ apPasses (3 ^ 7) 1 3 true ∧
    ¬ betPasses (3 ^ 7) 1 18 1 ∧
    ¬ apPasses (3 ^ 7) 1 10 false ∧
    3 * 30 < 2 * 1 * 30 + 2 * 3 + 2 * 3 * 5 := by
  decide

/-- Exact odd-characteristic failure obstruction at `q = 5^5 = 3125`:
    `X > 8/25`, `r > 1/22`, `U > 1/12` force negative margin. -/
theorem odd_obstruction_5_5 :
    ¬ apPasses (5 ^ 5) 8 25 true ∧
    ¬ betPasses (5 ^ 5) 1 22 1 ∧
    ¬ apPasses (5 ^ 5) 1 12 false ∧
    25 * 132 < 2 * 8 * 132 + 17 * 11 + 2 * 5 * 25 * 6 := by
  decide

/-- Monotonicity precondition `B₁(1/2) = 4 < 3 log₂ 3 = log₂ 27`:
    since `2^4 < 3^3`, every odd prime power `q = p^a` with `p ≥ 3, a ≥ 3`
    satisfies `K = log₂ q ≥ log₂ 27 > 4 = B₁(1/2)`, forcing `r = B₁⁻¹(K) < 1/2`. -/
theorem odd_r_lt_half_bound : 2 ^ 4 < 3 ^ 3 := by
  decide

/-- Exact odd-characteristic scalar failure obstruction at `q = 7^4 = 2401`. -/
theorem odd_obstruction_7_4 :
    ¬ apPasses (7 ^ 4) 31 100 true ∧
    ¬ betPasses (7 ^ 4) 1 23 1 ∧
    ¬ apPasses (7 ^ 4) 1 12 false ∧
    100 * 276 < 2 * 31 * 276 + 69 * 23 + 2 * 7 * 100 * 12 := by
  decide

/-- Exact odd-characteristic scalar failure obstruction at `q = 11^4 = 14641`. -/
theorem odd_obstruction_11_4 :
    ¬ apPasses (11 ^ 4) 29 112 true ∧
    ¬ betPasses (11 ^ 4) 1 46 1 ∧
    ¬ apPasses (11 ^ 4) 1 24 false ∧
    112 * 1104 < 2 * 29 * 1104 + 83 * 46 + 2 * 11 * 112 * 24 := by
  decide

/-- Exact odd-characteristic general-affine failure obstruction at `q = 13^4 = 28561`:
    `(X_lo, r_lo) = (23/100, 1/65)` gives `c_lo = 13/65 = 1/5`, `U_aff = 2/6 = 1/3`,
    and negative margin `1 - 46/100 - (77/100)*(1/3) - 2/5 < 0`. -/
theorem odd_obstruction_13_4_affine :
    ¬ apPasses (13 ^ 4) 23 100 true ∧
    ¬ betPasses (13 ^ 4) 1 65 1 ∧
    (100 * 15 < 2 * 23 * 15 + 77 * 5 + 2 * 13 * 300 / 13) := by
  decide

/-- Monotonicity lift for `p = 3`: every `q = 3^a` with `a ≥ 8` satisfies `3^8 ≤ q`,
    hence passes both the scalar and general-affine switch certificates. -/
theorem odd_char3_all_ge_3_8 (q : Nat) (hq : 3 ^ 8 ≤ q) :
    apPasses q 3 10 true ∧ betPasses q 1 28 1 ∧ apPasses q 1 15 false := by
  exact ⟨apPasses_mono_q hq odd_scalar_cert_3_8.1,
         betPasses_mono_q hq odd_affine_cert_3_8.2.1,
         apPasses_mono_q hq odd_scalar_cert_3_8.2.2.1⟩

end TwinGoldbach
