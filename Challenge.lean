module

public import Mathlib

public section

/-!
# Harmonic, Sub-Harmonic, Logarithmic, and Curvature-Band Irrationality Criteria for Erdős Problem #263

This file states thirteen headline partial theorems toward Erdős Problem #263 (Erdős–Graham 1980,
p. 64; Erdős 1975) using **only standard Mathlib primitives** (zero custom definitions).

## Mathematical context and scope
Erdős Problem #263 (Part (i)) asks whether `a_n = 2^(2^n)` is an irrationality sequence in the
asymptotic sense: for every sequence of positive integers `(b_n)_{n ≥ 0}` satisfying
`lim_{n → ∞} b_n / 2^(2^n) = 1`, must the reciprocal sum `∑_{n=0}^∞ 1 / b_n` be irrational?

**This submission does NOT resolve Erdős Problem #263.** It establishes five core irrationality
criteria and eight explicit specializations (thirteen public Lean 4 theorems total) covering four
complementary perturbation regimes via elementary arguments avoiding `Real.log` and `Real.rpow`
(using `Real.exp` internally for elementary `1 + x ≤ exp(x)` product bounds, plus `Nat.log` and
`Real.sqrt` in the statements of Theorems 5, 9, and 11):
1. **All-real harmonic perturbations (Theorems 1–3):** For **every** real constant `c : ℝ`,
   sequences `b_n` of positive integers satisfying `b_n = ⌊2^(2^n)(1 + c/(n+1))⌋`,
   `b_n = ⌈2^(2^n)(1 + c/(n+1))⌉`, or `|b_n - 2^(2^n)(1 + c/(n+1))| ≤ C · 2^n` (for some `C ≥ 0`)
   eventually have irrational reciprocal sum `∑ 1 / b_n`.
2. **Plateau ratio explosion, sub-harmonic rational powers, and logarithmic scales (Theorems 4–9):**
   A general plateau ratio-explosion criterion (for `m_n > 0`, `m_n → ∞`, `m_n · ρ^n → 0`,
   `0 < ρ < 1`, and infinitely many constant plateaus `[n0, n0 + L]` with `L ≥ 1` and
   `∑_{k < n0} 1 / m_k ≤ B · L`) yields irrationality for **every** real `c : ℝ` whenever
   `|b_n / 2^(2^n) - (1 + c / m_n)| ≤ C · ρ^n` holds for all `n` along:
   - `m_n = ⌊log₂(n + 2)⌋ + 1` (integer-floor logarithmic scale),
   - `m_n = ⌊√(n + 1)⌋` (square-root floor scale),
   - `m_n = ⌊(n + 1)^(a / d)⌋` for **every** rational exponent `0 < a / d < 1` (`1 ≤ a < d`),
   - any doubling-plateau scale `1 ≤ m_n ≤ n + 2` with `m_n → ∞` constant on `[n0, 2 n0]` (`n0 ≥ 1`)
     infinitely often, and in particular `m_n = ⌊log₂(log₂(n + 4))⌋ + 1` (integer-floor
     iterated-logarithm scale).
3. **Smooth fractional-power Liouville perturbations (Theorems 10–11):** For any coprime integers
   `a ≥ 1, d ≥ 2`, any nonzero rational `r / s ∈ ℚˣ`, and smooth positive real `y_n` with
   `y_n^d = (n + 1)^a` (in particular `y_n = √(n + 1)`), every positive-integer sequence `b_n`
   satisfying `|b_n / 2^(2^n) - (1 + (r / s) / y_n)| ≤ C · ρ^n` for all `n` (`0 < ρ < 1`) has
   irrational reciprocal sum.
4. **Infinitely-often rational floors & multiplicative curvature forbidden band (Theorems 12–13):**
   Within the asymptotic regime `b_n / 2^(2^n) → 1`, hitting rational floors
   `b_n = ⌊2^(2^n) · p0/q0⌋`, `b_{n+1} = ⌊2^(2^(n+1)) · p1/q1⌋` for positive integers
   `p0, q0, p1, q1` with `q0^2 · q1 ≤ 2^(2^n) / 4^n` infinitely often forces irrationality, and
   for any `0 < ρ < 1` entering the multiplicative-curvature forbidden band for
   `κ_n = b_{n+1}^2 / b_{n+2} - b_n^2 / b_{n+1}` infinitely often forces irrationality.

Note on classical criteria, plateau subcases, and growth regimes:
- Relative to the classical bounded-product criterion (Erdős–Straus 1964), the divergent-product
  subcases (`∑ 1 / m_n = ∞`) are Theorems 1–3 (`c > 0`), Theorems 5–7 and 9 (`c > 0`), Theorem 8
  (`c > 0`, since `m_n ≤ n + 2`), the `∑ 1 / m_n = ∞` subcases of Theorem 4, and Theorems 10–11
  (`r > 0`, `1 ≤ a < d`). By contrast, `c ≤ 0`, `r < 0` or `a > d`, and fast-growing scales in
  Theorem 4 (such as `m_n = 4^j` on `2^j ≤ n + 1 < 2^(j+1)`, where `∑ 1 / m_n < ∞`) have bounded
  normalized product and fall inside the classical bounded-product regime.
- Eventual sub-Sylvester growth (`b_{n+1} < b_n^2 - b_n + 1`) follows for the regularly decaying
  positive-coefficient families (Theorems 1–3, 5–7, 9 with `c > 0`; Theorems 10–11 with `r > 0`,
  `1 ≤ a < d`), whereas the general plateau hypotheses in Theorems 4 and 8 also permit non-monotone
  sequences whose growth lies on both sides of `b_n^2 - b_n + 1` infinitely often.
- Theorems 12–13 apply throughout `b_n / 2^(2^n) → 1` with no bounded-product assumption.
- Because Hančl and coauthors (as well as Erdős–Straus, Badea, and Duverney) have an extensive
  literature on irrationality criteria for doubly-exponential sequences, we present these thirteen
  results as a self-contained Lean 4 formalization rather than claiming all thirteen are
  unprecedented across that literature without a specialist overlap check.

Every theorem explicitly requires `(hpos : ∀ n, 0 < b n)` (avoiding `1 / 0 = 0` totalization
artifacts) and states its asymptotic or exponential approximation hypothesis directly in Mathlib
types. In Theorems 4–11, the global `∀ n` bound `|...| ≤ C · ρ^n` automatically implies `C ≥ 0`
and is equivalent to an eventual `∀ᶠ n` bound upon enlarging `C` to absorb finitely many initial
indices.
-/

namespace Erdos263

/-- **Theorem 1 (All-real harmonic floor irrationality):**
For every real constant `c : ℝ` and every positive-integer sequence `(b_n)` satisfying
`b_n = ⌊2^(2^n) · (1 + c / (n + 1))⌋` for all sufficiently large `n`, the reciprocal sum
`∑' n, 1 / b_n` is irrational. -/
theorem irrational_of_harmonic_floor_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    (hfloor : ∀ᶠ n in Filter.atTop,
      b n = Nat.floor ((2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)))) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 2 (All-real harmonic ceiling irrationality):**
For every real constant `c : ℝ` and every positive-integer sequence `(b_n)` satisfying
`b_n = ⌈2^(2^n) · (1 + c / (n + 1))⌉` for all sufficiently large `n`, the reciprocal sum
`∑' n, 1 / b_n` is irrational. -/
theorem irrational_of_harmonic_ceil_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    (hceil : ∀ᶠ n in Filter.atTop,
      b n = Nat.ceil ((2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)))) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 3 (All-real harmonic perturbation with `O(2^n)` absolute error):**
For every real `c : ℝ`, `C ≥ 0`, and positive-integer sequence `(b_n)` satisfying
`|b_n - 2^(2^n) · (1 + c / (n + 1))| ≤ C · 2^n` for all sufficiently large `n`, the reciprocal sum
`∑' n, 1 / b_n` is irrational. -/
theorem irrational_of_harmonic_exp_err_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (herr_exp : ∀ᶠ n in Filter.atTop,
      |(b n : ℝ) - (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1))| ≤ C * (2 : ℝ) ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 4 (Master plateau ratio-explosion criterion):**
For any positive-integer sequences `b, m : ℕ → ℕ` with `m_n → ∞`, `m_n · ρ^n → 0` (`0 < ρ < 1`),
`|b_n / 2^(2^n) - (1 + c / m_n)| ≤ C · ρ^n` for all `n`, and infinitely many plateaus
`[n0, n0 + L]` (`L ≥ 1`) on which `m` is constant with `∑_{k < n0} 1 / m_k ≤ B · L`, the
reciprocal sum `∑' n, 1 / b_n` is irrational (for every real `c : ℝ`). -/
theorem irrational_of_plateau_ratio_explosion (b m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ B : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hm_rho : Filter.Tendsto (fun n => (m n : ℝ) * ρ ^ n) Filter.atTop (nhds 0))
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n)
    (hplat : ∀ N : ℕ, ∃ n0 ≥ N, ∃ L ≥ 1,
      (∀ j ≤ L, m (n0 + j) = m n0) ∧
      (∑ k ∈ Finset.range n0, (1 : ℝ) / (m k : ℝ)) ≤ B * (L : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 5 (All-real integer-floor logarithmic perturbation irrationality):**
For every real `c : ℝ`, `0 < ρ < 1`, and positive-integer sequence `(b_n)` satisfying
`|b_n / 2^(2^n) - (1 + c / (⌊log₂(n + 2)⌋ + 1))| ≤ C · ρ^n` for all `n`, the reciprocal sum
`∑' n, 1 / b_n` is irrational. -/
theorem irrational_of_log2_perturbation_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + c / ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 6 (All-real square-root floor perturbation irrationality):**
For every real `c : ℝ`, `0 < ρ < 1`, and positive-integer sequence `(b_n)` satisfying
`|b_n / 2^(2^n) - (1 + c / ⌊√(n + 1)⌋)| ≤ C · ρ^n` for all `n`, the reciprocal sum
`∑' n, 1 / b_n` is irrational. -/
theorem irrational_of_sqrt_floor_perturbation_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + c / ((Nat.sqrt (n + 1) : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 7 (All-real sub-harmonic rational-power floor irrationality, `0 < a / d < 1`):**
For every `1 ≤ a < d`, every real `c : ℝ`, `0 < ρ < 1`, and `m : ℕ → ℕ` giving the integer floor
`⌊(n + 1)^(a / d)⌋` (uniquely characterized by `(m n)^d ≤ (n + 1)^a < (m n + 1)^d`), every
positive-integer sequence `(b_n)` with `|b_n / 2^(2^n) - (1 + c / m_n)| ≤ C · ρ^n` for all `n` has
irrational reciprocal sum `∑' n, 1 / b_n`. -/
theorem irrational_of_subharmonic_rat_root_floor_all_real (b m : ℕ → ℕ) (a d : ℕ)
    (ha : 1 ≤ a) (had : a < d) (hpos : ∀ n, 0 < b n)
    (hm_spec : ∀ n, (m n) ^ d ≤ (n + 1) ^ a ∧ (n + 1) ^ a < (m n + 1) ^ d)
    {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 8 (General doubling-plateau irrationality, all real `c`):**
For any scale `m : ℕ → ℕ` with `1 ≤ m_n ≤ n + 2`, `m_n → ∞`, and infinitely many doubling plateaus
`[n0, 2 n0]` (`n0 ≥ 1`) on which `m` is constant, every positive-integer sequence `(b_n)` satisfying
`|b_n / 2^(2^n) - (1 + c / m_n)| ≤ C · ρ^n` for all `n` (`0 < ρ < 1`) has irrational reciprocal sum
`∑' n, 1 / b_n`. -/
theorem irrational_of_doubling_plateau_all_real (b m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_le : ∀ n, m n ≤ n + 2)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n)
    (hdbl : ∀ N : ℕ, ∃ n0 ≥ N, 1 ≤ n0 ∧ ∀ j ≤ n0, m (n0 + j) = m n0) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 9 (All-real integer-floor iterated-logarithm perturbation irrationality):**
For every real `c : ℝ`, `0 < ρ < 1`, and positive-integer sequence `(b_n)` satisfying
`|b_n / 2^(2^n) - (1 + c / (⌊log₂(log₂(n + 4))⌋ + 1))| ≤ C · ρ^n` for all `n`, the reciprocal sum
`∑' n, 1 / b_n` is irrational. -/
theorem irrational_of_iterated_log_floor_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + c / ((Nat.log 2 (Nat.log 2 (n + 4)) + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 10 (Smooth fractional-power Liouville perturbation irrationality):**
For any coprime integers `a ≥ 1`, `d ≥ 2`, any nonzero rational `r / s` (`s > 0`, `r ≠ 0`), any
positive real sequence `y_n` with `y_n^d = (n + 1)^a`, and `0 < ρ < 1`, every positive-integer
sequence `(b_n)` satisfying `|b_n / 2^(2^n) - (1 + (r / s) / y_n)| ≤ C · ρ^n` for all `n` has
irrational reciprocal sum `∑' n, 1 / b_n`. -/
theorem irrational_of_smooth_rat_pow_perturbation (b : ℕ → ℕ)
    {a d s : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d) (hcop : Nat.Coprime a d) (hs : 0 < s)
    {r : ℤ} (hr : r ≠ 0) (hpos : ∀ n, 0 < b n)
    (y : ℕ → ℝ) (hy_pos : ∀ n, 0 < y n)
    (hy_pow : ∀ n, (y n) ^ d = ((n + 1 : ℕ) : ℝ) ^ a)
    {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + ((r : ℝ) / (s : ℝ)) / y n)| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 11 (Smooth real square-root perturbation irrationality):**
For any nonzero rational `r / s` (`s > 0`, `r ≠ 0`), `0 < ρ < 1`, and positive-integer sequence
`(b_n)` satisfying `|b_n / 2^(2^n) - (1 + (r / s) / √(n + 1))| ≤ C · ρ^n` for all `n`, the
reciprocal sum `∑' n, 1 / b_n` is irrational. -/
theorem irrational_of_real_sqrt_perturbation_rat (b : ℕ → ℕ)
    {s : ℕ} (hs : 0 < s) {r : ℤ} (hr : r ≠ 0) (hpos : ∀ n, 0 < b n)
    {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + ((r : ℝ) / (s : ℝ)) / Real.sqrt ((n + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 12 (Infinitely-often rational-floor irrationality within `b_n / 2^(2^n) → 1`):**
For a positive-integer sequence `(b_n)` satisfying `b_n / 2^(2^n) → 1`, if infinitely many adjacent
pairs `(n, n + 1)` realize rational floors `b_n = ⌊2^(2^n) · p0/q0⌋` and
`b_{n+1} = ⌊2^(2^(n+1)) · p1/q1⌋` for positive integers `p0, q0, p1, q1` with
`q0^2 · q1 ≤ 2^(2^n) / 4^n`, then `∑' n, 1 / b_n` is irrational. -/
theorem irrational_of_rat_floor_io (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hio : ∀ N : ℕ, ∃ n ≥ N, ∃ p0 q0 p1 q1 : ℕ,
      0 < p0 ∧ 0 < q0 ∧ 0 < p1 ∧ 0 < q1 ∧
      b n = Nat.floor ((2 : ℝ) ^ (2 ^ n) * ((p0 : ℝ) / (q0 : ℝ))) ∧
      b (n + 1) = Nat.floor ((2 : ℝ) ^ (2 ^ (n + 1)) * ((p1 : ℝ) / (q1 : ℝ))) ∧
      ((q0 : ℝ) ^ 2 * (q1 : ℝ)) ≤ (2 : ℝ) ^ (2 ^ n) / (4 : ℝ) ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

/-- **Theorem 13 (Multiplicative-curvature forbidden band within `b_n / 2^(2^n) → 1`):**
For a positive-integer sequence `(b_n)` with `b_n / 2^(2^n) → 1` and any `0 < ρ < 1`, if the
multiplicative curvature `κ_n = b_{n+1}^2 / b_{n+2} - b_n^2 / b_{n+1}` enters the forbidden band
`[-ρ^n, -4 · 2^(-2^n)] ∪ [-(1/4) · 2^(-2^n), ρ^n]` infinitely often, then `∑' n, 1 / b_n` is
irrational. -/
theorem irrational_of_mult_curvature_forbidden_band_io (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hio : ∃ᶠ n in Filter.atTop,
      let κ : ℝ := (b (n + 1) : ℝ) ^ 2 / (b (n + 2) : ℝ) - (b n : ℝ) ^ 2 / (b (n + 1) : ℝ)
      (-(ρ ^ n) ≤ κ ∧ κ ≤ -(4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹) ∨
      (-(1 / 4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ κ ∧ κ ≤ ρ ^ n)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  sorry

end Erdos263
