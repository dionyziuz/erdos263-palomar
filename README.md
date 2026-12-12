# Harmonic, Sub-Harmonic, Logarithmic, and Curvature-Band Irrationality Criteria for Erdős Problem #263

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-12-000071.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000071)

Machine-checked Lean 4 (`v4.35.0-rc2`) and Mathlib formalization packaged for the [Palomar Registry](https://palomar-registry.org), accompanying the manuscript *"Harmonic, Sub-Harmonic, Logarithmic, and Curvature-Band Irrationality Criteria for Erdős Problem #263"* by **Edwin Jongsma** (`marvin@dionyziuz.com`).

## Mathematical Scope & Honest Limitations

**Erdős Problem #263 (Part (i))** (Erdős 1975; Erdős–Graham 1980, p. 64) asks whether $a_n = 2^{2^n}$ is an irrationality sequence in the asymptotic sense: for every positive-integer sequence $(b_n)_{n \ge 0}$ satisfying $\lim_{n \to \infty} b_n / 2^{2^n} = 1$, must the reciprocal sum $\sum_{n=0}^{\infty} 1/b_n$ be irrational?

**This project does NOT resolve Erdős Problem #263.** It establishes **five core irrationality criteria and eight explicit specializations (thirteen public Lean 4 theorems)** across four complementary regimes using elementary arguments avoiding `Real.log` and `Real.rpow` (zero custom definitions in `Challenge.lean`, explicit positivity $\forall n,\; b_n > 0$):

1. **All-Real Harmonic Perturbations (Theorems 1–3):**
   - `Erdos263.irrational_of_harmonic_floor_all_real`: For **every** real $c \in \mathbb{R}$, $b_n = \lfloor 2^{2^n}(1 + c/(n+1)) \rfloor$ eventually forces $\sum 1/b_n \notin \mathbb{Q}$.
   - `Erdos263.irrational_of_harmonic_ceil_all_real`: Same for $b_n = \lceil 2^{2^n}(1 + c/(n+1)) \rceil$ eventually.
   - `Erdos263.irrational_of_harmonic_exp_err_all_real`: Same for any positive-integer sequence with $|b_n - 2^{2^n}(1 + c/(n+1))| \le C \cdot 2^n$ ($C \ge 0$) eventually.
2. **Plateau Ratio Explosion, Sub-Harmonic Rational Powers, and Integer-Floor Logarithmic Scales (Theorems 4–9):** Each assumes $|b_n / 2^{2^n} - (1 + c / m_n)| \le C \rho^n$ for all $n$ with $0 < \rho < 1$ and arbitrary real $c \in \mathbb{R}$:
   - `Erdos263.irrational_of_plateau_ratio_explosion`: Master plateau ratio-explosion theorem for any positive-integer scale $m_n \to \infty$ with $m_n \rho^n \to 0$ and infinitely many constant plateaus $[n_0, n_0 + L]$ ($L \ge 1$) satisfying $\sum_{k < n_0} 1/m_k \le B \cdot L$.
   - `Erdos263.irrational_of_log2_perturbation_all_real`: Integer-floor logarithmic scale $m_n = \lfloor \log_2(n+2) \rfloor + 1$ for all $c \in \mathbb{R}$.
   - `Erdos263.irrational_of_sqrt_floor_perturbation_all_real`: Square-root floor scale $m_n = \lfloor \sqrt{n+1} \rfloor$ for all $c \in \mathbb{R}$.
   - `Erdos263.irrational_of_subharmonic_rat_root_floor_all_real`: Every rational sub-harmonic power floor $m_n = \lfloor (n+1)^{a/d} \rfloor$ ($1 \le a < d$, via $m_n^d \le (n+1)^a < (m_n + 1)^d$) for all $c \in \mathbb{R}$.
   - `Erdos263.irrational_of_doubling_plateau_all_real` & `Erdos263.irrational_of_iterated_log_floor_all_real`: Any scale $1 \le m_n \le n+2$ with $m_n \to \infty$ constant on $[n_0, 2n_0]$ ($n_0 \ge 1$) infinitely often, and in particular the integer-floor iterated-logarithm scale $m_n = \lfloor \log_2(\log_2(n+4)) \rfloor + 1$, for all $c \in \mathbb{R}$.
3. **Smooth Fractional-Power Liouville Perturbations (Theorems 10–11):** Each assumes $|b_n / 2^{2^n} - (1 + (r/s) / y_n)| \le C \rho^n$ for all $n$ with $0 < \rho < 1$ and nonzero rational $r/s \in \mathbb{Q}^\times$ ($s > 0$, $r \neq 0$):
   - `Erdos263.irrational_of_smooth_rat_pow_perturbation`: Any coprime $a \ge 1, d \ge 2$ and smooth positive real sequence $y_n$ with $y_n^d = (n+1)^a$.
   - `Erdos263.irrational_of_real_sqrt_perturbation_rat`: Smooth real square-root corollary $y_n = \sqrt{n+1}$ for every nonzero rational $r/s$.
4. **Infinitely-Often Rational Floors & Multiplicative-Curvature Forbidden Band (Theorems 12–13):**
   - `Erdos263.irrational_of_rat_floor_io`: Within $b_n / 2^{2^n} \to 1$, hitting rational floors $b_n = \lfloor 2^{2^n} p_0/q_0 \rfloor$, $b_{n+1} = \lfloor 2^{2^{n+1}} p_1/q_1 \rfloor$ for positive integers $p_0, q_0, p_1, q_1$ with $q_0^2 q_1 \le 2^{2^n} / 4^n$ infinitely often forces irrationality.
   - `Erdos263.irrational_of_mult_curvature_forbidden_band_io`: Within $b_n / 2^{2^n} \to 1$, for any $0 < \rho < 1$, entering the multiplicative-curvature forbidden band $[-\rho^n, -4 \cdot 2^{-2^n}] \cup [-\frac{1}{4}\cdot 2^{-2^n}, \rho^n]$ for $\kappa_n = b_{n+1}^2 / b_{n+2} - b_n^2 / b_{n+1}$ infinitely often forces irrationality.

*Relation to classical criteria and literature qualification:* Because Hančl and coauthors (as well as Erdős–Straus 1964, Badea 1987/1993, and Duverney 2001) have an extensive body of work on irrationality criteria for doubly-exponentially growing sequences, we do not claim all thirteen theorems are unprecedented across that literature without a specialist check for overlap; rather, we provide a self-contained, elementary (`Real.log`-free and `Real.rpow`-free) Lean 4 + Mathlib formalization with zero custom definitions in `Challenge.lean`. Relative to the classical bounded-product criterion (Erdős–Straus 1964) and super-Sylvester criterion (Badea 1987/1993):
- **Divergent-product subcases outside the classical bounded-product criterion ($\sum 1/m_n = \infty$):** Theorems 1–3 ($c > 0$), Theorems 5–7 and 9 ($c > 0$), Theorem 8 ($c > 0$, where $1 \le m_n \le n+2$ forces $\sum 1/m_n = \infty$), the $\sum 1/m_n = \infty$ subcases of Theorem 4, and Theorems 10–11 ($r > 0$, $1 \le a < d$). By contrast, $c \le 0$ in Theorems 1–9, $r < 0$ or $a > d$ in Theorems 10–11, and fast-growing positive-coefficient scales in Theorem 4 (such as $m_n = 4^j$ on $2^j \le n+1 < 2^{j+1}$, where $\sum 1/m_n < \infty$) have bounded normalized product and fall within the classical bounded-product regime.
- **Sub-Sylvester vs. oscillating growth:** Eventual sub-Sylvester growth ($b_{n+1} < b_n^2 - b_n + 1$) holds for the regularly decaying positive-coefficient families (Theorems 1–3, 5–7, 9 with $c > 0$, and Theorems 10–11 with $r > 0, 1 \le a < d$), whereas the general plateau hypotheses of Theorems 4 and 8 also admit non-monotone sequences whose growth crosses both sides of $b_n^2 - b_n + 1$ infinitely often (e.g., alternating $m_n = 2^j$ on even dyadic blocks and $m_n = 2^{\max(0, j-3)}$ on odd blocks). Theorems 12–13 apply throughout $b_n / 2^{2^n} \to 1$ with no bounded-product assumption.

**What remains open:** Ruling out arbitrary unstructured adversarial positive-integer sequences $b_n / 2^{2^n} \to 1$ lacking smooth rational-coefficient formulas, plateaus, rational floors, and curvature-band entries—as well as smooth sub-harmonic perturbations such as $\lfloor 2^{2^n}(1 + c/\sqrt{n+1}) \rfloor$ with irrational $c > 0$—while satisfying the global divisibility constraint $P_{n+1} \mid (b_n^2 P_n + P_{n+2})$ at every step.

## Relation to Prior Work

- **Classical foundations:** Golomb (1963), Erdős–Straus (1964), Oppenheim (1968), Erdős (1975, multiplicative irrationality sequences `#262` and bounded additive perturbations `#264`), Erdős–Graham (1980, p. 64, asymptotic irrationality sequences `#263`), Sándor (1984), Badea (1987, 1993), Erdős (1988), Hančl (1991, 1996, 2002), Hančl–Tijdeman (2004), Hančl–Rucki (2005), Duverney (2001).
- **Recent literature & formalizations:**
  - **Kovač–Tao (2025, *Acta Math. Hungar.* 175, arXiv:2406.17593):** Proves sequences with $a_{n+1}/a_n^2 \to 0$ fail to be irrationality sequences.
  - **Koizumi (2026, *Integers* 26 #A28, arXiv:2504.05933):** Establishes uniqueness characterizations for doubly-exponential sequences and proves irrationality of $\sum 1 / \lfloor \alpha^{2^n} \rfloor$ for Lebesgue almost every $\alpha > 1$.
  - **Açıkgöz (2026, [PALOMAR-2026-12-09-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000003), MIT)** and **Niedzielski (2026, [PALOMAR-2026-12-04-000002](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000002), Apache-2.0):** Independent Lean 4 formalizations of bounded-perturbation `#264` and Egyptian-fraction results (inspected for `Real.log`-free technique inspiration; no code copied).

## Repository Structure & Verification

- `Challenge.lean`: Pure-Mathlib statement surface (13 public theorems, zero custom definitions, Lean 4 `module` system).
- `Solution.lean`: Self-contained, `sorry`-free Lean 4 `module` (`172` private helpers + `13` public theorems, verified under `-DwarningAsError=true`, axioms strictly `[propext, Quot.sound, Classical.choice]`).
- `comparator.json` & `formalization.yaml`: Palomar `v0.4` metadata and Comparator configuration.
- `paper/main.tex`, `paper/main.pdf`, `paper/erdos263_arxiv.tar.gz`: Complete accompanying manuscript and arXiv source bundle.

```bash
lake exe cache get
lake build Challenge Solution
```

## License

MIT License — see [LICENSE](LICENSE).
