# JSP-000912 / Erdős Problem #1099 — Sums of Powers of Consecutive Divisor Ratios

Clean-room Lean 4 (`v4.31.0`, official `mathlib` `v4.31.0` only) formalization of the affirmative resolution of **Erdős Problem #1099** (`JSP-000912`), originally settled by Michael D. Vose (1984):

> **Problem (Erdős 1981; JSP-000912):** Let $1 = d_1 < d_2 < \dots < d_{\tau(n)} = n$ be the divisors of $n$, and for $\alpha > 1$ define
> $$h_\alpha(n) = \sum_{i=1}^{\tau(n)-1} \left(\frac{d_{i+1}}{d_i} - 1\right)^\alpha.$$
> Is it true that $\liminf_{n \to \infty} h_\alpha(n) < \infty$?
>
> **Answer:** **Yes** (Vose 1984, *Integers with consecutive divisors in small ratio*, J. Number Theory 19, 233–238), and in fact there exists a single universal unbounded sequence $N_k \to \infty$ along which $h_\alpha(N_k) \le C(\alpha)$ for every $\alpha > 1$, which also implies Erdős's motivating ratio-sum bound $\liminf_{n \to \infty} \left(\sum_i \frac{d_{i+1}}{d_i} - \tau(n) - \log n\right) < \infty$.

## Main Formalized Theorems

All theorems are kernel-verified in Lean `v4.31.0` with **0 errors, 0 warnings, 0 `sorry`/`admit`/`native_decide`/custom axioms**, depending strictly on `[propext, Classical.choice, Quot.sound]`:

- `Jsp000912.erdos_1099` (`Jsp000912/Main.lean`):
  ```lean
  theorem erdos_1099 :
      ∀ α : ℝ, 1 < α → ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, h α n ≤ C
  ```
- `Jsp000912.erdos_1099_universal_sequence` (`Jsp000912/Main.lean`):
  ```lean
  theorem erdos_1099_universal_sequence :
      ∃ seq : ℕ → ℕ, Tendsto seq atTop atTop ∧
        ∀ α : ℝ, 1 < α → ∃ C : ℝ, ∀ k : ℕ, h α (seq k) ≤ C
  ```
- `Jsp000912.erdos_1099_ratio_sum` (`Jsp000912/Main.lean`):
  ```lean
  theorem erdos_1099_ratio_sum :
      ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        ∑ i : Fin (n.divisors.card - 1),
            ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1) -
          (n.divisors.card : ℝ) - Real.log (n : ℝ) ≤ C
  ```

## Proof Architecture

This formalization uses a completely elementary, self-contained binary-refinement construction requiring no prime-number estimates:

1. **`Jsp000912/DivisorOrder.lean`**: Strict monotonicity, next-divisor characterization (`nth_dvd_next_le`), exact reflection symmetry `d_{τ-1-i} = n / d_i` (`nth_dvd_reflect`), half-range symmetry reduction `h_le_two_mul_half`, and telescoping logarithmic band estimates (`sum_ratio_sub_one_le_log`).
2. **`Jsp000912/DyadicFactors.lean`**: Explicit binary-refinement factors `dyadicF t = 6 * ∏_{j=1}^t 2^j(2^j + 1)` with bit-length `O(t^2)` (`dyadicF_le_two_pow`) and two-sided `(1 + 2^(-t))`-dense divisor covering (`dyadic_cover`) on `[dyadicQ t, 2 * dyadicQ t)`.
3. **`Jsp000912/VoseSequence.lean`**: Universal sequence `voseN k = 2^(voseExp k) * ∏_{s=0}^k dyadicF s`, dyadic-shift gap bounds across bands `[Q_t, Q_{t+1})` and `[Q_k, 2^(voseExp k))`, and uniform bound `exists_bound_h_voseN` for all `α > 1` via summable polynomial-times-geometric series.
4. **`Jsp000912/Main.lean`**: Main theorems `erdos_1099`, `erdos_1099_universal_sequence`, and `erdos_1099_ratio_sum`.
5. **`AxiomAudit.lean`**: Prints exact axiom dependencies for all main theorems.

## Reproduction & Verification

```bash
lake build
lake env lean AxiomAudit.lean
```

Expected output of `lake env lean AxiomAudit.lean`:
```text
'Jsp000912.erdos_1099' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jsp000912.erdos_1099_universal_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jsp000912.erdos_1099_ratio_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jsp000912.exists_bound_h_voseN' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution & AI Assistance Disclosure

- **Mathematical Solution Author:** Michael D. Vose (1984), *Integers with consecutive divisors in small ratio*, J. Number Theory 19 (1984), 233–238. (No mathematical solver credit is claimed by the submitter.)
- **Lean 4 Formalization Author:** Lluis Eriksson (`@lluiseriksson`), Independent Researcher, Östersund, Sweden (`editor@airr.science`).
- **AI Assistance Disclosure:** This Lean 4 formalization was authored cleanly from scratch with AI assistance (Google Antigravity) under human direction, and independently verified by the Lean `v4.31.0` kernel against official `mathlib` `v4.31.0`.
- **License:** MIT License (code), CC-BY-4.0 (documentation).
