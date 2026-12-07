import Jsp000912.VoseSequence

/-!
# Erdős Problem #1099 (`JSP-000912`)

Complete clean-room Lean 4 (`v4.31.0`) formalization of Erdős Problem #1099 (`JSP-000912`),
originally settled affirmatively by M. D. Vose,
*Integers with consecutive divisors in small ratio*, J. Number Theory 19 (1984), 233–238.

## Main Theorems

- `erdos_1099`: For every `α > 1`, there exists `C : ℝ` such that `h α n ≤ C` for
  infinitely many `n : ℕ` (`∃ᶠ n in atTop, h α n ≤ C`). Matches `FormalConjectures`
  `Erdos1099.erdos_1099` verbatim.
- `erdos_1099_universal_sequence`: Stronger universal-sequence theorem showing that a single
  unbounded sequence `seq : ℕ → ℕ` satisfies `∀ α > 1, ∃ C, ∀ k, h α (seq k) ≤ C`.
- `erdos_1099_ratio_sum`: Erdős's motivating ratio-sum corollary (`erdos_1099.variants.ratio_sum`),
  `∃ C, ∃ᶠ n in atTop, ∑ i, (d_{i+1} / d_i) - τ(n) - log n ≤ C`.
-/

open Filter

namespace Jsp000912

/-- Stronger universal-sequence form: there exists a single sequence `seq : ℕ → ℕ` tending to
infinity along which `h α (seq k)` is uniformly bounded for every `α > 1`. -/
theorem erdos_1099_universal_sequence :
    ∃ seq : ℕ → ℕ, Tendsto seq atTop atTop ∧
      ∀ α : ℝ, 1 < α → ∃ C : ℝ, ∀ k : ℕ, h α (seq k) ≤ C :=
  ⟨voseN, tendsto_voseN, fun _ hα => exists_bound_h_voseN hα⟩

/-- **Erdős Problem #1099 (`JSP-000912`, main theorem).**
For every `α > 1`, `liminf_{n → ∞} h_α(n) < ∞`, formalized as
`∃ C : ℝ, ∃ᶠ n : ℕ in atTop, h α n ≤ C`. -/
theorem erdos_1099 :
    ∀ α : ℝ, 1 < α → ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, h α n ≤ C := by
  intro α hα
  rcases exists_bound_h_voseN hα with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  have hEv : ∀ᶠ k in atTop, N ≤ voseN k := tendsto_voseN.eventually_ge_atTop N
  rcases hEv.exists with ⟨k, hk⟩
  exact ⟨voseN k, hk, hC k⟩

/-- Elementary inequality `x - log (1 + x) ≤ x^2` for `x ≥ 0`. -/
private lemma sub_log_one_add_le_sq {x : ℝ} (hx : 0 ≤ x) :
    x - Real.log (1 + x) ≤ x ^ 2 := by
  have hpos : (0 : ℝ) < 1 + x := by linarith
  have hlog : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by
    field_simp [ne_of_gt hpos]
    ring
  have hle : x ^ 2 / (1 + x) ≤ x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-- For any `n > 0`, `∑_{i=0}^{τ(n)-2} (d_{i+1} / d_i) - τ(n) - log n ≤ h 2 n`. -/
lemma ratio_sum_sub_le_h_two {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin (n.divisors.card - 1),
        ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1) -
      (n.divisors.card : ℝ) - Real.log (n : ℝ) ≤ h 2 n := by
  set m := n.divisors.card - 1
  have hcard : 0 < n.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hn)⟩
  -- Telescope `∑_{i=0}^{m-1} log (d_{i+1} / d_i) = log n`.
  have hlog_sum :
      ∑ i : Fin m, Real.log ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1) =
        Real.log (n : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j => Real.log ((Nat.nth (· ∣ n) (j + 1) : ℝ) / Nat.nth (· ∣ n) j))]
    have hsplit : ∀ j ∈ Finset.range m,
        Real.log ((Nat.nth (· ∣ n) (j + 1) : ℝ) / Nat.nth (· ∣ n) j) =
          Real.log (Nat.nth (· ∣ n) (j + 1) : ℝ) - Real.log (Nat.nth (· ∣ n) j : ℝ) := by
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      exact Real.log_div
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (nth_dvd_pos hn (by omega))))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (nth_dvd_pos hn (by omega))))
    rw [Finset.sum_congr rfl hsplit, Finset.sum_range_sub (fun j => Real.log (Nat.nth (· ∣ n) j : ℝ)),
      nth_dvd_last hn, nth_dvd_zero hn]
    simp
  have hterm_le :
      ∑ i : Fin m,
          (((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1 - 1) -
            Real.log ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1)) ≤
        ∑ i : Fin m,
          ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1 - 1) ^ (2 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    set x := (Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1 - 1
    have hx : 0 ≤ x := ratio_sub_one_nonneg hn (by omega)
    have h1 := sub_log_one_add_le_sq hx
    have h1x : 1 + x = (Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1 := by dsimp [x]; ring
    rw [h1x] at h1
    change x - Real.log ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1) ≤ x ^ (2 : ℝ)
    rw [Real.rpow_two]
    exact h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlog_sum] at hterm_le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hterm_le
  have hm_cast : (m : ℝ) = (n.divisors.card : ℝ) - 1 := by
    dsimp [m]
    rw [Nat.cast_sub hcard]
    simp
  unfold h
  change _ ≤ ∑ i : Fin m, ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1 - 1) ^ (2 : ℝ)
  linarith

/-- **Erdős Problem #1099 motivating corollary (`erdos_1099.variants.ratio_sum`).**
`liminf_{n → ∞} (∑_i d_{i+1}/d_i - τ(n) - log n) < ∞`. -/
theorem erdos_1099_ratio_sum :
    ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      ∑ i : Fin (n.divisors.card - 1),
          ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1) -
        (n.divisors.card : ℝ) - Real.log (n : ℝ) ≤ C := by
  rcases exists_bound_h_voseN (α := 2) (by norm_num) with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  have hEv : ∀ᶠ k in atTop, N ≤ voseN k := tendsto_voseN.eventually_ge_atTop N
  rcases hEv.exists with ⟨k, hk⟩
  exact ⟨voseN k, hk, le_trans (ratio_sum_sub_le_h_two (voseN_pos k)) (hC k)⟩

end Jsp000912
