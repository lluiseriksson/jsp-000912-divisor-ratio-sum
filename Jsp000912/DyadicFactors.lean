import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Binary-Refinement Divisor Factors

Constructs the explicit sequence of positive integers `dyadicF t` and scales `dyadicQ t`
with the following properties:
1. `dyadicQ 0 = 2` and `dyadicQ (t + 1) = dyadicQ t * 2 ^ (t + 1)`.
2. `dyadicF t ≤ 2 ^ dyadicExp t`, where `dyadicExp t = (t + 1) ^ 2 + 2`.
3. **Two-sided `(1 + 2^(-t))`-density (`dyadic_cover`):** for every real `y` in
   `[dyadicQ t, 2 * dyadicQ t)`, there exist divisors `a ∣ dyadicF t` and `b ∣ dyadicF t`
   with `a ≤ y < b` and `b ≤ (1 + 1 / 2 ^ t) * a`.

This construction requires zero prime-number estimates and yields exponential gap decay
`2 ^ (-t)` with only polynomial bit-length `O(t^2)`.
-/

namespace Jsp000912

/-- `dyadicF t = 6 * ∏_{j=1}^t 2^j (2^j + 1)`. -/
def dyadicF : ℕ → ℕ
  | 0 => 6
  | t + 1 => dyadicF t * (2 ^ (t + 1) * (2 ^ (t + 1) + 1))

/-- Base scale `dyadicQ t = 2^(1 + t(t+1)/2)`. -/
def dyadicQ : ℕ → ℕ
  | 0 => 2
  | t + 1 => dyadicQ t * 2 ^ (t + 1)

/-- Bit-length upper bound `dyadicExp t = (t + 1)^2 + 2` for `dyadicF t`. -/
def dyadicExp : ℕ → ℕ
  | 0 => 3
  | t + 1 => dyadicExp t + (2 * (t + 1) + 1)

lemma dyadicF_pos (t : ℕ) : 0 < dyadicF t := by
  induction t with
  | zero => decide
  | succ t ih =>
    unfold dyadicF
    positivity

lemma dyadicQ_pos (t : ℕ) : 0 < dyadicQ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    unfold dyadicQ
    positivity

lemma dyadicExp_eq (t : ℕ) : dyadicExp t = (t + 1) ^ 2 + 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold dyadicExp
    rw [ih]
    ring

lemma dyadicF_le_two_pow (t : ℕ) : dyadicF t ≤ 2 ^ dyadicExp t := by
  induction t with
  | zero => decide
  | succ t ih =>
    change dyadicF t * (2 ^ (t + 1) * (2 ^ (t + 1) + 1)) ≤ 2 ^ (dyadicExp t + (2 * (t + 1) + 1))
    rw [pow_add 2 (dyadicExp t) (2 * (t + 1) + 1)]
    have hstep : 2 ^ (t + 1) * (2 ^ (t + 1) + 1) ≤ 2 ^ (2 * (t + 1) + 1) := by
      have h1 : 2 ^ (t + 1) + 1 ≤ 2 ^ (t + 2) := by
        have hpos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
        have h2 : 2 ^ (t + 2) = 2 ^ (t + 1) * 2 := pow_succ 2 (t + 1)
        omega
      have h2 : 2 ^ (t + 1) * 2 ^ (t + 2) = 2 ^ (2 * (t + 1) + 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc 2 ^ (t + 1) * (2 ^ (t + 1) + 1)
          ≤ 2 ^ (t + 1) * 2 ^ (t + 2) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (2 * (t + 1) + 1) := h2
    exact Nat.mul_le_mul ih hstep

lemma dyadicQ_le_two_pow_dyadicExp (t : ℕ) : dyadicQ t ≤ 2 ^ dyadicExp t := by
  induction t with
  | zero => decide
  | succ t ih =>
    change dyadicQ t * 2 ^ (t + 1) ≤ 2 ^ (dyadicExp t + (2 * (t + 1) + 1))
    rw [pow_add 2 (dyadicExp t) (2 * (t + 1) + 1)]
    have hstep : 2 ^ (t + 1) ≤ 2 ^ (2 * (t + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul ih hstep

/-- **Two-sided binary-refinement covering lemma.**
For every `t : ℕ` and every real `y ∈ [dyadicQ t, 2 * dyadicQ t)`, there exist divisors
`a ∣ dyadicF t` and `b ∣ dyadicF t` such that `a ≤ y < b` and `b ≤ (1 + 2^(-t)) * a`. -/
theorem dyadic_cover (t : ℕ) :
    ∀ y : ℝ, (dyadicQ t : ℝ) ≤ y → y < 2 * (dyadicQ t : ℝ) →
      ∃ a b : ℕ, a ∣ dyadicF t ∧ b ∣ dyadicF t ∧
        (a : ℝ) ≤ y ∧ y < (b : ℝ) ∧ (b : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ t) * (a : ℝ) := by
  induction t with
  | zero =>
    intro y hy1 hy2
    simp only [dyadicQ, dyadicF, Nat.cast_ofNat, pow_zero, div_one] at hy1 hy2 ⊢
    by_cases h3 : y < 3
    · refine ⟨2, 3, by decide, by decide, hy1, h3, ?_⟩
      norm_num
    · push Not at h3
      refine ⟨3, 6, by decide, by decide, h3, ?_, ?_⟩
      · norm_num; linarith
      · norm_num
  | succ t ih =>
    intro y hy1 hy2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
    have hpow_ne : (2 : ℝ) ^ (t + 1) ≠ 0 := ne_of_gt hpow_pos
    have hQt : (dyadicQ (t + 1) : ℝ) = (dyadicQ t : ℝ) * (2 : ℝ) ^ (t + 1) := by
      change ((dyadicQ t * 2 ^ (t + 1) : ℕ) : ℝ) = (dyadicQ t : ℝ) * (2 : ℝ) ^ (t + 1)
      push_cast
      rfl
    rw [hQt] at hy1 hy2
    set y₀ : ℝ := y / (2 : ℝ) ^ (t + 1)
    have hy₀1 : (dyadicQ t : ℝ) ≤ y₀ := by
      dsimp [y₀]
      rw [le_div_iff₀ hpow_pos]
      exact hy1
    have hy₀2 : y₀ < 2 * (dyadicQ t : ℝ) := by
      dsimp [y₀]
      rw [div_lt_iff₀ hpow_pos]
      linarith
    rcases ih y₀ hy₀1 hy₀2 with ⟨a, b, ha, hb, hay, hyb, hba⟩
    have ha_le : ((2 ^ (t + 1) * a : ℕ) : ℝ) ≤ y := by
      push_cast
      have h1 := (le_div_iff₀ hpow_pos).mp hay
      linarith
    have hy_lt : y < ((2 ^ (t + 1) * b : ℕ) : ℝ) := by
      push_cast
      have h1 := (div_lt_iff₀ hpow_pos).mp hyb
      linarith
    have ha_dvd1 : 2 ^ (t + 1) * a ∣ dyadicF (t + 1) := by
      unfold dyadicF
      rw [mul_comm (2 ^ (t + 1)) a]
      exact mul_dvd_mul ha (dvd_mul_right _ _)
    have ha_dvd2 : (2 ^ (t + 1) + 1) * a ∣ dyadicF (t + 1) := by
      unfold dyadicF
      rw [mul_comm (2 ^ (t + 1) + 1) a]
      exact mul_dvd_mul ha (dvd_mul_left _ _)
    have hb_dvd1 : 2 ^ (t + 1) * b ∣ dyadicF (t + 1) := by
      unfold dyadicF
      rw [mul_comm (2 ^ (t + 1)) b]
      exact mul_dvd_mul hb (dvd_mul_right _ _)
    by_cases hmid : y < (((2 ^ (t + 1) + 1) * a : ℕ) : ℝ)
    · refine ⟨2 ^ (t + 1) * a, (2 ^ (t + 1) + 1) * a, ha_dvd1, ha_dvd2, ha_le, hmid, ?_⟩
      push_cast
      have hEq : ((2 : ℝ) ^ (t + 1) + 1) * (a : ℝ) =
          (1 + 1 / (2 : ℝ) ^ (t + 1)) * ((2 : ℝ) ^ (t + 1) * (a : ℝ)) := by
        field_simp [hpow_ne]
      linarith
    · push Not at hmid
      refine ⟨(2 ^ (t + 1) + 1) * a, 2 ^ (t + 1) * b, ha_dvd2, hb_dvd1, hmid, hy_lt, ?_⟩
      push_cast
      have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hpow_step : (2 : ℝ) ^ (t + 1) * (1 + 1 / (2 : ℝ) ^ t) = (2 : ℝ) ^ (t + 1) + 2 := by
        rw [pow_succ]
        have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
        field_simp [h2t]
      have h1 : (2 : ℝ) ^ (t + 1) * (b : ℝ) ≤ ((2 : ℝ) ^ (t + 1) + 2) * (a : ℝ) := by
        calc (2 : ℝ) ^ (t + 1) * (b : ℝ)
            ≤ (2 : ℝ) ^ (t + 1) * ((1 + 1 / (2 : ℝ) ^ t) * (a : ℝ)) :=
              mul_le_mul_of_nonneg_left hba (le_of_lt hpow_pos)
          _ = ((2 : ℝ) ^ (t + 1) * (1 + 1 / (2 : ℝ) ^ t)) * (a : ℝ) := by ring
          _ = ((2 : ℝ) ^ (t + 1) + 2) * (a : ℝ) := by rw [hpow_step]
      have h2 : ((2 : ℝ) ^ (t + 1) + 2) * (a : ℝ) ≤
          (1 + 1 / (2 : ℝ) ^ (t + 1)) * (((2 : ℝ) ^ (t + 1) + 1) * (a : ℝ)) := by
        have hdiff :
            (1 + 1 / (2 : ℝ) ^ (t + 1)) * ((2 : ℝ) ^ (t + 1) + 1) - ((2 : ℝ) ^ (t + 1) + 2) =
              1 / (2 : ℝ) ^ (t + 1) := by
          field_simp [hpow_ne]
          ring
        have hge : (2 : ℝ) ^ (t + 1) + 2 ≤
            (1 + 1 / (2 : ℝ) ^ (t + 1)) * ((2 : ℝ) ^ (t + 1) + 1) := by
          have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (t + 1) := by positivity
          linarith
        nlinarith
      linarith

end Jsp000912
