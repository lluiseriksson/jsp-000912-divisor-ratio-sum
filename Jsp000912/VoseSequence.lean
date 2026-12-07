import Jsp000912.DivisorOrder
import Jsp000912.DyadicFactors
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Universal Bounded-Ratio Sequence `voseN`

Assembles the universal sequence
`voseN k = 2 ^ (voseExp k) * ∏_{s=0}^k dyadicF s`,
where `voseExp k = ∑_{s=0}^k dyadicExp s`, and proves that for every real `α > 1` there
exists a constant `C(α)` such that `h α (voseN k) ≤ C(α)` for all `k : ℕ`.
-/

open Filter
open scoped Topology

namespace Jsp000912

/-- Total bit-length exponent `∑_{s=0}^k ((s + 1)^2 + 2)`. -/
def voseExp (k : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (k + 1), dyadicExp s

/-- Product `∏_{s=0}^k dyadicF s`. -/
def voseProd (k : ℕ) : ℕ :=
  ∏ s ∈ Finset.range (k + 1), dyadicF s

/-- Universal Vose-type sequence `N_k = 2^(voseExp k) * ∏_{s=0}^k dyadicF s`. -/
def voseN (k : ℕ) : ℕ :=
  2 ^ voseExp k * voseProd k

lemma voseProd_pos (k : ℕ) : 0 < voseProd k :=
  Finset.prod_pos fun s _ => dyadicF_pos s

lemma voseN_pos (k : ℕ) : 0 < voseN k :=
  Nat.mul_pos (by positivity) (voseProd_pos k)

lemma voseExp_ge (k : ℕ) : k ≤ voseExp k := by
  unfold voseExp
  have hle : ∀ s ∈ Finset.range (k + 1), 1 ≤ dyadicExp s := by
    intro s _
    rw [dyadicExp_eq]
    omega
  have hsum := Finset.sum_le_sum hle
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  omega

lemma voseExp_le (k : ℕ) : voseExp k ≤ (k + 1) * ((k + 1) ^ 2 + 2) := by
  unfold voseExp
  have hle : ∀ s ∈ Finset.range (k + 1), dyadicExp s ≤ (k + 1) ^ 2 + 2 := by
    intro s hs
    have hs' : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [dyadicExp_eq]
    nlinarith
  calc ∑ s ∈ Finset.range (k + 1), dyadicExp s
      ≤ ∑ _s ∈ Finset.range (k + 1), ((k + 1) ^ 2 + 2) := Finset.sum_le_sum hle
    _ = (k + 1) * ((k + 1) ^ 2 + 2) := by simp

lemma voseProd_le_two_pow (k : ℕ) : voseProd k ≤ 2 ^ voseExp k := by
  unfold voseProd voseExp
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun s _ => dyadicF_le_two_pow s

lemma voseN_le_sq (k : ℕ) : voseN k ≤ 2 ^ voseExp k * 2 ^ voseExp k :=
  Nat.mul_le_mul_left _ (voseProd_le_two_pow k)

lemma voseN_ge (k : ℕ) : 2 ^ k ≤ voseN k := by
  have h1 : 2 ^ k ≤ 2 ^ voseExp k := Nat.pow_le_pow_right (by decide) (voseExp_ge k)
  have h2 : 1 ≤ voseProd k := voseProd_pos k
  calc 2 ^ k ≤ 2 ^ voseExp k := h1
    _ = 2 ^ voseExp k * 1 := (mul_one _).symm
    _ ≤ 2 ^ voseExp k * voseProd k := Nat.mul_le_mul_left _ h2

lemma tendsto_voseN : Tendsto voseN atTop atTop := by
  refine tendsto_atTop_mono voseN_ge ?_
  exact tendsto_atTop_mono (fun k => Nat.le_of_lt (Nat.lt_two_pow_self (n := k))) tendsto_id

lemma dyadicF_dvd_voseProd {s k : ℕ} (hs : s ≤ k) : dyadicF s ∣ voseProd k := by
  unfold voseProd
  exact Finset.dvd_prod_of_mem dyadicF (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))

lemma two_pow_mul_dyadicF_dvd_voseN {r s k : ℕ} (hr : r ≤ voseExp k) (hs : s ≤ k) :
    2 ^ r * dyadicF s ∣ voseN k := by
  unfold voseN
  exact mul_dvd_mul (Nat.pow_dvd_pow 2 hr) (dyadicF_dvd_voseProd hs)

lemma dyadicQ_le_two_pow_voseExp {t k : ℕ} (ht : t ≤ k) :
    dyadicQ t ≤ 2 ^ voseExp k := by
  have h1 : dyadicQ t ≤ 2 ^ dyadicExp t := dyadicQ_le_two_pow_dyadicExp t
  have h2 : dyadicExp t ≤ voseExp k := by
    unfold voseExp
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)

lemma dyadicQ_succ (t : ℕ) : dyadicQ (t + 1) = dyadicQ t * 2 ^ (t + 1) := rfl

/-- Every `d` in `[Q_t, 2^(rMax + 1) * Q_t)` lies in `[2^r * Q_t, 2^(r+1) * Q_t)` for some
`r ≤ rMax`. -/
lemma exists_dyadic_shift {Q rMax d : ℕ} (hd1 : Q ≤ d)
    (hd2 : d < 2 ^ (rMax + 1) * Q) :
    ∃ r : ℕ, r ≤ rMax ∧ 2 ^ r * Q ≤ d ∧ d < 2 ^ (r + 1) * Q := by
  induction rMax with
  | zero =>
    exact ⟨0, le_rfl, by simpa using hd1, by simpa using hd2⟩
  | succ rMax ih =>
    by_cases h : d < 2 ^ (rMax + 1) * Q
    · rcases ih h with ⟨r, hr, h1, h2⟩
      exact ⟨r, Nat.le_succ_of_le hr, h1, h2⟩
    · push Not at h
      exact ⟨rMax + 1, le_rfl, h, hd2⟩

/-- Core gap bound: for any `t ≤ k` and any `rMax ≤ voseExp k`, every divisor `d_i` of
`voseN k` in `[dyadicQ t, 2^(rMax + 1) * dyadicQ t)` satisfies
`d_{i+1} / d_i - 1 ≤ 1 / 2^t`. -/
lemma voseN_ratio_le_of_band {k t rMax : ℕ} (ht : t ≤ k) (hrMax : rMax ≤ voseExp k)
    {i : ℕ} (hi : i + 1 < (voseN k).divisors.card)
    (h1 : dyadicQ t ≤ Nat.nth (· ∣ voseN k) i)
    (h2 : Nat.nth (· ∣ voseN k) i < 2 ^ (rMax + 1) * dyadicQ t) :
    (Nat.nth (· ∣ voseN k) (i + 1) : ℝ) / (Nat.nth (· ∣ voseN k) i : ℝ) - 1 ≤
      1 / (2 : ℝ) ^ t := by
  set d := Nat.nth (· ∣ voseN k) i
  rcases exists_dyadic_shift h1 h2 with ⟨r, hr, hdr1, hdr2⟩
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  set y : ℝ := (d : ℝ) / (2 : ℝ) ^ r
  have hy1 : (dyadicQ t : ℝ) ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ h2r_pos]
    have : ((2 ^ r * dyadicQ t : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdr1
    push_cast at this
    linarith
  have hy2 : y < 2 * (dyadicQ t : ℝ) := by
    dsimp [y]
    rw [div_lt_iff₀ h2r_pos]
    have : (d : ℝ) < ((2 ^ (r + 1) * dyadicQ t : ℕ) : ℝ) := Nat.cast_lt.mpr hdr2
    push_cast at this
    rw [pow_succ] at this
    linarith
  rcases dyadic_cover t y hy1 hy2 with ⟨a, b, _, hb, hay, hyb, hba⟩
  have hd_lt_2rb : d < 2 ^ r * b := by
    have hr_lt : (d : ℝ) < ((2 ^ r * b : ℕ) : ℝ) := by
      push_cast
      have := (div_lt_iff₀ h2r_pos).mp hyb
      linarith
    exact_mod_cast hr_lt
  have h2ra_le_d : ((2 ^ r * a : ℕ) : ℝ) ≤ (d : ℝ) := by
    push_cast
    have := (le_div_iff₀ h2r_pos).mp hay
    linarith
  have h2rb_dvd : 2 ^ r * b ∣ voseN k :=
    dvd_trans (mul_dvd_mul_left (2 ^ r) hb)
      (two_pow_mul_dyadicF_dvd_voseN (le_trans hr hrMax) ht)
  have hnext_le : Nat.nth (· ∣ voseN k) (i + 1) ≤ 2 ^ r * b :=
    nth_dvd_next_le (voseN_pos k) hi h2rb_dvd hd_lt_2rb
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (nth_dvd_pos (voseN_pos k) (by omega))
  have hstep : (Nat.nth (· ∣ voseN k) (i + 1) : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ t) * (d : ℝ) := by
    have h1' : (Nat.nth (· ∣ voseN k) (i + 1) : ℝ) ≤ (2 : ℝ) ^ r * (b : ℝ) := by
      exact_mod_cast hnext_le
    have h2' : (2 : ℝ) ^ r * (b : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ r * (a : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hba (le_of_lt h2r_pos)
      linarith
    have h3' : (1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ r * (a : ℝ)) ≤ (1 + 1 / (2 : ℝ) ^ t) * (d : ℝ) := by
      have hfac : (0 : ℝ) ≤ 1 + 1 / (2 : ℝ) ^ t := by positivity
      have : (2 : ℝ) ^ r * (a : ℝ) ≤ (d : ℝ) := by push_cast at h2ra_le_d; exact h2ra_le_d
      exact mul_le_mul_of_nonneg_left this hfac
    linarith
  have hdiv : (Nat.nth (· ∣ voseN k) (i + 1) : ℝ) / (d : ℝ) ≤ 1 + 1 / (2 : ℝ) ^ t := by
    rwa [div_le_iff₀ hd_pos]
  linarith

/-- Band power-sum estimate: if every `i ∈ T` satisfies `A ≤ d_i < B` and
`d_{i+1} / d_i - 1 ≤ δ ≤ 1`, then for `α > 1`,
`∑_{i ∈ T} (d_{i+1} / d_i - 1)^α ≤ δ^(α - 1) * (2 * log (2 * B / A))`. -/
lemma band_rpow_sum_le {n A B : ℕ} (hn : 0 < n) (hA : 0 < A) (hAB : A ≤ B)
    {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hα : 1 < α)
    (T : Finset (Fin (n.divisors.card - 1)))
    (hT_range : ∀ i ∈ T, A ≤ Nat.nth (· ∣ n) i.1 ∧ Nat.nth (· ∣ n) i.1 < B)
    (hT_gap : ∀ i ∈ T, (Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ) - 1 ≤ δ) :
    ∑ i ∈ T, ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ) - 1) ^ α ≤
      δ ^ (α - 1) * (2 * Real.log (2 * (B : ℝ) / (A : ℝ))) := by
  have h1 :
      ∑ i ∈ T, ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ) - 1) ^ α ≤
        ∑ i ∈ T, δ ^ (α - 1) *
          ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ) - 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    set x := (Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ) - 1
    have hx0 : 0 ≤ x := ratio_sub_one_nonneg hn (by omega)
    have hxδ : x ≤ δ := hT_gap i hi
    have hpow : x ^ α = x ^ (α - 1) * x := by
      have hne : α = (α - 1) + 1 := by ring
      conv_lhs => rw [hne]
      rw [Real.rpow_add' hx0 (by linarith), Real.rpow_one]
    rw [hpow]
    have hle : x ^ (α - 1) ≤ δ ^ (α - 1) :=
      Real.rpow_le_rpow hx0 hxδ (by linarith)
    exact mul_le_mul_of_nonneg_right hle hx0
  rw [← Finset.mul_sum] at h1
  have h2 := sum_ratio_sub_one_le_log hn hA hAB T hT_range (fun i hi => le_trans (hT_gap i hi) hδ1)
  have hδp : 0 ≤ δ ^ (α - 1) := Real.rpow_nonneg hδ0 (α - 1)
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hδp)

/-- For any `r ∈ (0, 1)` and `p : ℕ`, `(t : ℝ)^p * r^t` is summable over `t : ℕ`. -/
lemma summable_poly_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (p : ℕ) :
    Summable (fun t : ℕ => ((t : ℝ) + 2) ^ p * r ^ t) := by
  have h1 : Summable (fun t : ℕ => ((t : ℝ) ^ p) * r ^ t) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_of_nonneg hr0])
  have h2 : Summable (fun t : ℕ => r ^ t) := summable_geometric_of_lt_one hr0 hr1
  have hcomb : Summable (fun t : ℕ => (2 : ℝ) ^ p * ((t : ℝ) ^ p * r ^ t) + (4 : ℝ) ^ p * r ^ t) :=
    (h1.mul_left _).add (h2.mul_left _)
  refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) hcomb
  have hpoly : ((t : ℝ) + 2) ^ p ≤ (2 : ℝ) ^ p * (t : ℝ) ^ p + (4 : ℝ) ^ p := by
    by_cases ht : (t : ℝ) ≤ 2
    · have hle : (t : ℝ) + 2 ≤ 4 := by linarith
      have hp : ((t : ℝ) + 2) ^ p ≤ (4 : ℝ) ^ p :=
        pow_le_pow_left₀ (by positivity) hle p
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ p * (t : ℝ) ^ p := by positivity
      linarith
    · push Not at ht
      have hle : (t : ℝ) + 2 ≤ 2 * (t : ℝ) := by linarith
      have hp : ((t : ℝ) + 2) ^ p ≤ (2 * (t : ℝ)) ^ p :=
        pow_le_pow_left₀ (by positivity) hle p
      rw [mul_pow] at hp
      have hnonneg : (0 : ℝ) ≤ (4 : ℝ) ^ p := by positivity
      linarith
  have hrt : 0 ≤ r ^ t := pow_nonneg hr0 t
  have := mul_le_mul_of_nonneg_right hpoly hrt
  linarith

/-- Main uniform estimate: for every `α > 1`, there exists `C : ℝ` such that
`h α (voseN k) ≤ C` for all `k : ℕ`. -/
theorem exists_bound_h_voseN {α : ℝ} (hα : 1 < α) :
    ∃ C : ℝ, ∀ k : ℕ, h α (voseN k) ≤ C := by
  set r : ℝ := (1 / (2 : ℝ)) ^ (α - 1)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) (α - 1)
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  -- Summability of the band series `∑_{t=0}^∞ r^t * (2 * (t + 2) * log 2)`.
  have hsum_t : Summable (fun t : ℕ => r ^ t * (2 * ((t : ℝ) + 2) * Real.log 2)) := by
    have hbase := summable_poly_mul_geom (le_of_lt hr0) hr1 1
    have hmul := hbase.mul_left (2 * Real.log 2)
    refine hmul.congr fun t => ?_
    ring
  -- Summability of the top-band error `r^k * (2 * ((k+1)^3 + 2(k+1) + 1) * log 2)`,
  -- which in particular bounds every term by the total `tsum`.
  have hsum_top : Summable (fun k : ℕ =>
      r ^ k * (2 * (((k : ℝ) + 2) ^ 3 + 2 * ((k : ℝ) + 2) + 1) * Real.log 2)) := by
    have h3 := summable_poly_mul_geom (le_of_lt hr0) hr1 3
    have h1 := summable_poly_mul_geom (le_of_lt hr0) hr1 1
    have h0 := summable_geometric_of_lt_one (le_of_lt hr0) hr1
    have hcomb := ((h3.add (h1.mul_left 2)).add h0).mul_left (2 * Real.log 2)
    refine hcomb.congr fun k => ?_
    simp only [pow_one]
    ring
  set S₁ : ℝ := ∑' t : ℕ, r ^ t * (2 * ((t : ℝ) + 2) * Real.log 2)
  set S₂ : ℝ := ∑' k : ℕ, r ^ k * (2 * (((k : ℝ) + 2) ^ 3 + 2 * ((k : ℝ) + 2) + 1) * Real.log 2)
  refine ⟨2 * (1 + S₁ + S₂), fun k => ?_⟩
  have hpos := voseN_pos k
  have hhalf := h_le_two_mul_half hpos (voseN_le_sq k) α
  set m := (voseN k).divisors.card - 1
  let term : Fin m → ℝ := fun i =>
    ((Nat.nth (· ∣ voseN k) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ voseN k) i.1 : ℝ) - 1) ^ α
  have hterm_nonneg : ∀ i : Fin m, 0 ≤ term i := fun i =>
    Real.rpow_nonneg (ratio_sub_one_nonneg hpos (by omega)) α
  set S : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => Nat.nth (· ∣ voseN k) i.1 < 2 ^ voseExp k)
  -- Partition `S` into:
  -- `T0 = {i ∈ S | d_i < 2}`
  -- `Tb t = {i ∈ S | dyadicQ t ≤ d_i < dyadicQ (t + 1)}` for `t < k`
  -- `Ttop = {i ∈ S | dyadicQ k ≤ d_i < 2 ^ voseExp k}`
  set T0 : Finset (Fin m) := S.filter (fun i => Nat.nth (· ∣ voseN k) i.1 < 2)
  let Tb : ℕ → Finset (Fin m) := fun t =>
    S.filter (fun i => dyadicQ t ≤ Nat.nth (· ∣ voseN k) i.1 ∧
      Nat.nth (· ∣ voseN k) i.1 < dyadicQ (t + 1))
  set Ttop : Finset (Fin m) := S.filter (fun i => dyadicQ k ≤ Nat.nth (· ∣ voseN k) i.1)
  have hcover_S : S ⊆ T0 ∪ ((Finset.range k).biUnion Tb ∪ Ttop) := by
    intro i hi
    have hlt_exp : Nat.nth (· ∣ voseN k) i.1 < 2 ^ voseExp k := (Finset.mem_filter.mp hi).2
    by_cases h2 : Nat.nth (· ∣ voseN k) i.1 < 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h2⟩)
    · push Not at h2
      by_cases hk : dyadicQ k ≤ Nat.nth (· ∣ voseN k) i.1
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hk⟩))
      · push Not at hk
        -- Since `dyadicQ 0 = 2 ≤ d_i < dyadicQ k`, find `t < k` with `dyadicQ t ≤ d_i < dyadicQ (t+1)`.
        have hex : ∀ r : ℕ, 2 ≤ Nat.nth (· ∣ voseN k) i.1 →
            Nat.nth (· ∣ voseN k) i.1 < dyadicQ r →
            ∃ t < r, dyadicQ t ≤ Nat.nth (· ∣ voseN k) i.1 ∧
              Nat.nth (· ∣ voseN k) i.1 < dyadicQ (t + 1) := by
          intro r
          induction r with
          | zero => intro hge hlt; exfalso; unfold dyadicQ at hlt; omega
          | succ r ih =>
            intro hge hlt
            by_cases hr : dyadicQ r ≤ Nat.nth (· ∣ voseN k) i.1
            · exact ⟨r, Nat.lt_succ_self r, hr, hlt⟩
            · push Not at hr
              rcases ih hge hr with ⟨t, ht, h1, h2'⟩
              exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2'⟩
        rcases hex k h2 hk with ⟨t, ht, h1, h2'⟩
        refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        rw [Finset.mem_biUnion]
        exact ⟨t, Finset.mem_range.mpr ht, Finset.mem_filter.mpr ⟨hi, h1, h2'⟩⟩
  -- Bound 1: `∑ i ∈ T0, term i ≤ 1`.
  have hT0_le : ∑ i ∈ T0, term i ≤ 1 := by
    have h2_dvd : 2 ∣ voseN k := by
      have h6 : dyadicF 0 ∣ voseProd k := dyadicF_dvd_voseProd (Nat.zero_le k)
      have h26 : 2 ∣ dyadicF 0 := by decide
      exact dvd_trans (dvd_trans h26 h6) (dvd_mul_left _ _)
    by_cases hne : T0.Nonempty
    · have hsub0 : T0 ⊆ {⟨0, by
        rcases hne with ⟨j, _⟩; exact lt_of_le_of_lt (Nat.zero_le j.1) j.2⟩} := by
        intro i hi
        rw [Finset.mem_singleton]
        have hlt2 : Nat.nth (· ∣ voseN k) i.1 < 2 := (Finset.mem_filter.mp hi).2
        have hpos_i : 0 < Nat.nth (· ∣ voseN k) i.1 := nth_dvd_pos hpos (by omega)
        have hd1 : Nat.nth (· ∣ voseN k) i.1 = 1 := by omega
        ext
        by_contra hne0
        have h0lt : 0 < i.1 := Nat.pos_of_ne_zero hne0
        have hlt := nth_dvd_lt_nth_dvd hpos h0lt (by omega)
        rw [nth_dvd_zero hpos, hd1] at hlt
        omega
      have hle_single := Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun i _ _ => hterm_nonneg i)
      rw [Finset.sum_singleton] at hle_single
      have hm_pos : 0 < m := by rcases hne with ⟨j, _⟩; exact lt_of_le_of_lt (Nat.zero_le j.1) j.2
      have h1_le : term ⟨0, hm_pos⟩ ≤ 1 := by
        dsimp only [term]
        rw [nth_dvd_zero hpos]
        have hnext : Nat.nth (· ∣ voseN k) 1 ≤ 2 :=
          nth_dvd_next_le hpos (by omega) h2_dvd (by rw [nth_dvd_zero hpos]; omega)
        have hle1 : (Nat.nth (· ∣ voseN k) 1 : ℝ) / (1 : ℝ) - 1 ≤ 1 := by
          have : (Nat.nth (· ∣ voseN k) 1 : ℝ) ≤ 2 := by exact_mod_cast hnext
          linarith
        have h0 : 0 ≤ (Nat.nth (· ∣ voseN k) 1 : ℝ) / ((1 : ℕ) : ℝ) - 1 := by
          simpa [nth_dvd_zero hpos] using ratio_sub_one_nonneg hpos (i := 0) (by omega)
        calc ((Nat.nth (· ∣ voseN k) 1 : ℝ) / ((1 : ℕ) : ℝ) - 1) ^ α
            ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow h0 (by simpa using hle1) (by linarith)
          _ = 1 := Real.one_rpow α
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      norm_num
  -- Bound 2: for each `t < k`, `∑ i ∈ Tb t, term i ≤ r^t * (2 * (t + 2) * log 2)`.
  have hTb_le : ∀ t ∈ Finset.range k,
      ∑ i ∈ Tb t, term i ≤ r ^ t * (2 * ((t : ℝ) + 2) * Real.log 2) := by
    intro t ht
    have ht_lt : t < k := Finset.mem_range.mp ht
    have ht_le : t ≤ k := le_of_lt ht_lt
    have hrMax : t ≤ voseExp k := le_trans ht_le (voseExp_ge k)
    have hQle : dyadicQ t ≤ dyadicQ (t + 1) := by
      rw [dyadicQ_succ]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hgap : ∀ i ∈ Tb t,
        (Nat.nth (· ∣ voseN k) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ voseN k) i.1 : ℝ) - 1 ≤
          1 / (2 : ℝ) ^ t := by
      intro i hi
      have hcond := (Finset.mem_filter.mp hi).2
      have h2' : Nat.nth (· ∣ voseN k) i.1 < 2 ^ (t + 1) * dyadicQ t := by
        have heq : dyadicQ (t + 1) = 2 ^ (t + 1) * dyadicQ t := by
          rw [dyadicQ_succ, mul_comm]
        rw [← heq]
        exact hcond.2
      exact voseN_ratio_le_of_band ht_le hrMax (by omega) hcond.1 h2'
    have hband := band_rpow_sum_le hpos (dyadicQ_pos t) hQle
      (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t)
      (by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.one_le_pow t 2 (by decide))
      hα (Tb t)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      hgap
    have hpow_eq : (1 / (2 : ℝ) ^ t) ^ (α - 1) = r ^ t := by
      have h1 : (1 / (2 : ℝ) ^ t) = (1 / (2 : ℝ)) ^ t := by rw [one_div_pow]
      rw [h1, ← Real.rpow_natCast (1 / (2 : ℝ)) t, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hlog_eq : Real.log (2 * (dyadicQ (t + 1) : ℝ) / (dyadicQ t : ℝ)) =
        ((t : ℝ) + 2) * Real.log 2 := by
      have hQt_pos : (dyadicQ t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (dyadicQ_pos t))
      have hratio : 2 * (dyadicQ (t + 1) : ℝ) / (dyadicQ t : ℝ) = (2 : ℝ) ^ (t + 2) := by
        rw [dyadicQ_succ]
        push_cast
        rw [pow_succ, pow_succ]
        field_simp [hQt_pos]
        ring
      rw [hratio, Real.log_pow]
      push_cast
      ring
    rw [hpow_eq, hlog_eq] at hband
    change ∑ i ∈ Tb t, ((Nat.nth (· ∣ voseN k) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ voseN k) i.1 : ℝ) - 1) ^ α ≤
      r ^ t * (2 * ((t : ℝ) + 2) * Real.log 2)
    linarith
  have hBi_le : ∑ i ∈ (Finset.range k).biUnion Tb, term i ≤ S₁ := by
    have h1 : ∑ i ∈ (Finset.range k).biUnion Tb, term i ≤
        ∑ t ∈ Finset.range k, ∑ i ∈ Tb t, term i :=
      sum_biUnion_le_of_nonneg hterm_nonneg
    have h2 : ∑ t ∈ Finset.range k, ∑ i ∈ Tb t, term i ≤
        ∑ t ∈ Finset.range k, r ^ t * (2 * ((t : ℝ) + 2) * Real.log 2) :=
      Finset.sum_le_sum hTb_le
    have h3 : ∑ t ∈ Finset.range k, r ^ t * (2 * ((t : ℝ) + 2) * Real.log 2) ≤ S₁ :=
      hsum_t.sum_le_tsum (Finset.range k) (fun t _ => by
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity)
    linarith
  -- Bound 3: `∑ i ∈ Ttop, term i ≤ S₂`.
  have hTtop_le : ∑ i ∈ Ttop, term i ≤ S₂ := by
    have hQle : dyadicQ k ≤ 2 ^ voseExp k := dyadicQ_le_two_pow_voseExp le_rfl
    have hgap : ∀ i ∈ Ttop,
        (Nat.nth (· ∣ voseN k) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ voseN k) i.1 : ℝ) - 1 ≤
          1 / (2 : ℝ) ^ k := by
      intro i hi
      have h1' : dyadicQ k ≤ Nat.nth (· ∣ voseN k) i.1 := (Finset.mem_filter.mp hi).2
      have hlt_exp : Nat.nth (· ∣ voseN k) i.1 < 2 ^ voseExp k :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have h2' : Nat.nth (· ∣ voseN k) i.1 < 2 ^ (voseExp k + 1) * dyadicQ k := by
        have hQpos : 1 ≤ dyadicQ k := dyadicQ_pos k
        have hpow : 2 ^ voseExp k ≤ 2 ^ (voseExp k + 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        calc Nat.nth (· ∣ voseN k) i.1
            < 2 ^ voseExp k := hlt_exp
          _ ≤ 2 ^ (voseExp k + 1) := hpow
          _ = 2 ^ (voseExp k + 1) * 1 := (mul_one _).symm
          _ ≤ 2 ^ (voseExp k + 1) * dyadicQ k := Nat.mul_le_mul_left _ hQpos
      exact voseN_ratio_le_of_band le_rfl le_rfl (by omega) h1' h2'
    have hband := band_rpow_sum_le hpos (dyadicQ_pos k) hQle
      (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k)
      (by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.one_le_pow k 2 (by decide))
      hα Ttop
      (fun i hi => ⟨(Finset.mem_filter.mp hi).2,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩)
      hgap
    have hpow_eq : (1 / (2 : ℝ) ^ k) ^ (α - 1) = r ^ k := by
      have h1 : (1 / (2 : ℝ) ^ k) = (1 / (2 : ℝ)) ^ k := by rw [one_div_pow]
      rw [h1, ← Real.rpow_natCast (1 / (2 : ℝ)) k, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hlog_le :
        Real.log (2 * ((2 ^ voseExp k : ℕ) : ℝ) / (dyadicQ k : ℝ)) ≤
          (((k : ℝ) + 2) ^ 3 + 2 * ((k : ℝ) + 2) + 1) * Real.log 2 := by
      have hQk_ge : (1 : ℝ) ≤ (dyadicQ k : ℝ) := by exact_mod_cast dyadicQ_pos k
      have hdiv_le : 2 * ((2 ^ voseExp k : ℕ) : ℝ) / (dyadicQ k : ℝ) ≤
          (2 : ℝ) ^ (voseExp k + 1) := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        rw [pow_succ]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ voseExp k by positivity]
      have hpos_arg : 0 < 2 * ((2 ^ voseExp k : ℕ) : ℝ) / (dyadicQ k : ℝ) := by
        have : (0 : ℝ) < (dyadicQ k : ℝ) := Nat.cast_pos.mpr (dyadicQ_pos k)
        positivity
      have hl1 : Real.log (2 * ((2 ^ voseExp k : ℕ) : ℝ) / (dyadicQ k : ℝ)) ≤
          ((voseExp k : ℝ) + 1) * Real.log 2 := by
        calc Real.log (2 * ((2 ^ voseExp k : ℕ) : ℝ) / (dyadicQ k : ℝ))
            ≤ Real.log ((2 : ℝ) ^ (voseExp k + 1)) := Real.log_le_log hpos_arg hdiv_le
          _ = ((voseExp k : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hexp : (voseExp k : ℝ) + 1 ≤ ((k : ℝ) + 2) ^ 3 + 2 * ((k : ℝ) + 2) + 1 := by
        have h1 : (voseExp k : ℝ) ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + 2) := by
          exact_mod_cast voseExp_le k
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      exact le_trans hl1 (mul_le_mul_of_nonneg_right hexp hlog2)
    have hterm_le :
        r ^ k * (2 * Real.log (2 * ((2 ^ voseExp k : ℕ) : ℝ) / (dyadicQ k : ℝ))) ≤
          r ^ k * (2 * (((k : ℝ) + 2) ^ 3 + 2 * ((k : ℝ) + 2) + 1) * Real.log 2) := by
      have hrk : 0 ≤ r ^ k := pow_nonneg (le_of_lt hr0) k
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 2)) hrk
      linarith
    have htsum_ge :
        r ^ k * (2 * (((k : ℝ) + 2) ^ 3 + 2 * ((k : ℝ) + 2) + 1) * Real.log 2) ≤ S₂ :=
      hsum_top.le_tsum k (fun j _ => by
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity)
    rw [hpow_eq] at hband
    linarith
  -- Combine all three bounds over `S`.
  have hS_le : ∑ i ∈ S, term i ≤ 1 + S₁ + S₂ := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover_S (fun i _ _ => hterm_nonneg i)
    have h2 := sum_union_le_of_nonneg (s₁ := T0) (s₂ := (Finset.range k).biUnion Tb ∪ Ttop) hterm_nonneg
    have h3 := sum_union_le_of_nonneg (s₁ := (Finset.range k).biUnion Tb) (s₂ := Ttop) hterm_nonneg
    linarith
  change h α (voseN k) ≤ 2 * (1 + S₁ + S₂)
  linarith

end Jsp000912
