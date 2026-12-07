import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ordered Divisors and Reflection Symmetry

Basic ordering, next-divisor, telescoping, and reflection-symmetry (`d ↦ n / d`) lemmas
for the ordered divisors `Nat.nth (· ∣ n)` of a positive integer `n`, together with the
Erdős–Vose divisor-ratio sum
`h α n := ∑ i : Fin (n.divisors.card - 1), ((d_{i+1} / d_i) - 1) ^ α`.
-/

namespace Jsp000912

/-- Erdős–Vose divisor-ratio sum: for `α : ℝ` and `n : ℕ` with divisors
`1 = d_0 < d_1 < ⋯ < d_{τ(n)-1} = n`,
`h α n = ∑_{i=0}^{τ(n)-2} (d_{i+1} / d_i - 1)^α`.
Matches `FormalConjectures` `Erdos1099.h` verbatim. -/
noncomputable def h (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i - 1) ^ α

lemma setOf_dvd_eq_divisors {n : ℕ} (hn : 0 < n) :
    {d : ℕ | d ∣ n} = (n.divisors : Set ℕ) := by
  ext d
  simp [Nat.mem_divisors, Nat.ne_of_gt hn]

lemma setOf_dvd_finite {n : ℕ} (hn : 0 < n) : ({d : ℕ | d ∣ n}).Finite := by
  rw [setOf_dvd_eq_divisors hn]
  exact n.divisors.finite_toSet

lemma setOf_dvd_toFinset_eq {n : ℕ} (hn : 0 < n) :
    (setOf_dvd_finite hn).toFinset = n.divisors := by
  ext d
  simp [Nat.mem_divisors, Nat.ne_of_gt hn]

lemma setOf_dvd_toFinset_card {n : ℕ} (hn : 0 < n) :
    (setOf_dvd_finite hn).toFinset.card = n.divisors.card := by
  rw [setOf_dvd_toFinset_eq hn]

lemma nth_dvd_mem {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n.divisors.card) :
    Nat.nth (· ∣ n) i ∣ n := by
  have hi' : i < (setOf_dvd_finite hn).toFinset.card := by
    rwa [setOf_dvd_toFinset_card hn]
  exact Nat.nth_mem_of_lt_card (setOf_dvd_finite hn) hi'

lemma nth_dvd_pos {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n.divisors.card) :
    0 < Nat.nth (· ∣ n) i :=
  Nat.pos_of_dvd_of_pos (nth_dvd_mem hn hi) hn

lemma nth_dvd_lt_nth_dvd {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i < j)
    (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j := by
  have hj' : j < (setOf_dvd_finite hn).toFinset.card := by
    rwa [setOf_dvd_toFinset_card hn]
  exact Nat.nth_lt_nth_of_lt_card (setOf_dvd_finite hn) hij hj'

lemma nth_dvd_le_nth_dvd {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i ≤ j)
    (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i ≤ Nat.nth (· ∣ n) j := by
  have hj' : j < (setOf_dvd_finite hn).toFinset.card := by
    rwa [setOf_dvd_toFinset_card hn]
  exact Nat.nth_le_nth_of_lt_card (setOf_dvd_finite hn) hij hj'

lemma exists_index_of_dvd {n : ℕ} (hn : 0 < n) {d : ℕ} (hd : d ∣ n) :
    ∃ j : ℕ, j < n.divisors.card ∧ Nat.nth (· ∣ n) j = d := by
  have hf := setOf_dvd_finite hn
  have hmem : d ∈ hf.toFinset := by
    rw [setOf_dvd_toFinset_eq hn, Nat.mem_divisors]
    exact ⟨hd, Nat.ne_of_gt hn⟩
  let e := hf.toFinset.orderEmbOfFin rfl
  have hrange : d ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]
    exact hmem
  rcases hrange with ⟨j, hj⟩
  refine ⟨j.1, ?_, ?_⟩
  · exact lt_of_lt_of_eq j.2 (setOf_dvd_toFinset_card hn)
  · rw [Nat.nth_eq_orderEmbOfFin hf j.2]
    exact hj

/-- If `d ∣ n` and `d > d_i`, then `d_{i+1} ≤ d`. -/
lemma nth_dvd_next_le {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i + 1 < n.divisors.card)
    {d : ℕ} (hd : d ∣ n) (hgt : Nat.nth (· ∣ n) i < d) :
    Nat.nth (· ∣ n) (i + 1) ≤ d := by
  rcases exists_index_of_dvd hn hd with ⟨j, hj, rfl⟩
  have hij : i < j := by
    by_contra hle
    push Not at hle
    have := nth_dvd_le_nth_dvd hn hle (by omega)
    omega
  exact nth_dvd_le_nth_dvd hn (Nat.succ_le_of_lt hij) hj

lemma nth_dvd_zero {n : ℕ} (hn : 0 < n) : Nat.nth (· ∣ n) 0 = 1 := by
  have hcard : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hn)⟩
  have hge : 1 ≤ Nat.nth (· ∣ n) 0 := nth_dvd_pos hn hcard
  rcases exists_index_of_dvd hn (one_dvd n) with ⟨j, hj, hj_eq⟩
  have hle : Nat.nth (· ∣ n) 0 ≤ Nat.nth (· ∣ n) j := nth_dvd_le_nth_dvd hn (Nat.zero_le j) hj
  omega

lemma nth_dvd_last {n : ℕ} (hn : 0 < n) : Nat.nth (· ∣ n) (n.divisors.card - 1) = n := by
  have hcard : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hn)⟩
  have hle : Nat.nth (· ∣ n) (n.divisors.card - 1) ≤ n :=
    Nat.le_of_dvd hn (nth_dvd_mem hn (by omega))
  rcases exists_index_of_dvd hn (dvd_refl n) with ⟨j, hj, hj_eq⟩
  have hge : Nat.nth (· ∣ n) j ≤ Nat.nth (· ∣ n) (n.divisors.card - 1) :=
    nth_dvd_le_nth_dvd hn (by omega) (by omega)
  omega

/-- Reflection symmetry of ordered divisors: `d_{τ - 1 - i} = n / d_i`. -/
lemma nth_dvd_reflect {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n.divisors.card) :
    Nat.nth (· ∣ n) (n.divisors.card - 1 - i) = n / Nat.nth (· ∣ n) i := by
  set τ := n.divisors.card
  -- For any `j < τ`, `n / d_{τ - 1 - j}` is a strictly increasing sequence of divisors of `n`.
  let g : ℕ → ℕ := fun j => n / Nat.nth (· ∣ n) (τ - 1 - j)
  have hg_dvd : ∀ j < τ, g j ∣ n := fun j hj =>
    Nat.div_dvd_of_dvd (nth_dvd_mem hn (by omega))
  have hg_strict : ∀ j₁ j₂, j₁ < j₂ → j₂ < τ → g j₁ < g j₂ := by
    intro j₁ j₂ h12 hj₂
    have hlt : Nat.nth (· ∣ n) (τ - 1 - j₂) < Nat.nth (· ∣ n) (τ - 1 - j₁) :=
      nth_dvd_lt_nth_dvd hn (by omega) (by omega)
    have h1 := nth_dvd_mem hn (i := τ - 1 - j₁) (by omega)
    have h2 := nth_dvd_mem hn (i := τ - 1 - j₂) (by omega)
    have hpos1 := nth_dvd_pos hn (i := τ - 1 - j₁) (by omega)
    have hpos2 := nth_dvd_pos hn (i := τ - 1 - j₂) (by omega)
    have hm1 : g j₁ * Nat.nth (· ∣ n) (τ - 1 - j₁) = n := Nat.div_mul_cancel h1
    have hm2 : g j₂ * Nat.nth (· ∣ n) (τ - 1 - j₂) = n := Nat.div_mul_cancel h2
    have hg1_pos : 0 < g j₁ := Nat.pos_of_dvd_of_pos (hg_dvd j₁ (by omega)) hn
    by_contra hle
    push Not at hle
    have hmul1 : g j₂ * Nat.nth (· ∣ n) (τ - 1 - j₂) ≤ g j₁ * Nat.nth (· ∣ n) (τ - 1 - j₂) :=
      Nat.mul_le_mul_right _ hle
    have hmul2 : g j₁ * Nat.nth (· ∣ n) (τ - 1 - j₂) < g j₁ * Nat.nth (· ∣ n) (τ - 1 - j₁) :=
      Nat.mul_lt_mul_of_pos_left hlt hg1_pos
    omega
  -- Show `g j = Nat.nth (· ∣ n) j` for all `j < τ` by proving both `≤` (forward) and `≥` (backward).
  have hle : ∀ j, j < τ → Nat.nth (· ∣ n) j ≤ g j := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [nth_dvd_zero hn]
      exact Nat.pos_of_dvd_of_pos (hg_dvd 0 hj) hn
    | succ j ih =>
      intro hj
      have h1 : Nat.nth (· ∣ n) j ≤ g j := ih (by omega)
      have h2 : g j < g (j + 1) := hg_strict j (j + 1) (by omega) hj
      exact nth_dvd_next_le hn hj (hg_dvd (j + 1) hj) (lt_of_le_of_lt h1 h2)
  have hge_step : ∀ k : ℕ, k < τ → g (τ - 1 - k) ≤ Nat.nth (· ∣ n) (τ - 1 - k) := by
    intro k
    induction k with
    | zero =>
      intro _
      dsimp only [g]
      have hidx : τ - 1 - (τ - 1 - 0) = 0 := by omega
      have hidx0 : τ - 1 - 0 = τ - 1 := by omega
      rw [hidx, hidx0, nth_dvd_zero hn, Nat.div_one, nth_dvd_last hn]
    | succ k ih =>
      intro hk
      have hprev : g (τ - 1 - k) ≤ Nat.nth (· ∣ n) (τ - 1 - k) := ih (by omega)
      have hstrict : g (τ - 1 - (k + 1)) < g (τ - 1 - k) :=
        hg_strict (τ - 1 - (k + 1)) (τ - 1 - k) (by omega) (by omega)
      have hlt_next : g (τ - 1 - (k + 1)) < Nat.nth (· ∣ n) (τ - 1 - k) :=
        lt_of_lt_of_le hstrict hprev
      by_contra hgt
      push Not at hgt
      have hnext := nth_dvd_next_le hn (i := τ - 1 - (k + 1)) (by omega)
        (hg_dvd (τ - 1 - (k + 1)) (by omega)) hgt
      have hidx : τ - 1 - (k + 1) + 1 = τ - 1 - k := by omega
      rw [hidx] at hnext
      omega
  have hge : ∀ j, j < τ → g j ≤ Nat.nth (· ∣ n) j := by
    intro j hj
    have h1 := hge_step (τ - 1 - j) (by omega)
    have hidx : τ - 1 - (τ - 1 - j) = j := by omega
    rwa [hidx] at h1
  have hmain : Nat.nth (· ∣ n) (τ - 1 - i) = g (τ - 1 - i) :=
    le_antisymm (hle (τ - 1 - i) (by omega)) (hge (τ - 1 - i) (by omega))
  dsimp only [g] at hmain
  have hidx : τ - 1 - (τ - 1 - i) = i := by omega
  rwa [hidx] at hmain

/-- Ratio invariance under divisor reflection `i ↦ (τ - 2) - i`. -/
lemma nth_dvd_ratio_reflect {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i + 1 < n.divisors.card) :
    (Nat.nth (· ∣ n) (n.divisors.card - 1 - i) : ℝ) /
        (Nat.nth (· ∣ n) (n.divisors.card - 1 - (i + 1)) : ℝ) =
      (Nat.nth (· ∣ n) (i + 1) : ℝ) / (Nat.nth (· ∣ n) i : ℝ) := by
  rw [nth_dvd_reflect hn (by omega), nth_dvd_reflect hn hi]
  have hd1 := nth_dvd_mem hn (i := i) (by omega)
  have hd2 := nth_dvd_mem hn (i := i + 1) hi
  have hp1 : (Nat.nth (· ∣ n) i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (nth_dvd_pos hn (by omega)))
  have hp2 : (Nat.nth (· ∣ n) (i + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (nth_dvd_pos hn hi))
  have h1 : ((n / Nat.nth (· ∣ n) i : ℕ) : ℝ) = (n : ℝ) / (Nat.nth (· ∣ n) i : ℝ) := by
    rw [eq_div_iff hp1]
    exact_mod_cast Nat.div_mul_cancel hd1
  have h2 : ((n / Nat.nth (· ∣ n) (i + 1) : ℕ) : ℝ) = (n : ℝ) / (Nat.nth (· ∣ n) (i + 1) : ℝ) := by
    rw [eq_div_iff hp2]
    exact_mod_cast Nat.div_mul_cancel hd2
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [h1, h2]
  field_simp [hn_ne, hp1, hp2]

lemma ratio_sub_one_nonneg {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i + 1 < n.divisors.card) :
    0 ≤ (Nat.nth (· ∣ n) (i + 1) : ℝ) / (Nat.nth (· ∣ n) i : ℝ) - 1 := by
  have hlt : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) (i + 1) :=
    nth_dvd_lt_nth_dvd hn (Nat.lt_succ_self i) hi
  have hpos : (0 : ℝ) < (Nat.nth (· ∣ n) i : ℝ) :=
    Nat.cast_pos.mpr (nth_dvd_pos hn (by omega))
  have hle : (1 : ℝ) ≤ (Nat.nth (· ∣ n) (i + 1) : ℝ) / (Nat.nth (· ∣ n) i : ℝ) := by
    rw [one_le_div hpos]
    exact_mod_cast le_of_lt hlt
  linarith

lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s₁ ∪ s₂, f i ≤ ∑ i ∈ s₁, f i + ∑ i ∈ s₂, f i := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnonneg : 0 ≤ ∑ i ∈ s₁ ∩ s₂, f i := Finset.sum_nonneg fun i _ => hf i
  linarith

lemma sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {s : Finset κ} {t : κ → Finset ι} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s.biUnion t, f i ≤ ∑ k ∈ s, ∑ i ∈ t k, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf) (add_le_add le_rfl ih)

/-- Symmetry reduction: if `n ≤ M * M`, then `h α n` is at most twice the sum over
indices `i` with `d_i < M`. -/
lemma h_le_two_mul_half {n M : ℕ} (hn : 0 < n) (hsq : n ≤ M * M) (α : ℝ) :
    h α n ≤ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin (n.divisors.card - 1) =>
      Nat.nth (· ∣ n) i.1 < M),
      ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1 - 1) ^ α := by
  set m := n.divisors.card - 1
  set S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => Nat.nth (· ∣ n) i.1 < M)
  let term : Fin m → ℝ := fun i =>
    ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / Nat.nth (· ∣ n) i.1 - 1) ^ α
  have hterm_nonneg : ∀ i : Fin m, 0 ≤ term i := fun i =>
    Real.rpow_nonneg (ratio_sub_one_nonneg hn (by omega)) α
  -- Involution `rev : Fin m → Fin m` sending `i` to `m - 1 - i`.
  let rev : Fin m → Fin m := fun i => ⟨m - 1 - i.1, by omega⟩
  have hrev_inv : ∀ i : Fin m, rev (rev i) = i := fun i => Fin.ext (by dsimp [rev]; omega)
  have hrev_inj : Function.Injective rev := fun a b hab => by
    have := congrArg rev hab
    rwa [hrev_inv a, hrev_inv b] at this
  have hterm_rev : ∀ i : Fin m, term (rev i) = term i := by
    intro i
    have hcard : 0 < n.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hn)⟩
    have hi : i.1 + 1 < n.divisors.card := by omega
    have hidx1 : (rev i).1 + 1 = n.divisors.card - 1 - i.1 := by dsimp [rev]; omega
    have hidx2 : (rev i).1 = n.divisors.card - 1 - (i.1 + 1) := by dsimp [rev]; omega
    dsimp only [term]
    rw [hidx1, hidx2, nth_dvd_ratio_reflect hn hi]
  -- Every `i : Fin m` satisfies `i ∈ S ∨ rev i ∈ S`.
  have hcover : ∀ i : Fin m, i ∈ S ∨ rev i ∈ S := by
    intro i
    by_cases h1 : Nat.nth (· ∣ n) i.1 < M
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hi : i.1 + 1 < n.divisors.card := by omega
      have hidx : (rev i).1 = n.divisors.card - 1 - (i.1 + 1) := by dsimp [rev]; omega
      rw [hidx, nth_dvd_reflect hn hi]
      have hlt : Nat.nth (· ∣ n) i.1 < Nat.nth (· ∣ n) (i.1 + 1) :=
        nth_dvd_lt_nth_dvd hn (Nat.lt_succ_self _) hi
      have hgtM : M < Nat.nth (· ∣ n) (i.1 + 1) := by omega
      have hd := nth_dvd_mem hn hi
      have hmul : n / Nat.nth (· ∣ n) (i.1 + 1) * Nat.nth (· ∣ n) (i.1 + 1) = n :=
        Nat.div_mul_cancel hd
      by_contra hge
      push Not at hge
      have hMpos : 0 < M := by
        by_contra h0
        have hM0 : M = 0 := by omega
        subst hM0
        simp at hsq
        omega
      have hmul1 : M * M < M * Nat.nth (· ∣ n) (i.1 + 1) := Nat.mul_lt_mul_of_pos_left hgtM hMpos
      have hmul2 : M * Nat.nth (· ∣ n) (i.1 + 1) ≤
          n / Nat.nth (· ∣ n) (i.1 + 1) * Nat.nth (· ∣ n) (i.1 + 1) :=
        Nat.mul_le_mul_right _ hge
      omega
  -- Sum over `univ` ≤ sum over `S` + sum over `S.image rev` = 2 * sum over `S`.
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ S ∪ S.image rev := by
    intro i _
    rcases hcover i with h1 | h2
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_image]
      exact ⟨rev i, h2, hrev_inv i⟩
  have hsum_rev : ∑ i ∈ S.image rev, term i = ∑ i ∈ S, term i := by
    rw [Finset.sum_image (fun a _ b _ hab => hrev_inj hab)]
    exact Finset.sum_congr rfl fun i _ => hterm_rev i
  have h1 : ∑ i : Fin m, term i ≤ ∑ i ∈ S ∪ S.image rev, term i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hterm_nonneg i)
  have h2 : ∑ i ∈ S ∪ S.image rev, term i ≤ ∑ i ∈ S, term i + ∑ i ∈ S.image rev, term i :=
    sum_union_le_of_nonneg hterm_nonneg
  unfold h
  change ∑ i : Fin m, term i ≤ 2 * ∑ i ∈ S, term i
  linarith

/-- Elementary inequality `x ≤ 2 * log (1 + x)` for `0 ≤ x ≤ 1`. -/
lemma le_two_mul_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ 2 * Real.log (1 + x) := by
  have hpos : (0 : ℝ) < 1 + x := by linarith
  have hlog : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp [ne_of_gt hpos]
    ring
  have hle : x ≤ 2 * (x / (1 + x)) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    nlinarith
  linarith

/-- Telescoping sum of `log (d_{i+1} / d_i)` over any subset `T` of indices inside `[A, B)`
where every step has ratio at most `2`. -/
lemma sum_ratio_sub_one_le_log {n A B : ℕ} (hn : 0 < n) (hA : 0 < A) (hAB : A ≤ B)
    (T : Finset (Fin (n.divisors.card - 1)))
    (hT_range : ∀ i ∈ T, A ≤ Nat.nth (· ∣ n) i.1 ∧ Nat.nth (· ∣ n) i.1 < B)
    (hT_step : ∀ i ∈ T, (Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ) - 1 ≤ 1) :
    ∑ i ∈ T, ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ) - 1) ≤
      2 * Real.log (2 * (B : ℝ) / (A : ℝ)) := by
  by_cases hne : T.Nonempty
  · set iMin := T.min' hne
    set iMax := T.max' hne
    have hMin_mem : iMin ∈ T := Finset.min'_mem T hne
    have hMax_mem : iMax ∈ T := Finset.max'_mem T hne
    have h1 :
        ∑ i ∈ T, ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ) - 1) ≤
          ∑ i ∈ T, 2 * Real.log ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h0 := ratio_sub_one_nonneg hn (i := i.1) (by omega)
      have h1 := hT_step i hi
      have hlog := le_two_mul_log_one_add h0 h1
      simpa [add_sub_cancel] using hlog
    rw [← Finset.mul_sum] at h1
    -- Every `log (d_{i+1} / d_i) ≥ 0`, so we can enlarge `T` to the interval `[iMin, iMax]`.
    have hlog_nonneg : ∀ j : ℕ, j + 1 < n.divisors.card →
        0 ≤ Real.log ((Nat.nth (· ∣ n) (j + 1) : ℝ) / (Nat.nth (· ∣ n) j : ℝ)) := by
      intro j hj
      apply Real.log_nonneg
      have hpos : (0 : ℝ) < (Nat.nth (· ∣ n) j : ℝ) :=
        Nat.cast_pos.mpr (nth_dvd_pos hn (by omega))
      rw [one_le_div hpos]
      exact_mod_cast le_of_lt (nth_dvd_lt_nth_dvd hn (Nat.lt_succ_self j) hj)
    have hT_sub : T.image Fin.val ⊆ Finset.Icc iMin.1 iMax.1 := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le T i hi, Finset.le_max' T i hi⟩
    have hsum_img :
        ∑ i ∈ T, Real.log ((Nat.nth (· ∣ n) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ n) i.1 : ℝ)) =
          ∑ j ∈ T.image Fin.val,
            Real.log ((Nat.nth (· ∣ n) (j + 1) : ℝ) / (Nat.nth (· ∣ n) j : ℝ)) := by
      rw [Finset.sum_image (fun a _ b _ hab => Fin.ext hab)]
    have h2 :
        ∑ j ∈ T.image Fin.val,
            Real.log ((Nat.nth (· ∣ n) (j + 1) : ℝ) / (Nat.nth (· ∣ n) j : ℝ)) ≤
          ∑ j ∈ Finset.Icc iMin.1 iMax.1,
            Real.log ((Nat.nth (· ∣ n) (j + 1) : ℝ) / (Nat.nth (· ∣ n) j : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun j hj _ => ?_
      have hj_le : j ≤ iMax.1 := (Finset.mem_Icc.mp hj).2
      exact hlog_nonneg j (by omega)
    -- Telescope `∑_{j = iMin}^{iMax} (log d_{j+1} - log d_j) = log d_{iMax+1} - log d_{iMin}`.
    have htele :
        ∑ j ∈ Finset.Icc iMin.1 iMax.1,
            Real.log ((Nat.nth (· ∣ n) (j + 1) : ℝ) / (Nat.nth (· ∣ n) j : ℝ)) =
          Real.log (Nat.nth (· ∣ n) (iMax.1 + 1) : ℝ) -
            Real.log (Nat.nth (· ∣ n) iMin.1 : ℝ) := by
      have hsplit : ∀ j ∈ Finset.Icc iMin.1 iMax.1,
          Real.log ((Nat.nth (· ∣ n) (j + 1) : ℝ) / (Nat.nth (· ∣ n) j : ℝ)) =
            Real.log (Nat.nth (· ∣ n) (j + 1) : ℝ) - Real.log (Nat.nth (· ∣ n) j : ℝ) := by
        intro j hj
        have hj_le : j ≤ iMax.1 := (Finset.mem_Icc.mp hj).2
        have hpos1 : (Nat.nth (· ∣ n) (j + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (nth_dvd_pos hn (by omega)))
        have hpos0 : (Nat.nth (· ∣ n) j : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (nth_dvd_pos hn (by omega)))
        exact Real.log_div hpos1 hpos0
      rw [Finset.sum_congr rfl hsplit]
      have hle_idx : iMin.1 ≤ iMax.1 := Finset.min'_le T iMax hMax_mem
      have hIcc : Finset.Icc iMin.1 iMax.1 = Finset.Ico iMin.1 (iMax.1 + 1) := rfl
      rw [hIcc]
      exact Finset.sum_Ico_sub (f := fun j => Real.log (Nat.nth (· ∣ n) j : ℝ)) (by omega)
    -- Bound `d_{iMax+1} ≤ 2 * d_{iMax} < 2 * B` and `A ≤ d_{iMin}`.
    have hMax_pos : (0 : ℝ) < (Nat.nth (· ∣ n) iMax.1 : ℝ) :=
      Nat.cast_pos.mpr (nth_dvd_pos hn (by omega))
    have hMax_step : (Nat.nth (· ∣ n) (iMax.1 + 1) : ℝ) ≤ 2 * (Nat.nth (· ∣ n) iMax.1 : ℝ) := by
      have hs := hT_step iMax hMax_mem
      have hdiv : (Nat.nth (· ∣ n) (iMax.1 + 1) : ℝ) / (Nat.nth (· ∣ n) iMax.1 : ℝ) ≤ 2 := by
        linarith
      rwa [div_le_iff₀ hMax_pos] at hdiv
    have hMax_lt : (Nat.nth (· ∣ n) (iMax.1 + 1) : ℝ) ≤ 2 * (B : ℝ) := by
      have hlt : (Nat.nth (· ∣ n) iMax.1 : ℝ) < (B : ℝ) :=
        Nat.cast_lt.mpr (hT_range iMax hMax_mem).2
      linarith
    have hMin_ge : (A : ℝ) ≤ (Nat.nth (· ∣ n) iMin.1 : ℝ) :=
      Nat.cast_le.mpr (hT_range iMin hMin_mem).1
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hA hAB)
    have hMax1_pos : (0 : ℝ) < (Nat.nth (· ∣ n) (iMax.1 + 1) : ℝ) :=
      Nat.cast_pos.mpr (nth_dvd_pos hn (by omega))
    have hMin_pos : (0 : ℝ) < (Nat.nth (· ∣ n) iMin.1 : ℝ) :=
      Nat.cast_pos.mpr (nth_dvd_pos hn (by omega))
    have hlog_bound :
        Real.log (Nat.nth (· ∣ n) (iMax.1 + 1) : ℝ) - Real.log (Nat.nth (· ∣ n) iMin.1 : ℝ) ≤
          Real.log (2 * (B : ℝ) / (A : ℝ)) := by
      rw [Real.log_div (by positivity) (ne_of_gt hA_pos)]
      have hl1 : Real.log (Nat.nth (· ∣ n) (iMax.1 + 1) : ℝ) ≤ Real.log (2 * (B : ℝ)) :=
        Real.log_le_log hMax1_pos hMax_lt
      have hl2 : Real.log (A : ℝ) ≤ Real.log (Nat.nth (· ∣ n) iMin.1 : ℝ) :=
        Real.log_le_log hA_pos hMin_ge
      linarith
    rw [hsum_img] at h1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
    have hge1 : (1 : ℝ) ≤ 2 * (B : ℝ) / (A : ℝ) := by
      rw [one_le_div hA_pos]
      have : (A : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hAB
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)

end Jsp000912
